package io.github.nverstaevel.avt;

import java.io.Serializable;
import java.util.Objects;

/**
 * Adaptive Value Tracker (AVT).
 * <p>
 * Searches a numeric value using only qualitative feedback
 * ({@link AvtFeedback#GREATER}, {@link AvtFeedback#LOWER},
 * {@link AvtFeedback#GOOD}). The step ({@code delta}) is multiplied by the
 * acceleration factor when two consecutive feedbacks go in the same direction,
 * and by the deceleration factor when the direction reverses or the value is
 * confirmed.
 * <p>
 * The value is kept within {@code [min, max]} and the step within
 * {@code [deltaMin, deltaMax]}. Since {@code deltaMin} is strictly positive,
 * the tracker can always move again after a long series of confirmations.
 * <p>
 * For more information about AVT, please refer to the work of Sylvain Lemouzy -
 * Systèmes interactifs auto-adaptatifs par systèmes multi-agents
 * auto-organisateurs : application à la personnalisation de l'accès à
 * l'information. PhD Thesis (French), Université de Toulouse, 2011.
 * <p>
 * For a fixed target and exact feedback, the tracker provably converges when
 * the factors give a contraction factor {@code rho < 1} (see
 * {@link AvtConvergence} and {@code docs/convergence.md}); other factors are
 * rejected. The default factors give {@code rho = 2/3}.
 * <p>
 * Instances are thread-safe.
 *
 * @author Verstaevel Nicolas - nicolas.a.verstaevel@sogeti.com
 * @since 02/2015
 */
public class Avt implements Serializable, FeedbackFunctionInterface {

	private static final long serialVersionUID = 2L;

	/** Default factor applied to the step after two feedbacks in the same direction. */
	public static final double DEFAULT_ACCELERATION = 2.0;
	/** Default factor applied to the step after a reversal or a confirmation. */
	public static final double DEFAULT_DECELERATION = 1.0 / 3.0;
	/** Default {@code deltaMin}, relative to the initial delta. */
	public static final double DEFAULT_DELTA_MIN_RATIO = 1e-6;

	private final double acceleration;
	private final double deceleration;
	private final double min;
	private final double max;
	private final double deltaMin;
	private final double deltaMax;

	private double value;
	private double delta;
	private AvtFeedback lastFeedback = AvtFeedback.GOOD;

	/**
	 * Creates an unbounded AVT with the default parameters.
	 *
	 * @param value        Initial value. Must be finite.
	 * @param initialDelta Initial step. Must be finite and strictly positive.
	 * @throws IllegalArgumentException if a parameter is invalid.
	 */
	public Avt(double value, double initialDelta) {
		this(builder(value, initialDelta));
	}

	private Avt(Builder b) {
		requireFinite(b.value, "value");
		if (!(b.initialDelta > 0) || !Double.isFinite(b.initialDelta)) {
			throw new IllegalArgumentException("initialDelta must be finite and > 0, got " + b.initialDelta);
		}
		if (Double.isNaN(b.min) || Double.isNaN(b.max) || !(b.min < b.max)) {
			throw new IllegalArgumentException("min must be < max, got [" + b.min + ", " + b.max + "]");
		}
		if (b.value < b.min || b.value > b.max) {
			throw new IllegalArgumentException(
					"value " + b.value + " is outside [" + b.min + ", " + b.max + "]");
		}
		if (!(b.acceleration > 1) || !Double.isFinite(b.acceleration)) {
			throw new IllegalArgumentException("acceleration must be finite and > 1, got " + b.acceleration);
		}
		if (!(b.deceleration > 0 && b.deceleration < 1)) {
			throw new IllegalArgumentException("deceleration must be in ]0, 1[, got " + b.deceleration);
		}
		double rho = AvtConvergence.contractionFactor(b.acceleration, b.deceleration);
		if (!(rho < 1)) {
			throw new IllegalArgumentException("acceleration " + b.acceleration + " and deceleration "
					+ b.deceleration + " give a contraction factor of " + rho
					+ " >= 1: convergence is not guaranteed (see docs/convergence.md)");
		}

		double dMax = b.deltaMax != null ? b.deltaMax
				: (Double.isFinite(b.max - b.min) ? b.max - b.min : Double.POSITIVE_INFINITY);
		double dMin = b.deltaMin != null ? b.deltaMin
				: Math.min(b.initialDelta * DEFAULT_DELTA_MIN_RATIO, dMax);
		if (!(dMin > 0) || !Double.isFinite(dMin) || Double.isNaN(dMax) || dMin > dMax) {
			throw new IllegalArgumentException(
					"delta bounds must satisfy 0 < deltaMin <= deltaMax, got [" + dMin + ", " + dMax + "]");
		}

		this.acceleration = b.acceleration;
		this.deceleration = b.deceleration;
		this.min = b.min;
		this.max = b.max;
		this.deltaMin = dMin;
		this.deltaMax = dMax;
		this.value = b.value;
		this.delta = clampDelta(b.initialDelta);
	}

	/**
	 * Starts building an AVT with custom bounds or factors.
	 *
	 * @param value        Initial value.
	 * @param initialDelta Initial step.
	 * @return A builder.
	 */
	public static Builder builder(double value, double initialDelta) {
		return new Builder(value, initialDelta);
	}

	/**
	 * Updates the current value according to the feedback.
	 *
	 * @param f Current feedback.
	 */
	public synchronized void update(AvtFeedback f) {
		Objects.requireNonNull(f, "feedback");
		if (f == AvtFeedback.GOOD) {
			delta = clampDelta(delta * deceleration);
		} else {
			if (f == lastFeedback) {
				delta = clampDelta(delta * acceleration);
			} else if (lastFeedback != AvtFeedback.GOOD) {
				delta = clampDelta(delta * deceleration);
			}
			value = clampValue(f == AvtFeedback.GREATER ? value + delta : value - delta);
		}
		lastFeedback = f;
	}

	/**
	 * @return The current step.
	 */
	public synchronized double getDelta() {
		return delta;
	}

	@Override
	public synchronized double getValue() {
		return value;
	}

	/**
	 * @return The last feedback received ({@link AvtFeedback#GOOD} initially
	 *         and after the value is forced).
	 */
	public synchronized AvtFeedback getLastFeedback() {
		return lastFeedback;
	}

	/**
	 * @return The contraction factor of this tracker's factors, see
	 *         {@link AvtConvergence#contractionFactor(double, double)}. Always
	 *         {@code < 1}.
	 */
	public double getContractionFactor() {
		return AvtConvergence.contractionFactor(acceleration, deceleration);
	}

	/** @return The lower bound of the value. */
	public double getMin() {
		return min;
	}

	/** @return The upper bound of the value. */
	public double getMax() {
		return max;
	}

	/** @return The lower bound of the step. */
	public double getDeltaMin() {
		return deltaMin;
	}

	/** @return The upper bound of the step. */
	public double getDeltaMax() {
		return deltaMax;
	}

	/**
	 * Forces both the value and the step. The feedback history is reset.
	 *
	 * @param value The new value. Must lie within {@code [min, max]}.
	 * @param delta The new step. Must be strictly positive; it is clamped to
	 *              {@code [deltaMin, deltaMax]}.
	 * @throws IllegalArgumentException if a parameter is invalid.
	 */
	public synchronized void updateValue(double value, double delta) {
		checkValue(value);
		if (!(delta > 0) || !Double.isFinite(delta)) {
			throw new IllegalArgumentException("delta must be finite and > 0, got " + delta);
		}
		this.value = value;
		this.delta = clampDelta(delta);
		this.lastFeedback = AvtFeedback.GOOD;
	}

	@Override
	public void increase() {
		update(AvtFeedback.GREATER);
	}

	@Override
	public void decrease() {
		update(AvtFeedback.LOWER);
	}

	/**
	 * Forces the value, keeping the current step. The feedback history is
	 * reset.
	 *
	 * @param value The new value. Must lie within {@code [min, max]}.
	 * @throws IllegalArgumentException if the value is invalid.
	 */
	@Override
	public synchronized void setValue(double value) {
		checkValue(value);
		this.value = value;
		this.lastFeedback = AvtFeedback.GOOD;
	}

	@Override
	public void confirm() {
		update(AvtFeedback.GOOD);
	}

	@Override
	public synchronized String toString() {
		return "Avt[value=" + value + ", delta=" + delta + ", last=" + lastFeedback + "]";
	}

	private void checkValue(double v) {
		requireFinite(v, "value");
		if (v < min || v > max) {
			throw new IllegalArgumentException("value " + v + " is outside [" + min + ", " + max + "]");
		}
	}

	private double clampValue(double v) {
		return Math.max(min, Math.min(max, v));
	}

	private double clampDelta(double d) {
		return Math.max(deltaMin, Math.min(deltaMax, d));
	}

	private static void requireFinite(double v, String name) {
		if (!Double.isFinite(v)) {
			throw new IllegalArgumentException(name + " must be finite, got " + v);
		}
	}

	/**
	 * Builder for {@link Avt}. Unset parameters take their default value:
	 * unbounded value, acceleration {@value Avt#DEFAULT_ACCELERATION},
	 * deceleration 1/3, {@code deltaMax = max - min} (or infinity) and
	 * {@code deltaMin = initialDelta * }{@value Avt#DEFAULT_DELTA_MIN_RATIO}.
	 */
	public static final class Builder {
		private final double value;
		private final double initialDelta;
		private double min = Double.NEGATIVE_INFINITY;
		private double max = Double.POSITIVE_INFINITY;
		private Double deltaMin;
		private Double deltaMax;
		private double acceleration = DEFAULT_ACCELERATION;
		private double deceleration = DEFAULT_DECELERATION;

		private Builder(double value, double initialDelta) {
			this.value = value;
			this.initialDelta = initialDelta;
		}

		/**
		 * @param min Lower bound of the value.
		 * @param max Upper bound of the value.
		 * @return This builder.
		 */
		public Builder bounds(double min, double max) {
			this.min = min;
			this.max = max;
			return this;
		}

		/**
		 * @param deltaMin Lower bound of the step, strictly positive. It is
		 *                 also the best precision the tracker can reach.
		 * @param deltaMax Upper bound of the step.
		 * @return This builder.
		 */
		public Builder deltaBounds(double deltaMin, double deltaMax) {
			this.deltaMin = deltaMin;
			this.deltaMax = deltaMax;
			return this;
		}

		/**
		 * @param acceleration Factor applied to the step after two feedbacks in
		 *                     the same direction. Must be &gt; 1.
		 * @return This builder.
		 */
		public Builder acceleration(double acceleration) {
			this.acceleration = acceleration;
			return this;
		}

		/**
		 * @param deceleration Factor applied to the step after a reversal or a
		 *                     confirmation. Must be in ]0, 1[. Together with the
		 *                     acceleration, it must give a contraction factor
		 *                     {@code < 1}, see {@link AvtConvergence}; a sufficient
		 *                     condition is {@code acceleration + deceleration <= 2}.
		 * @return This builder.
		 */
		public Builder deceleration(double deceleration) {
			this.deceleration = deceleration;
			return this;
		}

		/**
		 * @return A new AVT.
		 * @throws IllegalArgumentException if a parameter is invalid.
		 */
		public Avt build() {
			return new Avt(this);
		}
	}
}
