package io.github.nverstaevel.avt;

/**
 * Convergence constants of the AVT update rule, for a fixed target and exact
 * feedback. See {@code docs/convergence.md} for the proofs.
 * <p>
 * With acceleration {@code a} and deceleration {@code d}:
 * <ul>
 * <li>{@link #cycleLength(double, double) k*} is the maximum number of moves
 * between two consecutive overshoots of the target;</li>
 * <li>{@link #contractionFactor(double, double) rho = d * a^(k*-1)} bounds the
 * ratio between two consecutive overshooting steps. The tracker provably
 * converges when {@code rho < 1}; with {@code rho = 1} some runs never
 * converge, and with {@code rho > 1} the error usually grows without bound.</li>
 * </ul>
 */
public final class AvtConvergence {

	/**
	 * Relative tolerance used when comparing {@code d * G_k} to 1, so that exact
	 * boundary cases (such as {@code d * G_2 = 1} for the default factors) are not
	 * lost to rounding.
	 */
	static final double TOLERANCE = 1e-12;

	private AvtConvergence() {
	}

	/**
	 * Maximum number of moves between two consecutive overshoots:
	 * the smallest {@code k >= 1} with {@code d * (a^k - 1) / (a - 1) >= 1}.
	 *
	 * @param a Acceleration, {@code > 1}.
	 * @param d Deceleration, in {@code ]0, 1[}.
	 * @return {@code k*}, always {@code >= 2}.
	 */
	public static int cycleLength(double a, double d) {
		checkFactors(a, d);
		return smallestK(a, 1.0 / d, 1 - TOLERANCE);
	}

	/**
	 * Contraction factor {@code rho = d * a^(k*-1)}. When {@code rho < 1}, the
	 * error on a fixed target is multiplied by at most {@code rho} every
	 * {@code k*} feedbacks.
	 *
	 * @param a Acceleration, {@code > 1}.
	 * @param d Deceleration, in {@code ]0, 1[}.
	 * @return {@code rho}, possibly infinite for extreme factors.
	 */
	public static double contractionFactor(double a, double d) {
		return d * Math.pow(a, cycleLength(a, d) - 1);
	}

	/**
	 * Upper bound on the number of feedbacks after which the error stays below
	 * {@code epsilon}, for a fixed target at distance {@code distance} from the
	 * initial value, exact feedback, and no step clamping
	 * ({@code deltaMin <= d * epsilon},
	 * {@code deltaMax >= initialDelta + (a - 1) * distance}).
	 *
	 * @param a            Acceleration, {@code > 1}.
	 * @param d            Deceleration, in {@code ]0, 1[}, with {@code rho < 1}.
	 * @param initialDelta Initial step, {@code > 0}.
	 * @param distance     Initial distance to the target, {@code >= 0}.
	 * @param epsilon      Target precision, {@code > 0}.
	 * @return The bound {@code N(epsilon)}.
	 * @throws IllegalArgumentException if a parameter is invalid or
	 *                                  {@code rho >= 1}.
	 */
	public static long stepBound(double a, double d, double initialDelta, double distance, double epsilon) {
		double rho = contractionFactor(a, d);
		if (!(rho < 1)) {
			throw new IllegalArgumentException("no bound: contraction factor " + rho + " >= 1");
		}
		if (!(initialDelta > 0) || !(distance >= 0) || !(epsilon > 0)
				|| !Double.isFinite(initialDelta) || !Double.isFinite(distance)) {
			throw new IllegalArgumentException("invalid initialDelta, distance or epsilon");
		}
		if (distance < epsilon) {
			return 0;
		}
		long k0 = smallestK(a, distance / initialDelta, 1.0);
		double s0 = initialDelta + (a - 1) * distance;
		long cycles = (long) Math.max(0, Math.ceil(Math.log(s0 / epsilon) / Math.log(1 / rho)));
		return k0 + cycleLength(a, d) * cycles;
	}

	/** Smallest k >= 1 with (a^k - 1) / (a - 1) >= target * factor. */
	private static int smallestK(double a, double target, double factor) {
		double goal = target * factor;
		int k = (int) Math.max(1, Math.ceil(Math.log1p((a - 1) * goal) / Math.log(a)));
		while (k > 1 && geometricSum(a, k - 1) >= goal) {
			k--;
		}
		while (geometricSum(a, k) < goal) {
			k++;
		}
		return k;
	}

	private static double geometricSum(double a, int k) {
		return (Math.pow(a, k) - 1) / (a - 1);
	}

	private static void checkFactors(double a, double d) {
		if (!(a > 1) || !Double.isFinite(a)) {
			throw new IllegalArgumentException("acceleration must be finite and > 1, got " + a);
		}
		if (!(d > 0 && d < 1)) {
			throw new IllegalArgumentException("deceleration must be in ]0, 1[, got " + d);
		}
	}
}
