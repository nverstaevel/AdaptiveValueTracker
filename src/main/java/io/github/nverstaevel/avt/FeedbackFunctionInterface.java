package io.github.nverstaevel.avt;

/**
 * A value that is adjusted from qualitative feedback only: "increase",
 * "decrease" or "this is right".
 */
public interface FeedbackFunctionInterface {

	/**
	 * Get the current value.
	 *
	 * @return The current value.
	 */
	double getValue();

	/**
	 * Feedback: the searched value is greater than the current value.
	 */
	void increase();

	/**
	 * Feedback: the searched value is lower than the current value.
	 */
	void decrease();

	/**
	 * Force the current value.
	 *
	 * @param value The value to be set.
	 */
	void setValue(double value);

	/**
	 * Feedback: the current value is right.
	 */
	void confirm();
}
