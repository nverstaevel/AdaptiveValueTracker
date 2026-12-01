package io.github.nverstaevel.avt;

/**
 * Feedbacks for {@link Avt}.
 *
 * @author Verstaevel Nicolas - nicolas.a.verstaevel@sogeti.com
 * @since 02/2015
 */
public enum AvtFeedback {
	/**
	 * The searched value is greater than the current value.
	 */
	GREATER("Greater"),
	/**
	 * The searched value is lower than the current value.
	 */
	LOWER("Lower"),
	/**
	 * The current value is right.
	 */
	GOOD("Good");

	private final String label;

	AvtFeedback(String label) {
		this.label = label;
	}

	@Override
	public String toString() {
		return label;
	}
}
