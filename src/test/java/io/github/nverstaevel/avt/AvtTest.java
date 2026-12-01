package io.github.nverstaevel.avt;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.ObjectInputStream;
import java.io.ObjectOutputStream;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

class AvtTest {

	private static final double EPS = 1e-12;

	/** Drives the AVT towards {@code target}; returns the number of steps used. */
	private static int track(Avt avt, double target, double tolerance, int maxSteps) {
		for (int i = 0; i < maxSteps; i++) {
			double v = avt.getValue();
			if (Math.abs(v - target) < tolerance) {
				return i;
			}
			avt.update(v < target ? AvtFeedback.GREATER : AvtFeedback.LOWER);
		}
		return maxSteps;
	}

	@Test
	void followsTheOriginalUpdateRule() {
		Avt avt = new Avt(0, 1);
		avt.increase(); // GOOD -> GREATER: step unchanged
		assertEquals(1, avt.getValue(), EPS);
		assertEquals(1, avt.getDelta(), EPS);
		avt.increase(); // same direction: x2
		assertEquals(3, avt.getValue(), EPS);
		assertEquals(2, avt.getDelta(), EPS);
		avt.decrease(); // reversal: /3
		assertEquals(3 - 2.0 / 3, avt.getValue(), EPS);
		assertEquals(2.0 / 3, avt.getDelta(), EPS);
		avt.confirm(); // GOOD: /3, value unchanged
		assertEquals(3 - 2.0 / 3, avt.getValue(), EPS);
		assertEquals(2.0 / 9, avt.getDelta(), EPS);
		assertEquals(AvtFeedback.GOOD, avt.getLastFeedback());
	}

	@ParameterizedTest
	@ValueSource(doubles = { 0.73, -5, 100, 1e6 })
	void convergesToTarget(double target) {
		Avt avt = new Avt(0, 1);
		assertTrue(track(avt, target, 1e-3, 200) < 200, "did not converge to " + target);
	}

	@Test
	void stepNeverCollapsesToZero() {
		Avt avt = new Avt(0, 1);
		for (int i = 0; i < 10_000; i++) {
			avt.confirm();
		}
		assertEquals(1e-6, avt.getDelta(), EPS);
		// The tracker can still reach a new, distant target.
		assertTrue(track(avt, 50, 1e-3, 200) < 200);
	}

	@Test
	void valueStaysWithinBounds() {
		Avt avt = Avt.builder(5, 1).bounds(0, 10).build();
		for (int i = 0; i < 50; i++) {
			avt.increase();
			assertTrue(avt.getValue() <= 10);
			assertTrue(avt.getDelta() <= avt.getDeltaMax());
		}
		assertEquals(10, avt.getValue(), EPS);
		assertEquals(10, avt.getDeltaMax(), EPS);
		for (int i = 0; i < 50; i++) {
			avt.decrease();
		}
		assertEquals(0, avt.getValue(), EPS);
	}

	@Test
	void customDeltaBoundsAndFactors() {
		Avt avt = Avt.builder(0, 1).deltaBounds(0.5, 4).acceleration(3).deceleration(0.25).build();
		assertEquals(0.75, avt.getContractionFactor(), EPS);
		avt.increase();
		avt.increase(); // 1 * 3
		assertEquals(3, avt.getDelta(), EPS);
		avt.increase(); // 9, capped to 4
		assertEquals(4, avt.getDelta(), EPS);
		avt.confirm(); // 4 -> 1
		avt.confirm(); // 0.25, raised to deltaMin
		avt.confirm(); // stays at deltaMin
		assertEquals(0.5, avt.getDelta(), EPS);
	}

	@Test
	void initialDeltaIsClampedToDeltaBounds() {
		Avt avt = Avt.builder(0, 100).bounds(-1, 1).build();
		assertEquals(2, avt.getDelta(), EPS);
	}

	@Test
	void forcingTheValueResetsHistory() {
		Avt avt = new Avt(0, 1);
		avt.increase();
		avt.increase();
		avt.setValue(0);
		assertEquals(AvtFeedback.GOOD, avt.getLastFeedback());
		avt.increase(); // no acceleration right after a forced value
		assertEquals(2, avt.getValue(), EPS);
		assertEquals(2, avt.getDelta(), EPS);

		avt.updateValue(10, 0.5);
		avt.decrease();
		assertEquals(9.5, avt.getValue(), EPS);
	}

	@Test
	void rejectsInvalidParameters() {
		assertThrows(IllegalArgumentException.class, () -> new Avt(0, 0));
		assertThrows(IllegalArgumentException.class, () -> new Avt(0, -1));
		assertThrows(IllegalArgumentException.class, () -> new Avt(Double.NaN, 1));
		assertThrows(IllegalArgumentException.class, () -> new Avt(0, Double.POSITIVE_INFINITY));
		assertThrows(IllegalArgumentException.class, () -> Avt.builder(0, 1).bounds(1, 1).build());
		assertThrows(IllegalArgumentException.class, () -> Avt.builder(5, 1).bounds(0, 1).build());
		assertThrows(IllegalArgumentException.class, () -> Avt.builder(0, 1).acceleration(1).build());
		assertThrows(IllegalArgumentException.class, () -> Avt.builder(0, 1).deceleration(1).build());
		assertThrows(IllegalArgumentException.class, () -> Avt.builder(0, 1).deceleration(0).build());
		assertThrows(IllegalArgumentException.class, () -> Avt.builder(0, 1).deltaBounds(0, 1).build());
		assertThrows(IllegalArgumentException.class, () -> Avt.builder(0, 1).deltaBounds(2, 1).build());

		Avt avt = Avt.builder(0, 1).bounds(-1, 1).build();
		assertThrows(IllegalArgumentException.class, () -> avt.setValue(2));
		assertThrows(IllegalArgumentException.class, () -> avt.updateValue(0, -1));
		assertThrows(NullPointerException.class, () -> avt.update(null));
	}

	@Test
	void survivesSerialization() throws Exception {
		Avt avt = Avt.builder(1, 1).bounds(0, 10).build();
		avt.increase();
		avt.increase();

		ByteArrayOutputStream bytes = new ByteArrayOutputStream();
		try (ObjectOutputStream out = new ObjectOutputStream(bytes)) {
			out.writeObject(avt);
		}
		Avt copy;
		try (ObjectInputStream in = new ObjectInputStream(new ByteArrayInputStream(bytes.toByteArray()))) {
			copy = (Avt) in.readObject();
		}
		assertEquals(avt.getValue(), copy.getValue(), EPS);
		assertEquals(avt.getDelta(), copy.getDelta(), EPS);
		assertEquals(avt.getLastFeedback(), copy.getLastFeedback());
		assertEquals(avt.getMax(), copy.getMax(), EPS);
	}

	@Test
	void feedbackLabels() {
		assertEquals("Greater", AvtFeedback.GREATER.toString());
		assertEquals("Lower", AvtFeedback.LOWER.toString());
		assertEquals("Good", AvtFeedback.GOOD.toString());
	}
}
