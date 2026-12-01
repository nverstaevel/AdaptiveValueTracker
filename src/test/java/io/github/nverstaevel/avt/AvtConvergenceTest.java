package io.github.nverstaevel.avt;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.Random;

import org.junit.jupiter.api.Test;

/** Checks the results of docs/convergence.md against the implementation. */
class AvtConvergenceTest {

	@Test
	void defaultFactors() {
		assertEquals(2, AvtConvergence.cycleLength(2, 1.0 / 3));
		assertEquals(2.0 / 3, AvtConvergence.contractionFactor(2, 1.0 / 3), 1e-12);
		assertEquals(2.0 / 3, new Avt(0, 1).getContractionFactor(), 1e-12);
	}

	@Test
	void rpropFactors() {
		assertEquals(2, AvtConvergence.cycleLength(1.2, 0.5));
		assertEquals(0.6, AvtConvergence.contractionFactor(1.2, 0.5), 1e-12);
	}

	@Test
	void cycleLengthIsMinimal() {
		Random rnd = new Random(7);
		for (int i = 0; i < 10_000; i++) {
			double a = 1.01 + 5 * rnd.nextDouble();
			double d = 0.01 + 0.98 * rnd.nextDouble();
			int k = AvtConvergence.cycleLength(a, d);
			assertTrue(k >= 2, "Lemma 0");
			assertTrue(d * (Math.pow(a, k) - 1) / (a - 1) >= 1 - 1e-12);
			assertTrue(d * (Math.pow(a, k - 1) - 1) / (a - 1) < 1);
		}
	}

	@Test
	void sumAtMostTwoIsSufficient() {
		for (double a = 1.01; a < 2; a += 0.01) {
			for (double d = 0.01; d <= 2 - a && d < 1; d += 0.01) {
				assertTrue(AvtConvergence.contractionFactor(a, d) < 1, a + ", " + d);
			}
		}
	}

	@Test
	void factorsWithoutGuaranteeAreRejected() {
		// rho = 1: the documented counterexample (a = 2, d = 1/2) cycles forever.
		assertEquals(1.0, AvtConvergence.contractionFactor(2, 0.5), 1e-12);
		assertThrows(IllegalArgumentException.class,
				() -> Avt.builder(0, 1).acceleration(2).deceleration(0.5).build());
		assertThrows(IllegalArgumentException.class,
				() -> Avt.builder(0, 1).acceleration(3).deceleration(0.5).build());
		assertThrows(IllegalArgumentException.class,
				() -> Avt.builder(0, 1).acceleration(4).deceleration(0.9).build());
		assertThrows(IllegalArgumentException.class, () -> AvtConvergence.stepBound(2, 0.5, 1, 10, 1e-3));
	}

	@Test
	void defaultBoundExample() {
		// D = 1e6, delta0 = 1, eps = 1e-3: 20 + 2 * 52 = 124
		assertEquals(124, AvtConvergence.stepBound(2, 1.0 / 3, 1, 1e6, 1e-3));
		assertEquals(0, AvtConvergence.stepBound(2, 1.0 / 3, 1, 1e-4, 1e-3));
	}

	/**
	 * Theorem of docs/convergence.md: for random factors with rho < 1, random
	 * targets, initial steps and precisions, the error is below epsilon for every
	 * feedback from N(epsilon) on.
	 */
	@Test
	void boundHoldsOnRandomCases() {
		Random rnd = new Random(42);
		int checked = 0;
		while (checked < 3_000) {
			double a = 1.05 + 4 * rnd.nextDouble();
			double d = 0.05 + 0.9 * rnd.nextDouble();
			if (AvtConvergence.contractionFactor(a, d) > 0.95) {
				continue; // keeps bounds, hence the test, short
			}
			double delta0 = Math.pow(10, -3 + 6 * rnd.nextDouble());
			double distance = Math.pow(10, -3 + 9 * rnd.nextDouble());
			double target = rnd.nextBoolean() ? distance : -distance;
			double eps = Math.max(distance, 1) * Math.pow(10, -8 + 7 * rnd.nextDouble());
			if (eps > distance) {
				continue;
			}
			long bound = AvtConvergence.stepBound(a, d, delta0, distance, eps);
			Avt avt = Avt.builder(0, delta0)
					.deltaBounds(Math.min(d * eps, delta0), Double.POSITIVE_INFINITY)
					.acceleration(a).deceleration(d).build();
			for (long n = 0; n <= bound + 50; n++) {
				double error = target - avt.getValue();
				if (n >= bound) {
					assertTrue(Math.abs(error) < eps, String.format(
							"a=%s d=%s delta0=%s target=%s eps=%s: error %s after %d >= N=%d feedbacks",
							a, d, delta0, target, eps, error, n, bound));
				}
				avt.update(error > 0 ? AvtFeedback.GREATER : error < 0 ? AvtFeedback.LOWER : AvtFeedback.GOOD);
			}
			checked++;
		}
	}
}
