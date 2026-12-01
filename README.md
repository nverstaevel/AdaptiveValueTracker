# Adaptive Value Tracker (AVT)

A small Java library that searches a numeric value using **only qualitative
feedback**: "the right value is *greater*", "the right value is *lower*", or
"this value is *good*". No gradient or error measure is needed.

The AVT comes from the work of Sylvain Lemouzy on self-adaptive interactive
systems built from self-organising multi-agent systems (PhD thesis, in French:
*Systèmes interactifs auto-adaptatifs par systèmes multi-agents
auto-organisateurs : application à la personnalisation de l'accès à
l'information*).

## How it works

The tracker holds a value and a step (`delta`). On each feedback:

| Feedback | Step | Value |
|---|---|---|
| Same direction as the previous one | × acceleration (default 2) | moves by the step |
| Opposite direction to the previous one | × deceleration (default 1/3) | moves by the step |
| First move after `GOOD` | unchanged | moves by the step |
| `GOOD` | × deceleration | unchanged |

The step grows quickly while the target is far away and shrinks once the
tracker overshoots, so it converges in a few dozen steps even when the
target is several orders of magnitude away.

The value stays within `[min, max]` and the step within
`[deltaMin, deltaMax]`. Because `deltaMin` is strictly positive, the tracker
can always move again after many confirmations, for instance when the target
changes.

## Convergence: what is proven

The convergence of the AVT is proven in [docs/convergence.md](docs/convergence.md),
and the proof is **machine-checked in Lean 4 with Mathlib** ([lean/](lean/)).
The Lean model reproduces the update rule of `Avt.update` over the reals.

**Setting.** Fixed target, exact feedback (`GREATER` / `LOWER` / `GOOD`
exactly when the value is below / above / on the target), acceleration `a > 1`,
deceleration `0 < d < 1`, initial step `δ₀`, initial distance `D`.

Two constants drive the result:

- `k*`, the smallest `k` with `a^k ≥ 1 + (a − 1)/d`: the maximum number of
  moves between two consecutive overshoots of the target;
- `ρ = d · a^(k* − 1)`, the contraction factor.

| Result | Status | Lean |
|---|---|---|
| **Convergence**: if `ρ < 1`, after `k₀ + k*·j` feedbacks the error stays below `ρ^j · (δ₀ + (a − 1)·D)` forever, where `k₀ = ⌈log_a(1 + (a − 1)·D/δ₀)⌉` | Machine-checked | `convergence`, `first_step_bound` |
| **Default factors** (`a = 2`, `d = 1/3`): `k* = 2`, `ρ = 2/3`, so the error is multiplied by at most 2/3 every two feedbacks | Machine-checked | `default_factors`, `convergence_default` |
| **Simple criterion**: `a + d ≤ 2` implies `ρ < 1` (e.g. Rprop's 1.2 / 0.5) | Machine-checked | `rho_lt_one_of_sum_le_two` |
| **Counterexample at `ρ = 1`**: with `a = 2`, `d = 1/2`, `δ₀ = 1`, start `0` and target `1/10`, the error never drops below `1/10` | Machine-checked | `counterexample` |
| Bound on the number of feedbacks: `N(ε) = k₀ + k*·⌈log_{1/ρ}((δ₀ + (a − 1)·D)/ε)⌉`; e.g. 124 for `D = 10⁶`, `δ₀ = 1`, `ε = 10⁻³` (59 in practice) | Follows directly from the theorem; written proof | — |
| Value bounds `[min, max]` containing the target, and step bounds with `deltaMin ≤ d·ε`, do not break the result | Written proof | — |
| For `ρ > 1` the tracker usually diverges | Numerical evidence only (15,760 of 15,948 random cases) | — |
| Noisy feedback, moving target, floating-point rounding | **Not covered** | — |

The Lean theorems depend only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) and contain no `sorry`. The bound is also
checked by the Java tests on 3,000 random cases.

**Consequences in the code.** `Avt` rejects factors with `ρ ≥ 1`, since
convergence is then not guaranteed and some of them make the tracker oscillate
or diverge. `AvtConvergence` computes `k*`, `ρ` and `N(ε)`, and
`Avt.getContractionFactor()` returns `ρ`.

## Usage

```java
import io.github.nverstaevel.avt.Avt;
import io.github.nverstaevel.avt.AvtFeedback;

// Unbounded, default parameters
Avt avt = new Avt(0.0, 1.0);

// Or with bounds and custom factors
Avt bounded = Avt.builder(0.5, 0.1)
        .bounds(0.0, 1.0)          // value range
        .deltaBounds(1e-4, 0.5)    // step range; deltaMin is the best precision
        .acceleration(2.0)
        .deceleration(1.0 / 3.0)
        .build();

avt.update(AvtFeedback.GREATER);   // or avt.increase()
avt.update(AvtFeedback.LOWER);     // or avt.decrease()
avt.update(AvtFeedback.GOOD);      // or avt.confirm()
double v = avt.getValue();
```

Default values when not set:

| Parameter | Default |
|---|---|
| `min`, `max` | −∞, +∞ |
| `deltaMax` | `max − min`, or +∞ when unbounded |
| `deltaMin` | `initialDelta × 1e-6` |
| acceleration | 2 |
| deceleration | 1/3 |

Invalid parameters (non-finite values, `delta ≤ 0`, `min ≥ max`, value out of
bounds, `acceleration ≤ 1`, deceleration outside `]0, 1[`, contraction factor
`≥ 1`) raise an
`IllegalArgumentException`. `setValue` and `updateValue` reset the feedback
history, so the next move does not accelerate. Instances are thread-safe.

## Build

Requires Java 11+ and Maven.

```bash
mvn test      # run the tests
mvn package   # build target/adaptive-value-tracker-<version>.jar
```

To check the Lean proof (requires [elan](https://github.com/leanprover/elan);
downloads Mathlib's precompiled cache, about 5 GB):

```bash
cd lean
lake exe cache get
lake build
```

## License

MIT, see [LICENSE](LICENSE).
