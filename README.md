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

## Convergence

For a fixed target and exact feedback, the tracker provably converges, with
an explicit bound on the number of feedbacks: with the default factors the
error is multiplied by at most 2/3 every two feedbacks. Acceleration `a` and
deceleration `d` must give a contraction factor `rho < 1` (a sufficient
condition is `a + d <= 2`); other factors are rejected, as some of them make
the tracker oscillate or diverge. `AvtConvergence` computes `rho` and the
bound. Proofs and limits: [docs/convergence.md](docs/convergence.md); the
proof is machine-checked in Lean 4 ([lean/](lean/)).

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

## License

MIT, see [LICENSE](LICENSE).
