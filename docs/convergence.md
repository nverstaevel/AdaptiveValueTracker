# Convergence of the Adaptive Value Tracker

This note proves that the AVT reaches any precision $\varepsilon$ on a fixed
target with exact feedback, gives an explicit bound on the number of feedbacks
needed, and characterises the acceleration / deceleration factors for which
this holds. `Avt` and `AvtConvergence` implement the resulting checks.

## 1. Model

The tracker holds a value $x_n$, a step $\delta_n > 0$ and the direction of
the last move $\sigma_n \in \{-1, 0, +1\}$ ($0$ means `GOOD`, the initial
state). Let $a > 1$ be the acceleration and $d \in (0, 1)$ the deceleration.
On a directional feedback $f \in \{-1, +1\}$ (`LOWER`, `GREATER`):

$$
\delta_{n+1} =
\begin{cases}
a\,\delta_n & \text{if } f = \sigma_n \\
d\,\delta_n & \text{if } f = -\sigma_n \\
\delta_n    & \text{if } \sigma_n = 0
\end{cases}
\qquad
x_{n+1} = x_n + f\,\delta_{n+1}, \qquad \sigma_{n+1} = f.
$$

**Hypotheses.**

- **(H1) Fixed target** $x^{\star}$.
- **(H2) Exact feedback**: while $x_n \neq x^{\star}$, the feedback is
  $f = \operatorname{sign}(x^{\star} - x_n)$. If $x_n = x^{\star}$ the feedback is
  `GOOD` and the value no longer moves.
- **(H3) No step clamping** during the run (see §5 for the clamped case).

Write $e_n = |x^{\star} - x_n|$ for the error, $D = e_0$, $\delta_0$ for the
initial step, and assume $\sigma_0 = 0$ (true after construction and after
`setValue` / `updateValue`).

## 2. Two constants

$$
G_k = \frac{a^k - 1}{a - 1} = 1 + a + \dots + a^{k-1}
$$

is the distance covered by $k$ consecutive steps starting from a step of $1$.

**Cycle length.** $k^{\star} = \min\{k \ge 1 : d\,G_k \ge 1\}$, i.e. the smallest
$k$ with $a^k \ge 1 + (a-1)/d$.

**Contraction factor.** $\rho = d\,a^{k^{\star}-1}$.

**Lemma 0.** $k^{\star} \ge 2$.
*Proof.* $d\,G_1 = d < 1$. ∎

## 3. Results

**Lemma 1 (first overshoot).** Let
$k_0 = \min\{k \ge 1 : \delta_0 G_k \ge D\} = \lceil \log_a(1 + (a-1)D/\delta_0) \rceil$.
For $n \le k_0$ the moves all go towards $x^{\star}$, the error decreases, and after
move $k_0$ either $x_{k_0} = x^{\star}$, or the target has just been passed with

$$
e_{k_0} < s_0 := \delta_{k_0} = a^{k_0 - 1}\delta_0 < \delta_0 + (a-1)D .
$$

*Proof.* Starting from $\sigma_0 = 0$, the first step is $\delta_0$, and every
following move in the same direction multiplies it by $a$: after $k$ moves
towards the target the tracker has covered $\delta_0 G_k$. By minimality of
$k_0$, before move $k_0$ the remaining distance $r = D - \delta_0 G_{k_0-1}$
satisfies $0 < r \le s_0$, so after it $e_{k_0} = s_0 - r \in [0, s_0)$. Again
by minimality, $\delta_0 G_{k_0-1} < D$, i.e. $a^{k_0-1} < 1 + (a-1)D/\delta_0$,
which gives the bound on $s_0$. ∎

**Lemma 2 (one cycle).** Suppose that right after a move of step $s$ the
target has been passed, with error $e < s$. Then after at most $k^{\star}$ further
moves, either the target is hit exactly or it is passed again, with a step
$s' \le \rho\,s$ and an error $e' < s'$. In between, the error never exceeds $e$.

*Proof.* The next feedback is opposite to the last move, so the step becomes
$d s$; each following move in the same direction multiplies it by $a$. After
$k$ moves of the cycle the tracker has covered $d s\,G_k$ towards the target.
Let $k$ be the first index with $d s\,G_k \ge e$. Since $e < s \le d s\,G_{k^{\star}}$,
we have $k \le k^{\star}$. Before that move the error is positive and decreasing,
hence $\le e$. The overshooting step is $s' = a^{k-1} d\,s \le a^{k^{\star}-1} d\,s = \rho\,s$,
and, as in Lemma 1, the error after it is $e' = s' - r$ with $0 < r \le s'$,
so $e' \in [0, s')$. ∎

**Theorem (convergence and bound).** Assume (H1)–(H3) and $\rho < 1$. Let
$s_0$ be as in Lemma 1. For every $j \ge 0$ and every
$n \ge k_0 + k^{\star} j$:

$$
e_n < \rho^{\,j} s_0 .
$$

Consequently, for every $\varepsilon \in (0, D]$ the error stays below
$\varepsilon$ for all $n \ge N(\varepsilon)$, where

$$
N(\varepsilon) = k_0 + k^{\star} \left\lceil \log_{1/\rho} \frac{\delta_0 + (a-1)D}{\varepsilon} \right\rceil .
$$

*Proof.* After Lemma 1 the hypothesis of Lemma 2 holds with $s = s_0$. Applying
Lemma 2 repeatedly gives cycles $1, 2, \dots$ whose overshooting steps satisfy
$s_j \le \rho^j s_0$, and cycle $j$ ends after at most $k_0 + k^{\star} j$ moves.
After the end of cycle $j$, the error is $< s_j$ at that moment, then never
exceeds that value during cycle $j+1$, and ends cycle $j+1$ below
$s_{j+1} \le \rho s_j$. By induction, $e_n < \rho^j s_0$ for all $n$ after the
end of cycle $j$. If the target is hit exactly, the error is $0$ from then on
by (H2). The bound on $N(\varepsilon)$ follows by choosing the smallest $j$
with $\rho^j (\delta_0 + (a-1)D) \le \varepsilon$. ∎

**Corollary (default factors).** For $a = 2$, $d = 1/3$:
$G_2 = 3$, so $k^{\star} = 2$ and $\rho = 2/3$. The error is at least multiplied by
$2/3$ every two feedbacks, and

$$
N(\varepsilon) \le \left\lceil \log_2\left(1 + \frac{D}{\delta_0}\right) \right\rceil
+ 2 \left\lceil \log_{3/2} \frac{\delta_0 + D}{\varepsilon} \right\rceil .
$$

For example $D = 10^6$, $\delta_0 = 1$, $\varepsilon = 10^{-3}$ gives
$N \le 20 + 2 \cdot 52 = 124$ (59 feedbacks are needed in practice).

**Proposition (simple sufficient condition).** If $a + d \le 2$ then $\rho < 1$.

*Proof.* By minimality of $k^{\star} \ge 2$, $d\,G_{k^{\star}-1} < 1$, i.e.
$a^{k^{\star}-1} < 1 + (a-1)/d$. Hence $\rho = d\,a^{k^{\star}-1} < d + a - 1 \le 1$. ∎

The condition is sufficient, not necessary: the default factors have
$a + d = 7/3$ but $\rho = 2/3$. Rprop's factors ($a = 1.2$, $d = 0.5$) give
$k^{\star} = 2$, $\rho = 0.6$.

## 4. When $\rho \ge 1$

**Proposition (counterexample at $\rho = 1$).** With $a = 2$, $d = 1/2$
($k^{\star} = 2$, $\rho = 1$), $\delta_0 = 1$, $x_0 = 0$ and $x^{\star} = 1/10$, the
tracker never gets closer than $1/10$ to the target.

*Proof.* The errors after each move are
$9/10,\ 2/5,\ 3/5,\ 1/10,\ 9/10, \dots$ with steps $1, 1/2, 1, 1/2, 1, \dots$:
after four moves the state (value, step, last direction) is back to the one
after the first move, so the sequence is periodic. ∎

For $\rho > 1$ we have no proof of divergence, but numerically the tracker
almost never converges: over 15,948 random pairs $(a, d)$ with $\rho \ge 1$,
15,760 did not reach $10^{-6}$ within 5,000 feedbacks, and the error typically
grows without bound (e.g. $a = 3$, $d = 1/2$: error above $10^{26}$ after 400
feedbacks for a target at 100). `Avt` therefore rejects factors with
$\rho \ge 1$.

## 5. Scope and limits

- **Tightness.** Over 51,010 random cases ($a \in [1.05, 5]$,
  $d \in [0.05, 0.95]$ with $\rho < 1$, $D$ from $10^{-4}$ to $10^7$), the bound
  always held, and the largest ratio observed between the actual number of
  feedbacks and $N(\varepsilon)$ was $0.98$.
- **Value bounds** $[min, max]$ containing $x^{\star}$ do not affect the result: a
  move can only be clamped when it passes the target, and clamping then only
  reduces the overshoot, so $e' < s'$ still holds.
- **Step bounds.** (H3) holds whenever
  $\delta_{min} \le d\,\varepsilon$ and $\delta_{max} \ge \delta_0 + (a-1)D$:
  before convergence every cycle starts from $s_j > e_j \ge \varepsilon$, so no
  step is smaller than $d\,\varepsilon$, and no step exceeds $s_0$. A smaller
  $\delta_{max}$ only slows the first phase: inside a cycle a step clamped to
  $\delta_{max} \ge s > e$ passes the target at once and still satisfies
  $s' \le \rho s$. $\delta_{min}$ sets the best reachable precision, of the
  order of $\delta_{min}$.
- **Floating point.** The proof is over the reals. The implementation computes
  $k^{\star}$ with a relative tolerance of $10^{-12}$ so that exact boundary cases
  such as $d\,G_2 = 1$ for the default factors are not lost to rounding.
- **Not covered**: noisy feedback (one wrong feedback can shrink the step far
  from the target) and moving targets. Both need a different, probabilistic or
  tracking-error, analysis.

## 6. Machine-checked proof (Lean 4)

[`lean/AvtProof/Convergence.lean`](../lean/AvtProof/Convergence.lean) checks
the results above with Lean 4 and Mathlib. `step` models `Avt.update` over the
reals for a fixed target with exact feedback (`GOOD` exactly when $x = t$),
without step clamping.

| Result | Lean |
|---|---|
| $(a-1)G_k = a^k - 1$ | `G_mul` |
| Lemma 0 ($k^{\star} \ge 2$) | `cycle_length_ge_two` |
| Lemma 1 (first overshoot) | `first_phase`, `first_step_bound` |
| Lemma 2 (one cycle) | `approach`, `cycle` |
| Theorem | `stays_below`, `passed_after`, `convergence` |
| Corollary (default factors) | `default_factors`, `convergence_default` |
| $a + d \le 2 \Rightarrow \rho < 1$ | `rho_lt_one_of_sum_le_two` |
| Counterexample at $\rho = 1$ | `counterexample` |

`convergence` holds for any $K \ge 1$ with $d\,G_K \ge 1$ and
$d\,a^{K-1} < 1$, and any $k_0 \ge 1$ with $D \le \delta_0 G_{k_0}$; the
minimal choices give $k^{\star}$ and the bound of Lemma 1. The theorems depend
only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Not checked by Lean: the closed form of $N(\varepsilon)$ with logarithms (it
follows from choosing $j$), the remarks of §5 (clamping, floating point), and
the numerical observations for $\rho > 1$.

To check the proof (downloads Mathlib's precompiled cache, about 5 GB):

```bash
cd lean
lake exe cache get
lake build
```
