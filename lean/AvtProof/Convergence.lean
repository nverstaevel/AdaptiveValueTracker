/-
Machine-checked version of docs/convergence.md.

The AVT update rule of `Avt.update` is modelled over the reals, for a fixed
target `t` and exact feedback: the feedback is `GREATER` when `x < t`,
`LOWER` when `t < x` and `GOOD` when `x = t`.
-/
import Mathlib

namespace AvtProof

noncomputable section

/-- Tracker state: value, step, and last direction (`1`, `-1`, or `0` for `GOOD`). -/
structure St where
  x : ℝ
  δ : ℝ
  σ : ℝ

/-- One feedback, with acceleration `a`, deceleration `d` and target `t`. -/
def step (a d t : ℝ) (s : St) : St :=
  if s.x = t then { x := s.x, δ := d * s.δ, σ := 0 }
  else
    let f : ℝ := if s.x < t then 1 else -1
    let δ' := if s.σ = 0 then s.δ else if f = s.σ then a * s.δ else d * s.δ
    { x := s.x + f * δ', δ := δ', σ := f }

/-- `G a k = 1 + a + ... + a^(k-1)`. -/
def G (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 + a * G a k

lemma G_mul (a : ℝ) (k : ℕ) : (a - 1) * G a k = a ^ k - 1 := by
  induction k with
  | zero => simp [G]
  | succ k ih => simp only [G, pow_succ]; linear_combination a * ih

lemma G_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ G a k := by
  induction k with
  | zero => simp [G]
  | succ k ih => simp only [G]; positivity

lemma G_ge {a : ℝ} (ha : 1 ≤ a) (k : ℕ) : (k : ℝ) ≤ G a k := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
    simp only [G]; push_cast
    have := G_nonneg (by linarith : (0:ℝ) ≤ a) k
    nlinarith

/-- The target has just been passed (error smaller than the last step), or hit. -/
def Core (t : ℝ) (s : St) : Prop :=
  s.x = t ∨ ((s.σ = 1 ∨ s.σ = -1) ∧ 0 < s.σ * (s.x - t) ∧ s.σ * (s.x - t) < s.δ)

/-- `Core` with a bound `B` on the step. -/
def Passed (t B : ℝ) (s : St) : Prop :=
  0 < B ∧ (s.x = t ∨ ((s.σ = 1 ∨ s.σ = -1) ∧ 0 < s.σ * (s.x - t) ∧ s.σ * (s.x - t) < s.δ
    ∧ s.δ ≤ B))

lemma abs_eq_sigma {σ y : ℝ} (hσ : σ = 1 ∨ σ = -1) (hy : 0 ≤ σ * y) : |y| = σ * y := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at *; exact abs_of_nonneg hy
  · simp only [neg_one_mul] at *; exact abs_of_nonpos (by linarith)

lemma sigma_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

/-- Direction chosen by `step` when the target is ahead in direction `σ`. -/
lemma dir_ahead {σ x t : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * (t - x)) :
    (if x < t then (1:ℝ) else -1) = σ := by
  rcases hσ with rfl | rfl
  · rw [ite_eq_left (by linarith)]
  · rw [ite_eq_right (by linarith)]

lemma ne_of_ahead {σ x t : ℝ} (h : 0 < σ * (t - x)) : x ≠ t := by
  intro hx; subst hx; simp at h

variable {a d t : ℝ}

/-- Approaching phase: the target is ahead, at distance `σ (t - x)`, and is
reached within `m` moves of steps `a δ, a² δ, ...`. -/
lemma approach (ha : 0 < a) (m : ℕ) : ∀ s : St, (s.σ = 1 ∨ s.σ = -1) →
    0 < s.σ * (t - s.x) → 0 < s.δ → s.σ * (t - s.x) ≤ a * s.δ * G a m →
    ∃ i, 1 ≤ i ∧ i ≤ m ∧ Core t ((step a d t)^[i] s) ∧
      ((step a d t)^[i] s).δ = a ^ i * s.δ ∧
      ∀ l, l < i → |t - ((step a d t)^[l] s).x| ≤ |t - s.x| := by
  induction m with
  | zero =>
    intro s _ hr hδ hm
    simp [G] at hm; linarith
  | succ m ih =>
    intro s hσ hr hδ hm
    have hx := ne_of_ahead hr
    have hf := dir_ahead hσ hr
    have hσ0 : s.σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hs1 : step a d t s = { x := s.x + s.σ * (a * s.δ), δ := a * s.δ, σ := s.σ } := by
      simp only [step, ite_eq_right hx, hf, ite_eq_right hσ0, ite_true]
    have hss := sigma_sq hσ
    -- distance still to cover after the first move
    have hr1 : s.σ * (t - (s.x + s.σ * (a * s.δ))) = s.σ * (t - s.x) - a * s.δ := by
      linear_combination (-(a * s.δ)) * hss
    rcases lt_trichotomy (s.σ * (t - s.x) - a * s.δ) 0 with hlt | heq | hgt
    · refine ⟨1, le_refl _, by omega, ?_, ?_, ?_⟩
      · right
        simp only [Function.iterate_one, hs1]
        refine ⟨hσ, ?_, ?_⟩
        · nlinarith
        · nlinarith
      · simp [hs1]
      · intro l hl; interval_cases l; simp
    · refine ⟨1, le_refl _, by omega, ?_, ?_, ?_⟩
      · left
        simp only [Function.iterate_one, hs1]
        have : s.σ * (t - (s.x + s.σ * (a * s.δ))) = 0 := by rw [hr1, heq]
        rcases hσ with h | h <;> rw [h] at this ⊢ <;> linarith
      · simp [hs1]
      · intro l hl; interval_cases l; simp
    · set s1 := step a d t s with hs1def
      have h1σ : s1.σ = s.σ := by rw [hs1]
      have h1x : s1.x = s.x + s.σ * (a * s.δ) := by rw [hs1]
      have h1δ : s1.δ = a * s.δ := by rw [hs1]
      have hr1' : 0 < s1.σ * (t - s1.x) := by rw [h1σ, h1x, hr1]; exact hgt
      have hδ1 : 0 < s1.δ := by rw [h1δ]; positivity
      have hm1 : s1.σ * (t - s1.x) ≤ a * s1.δ * G a m := by
        rw [h1σ, h1x, hr1, h1δ]; simp only [G] at hm; nlinarith
      obtain ⟨i, hi1, him, hcore, hδi, herr⟩ := ih s1 (h1σ ▸ hσ) hr1' hδ1 hm1
      refine ⟨i + 1, by omega, by omega, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]; exact hcore
      · rw [Function.iterate_succ_apply, hδi, h1δ]; ring
      · intro l hl
        rcases l with _ | l
        · simp
        · rw [Function.iterate_succ_apply]
          have h := herr l (by omega)
          have e1 : |t - s1.x| = s1.σ * (t - s1.x) := abs_eq_sigma (h1σ ▸ hσ) hr1'.le
          have e0 : |t - s.x| = s.σ * (t - s.x) := abs_eq_sigma hσ hr.le
          rw [e1, h1σ, h1x, hr1] at h
          rw [e0]
          have : 0 < a * s.δ := by positivity
          linarith

/-- One cycle: from a passed state with step bound `B`, the next passed state is
reached within `K` moves, with step bound `ρ B`, and the error stays below `B`. -/
lemma cycle (ha : 1 ≤ a) (hd : 0 < d) {K : ℕ} (hK : 1 ≤ K) (hGK : 1 ≤ d * G a K)
    (hρ : d * a ^ (K - 1) < 1) {B : ℝ} (s : St) (hs : Passed t B s) :
    ∃ k, 1 ≤ k ∧ k ≤ K ∧ Passed t (d * a ^ (K - 1) * B) ((step a d t)^[k] s) ∧
      ∀ l, l ≤ k → |t - ((step a d t)^[l] s).x| < B := by
  obtain ⟨hB, hs⟩ := hs
  have ha0 : 0 < a := by linarith
  have hpow : 1 ≤ a ^ (K - 1) := one_le_pow₀ ha
  have hρ0 : 0 < d * a ^ (K - 1) := by positivity
  have hρB : 0 < d * a ^ (K - 1) * B := by positivity
  have hρBlt : d * a ^ (K - 1) * B < B := by nlinarith
  rcases hs with hx | ⟨hσ, he, heδ, hδB⟩
  · -- target already hit: the value no longer moves
    refine ⟨1, le_refl _, hK, ⟨hρB, Or.inl ?_⟩, ?_⟩
    · simp [step, hx]
    · intro l hl
      interval_cases l <;> simp [step, hx, hB]
  · have hx : s.x ≠ t := by intro h; rw [h] at he; simp at he
    have hσ' : -s.σ = 1 ∨ -s.σ = -1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hback : 0 < -s.σ * (t - s.x) := by linarith
    have hf := dir_ahead hσ' hback
    have hσ0 : s.σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hneq : -s.σ ≠ s.σ := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hs1 : step a d t s = { x := s.x + -s.σ * (d * s.δ), δ := d * s.δ, σ := -s.σ } := by
      simp only [step, ite_eq_right hx, hf, ite_eq_right hσ0, ite_eq_right hneq]
    have hss := sigma_sq hσ
    have hδ : 0 < s.δ := by linarith
    have he0 : |t - s.x| = s.σ * (s.x - t) := by
      rw [abs_sub_comm]; exact abs_eq_sigma hσ he.le
    -- remaining distance after the reversal move
    have hr1 : -s.σ * (t - (s.x + -s.σ * (d * s.δ))) = s.σ * (s.x - t) - d * s.δ := by
      linear_combination (-(d * s.δ)) * hss
    have hdδ : d * s.δ ≤ d * a ^ (K - 1) * B := by
      have : s.δ ≤ a ^ (K - 1) * B := by nlinarith
      nlinarith
    rcases lt_trichotomy (s.σ * (s.x - t) - d * s.δ) 0 with hlt | heq | hgt
    · refine ⟨1, le_refl _, hK, ⟨hρB, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩
      · simp only [Function.iterate_one, hs1]; exact hσ'
      · simp only [Function.iterate_one, hs1]; nlinarith
      · simp only [Function.iterate_one, hs1]; nlinarith
      · simp only [Function.iterate_one, hs1]; exact hdδ
      · intro l hl
        interval_cases l
        · simp only [Function.iterate_zero, id]; rw [he0]; linarith
        · simp only [Function.iterate_one, hs1]
          have e1 : |t - (s.x + -s.σ * (d * s.δ))| =
              -(-s.σ * (t - (s.x + -s.σ * (d * s.δ)))) := by
            rcases hσ' with h | h
            · rw [h] at hr1 ⊢; rw [abs_of_nonpos (by linarith)]; ring
            · rw [h] at hr1 ⊢; rw [abs_of_nonneg (by linarith)]; ring
          rw [e1, hr1]; linarith
    · refine ⟨1, le_refl _, hK, ⟨hρB, Or.inl ?_⟩, ?_⟩
      · simp only [Function.iterate_one, hs1]
        have : -s.σ * (t - (s.x + -s.σ * (d * s.δ))) = 0 := by rw [hr1, heq]
        rcases hσ' with h | h <;> rw [h] at this ⊢ <;> linarith
      · intro l hl
        interval_cases l
        · simp only [Function.iterate_zero, id]; rw [he0]; linarith
        · simp only [Function.iterate_one, hs1]
          have : -s.σ * (t - (s.x + -s.σ * (d * s.δ))) = 0 := by rw [hr1, heq]
          have hx1 : s.x + -s.σ * (d * s.δ) = t := by
            rcases hσ' with h | h <;> rw [h] at this ⊢ <;> linarith
          rw [hx1]; simp [hB]
    · set s1 := step a d t s with hs1def
      have h1σ : s1.σ = -s.σ := by rw [hs1]
      have h1x : s1.x = s.x + -s.σ * (d * s.δ) := by rw [hs1]
      have h1δ : s1.δ = d * s.δ := by rw [hs1]
      have hr1' : 0 < s1.σ * (t - s1.x) := by rw [h1σ, h1x, hr1]; exact hgt
      have hδ1 : 0 < s1.δ := by rw [h1δ]; positivity
      have hGK' : G a K = 1 + a * G a (K - 1) := by
        obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
        simp [G]
      have hm1 : s1.σ * (t - s1.x) ≤ a * s1.δ * G a (K - 1) := by
        rw [h1σ, h1x, hr1, h1δ]
        have : s.δ ≤ d * s.δ * G a K := by nlinarith
        rw [hGK'] at this; nlinarith
      obtain ⟨i, hi1, him, hcore, hδi, herr⟩ :=
        approach (d := d) (t := t) ha0 (K - 1) s1 (h1σ ▸ hσ') hr1' hδ1 hm1
      have hstep : ((step a d t)^[i + 1] s) = (step a d t)^[i] s1 :=
        Function.iterate_succ_apply _ _ _
      have hδbound : a ^ i * (d * s.δ) ≤ d * a ^ (K - 1) * B := by
        have hai : a ^ i ≤ a ^ (K - 1) := pow_le_pow_right₀ ha him
        have : a ^ i * (d * s.δ) ≤ a ^ (K - 1) * (d * s.δ) := by
          apply mul_le_mul_of_nonneg_right hai; positivity
        have : a ^ (K - 1) * (d * s.δ) ≤ a ^ (K - 1) * (d * B) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
        nlinarith
      have e1 : |t - s1.x| = s1.σ * (t - s1.x) := abs_eq_sigma (h1σ ▸ hσ') hr1'.le
      refine ⟨i + 1, by omega, by omega, ⟨hρB, ?_⟩, ?_⟩
      · rw [hstep]
        rcases hcore with h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · refine Or.inr ⟨h1, h2, h3, ?_⟩
          rw [hδi, h1δ]; exact hδbound
      · intro l hl
        rcases l with _ | l
        · simp only [Function.iterate_zero, id]; rw [he0]; linarith
        · rw [Function.iterate_succ_apply]
          rcases Nat.lt_or_ge l i with hli | hli
          · have h := herr l hli
            rw [e1, h1σ, h1x, hr1] at h
            have : 0 < d * s.δ := by positivity
            linarith
          · have hli' : l = i := by omega
            subst hli'
            rcases hcore with h | ⟨h1, h2, h3⟩
            · rw [h]; simp [hB]
            · rw [hδi, h1δ] at h3
              have habs : |t - ((step a d t)^[l] s1).x| =
                  ((step a d t)^[l] s1).σ * (((step a d t)^[l] s1).x - t) := by
                rw [abs_sub_comm]; exact abs_eq_sigma h1 h2.le
              rw [habs]; linarith

variable (ha : 1 ≤ a) (hd : 0 < d) {K : ℕ} (hK : 1 ≤ K) (hGK : 1 ≤ d * G a K)
    (hρ : d * a ^ (K - 1) < 1)
include ha hd hK hGK hρ

/-- Once passed with bound `B`, the error stays below `B` forever. -/
lemma stays_below : ∀ n (s : St) (B : ℝ), Passed t B s →
    |t - ((step a d t)^[n] s).x| < B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s B hs
    obtain ⟨k, hk1, _, hpass, herr⟩ := cycle ha hd hK hGK hρ s hs
    rcases Nat.lt_or_ge k n with hkn | hkn
    · have h := ih (n - k) (by omega) _ _ hpass
      have hn : n = (n - k) + k := by omega
      rw [hn, Function.iterate_add_apply]
      have hB := hs.1
      have hρB : d * a ^ (K - 1) * B < B := by nlinarith
      linarith
    · exact herr n hkn

/-- After `j` cycles (at most `K j` moves), the step bound is `ρ^j B`. -/
lemma passed_after : ∀ j (s : St) (B : ℝ), Passed t B s →
    ∃ m, m ≤ K * j ∧ Passed t ((d * a ^ (K - 1)) ^ j * B) ((step a d t)^[m] s) := by
  intro j
  induction j with
  | zero => intro s B hs; exact ⟨0, by omega, by simpa using hs⟩
  | succ j ih =>
    intro s B hs
    obtain ⟨k, _, hkK, hpass, _⟩ := cycle ha hd hK hGK hρ s hs
    obtain ⟨m, hm, hpass'⟩ := ih _ _ hpass
    refine ⟨m + k, by rw [Nat.mul_succ]; omega, ?_⟩
    rw [Function.iterate_add_apply]
    have : (d * a ^ (K - 1)) ^ (j + 1) * B = (d * a ^ (K - 1)) ^ j * (d * a ^ (K - 1) * B) := by
      ring
    rw [this]; exact hpass'

/-- Error bound after a passed state. -/
theorem error_after_passed (s : St) (B : ℝ) (hs : Passed t B s) (j n : ℕ) (hn : K * j ≤ n) :
    |t - ((step a d t)^[n] s).x| < (d * a ^ (K - 1)) ^ j * B := by
  obtain ⟨m, hm, hpass⟩ := passed_after ha hd hK hGK hρ j s B hs
  have : n = (n - m) + m := by omega
  rw [this, Function.iterate_add_apply]
  exact stays_below ha hd hK hGK hρ _ _ _ hpass

omit hd hρ hGK hK in
/-- First phase (Lemma 1): from the initial state (`σ = 0`), if `k₀` moves of
steps `δ₀, a δ₀, ...` cover the distance, the target is passed within `k₀` moves,
with step bound `a^(k₀-1) δ₀`. -/
lemma first_phase {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (s : St) (hσ0 : s.σ = 0) (hδ : 0 < s.δ)
    (hD : |t - s.x| ≤ s.δ * G a k₀) :
    ∃ i, i ≤ k₀ ∧ Passed t (a ^ (k₀ - 1) * s.δ) ((step a d t)^[i] s) := by
  have ha0 : 0 < a := by linarith
  have hB : 0 < a ^ (k₀ - 1) * s.δ := by positivity
  have hpow : 1 ≤ a ^ (k₀ - 1) := one_le_pow₀ ha
  by_cases hx : s.x = t
  · exact ⟨0, by omega, hB, Or.inl (by simpa using hx)⟩
  · set f : ℝ := if s.x < t then 1 else -1 with hfdef
    have hf : f = 1 ∨ f = -1 := by
      by_cases h : s.x < t
      · left; simp [hfdef, h]
      · right; simp [hfdef, h]
    have hfD : f * (t - s.x) = |t - s.x| := by
      by_cases h : s.x < t
      · simp [hfdef, h, abs_of_pos (by linarith : (0:ℝ) < t - s.x)]
      · have : t < s.x := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hx)
        simp [hfdef, h, abs_of_neg (by linarith : t - s.x < 0)]
    have hs1 : step a d t s = { x := s.x + f * s.δ, δ := s.δ, σ := f } := by
      simp only [step, ite_eq_right hx, hσ0, ite_true, hfdef]
    have hff := sigma_sq hf
    have hr1 : f * (t - (s.x + f * s.δ)) = |t - s.x| - s.δ := by
      rw [← hfD]; linear_combination (-s.δ) * hff
    have hGk : G a k₀ = 1 + a * G a (k₀ - 1) := by
      obtain ⟨k', rfl⟩ : ∃ k', k₀ = k' + 1 := ⟨k₀ - 1, by omega⟩
      simp [G]
    have hpos : 0 < |t - s.x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hx))
    have key : f * (s.x + f * s.δ - t) = s.δ - |t - s.x| := by linear_combination -hr1
    rcases lt_trichotomy (|t - s.x| - s.δ) 0 with hlt | heq | hgt
    · refine ⟨1, hk₀, hB, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only [Function.iterate_one, hs1]
      · exact hf
      · rw [key]; linarith
      · rw [key]; linarith
      · nlinarith
    · refine ⟨1, hk₀, hB, Or.inl ?_⟩
      simp only [Function.iterate_one, hs1]
      have : f * (t - (s.x + f * s.δ)) = 0 := by rw [hr1, heq]
      rcases hf with h | h <;> rw [h] at this ⊢ <;> linarith
    · set s1 := step a d t s with hs1def
      have h1σ : s1.σ = f := by rw [hs1]
      have h1x : s1.x = s.x + f * s.δ := by rw [hs1]
      have h1δ : s1.δ = s.δ := by rw [hs1]
      have hr1' : 0 < s1.σ * (t - s1.x) := by rw [h1σ, h1x, hr1]; exact hgt
      have hm1 : s1.σ * (t - s1.x) ≤ a * s1.δ * G a (k₀ - 1) := by
        rw [h1σ, h1x, hr1, h1δ]; rw [hGk] at hD; nlinarith
      obtain ⟨i, _, him, hcore, hδi, _⟩ :=
        approach (d := d) (t := t) ha0 (k₀ - 1) s1 (h1σ ▸ hf) hr1' (h1δ ▸ hδ) hm1
      refine ⟨i + 1, by omega, hB, ?_⟩
      rw [Function.iterate_succ_apply]
      rcases hcore with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, h2, h3, ?_⟩
        rw [hδi, h1δ]
        have : a ^ i ≤ a ^ (k₀ - 1) := pow_le_pow_right₀ ha him
        nlinarith

/-- **Main theorem.** From the initial state, after `k₀ + K j` feedbacks the
error stays below `ρ^j a^(k₀-1) δ₀`, with `ρ = d a^(K-1) < 1`. -/
theorem convergence {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (s : St) (hσ0 : s.σ = 0) (hδ : 0 < s.δ)
    (hD : |t - s.x| ≤ s.δ * G a k₀) (j n : ℕ) (hn : k₀ + K * j ≤ n) :
    |t - ((step a d t)^[n] s).x| < (d * a ^ (K - 1)) ^ j * (a ^ (k₀ - 1) * s.δ) := by
  obtain ⟨i, hi, hpass⟩ := first_phase (d := d) ha hk₀ s hσ0 hδ hD
  have : n = (n - i) + i := by omega
  rw [this, Function.iterate_add_apply]
  exact error_after_passed ha hd hK hGK hρ _ _ hpass j _ (by omega)

end

/-! ### Choice of `k₀`, and the bound `a^(k₀-1) δ₀ < δ₀ + (a-1) D` -/

lemma exists_cover {a c : ℝ} (ha : 1 ≤ a) : ∃ k, 1 ≤ k ∧ c ≤ G a k := by
  refine ⟨max 1 ⌈c⌉₊, le_max_left _ _, ?_⟩
  calc c ≤ ⌈c⌉₊ := Nat.le_ceil c
    _ ≤ ((max 1 ⌈c⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    _ ≤ G a (max 1 ⌈c⌉₊) := G_ge ha _

/-- With the smallest `k₀` covering the distance, the step bound after the
first phase is below `δ₀ + (a - 1) D` (Lemma 1). -/
lemma first_step_bound {a δ₀ D : ℝ} (ha : 1 < a) (hδ : 0 < δ₀) (hD : 0 < D) :
    a ^ (Nat.find (exists_cover (c := D / δ₀) ha.le) - 1) * δ₀ < δ₀ + (a - 1) * D := by
  set k₀ := Nat.find (exists_cover (c := D / δ₀) ha.le) with hk
  have hspec := Nat.find_spec (exists_cover (c := D / δ₀) ha.le)
  rw [← hk] at hspec
  rcases Nat.lt_or_ge k₀ 2 with h | h
  · have : k₀ = 1 := by omega
    rw [this]; simp; nlinarith
  · have hmin := Nat.find_min (exists_cover (c := D / δ₀) ha.le) (m := k₀ - 1) (by omega)
    have hlt : G a (k₀ - 1) < D / δ₀ := by
      by_contra hc; exact hmin ⟨by omega, not_lt.mp hc⟩
    have hgm := G_mul a (k₀ - 1)
    have : G a (k₀ - 1) * δ₀ < D := by rwa [lt_div_iff₀ hδ] at hlt
    nlinarith

/-! ### Factors -/

/-- `k* ≥ 2`: one decelerated step never covers the previous one. -/
lemma cycle_length_ge_two {a d : ℝ} (hd1 : d < 1) {K : ℕ} (hGK : 1 ≤ d * G a K) : 2 ≤ K := by
  rcases K with _ | _ | K
  · simp [G] at hGK; linarith
  · simp [G] at hGK; linarith
  · omega

/-- Sufficient condition: with the smallest `K` such that `d G_K ≥ 1`,
`a + d ≤ 2` implies `ρ = d a^(K-1) < 1`. -/
theorem rho_lt_one_of_sum_le_two {a d : ℝ} (ha : 1 < a) (hd : 0 < d) (hd1 : d < 1)
    (hsum : a + d ≤ 2) (hex : ∃ K, 1 ≤ d * G a K) :
    d * a ^ (Nat.find hex - 1) < 1 := by
  set K := Nat.find hex with hK
  have hspec : 1 ≤ d * G a K := Nat.find_spec hex
  have h2 : 2 ≤ K := cycle_length_ge_two hd1 hspec
  have hmin : d * G a (K - 1) < 1 := not_le.mp (Nat.find_min hex (by omega))
  have hgm := G_mul a (K - 1)
  -- a^(K-1) = 1 + (a - 1) G_(K-1) < 1 + (a - 1) / d
  nlinarith

/-! ### Default factors: `a = 2`, `d = 1/3`, `K = 2`, `ρ = 2/3` -/

theorem default_factors : (1:ℝ) ≤ 1 / 3 * G 2 2 ∧ (1 / 3 : ℝ) * 2 ^ (2 - 1) = 2 / 3 := by
  constructor <;> norm_num [G]

theorem convergence_default {t : ℝ} {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (s : St) (hσ0 : s.σ = 0)
    (hδ : 0 < s.δ) (hD : |t - s.x| ≤ s.δ * G 2 k₀) (j n : ℕ) (hn : k₀ + 2 * j ≤ n) :
    |t - ((step 2 (1/3) t)^[n] s).x| < (2 / 3) ^ j * (2 ^ (k₀ - 1) * s.δ) := by
  have h := convergence (a := 2) (d := 1/3) (K := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [G]) (by norm_num) hk₀ s hσ0 hδ hD j n hn
  norm_num at h ⊢; exact h

/-! ### Counterexample at `ρ = 1`: `a = 2`, `d = 1/2`, target `1/10` -/

lemma cex_cycle : (step 2 (1/2) (1/10))^[4] ⟨1, 1, 1⟩ = ⟨1, 1, 1⟩ := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  norm_num [step]

lemma cex_first : step 2 (1/2) (1/10) ⟨0, 1, 0⟩ = ⟨1, 1, 1⟩ := by
  norm_num [step]

theorem counterexample (n : ℕ) :
    (1 / 10 : ℝ) ≤ |1 / 10 - ((step 2 (1/2) (1/10))^[n] ⟨0, 1, 0⟩).x| := by
  rcases n with _ | n
  · norm_num
  · rw [Function.iterate_succ_apply, cex_first]
    have hper : ∀ q, (step 2 (1/2) (1/10))^[4 * q] ⟨1, 1, 1⟩ = ⟨1, 1, 1⟩ := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, cex_cycle, ih]
    have hn : n = n % 4 + 4 * (n / 4) := by omega
    rw [hn, Function.iterate_add_apply, hper]
    have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases (n % 4) <;>
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id] <;>
      norm_num [step, abs_of_neg, abs_of_pos]

end AvtProof
