/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license (https://www.apache.org/licenses/LICENSE-2.0), as stated in the
header of `src/latest/ErdosProblems/Erdos1125.lean` in plby/lean-proofs (commit 8822f7ddef), from
which this file is taken with the changes listed below.
Authors: Stefano Rocca, Aristotle (Harmonic)
-/

/-
Original license (from the source file): Apache 2.0. Note: This file has been modified.

Adapted from `src/latest/ErdosProblems/Erdos1125.lean` (plby/lean-proofs, commit 8822f7ddef), which
is itself a modified copy of the Lean file linked below. Changes: the `module` header, `public
import`s, `@[expose] public section` and the namespace `MathlibExt.Analysis.ErdosProblem1125`; the
version comment line and the trailing `#print axioms` lines are dropped. For the Lean 4.36 / Mathlib
version of this library: the import `Mathlib.Tactic.LinearCombinationPrime` became
`Mathlib.Tactic.LinearCombination`; `HSetPow` is declared with result type `ℝ → Prop` (its set form
is the new `HSetPowSet`, used where the source wrote `x ∈ HSetPow N H`, with `change` steps before
`apply` and `induction`); the `Nat.strong_induction_on` case is named `ind`; `linear_combination'`
became `linear_combination`; `set_option maxHeartbeats 1000000` is set for
`second_interpolation_bound` (with a comment saying why); the `n = 1` step of `lemma1` is rewritten.
The docstrings of `HasControlledIntegerApproximants` and `lemma2` and the module overview
("Kemperman inequality") are rewritten. Hypotheses that the results hold without are removed or
weakened in place, with the proofs and callers adjusted: `lemma1` drops `0 < n` and `0 < K`,
`lemma2` drops `2 ≤ N`, `monotoneOn_I` drops `Irrational α`, and private auxiliary lemmas of
Sections 1-3 lose or weaken
side conditions in the same way. The source's statements are the special cases with the original
hypotheses.
-/

/-
This is a Lean formalization of a solution to Erdős Problem 1125.
https://www.erdosproblems.com/forum/thread/1125

Informal authors:
- Miklós Laczkovich

Formal authors:
- Aristotle
- Stefano Rocca

URLs:
- https://www.erdosproblems.com/forum/thread/1125#post-5332
- https://gist.githubusercontent.com/ster-oc/18384e6202ffe054cbc76ff2d0b1afde/raw/4d89f4dce1b6ae4aedde501bfbcbc4f9f81a8549/Erdos1125.lean
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Cases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace MathlibExt.Analysis.ErdosProblem1125

/-!
# Erdős Problem 1125

We prove that any function `f : ℝ → ℝ` satisfying the Kemperman inequality
`2 f(x) ≤ f(x+h) + f(x+2h)` for all `x` and all `h > 0` is monotone non-decreasing.
The proof uses dyadic induction, a covering lemma on `I(α)`, interpolation estimates,
and Pell sequence approximants for `√2`.
-/

open Filter Topology Set Real

/-! ## Definitions -/

/-- The set `I(α) = {nα + k : n, k ∈ ℤ}`. -/
def I (α : ℝ) : Set ℝ := {x : ℝ | ∃ n : ℤ, ∃ k : ℤ, x = ↑n * α + ↑k}

/-- `α` has controlled integer approximants: there are `A > 0`, `C > 1`, integers `pⱼ` and positive
natural denominators `qⱼ → ∞` with `qⱼ₊₁ ≤ C * qⱼ`, whose errors `eⱼ = qⱼ * α - pⱼ` alternate
strictly in sign (`eⱼ * eⱼ₊₁ < 0`) and satisfy `0 < |eⱼ| ≤ A / qⱼ`. -/
def HasControlledIntegerApproximants (α : ℝ) : Prop :=
  ∃ (A C : ℝ) (p : ℕ → ℤ) (q : ℕ → ℕ),
    A > 0 ∧ C > 1 ∧
    (∀ j, 0 < q j) ∧
    Tendsto (fun j ↦ (q j : ℝ)) atTop atTop ∧
    (∀ j, (q (j + 1) : ℝ) ≤ C * ↑(q j)) ∧
    (∀ j, 0 < |↑(q j) * α - ↑(p j)| ∧ |↑(q j) * α - ↑(p j)| ≤ A / ↑(q j)) ∧
    (∀ j, (↑(q j) * α - ↑(p j)) * (↑(q (j + 1)) * α - ↑(p (j + 1))) < 0)

/-- `IsF`: the class of functions on `{0,...,n}` satisfying `2f(i) ≤ f(i+h) + f(i+2h)`. -/
def IsF (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i h : ℕ, 0 < h → i + 2 * h ≤ n → 2 * f i ≤ f (i + h) + f (i + 2 * h)

/-- `H^(N)`: smallest set containing `H` and closed under `N`-step backward extension. -/
inductive HSetPow (N : ℕ) (H : Set ℝ) : ℝ → Prop where
  | base {x : ℝ} (hx : x ∈ H) : HSetPow N H x
  | step {x : ℝ} (h : ℝ) (hh : h > 0)
      (hmem : ∀ i : ℕ, 1 ≤ i → i ≤ N → HSetPow N H (x + ↑i * h)) : HSetPow N H x

/-- `H^(N)` as a set. -/
abbrev HSetPowSet (N : ℕ) (H : Set ℝ) : Set ℝ := {x | HSetPow N H x}

/-! ## Section 1: Auxiliary facts for Lemma 1 -/

/-- Translating a function in `IsF` gives a function in `F_{b-a}`. -/
private lemma isF_translate {n : ℕ} {f : ℕ → ℝ} (hf : IsF n f)
    {a b : ℕ} (hbn : b ≤ n) :
    IsF (b - a) (fun i ↦ f (i + a)) := by
  intro i h h_pos h_le; convert hf (i + a) h h_pos (by omega) using 1; ring_nf

/-- One-step average bound for `IsF` functions. -/
private lemma one_step_average {n : ℕ} {f : ℕ → ℝ} (hf : IsF n f)
    {i : ℕ} (hi : i + 2 ≤ n) :
    f i ≤ (f (i + 1) + f (i + 2)) / 2 := by
  linarith [hf i 1 (by norm_num) hi]

/-- Dyadic endpoint step for the power-of-two bound. -/
private lemma dyadic_endpoint_step {k : ℕ} {f : ℕ → ℝ} {K : ℝ}
    (hf : IsF (2 ^ k) f)
    (hbound : ∀ i, i ≤ 2 ^ k → |f i| ≤ K)
    (ih : ∀ g : ℕ → ℝ, IsF (2 ^ (k - 1)) g →
      (∀ i, i ≤ 2 ^ (k - 1) → |g i| ≤ K) →
      g 0 ≤ g (2 ^ (k - 1)) + 2 * K / (2 : ℝ) ^ (k - 1)) :
    f 0 ≤ f (2 ^ k) + 2 * K / (2 : ℝ) ^ k := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simpa using ih f (by simpa using hf) (by simpa using hbound)
    · obtain ⟨h0, -⟩ := abs_le.mp (hbound 0 (by norm_num))
      obtain ⟨-, h0'⟩ := abs_le.mp (hbound 0 (by norm_num))
      obtain ⟨h1, h1'⟩ := abs_le.mp (hbound 1 (by norm_num))
      obtain ⟨h2, h2'⟩ := abs_le.mp (hbound 2 (by norm_num))
      have h := hf 0 1 (by norm_num) (by norm_num)
      norm_num at h ⊢
      linarith
  contrapose! ih with ih
  refine ⟨fun i ↦ f (i + 2 ^ (k - 1)), ?_, ?_, ?_⟩
  · convert isF_translate (a := 2 ^ (k - 1)) hf
      (show 2 ^ k ≤ 2 ^ k from le_rfl) using 1
    exact eq_tsub_of_add_eq (by cases k <;> norm_num [pow_succ'] at *; linarith)
  · exact fun i hi ↦ hbound _ (by cases k <;> norm_num [pow_succ'] at *; linarith)
  · rcases k with (_ | _ | k) <;> norm_num [pow_succ'] at *
    have := hf 0 (2 * 2 ^ k) (by positivity) (by linarith [pow_pos (zero_lt_two' ℕ) k])
    ring_nf at *; linarith

/-- Power-of-two bound: `f(0) ≤ f(2^k) + 2K/2^k` for `F_{2^k}` functions bounded by `K`. -/
private lemma lemma1_power_of_two {k : ℕ} {f : ℕ → ℝ} {K : ℝ}
    (hf : IsF (2 ^ k) f) (hbound : ∀ i, i ≤ 2 ^ k → |f i| ≤ K) :
    f 0 ≤ f (2 ^ k) + 2 * K / (2 : ℝ) ^ k := by
  induction k generalizing f K with
  | zero =>
    obtain ⟨-, h0⟩ := abs_le.mp (hbound 0 (by norm_num))
    obtain ⟨h1, -⟩ := abs_le.mp (hbound 1 (by norm_num))
    norm_num
    linarith
  | succ k ih =>
    cases k with
    | zero =>
      linarith [
        abs_le.mp (hbound 0 (by norm_num)),
        abs_le.mp (hbound 1 (by norm_num)),
        abs_le.mp (hbound 2 (by norm_num)),
        one_step_average hf (by norm_num : 0 + 2 ≤ 2)]
    | succ k =>
      have := dyadic_endpoint_step
        hf
        hbound
        (fun g hg hgbound ↦ ih hg hgbound)
      grind +qlia

/-- Shifted dyadic estimate: `f(a) ≤ f(a + 2^k) + 2K/2^k`. -/
private lemma shifted_dyadic_estimate {k : ℕ} {n : ℕ} {f : ℕ → ℝ} {K : ℝ}
    (hf : IsF n f) (hbound : ∀ i, i ≤ n → |f i| ≤ K) {a : ℕ} (ha : a + 2 ^ k ≤ n) :
    f a ≤ f (a + 2 ^ k) + 2 * K / (2 : ℝ) ^ k := by
  have hf_shift : IsF (2 ^ k) (fun i ↦ f (a + i)) := by
    intro i h h_pos h_le
    have hineq := hf (a + i) h h_pos (by omega)
    simpa [Nat.add_assoc] using hineq
  have hbound_shift : ∀ i, i ≤ 2 ^ k → |(fun i ↦ f (a + i)) i| ≤ K := by
    intro i hi
    exact hbound _ (by omega)
  simpa [Nat.zero_add] using
    lemma1_power_of_two (f := fun i ↦ f (a + i)) (K := K) hf_shift hbound_shift

/-- Estimate at position 1 for power-of-two-plus-one. -/
private lemma estimate_at_one_for_power_of_two_plus_one {k : ℕ}
    {f : ℕ → ℝ} {K : ℝ}
    (hf : IsF (2 ^ k + 1) f) (hbound : ∀ i, i ≤ 2 ^ k + 1 → |f i| ≤ K) :
    f 1 ≤ f (2 ^ k + 1) + 2 * K / (2 : ℝ) ^ k := by
  have h_shifted : f 1 ≤ f (1 + 2^k) + 2 * K / 2^k := by
    convert shifted_dyadic_estimate hf hbound _ using 1
    omega
  grobner

/-- Backward propagation from two consecutive bounds. -/
private lemma backward_propagation_from_two_consecutive_bounds {n : ℕ}
    {f : ℕ → ℝ} (hf : IsF n f)
    {r : ℕ} {M : ℝ} (hr : r + 1 ≤ n) (hfr : f r ≤ M) (hfr1 : f (r + 1) ≤ M) :
    ∀ i, i ≤ r → f i ≤ M := by
  intro i hi
  have haux : ∀ d i, i + d = r → f i ≤ M ∧ f (i + 1) ≤ M := by
    intro d
    induction d with
    | zero =>
      intro i hid
      have : i = r := by omega
      subst i
      exact ⟨hfr, hfr1⟩
    | succ d ih =>
      intro i hid
      have hpair := ih (i + 1) (by omega)
      exact ⟨by
        linarith [one_step_average hf (by omega : i + 2 ≤ n), hpair.1, hpair.2],
        hpair.1⟩
  exact (haux (r - i) i (Nat.add_sub_of_le hi)).1

/-- Part B of the combined bound: given Part A at `k`, derive Part B at `k`. -/
private lemma combined_partb_from_parta (k : ℕ)
    (hA : ∀ (f : ℕ → ℝ) (K : ℝ), IsF (2 ^ k + 1) f → 0 < K →
      (∀ i, i ≤ 2 ^ k + 1 → |f i| ≤ K) → f 0 ≤ f (2 ^ k + 1) + 6 * K / (2 : ℝ) ^ k) :
    ∀ (nn : ℕ), 2 ^ k + 2 ≤ nn → nn < 2 ^ (k + 1) → ∀ (f : ℕ → ℝ) (K : ℝ),
      IsF nn f → (∀ i, i ≤ nn → |f i| ≤ K) →
      f 0 ≤ f nn + 5 * K / (2 : ℝ) ^ k := by
  intro nn hnk hn2k f K hf hbound
  rcases (show 0 ≤ K from (abs_nonneg _).trans (hbound 0 (Nat.zero_le _))).eq_or_lt
    with hK0 | hK
  · subst hK0
    simp [abs_nonpos_iff.mp (hbound 0 (Nat.zero_le _)), abs_nonpos_iff.mp (hbound nn le_rfl)]
  have h1 : f ((nn : ℕ) - 2^k - 1) ≤ f nn + 6 * K / (2 : ℝ) ^ k := by
    convert hA (fun i ↦ f (i + (nn - 2 ^ k - 1))) K ?_ hK ?_ using 1 <;> norm_num [pow_succ'] at *
    · exact congr_arg f (by omega)
    · intro i h hi hi2; convert hf (i + (nn - 2 ^ k - 1)) h (by omega) (by omega) using 1; ring_nf
    · exact fun i hi ↦ hbound _ (by omega)
  have h2 : f ((nn : ℕ) - 2^k) ≤ f nn + 2 * K / (2 : ℝ) ^ k := by
    convert shifted_dyadic_estimate hf hbound _ using 1
    · rw [Nat.sub_add_cancel (by linarith)]
    · rw [Nat.sub_add_cancel (by linarith)]
  have h3 : f ((nn : ℕ) - 2^k - 2) ≤ f nn + 4 * K / (2 : ℝ) ^ k := by
    have h3 : 2 * f (nn - 2^k - 2) ≤ f (nn - 2^k - 1) + f (nn - 2^k) := by
      convert hf (nn - 2 ^ k - 2) 1 (by norm_num) _ using 1
      · norm_num [Nat.sub_sub]
        rw [
          show nn - (2 ^ k + 2) + 1 = nn - (2 ^ k + 1) by omega,
          show nn - (2 ^ k + 2) + 2 = nn - 2 ^ k by omega]
      · norm_num [Nat.sub_sub]
        omega
    ring_nf at *; linarith
  have h4 : f 0 ≤ f nn + 5 * K / (2 : ℝ) ^ k := by
    by_cases hnn : nn = 2^k + 2
    · subst nn
      have hzero : (2 ^ k + 2) - 2 ^ k - 2 = 0 := by omega
      simpa [hzero] using h3.trans (by gcongr; norm_num)
    · have h4 : f ((nn : ℕ) - 2^k - 3) ≤ f nn + 5 * K / (2 : ℝ) ^ k := by
        have hnn3 : 2 ^ k + 3 ≤ nn := by omega
        have := hf (nn - 2 ^ k - 3) 1; simp_all +decide [Nat.sub_sub]
        rw [
          show nn - (2 ^ k + 3) + 1 = nn - (2 ^ k + 2) by omega,
          show nn - (2 ^ k + 3) + 2 = nn - (2 ^ k + 1) by omega] at this
        ring_nf at *
        linarith [this (by omega)]
      have h5 : ∀ i, i ≤ (nn : ℕ) - 2^k - 3 → f i ≤ f nn + 5 * K / (2 : ℝ) ^ k := by
        apply backward_propagation_from_two_consecutive_bounds hf
        · omega
        · exact h4
        · have h3' :
              f (nn - 2 ^ k - 3 + 1) ≤ f nn + 4 * K / (2 : ℝ) ^ k := by
            have hnn3 : 2 ^ k + 3 ≤ nn := by omega
            have hidx : nn - 2 ^ k - 3 + 1 = nn - 2 ^ k - 2 := by omega
            simpa [hidx] using h3
          refine h3'.trans ?_
          have hden : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num) k
          have hle : 4 * K / (2 : ℝ) ^ k ≤ 5 * K / (2 : ℝ) ^ k := by
            rw [div_le_div_iff₀ hden hden]
            nlinarith [hK]
          linarith
      exact h5 0 bot_le
  exact h4

set_option linter.style.setOption false in
set_option linter.flexible false in
/-- Combined bound for `2^k+1` and intermediate `n` by induction on `k` (auxiliary). -/
private lemma combined_isF_bound (k : ℕ) :
    (∀ (f : ℕ → ℝ) (K : ℝ), IsF (2 ^ k + 1) f →
      (∀ i, i ≤ 2 ^ k + 1 → |f i| ≤ K) →
      f 0 ≤ f (2 ^ k + 1) + 6 * K / (2 : ℝ) ^ k) ∧
    (∀ (nn : ℕ), 2 ^ k + 2 ≤ nn → nn < 2 ^ (k + 1) → ∀ (f : ℕ → ℝ) (K : ℝ),
      IsF nn f → (∀ i, i ≤ nn → |f i| ≤ K) →
      f 0 ≤ f nn + 5 * K / (2 : ℝ) ^ k) := by
  refine ⟨?_, fun nn hnn₁ hnn₂ f K hf hK' ↦ ?_⟩
  · induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro f K hf hbound
      rcases (show 0 ≤ K from (abs_nonneg _).trans (hbound 0 (Nat.zero_le _))).eq_or_lt
        with hK0 | hK
      · subst hK0
        simp [abs_nonpos_iff.mp (hbound 0 (Nat.zero_le _)),
          abs_nonpos_iff.mp (hbound (2 ^ k + 1) le_rfl)]
      by_cases hk2 : k = 0 ∨ k = 1 ∨ k = 2
      · rcases hk2 with (rfl | rfl | rfl) <;> norm_num at *
        · linarith [abs_le.mp (hbound 0 (by norm_num)), abs_le.mp (hbound 2 (by norm_num))]
        · linarith [abs_le.mp (hbound 0 (by norm_num)), abs_le.mp (hbound 3 (by norm_num))]
        · linarith [
            abs_le.mp (hbound 0 (by norm_num)),
            abs_le.mp (hbound 1 (by norm_num)),
            abs_le.mp (hbound 2 (by norm_num)),
            abs_le.mp (hbound 3 (by norm_num)),
            abs_le.mp (hbound 4 (by norm_num)),
            abs_le.mp (hbound 5 (by norm_num)),
            hf 0 1 (by norm_num) (by norm_num),
            hf 1 1 (by norm_num) (by norm_num),
            hf 2 1 (by norm_num) (by norm_num),
            hf 3 1 (by norm_num) (by norm_num)]
      · have hk : 1 ≤ k := by omega
        have ih_step :
            f 1 ≤ f (2 ^ k + 1) + 2 * K / 2 ^ k ∧
            f 2 ≤ f (2 ^ k + 1) + 10 * K / 2 ^ k := by
          constructor
          · apply estimate_at_one_for_power_of_two_plus_one hf hbound
          · have ih_step : f 2 ≤ f (2 ^ k + 1) + 5 * K / 2 ^ (k - 1) := by
              have ih_step :
                  ∀ (nn : ℕ), 2 ^ (k - 1) + 2 ≤ nn → nn < 2 ^ k →
                  ∀ (f : ℕ → ℝ) (K : ℝ), IsF nn f → 0 < K →
                  (∀ i, i ≤ nn → |f i| ≤ K) →
                  f 0 ≤ f nn + 5 * K / 2 ^ (k - 1) := by
                intros nn hnn1 hnn2 f K hf hK hbound
                have := combined_partb_from_parta (k - 1)
                  (fun f K hf _ hb ↦ ih (k - 1) (Nat.sub_lt hk zero_lt_one) f K hf hb)
                exact this nn hnn1 (by cases k <;> trivial) f K hf hbound
              specialize ih_step (2 ^ k - 1) (by
              rcases k with (_ | _ | _ | k) <;> norm_num [pow_succ'] at *
              exact le_tsub_of_add_le_left (by linarith [Nat.one_le_pow k 2 zero_lt_two])) (by
              exact Nat.sub_lt (by positivity) (by positivity)) (fun i ↦ f (i + 2)) K (by
              have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
              have ht := isF_translate (n := 2 ^ k + 1) (f := f) hf
                (a := 2) (b := 2 ^ k + 1)
                (show 2 ^ k + 1 ≤ 2 ^ k + 1 from by omega)
              simpa [show 2 ^ k + 1 - 2 = 2 ^ k - 1 by omega] using ht) hK (by
              exact fun i hi ↦ hbound _ (by
                have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
                omega))
              convert ih_step using 2
              rw [show 2 ^ k - 1 + 2 = 2 ^ k + 1 by
                have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
                omega]
            rcases k with (_ | _ | k) <;> simp_all +decide [pow_succ']; ring_nf at *; linarith
        have := hf 0 1; norm_num at *
        ring_nf at *; linarith [this (by linarith [Nat.pow_le_pow_right two_pos hk])]
  · induction k generalizing nn f K with
    | zero =>
      norm_num at hnn₁ hnn₂
      omega
    | succ k ih =>
      convert combined_partb_from_parta (k + 1) _
        nn hnn₁ hnn₂ f K hf hK' using 1
      intro f K hf hK hK'; rcases k with (_ | k) <;> simp_all +decide [pow_succ']
      · interval_cases nn
      · have h_ind : f 2 ≤ f (2 * (2 * 2 ^ k) + 1) + 5 * K / (2 * 2 ^ k) := by
          have h_ind : IsF (2 * (2 * 2 ^ k) + 1 - 2) (fun i ↦ f (i + 2)) := by
            convert isF_translate (a := 2) hf
                (show 2 * (2 * 2 ^ k) + 1 ≤ 2 * (2 * 2 ^ k) + 1 from by
                  linarith) using 1
          rcases k with (_ | k) <;> simp_all +decide [Nat.pow_succ']
          · linarith [abs_le.mp (hK' 2 (by norm_num)), abs_le.mp (hK' 5 (by norm_num))]
          · grind
        have h_ind : f 1 ≤ f (2 * (2 * 2 ^ k) + 1) + 2 * K / (2 * (2 * 2 ^ k)) := by
          convert estimate_at_one_for_power_of_two_plus_one
              (show IsF (2 ^ (k + 2) + 1) f from ?_)
              (show ∀ i ≤ 2 ^ (k + 2) + 1, |f i| ≤ K from ?_) using 1 <;>
            ring_nf
          · convert hf using 1; ring
          · exact fun i hi ↦ hK' i <| by linarith
        have := hf 0 1; norm_num at *
        ring_nf at *
        linarith [this (by linarith [pow_pos (zero_lt_two' ℕ) k])]

/-- `f(0) ≤ f(2^k+1) + 6K/2^k` for `F_{2^k+1}` functions bounded by `K`. -/
private lemma lemma1_power_of_two_plus_one {k : ℕ} {f : ℕ → ℝ} {K : ℝ}
    (hf : IsF (2 ^ k + 1) f) (hbound : ∀ i, i ≤ 2 ^ k + 1 → |f i| ≤ K) :
    f 0 ≤ f (2 ^ k + 1) + 6 * K / (2 : ℝ) ^ k :=
  (combined_isF_bound k).1 f K hf hbound

/-- Intermediate range bound for `IsF` functions. -/
private lemma lemma1_intermediate_range {k : ℕ} {n : ℕ}
    (hn1 : 2 ^ k + 2 ≤ n) (hn2 : n < 2 ^ (k + 1))
    {f : ℕ → ℝ} {K : ℝ} (hf : IsF n f)
    (hbound : ∀ i, i ≤ n → |f i| ≤ K) :
    f 0 ≤ f n + 5 * K / (2 : ℝ) ^ k :=
  (combined_isF_bound k).2 n hn1 hn2 f K hf hbound

set_option linter.style.setOption false in
set_option linter.flexible false in
/-- Lemma 1: `f(0) ≤ f(n) + 10K/n` for `IsF n` functions bounded by `K`. No positivity of `n` or
`K` is assumed: for `n = 0` the bound reads `f(0) ≤ f(0)` (as `10K/0 = 0`), and the bound forces
`K ≥ 0`. Lemma 1 of the source, for `n ≥ 1` and `K > 0`, is the special case. -/
lemma lemma1 {n : ℕ} {f : ℕ → ℝ} {K : ℝ} (hf : IsF n f)
    (hbound : ∀ i, i ≤ n → |f i| ≤ K) :
    f 0 ≤ f n + 10 * K / ↑n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases (show 0 ≤ K from (abs_nonneg _).trans (hbound 0 (Nat.zero_le _))).eq_or_lt
    with hK0 | hK
  · subst hK0
    simp [abs_nonpos_iff.mp (hbound 0 (Nat.zero_le _)), abs_nonpos_iff.mp (hbound n le_rfl)]
  by_cases hn2 : n = 1
  · subst hn2
    have h0 := abs_le.mp (hbound 0 (by norm_num))
    have h1 := abs_le.mp (hbound 1 (by norm_num))
    simp only [Nat.cast_one, div_one]
    linarith [h0.1, h0.2, h1.1, h1.2]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, 2^k ≤ n ∧ n < 2^(k+1) := by
      exact ⟨
        Nat.log 2 n,
        Nat.pow_le_of_le_log (by linarith) (by linarith),
        Nat.lt_pow_of_log_lt (by linarith) (by linarith) ⟩
    by_cases hn3 : n = 2^k + 1
    · have := lemma1_power_of_two_plus_one
        (show IsF (2 ^ k + 1) f from by simpa only [hn3] using hf)
        (by simpa only [hn3] using hbound)
      simp_all +decide [pow_succ']
      rw [add_div', le_div_iff₀] at * <;>
        nlinarith [
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (show k ≥ 1 by
              contrapose! hk
              interval_cases k
              norm_num at *)]
    · by_cases hn4 : 2^k + 2 ≤ n ∧ n < 2^(k+1)
      · have := lemma1_intermediate_range
          hn4.1 hn4.2 hf hbound
        refine le_trans this ?_
        norm_num [pow_succ'] at *
        rw [div_le_div_iff₀] <;>
          nlinarith [
            show (n : ℝ) ≥ 2 ^ k + 2 by exact_mod_cast hn4.1,
            show (n : ℝ) < 2 * 2 ^ k by exact_mod_cast hn4.2]
      · have hn5 : n = 2^k := by omega
        have h_lemma1 : f 0 ≤ f n + 2 * K / n := by
          have := lemma1_power_of_two
            (show IsF (2 ^ k) f from by aesop)
            (show ∀ i ≤ 2 ^ k, |f i| ≤ K from by aesop)
          aesop
        exact h_lemma1.trans (by gcongr; linarith)

/-! ## Section 2: Covering lemma on `I(α)` -/

/-- `q_{j+2} ≤ C²q_j` for controlled approximants. -/
private lemma controlled_growth_two_steps {C : ℝ} {q : ℕ → ℕ}
    (hq_growth : ∀ j, (q (j + 1) : ℝ) ≤ C * ↑(q j)) (j : ℕ) :
    (q (j + 2) : ℝ) ≤ C ^ 2 * ↑(q j) := by
  by_cases hC : 0 ≤ C
  · nlinarith [hq_growth j, hq_growth (j + 1)]
  · nlinarith [
      hq_growth j,
      hq_growth (j + 1),
      show (q (j + 1) : ℝ) ≥ 0 by positivity,
      show (q (j + 2) : ℝ) ≥ 0 by positivity]

/-- The seed set with bounded `α`-coefficients in a bounded real interval is finite. -/
private lemma seed_set_finite (α : ℝ) (D : ℝ) (N : ℕ) (b : ℝ) :
    Set.Finite {x : ℝ | ∃ n : ℤ, ∃ k : ℤ,
      x = ↑n * α + ↑k ∧ (↑(Int.natAbs n) : ℝ) ≤ D * ↑N ∧
      b - ↑N ≤ x ∧ x ≤ b + D * (↑N) ^ 2} := by
  by_contra h_inf
  have h_pairs_finite :
      Set.Finite {p : ℤ × ℤ |
        abs p.1 ≤ D * N ∧ b - N ≤ p.1 * α + p.2 ∧
        p.1 * α + p.2 ≤ b + D * N ^ 2} := by
    have h_pairs_finite : Set.Finite {n : ℤ | abs n ≤ D * N} := by
      exact Set.Finite.subset (Set.finite_Icc (-⌈D * N⌉₊ : ℤ) ⌈D * N⌉₊) fun x hx ↦
        ⟨ neg_le_of_abs_le <| by
            exact_mod_cast hx.out.trans <| Nat.le_ceil _,
          le_of_abs_le <| by
            exact_mod_cast hx.out.trans <| Nat.le_ceil _ ⟩
    exact Set.Finite.subset
      (h_pairs_finite.prod
        (Set.Finite.biUnion h_pairs_finite fun n hn ↦
          Set.finite_Icc (⌈b - ↑N - ↑n * α⌉) (⌊b + D * ↑N ^ 2 - ↑n * α⌋)))
      fun p hp ↦ by
        obtain ⟨ hp₁, hp₂, hp₃ ⟩ := hp
        exact ⟨ hp₁, Set.mem_biUnion hp₁
          ⟨ Int.ceil_le.mpr <| by linarith,
            Int.le_floor.mpr <| by linarith ⟩ ⟩
  exact h_inf <| Set.Finite.subset
    (h_pairs_finite.image fun p : ℤ × ℤ ↦ (p.1 : ℝ) * α + p.2)
    fun x hx ↦ by aesop

set_option linter.style.setOption false in
set_option linter.flexible false in
/-- Existence and bounds for the largest opposite-sign approximation index. -/
private lemma largest_opposite_sign_index_exists_and_is_bounded
    {α : ℝ} {C : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ} {N : ℕ}
    (hq_pos : ∀ j, 0 < q j)
    (hq_tendsto : Tendsto (fun j ↦ (q j : ℝ)) atTop atTop)
    (hq_growth : ∀ j, (q (j + 1) : ℝ) ≤ C * ↑(q j))
    (h_alt_sign : ∀ j, (↑(q j) * α - ↑(p j)) * (↑(q (j + 1)) * α - ↑(p (j + 1))) < 0)
    (hN : 1 ≤ N) (n : ℤ)
    (hn_large : C * (q 0 : ℝ) * ↑N < (↑(Int.natAbs n) : ℝ)) :
    ∃ j, (↑(q j) : ℝ) < (↑(Int.natAbs n) : ℝ) / ↑N ∧
         (↑(q j) * α - ↑(p j)) * ↑n < 0 ∧
         (↑(Int.natAbs n) : ℝ) / (C ^ 2 * ↑N) ≤ ↑(q j) ∧
         ∀ j', j < j' → ¬((↑(q j') : ℝ) < (↑(Int.natAbs n) : ℝ) / ↑N ∧
           (↑(q j') * α - ↑(p j')) * ↑n < 0) := by
  have hC : C > 1 := by
    by_contra hC
    push Not at hC
    have hle : ∀ j, (q j : ℝ) ≤ q 0 := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        calc (q (j + 1) : ℝ) ≤ C * q j := hq_growth j
          _ ≤ 1 * q j := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
          _ = q j := one_mul _
          _ ≤ q 0 := ih
    obtain ⟨j, hj⟩ := (hq_tendsto.eventually_gt_atTop (q 0 : ℝ)).exists
    linarith [hle j]
  have hn : n ≠ 0 := by
    rintro rfl
    rw [Int.natAbs_zero, Nat.cast_zero] at hn_large
    have := mul_pos (mul_pos (show (0 : ℝ) < C by linarith)
      (show (0 : ℝ) < q 0 by exact_mod_cast hq_pos 0)) (show (0 : ℝ) < N by exact_mod_cast hN)
    linarith
  obtain ⟨j_star, hj_star⟩ :
      ∃ j_star : ℕ,
        (q j_star : ℝ) < |n| / N ∧
        (q j_star * α - p j_star) * n < 0 ∧
        ∀ j : ℕ,
          (q j : ℝ) < |n| / N ∧ (q j * α - p j) * n < 0 →
          j ≤ j_star := by
    have h_unbounded :
        ∃ j_star : ℕ,
          (q j_star : ℝ) < |n| / N ∧
          (q j_star * α - p j_star) * n < 0 := by
      by_cases h0 : (q 0 * α - p 0) * n < 0
      · refine ⟨0, ?_, ?_⟩ <;> simp_all +decide [mul_assoc]
        rw [lt_div_iff₀] <;>
          nlinarith [
            show (N : ℝ) ≥ 1 by norm_cast,
            show (q 0 : ℝ) ≥ 1 by exact_mod_cast hq_pos 0,
            mul_le_mul_of_nonneg_left
              (show (N : ℝ) ≥ 1 by norm_cast)
              (show (0 : ℝ) ≤ q 0 by exact_mod_cast Nat.zero_le _)]
      · refine ⟨1, ?_, ?_⟩ <;> norm_num at *
        · rw [lt_div_iff₀ (by positivity)]
          nlinarith [hq_growth 0, show (N : ℝ) ≥ 1 by norm_cast]
        · cases lt_or_gt_of_ne (show (n : ℝ) ≠ 0 from mod_cast hn) <;>
            cases lt_or_gt_of_ne
              (show (q 0 * α - p 0 : ℝ) ≠ 0 from fun h ↦ by
                simpa [*] using h_alt_sign 0) <;>
            nlinarith [h_alt_sign 0]
    have h_finite :
        Set.Finite {j : ℕ |
          (q j : ℝ) < |n| / N ∧ (q j * α - p j) * n < 0} := by
      exact Set.finite_iff_bddAbove.mpr <|
        Filter.eventually_atTop.mp
          (hq_tendsto.eventually_gt_atTop <| |n| / N) |>
        fun ⟨ j, hj ⟩ ↦
          ⟨ j, fun k hk ↦
            not_lt.1 fun hk' ↦ not_lt_of_ge (le_of_lt <| hj k hk'.le) hk.1 ⟩
    exact ⟨
      Finset.max' (h_finite.toFinset)
        ⟨ h_unbounded.choose, h_finite.mem_toFinset.mpr h_unbounded.choose_spec ⟩,
      h_finite.mem_toFinset.mp (Finset.max'_mem _ _) |>.1,
      h_finite.mem_toFinset.mp (Finset.max'_mem _ _) |>.2,
      fun j hj ↦ Finset.le_max' _ _ (h_finite.mem_toFinset.mpr hj) ⟩
  refine ⟨j_star, ?_, ?_, ?_, ?_⟩ <;> simp_all +decide [div_eq_mul_inv]
  · contrapose! hj_star
    refine fun h₁ h₂ ↦ ⟨j_star + 2, ?_, ?_, ?_⟩ <;> norm_num at *
    · refine lt_of_le_of_lt (controlled_growth_two_steps hq_growth j_star) ?_
      nlinarith [
        show (0 : ℝ) < C ^ 2 by positivity,
        mul_inv_cancel_left₀ (show (C ^ 2 : ℝ) ≠ 0 by positivity)
          (|↑n| * (N : ℝ) ⁻¹)]
    · have := h_alt_sign j_star
      have := h_alt_sign (j_star + 1)
      cases abs_cases (n : ℝ) <;>
        cases lt_or_ge 0 ((q j_star : ℝ) * α - p j_star) <;>
        cases lt_or_ge 0
          ((q (j_star + 1) : ℝ) * α - p (j_star + 1)) <;>
        nlinarith
  · grind

/-- `natAbs` decreases when subtracting from a positive integer. -/
private lemma int_natAbs_sub_pos_lt (n : ℤ) (k : ℕ) (hk : 0 < k)
    (hkn : (k : ℤ) < n) :
    Int.natAbs (n - k) < Int.natAbs n := by
  have h1 : (n - (k : ℤ)).natAbs = n.toNat - k := by omega
  have h2 : n.natAbs = n.toNat := by omega
  omega

/-- `natAbs` decreases when adding to a negative integer. -/
private lemma int_natAbs_add_neg_lt (n : ℤ) (k : ℕ) (hn : n < 0) (hk : 0 < k)
    (hkn : (k : ℤ) < Int.natAbs n) :
    Int.natAbs (n + k) < Int.natAbs n := by
  have h1 : (n + (k : ℤ)).natAbs = n.natAbs - k := by omega
  omega

/-- Each step `x + ih` has `α`-coefficient `m` with `|m| < |n|`. -/
private lemma step_reduces_alpha_coefficient
    {α : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ} {j : ℕ} {N : ℕ}
    {n : ℤ} (hqn : (↑(q j) : ℝ) < (↑(Int.natAbs n) : ℝ) / ↑N)
    (hsign : (↑(q j) * α - ↑(p j)) * ↑n < 0)
    (hq_pos_j : 0 < q j)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ N) :
    let h := |↑(q j) * α - ↑(p j)|
    let m :=
      n + (if 0 < ↑(q j) * α - ↑(p j) then (1 : ℤ) else (-1 : ℤ)) *
        ↑i * ↑(q j)
    ∃ l : ℤ, ↑n * α + ↑(0 : ℤ) + ↑i * h = ↑m * α + ↑l ∧
      Int.natAbs m < Int.natAbs n := by
  simp only [Int.cast_zero, add_zero]
  have hNpos : (0 : ℝ) < ↑N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      rw [Nat.cast_zero, div_zero] at hqn
      exact absurd hqn (not_lt.mpr (Nat.cast_nonneg _))
    · exact_mod_cast h
  have hiq_pos : 0 < i * q j := Nat.mul_pos (by omega) hq_pos_j
  have hiq_lt : (i * q j : ℤ) < ↑(Int.natAbs n) := by
    have h1 : (i : ℝ) * ↑(q j) < ↑(Int.natAbs n) := by
      calc
        (i : ℝ) * ↑(q j) ≤ ↑N * ↑(q j) := by
          exact_mod_cast Nat.mul_le_mul_right _ hi2
        _ < ↑(Int.natAbs n) := by
          rw [lt_div_iff₀ hNpos] at hqn
          linarith
    exact_mod_cast h1
  split_ifs with heps
  · have hn_neg : n < 0 := by
      by_contra h; push Not at h
      have : (0 : ℝ) ≤ (↑(q j) * α - ↑(p j)) * ↑n :=
        mul_nonneg (le_of_lt heps) (by exact_mod_cast h)
      linarith
    refine ⟨-(↑i : ℤ) * ↑(p j), ?_, ?_⟩
    · rw [abs_of_pos heps]; push_cast; ring
    · rw [show n + 1 * ↑i * ↑(q j) = n + ↑(i * q j) from by push_cast; ring]
      exact int_natAbs_add_neg_lt n (i * q j) hn_neg hiq_pos (by exact_mod_cast hiq_lt)
  · have hn_pos : (0 : ℤ) < n := by
      by_contra h; push Not at h
      have heps_le : (↑(q j) * α - ↑(p j) : ℝ) ≤ 0 := not_lt.mp heps
      have : (0 : ℝ) ≤ (↑(q j) * α - ↑(p j)) * ↑n := by
        nlinarith [show (↑n : ℝ) ≤ 0 from by exact_mod_cast h]
      linarith
    refine ⟨(↑i : ℤ) * ↑(p j), ?_, ?_⟩
    · rw [abs_of_nonpos (not_lt.mp heps)]; push_cast; ring
    · rw [show n + -1 * ↑i * ↑(q j) = n - ↑(i * q j) from by push_cast; ring]
      exact int_natAbs_sub_pos_lt n (i * q j) hiq_pos (by omega)

/-- Block inclusion for integer translates. -/
private lemma fixed_line_block_inclusion {N : ℕ} {H : Set ℝ} {y : ℝ}
    (hmem : ∀ i : ℕ, 1 ≤ i → i ≤ N → HSetPow N H (y + ↑i)) :
    HSetPow N H y := by
  convert HSetPow.step 1 zero_lt_one _
  intro i hi₁ hi₂
  simpa only [mul_one] using hmem i hi₁ hi₂

/-- Downward induction along integer translates in `H^(N)`. -/
private lemma fixed_line_backward_induction {N : ℕ} {H : Set ℝ} {y : ℝ} {J : ℤ}
    (hblock : ∀ t : ℤ, J - ↑N + 1 ≤ t → t ≤ J → HSetPow N H (y + ↑t)) :
    ∀ t : ℤ, t ≤ J → HSetPow N H (y + ↑t) := by
  suffices h_ind :
      ∀ t : ℤ, t ≤ J →
        (∀ s : ℤ, t < s → s ≤ J → HSetPow N H (y + s)) →
        HSetPow N H (y + t) by
    contrapose! h_ind
    have h_max :
        ∃ t ∈ {t : ℤ | t ≤ J ∧ ¬HSetPow N H (y + t)},
          ∀ s ∈ {t : ℤ | t ≤ J ∧ ¬HSetPow N H (y + t)}, t ≥ s := by
      apply_rules [Int.exists_greatest_of_bdd]
      exact ⟨ J, fun z hz ↦ hz.1 ⟩
    obtain ⟨ t, ht₁, ht₂ ⟩ := h_max
    exact ⟨ t, ht₁.1, fun s hs₁ hs₂ ↦
      Classical.not_not.1 fun hs₃ ↦
        not_lt_of_ge (ht₂ s ⟨ hs₂, hs₃ ⟩) hs₁, ht₁.2 ⟩
  intros t ht h_ind_step
  by_cases h_case : t + N ≤ J
  · convert fixed_line_block_inclusion _ using 1
    exact fun i hi₁ hi₂ ↦ by
      simpa [add_assoc] using h_ind_step (t + i) (by linarith) (by linarith)
  · exact hblock t (by linarith) ht

/-- If `|n| ≤ DN` and `x ≤ b + DN²/|n|`, then `x ∈ H^(N)`. -/
private lemma small_coefficient_case
    {α : ℝ} {D : ℝ} {N : ℕ} {b : ℝ}
    {H : Set ℝ} (hH : ∀ (n' : ℤ) (k' : ℤ),
      (↑(Int.natAbs n') : ℝ) ≤ D * ↑N → b - ↑N ≤ ↑n' * α + ↑k' →
      ↑n' * α + ↑k' ≤ b + D * (↑N) ^ 2 → ↑n' * α + ↑k' ∈ H)
    {n : ℤ} {k : ℤ} (hn : n ≠ 0) (hn_small : (↑(Int.natAbs n) : ℝ) ≤ D * ↑N)
    (hx : ↑n * α + ↑k ≤ b + D * (↑N) ^ 2 / (↑(Int.natAbs n) : ℝ)) :
    HSetPow N H (↑n * α + ↑k) := by
  have hD : 0 < D := by
    by_contra hD
    push Not at hD
    have h1 : (1 : ℝ) ≤ ↑(Int.natAbs n) := by exact_mod_cast Int.natAbs_pos.mpr hn
    nlinarith [show (0 : ℝ) ≤ ↑N from Nat.cast_nonneg N]
  set y := (n : ℝ) * α
  set J := ⌊b + D * (N : ℝ) ^ 2 - (n : ℝ) * α⌋
  have h_ind : ∀ t : ℤ, t ≤ J → HSetPow N H (y + t) := by
    apply fixed_line_backward_induction
    intros t ht1 ht2
    have h_bounds : b - N ≤ y + t ∧ y + t ≤ b + D * (N : ℝ) ^ 2 := by
      constructor <;>
        nlinarith [
          Int.floor_le (b + D * N ^ 2 - (n : ℝ) * α),
          Int.lt_floor_add_one (b + D * N ^ 2 - (n : ℝ) * α),
          show (t : ℝ) ≥ J - N + 1 by exact_mod_cast ht1,
          show (t : ℝ) ≤ J by exact_mod_cast ht2]
    exact HSetPow.base (hH n t hn_small h_bounds.1 h_bounds.2)
  refine h_ind k (Int.le_floor.mpr ?_)
  simp +zetaDelta at *
  nlinarith [
    show (1 : ℝ) ≤ |↑n| by exact mod_cast abs_pos.mpr hn,
    show (0 : ℝ) ≤ D * (N : ℝ) ^ 2 by positivity,
    mul_div_cancel₀ (D * (N : ℝ) ^ 2)
      (show (|↑n| : ℝ) ≠ 0 by exact mod_cast ne_of_gt (abs_pos.mpr hn))]

/-- Generalized transfer bound using any `D ≥ AC⁴` instead of `AC⁴`. -/
private lemma transfer_increment_bound_gen
    {α : ℝ} {A C : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ} {j : ℕ} {N : ℕ}
    {n : ℤ} {k : ℤ} {b : ℝ}
    (hA : A > 0) (hC : C ≠ 0) (hq_pos : 0 < q j)
    (h_approx : |↑(q j) * α - ↑(p j)| ≤ A / ↑(q j))
    (hqn_lower : (↑(Int.natAbs n) : ℝ) / (C ^ 2 * ↑N) ≤ ↑(q j))
    (hN : 1 ≤ N)
    {D : ℝ} (hD : D ≥ A * C ^ 4)
    (hx : ↑n * α + ↑k ≤ b + D * (↑N) ^ 2 / (↑(Int.natAbs n) : ℝ))
    (i : ℕ)
    (m : ℤ) (hm : Int.natAbs m = Int.natAbs n - i * q j) (hm0 : m ≠ 0)
    (l : ℤ) (hml : ↑n * α + ↑k + ↑i * |↑(q j) * α - ↑(p j)| = ↑m * α + ↑l) :
    ↑m * α + ↑l ≤ b + D * (↑N) ^ 2 / (↑(Int.natAbs m) : ℝ) := by
  have hn : n ≠ 0 := by
    rintro rfl
    rw [Int.natAbs_zero, Nat.zero_sub, Int.natAbs_eq_zero] at hm
    exact hm0 hm
  have h_mul : D * N^2 * m.natAbs ≤ D * N^2 * n.natAbs - i * A / q j * m.natAbs * n.natAbs := by
    have h_mul : A * m.natAbs * n.natAbs ≤ D * N^2 * q j^2 := by
      have h_mul : m.natAbs ≤ C^2 * N * q j ∧ n.natAbs ≤ C^2 * N * q j := by
        rw [div_le_iff₀] at hqn_lower <;> norm_cast at *
        · exact ⟨ by
            rw [hm]
            exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (by
              push_cast at *
              linarith), by
            push_cast at *
            linarith ⟩
        · positivity
      refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h_mul.1 hA.le) h_mul.2 ?_ ?_) ?_
      · positivity
      · positivity
      · nlinarith [show 0 < (N : ℝ) ^ 2 * q j ^ 2 by positivity]
    field_simp
    rw [eq_tsub_iff_add_eq_of_le] at hm
    · rw [← @Nat.cast_inj ℝ] at *
      push_cast at *
      nlinarith [show 0 < (q j : ℝ) * D * N ^ 2 by
        exact mul_pos
          (mul_pos (Nat.cast_pos.mpr hq_pos)
            (show 0 < D by exact lt_of_lt_of_le (by positivity) hD))
          (by positivity)]
    · exact le_of_lt (Nat.lt_of_sub_ne_zero (by aesop))
  rw [← hml]
  refine le_trans (add_le_add hx <| mul_le_mul_of_nonneg_left h_approx <| Nat.cast_nonneg _) ?_
  field_simp
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, sub_div', le_div_iff₀] at h_mul <;>
    first | positivity | nlinarith

/-- Main induction: `x = nα + k` with `n ≠ 0` and `x ≤ b + DN²/|n|` implies `x ∈ H^(N)`. -/
private lemma lemma2_induction_claim
    {α : ℝ} {A C : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq_pos : ∀ j, 0 < q j)
    (hq_tendsto : Tendsto (fun j ↦ (q j : ℝ)) atTop atTop)
    (hq_growth : ∀ j, (q (j + 1) : ℝ) ≤ C * ↑(q j))
    (h_approx :
      ∀ j, 0 < |↑(q j) * α - ↑(p j)| ∧
        |↑(q j) * α - ↑(p j)| ≤ A / ↑(q j))
    (h_alt_sign :
      ∀ j, (↑(q j) * α - ↑(p j)) *
        (↑(q (j + 1)) * α - ↑(p (j + 1))) < 0)
    {N : ℕ} {b : ℝ} {D : ℝ}
    (hD1 : D ≥ A * C ^ 4) (hD2 : D > C * ↑(q 0))
    {H : Set ℝ} (hH : ∀ (n' : ℤ) (k' : ℤ),
      (↑(Int.natAbs n') : ℝ) ≤ D * ↑N → b - ↑N ≤ ↑n' * α + ↑k' →
      ↑n' * α + ↑k' ≤ b + D * (↑N) ^ 2 → ↑n' * α + ↑k' ∈ H)
    {n : ℤ} (hn : n ≠ 0) {k : ℤ}
    (hx : ↑n * α + ↑k ≤ b + D * (↑N) ^ 2 / (↑(Int.natAbs n) : ℝ)) :
    HSetPow N H (↑n * α + ↑k) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact HSetPow.step 1 one_pos (fun i hi₁ hi₂ ↦ absurd (hi₁.trans hi₂) (by norm_num))
  have hC : C > 1 := by
    by_contra hC
    push Not at hC
    have hle : ∀ j, (q j : ℝ) ≤ q 0 := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        calc (q (j + 1) : ℝ) ≤ C * q j := hq_growth j
          _ ≤ 1 * q j := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
          _ = q j := one_mul _
          _ ≤ q 0 := ih
    obtain ⟨j, hj⟩ := (hq_tendsto.eventually_gt_atTop (q 0 : ℝ)).exists
    linarith [hle j]
  have hA : A > 0 := by
    have h0 := (h_approx 0).1.trans_le (h_approx 0).2
    have hq0 : (0 : ℝ) < q 0 := by exact_mod_cast hq_pos 0
    exact (div_pos_iff_of_pos_right hq0).mp h0
  suffices h : ∀ (nn : ℕ), ∀ (n : ℤ), n ≠ 0 → n.natAbs = nn → ∀ (k : ℤ),
      ↑n * α + ↑k ≤ b + D * ↑N ^ 2 / ↑n.natAbs → HSetPow N H (↑n * α + ↑k) from
    h n.natAbs n hn rfl k hx
  intro nn
  induction nn using Nat.strongRecOn with
  | _ nn ih =>
  intro n hn hnn k hx
  by_cases hn_small : (↑n.natAbs : ℝ) ≤ D * ↑N
  · exact small_coefficient_case hH hn hn_small hx
  · push Not at hn_small
    have hN_pos : (0 : ℝ) < ↑N := by exact_mod_cast show 0 < N by omega
    have hn_large : C * (q 0 : ℝ) * ↑N < (↑n.natAbs : ℝ) := by
      have : C * ↑(q 0) * ↑N < D * ↑N := by nlinarith
      linarith
    obtain ⟨j, hj_lt, hj_sign, hj_lower, _⟩ := largest_opposite_sign_index_exists_and_is_bounded
      hq_pos hq_tendsto hq_growth h_alt_sign hN n hn_large
    apply HSetPow.step (|↑(q j) * α - ↑(p j)|) (h_approx j).1
    intro i hi1 hi2
    obtain ⟨l, hml, hm_lt⟩ :=
      step_reduces_alpha_coefficient hj_lt hj_sign (hq_pos j) i hi1 hi2
    simp only [Int.cast_zero, add_zero] at hml
    set m :=
      n + (if 0 < ↑(q j) * α - ↑(p j) then (1 : ℤ) else (-1 : ℤ)) *
        ↑i * ↑(q j) with m_def
    have hiq_nat : i * q j < n.natAbs := by
      have h1 : (↑i * ↑(q j) : ℝ) < ↑n.natAbs := by
        calc (↑i : ℝ) * ↑(q j) ≤ ↑N * ↑(q j) := by
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi2) (Nat.cast_nonneg _)
          _ < ↑n.natAbs := by have := (lt_div_iff₀ hN_pos).mp hj_lt; linarith
      exact_mod_cast h1
    have hm_eq : m.natAbs = n.natAbs - i * q j := by
      simp only [m_def]
      split_ifs with heps
      · have hn_neg : n < 0 := by
          by_contra h; push Not at h
          have : (0 : ℝ) ≤ (↑(q j) * α - ↑(p j)) * ↑n :=
            mul_nonneg (le_of_lt heps) (by exact_mod_cast h)
          linarith
        have h1 : n + 1 * ↑i * ↑(q j) = n + ↑(i * q j) := by push_cast; ring
        rw [h1]
        rcases Int.natAbs_eq n with h | h <;> omega
      · have hn_pos : 0 < n := by
          by_contra h; push Not at h
          have heps_le : (↑(q j) * α - ↑(p j) : ℝ) ≤ 0 := not_lt.mp heps
          have : (0 : ℝ) ≤ (↑(q j) * α - ↑(p j)) * ↑n := by
            nlinarith [show (↑n : ℝ) ≤ 0 from by exact_mod_cast h]
          linarith
        have h1 : n + -1 * ↑i * ↑(q j) = n - ↑(i * q j) := by push_cast; ring
        rw [h1]
        rcases Int.natAbs_eq n with h | h <;> omega
    have hm0 : m ≠ 0 := by
      intro heq; simp [heq] at hm_eq; omega
    have hml2 : ↑n * α + ↑k + ↑i * |↑(q j) * α - ↑(p j)| = ↑m * α + ↑(l + k) := by
      push_cast; linarith
    have hm_lt2 : m.natAbs < nn := hnn ▸ hm_lt
    have hm_bound : ↑m * α + ↑(l + k) ≤ b + D * ↑N ^ 2 / ↑m.natAbs := by
      exact transfer_increment_bound_gen hA (by linarith : (0 : ℝ) < C).ne' (hq_pos j)
        (h_approx j).2 hj_lower hN hD1 hx i m hm_eq hm0 (l + k) hml2
    rw [hml2]
    exact ih m.natAbs hm_lt2 m hm0 rfl (l + k) hm_bound

set_option linter.style.setOption false in
set_option linter.flexible false in
/-- Every integer `m ≤ b+1` belongs to `H^(N)` if `H` contains all integers in `[b-N, b+1]`. -/
private lemma integers_below_are_in_closure {N : ℕ} {b : ℝ}
    {H : Set ℝ} (hH :
      ∀ (m : ℤ), (b - ↑N ≤ ↑m ∧ ↑m ≤ b + 1) → (↑m : ℝ) ∈ H) :
    ∀ (m : ℤ), (↑m : ℝ) ≤ b + 1 → HSetPow N H (↑m : ℝ) := by
  intro m hm; by_cases hm' : b - N ≤ m <;> simp_all +decide
  · exact HSetPow.base (hH m hm' hm)
  · by_contra h_contra
    obtain ⟨m, hm₁, hm₂⟩ :
        ∃ m : ℤ,
          m ≤ b + 1 ∧ ¬HSetPow N H m ∧
          ∀ n : ℤ, m < n → n ≤ b + 1 → HSetPow N H n := by
      have h_exists_m : ∃ m : ℤ, m ≤ b + 1 ∧ ¬HSetPow N H m := by use m
      obtain ⟨m, hm₁, hm₂⟩ :
          ∃ m : ℤ,
            m ≤ b + 1 ∧ ¬HSetPow N H m ∧
            ∀ n : ℤ, n ≤ b + 1 → ¬HSetPow N H n → n ≤ m := by
        have h_exists_m :
            ∃ m ∈ {n : ℤ | n ≤ b + 1 ∧ ¬HSetPow N H n},
              ∀ n ∈ {n : ℤ | n ≤ b + 1 ∧ ¬HSetPow N H n}, n ≤ m := by
          apply_rules [Int.exists_greatest_of_bdd]
          exact ⟨ ⌊b + 1⌋, fun z hz ↦ Int.le_floor.2 hz.1 ⟩
        aesop
      grind +splitImp
    have hm₃ : ∀ i : ℕ, 1 ≤ i → i ≤ N → HSetPow N H (m + i) := by
      intros i hi₁ hi₂
      exact (by
        convert hm₂.2 (m + i) (by linarith) _ using 1 <;>
          norm_num
        by_cases hi₃ : m + i ≤ b + 1 <;> simp_all +decide
        exact False.elim <| hm₂.1 <| by
          have hmH : (m : ℝ) ∈ H :=
            hH m (by linarith [show (i : ℝ) ≤ N by norm_cast]) hm₁
          simpa using HSetPow.base hmH)
    apply hm₂.left
    exact (by
      apply HSetPow.step
      exacts [zero_lt_one, fun i hi₁ hi₂ ↦ by simpa using hm₃ i hi₁ hi₂])

set_option linter.style.setOption false in
set_option linter.flexible false in
/-- Covering lemma. If `α` has controlled integer approximants, then for every natural `N` and
every real `b` there is a finite set `H ⊆ I(α)` such that `I(α) ∩ (-∞, b] ⊆ H^(N)`, where `H^(N)`
(`HSetPowSet N H`) is the smallest set containing `H` and closed under `N`-step backward
extension. The source's setting `N ≥ 2` is a special case; for `N = 0` every real lies in
`H^(0)`, so `H = ∅` works. -/
lemma lemma2 (α : ℝ) (hα : HasControlledIntegerApproximants α)
    (N : ℕ) (b : ℝ) :
    ∃ H : Set ℝ, H.Finite ∧ H ⊆ I α ∧ I α ∩ Iic b ⊆ HSetPowSet N H := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨∅, Set.finite_empty, Set.empty_subset _, fun x _ ↦ ?_⟩
    change HSetPow 0 (∅ : Set ℝ) x
    exact HSetPow.step 1 one_pos (fun i hi₁ hi₂ ↦ absurd (hi₁.trans hi₂) (by norm_num))
  revert b; intro b
  obtain
    ⟨A, C, p, q, hA_pos, hC_gt1, hq_pos, hq_tendsto, hq_growth, h_approx,
      h_alt_sign⟩ := hα
  set D := A * C^4 + C * (q 0 : ℝ) + 1 with hD_def
  have hD1 : D ≥ A * C^4 :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) zero_le_one
  have hD2 : D > C * (q 0 : ℝ) :=
    lt_add_of_le_of_pos (le_add_of_nonneg_left <| by positivity) zero_lt_one
  refine ⟨{ x : ℝ |
      ∃ n k : ℤ, x = n * α + k ∧ (Int.natAbs n : ℝ) ≤ D * N ∧
        b - N ≤ x ∧ x ≤ b + D * N ^ 2 },
    ?_, ?_, ?_⟩
  · convert seed_set_finite α D N b using 1
  · exact fun x hx ↦ by obtain ⟨ n, k, rfl, hn, hk₁, hk₂ ⟩ := hx; exact ⟨ n, k, rfl ⟩
  · rintro x ⟨ ⟨ n, k, rfl ⟩, hx ⟩
    by_cases hn : n = 0
    · subst n
      have h_integers_below_are_in_closure :
          ∀ m : ℤ, (m : ℝ) ≤ b + 1 →
            HSetPow N
              {x : ℝ |
                ∃ n k : ℤ, x = n * α + k ∧
                  (Int.natAbs n : ℝ) ≤ D * N ∧
                  b - N ≤ x ∧ x ≤ b + D * N ^ 2}
              (m : ℝ) := by
        apply integers_below_are_in_closure
        intro m hm; use 0, m; simp [hm]
        exact ⟨ by positivity, by
          nlinarith [
            show (N : ℝ) ≥ 1 by exact_mod_cast hN,
            show (1 : ℝ) ≤ (N : ℝ) ^ 2 from one_le_pow₀ (by exact_mod_cast hN),
            show (D : ℝ) ≥ 1 by
              exact le_add_of_le_of_nonneg
                (le_add_of_nonneg_of_le (by positivity)
                  (by nlinarith [
                    show (q 0 : ℝ) ≥ 1 by exact_mod_cast hq_pos 0]))
                zero_le_one,
            pow_two (N - 1 : ℝ)] ⟩
      change
        HSetPow N
          {x : ℝ |
            ∃ n k : ℤ, x = n * α + k ∧
              (Int.natAbs n : ℝ) ≤ D * N ∧
              b - N ≤ x ∧ x ≤ b + D * N ^ 2}
          ((0 : ℤ) * α + k)
      simpa using h_integers_below_are_in_closure k
        (by simpa using hx.out.trans (by linarith))
    · change HSetPow N _ _
      apply lemma2_induction_claim hq_pos hq_tendsto hq_growth
        h_approx h_alt_sign hD1 hD2
      · exact fun n' k' hn' hk' hk'' ↦ ⟨ n', k', rfl, hn', hk', hk'' ⟩
      · assumption
      · exact le_add_of_le_of_nonneg hx (by positivity)

/-! ## Section 3: Monotonicity on `I(α)` -/

set_option linter.style.setOption false in
/-- If `f ≤ M` on `H` and `f` satisfies the Kemperman inequality on `H^(N)`,
then `f ≤ M` on `H^(N)`. -/
private lemma closure_boundedness_principle {N : ℕ} (hN : 2 ≤ N) {H : Set ℝ}
    {f : ℝ → ℝ} {M : ℝ}
    (hf_ineq : ∀ x h : ℝ, x ∈ HSetPowSet N H → h > 0 → (x + h) ∈ HSetPowSet N H →
      (x + 2 * h) ∈ HSetPowSet N H → 2 * f x ≤ f (x + h) + f (x + 2 * h))
    (hf_bound : ∀ y, y ∈ H → f y ≤ M) :
    ∀ x, x ∈ HSetPowSet N H → f x ≤ M := by
  intro x hx
  change HSetPow N H x at hx
  induction hx with
  | base h =>
    rename_i x0
    exact hf_bound x0 h
  | step h hh hmem ih =>
    rename_i x0
    have h_ind : f (x0 + h) ≤ M ∧ f (x0 + 2 * h) ≤ M := by
      constructor
      · simpa using
          ih
            1 (by norm_num) (by linarith)
      · simpa using
          ih
            2 (by norm_num) (by linarith)
    contrapose! hf_ineq
    have hx_in_H_pow : x0 ∈ HSetPowSet N H := by
      change HSetPow N H x0
      apply HSetPow.step
      exacts [by assumption, by assumption]
    exact ⟨_, _, hx_in_H_pow, ‹_›, by
      change HSetPow N H (x0 + h)
      simpa using hmem 1 le_rfl (by linarith), by
      change HSetPow N H (x0 + 2 * h)
      simpa using hmem 2 (by linarith) (by linarith), by linarith⟩

/-- `f` is bounded above on `I(α) ∩ (-∞, b]` under controlled approximants. -/
private lemma bounded_on_left_ray_in_I {α : ℝ} (hα : HasControlledIntegerApproximants α)
    {f : ℝ → ℝ}
    (hf : ∀ x ∈ I α, ∀ h : ℝ, h > 0 → (x + h) ∈ I α → (x + 2 * h) ∈ I α →
      2 * f x ≤ f (x + h) + f (x + 2 * h))
    (b : ℝ) :
    BddAbove (f '' (I α ∩ Iic b)) := by
  obtain ⟨H, hH⟩ := lemma2 α hα 2 b
  obtain ⟨M, hM⟩ : ∃ M, ∀ y ∈ H, f y ≤ M := by
    exact ⟨ ∑ y ∈ hH.1.toFinset, |f y|, fun y hy ↦
      le_trans (le_abs_self _)
        (Finset.single_le_sum (fun x _ ↦ abs_nonneg (f x))
          (hH.1.mem_toFinset.mpr hy)) ⟩
  have h_closure_bounded : ∀ x ∈ HSetPowSet 2 H, f x ≤ M := by
    apply closure_boundedness_principle (by norm_num)
    · intros x h hx hh hx' hx''
      apply hf x
      · have h_closure_subset_I : ∀ x ∈ HSetPowSet 2 H, x ∈ I α := by
          intros x hx
          change HSetPow 2 H x at hx
          induction hx
          · exact hH.2.1 ‹_›
          · rename_i k hk₁ hk₂ hk₃
            obtain ⟨ n₁, k₁, hn₁ ⟩ := hk₃ 1 (by norm_num) (by norm_num)
            obtain ⟨ n₂, k₂, hn₂ ⟩ := hk₃ 2 (by norm_num) (by norm_num)
            exact ⟨ n₁ * 2 - n₂, k₁ * 2 - k₂, by
              push_cast at *
              linarith ⟩
        exact h_closure_subset_I x hx
      · exact hh
      · have h_closure : ∀ x ∈ HSetPowSet 2 H, x ∈ I α := by
          intros x hx
          change HSetPow 2 H x at hx
          induction hx
          · exact hH.2.1 ‹_›
          · rename_i k hk₁ hk₂ hk₃
            obtain ⟨ n₁, k₁, hn₁ ⟩ := hk₃ 1 (by norm_num) (by norm_num)
            obtain ⟨ n₂, k₂, hn₂ ⟩ := hk₃ 2 (by norm_num) (by norm_num)
            exact ⟨ n₁ * 2 - n₂, k₁ * 2 - k₂, by
              push_cast at *
              linarith ⟩
        exact h_closure _ hx'
      · have h_closure : ∀ x ∈ HSetPowSet 2 H, x ∈ I α := by
          intros x hx
          change HSetPow 2 H x at hx
          induction hx
          · exact hH.2.1 ‹_›
          · rename_i k hk₁ hk₂ hk₃
            obtain ⟨ n₁, k₁, hn₁ ⟩ := hk₃ 1 (by norm_num) (by norm_num)
            obtain ⟨ n₂, k₂, hn₂ ⟩ := hk₃ 2 (by norm_num) (by norm_num)
            exact ⟨ n₁ * 2 - n₂, k₁ * 2 - k₂, by
              push_cast at *
              linarith ⟩
        exact h_closure _ hx''
    · assumption
  exact ⟨ M, Set.forall_mem_image.2 fun x hx ↦ h_closure_bounded x <| hH.2.2 hx ⟩

/-- `f` is bounded above on `[a,b] ∩ I(α)`. -/
private lemma bounded_on_compact_piece_of_I {α : ℝ} (hα : HasControlledIntegerApproximants α)
    {f : ℝ → ℝ}
    (hf : ∀ x ∈ I α, ∀ h : ℝ, h > 0 → (x + h) ∈ I α → (x + 2 * h) ∈ I α →
      2 * f x ≤ f (x + h) + f (x + 2 * h))
    {a b : ℝ} :
    BddAbove (f '' (I α ∩ Icc a b)) := by
  obtain ⟨ M, hM ⟩ := bounded_on_left_ray_in_I hα hf b
  exact ⟨ M, fun x hx ↦ hM <| by
    obtain ⟨ y, hy, rfl ⟩ := hx
    exact ⟨ y, ⟨ hy.1, hy.2.2 ⟩, rfl ⟩ ⟩

/-- `I(α)` is dense in `ℝ` when `α` is irrational. -/
private lemma I_dense {α : ℝ} (hα : Irrational α) : Dense (I α) := by
  refine fun x ↦ Metric.mem_closure_iff.2 fun ε εpos ↦ ?_
  obtain ⟨n, m, hnm⟩ : ∃ n : ℤ, ∃ m : ℤ, |n * α - m| < ε ∧ 0 < n := by
    obtain ⟨n1, n2, hn1n2, h_interval⟩ :
        ∃ n1 n2 : ℕ,
          n1 < n2 ∧ |Int.fract (n1 * α) - Int.fract (n2 * α)| < ε := by
      have h_pigeonhole :
          ∃ n1 n2 : ℕ,
            n1 < n2 ∧
            ⌊Int.fract (n1 * α) / ε⌋ = ⌊Int.fract (n2 * α) / ε⌋ := by
        by_contra! h
        exact absurd
          (Set.infinite_range_of_injective (fun n m hnm ↦
            le_antisymm
              (not_lt.mp fun contra ↦ h _ _ contra hnm.symm)
              (not_lt.mp fun contra ↦ h _ _ contra hnm)))
          (Set.not_infinite.mpr <|
            Set.Finite.subset
              (Set.finite_Ico (0 : ℤ) (⌈ε⁻¹⌉₊ : ℤ)) <|
              Set.range_subset_iff.mpr fun n ↦
                ⟨ Int.floor_nonneg.mpr <|
                    div_nonneg (Int.fract_nonneg _) εpos.le,
                  Int.floor_lt.mpr <| by
                    simpa using (div_lt_iff₀ εpos).2 (by
                      nlinarith [
                        Nat.le_ceil (ε⁻¹),
                        Int.fract_lt_one ((n : ℝ) * α),
                        mul_inv_cancel₀ εpos.ne']) ⟩)
      obtain ⟨ n1, n2, h1, h2 ⟩ := h_pigeonhole
      rw [Int.floor_eq_iff] at h2
      exact ⟨ n1, n2, h1, abs_lt.mpr ⟨ by
        nlinarith [
          Int.floor_le (Int.fract (n2 * α) / ε),
          Int.lt_floor_add_one (Int.fract (n2 * α) / ε),
          mul_div_cancel₀ (Int.fract (n1 * α)) εpos.ne',
          mul_div_cancel₀ (Int.fract (n2 * α)) εpos.ne'], by
        nlinarith [
          Int.floor_le (Int.fract (n2 * α) / ε),
          Int.lt_floor_add_one (Int.fract (n2 * α) / ε),
          mul_div_cancel₀ (Int.fract (n1 * α)) εpos.ne',
          mul_div_cancel₀ (Int.fract (n2 * α)) εpos.ne'] ⟩ ⟩
    exact ⟨ n2 - n1, ⌊ (n2 : ℝ) * α⌋ - ⌊ (n1 : ℝ) * α⌋, by
      push_cast
      rw [abs_lt]
      constructor <;>
        linarith [
          abs_lt.mp h_interval,
          Int.fract_add_floor ((n2 : ℝ) * α),
          Int.fract_add_floor ((n1 : ℝ) * α)], by linarith ⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |k * (n * α - m) - x| < ε := by
    exact ⟨⌊x / (n * α - m)⌋, by
      have h_nonzero : (n * α - m : ℝ) ≠ 0 :=
        sub_ne_zero_of_ne <| by
          intro h
          exact hα <| ⟨m / n, by
            push_cast
            rw [div_eq_iff (by norm_cast; linarith)]
            linarith⟩
      rw [abs_lt]
      constructor <;>
        nlinarith [
          Int.floor_le (x / (n * α - m)),
          Int.lt_floor_add_one (x / (n * α - m)),
          mul_div_cancel₀ x h_nonzero,
          abs_lt.mp hnm.1] ⟩
  refine ⟨(k * n : ℤ) * α + ((-k * m : ℤ) : ℝ), ⟨ k * n, -k * m, rfl ⟩, ?_⟩
  have h_eq : (k * n : ℤ) * α + ((-k * m : ℤ) : ℝ) = k * (n * α - m) := by
    push_cast
    ring
  rw [Real.dist_eq]
  have hhk : |x - k * (n * α - m)| < ε := by
    simpa [abs_sub_comm] using hk
  convert hhk using 2
  rw [h_eq]

/-- Existence of positive `c, d ∈ I(α)` with `Nc + (N+1)d = b - a`. -/
private lemma choose_positive_c_d_in_I {α : ℝ} (hα : Irrational α)
    {a b : ℝ} (hab : a < b) (hba : b - a ∈ I α) {N : ℕ} (hN : 0 < N) :
    ∃ c d : ℝ, c ∈ I α ∧ d ∈ I α ∧ c > 0 ∧ d > 0 ∧
      ↑N * c + ↑(N + 1) * d = b - a := by
  obtain ⟨t, u, ht⟩ :
      ∃ t u : ℤ,
        (b - a) / (N + 1 : ℝ) < (t : ℝ) * α + u ∧
        (t : ℝ) * α + u < (b - a) / (N : ℝ) := by
    have h_dense : Dense (Set.range (fun p : ℤ × ℤ ↦ (p.1 : ℝ) * α + p.2)) := by
      convert I_dense hα using 1
      exact Set.ext fun x ↦
        ⟨ fun ⟨ p, hp ⟩ ↦ ⟨ p.1, p.2, hp.symm ⟩,
          fun ⟨ n, k, hk ⟩ ↦ ⟨ ⟨ n, k ⟩, hk.symm ⟩ ⟩
    have := h_dense.exists_between
      (show (b - a) / (N + 1 : ℝ) < (b - a) / N from by
        rw [div_lt_div_iff₀] <;>
          nlinarith [show (N : ℝ) ≥ 1 by exact_mod_cast hN])
    simpa only [mem_range, Prod.exists, mem_Ioo, exists_exists_exists_and_eq] using this
  obtain ⟨n_coeff, k_coeff, hn_coeff⟩ :
      ∃ n_coeff k_coeff : ℤ, b - a = n_coeff * α + k_coeff := hba
  obtain ⟨p, r, q, s, hpqr⟩ :
      ∃ p r q s : ℤ,
        N * p + (N + 1) * r = n_coeff ∧
        N * q + (N + 1) * s = k_coeff ∧
        (p : ℝ) * α + q > 0 ∧ (r : ℝ) * α + s > 0 := by
    use (N + 1) * t - n_coeff, -N * t + n_coeff, (N + 1) * u - k_coeff, -N * u + k_coeff
    field_simp at ht
    exact ⟨ by ring, by ring, by push_cast; linarith, by push_cast; linarith ⟩
  refine ⟨p * α + q, r * α + s, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num at *
  · exact ⟨ p, q, rfl ⟩
  · exact ⟨ r, s, by ring ⟩
  · linarith
  · linarith
  · push_cast [← @Int.cast_inj ℝ] at *
    linear_combination hn_coeff.symm + hpqr.1 * α + hpqr.2.1

/-- Restricting `g` to an arithmetic progression in `[a,b] ∩ I(α)` gives a function in `F_N`. -/
private lemma arithmetic_progression_restriction_in_isF {α : ℝ}
    {g : ℝ → ℝ} {a b : ℝ} {c : ℝ} {NN : ℕ}
    (hg : ∀ x ∈ I α ∩ Icc a b, ∀ h : ℝ, h > 0 → (x + h) ∈ I α ∩ Icc a b →
      (x + 2 * h) ∈ I α ∩ Icc a b → 2 * g x ≤ g (x + h) + g (x + 2 * h))
    (hpts : ∀ i : ℕ, i ≤ NN → a + ↑i * c ∈ I α ∩ Icc a b) :
    IsF NN (fun i ↦ g (a + ↑i * c)) := by
  intro i h hh h2h
  have hc0 : 0 ≤ c := by
    have := (hpts 1 (by omega)).2.1
    simpa using this
  rcases hc0.eq_or_lt with hc0 | hc
  · subst hc0
    simp only [mul_zero, add_zero]
    linarith
  convert hg (a + i * c) (hpts i (by linarith)) (h * c) (by positivity) _ _
      using 1 <;>
    push_cast <;>
    ring_nf
  · convert hpts (i + h) (by linarith) using 1; push_cast; ring
  · convert hpts (i + 2 * h) h2h using 1; push_cast; ring

/-- First interpolation bound: `g(a) ≤ g(a + Nc) + 10K/N`. -/
private lemma first_interpolation_bound {α : ℝ}
    {g : ℝ → ℝ} {a b : ℝ} {c : ℝ} {K : ℝ} {N : ℕ}
    (hg : ∀ x ∈ I α ∩ Icc a b, ∀ h : ℝ, h > 0 → (x + h) ∈ I α ∩ Icc a b →
      (x + 2 * h) ∈ I α ∩ Icc a b → 2 * g x ≤ g (x + h) + g (x + 2 * h))
    (hbound : ∀ i : ℕ, i ≤ N → |g (a + ↑i * c)| ≤ K)
    (hpts : ∀ i : ℕ, i ≤ N → a + ↑i * c ∈ I α ∩ Icc a b) :
    g a ≤ g (a + ↑N * c) + 10 * K / ↑N := by
  set φ : ℕ → ℝ := fun i ↦ g (a + i * c)
  have hφ_in_Fn : IsF N φ := by
    apply arithmetic_progression_restriction_in_isF hg hpts
  have := lemma1 hφ_in_Fn hbound
  simpa only [
    mem_inter_iff, mem_Icc, gt_iff_lt, and_imp, le_add_iff_nonneg_right,
    mul_nonneg_iff_of_pos_right, Nat.cast_nonneg, true_and,
    CharP.cast_eq_zero, zero_mul, add_zero, φ] using this

set_option maxHeartbeats 1000000 in
-- The proof does not fit in the default heartbeat limit with this Mathlib.
/-- Second interpolation bound: `g(a + Nc) ≤ g(b) + 10K/(N+1)`. -/
private lemma second_interpolation_bound {α : ℝ}
    {g : ℝ → ℝ} {a b : ℝ} {c d : ℝ} {K : ℝ} {N : ℕ}
    (hg : ∀ x ∈ I α ∩ Icc a b, ∀ h : ℝ, h > 0 → (x + h) ∈ I α ∩ Icc a b →
      (x + 2 * h) ∈ I α ∩ Icc a b → 2 * g x ≤ g (x + h) + g (x + 2 * h))
    (hbound : ∀ i : ℕ, i ≤ N + 1 → |g (a + ↑N * c + ↑i * d)| ≤ K)
    (hpts : ∀ i : ℕ, i ≤ N + 1 → a + ↑N * c + ↑i * d ∈ I α ∩ Icc a b)
    (heq : a + ↑N * c + ↑(N + 1) * d = b) :
    g (a + ↑N * c) ≤ g b + 10 * K / ↑(N + 1) := by
  have h_lemma1 :
      ∀ (f : ℕ → ℝ) (K : ℝ), IsF (N + 1) f →
        (∀ i, i ≤ N + 1 → |f i| ≤ K) →
        f 0 ≤ f (N + 1) + 10 * K / (N + 1) := by
    intros f K hf hbound
    have h_lemma1 : f 0 ≤ f (N + 1) + 10 * K / (N + 1) := by
      have h := lemma1 (n := N + 1) hf hbound
      push_cast at h
      exact h
    exact h_lemma1
  contrapose! h_lemma1
  refine ⟨fun i ↦ g (a + ↑N * c + ↑i * d), K, ?_, hbound, ?_⟩
  · intro i h hi₁ hi₂
    have hd0 : 0 ≤ d := by
      have h0 := (hpts 0 (Nat.zero_le _)).2.2
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      push_cast at heq h0
      nlinarith
    rcases hd0.eq_or_lt with hd0 | hd
    · subst hd0
      simp only [mul_zero, add_zero]
      linarith
    convert hg (a + N * c + i * d) (hpts i (by linarith))
        (h * d) (by positivity) _ _ using 1 <;>
      push_cast <;>
      ring_nf
    · convert hpts (i + h) (by linarith) using 1; push_cast; ring
    · convert hpts (i + h * 2) (by linarith) using 1; push_cast; ring
  · grind

/-- Interpolation estimate: `g(a) ≤ g(b) + 10K(1/N + 1/(N+1))`. -/
private lemma interpolation_estimate {α : ℝ} (hα : Irrational α)
    {g : ℝ → ℝ} {a b : ℝ} {K : ℝ}
    (hab : a ≤ b) (ha : a ∈ I α) (hb : b ∈ I α)
    (hg : ∀ x ∈ I α ∩ Icc a b, ∀ h : ℝ, h > 0 → (x + h) ∈ I α ∩ Icc a b →
      (x + 2 * h) ∈ I α ∩ Icc a b → 2 * g x ≤ g (x + h) + g (x + 2 * h))
    (hbound : ∀ x ∈ I α ∩ Icc a b, |g x| ≤ K)
    {N : ℕ} :
    g a ≤ g b + 10 * K * (1 / ↑N + 1 / ↑(N + 1)) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hbound a ⟨ha, le_rfl, hab⟩)
  rcases hab.eq_or_lt with rfl | hab
  · have : 0 ≤ 10 * K * (1 / (N : ℝ) + 1 / ↑(N + 1)) := by positivity
    linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hga := abs_le.mp (hbound a ⟨ha, le_rfl, hab.le⟩)
    have hgb := abs_le.mp (hbound b ⟨hb, hab.le, le_rfl⟩)
    norm_num
    linarith [hga.1, hga.2, hgb.1, hgb.2]
  have hba : b - a ∈ I α := by
    obtain ⟨n₁, k₁, rfl⟩ := ha
    obtain ⟨n₂, k₂, rfl⟩ := hb
    exact ⟨n₂ - n₁, k₂ - k₁, by push_cast; ring⟩
  obtain ⟨c, d, hc, hd, ceq⟩ := choose_positive_c_d_in_I hα hab hba hN
  have hpts : ∀ i : ℕ, i ≤ N → a + ↑i * c ∈ I α ∩ Icc a b := by
    intros i hi
    exact ⟨by
      obtain ⟨ n, k, rfl ⟩ := ha
      obtain ⟨ n', k', rfl ⟩ := hc
      exact ⟨ n + i * n', k + i * k', by
        push_cast
        ring ⟩, by
      constructor <;>
        push_cast at * <;>
        nlinarith [show (i : ℝ) ≤ N by norm_cast]⟩
  have hpts2 : ∀ i : ℕ, i ≤ N + 1 → a + ↑N * c + ↑i * d ∈ I α ∩ Icc a b := by
    intro i hi
    have h_mem : a + ↑N * c + ↑i * d ∈ I α := by
      rcases hc with ⟨ n₁, k₁, rfl ⟩
      rcases hd with ⟨ n₂, k₂, rfl ⟩
      rcases ha with ⟨ n₃, k₃, rfl ⟩
      exact ⟨ n₃ + N * n₁ + i * n₂, k₃ + N * k₁ + i * k₂, by
        push_cast
        ring ⟩
    have h_bounds : a ≤ a + ↑N * c + ↑i * d ∧ a + ↑N * c + ↑i * d ≤ b := by
      constructor <;> push_cast at * <;> nlinarith [show (i : ℝ) ≤ N + 1 by norm_cast]
    exact ⟨h_mem, h_bounds⟩
  have := first_interpolation_bound hg (fun i hi ↦ hbound _ (hpts i hi)) hpts
  have := second_interpolation_bound hg
    (fun i hi ↦ hbound _ (hpts2 i hi)) hpts2
    (by
      push_cast at *
      linarith)
  grind

set_option maxHeartbeats 5000000 in
-- Generated interpolation simplification exceeds the default heartbeat limit.
/-- `f` is monotone on `I(α)` under controlled approximants and the Kemperman inequality.
No separate irrationality hypothesis is needed. The source's statement, which also assumes
`Irrational α`, is the special case. -/
theorem monotoneOn_I {α : ℝ}
    (hα : HasControlledIntegerApproximants α)
    {f : ℝ → ℝ}
    (hf : ∀ x ∈ I α, ∀ h : ℝ, h > 0 → (x + h) ∈ I α → (x + 2 * h) ∈ I α →
      2 * f x ≤ f (x + h) + f (x + 2 * h)) :
    ∀ a ∈ I α, ∀ b ∈ I α, a ≤ b → f a ≤ f b := by
  -- Controlled approximants force irrationality: for `α = r` rational, `|qⱼ α - pⱼ| ≥ 1 / r.den`
  -- whenever it is nonzero, while it is at most `A / qⱼ → 0`.
  have hα_irr : Irrational α := by
    obtain ⟨A, C, p, q, hA, -, hq_pos, hq_tendsto, -, h_approx, -⟩ := hα
    rintro ⟨r, rfl⟩
    obtain ⟨j, hj⟩ := (hq_tendsto.eventually_gt_atTop (A * r.den)).exists
    obtain ⟨hpos, hle⟩ := h_approx j
    have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hq : (0 : ℝ) < q j := by exact_mod_cast hq_pos j
    have hkey : ((q j : ℝ) * (r : ℝ) - p j) * r.den =
        ((q j * r.num - p j * r.den : ℤ) : ℝ) := by
      push_cast
      rw [Rat.cast_def]
      field_simp
    have hm0 : (q j * r.num - p j * r.den : ℤ) ≠ 0 := by
      intro hm
      have h0 : ((q j : ℝ) * (r : ℝ) - p j) * r.den = 0 := by rw [hkey, hm]; simp
      rcases mul_eq_zero.mp h0 with h | h
      · rw [h, abs_zero] at hpos
        exact lt_irrefl _ hpos
      · exact hden.ne' h
    have hm1 : (1 : ℝ) ≤ |((q j * r.num - p j * r.den : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hm0
    have h1 : 1 ≤ |(q j : ℝ) * (r : ℝ) - p j| * r.den := by
      rw [← abs_of_pos hden, ← abs_mul, hkey]
      exact hm1
    have h2 : A / q j * r.den < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hq]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hle hden.le]
  intro a ha b hb hab
  by_contra h_contra
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ I α ∩ Set.Icc a b, f x ≤ M := by
    have := @bounded_on_compact_piece_of_I α hα
    exact this hf |> fun ⟨ M, hM ⟩ ↦ ⟨ M, fun x hx ↦ hM ⟨ x, hx, rfl ⟩ ⟩
  set g : ℝ → ℝ := fun x ↦ max (f x) (f b)
  have h_interpolation :
      ∀ N : ℕ, 2 ≤ N →
        g a ≤ g b + 10 * max M |f b| * (1 / (N : ℝ) + 1 / (N + 1)) := by
    intros N hN
    have hg_kemperman :
        ∀ x ∈ I α ∩ Set.Icc a b, ∀ h : ℝ, h > 0 →
          (x + h) ∈ I α ∩ Set.Icc a b →
          (x + 2 * h) ∈ I α ∩ Set.Icc a b →
          2 * g x ≤ g (x + h) + g (x + 2 * h) := by
      intro x hx h hh hx' hx''
      have hf_x := hf x hx.1 h hh hx'.1 hx''.1
      by_cases hxb : f x ≤ f b
      · have hleft : g x = f b := by simp [g, max_eq_right hxb]
        have hright₁ : f b ≤ g (x + h) := by
          dsimp [g]
          exact le_max_right _ _
        have hright₂ : f b ≤ g (x + 2 * h) := by
          dsimp [g]
          exact le_max_right _ _
        rw [hleft]
        linarith
      · have hleft : g x = f x := by simp [g, max_eq_left (le_of_not_ge hxb)]
        have hright₁ : f (x + h) ≤ g (x + h) := by
          dsimp [g]
          exact le_max_left _ _
        have hright₂ : f (x + 2 * h) ≤ g (x + 2 * h) := by
          dsimp [g]
          exact le_max_left _ _
        rw [hleft]
        linarith
    have hg_bound : ∀ x ∈ I α ∩ Set.Icc a b, |g x| ≤ max M |f b| := by
      intro x hx
      have hxM : f x ≤ M := hM x hx
      have hupper_fx : f x ≤ max M |f b| := hxM.trans (le_max_left _ _)
      have hupper_fb : f b ≤ max M |f b| := (le_abs_self _).trans (le_max_right _ _)
      have hupper : g x ≤ max M |f b| := by
        dsimp [g]
        exact max_le hupper_fx hupper_fb
      have hlower_fb : -max M |f b| ≤ f b := by
        exact (neg_le_neg (le_max_right M |f b|)).trans (neg_abs_le _)
      have hlower : -max M |f b| ≤ g x := by
        dsimp [g]
        exact hlower_fb.trans (le_max_right _ _)
      exact abs_le.mpr ⟨hlower, hupper⟩
    simpa [Nat.cast_add, Nat.cast_one] using
      interpolation_estimate (N := N) hα_irr hab ha hb hg_kemperman hg_bound
  have h_limit :
      Filter.Tendsto
        (fun N : ℕ ↦ g b + 10 * max M |f b| * (1 / (N : ℝ) + 1 / (N + 1)))
        Filter.atTop (nhds (g b)) := by
    exact le_trans
      (tendsto_const_nhds.add <| tendsto_const_nhds.mul <|
        Filter.Tendsto.add tendsto_one_div_atTop_nhds_zero_nat
          tendsto_one_div_add_atTop_nhds_zero_nat) <|
      by norm_num
  exact absurd
    (le_of_tendsto_of_tendsto tendsto_const_nhds h_limit <|
      Filter.eventually_atTop.mpr ⟨ 2, fun N hN ↦ h_interpolation N hN ⟩)
    (by aesop)

/-! ## Section 4: Pell sequences and existence of controlled approximants -/

/-- The Pell Q-sequence (denominators of convergents of `√2`). -/
private def PellQ : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | (n + 2) => 2 * PellQ (n + 1) + PellQ n

/-- The Pell P-sequence (numerators of convergents of `√2`). -/
private def PellP : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | (n + 2) => 2 * PellP (n + 1) + PellP n

/-- `PellQ n` is always positive. -/
private lemma pellQ_pos (n : ℕ) : 0 < PellQ n := by
  induction n using PellQ.induct with
  | case1 => simp [PellQ]
  | case2 => simp [PellQ]
  | case3 n ih1 ih2 => simp [PellQ]; omega

/-- `PellQ n ≥ n + 1`. -/
private lemma pellQ_ge (n : ℕ) : n + 1 ≤ PellQ n := by
  induction n using PellQ.induct with
  | case1 => simp [PellQ]
  | case2 => simp [PellQ]
  | case3 n ih1 ih2 => simp [PellQ]; omega

/-- `PellQ` tends to infinity. -/
private lemma pellQ_tendsto : Tendsto (fun j ↦ (PellQ j : ℝ)) atTop atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro b; use ⌈b⌉₊; intro n hn
  calc b ≤ ↑⌈b⌉₊ := Nat.le_ceil b
    _ ≤ (n : ℝ) := by exact_mod_cast hn
    _ ≤ (n : ℝ) + 1 := by linarith
    _ ≤ (PellQ n : ℝ) := by exact_mod_cast pellQ_ge n

/-- `PellQ` has growth bounded by factor 3. -/
private lemma pellQ_growth (j : ℕ) : (PellQ (j + 1) : ℝ) ≤ 3 * ↑(PellQ j) := by
  induction j using PellQ.induct with
  | case1 => simp [PellQ]; norm_num
  | case2 => simp [PellQ]; norm_num
  | case3 n ih1 ih2 => simp only [PellQ]; push_cast; nlinarith [pellQ_pos n, pellQ_pos (n + 1)]

/-- `PellQ n ≤ PellP n`. -/
private lemma pellP_ge_pellQ (n : ℕ) : PellQ n ≤ PellP n := by
  induction n using PellP.induct with
  | case1 => simp [PellP, PellQ]
  | case2 => simp [PellP, PellQ]
  | case3 n ih1 ih2 => simp [PellP, PellQ]; omega

/-- `(-1)^(n+2) = (-1)^n`. -/
private lemma neg_one_pow_add_two' (n : ℕ) : (-1 : ℤ)^(n+2) = (-1)^n := by
  rw [pow_add]
  norm_num

/-- The Pell identity and cross-product identity. -/
private lemma pell_both (n : ℕ) :
    ((PellP n : ℤ)^2 - 2 * (PellQ n : ℤ)^2 = (-1)^(n+1)) ∧
    ((PellP (n+1) : ℤ) * PellP n - 2 * (PellQ (n+1) : ℤ) * PellQ n = (-1)^(n+1)) := by
  induction n using PellP.induct with
  | case1 => constructor <;> simp [PellP, PellQ]
  | case2 => constructor <;> simp [PellP, PellQ]
  | case3 n ih_succ ih_n =>
    obtain ⟨d1, c1⟩ := ih_succ; obtain ⟨d0, c0⟩ := ih_n
    have pow_n3 : (-1 : ℤ)^(n+2+1) = (-1)^(n+1) := by
      rw [show n+2+1 = (n+1)+2 from by omega]; exact neg_one_pow_add_two' (n+1)
    have pow_n2 : (-1 : ℤ)^(n+1+1) = -(-1)^(n+1) := by rw [pow_succ]; ring
    rw [pow_n2] at d1 c1; simp only [PellP, PellQ] at c1 ⊢; push_cast at d0 d1 c0 c1 ⊢
    exact ⟨by rw [pow_n3]; nlinarith [d0, d1, c0], by rw [pow_n3]; nlinarith [d0, d1, c0, c1]⟩

/-- The Pell identity over `ℝ`. -/
private lemma pell_identity_real (n : ℕ) :
    (PellP n : ℝ)^2 - 2 * (PellQ n : ℝ)^2 = (-1 : ℝ)^(n+1) := by
  have h := (pell_both n).1
  have :
      ((PellP n : ℤ) : ℝ)^2 - 2 * ((PellQ n : ℤ) : ℝ)^2 =
        ((-1 : ℤ) : ℝ)^(n+1) := by
    exact_mod_cast h
  push_cast at this
  linarith

/-- Sum lower bound for Pell sequences. -/
private lemma pell_sum_ge_q (n : ℕ) :
    (PellQ n : ℝ) ≤ (PellP n : ℝ) + (PellQ n : ℝ) * √2 := by
  have : (PellQ n : ℝ) ≤ (PellP n : ℝ) := by exact_mod_cast pellP_ge_pellQ n
  have : (0 : ℝ) ≤ (PellQ n : ℝ) * √2 := by positivity
  linarith

set_option linter.style.setOption false in
set_option linter.flexible false in
/-- `√2` has controlled integer approximants, using Pell convergents. -/
private lemma sqrt2_has_controlled_approximants : HasControlledIntegerApproximants (√2) := by
  use 1, 3, fun n ↦ PellP n, fun n ↦ PellQ n
  refine ⟨by norm_num, by norm_num, pellQ_pos, mod_cast pellQ_tendsto, ?_, ?_, ?_⟩
  · exact pellQ_growth
  · have h_abs :
      ∀ j,
        |(PellQ j : ℝ) * Real.sqrt 2 - (PellP j : ℝ)| =
          1 / ((PellP j : ℝ) + (PellQ j : ℝ) * Real.sqrt 2) := by
      intro j
      have h_abs_eq :
          (PellQ j : ℝ) * Real.sqrt 2 - (PellP j : ℝ) =
            (-1 : ℝ)^(j + 2) /
              ((PellP j : ℝ) + (PellQ j : ℝ) * Real.sqrt 2) := by
        rw [eq_div_iff]
        · have := pell_identity_real j
          grind +extAll
        · exact ne_of_gt <|
            add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) <|
              mul_pos (Nat.cast_pos.mpr <| pellQ_pos _) <|
                Real.sqrt_pos.mpr zero_lt_two
      norm_num [h_abs_eq, abs_div, abs_mul, abs_of_nonneg, add_nonneg, Real.sqrt_nonneg]
    exact fun j ↦
      ⟨h_abs j ▸ by
          exact one_div_pos.mpr (by
            exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
              (mul_pos (Nat.cast_pos.mpr (pellQ_pos _))
                (Real.sqrt_pos.mpr zero_lt_two))),
        h_abs j ▸ by
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (pellQ_pos _)) (by
            nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two,
              pell_sum_ge_q j])⟩
  · intro j
    have h_factor :
        (PellP j : ℝ) - (PellQ j : ℝ) * Real.sqrt 2 =
          (-1 : ℝ)^(j+1) /
            ((PellP j : ℝ) + (PellQ j : ℝ) * Real.sqrt 2) ∧
        (PellP (j + 1) : ℝ) - (PellQ (j + 1) : ℝ) * Real.sqrt 2 =
          (-1 : ℝ)^(j+2) /
            ((PellP (j + 1) : ℝ) +
              (PellQ (j + 1) : ℝ) * Real.sqrt 2) := by
      constructor <;> rw [eq_div_iff]
      · have := pell_identity_real j
        convert this using 1; ring_nf; norm_num
      · exact ne_of_gt <|
          add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) <|
            mul_pos (Nat.cast_pos.mpr <| pellQ_pos _) <|
              Real.sqrt_pos.mpr zero_lt_two
      · convert pell_identity_real (j + 1) using 1; ring_nf; norm_num
      · exact ne_of_gt
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
            (mul_pos (Nat.cast_pos.mpr (pellQ_pos _))
              (Real.sqrt_pos.mpr zero_lt_two)))
    simp_all +decide [pow_succ, div_eq_mul_inv]
    have h_inv_pos :
        0 < (PellP j + PellQ j * Real.sqrt 2)⁻¹ := by
      exact inv_pos.mpr (by
        exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
          (mul_pos (Nat.cast_pos.mpr (pellQ_pos _))
            (Real.sqrt_pos.mpr zero_lt_two)))
    have h_succ_inv_pos :
        0 < (PellP (j + 1) + PellQ (j + 1) * Real.sqrt 2)⁻¹ := by
      exact inv_pos.mpr (by
        exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
          (mul_pos (Nat.cast_pos.mpr (pellQ_pos _))
            (Real.sqrt_pos.mpr zero_lt_two)))
    rcases Nat.even_or_odd j with h | h <;>
      rw [h.neg_one_pow] at * <;>
      nlinarith [h_inv_pos, h_succ_inv_pos]

/-- There exists an irrational number with controlled integer approximants. -/
private lemma exists_irrational_controlled :
    ∃ α : ℝ, Irrational α ∧ HasControlledIntegerApproximants α :=
  ⟨√2, irrational_sqrt_two, sqrt2_has_controlled_approximants⟩

/-! ## Section 5: Final theorem -/

/-- If `f : ℝ → ℝ` satisfies `2f(x) ≤ f(x+h) + f(x+2h)` for all `x` and `h > 0`,
then `f` is monotone. -/
theorem erdos_1125 {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, ∀ h : ℝ, h > 0 → 2 * f x ≤ f (x + h) + f (x + 2 * h)) :
    Monotone f := by
  obtain ⟨α, -, hα⟩ := exists_irrational_controlled
  intro a b hab
  by_cases h_cases : b - a = 0
  · rw [sub_eq_zero.mp h_cases]
  · have := @monotoneOn_I α hα (fun x ↦ f (a + (b - a) * x)) ?_
    · have h0 : (0 : ℝ) ∈ I α := by
        refine ⟨0, 0, ?_⟩
        norm_num
      have h1 : (1 : ℝ) ∈ I α := by
        refine ⟨0, 1, ?_⟩
        norm_num
      have hmono := this 0 h0 1 h1 (by norm_num)
      simpa using hmono
    · exact fun x hx h hh hx' hx'' ↦ by
        have h_step : 0 < (b - a) * h :=
          mul_pos (lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm h_cases)) hh
        convert hf (a + (b - a) * x) ((b - a) * h) h_step using 1
        ring_nf

end MathlibExt.Analysis.ErdosProblem1125
