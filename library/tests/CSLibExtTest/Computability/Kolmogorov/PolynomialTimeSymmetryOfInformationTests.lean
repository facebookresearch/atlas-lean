/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.PolynomialTimeSymmetryOfInformation
import CSLibExt.Computability.Machines.Turing.MultiTape.Basic

public section

/-!
# Tests for the hypothesis of polynomial-time symmetry of information

The two special cases unfold to their inequalities. The hypothesis holds for the length of a string
as a complexity measure, and for a machine and an interface that print nothing. It fails for a
conditional measure equal to the length when the unconditional one is zero, and for a machine and
an interface that print only the pair description of two empty strings. The reverse inequality can
fail for a machine that is not universal.
-/

open Cslib.Kolmogorov Turing
open Cslib.ProbabilisticTimeBoundedKolmogorovComplexityWanted

namespace CSLibExtTest.Computability.Kolmogorov.PolynomialTimeSymmetryOfInformation

/-! ### The two measures of the hypothesis -/

example {k : ℕ} {State : Type*} (U : MultiTapeTM k Bool State) :
    TimeBoundedKSymmetryOfInformation U ↔
      ∃ (p : Polynomial ℕ) (c : ℕ), ∀ (x y : List Bool) (t : ℕ), x.length + y.length ≤ t →
        timeBoundedKGiven U (fun _ ↦ p.eval t) x y + timeBoundedK U (fun _ ↦ p.eval t) y ≤
          timeBoundedK U (fun _ ↦ t) (pairDescribe x y) + ((c * Nat.clog 2 t : ℕ) : ℕ∞) :=
  Iff.rfl

example (U : List Bool → List Bool → List Bool → ℕ → Option (List Bool)) :
    ProbabilisticTimeBoundedKSymmetryOfInformation U ↔
      ∃ (p : Polynomial ℕ) (c : ℕ), ∀ (x y : List Bool) (t : ℕ), x.length + y.length ≤ t →
        (probabilisticTimeBoundedKolmogorovComplexity U).1.1 (p.eval t) x y +
            (probabilisticTimeBoundedKolmogorovComplexity U).1.2.1 (p.eval t) y ≤
          (probabilisticTimeBoundedKolmogorovComplexity U).1.2.1 t (pairDescribe x y) +
            ((c * Nat.clog 2 t : ℕ) : ℕ∞) :=
  Iff.rfl

/-! ### Measures given by a formula -/

/-- The length satisfies the hypothesis: `|x| + |y|` is at most the length `2|x| + |y| + 1` of the
pair description. -/
theorem length_symmetryOfInformation :
    PolynomialTimeSymmetryOfInformation (fun _ x ↦ (x.length : ℕ∞))
      fun _ x _ ↦ (x.length : ℕ∞) := by
  refine ⟨0, 0, fun x y t _ ↦ ?_⟩
  beta_reduce
  have : x.length + y.length ≤ (pairDescribe x y).length + 0 * Nat.clog 2 t := by
    simp only [pairDescribe, List.length_append, List.length_replicate, List.length_cons]
    omega
  exact_mod_cast this

/-- The error term is only logarithmic in `t`: with `μ^t(x) = 0` and `μ^t(x | y) = |x|` the
hypothesis fails, whatever the polynomial. -/
example : ¬ PolynomialTimeSymmetryOfInformation (fun _ _ ↦ 0) fun _ x _ ↦ (x.length : ℕ∞) := by
  rintro ⟨_, c, h⟩
  have h1 := h (List.replicate (2 ^ (4 * c)) true) [] (2 ^ (4 * c)) (by simp)
  simp only [List.length_replicate, add_zero, zero_add, Nat.clog_pow _ _ one_lt_two] at h1
  have h2 : 2 ^ (4 * c) ≤ c * (4 * c) := by exact_mod_cast h1
  have h3 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  have h4 : (c + 1) ^ 4 ≤ 2 ^ (4 * c) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h3 4
  nlinarith [sq_nonneg c, sq_nonneg (c ^ 2)]

/-- The form with a real constant and the real logarithm, for the length. -/
example : ∃ (_ : Polynomial ℕ) (c : ℝ), ∀ (x y : List Bool) (t n : ℕ), x.length + y.length ≤ t →
    ((pairDescribe x y).length : ℕ∞) = n →
      ∃ a b : ℕ, (x.length : ℕ∞) = a ∧ (y.length : ℕ∞) = b ∧
        (a + b : ℝ) ≤ n + c * Real.logb 2 t :=
  polynomialTimeSymmetryOfInformation_iff_real.1 length_symmetryOfInformation

/-! ### Machines -/

/-- With time bound zero the right side of the inequality for `K^t` is infinite. -/
example {k : ℕ} {State : Type*} (U : MultiTapeTM k Bool State) (x : List Bool) :
    timeBoundedK U (fun _ ↦ 0) x = ⊤ := by
  simp only [timeBoundedK_eq, iInf_eq_top]
  intro p hp
  exact absurd (computes_and_runsInTime_iff.1 hp).1 (by simp [MultiTapeTM.runFrom])

/-- A machine that halts after one step, with the output given by `out`. -/
noncomputable def oneStep (out : Option Bool) : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ ↦ ⟨0, fun _ ↦ (none, 0), out, none⟩

/-- On every input, `oneStep out` halts within one step with the output given by `out`. -/
theorem oneStep_computes (out : Option Bool) (w : List Bool) :
    (oneStep out).Computes w out.toList ∧ (oneStep out).RunsInTime w 1 := by
  refine computes_and_runsInTime_iff.2 ?_
  have hs : ((oneStep out).initCfg w).state = some () := rfl
  simp only [MultiTapeTM.runFrom, Function.iterate_one, MultiTapeTM.step_of_state hs]
  simp only [oneStep, MultiTapeTM.tr_ofTr]
  exact ⟨rfl, by cases out <;> rfl⟩

/-- A machine that prints nothing never prints a pair description, so `K^t(x, y)` is infinite for it
and the hypothesis holds: without universality the hypothesis can hold for a trivial reason. -/
example : TimeBoundedKSymmetryOfInformation (oneStep none) := by
  refine ⟨0, 0, fun x y t _ ↦ ?_⟩
  have : timeBoundedK (oneStep none) (fun _ ↦ t) (pairDescribe x y) = ⊤ := by
    simp only [timeBoundedK_eq, iInf_eq_top]
    intro p hp
    have := Cslib.Turing.MultiTapeTM.computes_unique hp.1 (oneStep_computes none p).1
    simp [pairDescribe] at this
  simp [this]

/-- A machine that prints only the description `0` of two empty strings: `K^1(ε, ε) = 0`, while
`K^s(ε | ε)` is infinite for every `s`, so the hypothesis fails. -/
example : ¬ TimeBoundedKSymmetryOfInformation (oneStep (some false)) := by
  rintro ⟨p, c, h⟩
  have h1 := h [] [] 1 (by simp)
  have hpair : timeBoundedK (oneStep (some false)) (fun _ ↦ 1) (pairDescribe [] []) = 0 := by
    rw [timeBoundedK_eq]
    exact nonpos_iff_eq_zero.1 (iInf₂_le [] (oneStep_computes (some false) []))
  have hcond : timeBoundedKGiven (oneStep (some false)) (fun _ ↦ p.eval 1) [] [] = ⊤ := by
    simp only [timeBoundedKGiven_eq, iInf_eq_top]
    intro q hq
    have := Cslib.Turing.MultiTapeTM.computes_unique hq.1 (oneStep_computes (some false) _).1
    simp at this
  simp [hpair, hcond] at h1

/-- The reverse inequality can fail for a machine that is not universal: for one that prints
nothing, `K^1(ε) = K^1(ε | ε) = 0`, while `K^s(ε, ε)` is infinite for every `s`. -/
example : ¬ ∃ (p : Polynomial ℕ) (c : ℕ), ∀ (x y : List Bool) (t : ℕ), x.length + y.length ≤ t →
    timeBoundedK (oneStep none) (fun _ ↦ p.eval t) (pairDescribe x y) ≤
      timeBoundedK (oneStep none) (fun _ ↦ t) y + timeBoundedKGiven (oneStep none) (fun _ ↦ t) x y +
        ((c * Nat.clog 2 t : ℕ) : ℕ∞) := by
  rintro ⟨p, c, h⟩
  have h1 := h [] [] 1 (by simp)
  have hpair : timeBoundedK (oneStep none) (fun _ ↦ p.eval 1) (pairDescribe [] []) = ⊤ := by
    simp only [timeBoundedK_eq, iInf_eq_top]
    intro q hq
    have := Cslib.Turing.MultiTapeTM.computes_unique hq.1 (oneStep_computes none q).1
    simp [pairDescribe] at this
  have hplain : timeBoundedK (oneStep none) (fun _ ↦ 1) [] = 0 := by
    rw [timeBoundedK_eq]
    exact nonpos_iff_eq_zero.1 (iInf₂_le [] (oneStep_computes none []))
  have hcond : timeBoundedKGiven (oneStep none) (fun _ ↦ 1) [] [] = 0 := by
    rw [timeBoundedKGiven_eq]
    exact nonpos_iff_eq_zero.1 (iInf₂_le [] (oneStep_computes none (pairDescribe [] [])))
  simp [hpair, hplain, hcond] at h1

/-! ### Timed execution interfaces -/

/-- An interface that prints only `0`: `pK^t(ε, ε) = 0`, while `pK^s(ε | ε)` is infinite for every
`s`, so the hypothesis fails. -/
example : ¬ ProbabilisticTimeBoundedKSymmetryOfInformation fun _ _ _ _ ↦ some [false] := by
  rintro ⟨p, c, h⟩
  have h1 := h [] [] 1 (by simp)
  have hpair : (probabilisticTimeBoundedKolmogorovComplexity
      fun _ _ _ _ ↦ some [false]).1.2.1 1 (pairDescribe [] []) = 0 := by
    rw [(probabilisticTimeBoundedKolmogorovComplexity _).2.2.1,
      (probabilisticTimeBoundedKolmogorovComplexity _).2.1]
    refine nonpos_iff_eq_zero.1 (sInf_le ⟨0, by simp, ?_⟩)
    simp [publicRandomSuccessCount, pairDescribe]
  have hcond : (probabilisticTimeBoundedKolmogorovComplexity
      fun _ _ _ _ ↦ some [false]).1.1 (p.eval 1) [] [] = ⊤ := by
    rw [(probabilisticTimeBoundedKolmogorovComplexity _).2.1, sInf_eq_top]
    rintro _ ⟨k, rfl, hk⟩
    simp [publicRandomSuccessCount] at hk
  simp [hpair, hcond] at h1

/-- An interface that prints nothing: every complexity is infinite and the hypothesis holds. -/
example : ProbabilisticTimeBoundedKSymmetryOfInformation fun _ _ _ _ ↦ none := by
  refine ⟨0, 0, fun x y t _ ↦ ?_⟩
  have : (probabilisticTimeBoundedKolmogorovComplexity
      fun _ _ _ _ ↦ none).1.2.1 t (pairDescribe x y) = ⊤ := by
    rw [(probabilisticTimeBoundedKolmogorovComplexity _).2.2.1,
      (probabilisticTimeBoundedKolmogorovComplexity _).2.1, sInf_eq_top]
    rintro _ ⟨k, rfl, hk⟩
    simp [publicRandomSuccessCount] at hk
  simp [this]

end CSLibExtTest.Computability.Kolmogorov.PolynomialTimeSymmetryOfInformation
