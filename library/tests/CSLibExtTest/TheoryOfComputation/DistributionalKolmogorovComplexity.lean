/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.DistributionalKolmogorovComplexity
public import CSLibExt.Computability.Kolmogorov.TimeBounded
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-! # Distributional Kolmogorov complexity: consumer shapes, the singleton case and axioms -/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

open Cslib.Kolmogorov

section Laws

variable (U : List Bool → List Bool → List Bool → ℕ → Option (List Bool))

-- The four laws, in the stated form.
example (t : ℕ) (lam : ℝ≥0∞) (x : List Bool) (m : ℕ) (D : PMF (Fin m → Bool))
    (r : List Bool) :
    (distributionalKolmogorovComplexity U).1.1 t lam x m D r =
      ⨅ (d : List Bool) (_ : lam ≤ D.toOuterMeasure {y | U d (List.ofFn y) r t = some x}),
        (d.length : ℕ∞) :=
  (distributionalKolmogorovComplexity U).2.1 t lam x m D r

example (t : ℕ) (lam : ℝ≥0∞) (x : List Bool) (m : ℕ) (D : PMF (Fin m → Bool)) :
    (distributionalKolmogorovComplexity U).1.2.1 t lam x m D =
      (distributionalKolmogorovComplexity U).1.1 t lam x m D [] :=
  (distributionalKolmogorovComplexity U).2.2.1 t lam x m D

example (τ : ℕ → ℕ) (lam : ℝ≥0∞) (x : List Bool) (m : ℕ) (D : PMF (Fin m → Bool)) :
    (distributionalKolmogorovComplexity U).1.2.2.1 τ lam x m D =
      (distributionalKolmogorovComplexity U).1.2.1 (τ (x.length + m)) lam x m D :=
  (distributionalKolmogorovComplexity U).2.2.2.1 τ lam x m D

example (t : ℕ) (lam : ℝ≥0∞) (x : List Bool) (m : ℕ) (D : PMF (Fin m → Bool)) :
    (distributionalKolmogorovComplexity U).1.2.2.2 t lam x m D =
      ⨅ (s : ℕ) (_ : 3 * 2 ^ t ≤ 4 * Nat.card {r : Fin t → Bool //
          (distributionalKolmogorovComplexity U).1.1 t lam x m D (List.ofFn r) ≤ s}),
        (s : ℕ∞) :=
  (distributionalKolmogorovComplexity U).2.2.2.2 t lam x m D

-- With threshold `0` every program qualifies, so the complexity is `0`.
example (t : ℕ) (x : List Bool) (m : ℕ) (D : PMF (Fin m → Bool)) (r : List Bool) :
    (distributionalKolmogorovComplexity U).1.1 t 0 x m D r = 0 := by
  rw [(distributionalKolmogorovComplexity U).2.1]
  refine le_antisymm ?_ zero_le
  refine (iInf₂_le ([] : List Bool) ?_).trans_eq ?_
  · exact zero_le
  · simp

end Laws

-- An interface that prints nothing: no program qualifies for a positive threshold, so the
-- complexity is infinite.
example (t : ℕ) (lam : ℝ≥0∞) (hlam : 0 < lam) (x : List Bool) (m : ℕ)
    (D : PMF (Fin m → Bool)) (r : List Bool) :
    (distributionalKolmogorovComplexity fun _ _ _ _ => none).1.1 t lam x m D r = ⊤ := by
  rw [(distributionalKolmogorovComplexity _).2.1]
  simp [not_le_of_gt hlam]

section Singleton

variable {k : ℕ} {State : Type*}

open Classical in
/-- The interface of a multi-tape Turing machine `M`: the program `d` with auxiliary input `y`
prints `x` within `t` steps when the run of `M` on `1^{|y|} 0 y d` has halted after `t` steps
with `x` on its output tape; the random string is ignored. -/
private noncomputable def tmInterface (M : _root_.Turing.MultiTapeTM k Bool State) :
    List Bool → List Bool → List Bool → ℕ → Option (List Bool) :=
  fun d y _ t =>
    if (M.runFrom (M.initCfg (pairDescribe y d)) t).Halted then
      some (M.runFrom (M.initCfg (pairDescribe y d)) t).output
    else none

-- The remark of the page: for the singleton distribution on `y` and a threshold in `(0, 1]`,
-- the distributional complexity of a Turing machine is its conditional time-bounded
-- complexity `K^t(x | y)` (with the constant time bound `t`).
example (M : _root_.Turing.MultiTapeTM k Bool State) (t : ℕ) (lam : ℝ≥0∞) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (x : List Bool) (m : ℕ) (y : Fin m → Bool) :
    (distributionalKolmogorovComplexity (tmInterface M)).1.2.1 t lam x m (PMF.pure y) =
      timeBoundedKGiven M (fun _ => t) x (List.ofFn y) := by
  rw [(distributionalKolmogorovComplexity _).2.2.1, (distributionalKolmogorovComplexity _).2.1,
    timeBoundedKGiven_eq]
  refine iInf_congr fun d => iInf_congr_Prop ?_ fun _ => rfl
  have hU : tmInterface M d (List.ofFn y) [] t = some x ↔
      (M.runFrom (M.initCfg (pairDescribe (List.ofFn y) d)) t).Halted ∧
        (M.runFrom (M.initCfg (pairDescribe (List.ofFn y) d)) t).output = x := by
    unfold tmInterface
    split_ifs with h
    · exact ⟨fun e => ⟨h, Option.some_injective _ e⟩, fun h' => by rw [h'.2]⟩
    · exact iff_of_false (by simp) fun h' => h h'.1
  rw [computes_and_runsInTime_iff, ← hU, PMF.toOuterMeasure_pure_apply]
  split_ifs with hy
  · exact iff_of_true hlam1 hy
  · exact iff_of_false (not_le_of_gt hlam0) hy

end Singleton

#print axioms distributionalKolmogorovComplexity

end
