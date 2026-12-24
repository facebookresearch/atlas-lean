/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Finite propagation of Picard iteration in a triangular cascade

Coordinate $i$ reads only earlier coordinates. Regardless of the starting paths, its Picard
integral iterates agree from round $i+1$ onward, on the whole real line. If the coordinate
spaces are real Banach spaces and each drift is jointly continuous in time and the earlier
coordinates, the stabilized paths form the unique global solution.
-/

public section

open Function MeasureTheory intervalIntegral

namespace MathlibExt.TriangularPicard

variable {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- **A simultaneous Picard step for strictly triangular coordinate equations.**
The new path in coordinate $i$ starts at $a_i$ at time $t_0$ and integrates the drift $F_i$
evaluated on the input paths with indices below $i$. The interval integrals are Bochner
integrals, taken to be zero for nonintegrable data or incomplete target spaces.

Source: proved here. -/
@[expose] noncomputable def step
    (F : (i : ℕ) → ℝ → ((j : Fin i) → E j) → E i) (t₀ : ℝ) (a : (i : ℕ) → E i)
    (u : (i : ℕ) → ℝ → E i) (i : ℕ) (t : ℝ) : E i :=
  a i + ∫ s in t₀..t, F i s (fun j ↦ u j s)

private lemma step_congr (F : (i : ℕ) → ℝ → ((j : Fin i) → E j) → E i)
    (t₀ : ℝ) (a : (i : ℕ) → E i) {u v : (i : ℕ) → ℝ → E i} {i : ℕ}
    (h : ∀ j : Fin i, u j = v j) : step F t₀ a u i = step F t₀ a v i := by
  funext t; unfold step; congr 1; apply integral_congr; intro s _
  exact congrArg (F i s) (funext fun j ↦ congrFun (h j) s)

/-- **Picard rounds past a coordinate's depth agree there for all times and all seeds.**
For a strictly triangular cascade indexed from zero, choose any starting paths and any two
round counts $k,l>i$. Their outputs in coordinate $i$ are the same function of time.
This is a statement about the integral operator, without a continuity hypothesis on the drift.

Source: proved here. -/
theorem rounds_agree (F : (i : ℕ) → ℝ → ((j : Fin i) → E j) → E i)
    (t₀ : ℝ) (a : (i : ℕ) → E i) (u v : (i : ℕ) → ℝ → E i) (i k l : ℕ)
    (hk : i < k) (hl : i < l) :
    ((step F t₀ a)^[k] u) i = ((step F t₀ a)^[l] v) i := by
  induction k generalizing i l with
  | zero => omega
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [iterate_succ_apply' _ k u, iterate_succ_apply' _ l v]
      exact step_congr F t₀ a fun j ↦ ih j l (by have := j.isLt; omega) (by have := j.isLt; omega)

omit [∀ i, NormedSpace ℝ (E i)] in
private lemma drift_cont {F : (i : ℕ) → ℝ → ((j : Fin i) → E j) → E i}
    (hF : ∀ i, Continuous (uncurry (F i))) (i : ℕ) (u : (i : ℕ) → ℝ → E i)
    (hu : ∀ j : Fin i, Continuous (u j)) : Continuous (fun t ↦ F i t (fun j ↦ u j t)) :=
  (hF i).comp (continuous_id.prodMk (continuous_pi hu))

variable [∀ i, CompleteSpace (E i)]

private lemma fixed_iff_solves {F : (i : ℕ) → ℝ → ((j : Fin i) → E j) → E i}
    (hF : ∀ i, Continuous (uncurry (F i))) (t₀ : ℝ) (a : (i : ℕ) → E i)
    (u : (i : ℕ) → ℝ → E i) : step F t₀ a u = u ↔
    ∀ i, u i t₀ = a i ∧ ∀ t, HasDerivAt (u i) (F i t (fun j ↦ u j t)) t := by
  constructor
  · intro fixed i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have cont := drift_cont hF i u fun j ↦ continuous_iff_continuousAt.mpr
        fun t ↦ ((ih j j.isLt).2 t).continuousAt
      refine ⟨?_, fun t ↦ ?_⟩
      · simpa [step] using (congrFun (congrFun fixed i) t₀).symm
      · have D := ((cont.integral_hasStrictDerivAt t₀ t).hasDerivAt).const_add (a i)
        change HasDerivAt (step F t₀ a u i) _ t at D; rwa [fixed] at D
  · intro sol; funext i t
    have cont := drift_cont hF i u fun j ↦ continuous_iff_continuousAt.mpr
      fun s ↦ ((sol j).2 s).continuousAt
    rw [step, integral_eq_sub_of_hasDerivAt (fun s _ ↦ (sol i).2 s) (cont.intervalIntegrable ..),
      (sol i).1]; abel

/-- **Diagonal Picard rounds give the unique global solution of a continuous triangular cascade.**
Let coordinate $i$ take values in a real Banach space $E_i$, and let its drift depend
continuously on time and on coordinates $0,\ldots,i-1$. For any initial data and any seed,
take coordinate $i$ from Picard round $i+1$. The resulting paths solve all the initial value
equations on the real line, and every solution agrees with them. No Lipschitz bound is needed.

Source: proved here. -/
theorem diagonal_unique_solution {F : (i : ℕ) → ℝ → ((j : Fin i) → E j) → E i}
    (hF : ∀ i, Continuous (uncurry (F i))) (t₀ : ℝ) (a : (i : ℕ) → E i)
    (seed : (i : ℕ) → ℝ → E i) :
    let y := fun i : ℕ ↦ ((step F t₀ a)^[i+1] seed) i
    (∀ i, y i t₀ = a i ∧ ∀ t, HasDerivAt (y i) (F i t (fun j ↦ y j t)) t) ∧
      ∀ v : (i : ℕ) → ℝ → E i, (∀ i, v i t₀ = a i ∧
        ∀ t, HasDerivAt (v i) (F i t (fun j ↦ v j t)) t) → v = y := by
  let P := step F t₀ a
  let y := fun i : ℕ ↦ (P^[i+1] seed) i
  have fixY : P y = y := by
    funext i; change P y i = (P^[i+1] seed) i; rw [iterate_succ_apply']
    apply step_congr; intro j
    exact rounds_agree F t₀ a seed seed j (j+1) i (by omega) j.isLt
  refine ⟨(fixed_iff_solves hF t₀ a y).mp fixY, ?_⟩
  intro v hv; have fixV : IsFixedPt P v := (fixed_iff_solves hF t₀ a v).mpr hv
  funext i; change v i = (P^[i+1] seed) i
  calc v i = (P^[i+1] v) i := congrFun (fixV.iterate (i+1)).symm i
       _ = _ := rounds_agree F t₀ a v seed i _ _ (by omega) (by omega)

/-- **Coordinatewise finite termination need not occur in any common Picard round.**
There is a continuous real triangular cascade with zero initial data and zero seed such that,
at round $k$, coordinate $i$ is $t^{i+1}$ for $i<k$ and identically zero for $i\ge k$.
Thus each coordinate needs exactly its depth plus one rounds: at time one every unfinished
coordinate still differs by one from its eventual value.

Source: proved here. -/
theorem sharp_rounds : ∃ F : (i : ℕ) → ℝ → (Fin i → ℝ) → ℝ,
    (∀ i, Continuous (uncurry (F i))) ∧ ∀ k i : ℕ, ∀ t : ℝ,
      ((step (E := fun _ ↦ ℝ) F 0 (fun _ ↦ 0))^[k] (fun _ _ ↦ 0)) i t =
        if i < k then t ^ (i+1) else 0 := by
  let F : (i : ℕ) → ℝ → (Fin i → ℝ) → ℝ
    | 0 => fun _ _ ↦ 1
    | i+1 => fun _ u ↦ ((i : ℝ)+2) * u (Fin.last i)
  refine ⟨F, ?_, ?_⟩
  · intro i; cases i with
    | zero => exact continuous_const
    | succ i => exact continuous_const.mul ((continuous_apply (Fin.last i)).comp continuous_snd)
  · intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro i t; rw [iterate_succ_apply']; cases i with
      | zero => simp [step,F]
      | succ i =>
        simp only [step, F, Fin.val_last, zero_add, ih, Nat.succ_lt_succ_iff]
        by_cases hi : i < k
        · simp only [ite_eq_left hi, intervalIntegral.integral_const_mul, integral_pow]
          push_cast; field_simp; ring
        · simp [hi]

end MathlibExt.TriangularPicard
