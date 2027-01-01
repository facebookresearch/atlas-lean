/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.SupportComponents
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Euler characteristics of twists by one line bundle

For nonnegative powers, the iterated differences are mixed differences with repetitions.
One more difference than the dimension of the support gives zero. Newton interpolation
then computes the twist polynomial and identifies its top coefficient, also when the
actual degree is smaller than the dimension bound.
-/

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry fwdDiff
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

section Interpolation

open Polynomial Finset

private lemma newton_sum {g : ℕ → ℚ} {d : ℕ} (h : ∀ n, (Δ_[1]^[d + 1] g) n = 0) (m : ℕ) :
    g m = ∑ i ∈ range (d + 1), m.choose i • (Δ_[1]^[i] g) 0 := by
  have hz {i : ℕ} (hi : d + 1 ≤ i) : ∀ t, (Δ_[1]^[i] g) t = 0 := by
    induction hi with
    | refl => exact h
    | step _ ih =>
      intro t
      rw [Function.iterate_succ_apply', fwdDiff, ih, ih, sub_zero]
  have he := shift_eq_sum_fwdDiff_iter 1 g m 0
  rw [zero_add, smul_eq_mul, mul_one] at he
  rw [he]
  rcases le_total m d with hmd | hdm
  · apply sum_subset (range_mono (Nat.succ_le_succ hmd))
    intro i _ hi
    rw [mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt hi, zero_smul]
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ hdm))
    intro i _ hi
    rw [mem_range, not_lt] at hi
    rw [hz hi, smul_zero]

private lemma interpolate {g : ℕ → ℚ} {d : ℕ} (h : ∀ n, (Δ_[1]^[d + 1] g) n = 0) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧ (∀ n : ℕ, P.eval (n : ℚ) = g n) ∧
      (d.factorial : ℚ) * P.coeff d = (Δ_[1]^[d] g) 0 := by
  let P (i : ℕ) := ((Δ_[1]^[i] g) 0) • preHilbertPoly ℚ i i
  have hP (i : ℕ) : (P i).natDegree ≤ i :=
    (natDegree_smul_le _ _).trans (natDegree_preHilbertPoly ℚ i i).le
  refine ⟨∑ i ∈ range (d + 1), P i, natDegree_sum_le_of_forall_le _ _
    (fun i hi ↦ (hP i).trans (Nat.le_of_lt_succ (mem_range.mp hi))), fun n ↦ ?_, ?_⟩
  · rw [newton_sum h n, eval_finsetSum]
    apply sum_congr rfl
    intro i _
    simp only [P, ← C_mul', eval_mul, eval_C,
      preHilbertPoly_eq_choose_add_sub ℚ i (k := i) (n := n) (by omega), Nat.add_sub_cancel,
      nsmul_eq_mul]
    exact mul_comm _ _
  · rw [finsetSum_coeff, sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_self d))]
    · simp only [P, ← C_mul', coeff_C_mul, coeff_preHilbertPoly_self]
      have hn : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
      field_simp
    · intro i hi hne
      exact coeff_eq_zero_of_natDegree_lt ((hP i).trans_lt
        (lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hne))

end Interpolation

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

private lemma difference_twist (L F : X.Modules) (d t : ℕ) :
    (Δ_[1]^[d] (fun n : ℕ ↦ (chi f ((fun E ↦ L ⊗ E)^[n] F) : ℚ))) t =
      (mix f d (fun _ ↦ L) ((fun E ↦ L ⊗ E)^[t] F) : ℚ) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih,
      Function.iterate_succ_apply', mix_succ f d, Int.cast_sub]
    rfl

/-- **The Euler characteristics of twists are given by a polynomial.**
If `X` is proper over a field and `F` is coherent and supported in a closed set of
dimension at most `d`, then its Euler characteristics after twisting by the nonnegative
powers of any line bundle `L` agree with a rational polynomial of degree at most `d`.
Its `d`-th forward difference at every natural number is the mixed difference in `d`
copies of `L`. Its coefficient of order `d` equals that integer divided by `d!`, or
equivalently the sum of the intersection numbers on the reduced top-dimensional
components of the support bound, weighted by the stalk lengths and divided by `d!`.
The coefficient may vanish. Ampleness is not required.

Source: [The Stacks Project authors, *The Stacks Project* (Lemmas 33.45.1–2 and Definition
33.45.3, Tags 0BEM, 0BEN and 0BEP)][stacks-project], in the one-variable case. -/
public theorem exists_polynomial_chi_twists [IsProper f] {L F : X.Modules} (hL : IsLineBundle L)
    (hF : IsCoh F) {T : Set X} (ht : IsClosed T) (hs : SuppIn F T) {d : ℕ}
    (hd : topologicalKrullDim T ≤ d) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧
      (∀ n : ℕ, P.eval (n : ℚ) = (chi f ((fun E ↦ L ⊗ E)^[n] F) : ℚ)) ∧
      (∀ n : ℕ, (Δ_[1]^[d] (fun t : ℕ ↦ P.eval (t : ℚ))) n = (mix f d (fun _ ↦ L) F : ℚ)) ∧
      P.coeff d = (mix f d (fun _ ↦ L) F : ℚ) / d.factorial ∧
      P.coeff d = ((∑ᶠ x : {x : X | x ∈ T ∧ topologicalKrullDim (closure {x}) = d},
        ((Module.length (X.presheaf.stalk x.val) (F.presheaf.stalk x.val)).toNat : ℤ) *
          mix (ptClosureι x.val ≫ f) d (fun _ ↦ (Scheme.Modules.pullback (ptClosureι x.val)).obj L)
            (structureModule (ptClosure x.val)) : ℤ) : ℚ) / d.factorial := by
  let g (n : ℕ) : ℚ := chi f ((fun E ↦ L ⊗ E)^[n] F)
  have hz (n : ℕ) : (Δ_[1]^[d + 1] g) n = 0 := by
    have htw : IsCoh ((fun E ↦ L ⊗ E)^[n] F) ∧ SuppIn ((fun E ↦ L ⊗ E)^[n] F) T := by
      induction n with
      | zero => exact ⟨hF, hs⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨ih.1.twist hL, ih.2.twist hL⟩
    unfold g
    rw [difference_twist, mix_eq_zero f _ _ (fun _ ↦ hL) htw.1 ht htw.2
      (hd.trans_lt (by exact_mod_cast Nat.lt_succ_self d)), Int.cast_zero]
  obtain ⟨P, hp, he, hc⟩ := interpolate hz
  have h0 : (Δ_[1]^[d] g) 0 = (mix f d (fun _ ↦ L) F : ℚ) := difference_twist f L F d 0
  have hcoef : P.coeff d = (mix f d (fun _ ↦ L) F : ℚ) / d.factorial := by
    rw [eq_div_iff (by exact_mod_cast d.factorial_ne_zero : (d.factorial : ℚ) ≠ 0), mul_comm]
    exact hc.trans h0
  have hsum := (mix_support_components f (fun _ : Fin d ↦ L) (fun _ ↦ hL) hF ht hs hd).2.2
  refine ⟨P, hp, he, fun n ↦ ?_, hcoef, hcoef.trans (congrArg (fun a : ℤ ↦
    (a : ℚ) / d.factorial) hsum)⟩
  rw [show (fun t : ℕ ↦ P.eval (t : ℚ)) = g from funext he]
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h := hz n
    rw [Function.iterate_succ_apply', fwdDiff] at h
    exact (sub_eq_zero.mp h).trans ih

end MathlibExt.AlgebraicGeometry.ModulesCohomology
