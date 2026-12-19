/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.HiddenAction
import MathlibExt.Analysis.Convex.LinearProgrammingDuality

/-!
# Which hidden actions are weakly implementable?

With nonnegative wages, a target can be a best response exactly when no strictly cheaper
lottery over its rivals reproduces its entire outcome law. This is a statement about weak
incentives, not a claim about who wins a tie or about participation at a specified outside option.

Sources: Dütting, Roughgarden and Talgam-Cohen, *Simple versus Optimal Contracts*,
arXiv:1808.03713v3, Appendix A.2, Proposition 2; Dütting, Feldman and Talgam-Cohen,
*Algorithmic Contract Theory: A Survey*, arXiv:2412.16384v1, §3.2, Proposition 3.5.
-/

@[expose] public section

namespace Domains.Economics.HiddenAction.Model

open Convexity MathlibExt.Economics.ExpectedUtility

/-- Some nonnegative outcome wage makes `a` an agent best response. -/
def WeaklyImplementable {A O : Type*} [Fintype O] (M : Model A O) (a : A) : Prop :=
  ∃ w : O → ℝ, LimitedLiability w ∧ M.BestResponse w a

open Classical in
/-- A lottery supported entirely on rivals of `a` matches its law at strictly lower cost. -/
def HasCheaperRivalMixture {A O : Type*} [Fintype A] (M : Model A O) (a : A) : Prop :=
  ∃ μ : StdSimplex ℝ {j : A // j ≠ a},
    (∀ o, expectedUtility (fun j => (M.law j.val).weights o) μ = (M.law a).weights o) ∧
      expectedUtility (fun j => M.cost j.val) μ < M.cost a

open scoped Matrix

/-- Transport the finite-indexed Farkas alternative to arbitrary finite row and column types. -/
private theorem finite_farkas {I J : Type*} [Fintype I] [Fintype J]
    (B : I → J → ℝ) (b : I → ℝ) :
    (∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, B i j * x j ≤ b i) ↔
      ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∀ j, 0 ≤ ∑ i, B i j * y i) →
        0 ≤ ∑ i, b i * y i := by
  classical
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let C : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card J)) ℝ := fun i j => B (e i) (f j)
  have row (x : J → ℝ) (i : Fin (Fintype.card I)) :
      (C.mulVec (x ∘ f)) i = ∑ j, B (e i) j * x j :=
    f.sum_comp (fun j => B (e i) j * x j)
  have col (y : I → ℝ) (j : Fin (Fintype.card J)) :
      (Cᵀ.mulVec (y ∘ e)) j = ∑ i, B i (f j) * y i :=
    e.sum_comp (fun i => B i (f j) * y i)
  have obj (y : I → ℝ) : (b ∘ e) ⬝ᵥ (y ∘ e) = ∑ i, b i * y i :=
    e.sum_comp (fun i => b i * y i)
  constructor
  · rintro ⟨x, hx, hrow⟩ y hy hcol
    rw [← obj y]
    exact (Matrix.exists_nonneg_mulVec_le_iff C (b ∘ e)).1
      ⟨x ∘ f, fun j => hx (f j), fun i => (row x i).trans_le (hrow (e i))⟩
      (y ∘ e) (fun i => hy (e i)) (fun j => (hcol (f j)).trans_eq (col y j).symm)
  · intro h
    obtain ⟨x, hx, hrow⟩ := (Matrix.exists_nonneg_mulVec_le_iff C (b ∘ e)).2 (by
      intro y hy hcol
      let v : I → ℝ := y ∘ e.symm
      have hv : v ∘ e = y := by simp [v, Function.comp_def]
      rw [← hv, obj v]
      refine h v (fun i => hy (e.symm i)) (fun j => ?_)
      have heq := col v (f.symm j)
      rw [hv, f.apply_symm_apply] at heq
      exact (hcol (f.symm j)).trans_eq heq)
    let w : J → ℝ := x ∘ f.symm
    have hw : w ∘ f = x := by simp [w, Function.comp_def]
    refine ⟨w, fun j => hx (f.symm j), fun i => ?_⟩
    have heq := row w (e.symm i)
    rw [hw, e.apply_symm_apply] at heq
    rw [← heq]
    simpa using hrow (e.symm i)

private theorem sum_diff_mul {I : Type*} [Fintype I] (f y : I → ℝ) (c : ℝ) :
    ∑ i, (f i - c) * y i = (∑ i, y i * f i) - c * ∑ i, y i := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

open Classical in
/-- The outcome columns of a nonnegative Farkas certificate sum to zero, since every
conditional law has mass one. Thus coordinatewise nonnegativity forces exact equality. -/
private theorem certificate_columns_eq_zero {A O : Type*} [Fintype A] [Finite O]
    (M : Model A O) (a : A) (y : {j : A // j ≠ a} → ℝ)
    (hy : ∀ o, 0 ≤ ∑ j, ((M.law j.val).weights o - (M.law a).weights o) * y j) :
    ∀ o, (∑ j, ((M.law j.val).weights o - (M.law a).weights o) * y j) = 0 := by
  let := Fintype.ofFinite O
  have hsum : (∑ o, ∑ j, ((M.law j.val).weights o - (M.law a).weights o) * y j) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, (M.law j.val).total_of_fintype,
      (M.law a).total_of_fintype, sub_self, zero_mul]
  exact fun o => (Finset.sum_eq_zero_iff_of_nonneg (fun o _ => hy o)).1 hsum o
    (Finset.mem_univ o)

open Classical in
/-- A strictly negative dual objective makes the certificate nonzero, so its weights can
be normalized to a lottery over rivals. -/
private theorem cheaperMixture_of_certificate {A O : Type*} [Fintype A] (M : Model A O) (a : A)
    (y : {j : A // j ≠ a} → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hcol : ∀ o, (∑ j, ((M.law j.val).weights o - (M.law a).weights o) * y j) = 0)
    (hcost : (∑ j, (M.cost j.val - M.cost a) * y j) < 0) :
    M.HasCheaperRivalMixture a := by
  let s := ∑ j, y j
  have hs : 0 < s := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hy j) ?_
    intro h
    have hzero (j : {j : A // j ≠ a}) : y j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hy j)).1 h.symm j (Finset.mem_univ j)
    simp only [hzero, mul_zero, Finset.sum_const_zero, lt_self_iff_false] at hcost
  let w := Finsupp.onFinset Finset.univ (fun j => y j / s) (fun j _ => Finset.mem_univ j)
  let μ : StdSimplex ℝ {j : A // j ≠ a} := by
    refine ⟨w, Finsupp.le_def.mpr (fun j => div_nonneg (hy j) hs.le), ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    change (∑ j, y j / s) = 1
    rw [← Finset.sum_div]
    exact div_self hs.ne'
  have hdiff (f : {j : A // j ≠ a} → ℝ) (c : ℝ) :
      expectedUtility f μ - c = (∑ j, (f j - c) * y j) / s := by
    rw [sum_diff_mul, sub_div, mul_div_assoc, div_self hs.ne', mul_one]
    congr 1
    unfold expectedUtility
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    change (y j / s) * f j = (y j * f j) / s
    ring
  refine ⟨μ, fun o => sub_eq_zero.mp ?_, sub_neg.mp ?_⟩
  · rw [hdiff, hcol, zero_div]
  · rw [hdiff]
    exact div_neg_of_neg_of_pos hcost hs

/-- Weak implementation under limited liability is equivalent to the absence of a strictly
cheaper rival lottery with exactly the same outcome law (Dütting–Roughgarden–Talgam-Cohen,
Proposition 2; Dütting–Feldman–Talgam-Cohen, Proposition 3.5). -/
theorem weaklyImplementable_iff_no_cheaperRivalMixture {A O : Type*} [Fintype A] [Fintype O]
    (M : Model A O) (a : A) :
    M.WeaklyImplementable a ↔ ¬ M.HasCheaperRivalMixture a := by
  classical
  let B (j : {j : A // j ≠ a}) (o : O) := (M.law j.val).weights o - (M.law a).weights o
  let b (j : {j : A // j ≠ a}) := M.cost j.val - M.cost a
  have row (w : O → ℝ) (j : {j : A // j ≠ a}) :
      ∑ o, B j o * w o = M.payment w j.val - M.payment w a := by
    simp only [B, sub_mul, Finset.sum_sub_distrib, payment, expectedUtility]
  have feasible : M.WeaklyImplementable a ↔
      ∃ w : O → ℝ, (∀ o, 0 ≤ w o) ∧ ∀ j, ∑ o, B j o * w o ≤ b j := by
    constructor
    · rintro ⟨w, hw, ha⟩
      refine ⟨w, hw, fun j => ?_⟩
      rw [row]
      simpa only [b, neg_sub] using neg_le_neg ((M.bestResponse_iff w a).1 ha j.val)
    · rintro ⟨w, hw, ha⟩
      refine ⟨w, hw, (M.bestResponse_iff w a).2 (fun j => ?_)⟩
      by_cases hj : j = a
      · simp [hj]
      · have h := ha ⟨j, hj⟩
        rw [row] at h
        simpa only [b, neg_sub] using neg_le_neg h
  rw [feasible, finite_farkas B b]
  constructor
  · intro h ⟨μ, hlaw, hcost⟩
    have gap (f : {j : A // j ≠ a} → ℝ) (c : ℝ) :
        ∑ j, (f j - c) * μ.weights j = expectedUtility f μ - c := by
      rw [sum_diff_mul, μ.total_of_fintype, mul_one, expectedUtility]
    have hbound := h (fun j => μ.weights j) (fun j => μ.nonneg j) (fun o => by
      change 0 ≤ ∑ j, ((M.law j.val).weights o - (M.law a).weights o) * μ.weights j
      rw [gap, hlaw o, sub_self])
    change 0 ≤ ∑ j, (M.cost j.val - M.cost a) * μ.weights j at hbound
    rw [gap] at hbound
    exact (sub_nonneg.mp hbound).not_gt hcost
  · intro h y hy hcol
    by_contra! hcost
    exact h (M.cheaperMixture_of_certificate a y hy
      (M.certificate_columns_eq_zero a y hcol) hcost)

end Domains.Economics.HiddenAction.Model
