/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.AffinePullback
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# Mixed partial derivatives under an affine change of variables

Smooth functions are closed under partial differentiation. On this subtype the coordinate
operators commute, so an increment of the multi-index can be placed at either end of the
composition. This lets us move one derivative at a time through the affine map.
-/

@[expose] public section

namespace MathlibExt.Analysis.ShapeRegularAffineScalingWanted

open TestFunction (affineHomeomorph)
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E mixedDeriv partialDeriv)

variable {d : ℕ}

noncomputable section

/-- Induction by increasing one entry of a natural-number multi-index. -/
lemma multiIndex_induction {P : (Fin d → ℕ) → Prop} (α : Fin d → ℕ)
    (hzero : P 0) (hstep : ∀ β i, P β → P (β + Pi.single i 1)) : P α := by
  have h : ∀ β : Fin d → ℕ, ∀ γ, P γ → P (γ + β) := by
    intro β
    apply Pi.single_induction (fun u => ∀ γ, P γ → P (γ + u)) β
    · simp
    · intro u v hu hv γ hγ
      rw [← add_assoc]
      exact hv _ (hu γ hγ)
    · intro i n
      induction n with
      | zero => simp
      | succ n ih =>
        intro γ hγ
        rw [Pi.single_add, ← add_assoc]
        exact hstep _ _ (ih γ hγ)
  simpa using h α 0 hzero

lemma order_single (α : Fin d → ℕ) (i : Fin d) :
    ∑ j, (α + (Pi.single i 1 : Fin d → ℕ)) j = (∑ j, α j) + 1 := by
  simp [Pi.add_apply, Finset.sum_add_distrib]

private abbrev Smooth (d : ℕ) := {φ : E d → ℝ // ContDiff ℝ ∞ φ}

private def coordDiff (i : Fin d) (φ : Smooth d) : Smooth d :=
  ⟨partialDeriv i φ.val, (φ.property.fderiv_right (by simp)).clm_apply contDiff_const⟩

lemma smooth_partial {φ : E d → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (partialDeriv i φ) :=
  (coordDiff i ⟨φ, hφ⟩).2

private lemma commute_coordDiff (i j : Fin d) :
    Function.Commute (coordDiff i) (coordDiff j) := by
  intro φ
  apply Subtype.ext
  funext x
  change partialDeriv i (partialDeriv j φ.val) x = partialDeriv j (partialDeriv i φ.val) x
  have hd := (φ.property.fderiv_right (m := 1) (by norm_num)).differentiable_one x
  unfold partialDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (φ.property.contDiffAt.isSymmSndFDerivAt
    (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω)))
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private def applyCoords (α : Fin d → ℕ) (l : List (Fin d)) (φ : Smooth d) : Smooth d :=
  l.foldr (fun j => (coordDiff j)^[α j]) φ

private lemma applyCoords_val (α : Fin d → ℕ) (φ : Smooth d) :
    (applyCoords α (List.finRange d) φ).val = mixedDeriv α φ.val := by
  have hc (j : Fin d) : Function.Semiconj Subtype.val (coordDiff j) (partialDeriv j) :=
    fun _ => rfl
  exact (List.foldr_hom Subtype.val (g₁ := fun j => (coordDiff j)^[α j])
    (g₂ := fun j => (partialDeriv j)^[α j]) (l := List.finRange d) (init := φ)
    (fun j ψ => ((hc j).iterate_right (α j) ψ).symm)).symm

private lemma increment_coords (α : Fin d → ℕ) (i : Fin d) (l : List (Fin d))
    (h : l.Nodup) (φ : Smooth d) :
    applyCoords (α + Pi.single i 1) l φ =
      if i ∈ l then coordDiff i (applyCoords α l φ) else applyCoords α l φ := by
  induction l with
  | nil => simp [applyCoords]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp h
    specialize ih hl
    unfold applyCoords at ih ⊢
    rw [List.foldr_cons, ih, Pi.add_apply]
    simp only [List.foldr_cons]
    by_cases hij : j = i
    · subst j
      simp [hj, Function.iterate_succ_apply']
    · simp only [List.mem_cons, Ne.symm hij, false_or, Pi.single_eq_of_ne hij, add_zero]
      split
      · exact ((commute_coordDiff i j).iterate_right (α j) _).symm
      · rfl

lemma smooth_mixed {φ : E d → ℝ} (hφ : ContDiff ℝ ∞ φ) (α : Fin d → ℕ) :
    ContDiff ℝ ∞ (mixedDeriv α φ) := by
  rw [← applyCoords_val α ⟨φ, hφ⟩]
  exact (applyCoords _ _ _).property

lemma mixed_outer (α : Fin d → ℕ) (i : Fin d) {φ : E d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    mixedDeriv (α + Pi.single i 1) φ = partialDeriv i (mixedDeriv α φ) := by
  rw [← applyCoords_val _ ⟨φ, hφ⟩, increment_coords _ _ _ (List.nodup_finRange d),
    ite_eq_left (List.mem_finRange i), ← applyCoords_val α ⟨φ, hφ⟩]
  rfl

lemma mixed_inner (α : Fin d → ℕ) (i : Fin d) {φ : E d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    mixedDeriv (α + Pi.single i 1) φ = mixedDeriv α (partialDeriv i φ) := by
  let ψ : Smooth d := ⟨φ, hφ⟩
  have h := List.foldr_hom (coordDiff i) (g₁ := fun j => (coordDiff j)^[α j])
    (g₂ := fun j => (coordDiff j)^[α j]) (l := List.finRange d) (init := ψ)
    (fun j u => ((commute_coordDiff i j).iterate_right (α j) u).symm)
  change applyCoords α _ (coordDiff i ψ) = coordDiff i (applyCoords α _ ψ) at h
  rw [mixed_outer α i hφ, ← applyCoords_val α ψ]
  change _ = mixedDeriv α (coordDiff i ψ).val
  rw [← applyCoords_val α (coordDiff i ψ), h]
  rfl

lemma mixed_zero (φ : E d → ℝ) : mixedDeriv 0 φ = φ := by
  simp [mixedDeriv]

private lemma partial_weighted_sum {A : Fin d → E d → ℝ} (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (i : Fin d) (c : Fin d → ℝ) :
    partialDeriv i (fun x => ∑ j, c j * A j x) =
      fun x => ∑ j, c j * partialDeriv i (A j) x := by
  funext x
  have hd (j : Fin d) := (hA j).differentiable (by simp) x
  unfold partialDeriv
  rw [fderiv_fun_sum (A := fun j x => c j * A j x) (fun j _ => (hd j).const_mul (c j)),
    sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [fderiv_const_mul (hd j)]; rfl

lemma mixed_weighted_sum {A : Fin d → E d → ℝ} (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (α : Fin d → ℕ) (c : Fin d → ℝ) :
    mixedDeriv α (fun x => ∑ j, c j * A j x) =
      fun x => ∑ j, c j * mixedDeriv α (A j) x := by
  induction α using multiIndex_induction with
  | hzero => simp [mixed_zero]
  | hstep β i ih =>
    have hs : ContDiff ℝ ∞ (fun x => ∑ j, c j * A j x) :=
      ContDiff.sum (fun j _ => contDiff_const.mul (hA j))
    rw [mixed_outer β i hs, ih, partial_weighted_sum (fun j => smooth_mixed (hA j) β)]
    exact funext fun x => Finset.sum_congr rfl fun j _ => by rw [mixed_outer β i (hA j)]

/-- The coefficient in the chain rule in reference direction i and target direction j. -/
def affineEntry (e : E d ≃L[ℝ] E d) (i j : Fin d) : ℝ :=
  e (EuclideanSpace.single i 1) j

lemma affineEntry_le (e : E d ≃L[ℝ] E d) (i j : Fin d) :
    |affineEntry e i j| ≤ ‖e.toContinuousLinearMap‖ := by
  rw [affineEntry, ← Real.norm_eq_abs]
  apply (PiLp.norm_apply_le _ _).trans
  simpa using e.toContinuousLinearMap.le_opNorm (EuclideanSpace.single i 1)

private lemma partial_affine (e : E d ≃L[ℝ] E d) (b : E d) (i : Fin d)
    {φ : E d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    partialDeriv i φ ∘ (affineHomeomorph e b).symm =
      fun y => ∑ j, affineEntry e i j * partialDeriv j (φ ∘ (affineHomeomorph e b).symm) y := by
  let F := affineHomeomorph e b
  let ψ := φ ∘ F.symm
  have hs : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_affine_symm e b)
  have hF (x) : HasFDerivAt F e.toContinuousLinearMap x := e.hasFDerivAt.add_const b
  have hcomp : ψ ∘ F = φ := by ext x; simp [ψ]
  have hrepr : ∑ j, affineEntry e i j • EuclideanSpace.single j (1 : ℝ) =
      e (EuclideanSpace.single i 1) := by
    simpa [affineEntry, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (e (EuclideanSpace.single i 1))
  funext y
  have hderiv := ((hs.differentiable (by simp) (F (F.symm y))).hasFDerivAt.comp
    (F.symm y) (hF _)).fderiv
  rw [hcomp, F.apply_symm_apply] at hderiv
  change fderiv ℝ φ (F.symm y) _ = ∑ j, affineEntry e i j * fderiv ℝ ψ y _
  rw [hderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ ψ y (e (EuclideanSpace.single i 1)) = _
  rw [← hrepr, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Move one source derivative to the target, retaining the order of the other derivatives. -/
lemma mixed_affine_step (e : E d ≃L[ℝ] E d) (b : E d) (i : Fin d)
    (α γ : Fin d → ℕ) {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    mixedDeriv γ (mixedDeriv (α + Pi.single i 1) ψ ∘ (affineHomeomorph e b).symm) =
      fun y => ∑ j, affineEntry e i j *
        mixedDeriv (γ + Pi.single j 1) (mixedDeriv α ψ ∘ (affineHomeomorph e b).symm) y := by
  have hφ := (smooth_mixed hψ α).comp (contDiff_affine_symm e b)
  rw [mixed_outer α i hψ, partial_affine e b i (smooth_mixed hψ α),
    mixed_weighted_sum (fun j => smooth_partial hφ j)]
  exact funext fun y => Finset.sum_congr rfl fun j _ => by rw [mixed_inner γ j hφ]

end

end MathlibExt.Analysis.ShapeRegularAffineScalingWanted
