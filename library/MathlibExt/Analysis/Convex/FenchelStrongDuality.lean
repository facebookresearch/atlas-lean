/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.FenchelDuality
import MathlibExt.Analysis.Convex.AffineSlaterDuality
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Fenchel duality in finite dimensions

Introducing a second variable $y$ turns the composition in the objective into the linear
constraint $Ax-y=0$. An optimal equality multiplier gives simultaneous affine lower bounds
on the two functions, whose constants add up to the primal value.
-/

namespace MathlibExt.Analysis.Convex.FenchelDuality

open FenchelMoreau LagrangeDuality Set
open scoped Matrix RealInnerProductSpace

private theorem bot_lt_conj_of_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → EReal} (L : E →L[ℝ] ℝ) {x : E}
    (ht : f x ≠ ⊤) (hb : f x ≠ ⊥) : ⊥ < fenchelConj f L := by
  refine lt_of_lt_of_le ?_ (le_iSup (fun y ↦ (L y : EReal) - f y) x)
  rw [← EReal.coe_toReal ht hb, ← EReal.coe_sub]
  exact EReal.bot_lt_coe _

/-- **Fenchel duality in finite dimensions.** Suppose $f$ and $g$ never take the value $-\infty$
and each is finite somewhere. For any real matrix $A$ and vectors $x,z$, both conjugates
$g^*(z)$ and $f^*(-A^{\mathsf T}z)$ exceed $-\infty$, and their negatives give the lower bound
$-g^*(z)-f^*(-A^{\mathsf T}z)\le f(x)+g(Ax)$. Convexity is not needed for this bound.

Source: [S. Boyd and L. Vandenberghe, *Convex Optimization* (§3.3.2)][boyd2004convex]
(not read; unverified). -/
public theorem proper_weak_duality_matrix {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → EReal} (A : Matrix (Fin m) (Fin n) ℝ)
    (hf : ∀ x, f x ≠ ⊥) (hg : ∀ y, g y ≠ ⊥) (hfdom : ∃ u, f u ≠ ⊤) (hgdom : ∃ v, g v ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    ⊥ < fenchelConj g (innerSL ℝ z) ∧ ⊥ < fenchelConj f (innerSL ℝ (-Aᵀ.toEuclideanLin z)) ∧
      -fenchelConj g (innerSL ℝ z) - fenchelConj f (innerSL ℝ (-Aᵀ.toEuclideanLin z)) ≤
        f x + g (A.toEuclideanLin x) := by
  obtain ⟨u, hu⟩ := hfdom
  obtain ⟨v, hv⟩ := hgdom
  exact ⟨bot_lt_conj_of_finite _ hv (hg v), bot_lt_conj_of_finite _ hu (hf u),
    weak_duality_matrix f g A x z⟩

-- Transport the equality-only Slater program to coordinates. A finite lower bound for its
-- feasible objective is also a lower bound for one Lagrangian on the entire domain.
private theorem equality_multiplier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (B : E →ₗ[ℝ] (Fin m → ℝ)) {D : Set E} {F : E → ℝ}
    (hF : ConvexOn ℝ D F) {u : E} (hu : u ∈ interior D) (hBu : B u = 0) {r : ℝ}
    (hr : ∀ w ∈ D, B w = 0 → r ≤ F w) :
    ∃ ν : Fin m → ℝ, ∀ w ∈ D, r ≤ F w + ∑ j, ν j * B w j := by
  let e := (Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv
  let C := B.comp e.toLinearMap
  let D' := e ⁻¹' D
  let emptyF : Fin 0 → (Fin (Module.finrank ℝ E) → ℝ) → ℝ := Fin.elim0
  have hi : e.symm u ∈ interior D' := by
    change e.symm u ∈ interior (e.toHomeomorph ⁻¹' D)
    rw [← e.toHomeomorph.preimage_interior]
    simpa using hu
  have hC : C (e.symm u) = 0 := by simpa [C] using hBu
  obtain ⟨hval, hatt⟩ := mixedDualValue_eq_and_attained_of_slater (f := emptyF) C 0 ∅
    (hF.comp_linearMap e.toLinearMap) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    ⟨e.symm u, interior_subset_intrinsicInterior hi, hC, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hp : (r : EReal) ≤ primalValue {w ∈ D' | C w - 0 = 0} (F ∘ e) emptyF := by
    refine le_iInf₂ fun w hw ↦ EReal.coe_le_coe_iff.mpr (hr (e w) hw.1.1 ?_)
    simpa [C] using hw.1.2
  obtain ⟨μ, ν, _, hν⟩ := hatt ((EReal.bot_lt_coe r).trans_le (hp.trans_eq hval.symm))
  refine ⟨ν, fun w hw ↦ ?_⟩
  have hw' : e.symm w ∈ D' := by simpa [D'] using hw
  have hL := (hp.trans_eq (hval.symm.trans hν.symm)).trans (iInf₂_le (e.symm w) hw')
  apply EReal.coe_le_coe_iff.mp
  simpa [C, lagrangian] using hL

-- Outside the effective domain the term in the defining supremum is minus infinity.
private theorem conj_le_of_dom {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {f : E → EReal} (L : E →L[ℝ] ℝ) (hb : ∀ x, f x ≠ ⊥) {c : ℝ}
    (hc : ∀ x, f x ≠ ⊤ → L x - (f x).toReal ≤ c) : fenchelConj f L ≤ c := by
  refine iSup_le fun x ↦ ?_
  by_cases hx : f x = ⊤
  · simp [hx]
  · simpa only [EReal.coe_sub, EReal.coe_toReal hx (hb x)] using
      EReal.coe_le_coe_iff.mpr (hc x hx)

-- Separate the two variables in a real lower bound for the Lagrangian. Fixing a point in
-- the second domain first bounds the first conjugate above, so its real value can be used
-- as the constant in the bound for the second conjugate.
private theorem dual_bound_of_separated {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {f : E → EReal} {g : F → EReal} (L : E →L[ℝ] ℝ) (K : F →L[ℝ] ℝ)
    (hf : ∀ x, f x ≠ ⊥) (hg : ∀ y, g y ≠ ⊥) {u : E} {v : F} (hu : f u ≠ ⊤) (hv : g v ≠ ⊤)
    {r : ℝ} (h : ∀ x, f x ≠ ⊤ → ∀ y, g y ≠ ⊤ → L x - (f x).toReal ≤ (g y).toReal - K y - r) :
    (r : EReal) ≤ -fenchelConj g K - fenchelConj f L := by
  have hupper (y : F) (hy : g y ≠ ⊤) := conj_le_of_dom L hf (fun x hx ↦ h x hx y hy)
  let c := (fenchelConj f L).toReal
  have hc : (c : EReal) = fenchelConj f L := EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hupper v hv)) (bot_lt_conj_of_finite L hu (hf u)).ne'
  have hK : fenchelConj g K ≤ ((-r - c : ℝ) : EReal) := by
    apply conj_le_of_dom K hg
    intro y hy
    have hcy := hupper y hy
    rw [← hc, EReal.coe_le_coe_iff] at hcy
    linarith only [hcy]
  calc (r : EReal) = -((-r - c : ℝ) : EReal) - (c : EReal) := by norm_cast; ring
    _ ≤ -fenchelConj g K - fenchelConj f L := EReal.sub_le_sub (EReal.neg_le_neg_iff.mpr hK) hc.ge

private theorem exists_dual_bound {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → EReal} (A : Matrix (Fin m) (Fin n) ℝ)
    (hf : ∀ x, f x ≠ ⊥) (hg : ∀ y, g y ≠ ⊥)
    (hfc : ConvexOn ℝ {x | f x ≠ ⊤} (fun x ↦ (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y ≠ ⊤} (fun y ↦ (g y).toReal)) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ interior {x | f x ≠ ⊤}) (hv : A.toEuclideanLin u ∈ interior {y | g y ≠ ⊤})
    {r : ℝ} (hr : ∀ x, (r : EReal) ≤ f x + g (A.toEuclideanLin x)) :
    ∃ z, (r : EReal) ≤ -fenchelConj g (innerSL ℝ z) -
      fenchelConj f (innerSL ℝ (-Aᵀ.toEuclideanLin z)) := by
  let X := LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  let Y := LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  let B := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap.comp (A.toEuclideanLin.comp X - Y)
  let D := {x | f x ≠ ⊤} ×ˢ {y | g y ≠ ⊤}
  have hD : Convex ℝ D := hfc.1.prod hgc.1
  have hF : ConvexOn ℝ D (fun w ↦ (f w.1).toReal + (g w.2).toReal) :=
    ((hfc.comp_linearMap X).subset (fun _ (hw : _ ∈ D) ↦ hw.1) hD).add
      ((hgc.comp_linearMap Y).subset (fun _ (hw : _ ∈ D) ↦ hw.2) hD)
  have hi : (u, A.toEuclideanLin u) ∈ interior D := by
    rw [interior_prod_eq]
    exact ⟨hu, hv⟩
  obtain ⟨ν, hν⟩ := equality_multiplier B hF hi (by simp [B, X, Y]) (r := r) (by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ he
    have hxy : A.toEuclideanLin x = y := sub_eq_zero.mp
      ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).map_eq_zero_iff.mp he)
    subst y
    exact EReal.coe_le_coe_iff.mp (by
      simpa only [EReal.coe_add, EReal.coe_toReal hx (hf x), EReal.coe_toReal hy (hg _)]
        using hr x))
  let z := WithLp.toLp 2 ν
  refine ⟨z, dual_bound_of_separated _ _ hf hg (interior_subset hu) (interior_subset hv) ?_⟩
  intro x hx y hy
  have hsum : ∑ j, ν j * B (x, y) j = ⟪z, A.toEuclideanLin x⟫ - ⟪z, y⟫ := by
    simp [B, X, Y, z, PiLp.inner_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]
  have hb := hν (x, y) ⟨hx, hy⟩
  rw [hsum] at hb
  rw [innerSL_apply_apply, innerSL_apply_apply, inner_neg_left,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left]
  linarith only [hb]

/-- **Fenchel duality in finite dimensions.** Let $f$ and $g$ be convex functions on real
Euclidean spaces with values in $(-\infty,+\infty]$, and let $A$ be a real matrix. Suppose
there is a point $u$ in the interior of the effective domain of $f$ such that $Au$ is in the
interior of the effective domain of $g$. Then the primal and dual values agree:
$$\inf_x\bigl(f(x)+g(Ax)\bigr)=\sup_z\bigl(-g^*(z)-f^*(-A^{\mathsf T}z)\bigr).$$
If the common value exceeds $-\infty$, some vector $z$ attains this supremum. The interior
point rules out a common value of $+\infty$; no primal minimizer is assumed.

Source: [L. Vandenberghe, *Conjugate functions* (ECE236C, slide 5.21)][vandenberghe2022conjugate]
(not read; unverified). -/
public theorem strong_duality_matrix {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → EReal} (A : Matrix (Fin m) (Fin n) ℝ)
    (hf : ∀ x, f x ≠ ⊥) (hg : ∀ y, g y ≠ ⊥)
    (hfc : ConvexOn ℝ {x | f x ≠ ⊤} (fun x ↦ (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y ≠ ⊤} (fun y ↦ (g y).toReal)) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ interior {x | f x ≠ ⊤}) (hv : A.toEuclideanLin u ∈ interior {y | g y ≠ ⊤}) :
    let p := ⨅ x, f x + g (A.toEuclideanLin x)
    let d := fun z ↦ -fenchelConj g (innerSL ℝ z) - fenchelConj f (innerSL ℝ (-Aᵀ.toEuclideanLin z))
    p = ⨆ z, d z ∧ (⊥ < p → ∃ z, d z = ⨆ w, d w) := by
  intro p d
  have hweak : (⨆ z, d z) ≤ p := iSup_le fun z ↦ le_iInf fun x ↦ weak_duality_matrix f g A x z
  by_cases hb : p = ⊥
  · exact ⟨le_antisymm (hb ▸ bot_le) hweak, fun hp ↦ (hp.ne' hb).elim⟩
  have ht : p ≠ ⊤ := ne_top_of_le_ne_top
    (EReal.add_ne_top (interior_subset hu) (interior_subset hv)) (iInf_le _ u)
  have hp : (p.toReal : EReal) = p := EReal.coe_toReal ht hb
  obtain ⟨z, hz⟩ := exists_dual_bound A hf hg hfc hgc hu hv (r := p.toReal)
    (fun x ↦ hp.trans_le (iInf_le _ x))
  have hpd : p ≤ d z := hp.symm.trans_le hz
  exact ⟨le_antisymm (hpd.trans (le_iSup d z)) hweak,
    fun _ ↦ ⟨z, le_antisymm (le_iSup d z) (hweak.trans hpd)⟩⟩

end MathlibExt.Analysis.Convex.FenchelDuality
