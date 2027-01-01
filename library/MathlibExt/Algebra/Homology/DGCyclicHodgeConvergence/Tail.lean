/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Coefficients
public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Length

/-!
# Stabilization on cyclic homology

Over a field, suppose the Hochschild total has zero cohomology above `b`.
Let `x` be a polynomial of degree `r` and let `m ≥ 0` satisfy `b < r + 2(m+1)`.
If `dx` lies in step `m`, subtracting a boundary puts `x` in step `m`.
We apply this to cycles and to cochains bounding them.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory Limits Opposite HomologicalComplex
open MathlibExt.CategoryTheory.DGModelContracts
open DGCyclicMixedModels DGCyclicHodgeModels DGPolynomialCyclicComplex

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [Field k] {A : DGAlgebra k} {M : HochschildMixedModel A}
  {C : PolynomialCyclicModel M} {m n : ℕ} {r s b : ℤ}

private def cut (C : PolynomialCyclicModel M) (m : ℕ) {r : ℤ} (x : C.complex.X r) : Prop :=
  (C.termIso r).hom.hom x ∈ hodgeSubmodule M r m

private lemma coords_d (x : C.complex.X r) :
    (C.termIso (r + 1)).hom.hom ((C.complex.d r (r + 1)).hom x) =
      cyclicDifferential M r ((C.termIso r).hom.hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (C.differential_eq r)) x

private lemma subtract (h : s + 1 = r) (x : C.complex.X r)
    (y : CyclicValues M r) (hy : y ∈ hodgeSubmodule M r n)
    (v : CyclicSummand M s (n + 1))
    (hx : y + includeCoefficient M r (n + 1)
        ((M.total.complex.d (s + 2 * ↑(n + 1)) (r + 2 * ↑(n + 1))).hom v) =
      (C.termIso r).hom.hom x) :
    ∃ w, cut C n (x - (C.complex.d s r).hom w) := by
  subst r
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (C.termIso s).hom).mp inferInstance
    (includeCoefficient M s (n + 1) v)
  change (C.termIso s).hom.hom w = includeCoefficient M s (n + 1) v at hw
  refine ⟨w, ?_⟩
  unfold cut
  rw [map_sub, coords_d, hw, cyclicDifferential_includeCoefficient, internalBlock_apply, ← hx,
    add_comm (includeCoefficient _ _ _ _) (DGCyclicHodgeModels.connesBlock _ _ _ _),
    add_sub_add_right_eq_sub]
  exact Submodule.sub_mem _ hy (connes_mem M v)

private lemma strip_one
    (hb : ∀ i : ℤ, b < i → IsZero (M.total.complex.homology i))
    (hn : b < r + 2 * ↑(n + 1)) (x : C.complex.X r)
    (hx : cut C (n + 1) x) (hd : cut C n ((C.complex.d r (r + 1)).hom x)) :
    ∃ w, cut C n (x - (C.complex.d (r - 1) r).hom w) := by
  obtain ⟨y, hy, z, h⟩ := cutoff_split M _ hx
  unfold cut at hd
  rw [coords_d, ← h] at hd
  have hz := closed_last y hy z hd
  have he := hb _ hn
  rw [← exactAt_iff_isZero_homology, exactAt_iff_range_eq_ker M.total.complex
    ((ComplexShape.up ℤ).prev_eq' (show r - 1 + 2 * ↑(n + 1) + 1 = r + 2 * ↑(n + 1) by omega))
    ((ComplexShape.up ℤ).next_eq' (show r + 2 * ↑(n + 1) + 1 = r + 1 + 2 * ↑(n + 1)
      by omega))] at he
  rw [← LinearMap.mem_ker, ← he] at hz
  obtain ⟨v, rfl⟩ := hz
  exact subtract (sub_add_cancel _ _) x y hy v h

private lemma strip
    (hb : ∀ i : ℤ, b < i → IsZero (M.total.complex.homology i))
    (hm : b < r + 2 * ↑(m + 1)) (x : C.complex.X r)
    (hd : cut C m ((C.complex.d r (r + 1)).hom x)) :
    ∃ w, cut C m (x - (C.complex.d (r - 1) r).hom w) := by
  obtain ⟨n, hn, hx⟩ := cutoff_exists M r m ((C.termIso r).hom.hom x)
  induction n, hn using Nat.le_induction generalizing x with
  | base => exact ⟨0, by rw [map_zero, sub_zero]; exact hx⟩
  | succ n hn ih =>
    obtain ⟨v, hv⟩ := strip_one hb (by omega : b < r + 2 * ↑(n + 1)) x hx
      (cutoff_mono M _ hn hd)
    have e : (C.complex.d r (r + 1)).hom (x - (C.complex.d (r - 1) r).hom v) =
        (C.complex.d r (r + 1)).hom x := by
      rw [map_sub, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, d_comp_d,
        ModuleCat.hom_zero, LinearMap.zero_apply, sub_zero]
    obtain ⟨w, hw⟩ := ih _ (by rw [e]; exact hd) hv
    exact ⟨v + w, by rw [map_add, ← sub_sub]; exact hw⟩

variable (H : HodgeFiltrationModel C)

private lemma into_reduce {p : ℤ} (hp : -p = (m : ℤ))
    (hb : ∀ i : ℤ, b < i → IsZero (M.total.complex.homology i))
    (hm : b < r + 2 * ↑(m + 1)) (e : r + 1 = s) (x : C.complex.X r)
    (hd : (C.complex.d r s).hom x ∈ LinearMap.range ((into H p).f s).hom) :
    ∃ a w, ((into H p).f r).hom a = x - (C.complex.d (r - 1) r).hom w := by
  subst s
  rw [mem_into, hp] at hd
  obtain ⟨w, hw⟩ := strip hb hm x hd
  have h : x - (C.complex.d (r - 1) r).hom w ∈ LinearMap.range ((into H p).f r).hom := by
    rw [mem_into, hp]
    exact hw
  obtain ⟨a, ha⟩ := h
  exact ⟨a, w, ha⟩

/-- Over a field, the inclusion at index `p ≤ 0` induces an isomorphism in degree `r`
when the Hochschild total has zero cohomology above `b` and the first omitted coefficient
in degree `r - 1` has internal degree greater than `b`. -/
lemma into_iso (p r : ℤ) (hp : p ≤ 0)
    (hb : ∀ i : ℤ, b < i → IsZero (M.total.complex.homology i))
    (hm : b < r - 1 + 2 * (-p + 1)) : IsIso (homologyMap (into H p) r) := by
  let m := (-p).toNat
  have ep : -p = (m : ℤ) := by omega
  refine homology_iso_of_lifts (into H p) r ?_ ?_
  · intro x y _ hy
    obtain ⟨a, w, ha⟩ := into_reduce H ep hb (by omega : b < r - 1 + 2 * ↑(m + 1))
      (sub_add_cancel r 1) y ⟨x, hy.symm⟩
    refine ⟨a, ConcreteCategory.injective_of_mono_of_preservesPullback ((into H p).f r) ?_⟩
    have he : (C.complex.d (r - 1) r).hom (((into H p).f (r - 1)).hom a) =
        ((into H p).f r).hom x := by
      rw [ha, map_sub, hy, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, d_comp_d,
        ModuleCat.hom_zero, LinearMap.zero_apply, sub_zero]
    exact ((into H p).comm_apply _ _ a).symm.trans he
  · intro y hy
    obtain ⟨a, w, ha⟩ := into_reduce H ep hb (by omega : b < r + 2 * ↑(m + 1))
      rfl y (by rw [hy]; exact Submodule.zero_mem _)
    refine ⟨a, w, ?_, by rw [ha, sub_sub_cancel]⟩
    apply ConcreteCategory.injective_of_mono_of_preservesPullback ((into H p).f (r + 1))
    rw [map_zero, ← Hom.comm_apply]
    change (C.complex.d r (r + 1)).hom (((into H p).f r).hom a) = 0
    rw [ha, map_sub, hy, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, d_comp_d,
      ModuleCat.hom_zero, LinearMap.zero_apply, sub_zero]

/-- A uniform threshold for fixed bidegree and upper cohomological bound. -/
def threshold (p q b : ℤ) := |p| + |q| + |b| + 3

/-- The threshold is a valid page index. -/
lemma threshold_pos (p q b : ℤ) : 1 ≤ threshold p q b := by
  unfold threshold
  have := abs_nonneg b
  have := abs_nonneg q
  have := abs_nonneg p
  omega

/-- At and beyond the threshold, the first index of the page window is positive,
the last index is nonpositive, and its cutoff satisfies the bound for `into_iso`. -/
lemma threshold_spec {p q b r : ℤ} (h : threshold p q b ≤ r) :
    0 < p + r ∧ p - r + 1 ≤ 0 ∧ b < p + q - 1 + 2 * (-(p - r + 1) + 1) := by
  unfold threshold at h
  have := abs_nonneg b
  have := abs_nonneg q
  have := le_abs_self p
  have := neg_le_abs p
  have := neg_le_abs q
  have := le_abs_self b
  omega

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
