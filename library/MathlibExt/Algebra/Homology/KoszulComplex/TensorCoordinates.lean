/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KoszulComplex.TensorComparison
public import MathlibExt.Algebra.Category.ModuleCat.QuotientBasis
public import MathlibExt.Algebra.Homology.QuotientHomology

/-!
# Koszul comparison in coordinates over a quotient

Consider a complex identified degree by degree with tensor powers
over a second ring, with differential given by contraction. Take
a graded map identified with the exterior projection. A basis with
linearly ordered indices over the second ring and lifts of the form’s
values on it give a comparison from a Koszul complex. When the second
ring is a quotient and the factorial is a unit there, the composite
with projection becomes invertible in that degree over a further quotient.
-/

@[expose] public noncomputable section

namespace KoszulComplex

open CategoryTheory ModuleCat TensorPower

universe u

variable {A D B L : Type u} [CommRing A] [CommRing D] [CommRing B]
    [AddCommGroup L] [Module D L]
    {P : ChainComplex (ModuleCat.{u} A) ℕ} {W : ℕ → ModuleCat.{u} A}
    {π : ∀ n, P.X n ⟶ W n} {p : A →+* D} {l : L →ₗ[D] D}

/-- Coordinates identifying the differential of a chain complex
with contraction over a second ring, and a graded morphism out of
the complex with the projection to exterior powers. -/
structure TensorCoordinates (p : A →+* D) (l : L →ₗ[D] D) (π : ∀ n, P.X n ⟶ W n) where
  /-- Tensor coordinates on the terms. -/
  t (n : ℕ) : P.X n ≅ (restrictScalars p).obj (ModuleCat.of D (TensorPower D n L))
  /-- Exterior coordinates on the targets. -/
  w (n : ℕ) : W n ≅ (restrictScalars p).obj (ModuleCat.of D (⋀[D]^n L))
  /-- The differential is contraction. -/
  d (n : ℕ) (a : P.X (n + 1)) :
    (t n).hom (P.d (n + 1) n a) = contract l n ((t (n + 1)).hom a)
  /-- The given graded map is projection to wedges. -/
  proj (n : ℕ) (a : P.X n) :
    (w n).hom (π n a) = exteriorProjection D L n ((t n).hom a)

namespace TensorCoordinates

variable (c : TensorCoordinates (P := P) (W := W) p l π)
  {ι : Type u} [LinearOrder ι] (b : Module.Basis ι D L) (v : ι → A)
  (hv : ∀ i, p (v i) = l (b i))

/-- For a basis indexed by a linear order, if the coefficients lift the
values of the form on this basis, `tensorComparison_differential` gives a
chain map from the Koszul complex to the given tensor complex. -/
def comparison (c : TensorCoordinates (P := P) (W := W) p l π)
    (b : Module.Basis ι D L) (v : ι → A) (hv : ∀ i, p (v i) = l (b i)) :
    finsuppComplex A v ⟶ P :=
  ChainComplex.ofHom (fun n =>
    semilinearMapAddEquiv p _ (ModuleCat.of D (TensorPower D n L))
      (tensorComparison p b n) ≫ (c.t n).inv) (by
      intro n
      rw [← cancel_mono (c.t n).hom, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      let g := semilinearMapAddEquiv p ((finsuppComplex A v).X (n + 1))
        (ModuleCat.of D (TensorPower D (n + 1) L)) (tensorComparison p b (n + 1))
      change (c.t n).hom (P.d (n + 1) n ((c.t (n + 1)).inv (g a))) =
        tensorComparison p b n ((finsuppComplex A v).d (n + 1) n a)
      rw [c.d, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
      unfold finsuppComplex
      rw [complex_d_succ]
      exact (LinearMap.congr_fun (tensorComparison_differential p b n v l hv) a).symm)

/-- In tensor coordinates the comparison is the antisymmetrized
semilinear map from the exterior power. -/
theorem comparison_apply (n : ℕ) (a : (finsuppComplex A v).X n) :
    (c.t n).hom ((c.comparison b v hv).f n a) = tensorComparison p b n a :=
  ConcreteCategory.congr_hom ((c.t n).inv_hom_id) (tensorComparison p b n a)

/-- If the second ring is a quotient, then in any degree where
the factorial is a unit in that ring, comparison followed by
projection becomes invertible over a further quotient. Apply
`ModuleCat.isIso_extendScalars_map_of_basis` with
`tensorComparison_projection`. -/
theorem isIso_comparison_projection (f : A →+* B)
    (hf : Function.Surjective f) (hp : Function.Surjective p)
    (hk : RingHom.ker p ≤ RingHom.ker f) (n : ℕ) (hu : IsUnit (n.factorial : D)) :
    IsIso ((extendScalars f).map ((c.comparison b v hv).f n ≫ π n)) := by
  let g := (c.comparison b v hv).f n ≫ π n
  have h : IsIso ((extendScalars f).map (g ≫ (c.w n).hom)) := by
    refine isIso_extendScalars_map_of_basis f p hf hp hk (g ≫ (c.w n).hom)
      ((Finsupp.basisSingleOne : Module.Basis ι A (ι →₀ A)).exteriorPower n)
      (b.exteriorPower n) _ hu ?_
    intro s
    unfold g
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, c.proj,
      c.comparison_apply]
    exact tensorComparison_projection p b n s
  rw [Functor.map_comp] at h
  exact IsIso.of_isIso_comp_right ((extendScalars f).map g) ((extendScalars f).map (c.w n).hom)

include c in
/-- Suppose the supplied tensor coordinates identify the differential of `P` with contraction
by `l` and the graded map `π` with exterior projection. If `p : A →+* D` is surjective, the
image of the differential into degree `n` is the product of the preimage under `p` of the
range ideal of `l` with the whole degree-`n` module. -/
theorem range_d (hp : Function.Surjective p) (n : ℕ) :
    LinearMap.range (P.d (n + 1) n).hom = Ideal.comap p (LinearMap.range l) • ⊤ := by
  have ht : Function.Bijective (c.t n).hom.hom :=
    ConcreteCategory.bijective_of_isIso (c.t n).hom
  apply Submodule.map_injective_of_injective ht.1
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr ht.2]
  ext a
  rw [mem_smul_top_restrictScalars p hp, ← range_contract]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(c.t (n + 1)).hom x, (c.d n x).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (c.t (n + 1)).hom).2 x
    exact ⟨_, ⟨z, rfl⟩, (c.d n z).trans hx⟩

include c in
/-- If the supplied tensor coordinates identify the differential with contraction by `l` and
`π` with exterior projection, then `π 0` is an isomorphism. -/
theorem isIso_zero : IsIso (π 0) := by
  have h : Function.Bijective (exteriorProjection D L 0) := by
    let a := exteriorPower.toTensorPower D L 0
    have he : a.comp (exteriorProjection D L 0) = LinearMap.id := by
      refine LinearMap.ext_on_range PiTensorProduct.span_tprod_eq_top fun v => ?_
      rw [LinearMap.comp_apply, exteriorProjection_tprod]
      exact exteriorPower.toTensorPower_zero_ιMulti _ _ _
    exact ⟨Function.LeftInverse.injective (g := a) (fun z => LinearMap.congr_fun he z),
      fun y => ⟨a y, (exteriorProjection_toTensorPower D L 0 y).trans (one_smul ℕ y)⟩⟩
  have e : (c.w 0).hom ∘ π 0 = exteriorProjection D L 0 ∘ (c.t 0).hom :=
    funext (c.proj 0)
  rw [ConcreteCategory.isIso_iff_bijective,
    ← Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso (c.w 0).hom), e]
  exact h.comp (ConcreteCategory.bijective_of_isIso (c.t 0).hom)

/-- Suppose the tensor complex in the given coordinates is exact
in positive degrees. Assume that the coordinate ring is a quotient
and that a further quotient has kernel in the original ring equal
to both the preimage of the form's range and the ideal of the lifted
coefficients. If every finite list of coefficients with distinct
indices is weakly regular, the Koszul comparison is a quasi-isomorphism. -/
theorem quasiIso_comparison (f : A →+* B)
    (hf : Function.Surjective f) (hp : Function.Surjective p)
    (hker : Ideal.comap p (LinearMap.range l) = RingHom.ker f)
    (hspan : Ideal.span (Set.range v) = RingHom.ker f)
    (hr : ∀ {n : ℕ} (e : Fin n → ι), Function.Injective e →
      RingTheory.Sequence.IsWeaklyRegular A (List.ofFn fun j => v (e j)))
    (hP : ∀ n, P.ExactAt (n + 1)) : QuasiIso (c.comparison b v hv) := by
  constructor
  rintro (_ | n)
  · have hk : RingHom.ker p ≤ RingHom.ker f := by
      rw [← hker]
      intro x hx
      exact Ideal.mem_comap.mpr ((RingHom.mem_ker.mp hx).symm ▸
        (LinearMap.range l).zero_mem)
    apply ChainComplex.quasiIsoAt_zero_of_extendScalars f hf
    · rw [range_finsuppComplex_d_zero, hspan]
    · rw [c.range_d hp, hker]
    · have := c.isIso_zero
      have h := c.isIso_comparison_projection b v hv f hf hp hk 0 (by simp)
      rw [Functor.map_comp] at h
      exact IsIso.of_isIso_comp_right _ ((extendScalars f).map (π 0))
  · exact (quasiIsoAt_iff_exactAt _ _
      (finsuppComplex_exactAt_of_finite_isWeaklyRegular A v hr n)).mpr (hP n)

end TensorCoordinates

end KoszulComplex
