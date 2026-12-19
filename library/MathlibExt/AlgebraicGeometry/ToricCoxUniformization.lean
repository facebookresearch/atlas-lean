/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ToricCoxCoordinates
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Field

/-!
# Cox uniformization of a smooth complete toric variety

The forward map evaluates the semigroup algebra on Cox coordinates. Restriction to a face
preserves these evaluations, so the chart maps glue, and the ray-matrix kernel acts trivially.

To invert the map, fix characters dual to the rays of the chart and subtract their contribution
from each character. The remaining character and its negative belong to the dual semigroup, so
its value is a unit. A full-dimensional cone provides a lattice basis of rays that lifts this
torus factor back to Cox coordinates. Two lifts with the same affine point differ by an explicit
kernel element, even when some of their coordinates vanish. The Cartesian chart overlaps then
identify their orbits, and the local continuous sections give a continuous global inverse.

## Reference

D. Cox, *The homogeneous coordinate ring of a toric variety*, §2, Theorem 2.1 and Lemmas 2.2–2.3.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ComplexAnalytification

open CategoryTheory _root_.AlgebraicGeometry TopologicalSpace Filter
open scoped Topology

private lemma mem_basicOpen_iff_eval_ne_zero {X : Scheme.{0}} {y : X ⟶ Spec (.of ℂ)}
    (p : ComplexPoints y) (r : Γ(X, ⊤)) :
    p.Mem (X.basicOpen r) ↔ ComplexPoints.eval r p p.mem_top ≠ 0 := by
  change p.hom ⁻¹ᵁ X.basicOpen r = ⊤ ↔ _
  rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine']
  let c := (Scheme.ΓSpecIso (.of ℂ)).hom (p.hom.appTop r)
  change PrimeSpectrum.basicOpen c = ⊤ ↔ c ≠ 0
  by_cases h : c = 0
  · simp [h]
  · refine iff_of_true (eq_top_iff.mpr fun x _ => ?_) h
    intro hc
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hc (isUnit_iff_ne_zero.mpr h))

private lemma affine_continuous_of_global {X : Scheme.{0}} [IsAffine X]
    {y : X ⟶ Spec (.of ℂ)} {B : Type*} [TopologicalSpace B] (f : B → ComplexPoints y)
    (hf : ∀ r : Γ(X, ⊤), Continuous fun b => ComplexPoints.eval r (f b) (f b).mem_top) :
    Continuous f := by
  rw [ComplexPoints.continuous_iff]
  intro U s V hV
  apply isOpen_iff_mem_nhds.mpr
  rintro b ⟨hb, hs⟩
  obtain ⟨r, hrU, hbr⟩ := (isAffineOpen_top X).exists_basicOpen_le
    ⟨(f b).schemePoint, ((f b).schemePoint_mem_iff U).mpr hb⟩ (by trivial)
  let ev (t : Γ(X, ⊤)) (x : B) := ComplexPoints.eval t (f x) (f x).mem_top
  have h₀ : ev r b ≠ 0 := (mem_basicOpen_iff_eval_ne_zero _ r).mp
    (((f b).schemePoint_mem_iff _).mp hbr)
  let s' := X.presheaf.map (homOfLE hrU).op s
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj r s'
  have eq_val (x : B) (hx : ev r x ≠ 0) (h : (f x).Mem U) :
      ComplexPoints.eval s (f x) h = ev a x / ev r x ^ k := by
    have hm := (mem_basicOpen_iff_eval_ne_zero _ r).mpr hx
    have ha' := congrArg (ComplexPoints.evalHom (f x) hm) ha
    change ComplexPoints.evalHom (f x) hm (s' * _ ^ k) = _ at ha'
    simp only [map_mul, map_pow, ComplexPoints.evalHom_apply] at ha'
    apply (eq_div_iff (pow_ne_zero k hx)).mpr
    change ComplexPoints.eval s' (f x) hm *
        ComplexPoints.eval (X.presheaf.map (homOfLE (X.basicOpen_le r)).op r) (f x) hm ^ k =
        ComplexPoints.eval (X.presheaf.map (homOfLE (X.basicOpen_le r)).op a) (f x) hm at ha'
    simpa only [s', ComplexPoints.eval_map, ev] using ha'
  have hh : ContinuousAt (fun x => ev a x / ev r x ^ k) b :=
    (hf a).continuousAt.div ((hf r).continuousAt.pow k) (pow_ne_zero k h₀)
  have hval : ev a b / ev r b ^ k ∈ V := by rw [← eq_val b h₀ hb]; exact hs
  have hv := hh (hV.mem_nhds hval)
  have hn : ∀ᶠ x in 𝓝 b, ev r x ≠ 0 := (hf r).continuousAt.eventually_ne h₀
  filter_upwards [hn, hv] with x hx hvx
  have h := ((mem_basicOpen_iff_eval_ne_zero _ r).mpr hx).mono hrU
  exact ⟨h, (eq_val x hx h).symm ▸ hvx⟩

private def openLift {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y) [IsOpenImmersion f.left]
    (p : {p : space Y // p.Mem f.left.opensRange}) : space X := by
  let l := IsOpenImmersion.lift f.left p.1.hom (by
    rintro _ ⟨t, rfl⟩; exact (ComplexPoints.mem_iff t).mp p.2)
  have hl : l ≫ f.left = p.1.hom := IsOpenImmersion.lift_fac _ _ _
  exact ⟨l, by rw [← f.w, ← Category.assoc, hl, p.1.hom_comp]⟩

private lemma spaceMap_openLift {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y) [IsOpenImmersion f.left]
    (p : {p : space Y // p.Mem f.left.opensRange}) : spaceMap f (openLift f p) = p.val := by
  apply ComplexPoints.ext
  exact IsOpenImmersion.lift_fac _ _ _

private lemma continuous_of_continuous_spaceMap {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y)
    [IsOpenImmersion f.left] {B : Type*} [TopologicalSpace B] {g : B → space X}
    (hg : Continuous fun b => spaceMap f (g b)) : Continuous g := by
  apply (ComplexPoints.continuous_iff (f := fun b => (g b : ComplexPoints X.hom))).mpr
  intro U s V hV
  let W := f.left ''ᵁ U
  let t := (f.left.appIso U).inv s
  have he := f.left.preimage_image_eq U
  have eqs : f.left.app W t = X.left.presheaf.map (homOfLE he.le).op s :=
    congrArg (fun k : Γ(X.left, U) ⟶ Γ(X.left, f.left ⁻¹ᵁ W) => k s) (f.left.appIso_inv_app U)
  have hm (p : space X) : (spaceMap f p).Mem W ↔ p.Mem U := by
    change p.Mem (f.left ⁻¹ᵁ W) ↔ p.Mem U
    rw [he]
  have hv (p : space X) (hp : (spaceMap f p).Mem W) :
      ComplexPoints.eval t (spaceMap f p) hp = ComplexPoints.eval s p ((hm p).mp hp) := by
    exact (ComplexPoints.eval_map_point (U := W) f.left f.w t p hp).trans
      ((congrArg (fun a : Γ(X.left, f.left ⁻¹ᵁ W) => ComplexPoints.eval a p hp) eqs).trans
        (ComplexPoints.eval_map he.le s p hp))
  convert (ComplexPoints.isOpen_basicSet (y := Y.hom) W t hV).preimage hg using 1
  ext b
  constructor
  · rintro ⟨hb, h⟩; exact ⟨(hm _).mpr hb, (hv _ _).symm ▸ h⟩
  · rintro ⟨hb, h⟩; exact ⟨(hm _).mp hb, hv _ _ ▸ h⟩

private lemma continuous_openLift {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y)
    [IsOpenImmersion f.left] : Continuous (openLift f) := by
  apply continuous_of_continuous_spaceMap f
  simpa only [spaceMap_openLift] using
    (continuous_subtype_val : Continuous
      (Subtype.val : {p : space Y // p.Mem f.left.opensRange} → _))

end MathlibExt.AlgebraicGeometry.ComplexAnalytification

namespace MathlibExt.AlgebraicGeometry.ToricCoxCoordinates

open CategoryTheory _root_.AlgebraicGeometry ComplexAnalytification FiniteToricCoordinates
  CoxGradedSheaves CoxNormalizedSheafification
open scoped Topology

variable {n : ℕ} {F : FiniteFan n} (R : Rays F)

@[instance_reducible]
private def rayDecidable (σ : Cone n) (i : Fin R.count) : Decidable (rayInCone R σ i) :=
  Classical.propDecidable _

attribute [local instance] rayDecidable

/-! ### Evaluation on charts and descent to orbits -/

private abbrev OnChart (σ : Cone n) (z : CoxOpen R) :=
  ∀ i, ¬rayInCone R σ i → z.val i ≠ 0

private lemma pairing_nonneg {σ : Cone n} (u : dualSemigroup σ) {i : Fin R.count}
    (hi : rayInCone R σ i) : 0 ≤ rayPairing R u.val i := by
  have hm : latticeCast n (R.generator i) ∈ R.cone i := by
    rw [R.cone_eq]
    exact PointedCone.subset_hull (Set.mem_singleton _)
  have h := u.property _ (hi hm)
  change 0 ≤ ∑ j, (u.val j : ℝ) * (R.generator i j : ℝ) at h
  unfold rayPairing
  exact_mod_cast h

private def chartMonomial {σ : Cone n} (z : CoxOpen R) (hz : OnChart R σ z) :
    Multiplicative (dualSemigroup σ) →* ℂ where
  toFun u := coxMonomial R z u.toAdd.val
  map_one' := by simp [coxMonomial, rayPairing]
  map_mul' u v := by
    change (∏ i, z.val i ^ rayPairing R (u.toAdd.val + v.toAdd.val) i) =
      (∏ i, z.val i ^ rayPairing R u.toAdd.val i) * (∏ i, z.val i ^ rayPairing R v.toAdd.val i)
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h : rayPairing R (u.toAdd.val + v.toAdd.val) i =
        rayPairing R u.toAdd.val i + rayPairing R v.toAdd.val i := by
      simp [rayPairing, add_mul, Finset.sum_add_distrib]
    rw [h]
    apply zpow_add'
    by_cases hi : rayInCone R σ i
    · have hu := pairing_nonneg R u.toAdd hi
      have hv := pairing_nonneg R v.toAdd hi
      omega
    · exact Or.inl (hz i hi)

private def chartEvaluation {σ : Cone n} (z : CoxOpen R) (hz : OnChart R σ z) :
    CoordinateRing ℂ σ →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ _ (chartMonomial R z hz)

private def chartPoint {σ : Cone n} (z : CoxOpen R) (hz : OnChart R σ z) :
    space (affineChart ℂ σ) :=
  ⟨Spec.map (CommRingCat.ofHom (chartEvaluation R z hz).toRingHom), by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (CoordinateRing ℂ σ))) = 𝟙 _
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (algebraMap ℂ (CoordinateRing ℂ σ)) ≫
        CommRingCat.ofHom (chartEvaluation R z hz).toRingHom = 𝟙 _ := by
      ext r
      exact (chartEvaluation R z hz).commutes r
    rw [h, Spec.map_id]⟩

private lemma characterValue_chartPoint {σ : Cone n} (z : CoxOpen R) (hz : OnChart R σ z)
    (u : dualSemigroup σ) :
    characterValue σ u (chartPoint R z hz) = coxMonomial R z u.val := by
  change ((Spec.map (CommRingCat.ofHom (chartEvaluation R z hz).toRingHom)).appTop ≫
    (Scheme.ΓSpecIso (.of ℂ)).hom)
      ((Scheme.ΓSpecIso (.of (CoordinateRing ℂ σ))).inv (AddMonoidAlgebra.single u 1)) = _
  rw [Scheme.ΓSpecIso_naturality]
  simp [chartEvaluation, chartMonomial]

private lemma prod_powers {ι : Type*} (s : Finset ι) (g : ℂˣ) (a : ι → ℤ) :
    g ^ (∑ i ∈ s, a i) = ∏ i ∈ s, g ^ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

private lemma gaugePairing (g : CoxGroup R) (u : Lattice n) :
    ∏ i, g.val i ^ rayPairing R u i = 1 := by
  have hg (j : Fin n) : ∏ i, g.val i ^ R.generator i j = 1 := congrFun g.property j
  calc
    ∏ i, g.val i ^ rayPairing R u i = ∏ i, ∏ j, (g.val i ^ R.generator i j) ^ u j := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [rayPairing, prod_powers, ← zpow_mul, mul_comm (u _) (R.generator _ _)]
    _ = ∏ j, (∏ i, g.val i ^ R.generator i j) ^ u j := by
      rw [Finset.prod_comm]; simp only [Finset.prod_zpow]
    _ = 1 := by simp [hg]

private lemma coxMonomial_smul (g : CoxGroup R) (z : CoxOpen R) (u : Lattice n) :
    coxMonomial R (g • z) u = coxMonomial R z u := by
  change (∏ i, ((g.val i : ℂ) * z.val i) ^ rayPairing R u i) = _
  simp only [mul_zpow, Finset.prod_mul_distrib]
  have h := congrArg (Units.val : ℂˣ → ℂ) (gaugePairing R g u)
  simpa [coxMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val] using
    congrArg (fun a : ℂ => a * coxMonomial R z u) h

private lemma chartPoint_face {σ τ : Cone n} (h : τ.IsFaceOf σ) (z : CoxOpen R)
    (hτ : OnChart R τ z) (hσ : OnChart R σ z) :
    spaceMap (faceMap ℂ h) (chartPoint R z hτ) = chartPoint R z hσ := by
  have e : (chartEvaluation R z hτ).comp (faceRingMap ℂ h) = chartEvaluation R z hσ := by
    apply AddMonoidAlgebra.algHom_ext
    · intro m
      simp [chartEvaluation, chartMonomial, dualInclusion]
    · exact Subsingleton.elim _ _
  apply ComplexPoints.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (congrArg AlgHom.toRingHom e)

private def chartImage (T : Realization ℂ F) (z : CoxOpen R) (σ : F.Face)
    (hz : OnChart R σ.val z) : space T.scheme :=
  spaceMap (T.chartMap σ) (chartPoint R z hz)

private lemma chartImage_face (T : Realization ℂ F) (z : CoxOpen R) (τ σ : F.Face)
    (h : τ.val.IsFaceOf σ.val) (hτ : OnChart R τ.val z) (hσ : OnChart R σ.val z) :
    chartImage R T z τ hτ = chartImage R T z σ hσ := by
  unfold chartImage
  rw [← chartPoint_face R h z hτ hσ]
  change functor.map (T.chartMap τ) _ =
    (functor.map (faceMap ℂ h) ≫ functor.map (T.chartMap σ)) _
  rw [← functor.map_comp, T.face_naturality]

private lemma chartImage_eq (T : Realization ℂ F) (z : CoxOpen R) (σ τ : F.Face)
    (hσ : OnChart R σ.val z) (hτ : OnChart R τ.val z) :
    chartImage R T z σ hσ = chartImage R T z τ hτ := by
  have hst : OnChart R (F.intersection σ τ).val z := by
    intro i hi hi0
    exact hi (le_inf (of_not_not (fun hn => hσ i hn hi0)) (of_not_not (fun hn => hτ i hn hi0)))
  exact (chartImage_face R T z (F.intersection σ τ) σ
    (F.intersection_face _ σ.2 _ τ.2) hst hσ).symm.trans
    (chartImage_face R T z (F.intersection σ τ) τ (by
      change (σ.val ⊓ τ.val).IsFaceOf τ.val
      simpa [inf_comm] using F.intersection_face _ τ.2 _ σ.2) hst hτ)

private lemma exists_chart (z : CoxOpen R) : ∃ σ : F.Face, OnChart R σ.val z := by
  obtain ⟨σ, hσ, hz⟩ := z.property
  exact ⟨⟨σ, hσ⟩, hz⟩

private def coxPoint (T : Realization ℂ F) (z : CoxOpen R) : space T.scheme :=
  chartImage R T z (exists_chart R z).choose (exists_chart R z).choose_spec

private lemma coxPoint_eq (T : Realization ℂ F) (z : CoxOpen R) (σ : F.Face)
    (hσ : OnChart R σ.val z) : coxPoint R T z = chartImage R T z σ hσ :=
  chartImage_eq R T z _ _ _ _

private lemma coxPoint_smul (T : Realization ℂ F) (g : CoxGroup R) (z : CoxOpen R) :
    coxPoint R T (g • z) = coxPoint R T z := by
  obtain ⟨σ, hσ⟩ := exists_chart R z
  have hg : OnChart R σ.val (g • z) := fun i hi => mul_ne_zero (g.val i).ne_zero (hσ i hi)
  rw [coxPoint_eq R T _ σ hg, coxPoint_eq R T _ σ hσ]
  apply congrArg (spaceMap (T.chartMap σ))
  have h : chartEvaluation R _ hg = chartEvaluation R z hσ := by
    apply AddMonoidAlgebra.algHom_ext
    · intro m
      simp [chartEvaluation, chartMonomial, coxMonomial_smul]
    · exact Subsingleton.elim _ _
  apply ComplexPoints.ext
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (congrArg AlgHom.toRingHom h)

private def orbitPoint (T : Realization ℂ F) : CoxQuotient R → space T.scheme :=
  Quotient.lift (coxPoint R T) (by
    rintro _ z ⟨g, rfl⟩
    exact coxPoint_smul R T g z)

private lemma orbitPoint_normalization (T : Realization ℂ F) (z : CoxOpen R) (σ : F.Face)
    (hz : OnChart R σ.val z) : ∃ p : space (affineChart ℂ σ.val),
    orbitPoint R T (Quotient.mk'' z) = spaceMap (T.chartMap σ) p ∧
      ∀ u : dualSemigroup σ.val, characterValue σ.val u p = coxMonomial R z u.val :=
  ⟨chartPoint R z hz, coxPoint_eq R T z σ hz, characterValue_chartPoint R z hz⟩

/-! ### The analytic topology on the forward map -/

private def pointAlg {σ : Cone n} (p : space (affineChart ℂ σ)) : CoordinateRing ℂ σ →ₐ[ℂ] ℂ :=
  Spec.homEquivAlgHom ⟨p.hom, by simpa [affineChart, Spec.algebraMap] using p.hom_comp⟩

private lemma alg_spec {σ : Cone n} (p : space (affineChart ℂ σ)) :
    Spec.map (CommRingCat.ofHom (pointAlg p).toRingHom) = p.hom := Spec.map_preimage _

private def pointChar {σ : Cone n} (p : space (affineChart ℂ σ)) :
    Multiplicative (dualSemigroup σ) →* ℂ :=
  (pointAlg p : CoordinateRing ℂ σ →* ℂ).comp (AddMonoidAlgebra.of ℂ _)

private lemma pointChar_val {σ : Cone n} (p : space (affineChart ℂ σ)) (u : dualSemigroup σ) :
    pointChar p (.ofAdd u) = characterValue σ u p := by
  let a := CommRingCat.ofHom (pointAlg p).toRingHom
  have h : (Spec.map a).appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom =
      (Scheme.ΓSpecIso (.of (CoordinateRing ℂ σ))).hom ≫ a := Scheme.ΓSpecIso_naturality a
  erw [alg_spec p] at h
  change _ = (p.hom.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom)
    ((Scheme.ΓSpecIso (.of (CoordinateRing ℂ σ))).inv (AddMonoidAlgebra.single u 1))
  erw [h]
  change pointAlg p (AddMonoidAlgebra.single u 1) = pointAlg p
    ((Scheme.ΓSpecIso (.of (CoordinateRing ℂ σ))).hom
      ((Scheme.ΓSpecIso (.of (CoordinateRing ℂ σ))).inv (AddMonoidAlgebra.single u 1)))
  rw [Iso.inv_hom_id_apply]

private lemma char_ext {σ : Cone n} {p q : space (affineChart ℂ σ)}
    (h : ∀ u : dualSemigroup σ, pointChar p (.ofAdd u) = pointChar q (.ofAdd u)) : p = q := by
  have he : pointAlg p = pointAlg q := AddMonoidAlgebra.algHom_ext h (Subsingleton.elim _ _)
  apply ComplexPoints.ext
  rw [← alg_spec p, ← alg_spec q, he]

private lemma continuous_topEval {X : Scheme.{0}} (y : X ⟶ Spec (.of ℂ)) (t : Γ(X, ⊤)) :
    Continuous fun p : ComplexPoints y => ComplexPoints.eval t p p.mem_top := by
  rw [continuous_def]
  intro V hV
  have e : (fun p : ComplexPoints y => ComplexPoints.eval t p p.mem_top) ⁻¹' V =
      ComplexPoints.basicSet ⊤ t V := by
    ext p
    exact ⟨fun h => ⟨p.mem_top, h⟩, fun ⟨_, h⟩ => h⟩
  rw [e]
  exact ComplexPoints.isOpen_basicSet ⊤ t hV

private lemma continuous_characterValue {σ : Cone n} (u : dualSemigroup σ) :
    Continuous fun p : space (affineChart ℂ σ) => pointChar p (.ofAdd u) := by
  let t : Γ((affineChart ℂ σ).left, ⊤) :=
    (Scheme.ΓSpecIso (.of (CoordinateRing ℂ σ))).inv (AddMonoidAlgebra.single u 1)
  exact (continuous_topEval (affineChart ℂ σ).hom t).congr fun p => (pointChar_val p u).symm

private lemma continuous_chartEval (σ : Cone n) (t : CoordinateRing ℂ σ) :
    Continuous fun z : {z : CoxOpen R // OnChart R σ z} =>
      chartEvaluation R z.val z.property t := by
  classical
  induction t using AddMonoidAlgebra.induction_on with
  | of u =>
    simp only [chartEvaluation, AddMonoidAlgebra.lift_of]
    change Continuous fun z : {z : CoxOpen R // OnChart R σ z} =>
      ∏ i, z.val.val i ^ rayPairing R u.val i
    apply continuous_finsetProd
    intro i _
    apply ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).zpow₀
    intro z
    by_cases hi : rayInCone R σ i
    · exact .inr (pairing_nonneg R u hi)
    · exact .inl (z.property i hi)
  | add x y hx hy => simpa only [map_add, Pi.add_def] using hx.add hy
  | smul c x hx =>
    simp only [map_smul]
    exact (continuous_const (y := c)).smul hx

private lemma continuous_chartPoint (σ : Cone n) :
    Continuous fun z : {z : CoxOpen R // OnChart R σ z} => chartPoint R z.val z.property := by
  let : IsAffine (affineChart ℂ σ).left :=
    inferInstanceAs (IsAffine (Spec (.of (CoordinateRing ℂ σ))))
  apply affine_continuous_of_global (y := (affineChart ℂ σ).hom)
  intro r
  change Continuous fun z : {z : CoxOpen R // OnChart R σ z} =>
    ((Spec.map (CommRingCat.ofHom (chartEvaluation R z.val z.property).toRingHom)).appTop ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom) r
  simp only [Scheme.ΓSpecIso_naturality]
  exact continuous_chartEval R σ _

private lemma open_onChart (σ : Cone n) : IsOpen {z : CoxOpen R | OnChart R σ z} := by
  classical
  have he : {z : CoxOpen R | OnChart R σ z} =
      ⋂ i : {i // ¬rayInCone R σ i}, {z : CoxOpen R | z.val i.val ≠ 0} := by
    ext z; simp [OnChart]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun
    ((continuous_apply i.val).comp continuous_subtype_val) continuous_const

private lemma continuous_orbitPoint (T : Realization ℂ F) : Continuous (orbitPoint R T) := by
  apply Continuous.quotient_lift
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨σ, hσ⟩ := exists_chart R z
  have hc : Continuous fun w : {w : CoxOpen R // OnChart R σ.val w} => coxPoint R T w.val := by
    apply ((spaceMap (T.chartMap σ)).hom.continuous.comp (continuous_chartPoint R σ.val)).congr
    intro w
    exact (coxPoint_eq R T w.val σ w.property).symm
  exact ((continuousOn_iff_continuous_domRestrict.mpr hc) z hσ).continuousAt
    ((open_onChart R σ.val).mem_nhds hσ)

/-! ### Dual coordinates and a basis among the rays -/

private abbrev BasisN (n : ℕ) := Module.Basis (Fin n) ℤ (Lattice n)
private abbrev InRay (σ : Cone n) := {i : Fin R.count // rayInCone R σ i}
private abbrev duality (n : ℕ) := Module.piEquiv (Fin n) ℤ ℤ
private def coordChar (b : BasisN n) (j : Fin n) : Lattice n := (duality n).symm (b.coord j)

private lemma pairing_linear (u : Lattice n) (i : Fin R.count) :
    rayPairing R u i = duality n u (R.generator i) := by
  simp [rayPairing, duality, Module.piEquiv_apply_apply, mul_comm]

private lemma coordChar_apply (b : BasisN n) (j : Fin n) (v : Lattice n) :
    duality n (coordChar b j) v = b.repr v j := by simp [coordChar, Module.Basis.coord_apply]

private lemma sum_coordChar (b : BasisN n) (u : Lattice n) :
    ∑ j, (duality n u (b j)) • coordChar b j = u := by
  apply (duality n).injective
  apply b.ext
  intro j
  classical
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, coordChar_apply,
    Module.Basis.repr_self_apply, smul_eq_mul]
  simp

private lemma dual_mem_iff (sm : SmoothComplete R) (σ : F.Face) (u : Lattice n) :
    u ∈ dualSemigroup σ.val ↔ ∀ i : InRay R σ.val, 0 ≤ rayPairing R u i.val := by
  have hcast (v : Lattice n) : character n u (latticeCast n v) = (duality n u v : ℝ) := by
    simp [character, latticeCast, duality, Module.piEquiv_apply_apply, mul_comm]
  constructor
  · intro hu i
    have hm : latticeCast n (R.generator i.val) ∈ R.cone i.val := by
      rw [R.cone_eq]; exact PointedCone.subset_hull (Set.mem_singleton _)
    have h := hu (latticeCast n (R.generator i.val)) (i.property hm)
    rw [hcast] at h
    rw [pairing_linear]
    exact_mod_cast h
  · intro h x hx
    rw [(sm.smooth σ.val σ.property).2] at hx
    induction hx using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hv
      rw [hcast]
      exact_mod_cast (pairing_linear R u i ▸ h ⟨i, hi⟩)
    | zero => simp
    | add a b _ _ ha hb => simpa using add_nonneg ha hb
    | smul c a _ ha =>
      change 0 ≤ character n u ((c : ℝ) • a)
      rw [map_smul]
      exact mul_nonneg c.property ha

private lemma exists_rayBasis (sm : SmoothComplete R) :
    ∃ (b : BasisN n) (f : Fin n ↪ Fin R.count), ∀ j, R.generator (f j) = b j := by
  classical
  let V (σ : F.Face) := Submodule.span ℝ (Set.range fun i : InRay R σ.val =>
    latticeCast n (R.generator i.val))
  have hV : ∃ σ, V σ = ⊤ := by
    by_contra! hn
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V hn
    have hcov : x ∈ F.support := sm.complete.symm ▸ Set.mem_univ x
    obtain ⟨σ, hσ, h⟩ : ∃ σ ∈ F.cones, x ∈ σ := by simpa [FiniteFan.support] using hcov
    apply hx ⟨σ, hσ⟩
    rw [(sm.smooth σ hσ).2] at h
    apply PointedCone.hull_le_span _ _ at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := hV
  obtain ⟨b, e, he, hgen⟩ := (sm.smooth σ.val σ.property).1
  have hc : Fintype.card (Fin n) ≤ Fintype.card (InRay R σ.val) := by
    simpa [Module.finrank_pi] using finrank_le_of_span_eq_top hσ
  have es := ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨he, (Fintype.card_le_of_injective e he).antisymm hc⟩).surjective
  let a := Equiv.ofBijective e ⟨he, es⟩
  refine ⟨b, a.symm.toEmbedding.trans (Function.Embedding.subtype _), fun j => ?_⟩
  exact (hgen (a.symm j)).trans (congrArg b (a.apply_symm_apply j))

/-! ### Separating the unit and nonnegative coordinates -/

private def pairingForm (i : Fin R.count) : Lattice n →ₗ[ℤ] ℤ :=
  (LinearMap.applyₗ (R := ℤ) (R.generator i)).comp (duality n).toLinearMap

private lemma pairingForm_eq (u : Lattice n) (i : Fin R.count) :
    pairingForm R i u = rayPairing R u i := (pairing_linear R u i).symm

private structure LocalFrame (σ : F.Face) where
  d : InRay R σ.val → dualSemigroup σ.val
  delta : ∀ i j, pairingForm R j.val (d i).val = if i = j then 1 else 0

private def frameOf (sm : SmoothComplete R) (σ : F.Face) : LocalFrame R σ := by
  classical
  choose b e he hb using (sm.smooth σ.val σ.property).1
  have ht (i j : InRay R σ.val) : pairingForm R j.val (coordChar b (e i)) =
      if i = j then 1 else 0 := by
    calc
      _ = duality n (coordChar b (e i)) (R.generator j.val) := rfl
      _ = b.repr (R.generator j.val) (e i) := coordChar_apply _ _ _
      _ = _ := by
        rw [hb j, Module.Basis.repr_self_apply]
        by_cases h : i = j
        · subst j; simp
        · have h' : e j ≠ e i := fun eq => h (he eq).symm
          rw [ite_eq_right h', ite_eq_right h]
  exact ⟨fun i => ⟨coordChar b (e i), (dual_mem_iff R sm σ _).mpr fun j => by
    rw [← pairingForm_eq, ht]; split <;> decide⟩, ht⟩

private def residualLinear {σ : F.Face} (D : LocalFrame R σ) : Lattice n →ₗ[ℤ] Lattice n := by
  classical
  exact LinearMap.id - ∑ i : InRay R σ.val, (pairingForm R i.val).smulRight (D.d i).val

private lemma residual_eq {σ : F.Face} (D : LocalFrame R σ) (u : Lattice n) :
    residualLinear R D u = u - ∑ i : InRay R σ.val, pairingForm R i.val u • (D.d i).val := by
  classical
  simp [residualLinear]

private lemma residual_pair {σ : F.Face} (D : LocalFrame R σ) (u : Lattice n) (j : InRay R σ.val) :
    pairingForm R j.val (residualLinear R D u) = 0 := by
  classical
  rw [residual_eq, map_sub, map_sum]
  simp only [map_smul, D.delta, smul_eq_mul]
  simp

private def residual (sm : SmoothComplete R) {σ : F.Face} (D : LocalFrame R σ) :
    Lattice n →+ dualSemigroup σ.val :=
  (residualLinear R D).toAddMonoidHom.codRestrict _ (fun u =>
    (dual_mem_iff R sm σ _).mpr fun i => by
      rw [← pairingForm_eq]
      exact le_of_eq (residual_pair R D u i).symm)

private lemma decompose_char (sm : SmoothComplete R) {σ : F.Face} (D : LocalFrame R σ)
    (u : dualSemigroup σ.val) :
    residual R sm D u.val + ∑ i : InRay R σ.val, (pairingForm R i.val u.val).toNat • D.d i = u := by
  classical
  apply Subtype.ext
  change residualLinear R D u.val + _ = u.val
  rw [residual_eq]
  have h (i : InRay R σ.val) : 0 ≤ pairingForm R i.val u.val := by
    rw [pairingForm_eq]; exact (dual_mem_iff R sm σ _).mp u.property i
  have ht (i : InRay R σ.val) :
      (((pairingForm R i.val u.val).toNat • D.d i : dualSemigroup σ.val) : Lattice n) =
        pairingForm R i.val u.val • (D.d i).val := by
    change (pairingForm R i.val u.val).toNat • (D.d i).val = _
    rw [← natCast_zsmul, Int.toNat_of_nonneg (h i)]
  simp only [AddSubmonoid.coe_finsetSum, ht, sub_add_cancel]

private lemma char_product {A : Type*} [AddCommGroup A] {M : Type*} [CommGroup M]
    (H : Multiplicative A →* M) {ι : Type*} [Fintype ι] (a : ι → ℤ) (v : ι → A) :
    H (.ofAdd (∑ i, a i • v i)) = ∏ i, H (.ofAdd (v i)) ^ a i := by
  simp only [ofAdd_sum, ofAdd_zsmul, map_prod, map_zpow]

private def torusChar (t : Fin R.count → ℂˣ) : Multiplicative (Lattice n) →* ℂˣ where
  toFun u := ∏ i, t i ^ pairingForm R i u.toAdd
  map_one' := by change (∏ i, t i ^ pairingForm R i 0) = 1; simp
  map_mul' u v := by
    change (∏ i, t i ^ pairingForm R i (u.toAdd + v.toAdd)) = _
    simp [map_add, zpow_add, Finset.prod_mul_distrib]

private def insertOn {I J M : Type*} [One M] (e : I ↪ J) (a : I → M) : J → M :=
  Function.extend e a 1

private lemma prod_insert {I J M N : Type*} [Fintype I] [Fintype J] [One M] [CommMonoid N]
    (e : I ↪ J) (a : I → M) (f : J → M → N) (h : ∀ j, f j 1 = 1) :
    ∏ j, f j (insertOn e a j) = ∏ i, f (e i) (a i) := by
  classical
  rw [← Finset.prod_extend_one_of_injective (t := Finset.univ) (fun i => f (e i) (a i))
    e.injective (fun _ => Finset.mem_univ _)]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    simp [insertOn, e.injective.extend_apply]
  · simp [insertOn, Function.extend_apply' _ _ _ hj, h]

private def basisLift (b : BasisN n) (e : Fin n ↪ Fin R.count)
    (H : Multiplicative (Lattice n) →* ℂˣ) :
    Fin R.count → ℂˣ := insertOn e (fun j => H (.ofAdd (coordChar b j)))

private lemma torusChar_basisLift (b : BasisN n) (e : Fin n ↪ Fin R.count)
    (he : ∀ j, R.generator (e j) = b j) (H : Multiplicative (Lattice n) →* ℂˣ) (u : Lattice n) :
    torusChar R (basisLift R b e H) (.ofAdd u) = H (.ofAdd u) := by
  change (∏ i, (insertOn e _ i) ^ pairingForm R i u) = _
  rw [prod_insert e _ (fun i x => x ^ pairingForm R i u) (by simp)]
  change (∏ j, H (.ofAdd (coordChar b j)) ^ duality n u (R.generator (e j))) = _
  simp only [he, ← char_product, sum_coordChar]

/-! ### Continuous sections of the affine charts -/

private abbrev incRay (σ : Cone n) : InRay R σ ↪ Fin R.count := Function.Embedding.subtype _

private lemma insert_eq {I J M : Type*} [One M] (e : I ↪ J) (a : I → M) (i : I) :
    insertOn e a (e i) = a i := e.injective.extend_apply a 1 i

private lemma insert_off {σ : Cone n} {M : Type*} [One M] (a : InRay R σ → M)
    {i : Fin R.count} (hi : ¬rayInCone R σ i) : insertOn (incRay R σ) a i = 1 :=
  Function.extend_apply' (f := (incRay R σ : InRay R σ → Fin R.count)) a
    (fun _ => (1 : M)) i (by rintro ⟨j, rfl⟩; exact hi j.property)

private def assemblePoint (σ : F.Face) (t : Fin R.count → ℂˣ) (c : InRay R σ.val → ℂ) :
    CoxOpen R := ⟨fun i => (t i : ℂ) * insertOn (incRay R σ.val) c i,
      σ.val, σ.property, fun i hi => by simp [insert_off R c hi, (t i).ne_zero]⟩

private lemma assemble_mem (σ : F.Face) (t : Fin R.count → ℂˣ) (c : InRay R σ.val → ℂ) :
    OnChart R σ.val (assemblePoint R σ t c) := by
  intro i hi
  change (t i : ℂ) * insertOn (incRay R σ.val) c i ≠ 0
  simp [insert_off R c hi, (t i).ne_zero]

private lemma assemble_eval (σ : F.Face) (t : Fin R.count → ℂˣ) (c : InRay R σ.val → ℂ)
    (u : Lattice n) : coxMonomial R (assemblePoint R σ t c) u =
    (torusChar R t (.ofAdd u) : ℂˣ) * ∏ j : InRay R σ.val, c j ^ pairingForm R j.val u := by
  change (∏ i, ((t i : ℂ) * insertOn (incRay R σ.val) c i) ^ rayPairing R u i) = _
  simp only [← pairingForm_eq, mul_zpow, Finset.prod_mul_distrib]
  rw [prod_insert (incRay R σ.val) c (fun i x => x ^ pairingForm R i u) (by simp)]
  simp [torusChar, Units.coe_prod, Units.val_zpow_eq_zpow_val]

private def unitPart {σ : F.Face} (z : CoxOpen R) (hz : OnChart R σ.val z) : Fin R.count → ℂˣ :=
  fun i => if h : rayInCone R σ.val i then 1 else Units.mk0 (z.val i) (hz i h)

private lemma assemble_original {σ : F.Face} (z : CoxOpen R) (hz : OnChart R σ.val z) :
    assemblePoint R σ (unitPart R z hz) (fun j => z.val j.val) = z := by
  apply Subtype.ext
  funext i
  by_cases hi : rayInCone R σ.val i
  · have h := insert_eq (incRay R σ.val) (fun j => z.val j.val) ⟨i, hi⟩
    change insertOn _ _ i = z.val i at h
    simp [assemblePoint, unitPart, hi, h]
  · simp [assemblePoint, unitPart, hi, insert_off R _ hi]

private lemma monomial_split {σ : F.Face} (z : CoxOpen R) (hz : OnChart R σ.val z) (u : Lattice n) :
    coxMonomial R z u = (torusChar R (unitPart R z hz) (.ofAdd u) : ℂˣ) *
      ∏ j : InRay R σ.val, z.val j.val ^ pairingForm R j.val u :=
  (congrArg (fun z => coxMonomial R z u) (assemble_original R z hz)).symm.trans (assemble_eval ..)

private def residualChar (sm : SmoothComplete R) {σ : F.Face} (D : LocalFrame R σ)
    (p : space (affineChart ℂ σ.val)) : Multiplicative (Lattice n) →* ℂˣ :=
  ((pointChar p).comp (residual R sm D).toMultiplicative).toHomUnits

private def localLift (sm : SmoothComplete R) {σ : F.Face} (D : LocalFrame R σ) (b : BasisN n)
    (e : Fin n ↪ Fin R.count) (p : space (affineChart ℂ σ.val)) : CoxOpen R :=
  assemblePoint R σ (basisLift R b e (residualChar R sm D p))
    (fun i => pointChar p (.ofAdd (D.d i)))

private lemma lift_mem (sm : SmoothComplete R) {σ : F.Face} (D : LocalFrame R σ) (b : BasisN n)
    (e : Fin n ↪ Fin R.count) (p : space (affineChart ℂ σ.val)) :
    OnChart R σ.val (localLift R sm D b e p) := assemble_mem R σ _ _

private lemma localLift_chartPoint (sm : SmoothComplete R) {σ : F.Face} (D : LocalFrame R σ)
    (b : BasisN n) (e : Fin n ↪ Fin R.count) (he : ∀ j, R.generator (e j) = b j)
    (p : space (affineChart ℂ σ.val)) : chartPoint R (localLift R sm D b e p)
      (lift_mem R sm D b e p) = p := by
  apply char_ext
  intro u
  rw [pointChar_val, characterValue_chartPoint, localLift, assemble_eval,
    torusChar_basisLift R b e he]
  have hv := congrArg (fun v => pointChar p (.ofAdd v)) (decompose_char R sm D u)
  simp only [ofAdd_add, map_mul, ofAdd_sum, map_prod, ofAdd_nsmul, map_pow] at hv
  change pointChar p (.ofAdd (residual R sm D u.val)) * _ = _
  convert hv using 2
  apply Finset.prod_congr rfl
  intro i _
  have hi : 0 ≤ pairingForm R i.val u.val := by
    rw [pairingForm_eq]; exact (dual_mem_iff R sm σ _).mp u.property i
  rw [← zpow_natCast, Int.toNat_of_nonneg hi]

private lemma continuous_localLift (sm : SmoothComplete R) {σ : F.Face} (D : LocalFrame R σ)
    (b : BasisN n) (e : Fin n ↪ Fin R.count) : Continuous (localLift R sm D b e) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous fun p : space (affineChart ℂ σ.val) =>
    (insertOn e (fun j => residualChar R sm D p (.ofAdd (coordChar b j))) i : ℂˣ) *
      insertOn (incRay R σ.val) (fun j => pointChar p (.ofAdd (D.d j))) i
  apply Continuous.mul
  · by_cases h : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := h
      simp only [insert_eq]
      exact continuous_characterValue (residual R sm D (coordChar b j))
    · simp only [insertOn, Function.extend_apply' _ _ _ h, Pi.one_apply, Units.val_one]
      exact continuous_const
  · by_cases hi : rayInCone R σ.val i
    · change Continuous fun p : space (affineChart ℂ σ.val) =>
        insertOn (incRay R σ.val) (fun j => pointChar p (.ofAdd (D.d j))) (incRay R σ.val ⟨i, hi⟩)
      simp only [insert_eq]
      exact continuous_characterValue _
    · simp only [insert_off R _ hi]; exact continuous_const

/-! ### The fibres of chart evaluation are gauge orbits -/

private lemma torusChar_ratio (t w : Fin R.count → ℂˣ) (u : Lattice n) :
    torusChar R (t / w) (.ofAdd u) = torusChar R t (.ofAdd u) / torusChar R w (.ofAdd u) := by
  simp [torusChar, Pi.div_apply, div_zpow, Finset.prod_div_distrib]

private lemma torusChar_mul (t w : Fin R.count → ℂˣ) (u : Lattice n) :
    torusChar R (t * w) (.ofAdd u) = torusChar R t (.ofAdd u) * torusChar R w (.ofAdd u) := by
  simp [torusChar, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

private lemma kernel_of_char (g : Fin R.count → ℂˣ)
    (h : ∀ u : Lattice n, torusChar R g (.ofAdd u) = 1) :
    g ∈ CoxGroup R := by
  apply funext
  intro j
  have hj := h (Pi.single j 1)
  simpa [torusChar, pairingForm_eq, rayPairing, Pi.single_apply, ite_mul, characterHom] using hj

private lemma residual_coords {σ : F.Face} (D : LocalFrame R σ) (z : CoxOpen R)
    (hz : OnChart R σ.val z) (u : Lattice n) :
    coxMonomial R z (residualLinear R D u) =
      (torusChar R (unitPart R z hz) (.ofAdd (residualLinear R D u)) : ℂˣ) := by
  rw [monomial_split R z hz]
  simp [residual_pair]

private lemma ray_coord {σ : F.Face} (D : LocalFrame R σ) (z : CoxOpen R)
    (hz : OnChart R σ.val z) (i : InRay R σ.val) :
    coxMonomial R z (D.d i).val =
      (torusChar R (unitPart R z hz) (.ofAdd (D.d i).val) : ℂˣ) * z.val i.val := by
  calc
    _ = (torusChar R (unitPart R z hz) (.ofAdd (D.d i).val) : ℂˣ) *
        ∏ j : InRay R σ.val, z.val j.val ^ pairingForm R j.val (D.d i).val :=
      monomial_split R z hz _
    _ = _ := by
      congr 1
      rw [Fintype.prod_eq_single i]
      · simp [D.delta]
      · intro j hj; simp [D.delta, Ne.symm hj]

private lemma fiber_orbit (sm : SmoothComplete R) {σ : F.Face} (D : LocalFrame R σ)
    (z w : CoxOpen R) (hz : OnChart R σ.val z) (hw : OnChart R σ.val w)
    (hp : chartPoint R z hz = chartPoint R w hw) :
    (Quotient.mk'' z : CoxQuotient R) = Quotient.mk'' w := by
  classical
  have hm (u : dualSemigroup σ.val) : coxMonomial R z u.val = coxMonomial R w u.val := by
    rw [← characterValue_chartPoint R z hz u, ← characterValue_chartPoint R w hw u, hp]
  let t := unitPart R z hz
  let t' := unitPart R w hw
  let H := torusChar R t / torusChar R t'
  have hres (u : Lattice n) : H (.ofAdd (residualLinear R D u)) = 1 := by
    apply div_eq_one.mpr
    apply Units.ext
    exact (residual_coords R D z hz u).symm.trans
      ((hm (residual R sm D u)).trans (residual_coords R D w hw u))
  let c (i : InRay R σ.val) := H (.ofAdd (D.d i).val)
  have balance (u : Lattice n) : H (.ofAdd u) =
      ∏ i : InRay R σ.val, c i ^ pairingForm R i.val u := by
    have hu : residualLinear R D u +
        ∑ i : InRay R σ.val, pairingForm R i.val u • (D.d i).val = u := by
      rw [residual_eq, sub_add_cancel]
    calc
      _ = H (.ofAdd (residualLinear R D u +
          ∑ i : InRay R σ.val, pairingForm R i.val u • (D.d i).val)) :=
        congrArg (fun x => H (.ofAdd x)) hu.symm
      _ = _ := by rw [ofAdd_add, map_mul, hres, one_mul, char_product]
  let g := (t' / t) * insertOn (incRay R σ.val) c
  have hg : g ∈ CoxGroup R := by
    apply kernel_of_char
    intro u
    change torusChar R ((t' / t) * insertOn (incRay R σ.val) c) (.ofAdd u) = 1
    rw [torusChar_mul, torusChar_ratio]
    change _ * (∏ i, insertOn (incRay R σ.val) c i ^ pairingForm R i u) = 1
    rw [prod_insert (incRay R σ.val) c (fun i x => x ^ pairingForm R i u) (by simp)]
    change _ * (∏ i : InRay R σ.val, c i ^ pairingForm R i.val u) = 1
    rw [← balance u]
    change (torusChar R t' (.ofAdd u) / torusChar R t (.ofAdd u)) *
      (torusChar R t (.ofAdd u) / torusChar R t' (.ofAdd u)) = 1
    simp [div_eq_mul_inv, mul_assoc]
  suffices h : (⟨g, hg⟩ : CoxGroup R) • z = w from
    (Quotient.sound (s := MulAction.orbitRel (CoxGroup R) (CoxOpen R))
      ⟨(⟨g, hg⟩ : CoxGroup R), h⟩).symm
  apply Subtype.ext
  funext i
  change (g i : ℂ) * z.val i = w.val i
  by_cases hi : rayInCone R σ.val i
  · let j : InRay R σ.val := ⟨i, hi⟩
    have hc := (ray_coord R D z hz j).symm.trans ((hm (D.d j)).trans (ray_coord R D w hw j))
    have hg' : g i = c j := by
      change (t' i / t i) * insertOn (incRay R σ.val) c (incRay R σ.val j) = c j
      rw [insert_eq]
      simp [t', t, unitPart, hi]
    rw [hg']
    change ((torusChar R t _ / torusChar R t' _ : ℂˣ) : ℂ) * z.val i = w.val i
    rw [Units.val_div_eq_div_val, div_mul_eq_mul_div, div_eq_iff (Units.ne_zero _)]
    exact hc.trans (mul_comm _ _)
  · have hg' : g i = Units.mk0 (w.val i) (hw _ hi) / Units.mk0 (z.val i) (hz _ hi) := by
      simp [g, t, t', unitPart, hi, insert_off R c hi]
    rw [hg', Units.val_div_eq_div_val]
    exact div_mul_cancel₀ _ (hz _ hi)

/-! ### Compatibility on overlaps -/

private abbrev basePoint := Over.mk (𝟙 (Spec (.of ℂ)))
private def asArrow {X : SchemeOver ℂ} (p : space X) : basePoint ⟶ X := Over.homMk p.hom p.hom_comp
private def ofArrow {X : SchemeOver ℂ} (p : basePoint ⟶ X) : space X := ⟨p.left, p.w⟩

private lemma in_intersection (T : Realization ℂ F) (σ τ : F.Face)
    (p : space (affineChart ℂ σ.val)) (q : space (affineChart ℂ τ.val))
    (h : spaceMap (T.chartMap σ) p = spaceMap (T.chartMap τ) q) :
    ∃ r : space (affineChart ℂ (F.intersection σ τ).val),
      spaceMap (faceMap ℂ (F.intersection_face _ σ.2 _ τ.2)) r = p ∧
      spaceMap (faceMap ℂ (show (σ.val ⊓ τ.val).IsFaceOf τ.val by
        simpa [inf_comm] using F.intersection_face _ τ.2 _ σ.2)) r = q := by
  let H := T.overlaps σ τ
  have hc : asArrow p ≫ T.chartMap σ = asArrow q ≫ T.chartMap τ :=
    Over.OverMorphism.ext (congrArg ComplexPoints.hom h)
  let s := H.lift (asArrow p) (asArrow q) hc
  refine ⟨ofArrow s, ComplexPoints.ext ?_, ComplexPoints.ext ?_⟩
  · exact congrArg Over.Hom.left (H.lift_fst (asArrow p) (asArrow q) hc)
  · exact congrArg Over.Hom.left (H.lift_snd (asArrow p) (asArrow q) hc)

private lemma exists_chart_rep (T : Realization ℂ F) (x : space T.scheme) :
    ∃ (σ : F.Face) (p : space (affineChart ℂ σ.val)), spaceMap (T.chartMap σ) p = x := by
  obtain ⟨σ, hσ⟩ := T.cover x.schemePoint
  have hx := (x.schemePoint_mem_iff (T.chartMap σ).left.opensRange).mp hσ
  exact ⟨σ, openLift (T.chartMap σ) ⟨x, hx⟩, spaceMap_openLift _ _⟩

private def orbitSection (sm : SmoothComplete R) (b : BasisN n) (e : Fin n ↪ Fin R.count)
    (σ : F.Face) (p : space (affineChart ℂ σ.val)) : CoxQuotient R :=
  Quotient.mk'' (localLift R sm (frameOf R sm σ) b e p)

private lemma section_eq (sm : SmoothComplete R) (b : BasisN n) (e : Fin n ↪ Fin R.count)
    (he : ∀ j, R.generator (e j) = b j) (σ : F.Face) (z : CoxOpen R) (hz : OnChart R σ.val z) :
    orbitSection R sm b e σ (chartPoint R z hz) = Quotient.mk'' z :=
  fiber_orbit R sm (frameOf R sm σ) _ _ (lift_mem R sm _ b e _) hz
    (localLift_chartPoint R sm _ b e he _)

private lemma section_face (sm : SmoothComplete R) (b : BasisN n) (e : Fin n ↪ Fin R.count)
    (he : ∀ j, R.generator (e j) = b j) (τ σ : F.Face) (h : τ.val.IsFaceOf σ.val)
    (p : space (affineChart ℂ τ.val)) :
    orbitSection R sm b e σ (spaceMap (faceMap ℂ h) p) = orbitSection R sm b e τ p := by
  let D := frameOf R sm τ
  let z := localLift R sm D b e p
  have ht : OnChart R τ.val z := lift_mem R sm D b e _
  have hs : OnChart R σ.val z := fun i hi => ht i (fun hτ => hi (hτ.trans h.le))
  have heq : spaceMap (faceMap ℂ h) p = chartPoint R z hs := by
    rw [← localLift_chartPoint R sm D b e he p]; exact chartPoint_face R h z ht hs
  rw [heq]
  exact section_eq R sm b e he σ z hs

private lemma section_agree (T : Realization ℂ F) (sm : SmoothComplete R) (b : BasisN n)
    (e : Fin n ↪ Fin R.count) (he : ∀ j, R.generator (e j) = b j) (σ τ : F.Face)
    (p : space (affineChart ℂ σ.val)) (q : space (affineChart ℂ τ.val))
    (h : spaceMap (T.chartMap σ) p = spaceMap (T.chartMap τ) q) :
    orbitSection R sm b e σ p = orbitSection R sm b e τ q := by
  obtain ⟨r, hs, ht⟩ := in_intersection T σ τ p q h
  rw [← hs, ← ht]
  exact (section_face R sm b e he (F.intersection σ τ) σ _ r).trans
    (section_face R sm b e he (F.intersection σ τ) τ _ r).symm

end MathlibExt.AlgebraicGeometry.ToricCoxCoordinates

namespace WantedExt.AlgebraicGeometry.ToricCoxUniformizationWanted

open MathlibExt.AlgebraicGeometry.FiniteToricCoordinates
open MathlibExt.AlgebraicGeometry.CoxGradedSheaves
open MathlibExt.AlgebraicGeometry.ToricCoxCoordinates
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open CategoryTheory _root_.AlgebraicGeometry
open scoped Topology

/-- **Cox's quotient construction of a smooth complete toric variety.** Cox, Theorem 2.1: let $F$
be a finite fan in $\mathbb{R}^n$, smooth (every cone is spanned by the primitive generators of its
rays, and these are part of a basis of $\mathbb{Z}^n$) and complete, with rays
$\rho_1, \dots, \rho_r$ and primitive generators $v_1, \dots, v_r$ (`Rays F`), and let $X$ be a
complex realization of $F$ by affine charts
$U_\sigma = \operatorname{Spec} \mathbb{C}[\sigma^\vee \cap \mathbb{Z}^n]$. Let
$G \subseteq (\mathbb{C}^\times)^r$ be the kernel of
$g \mapsto (\prod_i g_i^{(v_i)_j})_{1 \le j \le n}$, acting by coordinate scaling on the set of
$z \in \mathbb{C}^r$ for which some cone contains every ray $\rho_i$ with $z_i = 0$. Then there is
a homeomorphism from the orbit space of this action to $X(\mathbb{C})$ that, for every cone
$\sigma$ and every such $z$ with $z_i \ne 0$ whenever $\rho_i \not\subseteq \sigma$, sends the orbit
of $z$ to a point of $U_\sigma(\mathbb{C})$ at which every character
$u \in \sigma^\vee \cap \mathbb{Z}^n$ takes the value $\prod_i z_i^{\langle u, v_i \rangle}$. -/
def coxUniformization {n : ℕ} {F : FiniteFan n} (R : Rays F)
    (_smoothComplete : SmoothComplete R) (T : Realization ℂ F) : CoxUniformization R T := by
  classical
  let b := (exists_rayBasis R _smoothComplete).choose
  let e := (exists_rayBasis R _smoothComplete).choose_spec.choose
  have he : ∀ j, R.generator (e j) = b j :=
    (exists_rayBasis R _smoothComplete).choose_spec.choose_spec
  let σ (x : space T.scheme) := (exists_chart_rep T x).choose
  let p (x : space T.scheme) : space (affineChart ℂ (σ x).val) :=
    (exists_chart_rep T x).choose_spec.choose
  have hp (x) : spaceMap (T.chartMap (σ x)) (p x) = x :=
    (exists_chart_rep T x).choose_spec.choose_spec
  let inv (x : space T.scheme) := orbitSection R _smoothComplete b e (σ x) (p x)
  have hx (τ : F.Face) (q : space (affineChart ℂ τ.val)) :
      inv (spaceMap (T.chartMap τ) q) = orbitSection R _smoothComplete b e τ q :=
    section_agree R T _smoothComplete b e he _ _ _ _ (hp _)
  refine ⟨⟨⟨orbitPoint R T, inv, ?_, ?_⟩, continuous_orbitPoint R T, ?_⟩,
    orbitPoint_normalization R T⟩
  · intro z
    induction z using Quotient.inductionOn' with
    | _ z =>
      obtain ⟨τ, hτ⟩ := exists_chart R z
      change inv (coxPoint R T z) = _
      rw [coxPoint_eq R T z τ hτ]
      exact (hx τ _).trans (section_eq R _smoothComplete b e he τ z hτ)
  · intro x
    let τ := σ x
    let D := frameOf R _smoothComplete τ
    let z := localLift R _smoothComplete D b e (p x)
    have ht : OnChart R τ.val z := lift_mem R _smoothComplete D b e _
    change coxPoint R T z = x
    rw [coxPoint_eq R T z τ ht]
    exact (congrArg (spaceMap (T.chartMap τ))
      (localLift_chartPoint R _smoothComplete D b e he (p x))).trans (hp x)
  · apply continuous_iff_continuousAt.mpr
    intro x
    let τ := σ x
    let f := T.chartMap τ
    let U := {y : space T.scheme | y.Mem f.left.opensRange}
    have hu : IsOpen U := ComplexPoints.isOpen_setOf_mem _
    have hxu : x ∈ U := by
      rw [← hp x]
      exact (ComplexPoints.map_mem_iff f.left f.w (p x) _).mpr (by
        rw [f.left.preimage_opensRange]
        exact (p x).mem_top)
    have hc : Continuous (fun y : U => inv y.val) := by
      have hl : Continuous (orbitSection R _smoothComplete b e τ) :=
        continuous_quotient_mk'.comp
          (continuous_localLift R _smoothComplete (frameOf R _smoothComplete τ) b e)
      apply (hl.comp (continuous_openLift f)).congr
      intro y
      exact ((congrArg inv (spaceMap_openLift f y)).symm.trans (hx τ (openLift f y))).symm
    exact ((continuousOn_iff_continuous_domRestrict.mpr hc) x hxu).continuousAt (hu.mem_nhds hxu)

end WantedExt.AlgebraicGeometry.ToricCoxUniformizationWanted
