/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibExt.AlgebraicGeometry.AnalyticRealization
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import MathlibExt.Analysis.Calculus.MvPolynomial

/-!
# Holomorphic charts for smooth complex schemes

For a scheme over `ℂ` smooth of fixed relative dimension `d`, the complex points form a
`d`-dimensional complex manifold in their fixed topology. The map from regular to holomorphic
functions sends each section to its pointwise evaluation. The construction is local on affine
opens, so the proper case uses only smoothness.

## References

* [The mathlib Community, *Mathlib* (v4.36.0, `Algebra.SubmersivePresentation` and
  `ImplicitFunctionData.contDiffAt_implicitFunction`)][mathlib4v436].
-/

open _root_.AlgebraicGeometry CategoryTheory Opposite Filter Topology
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open scoped ContDiff Manifold
noncomputable section
namespace WantedExt.AlgebraicGeometry.AffineAnalyticCartanBWanted
variable {X : ComplexScheme} {U V : X.left.Opens}

/-! ### Local fractions in the complex-point topology -/

private theorem memBasic {p : ComplexPoints X.hom} (hp : p.Mem U) {f : Γ(X.left, U)} :
    p.Mem (X.left.basicOpen f) ↔ ComplexPoints.eval f p hp ≠ 0 := by
  let a := p.hom.appLE U ⊤ hp.ge f
  have h : (Spec (.of ℂ)).basicOpen a = p.hom ⁻¹ᵁ X.left.basicOpen f := by
    simpa [a] using Scheme.basicOpen_appLE p.hom ⊤ U hp.ge f
  change p.hom ⁻¹ᵁ X.left.basicOpen f = ⊤ ↔ (Scheme.ΓSpecIso (.of ℂ)).hom a ≠ 0
  rw [← h]
  by_cases hz : a = 0
  · simp [hz]
  · have hu : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).hom a) := isUnit_iff_ne_zero.mpr fun e =>
      hz ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).hom).1
        (e.trans (map_zero _).symm))
    have ha : IsUnit a := by
      simpa using hu.map (Scheme.ΓSpecIso (.of ℂ)).inv.hom
    simp [(Spec (.of ℂ)).basicOpen_of_isUnit ha, hu.ne_zero]

private theorem localFraction (hU : IsAffineOpen U) (g : Γ(X.left, V))
    (p : ComplexPoints X.hom) (hpU : p.Mem U) (hpV : p.Mem V) :
    ∃ (b a : Γ(X.left, U)) (k : ℕ) (hV : X.left.basicOpen b ≤ V),
      p.Mem (X.left.basicOpen b) ∧ ∀ (q : ComplexPoints X.hom) (hq : q.Mem (X.left.basicOpen b)),
        ComplexPoints.eval g q (hq.mono hV) =
          ComplexPoints.eval a q (hq.mono (X.left.basicOpen_le b)) /
          ComplexPoints.eval b q (hq.mono (X.left.basicOpen_le b)) ^ k := by
  obtain ⟨b, hbV, hbp⟩ := hU.exists_basicOpen_le
    ⟨p.schemePoint, (p.schemePoint_mem_iff V).mpr hpV⟩ ((p.schemePoint_mem_iff U).mpr hpU)
  let locInst : IsLocalization.Away b Γ(X.left, X.left.basicOpen b) := hU.isLocalization_basicOpen b
  let gb := X.left.presheaf.map (homOfLE hbV).op g
  obtain ⟨k, a, he⟩ := IsLocalization.Away.surj b gb
  refine ⟨b, a, k, hbV, (p.schemePoint_mem_iff _).mp hbp, fun q hq => ?_⟩
  apply (eq_div_iff (pow_ne_zero _ ((memBasic (hq.mono (X.left.basicOpen_le b))).mp hq))).mpr
  have hr := congrArg (ComplexPoints.evalHom q hq) he
  change ComplexPoints.eval (gb * _ ^ k) q hq = ComplexPoints.eval _ q hq at hr
  simp only [ComplexPoints.eval_mul, ComplexPoints.eval_pow] at hr
  change ComplexPoints.eval (X.left.presheaf.map _ g) q hq *
      ComplexPoints.eval (X.left.presheaf.map (homOfLE (X.left.basicOpen_le b)).op b) q hq ^ k =
      ComplexPoints.eval (X.left.presheaf.map (homOfLE (X.left.basicOpen_le b)).op a) q hq at hr
  simpa only [ComplexPoints.eval_map] using hr

/-- A map to `U(ℂ)`, `U` affine, is continuous if its composites with the functions on `U` are. -/
public theorem continuousOfEval {T : Type*} [TopologicalSpace T] (hU : IsAffineOpen U)
    (f : T → ComplexPoints X.hom) (hfU : ∀ t, (f t).Mem U)
    (hc : ∀ a : Γ(X.left, U), Continuous fun t => ComplexPoints.eval a (f t) (hfU t)) :
    Continuous f := by
  apply ComplexPoints.continuous_iff.mpr
  intro V g W hW
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨ht, hw⟩
  obtain ⟨b, a, k, hbV, htb, hval⟩ := localFraction hU g (f t) (hfU t) ht
  have hne := (memBasic (hfU t)).mp htb
  have hnb : ∀ᶠ z in 𝓝 t, ComplexPoints.eval b (f z) (hfU z) ≠ 0 :=
    (hc b).continuousAt.eventually_ne hne
  have hquot := (hc a).continuousAt.div ((hc b).continuousAt.pow k) (pow_ne_zero _ hne)
  rw [hval (f t) htb] at hw
  filter_upwards [hnb, hquot (hW.mem_nhds hw)] with z hzb hzW
  have hz := (memBasic (hfU z)).mpr hzb
  exact ⟨hz.mono hbV, (hval (f z) hz).symm ▸ hzW⟩

/-! ### Characters of affine open coordinate rings -/

private abbrev scal (X : ComplexScheme) (U : X.left.Opens) : Algebra ℂ Γ(X.left, U) :=
  (ComplexPoints.constHom (y := X.hom) U).toAlgebra

private theorem recoverPoint (hU : IsAffineOpen U) (p : ComplexPoints X.hom) (hp : p.Mem U) :
    Spec.map (CommRingCat.ofHom (p.evalHom hp)) ≫ hU.fromSpec = p.hom := by
  change Spec.map (p.hom.appLE U ⊤ hp.ge ≫ (Scheme.ΓSpecIso _).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec p.hom hU (isAffineOpen_top _) hp.ge,
    IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

/-- The complex point of an affine open defined by a `ℂ`-linear character of its functions. -/
public def ofCharacter (hU : IsAffineOpen U) (c : Γ(X.left, U) →+* ℂ)
    (hc : ∀ r, c (ComplexPoints.constHom (y := X.hom) U r) = r) : ComplexPoints X.hom := by
  refine ⟨Spec.map (CommRingCat.ofHom c) ≫ hU.fromSpec, ?_⟩
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec X.hom
    (isAffineOpen_top _) hU (show U ≤ X.hom ⁻¹ᵁ ⊤ by simp), IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
  rw [← Spec.map_id]; congr 1
  exact ConcreteCategory.hom_ext _ _ hc

/-- The complex point defined by a character of the functions on an affine open lies in it. -/
public theorem ofCharacter_mem (hU : IsAffineOpen U) (c : Γ(X.left, U) →+* ℂ) (hc) :
    (ofCharacter hU c hc).Mem U := by
  change (Spec.map (CommRingCat.ofHom c) ≫ hU.fromSpec) ⁻¹ᵁ U = ⊤
  rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self, Scheme.Hom.preimage_top]

/-- The value of `g` at the complex point defined by a character `c` is `c g`. -/
public theorem ofCharacter_eval (hU : IsAffineOpen U) (c : Γ(X.left, U) →+* ℂ) (hc)
    (g : Γ(X.left, U)) :
    ComplexPoints.eval g (ofCharacter hU c hc) (ofCharacter_mem hU c hc) = c g := by
  have h := recoverPoint hU (ofCharacter hU c hc) (ofCharacter_mem hU c hc)
  change _ = Spec.map (CommRingCat.ofHom c) ≫ hU.fromSpec at h
  rw [cancel_mono, Spec.map_inj] at h
  exact congr($(h) g)

private theorem affineAt (p : ComplexPoints X.hom) (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    ∃ (U : X.left.Opens), IsAffineOpen U ∧ p.Mem U ∧
      (ComplexPoints.constHom (y := X.hom) U).IsStandardSmoothOfRelativeDimension d := by
  obtain ⟨B, _, U, hU, hx, e, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d)
      (f := X.hom) p.schemePoint
  have hB : B = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    let sub : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    exact Subsingleton.elim (X.hom p.schemePoint) z ▸ e hx
  subst B
  exact ⟨U, hU, (p.schemePoint_mem_iff _).mp hx,
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
      (Scheme.ΓSpecIso (.of ℂ)).symm.commRingCatIsoToRingEquiv h⟩

/-! ### Polynomial coordinates on the complex points -/

section Presentation
variable {ι σ : Type} {S : Type} [CommRing S] [Algebra ℂ S]
open MvPolynomial
private def equations (P : Algebra.Presentation ℂ S ι σ) (z : ι → ℂ) (j : σ) :=
  aeval z (P.relation j)

private def character (P : Algebra.Presentation ℂ S ι σ) (z : ι → ℂ) (hz : equations P z = 0) :
    S →ₐ[ℂ] ℂ := by
  refine (Ideal.Quotient.liftₐ P.ker (aeval z) ?_).comp
    ((P.quotientEquiv.restrictScalars ℂ).symm.toAlgHom)
  intro f hf
  have hker : P.ker ≤ RingHom.ker (aeval z : MvPolynomial ι ℂ →ₐ[ℂ] ℂ).toRingHom := by
    rw [← P.span_range_relation_eq_ker, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact congrFun hz j
  exact hker hf

private theorem character_repr (P : Algebra.Presentation ℂ S ι σ) (z : ι → ℂ) (hz) (a : S) :
    character P z hz a = aeval z (P.σ a) := rfl

private theorem character_val (P : Algebra.Presentation ℂ S ι σ) (z : ι → ℂ) (hz) (i : ι) :
    character P z hz (P.val i) = z i := by
  have h : (P.quotientEquiv.restrictScalars ℂ).symm (P.val i) =
      Ideal.Quotient.mk P.ker (X i) := by
    apply (P.quotientEquiv.restrictScalars ℂ).injective
    simp [Algebra.Generators.algebraMap_apply]
  unfold character
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h]
  exact aeval_X _ _

private theorem equations_character (P : Algebra.Presentation ℂ S ι σ) (c : S →ₐ[ℂ] ℂ) :
    equations P (c ∘ P.val) = 0 := by
  funext j
  change aeval (fun i => c (P.val i)) (P.relation j) = 0
  rw [← comp_aeval_apply, P.aeval_val_relation, map_zero]

end Presentation

private local instance sectionAlgebra (X : ComplexScheme) (U : X.left.Opens) :
    Algebra ℂ Γ(X.left, U) := scal X U
private abbrev OpenPts (X : ComplexScheme) (U : X.left.Opens) :=
  {p : ComplexPoints X.hom // p.Mem U}
private def ev (p : OpenPts X U) : Γ(X.left, U) →ₐ[ℂ] ℂ :=
  ⟨p.1.evalHom p.2, fun r => ComplexPoints.eval_constHom r p.1 p.2⟩

section AffineModel
open MvPolynomial
variable {ι σ : Type} (hU : IsAffineOpen U) (P : Algebra.Presentation ℂ Γ(X.left, U) ι σ)
private abbrev Fiber := equations P ⁻¹' {0}

private def modelPoint (z : Fiber P) : OpenPts X U :=
  let c := character P z.1 z.2
  let hc := fun r => c.commutes r
  ⟨ofCharacter hU c hc, ofCharacter_mem hU c hc⟩

private theorem modelPoint_eval (z : Fiber P) (a : Γ(X.left, U)) :
    ev (modelPoint hU P z) a = aeval z.1 (P.σ a) :=
  ofCharacter_eval hU (character P z.1 z.2) (fun r => (character P z.1 z.2).commutes r) a

private def affineModel [Fintype ι] : OpenPts X U ≃ₜ Fiber P where
  toFun p := ⟨ev p ∘ P.val, equations_character _ _⟩
  invFun := modelPoint hU P
  left_inv p := by
    apply Subtype.ext
    apply ComplexPoints.ext
    rw [← recoverPoint hU p.1 p.2]
    change Spec.map (CommRingCat.ofHom _) ≫ _ = _
    congr 2
    ext a
    change character P (ev p ∘ P.val) (equations_character P (ev p)) a = ev p a
    rw [character_repr]
    change aeval (fun i => ev p (P.val i)) _ = _
    rw [← comp_aeval_apply, P.aeval_val_σ]
  right_inv z := by
    apply Subtype.ext
    funext i
    change ev (modelPoint hU P z) (P.val i) = z.1 i
    rw [modelPoint_eval]
    exact character_val P z.1 z.2 i
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ComplexPoints.continuous_eval U (P.val i)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuousOfEval hU _ (fun z => (modelPoint hU P z).2) ?_) _
    intro a
    change Continuous fun z => ev (modelPoint hU P z) a
    simp_rw [modelPoint_eval]
    exact (continuousOn_univ.mp (AnalyticOnNhd.eval_mvPolynomial (P.σ a)).continuousOn).comp
      continuous_subtype_val
end AffineModel

/-! ### The algebraic Jacobian minor and the complex derivative -/

section Jacobian
open MvPolynomial
variable {ι σ : Type} [Finite ι]

variable {S : Type} [CommRing S] [Algebra ℂ S] [Finite σ]
private theorem derivative_surjective (P : Algebra.SubmersivePresentation ℂ S ι σ) (c : S →ₐ[ℂ] ℂ) :
    Function.Surjective (fderiv ℂ (equations P.toPresentation) (c ∘ P.val)) := by
  classical
  let fs := Fintype.ofFinite σ
  let fi := Fintype.ofFinite ι
  let z := c ∘ P.val
  let A := ((aeval z : MvPolynomial ι ℂ →ₐ[ℂ] ℂ).toRingHom.mapMatrix P.jacobiMatrix).transpose
  have hu : IsUnit A.det := by
    rw [Matrix.det_transpose, ← RingHom.map_det]
    have h := P.jacobian_isUnit.map c
    rw [P.jacobian_eq_jacobiMatrix_det] at h
    rw [P.algebraMap_apply, comp_aeval_apply] at h
    exact h
  let L := fderiv ℂ (equations P.toPresentation) z
  have col (i j : σ) : L (Pi.single (P.map i) 1) j = A j i := by
    have hd (k : σ) : DifferentiableAt ℂ (fun x => aeval x (P.relation k)) z :=
      (AnalyticOnNhd.eval_mvPolynomial (P.relation k) z trivial).differentiableAt
    change (fderiv ℂ (fun x k => aeval x (P.relation k)) z (Pi.single (P.map i) 1)) j = _
    rw [fderiv_pi hd]
    change fderiv ℂ (fun x => eval x (P.relation j)) z _ = eval z (P.jacobiMatrix i j)
    rw [(MvPolynomial.hasFDerivAt_eval _ _).fderiv, P.jacobiMatrix_apply]
    simp [Pi.single_apply, apply_ite]
  intro v
  obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr hu) v
  refine ⟨∑ i, w i • Pi.single (P.map i) (1 : ℂ), ?_⟩
  change L _ = v
  rw [← hw, map_sum]
  ext j
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Jacobian

/-! ### Slicing the implicit-function chart -/

section Slice
open Set
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup H] [NormedSpace ℂ H]

omit [NormedSpace ℂ F] in
private theorem sliceChart [CompleteSpace E] {f : E → F} (g : E →L[ℂ] H)
    (e : OpenPartialHomeomorph E (F × H))
    (he : ∀ x, e x = (f x, g x)) (a : f ⁻¹' {0}) (ha : a.1 ∈ e.source)
    (hi : AnalyticAt ℂ (fun t => e.symm (0, t)) (g a)) :
    ∃ c : OpenPartialHomeomorph (f ⁻¹' {0}) H, a ∈ c.source ∧
      (∀ x, c x = g x) ∧ ∀ y ∈ c.target, AnalyticAt ℂ (fun t => (c.symm t : E)) y := by
  classical
  let k := fun t : H => e.symm (0, t)
  let W := {t | AnalyticAt ℂ k t}
  have ho : IsOpen W := isOpen_analyticAt ℂ k
  let T := (fun t : H => ((0 : F), t)) ⁻¹' e.target ∩ W
  have hT : IsOpen T := (e.open_target.preimage (continuous_const.prodMk continuous_id)).inter ho
  have hk {t : H} (ht : t ∈ T) : f (k t) = 0 ∧ g (k t) = t := by
    have h := e.right_inv ht.1
    rw [he] at h
    exact Prod.mk.inj h
  let lift (t : H) : f ⁻¹' {0} := if ht : t ∈ T then ⟨k t, (hk ht).1⟩ else a
  have hl {t : H} (ht : t ∈ T) : (lift t : E) = k t := by simp [lift, ht]
  let c : OpenPartialHomeomorph (f ⁻¹' {0}) H := {
    toFun x := g x
    invFun := lift
    source := Subtype.val ⁻¹' e.source ∩ (fun x => g x.val) ⁻¹' W
    target := T
    open_source := (e.open_source.preimage continuous_subtype_val).inter
      (ho.preimage (g.continuous.comp continuous_subtype_val))
    open_target := hT
    map_source' := by
      intro x hx
      refine ⟨?_, hx.2⟩
      have h := e.map_source hx.1
      rwa [he, show f x = 0 from x.2] at h
    map_target' := by
      intro t ht
      refine ⟨?_, ?_⟩
      · change (lift t : E) ∈ e.source
        rw [hl ht]
        exact e.map_target ht.1
      · change g (lift t : E) ∈ W
        rw [hl ht, (hk ht).2]
        exact ht.2
    left_inv' := by
      intro x hx
      have hpx : e x = (0, g x) := by rw [he, show f x = 0 from x.2]
      have ht : g x ∈ T := ⟨show (0, g x) ∈ e.target from hpx ▸ e.map_source hx.1, hx.2⟩
      apply Subtype.ext
      rw [hl ht]
      change e.symm (0, g x) = x
      rw [← hpx, e.left_inv hx.1]
    right_inv' := by intro t ht; rw [hl ht, (hk ht).2]
    continuousOn_toFun := (g.continuous.comp continuous_subtype_val).continuousOn
    continuousOn_invFun := by
      apply IsInducing.subtypeVal.continuousOn_iff.mpr
      have hc : ContinuousOn k T := fun t ht =>
        (show AnalyticAt ℂ k t from ht.2).continuousAt.continuousWithinAt
      exact hc.congr fun t ht => hl ht }
  refine ⟨c, ⟨ha, hi⟩, fun _ => rfl, fun y hy => ?_⟩
  exact (show AnalyticAt ℂ k y from hy.2).congr
    (eventually_of_mem (hT.mem_nhds hy) fun t ht => (hl ht).symm)

private theorem localLevel [CompleteSpace E] [CompleteSpace F] [CompleteSpace H]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ H] {f : E → F} (a : f ⁻¹' {0})
    (ha : AnalyticAt ℂ f a) (hs : Function.Surjective (fderiv ℂ f a))
    (hd : Module.finrank ℂ H + Module.finrank ℂ F = Module.finrank ℂ E) :
    ∃ (c : OpenPartialHomeomorph (f ⁻¹' {0}) H) (g : E →L[ℂ] H), a ∈ c.source ∧
      (∀ x, c x = g x) ∧ ∀ y ∈ c.target, AnalyticAt ℂ (fun t => (c.symm t : E)) y := by
  let D := fderiv ℂ f a
  have hr : D.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have hrk := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
  rw [show D.toLinearMap.range = ⊤ from hr, finrank_top] at hrk
  let e : D.ker ≃L[ℂ] H := ContinuousLinearEquiv.ofFinrankEq (by omega)
  have cp := D.ker_closedComplemented_of_finiteDimensional_range
  let π := cp.choose
  let g := e.toContinuousLinearMap.comp π
  have hg : Function.Surjective g := e.surjective.comp (LinearMap.range_eq_top.mp
    (LinearMap.range_eq_of_proj cp.choose_spec))
  have hker : g.ker = π.ker := by ext x; simp [g, LinearMap.mem_ker]
  let φ : ImplicitFunctionData ℂ E F H := {
    leftFun := f, leftDeriv := D, rightFun := g, rightDeriv := g, pt := a
    hasStrictFDerivAt_leftFun := ha.contDiffAt.hasStrictFDerivAt_fderiv (n := ω) (by simp)
    hasStrictFDerivAt_rightFun := g.hasStrictFDerivAt
    range_leftDeriv := hr, range_rightDeriv := LinearMap.range_eq_top.mpr hg
    isCompl_ker := hker ▸ LinearMap.isCompl_of_proj cp.choose_spec }
  have hc := φ.contDiffAt_implicitFunction (n := ω) ha.contDiffAt g.contDiff.contDiffAt (by simp)
  have hv : f a = 0 := a.2
  have h0 : (0, g a) = φ.prodFun φ.pt := by
    rw [ImplicitFunctionData.prodFun_apply]
    exact Prod.ext hv.symm rfl
  have hi : AnalyticAt ℂ (fun t => φ.toOpenPartialHomeomorph.symm (0, t)) (g a) := by
    have h := (h0 ▸ hc : ContDiffAt ℂ ω φ.implicitFunction.uncurry (0, g a))
    exact (h.comp (g a) (contDiffAt_const.prodMk contDiffAt_id)).analyticAt.congr
      (Eventually.of_forall fun t => φ.implicitFunction_apply)
  obtain ⟨c, hc'⟩ := sliceChart g φ.toOpenPartialHomeomorph
    (fun x => φ.toOpenPartialHomeomorph_apply x)
    a φ.pt_mem_toOpenPartialHomeomorph_source hi
  exact ⟨c, g, hc'⟩

end Slice

/-! ### Changes of coordinates and holomorphic evaluation -/

private def sample (g : Γ(X.left, U)) (p : ComplexPoints X.hom) : ℂ := by
  classical
  exact if h : p.Mem U then ComplexPoints.eval g p h else 0

private theorem sample_eq (g : Γ(X.left, U)) (p : ComplexPoints X.hom) (h : p.Mem U) :
    sample g p = ComplexPoints.eval g p h := by simp [sample, h]

private theorem analyticOfAffine {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (hU : IsAffineOpen U) (f : H → ComplexPoints X.hom) {y : H} (hc : ContinuousAt f y)
    (hy : (f y).Mem U) (h : ∀ a : Γ(X.left, U), AnalyticAt ℂ (sample a ∘ f) y)
    (a : Γ(X.left, V)) (hv : (f y).Mem V) : AnalyticAt ℂ (sample a ∘ f) y := by
  obtain ⟨b, s, k, hV, hby, he⟩ := localFraction hU a (f y) hy hv
  have hn := (memBasic hy).mp hby
  rw [← sample_eq] at hn
  apply ((h s).div ((h b).pow k) (pow_ne_zero _ hn)).congr
  filter_upwards [hc ((ComplexPoints.isOpen_setOf_mem _).mem_nhds hby)] with t ht
  have ht' : (f t).Mem (X.left.basicOpen b) := ht
  dsimp only [Function.comp_apply, Pi.div_apply, Pi.pow_apply]
  rw [sample_eq a _ (ht'.mono hV), sample_eq s _ (ht'.mono (X.left.basicOpen_le _)),
    sample_eq b _ (ht'.mono (X.left.basicOpen_le _))]
  exact (he _ ht').symm

private structure Patch (X : ComplexScheme) (d : ℕ) where
  chart : OpenPartialHomeomorph (ComplexPoints X.hom) (CoordinateSpace d)
  forward (f : CoordinateSpace d → ComplexPoints X.hom) (y : CoordinateSpace d)
    (hc : ContinuousAt f y) (hx : f y ∈ chart.source)
    (h : ∀ (V : X.left.Opens) (a : Γ(X.left, V)), (f y).Mem V → AnalyticAt ℂ (sample a ∘ f) y) :
    AnalyticAt ℂ (chart ∘ f) y
  backward (y : CoordinateSpace d) (hy : y ∈ chart.target) (V : X.left.Opens) (a : Γ(X.left, V))
    (hx : (chart.symm y).Mem V) : AnalyticAt ℂ (sample a ∘ chart.symm) y

private theorem patchOfAffine {d : ℕ} {ι σ : Type}
    [Finite ι] [Finite σ]
    (hU : IsAffineOpen U) (P : Algebra.SubmersivePresentation ℂ Γ(X.left, U) ι σ)
    (hP : P.dimension = d) (p : OpenPts X U) : ∃ C : Patch X d, p.1 ∈ C.chart.source := by
  classical
  let fs := Fintype.ofFinite σ
  let fi := Fintype.ofFinite ι
  let A := affineModel hU P.toPresentation
  let x := A p
  have ha : AnalyticAt ℂ (equations P.toPresentation) x.1 := analyticAt_pi_iff.mpr fun j =>
    AnalyticOnNhd.eval_mvPolynomial (P.relation j) x.1 trivial
  have hd : Module.finrank ℂ (CoordinateSpace d) + Module.finrank ℂ (σ → ℂ) =
      Module.finrank ℂ (ι → ℂ) := by
    have hb := P.card_relations_le_card_vars_of_isFinite
    change Nat.card ι - Nat.card σ = d at hP
    simp only [CoordinateSpace, finrank_euclideanSpace_fin, Module.finrank_pi,
      ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨c, g, hxc, hfor, hinv⟩ := localLevel (H := CoordinateSpace d) x ha
    (derivative_surjective P (ev p)) hd
  let B := A.toOpenPartialHomeomorph.trans c
  let incl := (ComplexPoints.isOpen_setOf_mem (y := X.hom) U).isOpenEmbedding_subtypeVal
  let e := B.lift_openEmbedding incl
  have ef (q : OpenPts X U) : e q.1 = g (fun i => ev q (P.val i)) := by
    rw [show e q.1 = B q from B.lift_openEmbedding_apply incl]
    exact hfor (A q)
  have ei (y : CoordinateSpace d) : e.symm y = (modelPoint hU P.toPresentation (c.symm y)).1 := rfl
  have hsrc {q : ComplexPoints X.hom} (h : q ∈ e.source) : q.Mem U := by
    obtain ⟨q', _, rfl⟩ := h
    exact q'.2
  refine ⟨{ chart := e, forward := ?_, backward := ?_ }, ⟨p, ⟨Set.mem_univ _, hxc⟩, rfl⟩⟩
  · intro f y hc hx h
    have hv := hsrc hx
    have hcoord : AnalyticAt ℂ (fun t i => sample (P.val i) (f t)) y :=
      analyticAt_pi_iff.mpr fun i => h U (P.val i) hv
    apply ((g.analyticAt _).comp hcoord).congr
    filter_upwards [hc ((ComplexPoints.isOpen_setOf_mem U).mem_nhds hv)] with t ht
    let q : OpenPts X U := ⟨f t, ht⟩
    change g (fun i => sample (P.val i) q.1) = e q.1
    rw [ef]
    congr 1
    funext i
    exact sample_eq _ _ q.2
  · intro y hy V a hv
    have ht : y ∈ c.target := hy.1
    apply analyticOfAffine hU e.symm (e.symm.continuousAt hy) (hsrc (e.map_target hy)) _ a hv
    intro s
    have hi := hinv y ht
    apply ((AnalyticOnNhd.eval_mvPolynomial (P.σ s) _ trivial).comp hi).congr
    apply Eventually.of_forall
    intro t
    change MvPolynomial.eval (c.symm t).1 (P.σ s) = sample s (e.symm t)
    rw [ei, sample_eq _ _ (modelPoint hU P.toPresentation (c.symm t)).2]
    exact (modelPoint_eval hU P.toPresentation (c.symm t) s).symm

private theorem existsPatch (X : ComplexScheme) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p : ComplexPoints X.hom) :
    ∃ C : Patch X d, p ∈ C.chart.source := by
  obtain ⟨U, hU, hx, h⟩ := affineAt p d
  obtain ⟨ι, σ, hs, hi, P, hP⟩ := h.toAlgebra.out
  exact patchOfAffine hU P hP ⟨p, hx⟩

section Assembly
variable (X : ComplexScheme) (d : ℕ) [SmoothOfRelativeDimension d X.hom]

private def chosenPatch (x : ComplexPoints X.hom) := (existsPatch X d x).choose

@[instance_reducible] private def charts : ChartedSpace (CoordinateSpace d) (space X) where
  chartAt x := (chosenPatch X d x).chart
  atlas := Set.range fun x => (chosenPatch X d x).chart
  chart_mem_atlas x := Set.mem_range_self x
  mem_chart_source x := (existsPatch X d x).choose_spec

@[instance_reducible] private def realization : AnalyticManifold X d where
  chartedSpace := charts X d
  isManifold := by
    let cs := charts X d
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    let a := chosenPatch X d p
    let b := chosenPatch X d q
    let t := a.chart.symm.trans b.chart
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
      Set.inter_univ, Set.preimage_id_eq, Function.id_comp, Function.comp_id]
    change ContDiffOn ℂ ∞ t t.source
    rw [t.open_source.contDiffOn_iff]
    intro z hz
    have hz' : z ∈ a.chart.target ∧ a.chart.symm z ∈ b.chart.source := hz
    exact (b.forward a.chart.symm z (a.chart.symm.continuousAt hz'.1) hz'.2
      (a.backward z hz'.1)).contDiffAt

private local instance manifoldInstance : AnalyticManifold X d := realization X d

private def onSpace (U : X.left.Opens) (s : Γ(X.left, U)) (p : space X) : ℂ := sample s p

private theorem smooth_sample (U : X.left.Opens) (s : Γ(X.left, U)) (p : space X) (hp : p.Mem U) :
    ContMDiffAt 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ) ∞ (onSpace X U s) p := by
  let C := chosenPatch X d p
  have hs : p ∈ C.chart.source := (existsPatch X d p).choose_spec
  have h := C.backward (C.chart p) (C.chart.map_source hs) U s (by rwa [C.chart.left_inv hs])
  rw [contMDiffAt_iff_source]
  exact h.contDiffAt.contMDiffAt.contMDiffWithinAt

private def pullSection (U : X.left.Opens) (s : Γ(X.left, U)) :
    C^∞⟮𝓘(ℂ, CoordinateSpace d), analyticOpen X U; 𝓘(ℂ), ℂ⟯ :=
  ⟨fun p => sample s p.1, fun p => (smooth_sample X d U s p.1 (mem_analyticOpen.mp p.2)).comp p
    contMDiff_subtype_val.contMDiffAt⟩

private theorem pullSection_eval (U : X.left.Opens) (s : Γ(X.left, U)) (p : analyticOpen X U) :
    pullSection X d U s p = ComplexPoints.eval s p.1 (mem_analyticOpen.mp p.2) :=
  sample_eq _ _ _

private def pullSectionHom (U : X.left.Opens) : Γ(X.left, U) →+*
    C^∞⟮𝓘(ℂ, CoordinateSpace d), analyticOpen X U; 𝓘(ℂ), ℂ⟯ where
  toFun := pullSection X d U
  map_add' s t := ContMDiffMap.ext fun p => by
    change pullSection X d U (s + t) p = pullSection X d U s p + pullSection X d U t p
    simp only [pullSection_eval]
    exact ComplexPoints.eval_add p.1 (mem_analyticOpen.mp p.2) s t
  map_mul' s t := ContMDiffMap.ext fun p => by
    change pullSection X d U (s * t) p = pullSection X d U s p * pullSection X d U t p
    simp only [pullSection_eval]
    exact ComplexPoints.eval_mul p.1 (mem_analyticOpen.mp p.2) s t
  map_zero' := ContMDiffMap.ext fun p => (pullSection_eval ..).trans (ComplexPoints.eval_zero p.1 _)
  map_one' := ContMDiffMap.ext fun p => (pullSection_eval ..).trans (ComplexPoints.eval_one p.1 _)

@[instance_reducible] private def evaluationMap : RegularFunctions X d where
  regularMap := {
    app U := CommRingCat.ofHom (pullSectionHom X d U.unop)
    naturality := by
      intro U V f
      apply ConcreteCategory.hom_ext
      intro s
      apply ContMDiffMap.ext
      intro p
      change pullSection X d V.unop (X.left.presheaf.map f s) p =
        pullSection X d U.unop s ⟨p.1, _⟩
      rw [pullSection_eval X d V.unop _ p, pullSection_eval]
      exact ComplexPoints.eval_map (leOfHom f.unop) s p.1 _ }
  regularMap_eval := pullSection_eval X d

end Assembly

/-- Construct the normalized holomorphic realization on the actual smooth
affine complex-point space. Its two classes specify charts and evaluation. -/
public def smoothAffineAnalyticRealization
    (X : ComplexScheme) (d : ℕ)
    [IsAffine X.left] [SmoothOfRelativeDimension d X.hom] :
    Σ a : AnalyticManifold X d, @RegularFunctions X d a :=
  ⟨realization X d, evaluationMap X d⟩

end WantedExt.AlgebraicGeometry.AffineAnalyticCartanBWanted

namespace WantedExt.AlgebraicGeometry.CoherentHypercohomologyGAGAWanted

open AffineAnalyticCartanBWanted

/-- Construct the pointwise normalized analytic realization for a smooth proper
scheme; the carrier and holomorphic sheaf are fixed in MathlibExt. -/
public def smoothProperAnalyticRealization
    (X : ComplexScheme) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] :
    Σ a : AnalyticManifold X d, @RegularFunctions X d a :=
  ⟨realization X d, evaluationMap X d⟩

end WantedExt.AlgebraicGeometry.CoherentHypercohomologyGAGAWanted
