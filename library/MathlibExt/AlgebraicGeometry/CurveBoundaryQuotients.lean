/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CurveCommensurableFrames
public import MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
public import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
public import MathlibExt.CategoryTheory.Abelian.SectionsEulerModification
public import Mathlib.RingTheory.Jacobson.Artinian

/-!
# Sections of modifications supported on a finite boundary

Local lifts across a surjection with kernel supported on the boundary
agree off the boundary. The sections of a boundary quotient are computed
by one affine quotient ring per point.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace MathlibExt.AlgebraicGeometry.CurveFrameBoundary

open CoherentCurveLinearSeries CurveCohomologyCalculus

universe u

variable {X : Scheme.{u}} {K L M Q : X.Modules} {U V W : X.Opens} {D : Cover X}
  {i : K ⟶ L} {t : ∀ x, Γ(X, D.V x)} {v : ∀ x, Γ(L, D.V x)}

private lemma exact_sections {S : ShortComplex X.Modules} (h : S.Exact) [Mono S.f]
    (W : X.Opens) (a : Γ(S.X₂, W)) (ha : S.g.app W a = 0) :
    ∃ z : Γ(S.X₁, W), S.f.app W z = a := by
  let F : X.Modules ⥤ ModuleCat.{u} Γ(X, W) :=
    SheafOfModules.evaluation.{u} X.ringCatSheaf (op W)
  have : F.Additive := by constructor; intro A B f g; rfl
  have : PreservesFiniteLimits F :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits (R := X.ringCatSheaf) (op W)
  have e := (h.map_of_mono_of_preservesKernel F inferInstance inferInstance).moduleCat_range_eq_ker
  change a ∈ LinearMap.range (S.map F).f.hom
  rw [e]
  exact ha

lemma Modification.vanish (m : Modification D i t v) (h : W ≤ D.U)
    (a : Γ(cokernel i, W)) : a = 0 := by
  apply ext_of_local
  intro x hx
  obtain ⟨V, j, hxV, z, hz⟩ := (Hom.epi_iff_locallySurjective (cokernel.π i)).mp
    inferInstance W a x hx
  obtain ⟨b, rfl⟩ := m.surj V (j.trans h) z
  refine ⟨V, j, hxV, ?_⟩
  change (cokernel.π i).app V (i.app V b) = res _ j a at hz
  rw [← hz, ← CategoryTheory.comp_apply, ← Hom.comp_app, cokernel.condition,
    Hom.zero_app, res_zero]
  rfl

private lemma inj_off {S : ShortComplex X.Modules} (h : S.ShortExact)
    (hz : ∀ W ≤ D.U, ∀ a : Γ(S.X₁, W), a = 0) (j : W ≤ D.U) :
    Function.Injective (S.g.app W) := by
  have : Mono S.f := h.mono_f
  intro a b he
  obtain ⟨z, he'⟩ := exact_sections h.exact W (a - b) (by rw [map_sub, he, sub_self])
  rw [hz W j z, map_zero] at he'
  exact sub_eq_zero.mp he'.symm

private lemma glue {ι : Type u} (V : ι → X.Opens) (hc : ⊤ ≤ iSup V)
    (z : ∀ x, Γ(M, V x))
    (h : ∀ x y, x ≠ y → res M (inf_le_left : V x ⊓ V y ≤ V x) (z x) =
      res M (inf_le_right : V x ⊓ V y ≤ V y) (z y)) :
    ∃ a : Γ(M, ⊤), ∀ x, res M (le_top : V x ≤ ⊤) a = z x := by
  let F : TopCat.Sheaf Ab X.carrier := ⟨M.presheaf, M.isSheaf⟩
  refine (F.existsUnique_gluing' V ⊤ (fun x ↦ homOfLE le_top) hc z ?_).exists
  intro x y
  by_cases he : x = y
  · subst y; rfl
  · exact h x y he

private lemma surj_global {S : ShortComplex X.Modules} (h : S.ShortExact)
    (hz : ∀ W ≤ D.U, ∀ a : Γ(S.X₁, W), a = 0) : Function.Surjective (S.g.app ⊤) := by
  intro a
  have lift (x : X) : ∃ V : X.Opens, x ∈ V ∧ (∀ y ∈ V, y ∉ D.U → y = x) ∧
      ∃ z : Γ(S.X₂, V), S.g.app V z = res S.X₃ le_top a := by
    obtain ⟨W, j, hx, z, he⟩ := (Hom.epi_iff_locallySurjective S.g).mp h.epi_g ⊤ a x trivial
    have aux (V : X.Opens) (hV : x ∈ V) (hv : ∀ y ∈ V, y ∉ D.U → y = x) :
        ∃ V : X.Opens, x ∈ V ∧ (∀ y ∈ V, y ∉ D.U → y = x) ∧
          ∃ z : Γ(S.X₂, V), S.g.app V z = res S.X₃ le_top a := by
      refine ⟨W ⊓ V, ⟨hx, hV⟩, fun y hy ↦ hv y hy.2, res _ inf_le_left z, ?_⟩
      change S.g.app W z = res S.X₃ j a at he
      rw [← res_app, he, res_res]
    by_cases hx' : x ∈ D.U
    · exact aux D.U hx' fun _ hy hn ↦ (hn hy).elim
    · exact aux _ (D.mem ⟨x, hx'⟩) (D.isolate _)
  choose V hm hi z he using lift
  have hc : ⊤ ≤ iSup V := fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hm x⟩
  have compat (x y : X) (hne : x ≠ y) :
      res S.X₂ (inf_le_left : V x ⊓ V y ≤ V x) (z x) =
        res S.X₂ (inf_le_right : V x ⊓ V y ≤ V y) (z y) := by
    have hj : V x ⊓ V y ≤ D.U := fun w hw ↦ Classical.byContradiction fun hn ↦
      hne ((hi x w hw.1 hn).symm.trans (hi y w hw.2 hn))
    apply inj_off h hz hj
    rw [← res_app, ← res_app, he, he, res_res, res_res]
  obtain ⟨b, hb⟩ := glue V hc z compat
  refine ⟨b, ext_of_local (fun x _ ↦ ⟨V x, le_top, hm x, ?_⟩)⟩
  rw [res_app, hb, he]

/-- For a sheaf of modules supported on the boundary, restriction identifies
global sections with arbitrary families of sections on the boundary charts. -/
theorem bijective_boundary (D : Cover X) (Q : X.Modules)
    (hz : ∀ W ≤ D.U, ∀ a : Γ(Q, W), a = 0) :
    Function.Bijective (fun a : Γ(Q, ⊤) ↦ fun x : D.Point ↦
      res Q (le_top : D.V x ≤ ⊤) a) := by
  constructor
  · intro a b he
    apply ext_of_local
    intro x _
    by_cases hx : x ∈ D.U
    · exact ⟨D.U, le_top, hx, (hz _ le_rfl _).trans (hz _ le_rfl _).symm⟩
    · exact ⟨_, le_top, D.mem ⟨x, hx⟩, congrFun he ⟨x, hx⟩⟩
  · intro z
    let O : Option D.Point → X.Opens := fun x ↦ x.elim D.U D.V
    let a : ∀ i, Γ(Q, O i) := fun i ↦ match i with
      | none => (0 : Γ(Q, D.U))
      | some x => z x
    have hc : ⊤ ≤ iSup O := by
      intro x _
      by_cases hx : x ∈ D.U
      · exact Opens.mem_iSup.mpr ⟨none, hx⟩
      · exact Opens.mem_iSup.mpr ⟨some ⟨x, hx⟩, D.mem ⟨x, hx⟩⟩
    have hi (x y : Option D.Point) (hne : x ≠ y) : O x ⊓ O y ≤ D.U := by
      cases x with
      | none => exact inf_le_left
      | some x =>
        cases y with
        | none => exact inf_le_right
        | some y =>
          intro w hw
          by_contra hn
          exact hne (congrArg some (Subtype.ext
            ((D.isolate x w hw.1 hn).symm.trans (D.isolate y w hw.2 hn))))
    obtain ⟨b, hb⟩ := glue O hc a (fun x y h ↦
      (hz _ (hi x y h) _).trans (hz _ (hi x y h) _).symm)
    exact ⟨b, funext fun x ↦ hb (some x)⟩

variable {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

/-- The Euler change for a modification is the dimension of its quotient's
global sections, provided those sections and the ambient line's cohomology
in degrees zero and one are finite-dimensional. -/
theorem Modification.euler (m : Modification D i t v)
    [Module.Finite k (cohomology f L 0)] [Module.Finite k (cohomology f L 1)]
    [Module.Finite k ((sectionsFunctor f).obj (cokernel i))] :
    finrankEuler01 f L = finrankEuler01 f K +
      Module.finrank k ((sectionsFunctor f).obj (cokernel i)) := by
  have := m.mono
  let j := Injective.ι L
  apply (sectionsFunctor f).finrank_rightDerived_sub_of_epi i j
  rw [ModuleCat.epi_iff_surjective]
  exact surj_global (D := D) (cokernelCompShortComplex_shortExact i j) (fun _ h ↦ m.vanish h)

section Quotient

private lemma prime_over (D : Cover X) (x : D.Point) (t : Γ(X, D.V x))
    (ht : ∃ n : ℕ, t ∣ D.s x ^ n) (p : Ideal (Γ(X, D.V x) ⧸ Ideal.span {t})) [hp : p.IsPrime] :
    Ideal.comap (Ideal.Quotient.mk (Ideal.span {t})) p =
      ((D.affine x).primeIdealOf ⟨x.val, D.mem x⟩).asIdeal := by
  let q : PrimeSpectrum Γ(X, D.V x) :=
    ⟨Ideal.comap (Ideal.Quotient.mk (Ideal.span {t})) p, inferInstance⟩
  have hq : t ∈ q.asIdeal := by
    change Ideal.Quotient.mk (Ideal.span {t}) t ∈ p
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)]
    exact p.zero_mem
  obtain ⟨n, hn⟩ := ht
  have hs : D.s x ∈ q.asIdeal :=
    q.isPrime.mem_of_pow_mem n (q.asIdeal.mem_of_dvd hn hq)
  have hy : (D.affine x).fromSpec q ∈ D.V x := by
    rw [← SetLike.mem_coe, ← (D.affine x).range_fromSpec]
    exact Set.mem_range_self q
  have he : (D.affine x).fromSpec q = x.val := by
    apply D.isolate x _ hy
    intro hu
    have h : q ∈ (D.affine x).fromSpec ⁻¹ᵁ X.basicOpen (D.s x) := by
      rw [D.basic]
      exact ⟨hy, hu⟩
    rw [(D.affine x).fromSpec_preimage_basicOpen] at h
    exact h hs
  have eq : q = (D.affine x).primeIdealOf ⟨x.val, D.mem x⟩ := by
    apply (D.affine x).fromSpec.isOpenEmbedding.injective
    rw [(D.affine x).fromSpec_primeIdealOf, he]
  exact congrArg PrimeSpectrum.asIdeal eq

private lemma quotient_dim (D : Cover X) (x : D.Point) (t : Γ(X, D.V x))
    (ht : ∃ n : ℕ, t ∣ D.s x ^ n) : Ring.KrullDimLE 0 (Γ(X, D.V x) ⧸ Ideal.span {t}) := by
  refine .mk₀ fun p hp ↦ ?_
  obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal p hp.ne_top
  have : m.IsPrime := hm.isPrime
  have h : p = m := Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    ((prime_over D x t ht p).trans (prime_over D x t ht m).symm)
  exact h.symm ▸ hm

private lemma unit_mod (D : Cover X) (x : D.Point) {t : Γ(X, D.V x)}
    (ht : ∃ n : ℕ, t ∣ D.s x ^ n) {g : Γ(X, D.V x)} (hg : x.val ∈ X.basicOpen g) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {t}) g) := by
  by_contra h
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp h)
  have : p.IsPrime := hp.isPrime
  apply ((D.affine x).mem_basicOpen_iff_notMem_primeIdealOf ⟨x.val, D.mem x⟩ g).mp hg
  rw [← prime_over D x t ht p]
  exact hle (Ideal.mem_span_singleton_self _)

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {g t : R}

private lemma descend [IsLocalization.Away g B]
    (hg : IsUnit (Ideal.Quotient.mk (Ideal.span {t}) g)) {a : R} (b : B)
    (h : algebraMap R B a = b * algebraMap R B t) : t ∣ a := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  let l : B →+* R ⧸ Ideal.span {t} := IsLocalization.Away.lift g hg
  have hl (x : R) : l (algebraMap R B x) = q x := IsLocalization.Away.lift_eq _ _ _
  have ht : q t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q a = 0
  rw [← hl, h, map_mul, hl, ht, mul_zero]

private lemma represent [IsLocalization.Away g B]
    (hg : IsUnit (Ideal.Quotient.mk (Ideal.span {t}) g)) (b : B) :
    ∃ a : R, algebraMap R B a - b ∈ Ideal.span {algebraMap R B t} := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj g b
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (q r * (↑((hg.pow n).unit⁻¹) : R ⧸ Ideal.span {t}))
  have he : q (a * g ^ n - r) = 0 := by
    rw [map_sub, map_mul, map_pow, sub_eq_zero]
    change q a = _ at ha
    rw [ha, mul_assoc]
    exact (congrArg (q r * ·) (hg.pow n).val_inv_mul).trans (mul_one _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  refine ⟨a, Ideal.mem_span_singleton.mpr ?_⟩
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := B) g).pow n
  apply hu.dvd_mul_right.mp
  rw [sub_mul, hr, ← map_pow, ← map_mul, ← map_sub, hc, map_mul]
  exact dvd_mul_right _ _

end Quotient

private lemma chart_zero (m : Modification D i t v) (x : D.Point) :
    t x • (cokernel.π i).app (D.V x) (v x) = 0 := by
  obtain ⟨z, hz⟩ := m.lift x
  rw [← Hom.app_smul, ← hz, ← CategoryTheory.comp_apply, ← Hom.comp_app,
    cokernel.condition, Hom.zero_app]
  rfl

private lemma chart_ker (m : Modification D i t v) (x : D.Point)
    (ht : ∃ n : ℕ, t x ∣ D.s x ^ n) (a : Γ(X, D.V x)) :
    a • (cokernel.π i).app (D.V x) (v x) = 0 ↔ a ∈ Ideal.span {t x} := by
  rw [Ideal.mem_span_singleton]
  constructor
  · intro h
    rw [← Hom.app_smul] at h
    have : Mono (ShortComplex.cokernelSequence i).f := m.mono
    obtain ⟨z, hz⟩ := exact_sections (ShortComplex.cokernelSequence_exact i)
      (D.V x) (a • v x) h
    change i.app (D.V x) z = a • v x at hz
    obtain ⟨W, j, _, hx, r, hr⟩ := m.local_dvd x (D.V x) (D.mem x) z
    rw [hz, res_smul, res_smul, ← mul_smul] at hr
    have he := ((m.frame x).bijective j j).injective hr
    obtain ⟨g, k, hxg⟩ := (D.affine x).exists_basicOpen_le (V := W) ⟨x.val, hx⟩ (D.mem x)
    have e := congrArg (X.presheaf.map (homOfLE k).op) he
    rw [map_mul, ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
      ← Functor.map_comp] at e
    have := (D.affine x).isLocalization_basicOpen g
    exact descend (unit_mod D x ht hxg) (X.presheaf.map (homOfLE k).op r) e
  · rintro ⟨b, rfl⟩
    rw [mul_comm, mul_smul, chart_zero m, smul_zero]

private lemma chart_surj (m : Modification D i t v) (x : D.Point)
    (ht : ∃ n : ℕ, t x ∣ D.s x ^ n) (y : Γ(cokernel i, D.V x)) :
    ∃ a : Γ(X, D.V x), a • (cokernel.π i).app (D.V x) (v x) = y := by
  obtain ⟨W, j, hx, z, hz⟩ := (Hom.epi_iff_locallySurjective (cokernel.π i)).mp
    inferInstance (D.V x) y x.val (D.mem x)
  obtain ⟨g, k, hxg⟩ := (D.affine x).exists_basicOpen_le (V := W) ⟨x.val, hx⟩ (D.mem x)
  have l := X.basicOpen_le g
  let u := (cokernel.π i).app (D.V x) (v x)
  obtain ⟨b, hb⟩ := ((m.frame x).bijective l l).surjective (res L k z)
  have he : b • res _ l u = res _ l y := by
    change b • res L l (v x) = res L k z at hb
    change (cokernel.π i).app W z = res _ j y at hz
    unfold u
    rw [res_app, ← Hom.app_smul, hb, ← res_app, hz, res_res]
  have := (D.affine x).isLocalization_basicOpen g
  obtain ⟨a, ha⟩ := represent (unit_mod D x ht hxg) b
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha
  refine ⟨a, ext_of_local ?_⟩
  intro w hw
  by_cases h : w ∈ D.U
  · have d := m.vanish (W := D.V x ⊓ D.U) inf_le_right
    exact ⟨_, inf_le_left, ⟨hw, h⟩, (d _).trans (d _).symm⟩
  · obtain rfl := D.isolate x w hw h
    refine ⟨_, l, hxg, ?_⟩
    change res _ l (a • u) = res _ l y
    rw [res_smul, ← he]
    have ht' := congrArg (res _ l) (chart_zero m x)
    rw [res_smul, res_zero] at ht'
    change X.presheaf.map (homOfLE l).op a - b = X.presheaf.map (homOfLE l).op (t x) * c at hc
    rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul]
    exact (congrArg (c • ·) ht').trans (smul_zero _)

private def chartEquiv (m : Modification D i t v) (x : D.Point)
    (ht : ∃ n : ℕ, t x ∣ D.s x ^ n) :
    (Γ(X, D.V x) ⧸ Ideal.span {t x}) ≃ₗ[Γ(X, D.V x)] Γ(cokernel i, D.V x) := by
  let p := LinearMap.toSpanSingleton Γ(X, D.V x) _ ((cokernel.π i).app (D.V x) (v x))
  have he : LinearMap.ker p = Ideal.span {t x} := Submodule.ext (chart_ker m x ht)
  rw [← he]
  exact p.quotKerEquivOfSurjective (chart_surj m x ht)

private def chartSpace (D : Cover X) (t : ∀ x, Γ(X, D.V x)) (x : D.Point) :
    ModuleCat.{u} k :=
  (ModuleCat.restrictScalars ((X.presheaf.map (homOfLE (le_top : D.V x ≤ ⊤)).op).hom.comp
    (globalScalarMap f))).obj (ModuleCat.of Γ(X, D.V x) (Γ(X, D.V x) ⧸ Ideal.span {t x}))

private lemma chartSpace_finite [LocallyOfFiniteType f] (D : Cover X)
    (t : ∀ x, Γ(X, D.V x)) (x : D.Point) (ht : ∃ n : ℕ, t x ∣ D.s x ^ n) :
    Module.Finite k (chartSpace f D t x) := by
  let : Algebra k Γ(X, D.V x) :=
    ((X.presheaf.map (homOfLE (le_top : D.V x ≤ ⊤)).op).hom.comp (globalScalarMap f)).toAlgebra
  have : Algebra.FiniteType k Γ(X, D.V x) :=
    (f.finiteType_appLE (isAffineOpen_top _) (D.affine x) (by simp)).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of k)).inv.hom
        (ConcreteCategory.bijective_of_isIso _).surjective)
  exact (Module.finite_iff_krullDimLE_zero k (Γ(X, D.V x) ⧸ Ideal.span {t x})).mpr
    (quotient_dim D x _ ht)

private def globalEquiv (m : Modification D i t v) (ht : ∀ x, ∃ n : ℕ, t x ∣ D.s x ^ n) :
    (sectionsFunctor f).obj (cokernel i) ≃ₗ[k] (∀ x, chartSpace f D t x) := by
  let e := fun x ↦ (chartEquiv m x (ht x)).symm
  let Q := cokernel i
  let p : (sectionsFunctor f).obj Q →ₗ[k] (∀ x, chartSpace f D t x) :=
    { toFun := fun a x ↦ e x (res Q le_top a)
      map_add' := by
        intro a b
        change Γ(Q, ⊤) at a b
        funext x
        change e x (res Q le_top (a + b)) = e x (res Q le_top a) + e x (res Q le_top b)
        simp only [res, map_add]
      map_smul' := by
        intro r a
        change Γ(Q, ⊤) at a
        funext x
        change e x (res Q le_top (globalScalarMap f r • (a : Γ(Q, ⊤)))) =
          X.presheaf.map (homOfLE (le_top : D.V x ≤ ⊤)).op (globalScalarMap f r) •
            e x (res Q le_top a)
        rw [res_smul, _root_.map_smul] }
  have h := bijective_boundary D Q fun _ j ↦ m.vanish j
  apply LinearEquiv.ofBijective p
  constructor
  · intro a b he
    exact h.injective (funext fun x ↦ (e x).injective (congrFun he x))
  · intro b
    obtain ⟨a, ha⟩ := h.surjective fun x ↦ (e x).symm (b x)
    exact ⟨a, funext fun x ↦ (congrArg (e x) (congrFun ha x)).trans
      ((e x).apply_symm_apply _)⟩

/-- For a scheme locally of finite type over a field, a choice of boundary multipliers
dividing powers of the local equations determines a single Euler change for
all modifications with those multipliers. Only the ambient cohomology in
degrees zero and one is required to be finite-dimensional. -/
theorem exists_euler_change [LocallyOfFiniteType f] (D : Cover X)
    (t : ∀ x, Γ(X, D.V x)) (ht : ∀ x, ∃ n : ℕ, t x ∣ D.s x ^ n) :
    ∃ d : ℕ, ∀ {K L : X.Modules} {i : K ⟶ L} {v : ∀ x, Γ(L, D.V x)},
      Modification D i t v → Module.Finite k (cohomology f L 0) →
      Module.Finite k (cohomology f L 1) → finrankEuler01 f L = finrankEuler01 f K + d := by
  have : Finite D.Point := D.finite
  have : ∀ x, Module.Finite k (chartSpace f D t x) := fun x ↦ chartSpace_finite f D t x (ht x)
  refine ⟨Module.finrank k (∀ x, chartSpace f D t x), ?_⟩
  intro K L i v m h₀ h₁
  let e := globalEquiv f m ht
  have : Module.Finite k ((sectionsFunctor f).obj (cokernel i)) := Module.Finite.equiv e.symm
  rw [← e.finrank_eq]
  exact m.euler f

end MathlibExt.AlgebraicGeometry.CurveFrameBoundary
