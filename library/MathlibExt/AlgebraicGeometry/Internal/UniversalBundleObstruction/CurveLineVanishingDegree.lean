/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveLineSerreVanishing
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.RationalLineSubsheaf
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSectionsLowerBound
public import MathlibExt.RingTheory.Internal.UniversalBundleObstruction.QuotientPowDimension
public import MathlibExt.AlgebraicGeometry.OrderedAffineCover.Cech

@[expose] public noncomputable section

/-!
# Vanishing of the first cohomology of lines of large degree

On an integral proper curve with constant global functions, covered by `U` affine and `V` with
`U ∩ V = D(t)` and `Γ(U)` finite over `k[t]`, suppose the `n`-th twist along `t` has vanishing first
cohomology. Then so has every rational line subsheaf of degree at least `dim Γ(U) / (t ^ n) + g`.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.RationalFunctionModules
open MathlibExt.RingTheory.QuotientPowDimension.Internal
open _root_.WantedExt.AlgebraicGeometry.HermitianModels

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))

-- If `Γ(X, U)` is finite over `k[t]` with `t ≠ 0`, and the sections of the line over `U` form a
-- finite module with a nonzero element, their quotient by `t ^ n` has the dimension of
-- `Γ(X, U) / (t ^ n)`.
private theorem finrank_quotient_pow_eq {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (t : Γ(X, U))
    (ht0 : t ≠ 0)
    (htfin : letI := f.sectionsAlgebra U; Module.Finite (Algebra.adjoin k {t}) Γ(X, U))
    {r : ℕ} (E : (rationalPow X r).Submodule) (w : Fin r → X.functionField)
    (hfin : Module.Finite Γ(X, U) Γ(lineSheaf E w, U)) (a₀ : Γ(lineSheaf E w, U)) (ha₀ : a₀ ≠ 0)
    (n : ℕ) :
    letI := f.sectionsAlgebra U
    letI : Module k Γ(lineSheaf E w, U) := Module.compHom _ (algebraMap k Γ(X, U))
    ∃ μ : Γ(lineSheaf E w, U) →ₗ[k] Γ(lineSheaf E w, U), (∀ p, μ p = t ^ n • p) ∧
      FiniteDimensional k (Γ(lineSheaf E w, U) ⧸ LinearMap.range μ) ∧
      Module.finrank k (Γ(lineSheaf E w, U) ⧸ LinearMap.range μ) =
        Module.finrank k (Γ(X, U) ⧸ Ideal.span {t ^ n}) := by
  let := f.sectionsAlgebra U
  let : Module k Γ(lineSheaf E w, U) := Module.compHom _ (algebraMap k Γ(X, U))
  have : IsScalarTower k Γ(X, U) Γ(lineSheaf E w, U) :=
    ⟨fun c a p ↦ by
      change (c • a) • p = algebraMap k Γ(X, U) c • (a • p)
      rw [Algebra.smul_def, mul_smul]⟩
  have hU' : Nonempty U := inferInstance
  -- tuples
  have hrat : ∀ (a : Γ(X, U)) (p : Γ(lineSheaf E w, U)), ratTuple U hU' (lineIncl E w U (a • p)) =
      X.germToFunctionField U a • ratTuple U hU' (lineIncl E w U p) := fun a p ↦ by
    rw [map_smul, ratTuple_smul]
  have hinj : ∀ (a : Γ(X, U)) (p : Γ(lineSheaf E w, U)), a ≠ 0 → a • p = 0 → p = 0 := by
    intro a p ha hap
    have h1 := hrat a p
    rw [hap, map_zero, ratTuple_zero] at h1
    have hg : X.germToFunctionField U a ≠ 0 := fun h0 ↦ ha
      ((X.germToFunctionField_injective U) (h0.trans (map_zero _).symm))
    have h2 : ratTuple U hU' (lineIncl E w U p) = 0 := by
      funext i
      have := congrFun h1 i
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hg
    apply Subtype.ext
    exact ratTuple_injective hU' (h2.trans (ratTuple_zero U hU').symm)
  -- multiplication by `t ^ n`
  let μ : Γ(lineSheaf E w, U) →ₗ[k] Γ(lineSheaf E w, U) :=
    { toFun := fun p ↦ t ^ n • p
      map_add' := fun p q ↦ smul_add _ p q
      map_smul' := fun c p ↦ by
        rw [RingHom.id_apply, smul_comm] }
  have hμinj : Function.Injective μ := by
    intro p q hpq
    have h1 : t ^ n • (p - q) = 0 := by
      rw [smul_sub]; exact sub_eq_zero.mpr hpq
    exact sub_eq_zero.mp (hinj _ _ (pow_ne_zero _ ht0) h1)
  let N : Submodule Γ(X, U) Γ(lineSheaf E w, U) := Submodule.span Γ(X, U) {a₀}
  let F : Submodule k Γ(lineSheaf E w, U) := N.restrictScalars k
  have hF : ∀ x ∈ F, μ x ∈ F := fun x hx ↦ (N.smul_mem (t ^ n) hx : t ^ n • x ∈ N)
  -- `P / N` is finite dimensional
  have hfdPN : FiniteDimensional k (Γ(lineSheaf E w, U) ⧸ N) := by
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    -- the tuple of `a₀`
    obtain ⟨c₀, hc₀⟩ := (a₀.2).2 hU'
    change ratTuple U hU' (lineIncl E w U a₀) = c₀ • w at hc₀
    have hc₀0 : c₀ ≠ 0 := by
      rintro rfl
      apply ha₀
      apply Subtype.ext
      apply ratTuple_injective hU'
      change ratTuple U hU' (lineIncl E w U a₀) = ratTuple U hU' (lineIncl E w U 0)
      rw [hc₀, zero_smul, map_zero, ratTuple_zero]
    -- every section has a nonzero multiple in `N`
    have hmul : ∀ p : Γ(lineSheaf E w, U), ∃ d : Γ(X, U), d ≠ 0 ∧ d • p ∈ N := by
      intro p
      obtain ⟨c, hc⟩ := (p.2).2 hU'
      change ratTuple U hU' (lineIncl E w U p) = c • w at hc
      obtain ⟨num, den, hden, hq⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) (c / c₀)
      have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
      refine ⟨den, hden0, ?_⟩
      have hd : algebraMap Γ(X, U) X.functionField den ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hden0
      have e1 : den • p = num • a₀ := by
        apply Subtype.ext
        apply ratTuple_injective hU'
        change ratTuple U hU' (lineIncl E w U (den • p)) =
          ratTuple U hU' (lineIncl E w U (num • a₀))
        rw [hrat, hrat, hc, hc₀, smul_smul, smul_smul]
        congr 1
        change algebraMap Γ(X, U) X.functionField den * c =
          algebraMap Γ(X, U) X.functionField num * c₀
        rw [div_eq_div_iff hd hc₀0] at hq
        rw [hq, mul_comm]
      rw [e1]
      exact N.smul_mem num (Submodule.mem_span_singleton_self a₀)
    -- a common multiplier for a finite generating set
    classical
    obtain ⟨G, hG⟩ := hfin.fg_top
    choose d hd0 hdN using hmul
    let D : Γ(X, U) := ∏ g ∈ G, d g
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ hd0 g
    have hDN : ∀ p : Γ(lineSheaf E w, U), D • p ∈ N := by
      intro p
      have hp : p ∈ Submodule.span Γ(X, U) (G : Set Γ(lineSheaf E w, U)) := by rw [hG]; trivial
      refine Submodule.span_induction (p := fun p _ ↦ D • p ∈ N) ?_ ?_ ?_ ?_ hp
      · intro g hg
        have hsplit : D = (∏ g' ∈ G.erase g, d g') * d g :=
          (Finset.prod_erase_mul G d hg).symm
        rw [hsplit, mul_smul]
        exact N.smul_mem _ (hdN g)
      · rw [smul_zero]; exact N.zero_mem
      · intro x y _ _ hx hy; rw [smul_add]; exact N.add_mem hx hy
      · intro a x _ hx; rw [smul_comm]; exact N.smul_mem a hx
    obtain ⟨q, hq0, hqD⟩ := exists_aeval_mem_span t htfin hD0
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hqD
    have : Module.Finite Γ(X, U) (Γ(lineSheaf E w, U) ⧸ N) := inferInstance
    refine finiteDimensional_of_aeval_smul_eq_zero t htfin hq0 fun m ↦ ?_
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective N m
    rw [← Submodule.Quotient.mk_smul, ← he, mul_smul, Submodule.Quotient.mk_eq_zero]
    exact N.smul_mem e (hDN p)
  have : FiniteDimensional k (Γ(lineSheaf E w, U) ⧸ F) :=
    LinearEquiv.finiteDimensional (Submodule.Quotient.restrictScalarsEquiv k N).symm
  -- `F / t^n F` is `A / t^n A`
  have eFA : (F ⧸ LinearMap.range (μ.restrict hF)) ≃ₗ[k] (Γ(X, U) ⧸ Ideal.span {t ^ n}) := by
    have hmem : ∀ a : Γ(X, U), a • a₀ ∈ F := fun a ↦
      (N.smul_mem a (Submodule.mem_span_singleton_self a₀) : a • a₀ ∈ N)
    let φ : Γ(X, U) →ₗ[k] F :=
      { toFun := fun a ↦ ⟨a • a₀, hmem a⟩
        map_add' := fun a b ↦ Subtype.ext (add_smul a b a₀)
        map_smul' := fun c a ↦ Subtype.ext (smul_assoc c a a₀) }
    have hφinj : Function.Injective φ := by
      intro a b hab
      have h1 : (a - b) • a₀ = 0 := by
        rw [sub_smul]; exact sub_eq_zero.mpr (congrArg Subtype.val hab)
      by_contra hne
      exact ha₀ (hinj _ _ (sub_ne_zero.mpr hne) h1)
    have hφsurj : Function.Surjective φ := by
      rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hx : x ∈ N)
      exact ⟨a, rfl⟩
    let e := LinearEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
    have hmap : (LinearMap.range (μ.restrict hF)).map e.symm.toLinearMap =
        (Ideal.span {t ^ n}).restrictScalars k := by
      ext a
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.restrictScalars_mem,
        Ideal.mem_span_singleton']
      constructor
      · rintro ⟨y, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hx : x ∈ N)
        refine ⟨b, ?_⟩
        apply hφinj
        have he : ∀ z, φ (e.symm z) = z := fun z ↦ e.apply_symm_apply z
        erw [he]
        apply Subtype.ext
        change (b * t ^ n) • a₀ = t ^ n • (b • a₀)
        rw [smul_smul, mul_comm]
      · rintro ⟨b, rfl⟩
        refine ⟨φ (b * t ^ n), ⟨φ b, ?_⟩, e.symm_apply_apply _⟩
        apply Subtype.ext
        change t ^ n • (b • a₀) = (b * t ^ n) • a₀
        rw [smul_smul, mul_comm]
    exact (Submodule.Quotient.equiv _ _ e.symm hmap).trans
      (Submodule.Quotient.restrictScalarsEquiv k _)
  have : FiniteDimensional k (Γ(X, U) ⧸ Ideal.span {t ^ n}) :=
    finiteDimensional_quotient_span_pow t htfin n
  have : FiniteDimensional k (F ⧸ LinearMap.range (μ.restrict hF)) :=
    LinearEquiv.finiteDimensional eFA.symm
  obtain ⟨h1, h2⟩ := finrank_quotient_range_eq μ hμinj F hF
  exact ⟨μ, fun _ ↦ rfl, h1, h2.trans eFA.finrank_eq⟩

-- **Vanishing for lines of large degree.** Let `X` be an integral proper curve of genus `g` over a
-- field `k` with only constant global functions, `X = U ∪ V` with `U` affine, and `t` a function on
-- `U` with `D(t) = U ∩ V` nonempty and `Γ(X, U)` finite over `k[t]`. Suppose that the sheaf of
-- rational functions `s` regular on `V` with `t ^ n s` regular on `U` is a line bundle with
-- vanishing first cohomology. If the subsheaf `E ∩ K w` of `K^r` is a line bundle of degree at
-- least `dim_k Γ(X, U) / (t ^ n) + g`, then its first cohomology vanishes.
theorem finrank_cohomology_one_lineSheaf_eq_zero [IsProperCurve f]
    [HasConstantGlobalSections f] {U V : X.Opens} (hU : IsAffineOpen U) (hUV : U ⊔ V = ⊤)
    (t : Γ(X, U)) (ht : X.basicOpen t = U ⊓ V) (hne : Nonempty (U ⊓ V : X.Opens))
    (htfin : letI := f.sectionsAlgebra U; Module.Finite (Algebra.adjoin k {t}) Γ(X, U)) (n : ℕ)
    (hMn : IsVectorBundle (gluedSheaf U V (powMat (@Scheme.germToFunctionField _ _ U
      ⟨⟨_, hne.some.2.1⟩⟩ t) n)) 1)
    (h1n : Module.finrank k (cohomology f (gluedSheaf U V (powMat (@Scheme.germToFunctionField _ _ U
      ⟨⟨_, hne.some.2.1⟩⟩ t) n)) 1) = 0)
    {r : ℕ} (E : (rationalPow X r).Submodule) (w : Fin r → X.functionField)
    (hL : IsVectorBundle (lineSheaf E w) 1)
    (hdeg : (letI := f.sectionsAlgebra U; (Module.finrank k (Γ(X, U) ⧸ Ideal.span {t ^ n}) : ℤ)) +
      genus f ≤ bundleDegree f (lineSheaf E w) 1 hL) :
    Module.finrank k (cohomology f (lineSheaf E w) 1) = 0 := by
  have hU' : Nonempty U := ⟨⟨_, hne.some.2.1⟩⟩
  have hV' : Nonempty V := ⟨⟨_, hne.some.2.2⟩⟩
  have htop : Nonempty (⊤ : X.Opens) := ⟨⟨hne.some.1, trivial⟩⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [X.basicOpen_zero] at ht
    obtain ⟨⟨y, hy⟩⟩ := hne
    rw [← ht] at hy
    exact hy
  set τ := @Scheme.germToFunctionField _ _ U hU' t with hτ
  have hτ0 : τ ≠ 0 := fun h0 ↦
    ht0 ((X.germToFunctionField_injective U) (h0.trans (map_zero _).symm))
  -- the Riemann–Roch lower bound
  have hh0 := le_finrank_cohomology_zero f hL
  have hiso := ((sectionsFunctor f).rightDerivedZeroIsoSelf.app (lineSheaf E w)).toLinearEquiv
  have hH : (letI := f.sectionsAlgebra U; Module.finrank k (Γ(X, U) ⧸ Ideal.span {t ^ n})) <
      Module.finrank k ((sectionsFunctor f).obj (lineSheaf E w)) := by
    rw [← hiso.finrank_eq]
    have : ((letI := f.sectionsAlgebra U; Module.finrank k (Γ(X, U) ⧸ Ideal.span {t ^ n})) : ℤ) <
        Module.finrank k (cohomology f (lineSheaf E w) 0) := by
      push_cast at hh0 hdeg ⊢
      linarith
    exact_mod_cast this
  -- restriction of global sections to `U` is injective on tuples
  have hratres : ∀ s : Γ(lineSheaf E w, ⊤),
      ratTuple U hU' (lineIncl E w U ((lineSheaf E w).presheaf.map (homOfLE (le_top : U ≤
        ⊤)).op s)) =
        ratTuple ⊤ htop (lineIncl E w ⊤ s) := fun s ↦
    ratTuple_map htop hU' le_top (lineIncl E w ⊤ s)
  -- a nonzero section over `U`
  obtain ⟨s₁, hs₁⟩ : ∃ s : (sectionsFunctor f).obj (lineSheaf E w), s ≠ 0 := by
    have : 0 < Module.finrank k ((sectionsFunctor f).obj (lineSheaf E w)) := by omega
    have := Module.nontrivial_of_finrank_pos this
    exact exists_ne 0
  have hres0 : ∀ s : Γ(lineSheaf E w, ⊤), s ≠ 0 →
      (lineSheaf E w).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s ≠ 0 := by
    intro s hs h0
    apply hs
    apply Subtype.ext
    apply ratTuple_injective htop
    change ratTuple ⊤ htop (lineIncl E w ⊤ s) = ratTuple ⊤ htop (lineIncl E w ⊤ 0)
    rw [← hratres, h0, map_zero, map_zero, ratTuple_zero, ratTuple_zero]
  set a₀ := (lineSheaf E w).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₁
  have ha₀ : a₀ ≠ 0 := hres0 s₁ hs₁
  let := f.sectionsAlgebra U
  let : Module k Γ(lineSheaf E w, U) := Module.compHom _ (algebraMap k Γ(X, U))
  obtain ⟨μ, hμ, hfdQ, hdimQ⟩ := finrank_quotient_pow_eq f hU t ht0 htfin E w
    (finite_sections_of_isVectorBundle hL hU) a₀ ha₀ n
  -- the restriction as a `k`-linear map
  let res : (sectionsFunctor f).obj (lineSheaf E w) →ₗ[k] Γ(lineSheaf E w, U) :=
    { toFun := fun s ↦ (lineSheaf E w).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun c s ↦ by
        have e1 : (c • s : (sectionsFunctor f).obj (lineSheaf E w)) =
            (globalScalarMap f c • (show Γ(lineSheaf E w, ⊤) from s) : Γ(lineSheaf E w, ⊤)) := rfl
        rw [e1, Scheme.Modules.map_smul]
        rfl }
  let Ψ := (LinearMap.range μ).mkQ ∘ₗ res
  obtain ⟨ℓ, hℓ0, hℓΨ⟩ : ∃ ℓ, ℓ ≠ 0 ∧ Ψ ℓ = 0 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      by_contra hx0
      exact hcon x hx0 hx
    have := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨p, hp⟩ : res ℓ ∈ LinearMap.range μ := (Submodule.Quotient.mk_eq_zero _).mp hℓΨ
  rw [hμ] at hp
  -- the tuple of `ℓ`
  set ℓ' := ratTuple ⊤ htop (lineIncl E w ⊤ ℓ)
  have hℓ'0 : ℓ' ≠ 0 := by
    intro h0
    apply hℓ0
    apply Subtype.ext
    apply ratTuple_injective htop
    change ratTuple ⊤ htop (lineIncl E w ⊤ ℓ) = ratTuple ⊤ htop (lineIncl E w ⊤ 0)
    rw [map_zero, ratTuple_zero]
    exact h0
  have hℓV : ∀ hV : Nonempty V, ofRatTuple V hV ℓ' ∈ (lineSub E w).obj (op V) := by
    intro hV
    have e1 : ofRatTuple V hV ℓ' =
        (rationalPow X r).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (lineIncl E w ⊤ ℓ) := by
      apply ratTuple_injective hV
      rw [ratTuple_ofRatTuple, ratTuple_map htop hV le_top]
    rw [e1]
    exact (lineSub E w).map (homOfLE (le_top : V ≤ ⊤)).op ℓ.2
  have hpt : ratTuple U hU' (lineIncl E w U p) =
      (@Scheme.germToFunctionField _ _ U hU' t ^ n)⁻¹ • ℓ' := by
    have h1 : ratTuple U hU' (lineIncl E w U (t ^ n • p)) = ℓ' := by
      rw [hp]
      exact hratres ℓ
    rw [map_smul, ratTuple_smul, map_pow] at h1
    rw [← h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hτ0), one_smul]
  have hℓU : ∀ hU'' : Nonempty U,
      ofRatTuple U hU'' ((@Scheme.germToFunctionField _ _ U hU' t ^ n)⁻¹ • ℓ') ∈
        (lineSub E w).obj (op U) := by
    intro hU''
    have e1 : ofRatTuple U hU'' ((@Scheme.germToFunctionField _ _ U hU' t ^ n)⁻¹ • ℓ') =
        lineIncl E w U p := by
      apply ratTuple_injective hU'
      rw [ratTuple_ofRatTuple, hpt]
    rw [e1]
    exact p.2
  exact finrank_cohomology_one_eq_zero_of_section (@Scheme.germToFunctionField _ _ U
    ⟨⟨_, hne.some.2.1⟩⟩ t) f hUV hne (lineSub E w) hL n hMn h1n ℓ' hℓ'0 (hℓV _) (hℓU _) hτ0

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
