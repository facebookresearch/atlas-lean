/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.OrderedAffineCover.Cech
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSerreVanishing
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.GluedBundle
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.TwoAffineCech
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveScalarMap
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.RationalSubmoduleMul
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSubsheafDegree
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveEulerAdditivity
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSectionFacts

@[expose] public noncomputable section

/-!
# Vanishing of the first cohomology of a twist along a divisor

Let `X = U ∪ V` be an integral proper curve over a field covered by two affine opens with nonempty
intersection `U ∩ V = D(t)` for a function `t` on `U`. For some `n`, the line bundle with inverse
gluing matrix `t ^ n` has vanishing first cohomology.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus.Internal
open MathlibExt.AlgebraicGeometry.RationalFunctionModules
open _root_.WantedExt.AlgebraicGeometry.HermitianModels

universe u

variable {X : Scheme.{u}} [IsIntegral X] {U V : X.Opens} (τ : X.functionField)

-- The matrix `[τ ^ n]`.
abbrev powMat (n : ℕ) : Matrix (Fin 1) (Fin 1) X.functionField := Matrix.of fun _ _ ↦ τ ^ n

-- The rational function of a section of a glued sheaf of rank one.
private def secFun {h : Matrix (Fin 1) (Fin 1) X.functionField} {W : X.Opens} (hW : Nonempty W)
    (s : Γ(gluedSheaf U V h, W)) : X.functionField :=
  ratTuple W hW (gluedIncl U V h W s) 0

private theorem secFun_injective {h : Matrix (Fin 1) (Fin 1) X.functionField} {W : X.Opens}
    (hW : Nonempty W) : Function.Injective (secFun (U := U) (V := V) (h := h) hW) := by
  intro s s' hss
  apply Subtype.ext
  apply ratTuple_injective hW
  funext i
  fin_cases i
  exact hss

private theorem secFun_add {h : Matrix (Fin 1) (Fin 1) X.functionField} {W : X.Opens}
    (hW : Nonempty W)
    (s s' : Γ(gluedSheaf U V h, W)) : secFun hW (s + s') = secFun hW s + secFun hW s' := by
  simp only [secFun, map_add, ratTuple_add, Pi.add_apply]

private theorem secFun_sub {h : Matrix (Fin 1) (Fin 1) X.functionField} {W : X.Opens}
    (hW : Nonempty W)
    (s s' : Γ(gluedSheaf U V h, W)) : secFun hW (s - s') = secFun hW s - secFun hW s' := by
  have := secFun_add hW (s - s') s'
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

private theorem secFun_zero {h : Matrix (Fin 1) (Fin 1) X.functionField} {W : X.Opens}
    (hW : Nonempty W) :
    secFun (U := U) (V := V) (h := h) hW 0 = 0 := by
  simp only [secFun, map_zero, ratTuple_zero, Pi.zero_apply]

private theorem secFun_smul {h : Matrix (Fin 1) (Fin 1) X.functionField} {W : X.Opens}
    (hW : Nonempty W)
    (a : Γ(X, W)) (s : Γ(gluedSheaf U V h, W)) :
    secFun hW (a • s) = @Scheme.germToFunctionField _ _ W hW a * secFun hW s := by
  simp only [secFun, map_smul, ratTuple_smul, Pi.smul_apply, smul_eq_mul]

private theorem secFun_map {h : Matrix (Fin 1) (Fin 1) X.functionField} {W W' : X.Opens}
    (hW : Nonempty W)
    (hW' : Nonempty W') (i : W' ≤ W) (s : Γ(gluedSheaf U V h, W)) :
    secFun hW' ((gluedSheaf U V h).presheaf.map (homOfLE i).op s) = secFun hW s := by
  simp only [secFun]
  rw [← ratTuple_map hW hW' i]
  rfl

private theorem secFun_regular_V {n : ℕ} {W : X.Opens} (hW : Nonempty W)
    (s : Γ(gluedSheaf U V (powMat τ n), W)) : IsRegularOn (W ⊓ V) (secFun hW s) :=
  (s.2 hW).1 0

private theorem secFun_regular_U {n : ℕ} {W : X.Opens} (hW : Nonempty W)
    (s : Γ(gluedSheaf U V (powMat τ n), W)) : IsRegularOn (W ⊓ U) (τ ^ n * secFun hW s) := by
  have := (s.2 hW).2 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply] at this
  exact this

private theorem exists_secFun_eq {n : ℕ} {W : X.Opens} (hW : Nonempty W) {z : X.functionField}
    (hzV : IsRegularOn (W ⊓ V) z) (hzU : IsRegularOn (W ⊓ U) (τ ^ n * z)) :
    ∃ s : Γ(gluedSheaf U V (powMat τ n), W), secFun hW s = z := by
  let w : Γ(rationalPow X 1, W) := ofRatTuple W hW (fun _ ↦ z)
  have hw : gluedPred U V (powMat τ n) W w := by
    intro hW'
    rw [show hW' = hW from Subsingleton.elim _ _, ratTuple_ofRatTuple]
    refine ⟨fun _ ↦ hzV, fun i ↦ ?_⟩
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using hzU
  refine ⟨⟨w, hw⟩, ?_⟩
  change ratTuple W hW w 0 = z
  rw [ratTuple_ofRatTuple]

-- Powers of a regular rational function are regular.
theorem isRegularOn_pow_of {W : X.Opens} {z : X.functionField} (hz : IsRegularOn W z) (n : ℕ) :
    IsRegularOn W (z ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isRegularOn_one W
  | succ n ih => rw [pow_succ]; exact ih.mul hz

section Vanishing

variable {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

-- The `k`-subspace of the sections over `U ∩ V` of `𝒪` that are differences of sections over `U`
-- and `V` of the `n`-th twist.
private def cechSub (hne : Nonempty (U ⊓ V : X.Opens)) (n : ℕ) :
    Submodule k (sectionsK f (gluedSheaf U V (powMat τ 0)) (U ⊓ V)) where
  carrier := {c | ∃ (a : Γ(gluedSheaf U V (powMat τ n), U)) (b : Γ(gluedSheaf U V (powMat τ n), V)),
    secFun hne (show Γ(gluedSheaf U V (powMat τ 0), U ⊓ V) from c) =
      secFun ⟨⟨_, hne.some.2.1⟩⟩ a - secFun ⟨⟨_, hne.some.2.2⟩⟩ b}
  add_mem' := by
    rintro c c' ⟨a, b, h⟩ ⟨a', b', h'⟩
    refine ⟨a + a', b + b', ?_⟩
    change secFun hne ((show Γ(gluedSheaf U V (powMat τ 0), U ⊓ V) from c) +
      (show Γ(gluedSheaf U V (powMat τ 0), U ⊓ V) from c')) = _
    rw [secFun_add, secFun_add, secFun_add, h, h']
    ring
  zero_mem' := ⟨0, 0, by
    change secFun hne (0 : Γ(gluedSheaf U V (powMat τ 0), U ⊓ V)) = _
    rw [secFun_zero, secFun_zero, secFun_zero, sub_zero]⟩
  smul_mem' := by
    rintro c0 c ⟨a, b, h⟩
    refine ⟨(@algebraMap k Γ(X, U) _ _ (f.sectionsAlgebra U)) c0 • a,
      (@algebraMap k Γ(X, V) _ _ (f.sectionsAlgebra V)) c0 • b, ?_⟩
    change secFun hne ((@algebraMap k Γ(X, (U ⊓ V)) _ _ (f.sectionsAlgebra (U ⊓ V))) c0 •
      (show Γ(gluedSheaf U V (powMat τ 0), U ⊓ V) from c))
      = _
    rw [secFun_smul, secFun_smul, secFun_smul, h]
    have eq (O : X.Opens) [Nonempty O] : X.germToFunctionField O
        ((@algebraMap k Γ(X, O) _ _ (f.sectionsAlgebra O)) c0) = kK f c0 :=
      germ_res_globalScalarMap f inferInstance c0
    rw [eq, eq, eq]
    ring

private theorem cechSub_mono (hτU : IsRegularOn U τ) (hne : Nonempty (U ⊓ V : X.Opens)) {n m : ℕ}
    (hnm : n ≤ m) : cechSub τ f hne n ≤ cechSub τ f hne m := by
  rintro c ⟨a, b, h⟩
  have hU' : Nonempty U := ⟨⟨_, hne.some.2.1⟩⟩
  have hV' : Nonempty V := ⟨⟨_, hne.some.2.2⟩⟩
  obtain ⟨a', ha'⟩ := exists_secFun_eq (U := U) (V := V) τ (n := m) hU'
    ((secFun_regular_V τ hU' a).mono le_rfl) (by
      have h1 := secFun_regular_U τ hU' a
      rw [show τ ^ m * secFun hU' a = τ ^ (m - n) * (τ ^ n * secFun hU' a) by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnm]]
      exact (isRegularOn_pow_of (hτU.mono inf_le_left) _).mul h1)
  obtain ⟨b', hb'⟩ := exists_secFun_eq (U := U) (V := V) τ (n := m) hV'
    (secFun_regular_V τ hV' b) (by
      have h1 := secFun_regular_U τ hV' b
      rw [show τ ^ m * secFun hV' b = τ ^ (m - n) * (τ ^ n * secFun hV' b) by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnm]]
      exact (isRegularOn_pow_of (hτU.mono inf_le_right) _).mul h1)
  exact ⟨a', b', by rw [h, ha', hb']⟩

private theorem secFun_cechMap {h : Matrix (Fin 1) (Fin 1) X.functionField}
    (hne : Nonempty (U ⊓ V : X.Opens)) (a : sectionsK f (gluedSheaf U V h) U)
    (b : sectionsK f (gluedSheaf U V h) V) :
    secFun hne (cechMap f (gluedSheaf U V h) U V (a, b) : Γ(gluedSheaf U V h, U ⊓ V)) =
      secFun ⟨⟨_, hne.some.2.1⟩⟩ (a : Γ(gluedSheaf U V h, U)) -
        secFun ⟨⟨_, hne.some.2.2⟩⟩ (b : Γ(gluedSheaf U V h, V)) := by
  rw [cechMap_apply]
  have e : ∀ x y : sectionsK f (gluedSheaf U V h) (U ⊓ V),
      secFun hne ((x - y : sectionsK f (gluedSheaf U V h) (U ⊓ V)) : Γ(gluedSheaf U V h, U ⊓ V)) =
        secFun hne (x : Γ(gluedSheaf U V h, U ⊓ V)) - secFun hne (y : Γ(gluedSheaf U V h, U ⊓ V)) :=
    fun x y ↦ secFun_sub hne x y
  rw [e]
  exact congrArg₂ (· - ·) (secFun_map _ hne inf_le_left a) (secFun_map _ hne inf_le_right b)

private theorem range_cechMap_le_cechSub (hne : Nonempty (U ⊓ V : X.Opens)) :
    LinearMap.range (cechMap f (gluedSheaf U V (powMat τ 0)) U V) ≤ cechSub τ f hne 0 := by
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact ⟨a, b, secFun_cechMap f hne a b⟩

-- Let `X` be an integral proper curve over a field, covered by affine open sets `U` and `V`, and
-- `t` a function on `U` with `D(t) = U ∩ V` nonempty. For some `n`, the sheaf of rational functions
-- `s` regular on `V` with `t ^ n s` regular on `U` is a line bundle with vanishing first
-- cohomology.
theorem exists_finrank_cohomology_one_eq_zero [IsProperCurve f] (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) (t : Γ(X, U)) (ht : X.basicOpen t = U ⊓ V)
    (hne : Nonempty (U ⊓ V : X.Opens)) :
    haveI : Nonempty U := ⟨⟨_, hne.some.2.1⟩⟩
    ∃ n : ℕ, ∃ _hE : IsVectorBundle (gluedSheaf U V (powMat (X.germToFunctionField U t) n)) 1,
      Module.finrank k (cohomology f (gluedSheaf U V (powMat (X.germToFunctionField U t) n)) 1)
        = 0 := by
  have hU' : Nonempty U := ⟨⟨_, hne.some.2.1⟩⟩
  have hV' : Nonempty V := ⟨⟨_, hne.some.2.2⟩⟩
  set τ := X.germToFunctionField U t
  have hτU : IsRegularOn U τ := fun hW ↦ ⟨t, by rw [show hW = hU' from Subsingleton.elim _ _]⟩
  -- `τ` is invertible on `U ∩ V`
  have hτinv : IsRegularOn (U ⊓ V) τ⁻¹ := by
    rw [← ht]
    intro hW
    have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le t)).op t) :=
      X.toRingedSpace.isUnit_res_basicOpen t
    refine ⟨↑hu.unit⁻¹, ?_⟩
    have h1 : @Scheme.germToFunctionField _ _ _ hW
        (X.presheaf.map (homOfLE (X.basicOpen_le t)).op t) = τ :=
      @germToFunctionField_map _ _ _ _ hW (X.basicOpen_le t) t
    rw [← h1]
    exact map_units_inv (ConcreteCategory.hom (X.germToFunctionField (X.basicOpen t))) hu.unit
  have hτ0 : τ ≠ 0 := by
    have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le t)).op t) :=
      X.toRingedSpace.isUnit_res_basicOpen t
    have : Nonempty (X.basicOpen t) := by rw [ht]; exact hne
    have h1 : X.germToFunctionField (X.basicOpen t)
        (X.presheaf.map (homOfLE (X.basicOpen_le t)).op t) = τ :=
      germToFunctionField_map (X.basicOpen_le t) t
    have := hu.map (X.germToFunctionField (X.basicOpen t)).hom
    rw [h1] at this
    exact this.ne_zero
  have hvb : ∀ n : ℕ, IsVectorBundle (gluedSheaf U V (powMat τ n)) 1 := fun n ↦
    isVectorBundle_gluedSheaf U V (powMat τ n) (powMat τ⁻¹ n)
      (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, hτ0])
      (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, hτ0])
      (fun _ _ ↦ isRegularOn_pow_of (hτU.mono inf_le_left) n)
      hUV (fun _ _ ↦ isRegularOn_pow_of hτinv n)
  -- every section over `U ∩ V` dies in some twist
  have hex : ∀ c : sectionsK f (gluedSheaf U V (powMat τ 0)) (U ⊓ V), ∃ n,
    c ∈ cechSub τ f hne n := by
    intro c
    have hz : IsRegularOn (X.basicOpen t) (secFun hne (show Γ(gluedSheaf U V (powMat τ 0), U ⊓ V)
        from c)) := by
      rw [ht]
      have := secFun_regular_V τ hne (show Γ(gluedSheaf U V (powMat τ 0), U ⊓ V) from c)
      rwa [inf_assoc, inf_idem] at this
    obtain ⟨m, hm⟩ := IsRegularOn.exists_pow_mul hU t hz
    obtain ⟨a, ha⟩ := exists_secFun_eq (U := U) (V := V) τ (n := m) hU' (hz.mono (by
      rw [ht])) (by rwa [inf_idem])
    exact ⟨m, a, 0, by rw [ha, secFun_zero, sub_zero]⟩
  -- the quotient by `cechSub 0` is finite dimensional
  have hfd0 : FiniteDimensional k (cohomology f (gluedSheaf U V (powMat τ 0)) 1) :=
    finiteDimensional_cohomology f (hvb 0) le_rfl
  obtain ⟨e0⟩ := nonempty_cohomology_one_equiv_cech f (gluedSheaf U V (powMat τ 0))
    (vb_isQuasicoherent (hvb 0)) hU hV hUV
  have hfdQ : FiniteDimensional k ((sectionsK f (gluedSheaf U V (powMat τ 0)) (U ⊓ V)) ⧸
      LinearMap.range (cechMap f (gluedSheaf U V (powMat τ 0)) U V)) :=
    LinearEquiv.finiteDimensional e0
  have hfd : FiniteDimensional k ((sectionsK f (gluedSheaf U V (powMat τ 0)) (U ⊓ V)) ⧸
      cechSub τ f hne 0) :=
    Module.Finite.of_surjective (Submodule.factor (range_cechMap_le_cechSub τ f hne))
      (Submodule.factor_surjective _)
  -- stabilisation
  let g : ℕ →o Submodule k ((sectionsK f (gluedSheaf U V (powMat τ 0)) (U ⊓ V)) ⧸
      cechSub τ f hne 0) :=
    ⟨fun n ↦ (cechSub τ f hne n).map (cechSub τ f hne 0).mkQ, fun n m hnm ↦
      Submodule.map_mono (cechSub_mono τ f hτU hne hnm)⟩
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) g
  have htop : ∀ c, c ∈ cechSub τ f hne N := by
    intro c
    obtain ⟨m, hm⟩ := hex c
    rcases le_total m N with hmN | hNm
    · exact cechSub_mono τ f hτU hne hmN hm
    · have hc : (cechSub τ f hne 0).mkQ c ∈ g N := by
        rw [hN m hNm]; exact ⟨c, hm, rfl⟩
      obtain ⟨c', hc', hcc'⟩ := hc
      have : c - c' ∈ cechSub τ f hne 0 := by
        have h0 : (cechSub τ f hne 0).mkQ (c - c') = 0 := by rw [map_sub, hcc', sub_self]
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
      have h2 := cechSub_mono τ f hτU hne (Nat.zero_le N) this
      have := (cechSub τ f hne N).add_mem h2 hc'
      rwa [sub_add_cancel] at this
  -- the Čech quotient of the `N`-th twist vanishes
  refine ⟨N, hvb N, ?_⟩
  obtain ⟨eN⟩ := nonempty_cohomology_one_equiv_cech f (gluedSheaf U V (powMat τ N))
    (vb_isQuasicoherent (hvb N)) hU hV hUV
  rw [eN.finrank_eq]
  have hrange : LinearMap.range (cechMap f (gluedSheaf U V (powMat τ N)) U V) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    set z := secFun hne (show Γ(gluedSheaf U V (powMat τ N), U ⊓ V) from c)
    have hzV : IsRegularOn (U ⊓ V) z := by
      have := secFun_regular_V τ hne (show Γ(gluedSheaf U V (powMat τ N), U ⊓ V) from c)
      rwa [inf_assoc, inf_idem] at this
    obtain ⟨c0, hc0⟩ := exists_secFun_eq (U := U) (V := V) τ (n := 0) hne
      (hzV.mono inf_le_left) (by rw [pow_zero, one_mul]; exact hzV.mono inf_le_left)
    obtain ⟨a, b, hab⟩ := htop c0
    refine ⟨(a, b), ?_⟩
    apply secFun_injective hne
    rw [secFun_cechMap f hne a b, ← hab]
    exact hc0
  have : Subsingleton ((sectionsK f (gluedSheaf U V (powMat τ N)) (U ⊓ V)) ⧸
      LinearMap.range (cechMap f (gluedSheaf U V (powMat τ N)) U V)) :=
    Submodule.Quotient.subsingleton_iff.mpr hrange
  exact Module.finrank_zero_of_subsingleton

omit [IsIntegral X] in
-- **First cohomology along a monomorphism of line bundles.** If a monomorphism between line
-- bundles on an integral proper curve has a source with vanishing first cohomology, so does its
-- target.
private theorem finrank_cohomology_one_eq_zero_of_mono [IsIntegral X] [IsProperCurve f]
    {M L : X.Modules} (hM : IsVectorBundle M 1)
    (hL : IsVectorBundle L 1) (φ : M ⟶ L) [Mono φ]
    (h1 : Module.finrank k (cohomology f M 1) = 0) : Module.finrank k (cohomology f L 1) = 0 := by
  have hcok := Scheme.Modules.isZero_rightDerived_one_of_flasque f _ (flq_cokernel f hM hL φ)
  let Sc : ShortComplex X.Modules := .mk φ (cokernel.π φ) (cokernel.condition φ)
  have hSc : Sc.ShortExact := { exact := ShortComplex.exact_cokernel φ }
  have hex := Functor.Internal.exact_rightDerived_map (sectionsFunctor f) Sc hSc 1
  have hfdM : FiniteDimensional k (cohomology f M 1) := finiteDimensional_cohomology f hM le_rfl
  have hzM : Subsingleton (cohomology f M 1) := Module.finrank_zero_iff.mp h1
  have hzC := ModuleCat.subsingleton_of_isZero hcok
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  have : Subsingleton (((sectionsFunctor f).rightDerived 1).obj L) := by
    refine ⟨fun a b ↦ ?_⟩
    have ha : a ∈ LinearMap.ker (((sectionsFunctor f).rightDerived 1).map Sc.g).hom := by
      rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
    have hb : b ∈ LinearMap.ker (((sectionsFunctor f).rightDerived 1).map Sc.g).hom := by
      rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
    rw [← hex] at ha hb
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    rw [Subsingleton.elim a' b']
  exact Module.finrank_zero_of_subsingleton

private theorem ofRatTuple_res {r : ℕ} {O W : X.Opens} (hO : Nonempty O)
    (hW : Nonempty W) (hle : W ≤ O)
    (z : Fin r → X.functionField) :
    (rationalPow X r).presheaf.map (homOfLE hle).op (ofRatTuple O hO z) = ofRatTuple W hW z := by
  apply ratTuple_injective hW
  rw [ratTuple_map hO hW hle, ratTuple_ofRatTuple, ratTuple_ofRatTuple]

private theorem smul_ofRatTuple {r : ℕ} {W : X.Opens} (hW : Nonempty W) (g : Γ(X, W))
    (z : Fin r → X.functionField) :
    g • ofRatTuple W hW z = ofRatTuple W hW (@Scheme.germToFunctionField _ _ W hW g • z) := by
  apply ratTuple_injective hW
  rw [ratTuple_smul, ratTuple_ofRatTuple, ratTuple_ofRatTuple]

-- Multiplying the sections of the `n`-th twist by a section `ℓ` of a rational sheaf `L` with
-- `τ^{-n} ℓ` a section over `U` gives sections of `L`.
private theorem mem_of_mul_section (hUV : U ⊔ V = ⊤) (hne : Nonempty (U ⊓ V : X.Opens))
    {r : ℕ} (L : (rationalPow X r).Submodule) (n : ℕ) (ℓ : Fin r → X.functionField)
    (hℓV : ofRatTuple V ⟨⟨_, hne.some.2.2⟩⟩ ℓ ∈ L.obj (op V))
    (hℓU : ofRatTuple U ⟨⟨_, hne.some.2.1⟩⟩ ((τ ^ n)⁻¹ • ℓ) ∈ L.obj (op U)) (hτ0 : τ ≠ 0)
    (O : X.Opens) (hO : Nonempty O) (s : Γ(rationalPow X 1, O))
    (hs : s ∈ (gluedSubmodule U V (powMat τ n)).obj (op O)) :
    ofRatTuple O hO ((Matrix.of fun i (_ : Fin 1) ↦ ℓ i).mulVec (ratTuple O hO s)) ∈
      L.obj (op O) := by
  have hU' : Nonempty U := ⟨⟨_, hne.some.2.1⟩⟩
  have hV' : Nonempty V := ⟨⟨_, hne.some.2.2⟩⟩
  obtain ⟨hzV, hzU⟩ := hs hO
  have hSv : (Matrix.of fun i (_ : Fin 1) ↦ ℓ i).mulVec (ratTuple O hO s) =
      ratTuple O hO s 0 • ℓ := by
    funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hSv]
  refine L.isSheaf _ fun y hy ↦ ?_
  have hy' : y ∈ U ⊔ V := by rw [hUV]; trivial
  rcases hy' with hyU | hyV
  · refine ⟨O ⊓ U, homOfLE inf_le_left, ?_, ⟨hy, hyU⟩⟩
    have hW : Nonempty (O ⊓ U : X.Opens) := ⟨⟨y, hy, hyU⟩⟩
    change (rationalPow X r).presheaf.map (homOfLE inf_le_left).op _ ∈ L.obj (op (O ⊓ U))
    rw [ofRatTuple_res hO hW inf_le_left]
    have hzU' : IsRegularOn (O ⊓ U) (τ ^ n * ratTuple O hO s 0) := by
      have := hzU 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using this
    obtain ⟨g, hg⟩ := hzU' hW
    have e : ratTuple O hO s 0 • ℓ = (τ ^ n * ratTuple O hO s 0) • ((τ ^ n)⁻¹ • ℓ) := by
      rw [smul_smul, mul_comm (τ ^ n) _, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hτ0),
        mul_one]
    rw [e, ← hg, ← smul_ofRatTuple hW g]
    refine (L.obj (op (O ⊓ U))).smul_mem g ?_
    rw [← ofRatTuple_res hU' hW inf_le_right]
    exact L.map (homOfLE inf_le_right).op hℓU
  · refine ⟨O ⊓ V, homOfLE inf_le_left, ?_, ⟨hy, hyV⟩⟩
    have hW : Nonempty (O ⊓ V : X.Opens) := ⟨⟨y, hy, hyV⟩⟩
    change (rationalPow X r).presheaf.map (homOfLE inf_le_left).op _ ∈ L.obj (op (O ⊓ V))
    rw [ofRatTuple_res hO hW inf_le_left]
    obtain ⟨g, hg⟩ := hzV 0 hW
    rw [← hg, ← smul_ofRatTuple hW g]
    refine (L.obj (op (O ⊓ V))).smul_mem g ?_
    rw [← ofRatTuple_res hV' hW inf_le_right]
    exact L.map (homOfLE inf_le_right).op hℓV

-- **Vanishing for rational line bundles with a divisible section.** Let `X` be an integral proper
-- curve over a field with `X = U ∪ V` and `U ∩ V` nonempty, and `τ` a nonzero rational function.
-- Suppose that the sheaf of rational functions `s` regular on `V` with `τ ^ n s` regular on `U` is
-- a line bundle with vanishing first cohomology. If a subsheaf `L ⊆ K^r` is a line bundle and has a
-- nonzero section `ℓ` over `V` such that `τ^{-n} ℓ` is a section over `U`, then `L` has vanishing
-- first cohomology.
theorem finrank_cohomology_one_eq_zero_of_section [IsProperCurve f]
    (hUV : U ⊔ V = ⊤) (hne : Nonempty (U ⊓ V : X.Opens))
    {r : ℕ} (L : (rationalPow X r).Submodule) (hL : IsVectorBundle L.toSheafOfModules 1) (n : ℕ)
    (hMn : IsVectorBundle (gluedSheaf U V (powMat τ n)) 1)
    (h1 : Module.finrank k (cohomology f (gluedSheaf U V (powMat τ n)) 1) = 0)
    (ℓ : Fin r → X.functionField) (hℓ0 : ℓ ≠ 0)
    (hℓV : ofRatTuple V ⟨⟨_, hne.some.2.2⟩⟩ ℓ ∈ L.obj (op V))
    (hℓU : ofRatTuple U ⟨⟨_, hne.some.2.1⟩⟩ ((τ ^ n)⁻¹ • ℓ) ∈ L.obj (op U)) (hτ0 : τ ≠ 0) :
    Module.finrank k (cohomology f L.toSheafOfModules 1) = 0 := by
  let φ : gluedSheaf U V (powMat τ n) ⟶ L.toSheafOfModules :=
    subMulHom (gluedSubmodule U V (powMat τ n)) L (Matrix.of fun i (_ : Fin 1) ↦ ℓ i)
      (mem_of_mul_section τ hUV hne L n ℓ hℓV hℓU hτ0)
  have hφ : Mono φ := by
    refine mono_subMulHom _ _ _ _ fun z hz ↦ ?_
    have hSv : (Matrix.of fun i (_ : Fin 1) ↦ ℓ i).mulVec z = z 0 • ℓ := by
      funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hSv] at hz
    funext i
    fin_cases i
    exact (smul_eq_zero.mp hz).resolve_right hℓ0
  exact finrank_cohomology_one_eq_zero_of_mono f hMn hL φ h1

end Vanishing

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
