/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.ChangeOfLift
public import MathlibExt.LinearAlgebra.ExteriorPower.BaseChange
public import MathlibExt.LinearAlgebra.ExteriorPowerSemilinear
public import Mathlib.RingTheory.Localization.BaseChange
public import MathlibExt.AlgebraicGeometry.SphericalTwists.CoherentClosure
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import MathlibExt.AlgebraicGeometry.PrimeFieldDeRham
public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticComparison.Internal.FrameSystem
public import MathlibExt.AlgebraicGeometry.SphericalTwists.AffineVanishing
public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeModuleCat

/-!
# Localization of differential forms

For localization away from a single element, the induced maps on exterior powers of Kähler
differentials satisfy the localization property `IsAwayMap` (`powMap_away`, `omega_away`).
-/

@[expose] public noncomputable section

open TensorProduct ExteriorAlgebra

namespace MathlibExt.CrystallineComparison.Internal

/-- Two conditions on an additive map: denominators can be cleared by powers of `φ f` and each
kernel element is killed by some power of `f`. -/
private structure IsAwayMap {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (f : R)
    {N N' : Type} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R' N'] (u : N →+ N') :
    Prop where
  surj : ∀ y : N', ∃ (n : ℕ) (x : N), u x = φ f ^ n • y
  inj : ∀ x : N, u x = 0 → ∃ n : ℕ, f ^ n • x = 0

/-- For a semilinear map satisfying `IsAwayMap`, a compatible pair of additive equivalences twisting
scalar actions by a positive power transports `IsAwayMap` to the corresponding additive map. -/
private theorem IsAwayMap.frob {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {f : R}
    {N N' N₁ N₁' : Type} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R' N']
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₁'] [Module R' N₁'] {u : N →+ N'}
    (h : IsAwayMap φ f u) (u₁ : N₁ →+ N₁') (a : N₁ ≃+ N) (b : N₁' ≃+ N')
    (hu : ∀ x, b (u₁ x) = u (a x)) {p : ℕ} (hp : 0 < p) (ha : ∀ (r : R) x, a (r • x) = r ^ p • a x)
    (hb : ∀ (r : R') y, b (r • y) = r ^ p • b y) (hφ : ∀ (r : R) x, u (r • x) = φ r • u x) :
    IsAwayMap φ f u₁ := by
  obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  constructor
  · intro y
    obtain ⟨n, x, hx⟩ := h.surj (b y)
    refine ⟨n, a.symm ((f ^ n) ^ p • x), b.injective ?_⟩
    rw [hu, a.apply_symm_apply, hφ, hx, hb, ← mul_smul, map_pow, map_pow, ← pow_succ]
  · intro x hx
    obtain ⟨n, hn⟩ := h.inj (a x) (by rw [← hu, hx, map_zero])
    exact ⟨n, a.injective (by rw [ha, pow_succ, mul_smul, hn, smul_zero, map_zero])⟩

variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (f : R) [IsLocalization.Away f R']
  {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] [Module R M']
  [IsScalarTower R R' M']

/-- **Exterior powers of localizations.** -/
private theorem powMap_away (u : M →ₗ[R] M') [IsLocalizedModule (.powers f) u]
    (v : M →ₛₗ[algebraMap R R'] M') (hv : ∀ x, v x = u x) (q : ℕ) :
    IsAwayMap (algebraMap R R') f (powMapₛₗ q (algebraMap R R') v).toAddMonoidHom := by
  have hu : IsBaseChange R' u :=
    (isLocalizedModule_iff_isBaseChange (.powers f) R' u).mp inferInstance
  let Ψ : R' ⊗[R] (⋀[R]^q M) ≃ₗ[R'] ⋀[R']^q M' :=
    (exteriorPower.baseChangeEquiv R R' M q).trans
      (exteriorPower.mapEquiv R' (R' ⊗[R] M) q hu.equiv)
  have hΨ (x : ⋀[R]^q M) : Ψ (1 ⊗ₜ x) = powMapₛₗ q (algebraMap R R') v x := by
    let F : ⋀[R]^q M →ₗ[R] ⋀[R']^q M' :=
      (Ψ.toLinearMap.restrictScalars R).comp (TensorProduct.mk R R' (⋀[R]^q M) 1)
    let G : ⋀[R]^q M →ₗ[R] ⋀[R']^q M' :=
      { toFun := powMapₛₗ q (algebraMap R R') v
        map_add' := map_add _
        map_smul' := fun r x => by
          rw [LinearMap.map_smulₛₗ, algebraMap_smul]
          rfl }
    have h : F = G := by
      refine exteriorPower.linearMap_ext (AlternatingMap.ext fun a => ?_)
      change Ψ (1 ⊗ₜ exteriorPower.ιMulti R q a) =
        powMapₛₗ q (algebraMap R R') v (exteriorPower.ιMulti R q a)
      rw [powMapₛₗ_ιMulti, LinearEquiv.trans_apply, exteriorPower.baseChangeEquiv_apply_tmul_ιMulti,
        one_smul, exteriorPower.mapEquiv_apply_ιMulti]
      congr 1
      funext i
      rw [Function.comp_apply, hu.equiv_tmul, one_smul, hv]
    exact LinearMap.congr_fun h x
  have hloc : IsLocalizedModule (.powers f) (TensorProduct.mk R R' (⋀[R]^q M) 1) :=
    (isLocalizedModule_iff_isBaseChange (.powers f) R' _).mpr (TensorProduct.isBaseChange R _ R')
  constructor
  · intro y
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ :=
      IsLocalizedModule.surj (.powers f) (TensorProduct.mk R R' (⋀[R]^q M) 1) (Ψ.symm y)
    refine ⟨n, x, ?_⟩
    change powMapₛₗ q (algebraMap R R') v x = _
    have h1 : (1 : R') ⊗ₜ[R] x = algebraMap R R' f ^ n • Ψ.symm y := by
      rw [← map_pow, algebraMap_smul]
      exact hx.symm
    rw [← hΨ, h1, map_smul, Ψ.apply_symm_apply]
  · intro x hx
    have h1 : (1 : R') ⊗ₜ[R] x = 0 := Ψ.injective ((hΨ x).trans (hx.trans (map_zero Ψ).symm))
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers f)
      (TensorProduct.mk R R' (⋀[R]^q M) 1)).mp h1
    exact ⟨n, hn⟩

variable {K : Type} [CommRing K] [Algebra K R] [Algebra K R'] [IsScalarTower K R R']

/-- **Differential forms of localizations.** -/
private theorem omega_away (v : Ω[R⁄K] →ₛₗ[algebraMap R R'] Ω[R'⁄K])
    (hv : ∀ r, v (KaehlerDifferential.D K R r) = KaehlerDifferential.D K R' (algebraMap R R' r))
    (q : ℕ) : IsAwayMap (algebraMap R R') f (powMapₛₗ q (algebraMap R R') v).toAddMonoidHom := by
  have := KaehlerDifferential.isLocalizedModule_map K R R' (.powers f)
  refine powMap_away f (KaehlerDifferential.map K K R R') v (fun x => ?_) q
  have hx : x ∈ Submodule.span R (Set.range (KaehlerDifferential.D K R)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨r, rfl⟩ := hy; rw [hv, KaehlerDifferential.map_D]
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul a y _ hy => rw [LinearMap.map_smulₛₗ, map_smul, hy, algebraMap_smul]

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Sections of associated sheaves over affine open subsets

For a map `ToSheaf P F` with `P.AffLoc` and `F.Separated`, the map on sections over every affine
open subset is bijective (`SecMod.bijective_of_affine`), and `F` satisfies `AffLoc`
(`SecMod.affLoc_of_toSheaf`). A module sheaf satisfying `AffLoc` is acyclic over affine open subsets
(`acy_of_affLoc`). These results apply in particular to the associated sheaf of a presheaf
satisfying `AffLoc`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace MathlibExt.CrystallineComparison.Internal

variable {X : Scheme.{0}}

/-- The restriction of functions. -/
abbrev rs {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- Successive restrictions of a function agree with restriction along the composite inclusion. -/
theorem rs_rs {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (r : Γ(X, U)) :
    rs h' (rs h r) = rs (h'.trans h) r := by
  change (X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE h').op) r = _
  rw [← X.presheaf.map_comp]
  rfl

/-- Restricting a function to its own open subset leaves it unchanged. -/
theorem rs_id {U : X.Opens} (r : Γ(X, U)) : rs le_rfl r = r := by
  change X.presheaf.map (𝟙 (op U)) r = r
  rw [X.presheaf.map_id]
  rfl

/-- The sections of a presheaf of modules. -/
structure SecMod (X : Scheme.{0}) where
  /-- The sections. -/
  M : X.Opens → Type
  /-- Sections over each open subset form an abelian group. -/
  [grp : ∀ U, AddCommGroup (M U)]
  /-- Sections over an open subset form a module over the ring of functions there. -/
  [mod : ∀ U, Module Γ(X, U) (M U)]
  /-- The restriction maps. -/
  res : ∀ {U V : X.Opens}, V ≤ U → M U →+ M V
  /-- Restricting a section to its own open subset leaves it unchanged. -/
  res_id : ∀ {U : X.Opens} (x : M U), res le_rfl x = x
  /-- Successive restrictions of sections agree with restriction along the composite inclusion. -/
  res_res : ∀ {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (x : M U),
    res h' (res h x) = res (h'.trans h) x
  /-- Restriction of sections is semilinear with respect to restriction of functions. -/
  res_smul : ∀ {U V : X.Opens} (h : V ≤ U) (r : Γ(X, U)) (x : M U),
    res h (r • x) = rs h r • res h x

namespace SecMod

attribute [instance] SecMod.grp SecMod.mod

/-- Restriction from an affine open subset to any basic open subset satisfies `IsAwayMap`. -/
private def AffLoc (P : SecMod X) : Prop := ∀ (U : X.Opens), IsAffineOpen U → ∀ f : Γ(X, U),
  IsAwayMap (rs (X.basicOpen_le f)) f (P.res (X.basicOpen_le f))

/-- Sections which vanish locally vanish. -/
private def Separated (F : SecMod X) : Prop := ∀ (U : X.Opens) (x : F.M U),
  (∀ z ∈ U, ∃ (V : X.Opens) (h : V ≤ U), z ∈ V ∧ F.res h x = 0) → x = 0

/-- A map of presheaves of modules which is locally injective and locally surjective on sections. -/
structure ToSheaf (P F : SecMod X) where
  /-- The map. -/
  η : ∀ U, P.M U →+ F.M U
  /-- The maps on sections commute with restriction. -/
  η_res : ∀ {U V : X.Opens} (h : V ≤ U) (x : P.M U), η V (P.res h x) = F.res h (η U x)
  /-- The maps on sections respect scalar multiplication by functions. -/
  η_smul : ∀ (U : X.Opens) (r : Γ(X, U)) (x : P.M U), η U (r • x) = r • η U x
  /-- A section in the kernel vanishes on some neighbourhood of each point of its domain. -/
  inj : ∀ (U : X.Opens) (x : P.M U), η U x = 0 → ∀ z ∈ U, ∃ (V : X.Opens) (h : V ≤ U),
    z ∈ V ∧ P.res h x = 0
  /-- Every target section lifts on some neighbourhood of each point of its domain. -/
  surj : ∀ (U : X.Opens) (y : F.M U), ∀ z ∈ U, ∃ (V : X.Opens) (h : V ≤ U) (x : P.M V),
    z ∈ V ∧ η V x = F.res h y

variable {P F : SecMod X}

/-- An ideal of functions on an affine open subset whose radical contains, locally, functions which
do not vanish is the unit ideal. -/
private theorem ideal_eq_top {U : X.Opens} (hU : IsAffineOpen U) (I : Ideal Γ(X, U))
    (h : ∀ z ∈ U, ∃ f : Γ(X, U), z ∈ X.basicOpen f ∧ ∃ n : ℕ, f ^ n ∈ I) : I = ⊤ := by
  have h1 : ⨆ f : {f : Γ(X, U) | ∃ n : ℕ, f ^ n ∈ I}, X.basicOpen (f : Γ(X, U)) = U := by
    refine le_antisymm (iSup_le fun f => X.basicOpen_le _) fun z hz => ?_
    obtain ⟨f, hf, hn⟩ := h z hz
    exact Opens.mem_iSup.mpr ⟨⟨f, hn⟩, hf⟩
  rw [← Ideal.radical_eq_top, ← top_le_iff, ← hU.iSup_basicOpen_eq_self_iff.mp h1, Ideal.span_le]
  exact fun f hf => hf

private theorem injective_of_affine (η : ToSheaf P F) (hP : P.AffLoc) {U : X.Opens}
    (hU : IsAffineOpen U) (x : P.M U) (hx : η.η U x = 0) : x = 0 := by
  let I : Ideal Γ(X, U) :=
    { carrier := {r | r • x = 0}
      zero_mem' := zero_smul _ _
      add_mem' := fun {a b} ha hb => by
        change (a + b) • x = 0
        rw [add_smul, ha, hb, add_zero]
      smul_mem' := fun a b hb => by
        change (a * b) • x = 0
        rw [mul_smul, hb, smul_zero] }
  have h : I = ⊤ := by
    refine ideal_eq_top hU I fun z hz => ?_
    obtain ⟨V, hV, hzV, hxV⟩ := η.inj U x hx z hz
    obtain ⟨f, hf, hzf⟩ := hU.exists_basicOpen_le ⟨z, hzV⟩ hz
    refine ⟨f, hzf, (hP U hU f).inj x ?_⟩
    rw [← P.res_res hV hf, hxV, map_zero]
  have h1 : (1 : Γ(X, U)) ∈ I := h ▸ trivial
  exact (one_smul _ x).symm.trans h1

/-- Given `ToSheaf P F` with `P.AffLoc` and `F.Separated`, a section of `F` over an affine open that
vanishes on a basic open is killed by a power of its defining function. -/
private theorem exists_pow_smul_eq_zero (η : ToSheaf P F) (hP : P.AffLoc) (hF : F.Separated)
    {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) (e : F.M U)
    (he : F.res (X.basicOpen_le f) e = 0) : ∃ m : ℕ, f ^ m • e = 0 := by
  have key : ∃ m : ℕ, ∀ z ∈ (U : Set X), ∃ (V : X.Opens) (h : V ≤ U), z ∈ V ∧
      F.res h (f ^ m • e) = 0 := by
    refine hU.isCompact.induction_on (p := fun s => ∃ m : ℕ, ∀ z ∈ s,
      ∃ (V : X.Opens) (h : V ≤ U), z ∈ V ∧ F.res h (f ^ m • e) = 0) ?_ ?_ ?_ ?_
    · exact ⟨0, fun z hz => hz.elim⟩
    · rintro s t hst ⟨m, hm⟩
      exact ⟨m, fun z hz => hm z (hst hz)⟩
    · rintro s t ⟨m, hm⟩ ⟨n, hn⟩
      refine ⟨m + n, fun z hz => ?_⟩
      rcases hz with hz | hz
      · obtain ⟨V, h, hzV, hV⟩ := hm z hz
        exact ⟨V, h, hzV, by rw [pow_add, mul_comm, mul_smul, F.res_smul, hV, smul_zero]⟩
      · obtain ⟨V, h, hzV, hV⟩ := hn z hz
        exact ⟨V, h, hzV, by rw [pow_add, mul_smul, F.res_smul, hV, smul_zero]⟩
    · intro z hz
      obtain ⟨V, hV, w, hzV, hw⟩ := η.surj U e z hz
      obtain ⟨g, hg, hzg⟩ := hU.exists_basicOpen_le ⟨z, hzV⟩ hz
      let w' := P.res hg w
      have hgU := X.basicOpen_le g
      have hw' : η.η _ w' = F.res hgU e := by rw [η.η_res, hw, F.res_res]
      have hgaff : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
      let f' : Γ(X, X.basicOpen g) := rs hgU f
      have hf' : X.basicOpen f' ≤ X.basicOpen f := by
        have h1 := X.basicOpen_res f (homOfLE hgU).op
        exact h1.le.trans inf_le_right
      have h1 : P.res (X.basicOpen_le f') w' = 0 := by
        refine injective_of_affine η hP (hgaff.basicOpen f') _ ?_
        rw [η.η_res, hw', F.res_res, ← F.res_res (X.basicOpen_le f) hf', he, map_zero]
      obtain ⟨m, hm⟩ := (hP _ hgaff f').inj w' h1
      refine ⟨X.basicOpen g, mem_nhdsWithin_of_mem_nhds ((X.basicOpen g).isOpen.mem_nhds hzg), m,
        fun y hy => ⟨X.basicOpen g, hgU, hy, ?_⟩⟩
      rw [F.res_smul, ← hw', map_pow, ← η.η_smul, hm, map_zero]
  obtain ⟨m, hm⟩ := key
  exact ⟨m, hF U _ hm⟩

/-- **For `ToSheaf P F` with `P.AffLoc` and `F.Separated`, the map on sections over an affine open
subset is surjective.** -/
private theorem surjective_of_affine (η : ToSheaf P F) (hP : P.AffLoc) (hF : F.Separated)
    {U : X.Opens} (hU : IsAffineOpen U) (y : F.M U) : ∃ x, η.η U x = y := by
  let I : Ideal Γ(X, U) :=
    { carrier := {r | ∃ x, η.η U x = r • y}
      zero_mem' := ⟨0, by rw [map_zero, zero_smul]⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨x, hx⟩ := ha
        obtain ⟨x', hx'⟩ := hb
        exact ⟨x + x', by rw [map_add, hx, hx', add_smul]⟩
      smul_mem' := fun a b hb => by
        obtain ⟨x, hx⟩ := hb
        exact ⟨a • x, by rw [η.η_smul, hx, smul_eq_mul, mul_smul]⟩ }
  have h : I = ⊤ := by
    refine ideal_eq_top hU I fun z hz => ?_
    obtain ⟨V, hV, s, hzV, hs⟩ := η.surj U y z hz
    obtain ⟨f, hf, hzf⟩ := hU.exists_basicOpen_le ⟨z, hzV⟩ hz
    obtain ⟨n, x, hx⟩ := (hP U hU f).surj (P.res hf s)
    have h1 : F.res (X.basicOpen_le f) (η.η U x - f ^ n • y) = 0 := by
      rw [map_sub, ← η.η_res, hx, η.η_smul, η.η_res, hs, F.res_res, F.res_smul, map_pow, sub_self]
    obtain ⟨m, hm⟩ := exists_pow_smul_eq_zero η hP hF hU f _ h1
    refine ⟨f, hzf, m + n, f ^ m • x, ?_⟩
    rw [η.η_smul, pow_add, mul_smul, ← sub_eq_zero, ← smul_sub, hm]
  obtain ⟨x, hx⟩ : (1 : Γ(X, U)) ∈ I := h ▸ trivial
  exact ⟨x, hx.trans (one_smul _ y)⟩

private theorem bijective_of_affine (η : ToSheaf P F) (hP : P.AffLoc) (hF : F.Separated)
    {U : X.Opens} (hU : IsAffineOpen U) : Function.Bijective (η.η U) :=
  ⟨(injective_iff_map_eq_zero _).mpr (injective_of_affine η hP hU),
    surjective_of_affine η hP hF hU⟩

/-- Given `ToSheaf P F` with `P.AffLoc` and `F.Separated`, `F` also satisfies `AffLoc`. -/
private theorem affLoc_of_toSheaf (η : ToSheaf P F) (hP : P.AffLoc) (hF : F.Separated) :
    F.AffLoc := by
  intro U hU f
  constructor
  · intro y
    obtain ⟨y, rfl⟩ := surjective_of_affine η hP hF (hU.basicOpen f) y
    obtain ⟨n, x, hx⟩ := (hP U hU f).surj y
    exact ⟨n, η.η U x, by rw [← η.η_res, hx, η.η_smul]⟩
  · exact exists_pow_smul_eq_zero η hP hF hU f

end SecMod

/-! ### Module sheaves -/

/-- The sections of a module sheaf. -/
def secMod (F : X.Modules) : SecMod X where
  M U := Γ(F, U)
  res h := (F.presheaf.map (homOfLE h).op).hom
  res_id {U} x := by
    change F.presheaf.map (𝟙 (op U)) x = x
    rw [F.presheaf.map_id]
    rfl
  res_res h h' x := by
    change (F.presheaf.map (homOfLE h).op ≫ F.presheaf.map (homOfLE h').op) x = _
    rw [← F.presheaf.map_comp]
    rfl
  res_smul h r x := F.map_smul (homOfLE h) r x

private theorem separated_secMod (F : X.Modules) : (secMod F).Separated := by
  intro U x hx
  choose V hV hzV hxV using hx
  have h := TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩ (fun z : U => V z.1 z.2) U
    (fun z => homOfLE (hV z.1 z.2)) (fun z hz => Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hzV z hz⟩)
    (x : Γ(F, U)) (0 : Γ(F, U)) fun z =>
      (hxV z.1 z.2).trans (map_zero (F.presheaf.map (homOfLE (hV z.1 z.2)).op).hom).symm
  exact h

/-- The identification of functions behind the restriction of modules to an affine open subset. -/
private theorem appIso_fromSpec {U : X.Opens} (hU : IsAffineOpen U) (V : (Spec Γ(X, U)).Opens)
    (hV : hU.fromSpec ''ᵁ V ≤ U) :
    (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map V.leTop.op ≫
      (hU.fromSpec.appIso V).inv = X.presheaf.map (homOfLE hV).op := by
  rw [← Category.assoc, Iso.comp_inv_eq, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE,
    Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  rfl

/-- The action of functions on the sections of the restriction to an affine open subset. -/
private theorem smul_fromSpec (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (V : (Spec Γ(X, U)).Opens) (hV : hU.fromSpec ''ᵁ V ≤ U) (r : Γ(X, U))
    (x : Γ(F.restrict hU.fromSpec, V)) :
    (F.restrictAppIso hU.fromSpec V).hom (r • x) =
      rs hV r • (F.restrictAppIso hU.fromSpec V).hom x := by
  rw [Scheme.Modules.smul_Spec_def, Scheme.Modules.smul_restrictAppIso_hom_apply]
  congr 1
  exact congrArg (fun q => q r) (appIso_fromSpec hU V hV)

/-- **Module sheaves with localizing restriction maps are quasi-coherent.** -/
private theorem isQuasicoherent_of_affLoc (F : X.Modules) (hF : (secMod F).AffLoc) :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F := by
  rw [MathlibExt.AlgebraicGeometry.CoherentClosure.isQuasicoherent_iff]
  intro U hU
  rw [MathlibExt.AlgebraicGeometry.AffineVanishing.qc_iff, isQuasicoherent_iff_isIso_fromTildeΓ,
    isIso_fromTildeΓ_iff_isLocalizing]
  intro f
  let G := F.restrict hU.fromSpec
  let j := hU.fromSpec
  have htop : j ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  have hf : j ''ᵁ PrimeSpectrum.basicOpen f = X.basicOpen f := hU.fromSpec_image_basicOpen f
  let S := secMod F
  have hres {V W : X.Opens} (h : V = W) {x y : S.M W} (hxy : S.res h.le x = S.res h.le y) :
      x = y := by
    subst h
    rwa [S.res_id, S.res_id] at hxy
  have hsmul (V : (Spec Γ(X, U)).Opens) (hV : j ''ᵁ V ≤ U) (n : ℕ) (x : Γ(G, V)) :
      (F.restrictAppIso j V).hom (f ^ n • x) = (rs hV f ^ n • (F.restrictAppIso j V).hom x :
        Γ(F, j ''ᵁ V)) := by rw [smul_fromSpec F hU V hV, map_pow]
  have hinj (V : (Spec Γ(X, U)).Opens) {x y : Γ(G, V)}
      (h : (F.restrictAppIso j V).hom x = (F.restrictAppIso j V).hom y) : x = y := h
  have hD : j ''ᵁ PrimeSpectrum.basicOpen f ≤ U := hf.le.trans (X.basicOpen_le f)
  have hDT : j ''ᵁ PrimeSpectrum.basicOpen f ≤ j ''ᵁ ⊤ := hD.trans htop.ge
  refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ (fun (x : Γ(G, PrimeSpectrum.basicOpen f)) =>
    ?_) fun (x : Γ(G, ⊤)) hx => ?_
  · exact G.isUnit_algebraMap_end_of_le_basicOpen f le_rfl
  · let x₀ : S.M (j ''ᵁ PrimeSpectrum.basicOpen f) :=
      (F.restrictAppIso j (PrimeSpectrum.basicOpen f)).hom x
    obtain ⟨n, t, ht⟩ := (hF U hU f).surj (S.res hf.ge x₀)
    let t' : Γ(G, ⊤) := (F.restrictAppIso j ⊤).inv (S.res htop.le t)
    refine ⟨n, t', hinj (PrimeSpectrum.basicOpen f) ((hsmul _ hD n x).trans ?_)⟩
    change rs hD f ^ n • x₀ = S.res hDT (S.res htop.le t)
    refine hres hf.symm ?_
    rw [S.res_smul, map_pow, rs_rs, S.res_res, S.res_res]
    exact ht.symm
  · let x₀ : S.M (j ''ᵁ ⊤) := (F.restrictAppIso j ⊤).hom x
    have hx₀ : S.res hDT x₀ = 0 := hx
    obtain ⟨n, hn⟩ := (hF U hU f).inj (S.res htop.ge x₀) (by
      rw [S.res_res, ← S.res_res hDT hf.ge, hx₀, map_zero])
    refine ⟨n, hinj ⊤ ((hsmul ⊤ htop.le n x).trans ?_)⟩
    change rs htop.le f ^ n • x₀ = 0
    refine hres htop.symm ?_
    rw [S.res_smul, map_pow, rs_rs, rs_id, hn, map_zero]

/-- **A module sheaf satisfying `AffLoc` is acyclic over every affine open subset.** -/
private theorem acy_of_affLoc (F : X.Modules) (hF : (secMod F).AffLoc) {U : X.Opens}
    (hU : IsAffineOpen U) : MathlibExt.AlgebraicGeometry.SectionExt.acy U F :=
  MathlibExt.AlgebraicGeometry.AffineVanishing.acy_of_isAffineOpen F
    (isQuasicoherent_of_affLoc F hF) hU

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Sections of the sheaves of differential forms over affine open subsets

For prime `p`, a scheme `X` over `F_p`, an affine open subset `U` and `q : ℕ`, the sheafification
map on Frobenius-twisted differential `q`-forms over `U` is bijective, and the associated sheaf `F_*
Ω^q` is acyclic over `U` (`forms_bijective`, `forms_acy`).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PrimeFieldDeRham MathlibExt.AlgebraicGeometry.FrobeniusGeometry

namespace MathlibExt.CrystallineComparison.Internal

/-! ### Presheaves of modules -/

section Presheaf

variable {X : Scheme.{0}} (P : PresheafOfModules.{0} X.ringCatSheaf.obj)

/-- The sections of a presheaf of modules. -/
def presMod : SecMod X where
  M U := P.obj (op U)
  mod U := (P.obj (op U)).isModule
  res h := (P.presheaf.map (homOfLE h).op).hom
  res_id {U} x := by
    change P.presheaf.map (𝟙 (op U)) x = x
    rw [P.presheaf.map_id]
    rfl
  res_res h h' x := by
    change (P.presheaf.map (homOfLE h).op ≫ P.presheaf.map (homOfLE h').op) x = _
    rw [← P.presheaf.map_comp]
    rfl
  res_smul h r x := P.map_smul (homOfLE h).op r x

/-- The sheaf associated to a presheaf of modules. -/
abbrev shf : X.Modules := (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P

/-- The unit of sheafification. -/
def unitP :
    P ⟶ (PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).obj (shf P).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P

/-- The unit of sheafification on sections. -/
def unitη (U : X.Opens) : (presMod P).M U →+ (secMod (shf P)).M U :=
  ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf).app (op U)).hom

/-- The unit of sheafification in terms of sections. -/
def toSheafMod : SecMod.ToSheaf (presMod P) (secMod (shf P)) where
  η := unitη P
  η_res h x := NatTrans.naturality_apply
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) (homOfLE h).op x
  η_smul U r x := ((unitP P).app (op U)).hom.map_smul r x
  inj U x hx z hz := by
    have h : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) := inferInstance
    obtain ⟨V, f, hf, hzV⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf)
        (X := op U) x 0 (hx.trans (map_zero _).symm) z hz
    exact ⟨V, leOfHom f, hzV, hf.trans (map_zero _)⟩
  surj U y z hz := by
    have h : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) := inferInstance
    obtain ⟨V, f, ⟨x, hx⟩, hzV⟩ := h.imageSieve_mem (U := U) y z hz
    exact ⟨V, leOfHom f, x, hzV, hx⟩

end Presheaf

/-! ### Differential forms -/

section Forms

variable (p : ℕ) [hp : Fact p.Prime] (X : PrimeFieldScheme p)

open MathlibExt.AlgebraicGeometry.DeligneIllusie (sectionAlgebra)

private theorem affLoc_forms (q : ℕ) : (presMod (formsPresheaf p X q)).AffLoc := by
  intro U hU f
  let _ := sectionAlgebra X U
  let _ := sectionAlgebra X (X.left.basicOpen f)
  have := hU.isLocalization_basicOpen f
  have hst : IsScalarTower (ZMod p) Γ(X.left, U) Γ(X.left, X.left.basicOpen f) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact omega_away (R := Γ(X.left, U)) (R' := Γ(X.left, X.left.basicOpen f)) (K := ZMod p) f
    ((differentials p X).restrictₛₗ (homOfLE (X.left.basicOpen_le f)).op)
    (fun r => PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
      (scalarMap p X) (homOfLE (X.left.basicOpen_le f)).op r) q

/-- The two module structures on differential forms. -/
private theorem frobenius_smul (q : ℕ) (U : X.left.Opens) (r : Γ(X.left, U))
    (x : (presMod (formsPresheaf p X q)).M U) :
    (r • (show (presMod (frobeniusForms p X q)).M U from x) :
      (presMod (frobeniusForms p X q)).M U) =
        (r ^ p • x : (presMod (formsPresheaf p X q)).M U) := by
  rw [← primePowerEndomorphism_apply _ p
    (cast_eq_zero_of_isInCharacteristic (isInCharacteristic_of_over X) U) r]
  rfl

private theorem affLoc_frobeniusForms (q : ℕ) :
    (presMod (frobeniusForms p X q)).AffLoc := fun U hU f =>
  (affLoc_forms p X q U hU f).frob _ (AddEquiv.refl _) (AddEquiv.refl _) (fun _ => rfl) hp.out.pos
    (frobenius_smul p X q U) (frobenius_smul p X q _)
      ((presMod (formsPresheaf p X q)).res_smul (X.left.basicOpen_le f))

/-- The sheaves in the de Rham complex. -/
abbrev fsh (q : ℕ) : X.left.Modules := shf (frobeniusForms p X q)

/-- **For a scheme over `F_p`, sheafification of Frobenius-twisted `q`-forms induces a bijection on
sections over affine opens for every `q : ℕ`.** -/
theorem forms_bijective (q : ℕ) {U : X.left.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (unitη (frobeniusForms p X q) U) :=
  SecMod.bijective_of_affine (toSheafMod (frobeniusForms p X q)) (affLoc_frobeniusForms p X q)
    (separated_secMod _) hU

/-- **For a scheme over `F_p` and `q : ℕ`, the sheaf of Frobenius-twisted differential `q`-forms is
acyclic over affine open subsets.** -/
theorem forms_acy (q : ℕ) {U : X.left.Opens} (hU : IsAffineOpen U) :
    MathlibExt.AlgebraicGeometry.SectionExt.acy U (fsh p X q) :=
  acy_of_affLoc _ (SecMod.affLoc_of_toSheaf (toSheafMod (frobeniusForms p X q))
    (affLoc_frobeniusForms p X q) (separated_secMod _)) hU

end Forms

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Sections of complexes of module sheaves

A `ZCx` is a complex of abelian groups indexed by the integers; `ZCx.up` is the associated complex
of families. For a complex `J` of module sheaves on a scheme, `secZ J U` is the complex of sections
over `U`. A quasi-isomorphism of bounded below complexes of sheaves which are acyclic over `U`
induces a quasi-isomorphism on sections over `U` (`secHom_qi`).
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

namespace MathlibExt.CrystallineComparison.Internal

/-- A complex of abelian groups indexed by the integers. -/
structure ZCx where
  /-- The terms. -/
  M : ℤ → Type u
  /-- Each term is an abelian group. -/
  [grp : ∀ n, AddCommGroup (M n)]
  /-- The differential. -/
  d : ∀ m n : ℤ, m + 1 = n → M m →+ M n
  /-- Consecutive differentials compose to zero. -/
  d_d : ∀ (m n l : ℤ) (h : m + 1 = n) (h' : n + 1 = l) (x : M m), d n l h' (d m n h x) = 0

namespace ZCx

attribute [instance] ZCx.grp

variable (K : ZCx.{u})

/-- The total differential on families. -/
def D : (∀ n, K.M n) →+ (∀ n, K.M n) :=
  AddMonoidHom.mk' (fun x n => K.d (n - 1) n (sub_add_cancel n 1) (x (n - 1))) fun _ _ =>
    funext fun _ => map_add _ _ _

/-- For `m + 1 = n`, the component of the total differential at `n` is the differential of the
component at `m`. -/
theorem D_apply (x : ∀ n, K.M n) {m n : ℤ} (h : m + 1 = n) : K.D x n = K.d m n h (x m) := by
  obtain rfl : m = n - 1 := by omega
  rfl

/-- The families concentrated in a degree. -/
def deg (k : ℤ) : AddSubgroup (∀ n, K.M n) where
  carrier := {x | ∀ n, n ≠ k → x n = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy n hn => by rw [Pi.add_apply, hx n hn, hy n hn, add_zero]
  neg_mem' := fun hx n hn => by rw [Pi.neg_apply, hx n hn, neg_zero]

/-- The complex of families. -/
def up : Gdg.{u} where
  M := ∀ n, K.M n
  d := K.D
  H := K.deg
  d_mem k x hx n hn := by
    have h : x (n - 1) = 0 := hx _ (by omega)
    change K.d (n - 1) n _ (x (n - 1)) = 0
    rw [h, map_zero]
  d_d x := funext fun n => K.d_d _ _ _ (sub_add_cancel _ 1) _ _

variable {K} {K' : ZCx.{v}}

/-- Maps of complexes. -/
structure Hom (K : ZCx.{u}) (K' : ZCx.{v}) where
  /-- The components. -/
  f : ∀ n, K.M n →+ K'.M n
  /-- The component maps commute with the differentials. -/
  f_d : ∀ (m n : ℤ) (h : m + 1 = n) (x : K.M m), f n (K.d m n h x) = K'.d m n h (f m x)

/-- The map of complexes of families. -/
def Hom.up (φ : Hom K K') : Gdg.Hom K.up K'.up where
  f := AddMonoidHom.mk' (fun x n => φ.f n (x n)) fun _ _ => funext fun _ => map_add _ _ _
  f_mem k x hx n hn := by
    have h : x n = 0 := hx n hn
    change φ.f n (x n) = 0
    rw [h, map_zero]
  f_d x := funext fun n => φ.f_d _ _ _ _

/-- A criterion for quasi-isomorphisms in terms of single elements. -/
private theorem Hom.up_qi (φ : Hom K K') (h : ∀ (m : ℤ) (a : K.M (m + 1)) (b : K'.M m),
    K.d (m + 1) (m + 1 + 1) rfl a = 0 → φ.f (m + 1) a = K'.d m (m + 1) rfl b →
      ∃ (x : K.M m) (y : K'.M (m - 1)), K.d m (m + 1) rfl x = a ∧
        φ.f m x = b + K'.d (m - 1) m (sub_add_cancel m 1) y) : φ.up.QI := by
  intro k a ha b hb hda hab
  obtain ⟨x, y, hx, hy⟩ := h k (a (k + 1)) (b k)
    ((K.D_apply a rfl).symm.trans (congrFun hda (k + 1 + 1)))
    ((congrFun hab (k + 1)).trans (K'.D_apply b rfl))
  refine ⟨Pi.single k x, fun _ h => Pi.single_eq_of_ne h _,
    Pi.single (k - 1) y, fun _ h => Pi.single_eq_of_ne h _,
    funext fun n => ?_, funext fun n => ?_⟩
  · by_cases hn : n = k + 1
    · subst hn
      refine (K.D_apply _ rfl).trans ?_
      rw [Pi.single_eq_same, hx]
    · refine (K.D_apply _ (sub_add_cancel n 1)).trans ?_
      rw [Pi.single_eq_of_ne (show n - 1 ≠ k by omega), map_zero]
      exact (ha n hn).symm
  · by_cases hn : n = k
    · subst hn
      refine (congrArg (φ.f n) (Pi.single_eq_same _ _)).trans (hy.trans ?_)
      change _ = b n + K'.D _ n
      rw [K'.D_apply _ (sub_add_cancel n 1), Pi.single_eq_same]
    · refine (congrArg (φ.f n) (Pi.single_eq_of_ne hn x)).trans ((map_zero _).trans ?_)
      change _ = b n + K'.D _ n
      have h1 : b n = 0 := hb n hn
      rw [h1, K'.D_apply _ (sub_add_cancel n 1),
        Pi.single_eq_of_ne (show n - 1 ≠ k - 1 by omega),
        map_zero, add_zero]

end ZCx

/-! ### Sections of complexes of sheaves -/

section Sections

variable {X : Scheme.{0}}

/-- The complex of sections over an open subset. -/
def secZ (J : CochainComplex X.Modules ℤ) (U : X.Opens) : ZCx.{0} where
  M n := Γ(J.X n, U)
  d m n _ := ((J.d m n).app U).hom
  d_d m n l _ _ x := congrArg (fun f : J.X m ⟶ J.X l => f.app U x) (J.d_comp_d m n l)

/-- The restriction of sections. -/
def secRes (J : CochainComplex X.Modules ℤ) {U V : X.Opens} (h : V ≤ U) :
    ZCx.Hom (secZ J U) (secZ J V) where
  f n := ((J.X n).presheaf.map (homOfLE h).op).hom
  f_d m n _ x := (NatTrans.naturality_apply (J.d m n).mapPresheaf (homOfLE h).op x).symm

/-- The map on sections induced by a map of complexes of sheaves. -/
def secHom {J J' : CochainComplex X.Modules ℤ} (φ : J ⟶ J') (U : X.Opens) :
    ZCx.Hom (secZ J U) (secZ J' U) where
  f n := ((φ.f n).app U).hom
  f_d m n _ x := (congrArg (fun f : J.X m ⟶ J'.X n => f.app U x) (φ.comm m n)).symm

open MathlibExt.AlgebraicGeometry.SectionExt

/-- **Sections of exact complexes.** A bounded below exact complex of module sheaves whose terms
are acyclic over `U` remains exact on sections over `U`. -/
private theorem exists_of_exact (K : CochainComplex X.Modules ℤ) (hK : K.Acyclic) (N : ℤ)
    (hN : ∀ n, n < N → IsZero (K.X n)) (U : X.Opens) (hac : ∀ n, acy U (K.X n)) (m n l : ℤ)
    (h : m + 1 = n) (h' : n + 1 = l) (x : Γ(K.X n, U)) (hx : (K.d n l).app U x = 0) :
    ∃ y, (K.d m n).app U y = x := by
  let Z : ℤ → X.Modules := fun n => kernel (K.d n (n + 1))
  let S : ℤ → ShortComplex X.Modules := fun n =>
    ShortComplex.mk (kernel.ι (K.d n (n + 1)))
      (kernel.lift (K.d (n + 1) (n + 1 + 1)) (K.d n (n + 1)) (K.d_comp_d _ _ _)) (by
        rw [← cancel_mono (kernel.ι _), Category.assoc, kernel.lift_ι, kernel.condition, zero_comp])
  have hS (n : ℤ) : (S n).ShortExact := by
    have h1 : Epi (S n).g := by
      have h2 := hK (n + 1)
      rw [K.exactAt_iff' n (n + 1) (n + 1 + 1) (by simp) (by simp),
        ShortComplex.exact_iff_epi_kernel_lift] at h2
      exact h2
    have h2 : Mono (S n).f := inferInstanceAs (Mono (kernel.ι _))
    refine ShortComplex.ShortExact.mk' ?_ h2 h1
    refine (S n).exact_of_f_is_kernel (KernelFork.IsLimit.ofι _ _ (fun g hg => kernel.lift _ g ?_)
      (fun g hg => kernel.lift_ι _ _ _) fun g hg b hb => ?_)
    · have h3 := congrArg (· ≫ kernel.ι (K.d (n + 1) (n + 1 + 1))) hg
      simpa [S] using h3
    · rw [← cancel_mono (kernel.ι _), kernel.lift_ι]
      exact hb
  have hlow (n : ℤ) (hn : n < N) : acy U (Z n) := by
    have h1 : IsZero (Z n) := IsZero.of_mono (kernel.ι (K.d n (n + 1))) (hN n hn)
    intro i _ x
    have h2 : 𝟙 (Z n) = 0 := h1.eq_of_src _ _
    rw [← x.comp_mk₀_id, h2, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
  have hstep (n : ℤ) (hn : acy U (Z n)) : acy U (Z (n + 1)) := fun i hi =>
    van_quot (hS n) (hac n i hi) (hn (i + 1) (by omega))
  have hZ (n : ℤ) : acy U (Z n) := by
    have key (k : ℕ) : acy U (Z (N - 1 + k)) := by
      induction k with
      | zero => exact hlow _ (by push_cast; omega)
      | succ k ih =>
        have h1 : N - 1 + ((k + 1 : ℕ) : ℤ) = N - 1 + k + 1 := by push_cast; ring
        rw [h1]
        exact hstep _ ih
    by_cases hn : n < N
    · exact hlow n hn
    · have h1 : N - 1 + ((n - (N - 1)).toNat : ℤ) = n := by omega
      rw [← h1]
      exact key _
  subst h h'
  let φ : Zf U ⟶ K.X (m + 1) := (secEquiv U _).symm x
  have hφ : φ ≫ K.d (m + 1) (m + 1 + 1) = 0 := by
    apply (secEquiv U _).injective
    rw [secEquiv_comp, Equiv.apply_symm_apply, hx, secEquiv_eq]
    rfl
  let z : Γ(Z (m + 1), U) := secEquiv U _ (kernel.lift _ φ hφ)
  have hz : (kernel.ι (K.d (m + 1) (m + 1 + 1))).app U z = x := by
    rw [← secEquiv_comp, kernel.lift_ι, Equiv.apply_symm_apply]
  obtain ⟨y, hy⟩ := surjective_of_van (hS m) (hZ m 1 le_rfl) z
  refine ⟨y, ?_⟩
  rw [← hz, ← hy]
  have h1 : K.d m (m + 1) = (S m).g ≫ kernel.ι (K.d (m + 1) (m + 1 + 1)) :=
    (kernel.lift_ι _ _ _).symm
  exact congrArg (fun f : K.X m ⟶ K.X (m + 1) => f.app U y) h1

/-- If a complex has the specified mapping-cone structure maps for `φ` and its sections over `U` are
exact, then `φ` induces a quasi-isomorphism on sections over `U`. -/
private theorem secHom_qi_of_cone {J J' K : CochainComplex X.Modules ℤ} (φ : J ⟶ J') (U : X.Opens)
    (inl : ∀ m n : ℤ, n + 1 = m → (J.X m ⟶ K.X n)) (inr : ∀ n, J'.X n ⟶ K.X n)
    (fst : ∀ m n : ℤ, m + 1 = n → (K.X m ⟶ J.X n)) (snd : ∀ n, K.X n ⟶ J'.X n)
    (e1 : ∀ m n h, inl m n h ≫ fst n m h = 𝟙 _) (e2 : ∀ m n h, inl m n h ≫ snd n = 0)
    (e3 : ∀ m n h, inr m ≫ fst m n h = 0) (e4 : ∀ n, inr n ≫ snd n = 𝟙 _)
    (dl : ∀ i j k (h : j + 1 = i) (h' : i + 1 = k),
      inl i j h ≫ K.d j i = φ.f i ≫ inr i - J.d i k ≫ inl k i h')
    (dr : ∀ i j, inr i ≫ K.d i j = J'.d i j ≫ inr j)
    (df : ∀ i j k (h : i + 1 = j) (h' : j + 1 = k),
      K.d i j ≫ fst j k h' = -(fst i j h ≫ J.d j k))
    (ds : ∀ i j (h : i + 1 = j), K.d i j ≫ snd j = fst i j h ≫ φ.f j + snd i ≫ J'.d i j)
    (hex : ∀ (m n l : ℤ) (_ : m + 1 = n) (_ : n + 1 = l) (x : Γ(K.X n, U)),
      (K.d n l).app U x = 0 → ∃ y, (K.d m n).app U y = x) : (secHom φ U).up.QI := by
  refine ZCx.Hom.up_qi _ fun m (a : Γ(J.X (m + 1), U)) (b : Γ(J'.X m, U)) ha hab => ?_
  have ha' : (J.d (m + 1) (m + 1 + 1)).app U a = 0 := ha
  have hab' : (φ.f (m + 1)).app U a = (J'.d m (m + 1)).app U b := hab
  let e : Γ(K.X m, U) := (inl (m + 1) m rfl).app U a - (inr m).app U b
  have he : (K.d m (m + 1)).app U e = 0 := by
    have h1 : (K.d m (m + 1)).app U ((inl (m + 1) m rfl).app U a) =
        (inr (m + 1)).app U ((φ.f (m + 1)).app U a) -
          (inl (m + 1 + 1) (m + 1) rfl).app U ((J.d (m + 1) (m + 1 + 1)).app U a) :=
      congrArg (fun f : J.X (m + 1) ⟶ K.X (m + 1) => f.app U a) (dl (m + 1) m (m + 1 + 1) rfl rfl)
    have h2 : (K.d m (m + 1)).app U ((inr m).app U b) =
        (inr (m + 1)).app U ((J'.d m (m + 1)).app U b) :=
      congrArg (fun f : J'.X m ⟶ K.X (m + 1) => f.app U b) (dr m (m + 1))
    rw [map_sub, h1, h2, ha', hab', map_zero, sub_zero, sub_self]
  obtain ⟨e', he'⟩ := hex (m - 1) m (m + 1) (sub_add_cancel m 1) rfl e he
  let x : Γ(J.X m, U) := (fst (m - 1) m (sub_add_cancel m 1)).app U e'
  let y : Γ(J'.X (m - 1), U) := (snd (m - 1)).app U e'
  have hfe : (fst m (m + 1) rfl).app U e = a := by
    have h1 : (fst m (m + 1) rfl).app U ((inl (m + 1) m rfl).app U a) = a :=
      congrArg (fun f : J.X (m + 1) ⟶ J.X (m + 1) => f.app U a) (e1 (m + 1) m rfl)
    have h2 : (fst m (m + 1) rfl).app U ((inr m).app U b) = 0 :=
      congrArg (fun f : J'.X m ⟶ J.X (m + 1) => f.app U b) (e3 m (m + 1) rfl)
    rw [map_sub, h1, h2, sub_zero]
  have hse : (snd m).app U e = -b := by
    have h1 : (snd m).app U ((inl (m + 1) m rfl).app U a) = 0 :=
      congrArg (fun f : J.X (m + 1) ⟶ J'.X m => f.app U a) (e2 (m + 1) m rfl)
    have h2 : (snd m).app U ((inr m).app U b) = b :=
      congrArg (fun f : J'.X m ⟶ J'.X m => f.app U b) (e4 m)
    rw [map_sub, h1, h2, zero_sub]
  have hx : (J.d m (m + 1)).app U x = -a := by
    have h1 : (fst m (m + 1) rfl).app U ((K.d (m - 1) m).app U e') = -(J.d m (m + 1)).app U x :=
      congrArg (fun f : K.X (m - 1) ⟶ J.X (m + 1) => f.app U e')
        (df (m - 1) m (m + 1) (sub_add_cancel m 1) rfl)
    rw [he', hfe] at h1
    rw [h1, neg_neg]
  have hy : (φ.f m).app U x + (J'.d (m - 1) m).app U y = -b := by
    have h1 : (snd m).app U ((K.d (m - 1) m).app U e') =
        (φ.f m).app U x + (J'.d (m - 1) m).app U y :=
      congrArg (fun f : K.X (m - 1) ⟶ J'.X m => f.app U e') (ds (m - 1) m (sub_add_cancel m 1))
    rw [← h1, he', hse]
  refine ⟨(-x : Γ(J.X m, U)), y, ?_, ?_⟩
  · change (J.d m (m + 1)).app U (-x) = a
    rw [map_neg, hx, neg_neg]
  · change (φ.f m).app U (-x) = b + (J'.d (m - 1) m).app U y
    rw [map_neg, eq_sub_of_add_eq hy]
    abel

/-- **Sections of quasi-isomorphisms.** A quasi-isomorphism between bounded below complexes of
module sheaves with all terms acyclic over `U` induces a quasi-isomorphism on sections over `U`. -/
theorem secHom_qi {J J' : CochainComplex X.Modules ℤ} (φ : J ⟶ J') (hφ : QuasiIso φ) (N : ℤ)
    (hN : ∀ n, n < N → IsZero (J.X n)) (hN' : ∀ n, n < N → IsZero (J'.X n)) (U : X.Opens)
    (hac : ∀ n, acy U (J.X n)) (hac' : ∀ n, acy U (J'.X n)) : (secHom φ U).up.QI := by
  let K := CochainComplex.mappingCone φ
  let fst (n : ℤ) := (CochainComplex.mappingCone.fst φ).1.v n (n + 1) rfl
  let snd (n : ℤ) := (CochainComplex.mappingCone.snd φ).v n n (add_zero n)
  have e5 (n : ℤ) : fst n ≫ (CochainComplex.mappingCone.inl φ).v (n + 1) n (by omega) +
      snd n ≫ (CochainComplex.mappingCone.inr φ).f n = 𝟙 _ :=
    CochainComplex.mappingCone.id_X φ n (n + 1) rfl
  have hK : K.Acyclic := (CochainComplex.quasiIso_iff_acyclic_mappingCone φ).mp hφ
  have hKN (n : ℤ) (hn : n < N - 1) : IsZero (K.X n) := by
    rw [IsZero.iff_id_eq_zero, ← e5 n, (hN (n + 1) (by omega)).eq_of_tgt (fst n) 0,
      (hN' n (by omega)).eq_of_tgt (snd n) 0, zero_comp, zero_comp, add_zero]
  have hKac (n : ℤ) : acy U (K.X n) := by
    intro i hi x
    rw [← x.comp_mk₀_id, ← e5 n, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add,
      ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.mk₀_comp_mk₀,
      ← Abelian.Ext.comp_assoc_of_third_deg_zero, ← Abelian.Ext.comp_assoc_of_third_deg_zero,
      hac (n + 1) i hi (x.comp _ (add_zero i)), hac' n i hi (x.comp _ (add_zero i)),
      Abelian.Ext.zero_comp, Abelian.Ext.zero_comp, add_zero]
  exact secHom_qi_of_cone (K := K) φ U
    (fun m n h => (CochainComplex.mappingCone.inl φ).v m n (by omega))
    (fun n => (CochainComplex.mappingCone.inr φ).f n)
    (fun m n h => (CochainComplex.mappingCone.fst φ).1.v m n h)
    (fun n => (CochainComplex.mappingCone.snd φ).v n n (add_zero n))
    (fun m n h => CochainComplex.mappingCone.inl_v_fst_v φ _ _ _)
    (fun m n h => CochainComplex.mappingCone.inl_v_snd_v φ _ _ _)
    (fun m n h => CochainComplex.mappingCone.inr_f_fst_v φ _ _ _)
    (fun n => CochainComplex.mappingCone.inr_f_snd_v φ _)
    (fun i j k h h' => CochainComplex.mappingCone.inl_v_d φ i j k (by omega) (by omega))
    (fun i j => CochainComplex.mappingCone.inr_f_d φ i j)
    (fun i j k h h' => CochainComplex.mappingCone.d_fst_v φ i j k h h')
    (fun i j h => CochainComplex.mappingCone.d_snd_v φ i j h)
    (exists_of_exact K hK (N - 1) hKN U hKac)

end Sections

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Čech complexes of module sheaves on a scheme

For a finite open cover `U` of a scheme, `W i` is the intersection of the members of a tuple. The
Čech complexes of injective module sheaves are exact in positive degrees (`cech_exact`). For a
complex of injective module sheaves vanishing in negative degrees, global sections are computed by
the total Čech complex (`exists_globalSections`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Finset
open MathlibExt.AlgebraicGeometry.SectionExt

namespace MathlibExt.CrystallineComparison.Internal

variable {X : Scheme.{0}} {I : Type} (U : I → X.Opens)

/-- The intersection of the members of a tuple. -/
def W {a : ℕ} (i : Fin (a + 1) → I) : X.Opens := ⨅ j, U (i j)

/-- A point belongs to the intersection for a tuple exactly when it belongs to the open subset at
every position. -/
theorem mem_W {a : ℕ} {i : Fin (a + 1) → I} {z : X} : z ∈ W U i ↔ ∀ j, z ∈ U (i j) := by
  rw [W, ← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
  rfl

/-- The intersection for a tuple is contained in the intersection for any reindexing of that
tuple. -/
theorem W_le {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) (i : Fin (a + 1) → I) :
    W U i ≤ W U (i ∘ θ) := fun _ hz => (mem_W U).mpr fun j => (mem_W U).mp hz (θ j)

private theorem W_cons {a : ℕ} (k : I) (i : Fin (a + 1) → I) {z : X} (hk : z ∈ U k)
    (hz : z ∈ W U i) : z ∈ W U (Fin.cons k i : Fin (a + 2) → I) := (mem_W U).mpr fun j => by
  refine Fin.cases hk (fun j => ?_) j
  exact (mem_W U).mp hz j

/-! ### Čech differentials -/

section Cech

variable (S : SecMod X)

/-- The Čech differential. -/
private def cechD {a : ℕ} (x : ∀ i : Fin (a + 1) → I, S.M (W U i)) (i : Fin (a + 2) → I) :
    S.M (W U i) :=
  ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) • S.res (W_le U j.succAbove i) (x (i ∘ j.succAbove))

/-- **Exactness in positive Čech degrees after intersection with a member of the cover.** Here `O`
is intersection with `U k`. -/
private theorem cech_contract (k : I) (O : X.Opens → X.Opens)
    (hO : ∀ V z, z ∈ O V ↔ z ∈ U k ∧ z ∈ V) {a : ℕ} (x : ∀ i : Fin (a + 2) → I, S.M (O (W U i)))
    (hO' : ∀ {V V' : X.Opens}, V ≤ V' → O V ≤ O V')
    (hx : ∀ i : Fin (a + 3) → I, ∑ j : Fin (a + 3), (-1 : ℤ) ^ (j : ℕ) •
      S.res (hO' (W_le U j.succAbove i)) (x (i ∘ j.succAbove)) = 0) :
    ∃ y : ∀ i : Fin (a + 1) → I, S.M (O (W U i)), ∀ i : Fin (a + 2) → I,
      ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) •
        S.res (hO' (W_le U j.succAbove i)) (y (i ∘ j.succAbove)) = x i := by
  have hc {b : ℕ} (i : Fin (b + 1) → I) : O (W U i) ≤ O (W U (Fin.cons k i : Fin (b + 2) → I)) :=
    fun z hz => by
      rw [hO] at hz ⊢
      exact ⟨hz.1, W_cons U k i hz.1 hz.2⟩
  refine ⟨fun i => S.res (hc i) (x (Fin.cons k i : Fin (a + 2) → I)), fun i => ?_⟩
  let i' : Fin (a + 3) → I := Fin.cons k i
  have h := congrArg (S.res (hc i)) (hx i')
  have hcongr {i₁ i₂ : Fin (a + 2) → I} (h : i₁ = i₂) (h₁ : O (W U i) ≤ O (W U i₁))
      (h₂ : O (W U i) ≤ O (W U i₂)) : S.res h₁ (x i₁) = S.res h₂ (x i₂) := by
    subst h
    rfl
  rw [map_zero, map_sum, Fin.sum_univ_succ] at h
  have h0 : S.res (hc i) ((-1 : ℤ) ^ ((0 : Fin (a + 3)) : ℕ) •
      S.res (hO' (W_le U (0 : Fin (a + 3)).succAbove i')) (x (i' ∘ (0 : Fin (a + 3)).succAbove))) =
        x i := by
    rw [Fin.val_zero, pow_zero, one_smul, S.res_res]
    refine (hcongr (i₂ := i) (funext fun l => ?_) _ le_rfl).trans (S.res_id _)
    rw [Function.comp_apply, Fin.zero_succAbove]
    rfl
  have h1 (j : Fin (a + 2)) : S.res (hc i) ((-1 : ℤ) ^ (j.succ : ℕ) •
      S.res (hO' (W_le U j.succ.succAbove i')) (x (i' ∘ j.succ.succAbove))) =
        -((-1 : ℤ) ^ (j : ℕ) • S.res (hO' (W_le U j.succAbove i))
          (S.res (hc (i ∘ j.succAbove)) (x (Fin.cons k (i ∘ j.succAbove) : Fin (a + 2) → I)))) := by
    rw [map_zsmul, S.res_res, S.res_res, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    congr 2
    refine hcongr (funext fun l => ?_) _ _
    refine Fin.cases ?_ (fun l => ?_) l
    · rw [Function.comp_apply, Fin.succ_succAbove_zero]
      rfl
    · rw [Function.comp_apply, Fin.succ_succAbove_succ]
      rfl
  rw [h0, sum_congr rfl fun j _ => h1 j, sum_neg_distrib, add_neg_eq_zero] at h
  exact h.symm

end Cech

/-! ### Injective sheaves -/

section Injective

variable [Finite I]

attribute [local instance] Abelian.hasFiniteBiproducts

private theorem app_sum {F G : X.Modules} {J : Type} (s : Finset J) (f : J → (F ⟶ G)) (V : X.Opens)
    (x : Γ(F, V)) : (∑ k ∈ s, f k).app V x = ∑ k ∈ s, (f k).app V x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert k s hk ih => rw [sum_insert hk, sum_insert hk, ← ih]; rfl

/-- An injective module sheaf is a retract of the sum of the targets of a finite family of maps
jointly injective on sections. -/
private theorem exists_retraction_of {F : X.Modules} [Injective F] {J : Type} [Fintype J]
    (G : J → X.Modules) (f : ∀ k, F ⟶ G k)
    (hf : ∀ (V : X.Opens) (x : Γ(F, V)), (∀ k, (f k).app V x = 0) → x = 0) :
    ∃ r : ∀ k, G k ⟶ F, ∑ k, f k ≫ r k = 𝟙 F := by
  let L : F ⟶ ⨁ G := biproduct.lift f
  have hL : Mono L := by
    refine MathlibExt.AlgebraicGeometry.AffineVanishing.mono_of_injective_app L fun V => ?_
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine hf V x fun k => ?_
    have h2 : f k = L ≫ biproduct.π G k := (biproduct.lift_π _ _).symm
    rw [h2]
    exact (congrArg ((biproduct.π G k).app V) hx).trans (map_zero _)
  let r : ⨁ G ⟶ F := Injective.factorThru (𝟙 F) L
  refine ⟨fun k => biproduct.ι G k ≫ r, ?_⟩
  have h2 : L = ∑ k, f k ≫ biproduct.ι G k := biproduct.lift_eq
  have h3 : L ≫ r = 𝟙 F := Injective.comp_factorThru _ _
  rw [← h3, h2, Preadditive.sum_comp]
  exact sum_congr rfl fun k _ => (Category.assoc _ _ _).symm

/-- The unit map from a module sheaf to its cut along a member of the cover. -/
private def cu (F : X.Modules) (k : I) : F ⟶ (cut (U k).ι).obj F := (cutUnit (U k).ι).app F

omit [Finite I] in
private theorem mem_cutO (k : I) (V : X.Opens) (z : X) : z ∈ cutO (U k).ι V ↔ z ∈ U k ∧ z ∈ V := by
  rw [cutO_eq, Scheme.Opens.opensRange_ι]
  rfl

omit [Finite I] in
private theorem cutO_mono (k : I) {V V' : X.Opens} (h : V ≤ V') :
    cutO (U k).ι V ≤ cutO (U k).ι V' :=
  fun z hz => by
    rw [mem_cutO] at hz ⊢
    exact ⟨hz.1, h hz.2⟩

omit [Finite I] in
/-- Naturality of maps of module sheaves for Čech differentials. -/
private theorem app_cechD {F G : X.Modules} (f : F ⟶ G) {a : ℕ}
    (x : ∀ i : Fin (a + 1) → I, Γ(F, W U i)) (i : Fin (a + 2) → I) :
    f.app (W U i) (cechD U (secMod F) x i) =
      cechD U (secMod G) (fun i => f.app (W U i) (x i)) i := by
  refine (map_sum (f.app (W U i)).hom _ _).trans (sum_congr rfl fun j _ => ?_)
  refine (map_zsmul (f.app (W U i)).hom _ _).trans (congrArg _ ?_)
  exact NatTrans.naturality_apply f.mapPresheaf (homOfLE (W_le U j.succAbove i)).op _

/-- **For a finite open cover, the Čech complex of an injective module sheaf is exact in positive
degrees.** -/
private theorem cech_exact (hU : ∀ z : X, ∃ i, z ∈ U i) (F : X.Modules) [Injective F] {a : ℕ}
    (x : ∀ i : Fin (a + 2) → I, Γ(F, W U i))
    (hx : ∀ i : Fin (a + 3) → I, cechD U (secMod F) x i = 0) :
    ∃ y : ∀ i : Fin (a + 1) → I, Γ(F, W U i), ∀ i, cechD U (secMod F) y i = x i := by
  have := Fintype.ofFinite I
  obtain ⟨r, hr⟩ := exists_retraction_of _ (cu U F) fun V x hx => by
    refine separated_secMod F V x fun z hz => ?_
    obtain ⟨k, hk⟩ := hU z
    exact ⟨cutO (U k).ι V, cutO_le _ _, (mem_cutO U k V z).mpr ⟨hk, hz⟩, hx k⟩
  have hy (k : I) : ∃ y : ∀ i : Fin (a + 1) → I, Γ((cut (U k).ι).obj F, W U i),
      ∀ i, cechD U (secMod ((cut (U k).ι).obj F)) y i = (cu U F k).app (W U i) (x i) := by
    refine cech_contract U (secMod F) k (cutO (U k).ι) (mem_cutO U k)
      (fun i => (cu U F k).app (W U i) (x i)) (fun h => cutO_mono U k h) fun i => ?_
    have h := app_cechD U (cu U F k) x i
    rw [hx i] at h
    exact h.symm.trans (map_zero _)
  choose y hy using hy
  refine ⟨fun i => ∑ k, (r k).app (W U i) (y k i), fun i => ?_⟩
  have h1 : cechD U (secMod F) (fun i => ∑ k, (r k).app (W U i) (y k i)) i =
      ∑ k, cechD U (secMod F) (fun i => (r k).app (W U i) (y k i)) i := by
    have h2 (j : Fin (a + 2)) : (-1 : ℤ) ^ (j : ℕ) • (secMod F).res (W_le U j.succAbove i)
        (∑ k, (r k).app (W U (i ∘ j.succAbove)) (y k (i ∘ j.succAbove))) =
          ∑ k, (-1 : ℤ) ^ (j : ℕ) • (secMod F).res (W_le U j.succAbove i)
            ((r k).app (W U (i ∘ j.succAbove)) (y k (i ∘ j.succAbove))) :=
      (congrArg _ (map_sum ((secMod F).res (W_le U j.succAbove i)) _ _)).trans smul_sum
    exact (sum_congr rfl fun j _ => h2 j).trans sum_comm
  refine h1.trans ?_
  have h3 (k : I) : cechD U (secMod F) (fun i => (r k).app (W U i) (y k i)) i =
      (cu U F k ≫ r k).app (W U i) (x i) := by
    rw [← app_cechD, hy]
    rfl
  exact (sum_congr rfl fun k _ => h3 k).trans ((app_sum univ _ _ _).symm.trans
    (congrArg (fun f : F ⟶ F => f.app (W U i) (x i)) hr))

end Injective

/-! ### Global sections -/

section Global

private theorem cechD_zero_apply (S : SecMod X) (x : ∀ i : Fin (0 + 1) → I, S.M (W U i))
    (i : Fin 2 → I) :
    cechD U S x i = S.res (W_le U (fun _ : Fin (0 + 1) => (1 : Fin 2)) i) (x (i ∘ fun _ => 1)) -
      S.res (W_le U (fun _ : Fin (0 + 1) => (0 : Fin 2)) i) (x (i ∘ fun _ => 0)) := by
  have hcongr {θ θ' : Fin (0 + 1) → Fin 2} (h : θ = θ') : S.res (W_le U θ i) (x (i ∘ θ)) =
      S.res (W_le U θ' i) (x (i ∘ θ')) := by
    subst h
    rfl
  rw [cechD, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_one_smul, ← sub_eq_add_neg]
  congr 1
  · exact hcongr (by decide)
  · exact hcongr (by decide)

/-- **Gluing.** -/
private theorem cech_glue (hU : ∀ z : X, ∃ i, z ∈ U i) (F : X.Modules)
    (x : ∀ i : Fin (0 + 1) → I, Γ(F, W U i))
    (hx : ∀ i : Fin 2 → I, cechD U (secMod F) x i = 0) :
    ∃ y : Γ(F, ⊤), ∀ i, (secMod F).res le_top y = x i := by
  let S := secMod F
  let V : I → X.Opens := fun k => W U fun _ : Fin (0 + 1) => k
  obtain ⟨y, hy, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨F.presheaf, F.isSheaf⟩ V ⊤
    (fun k => homOfLE le_top) (fun z _ => by
      obtain ⟨k, hk⟩ := hU z
      exact Opens.mem_iSup.mpr ⟨k, (mem_W U).mpr fun _ => hk⟩) (fun k => x fun _ => k) fun k l => by
        let i : Fin 2 → I := ![k, l]
        have h := sub_eq_zero.mp ((cechD_zero_apply U S x i).symm.trans (hx i))
        have hle : V k ⊓ V l ≤ W U i := fun z hz => (mem_W U).mpr fun j => by
          refine Fin.cases ((mem_W U).mp hz.1 0) (fun j => ?_) j
          rw [Subsingleton.elim j 0]
          exact (mem_W U).mp hz.2 0
        have h1 := ((S.res_res _ hle _).symm.trans (congrArg (S.res hle) h)).trans
          (S.res_res _ hle _)
        exact h1.symm
  refine ⟨y, fun i => ?_⟩
  have h : i = fun _ => i 0 := funext fun j => congrArg i (Fin.ext (by omega))
  have h1 := hy (i 0)
  revert h1
  generalize i 0 = k at h
  subst h
  exact id

variable (J : CochainComplex X.Modules ℤ)

/-- The complexes of sections over the intersections of the members of tuples. -/
def cechCg : Gdg.Cg.{0} I where
  G i := (secZ J (W U i)).up
  m θ i := (secRes J (W_le U θ i)).up
  m_id _ x := funext fun n => (secMod (J.X n)).res_id (x n)
  m_comp θ η i x := funext fun n => (secMod (J.X n)).res_res (W_le U η (i ∘ θ)) (W_le U θ i) (x n)

private theorem cechCg_cd {a : ℕ} (x : ∀ i : Fin (a + 1) → I, ∀ n, Γ(J.X n, W U i))
    (i : Fin (a + 2) → I) (n : ℤ) :
    (cechCg U J).cd a x i n = cechD U (secMod (J.X n)) (fun i => x i n) i := by
  refine (congrFun ((cechCg U J).cd_apply a x i) n).trans ?_
  exact (Finset.sum_apply n _ _)

/-- The restriction of global sections. -/
private def globalRes : Gdg.Hom (secZ J ⊤).up ((cechCg U J).seq.col 0) where
  f := AddMonoidHom.mk' (fun x i => (secRes J (le_top : W U i ≤ ⊤)).up.f x) fun x y =>
    funext fun i => map_add (secRes J (le_top : W U i ≤ ⊤)).up.f x y
  f_mem k x hx i := (secRes J (le_top : W U i ≤ ⊤)).up.f_mem k x hx
  f_d x := funext fun i => by
    refine ((secRes J (le_top : W U i ≤ ⊤)).up.f_d x).trans ?_
    change _ = ((-1) ^ 0 : ℤˣ) • (secZ J (W U i)).up.d _
    rw [pow_zero, one_smul]
    rfl

/-- **For a finite open cover and a complex of injective module sheaves vanishing in negative
degrees, there exists a quasi-isomorphism from global sections to the total Čech complex.** -/
theorem exists_globalSections [Finite I] (hU : ∀ z : X, ∃ i, z ∈ U i)
    (hJ : ∀ n, Injective (J.X n)) (hJ0 : ∀ n, n < 0 → IsZero (J.X n)) :
    ∃ φ : Gdg.Hom (secZ J ⊤).up (cechCg U J).seq.tot, φ.QI := by
  refine Gdg.Seq.qi_augment (S := (cechCg U J).seq) _ (globalRes U J) (fun x => ?_) (fun x hx => ?_)
    (fun k y hy h => ?_) (fun a k y hy h => ?_) fun k => ⟨k.toNat, fun a ha x hx => ?_⟩
  · refine funext fun i => funext fun n => (cechCg_cd U J _ i n).trans ?_
    refine (cechD_zero_apply U _ _ i).trans (sub_eq_zero.mpr ?_)
    exact ((secMod (J.X n)).res_res _ _ _).trans ((secMod (J.X n)).res_res _ _ _).symm
  · refine funext fun n => separated_secMod (J.X n) ⊤ (x n) fun z _ => ?_
    obtain ⟨k, hk⟩ := hU z
    exact ⟨W U fun _ : Fin (0 + 1) => k, le_top, (mem_W U).mpr fun _ => hk,
      congrFun (congrFun hx fun _ => k) n⟩
  · have hy' (n : ℤ) (hn : n ≠ k) (i : Fin (0 + 1) → I) : y i n = 0 := hy i n hn
    have h1 (n : ℤ) : ∃ x : Γ(J.X n, ⊤), (∀ i, (secMod (J.X n)).res le_top x = y i n) ∧
        (n ≠ k → x = 0) := by
      by_cases hn : n = k
      · obtain ⟨x, hx⟩ := cech_glue U hU (J.X n) (fun i => y i n) fun i =>
          (cechCg_cd U J y i n).symm.trans (congrFun (congrFun h i) n)
        exact ⟨x, hx, fun h => absurd hn h⟩
      · exact ⟨0, fun i => (map_zero _).trans (hy' n hn i).symm, fun _ => rfl⟩
    choose x hx hx0 using h1
    exact ⟨x, hx0, funext fun i => funext fun n => hx n i⟩
  · have hy' (n : ℤ) (hn : n ≠ k) (i : Fin (a + 2) → I) : y i n = 0 := hy i n hn
    have h1 (n : ℤ) : ∃ x : ∀ i : Fin (a + 1) → I, Γ(J.X n, W U i),
        (∀ i, cechD U (secMod (J.X n)) x i = y i n) ∧ (n ≠ k → ∀ i, x i = 0) := by
      by_cases hn : n = k
      · have := hJ n
        obtain ⟨x, hx⟩ := cech_exact U hU (J.X n) (fun i => y i n) fun i =>
          (cechCg_cd U J y i n).symm.trans (congrFun (congrFun h i) n)
        exact ⟨x, hx, fun h => absurd hn h⟩
      · refine ⟨fun _ => 0, fun i => ?_, fun _ _ => rfl⟩
        refine Eq.trans ?_ (hy' n hn i).symm
        refine sum_eq_zero fun j _ => ?_
        exact (congrArg _ (map_zero _)).trans (smul_zero _)
    choose x hx hx0 using h1
    exact ⟨fun i n => x n i, fun i n hn => hx0 n hn i, funext fun i => funext fun n =>
      (cechCg_cd U J (fun i n => x n i) i n).trans (hx n i)⟩
  · refine funext fun i => funext fun n => ?_
    by_cases hn : n = k - a
    · have h1 : IsZero (J.X n) := hJ0 n (by omega)
      have h2 : 𝟙 (J.X n) = 0 := h1.eq_of_src _ _
      exact congrArg (fun f : J.X n ⟶ J.X n => f.app (W U i) (x i n)) h2
    · exact hx i n hn

end Global

end MathlibExt.CrystallineComparison.Internal

end
