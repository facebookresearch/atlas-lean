/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.TorTorsion
import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic

open CategoryTheory Limits MonoidalCategory ModuleCat.TorTorsion
open scoped TensorProduct

noncomputable section

private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev k := ModuleCat.of ℤ (ZMod 2)
private abbrev T := Tor (ModuleCat.{0} ℤ) 1

-- The rational group is torsion-free without being free of finite rank over the integers.
example (n : ℕ) (M : ModuleCat.{0} ℤ) :
    IsZero (((Tor (ModuleCat ℤ) (n + 1)).obj M).obj (ModuleCat.of ℤ ℚ)) ∧
      IsZero (((Tor (ModuleCat ℤ) (n + 1)).obj (ModuleCat.of ℤ ℚ)).obj M) :=
  ⟨isZero_of_torsionFree M _ (.inr (inferInstanceAs (Module.IsTorsionFree ℤ ℚ))) n,
    isZero_of_torsionFree _ M (.inl (inferInstanceAs (Module.IsTorsionFree ℤ ℚ))) n⟩

-- Independently see that Tor₁(ℤ/2,ℤ/2) is nonzero. Otherwise multiplication by two on
-- (ℤ/2)⊗ℤ would be injective by the exact sequence, but it is zero on a nonzero module.
private abbrev presentation : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (2 • 𝟙 Z) (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap) (by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
    change (Int.castAddHom (ZMod 2)) ((2 : ℕ) • (a : ℤ)) = 0
    rw [map_nsmul]; exact ZModModule.char_nsmul_eq_zero 2 _)

private lemma row_exact : presentation.ShortExact := ModuleCat.shortComplex_shortExact _ (by
  change Function.Exact (fun z : ℤ ↦ (2 : ℤ) * z) (fun a : ℤ ↦ (a : ZMod 2))
  intro a; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact exists_congr fun _ ↦ eq_comm) (by
  intro a b h; change (2 : ℤ) * a = 2 * b at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h)
  (by change Function.Surjective (fun a : ℤ ↦ (a : ZMod 2)); exact ZMod.intCast_surjective)

private lemma modTwo_nonzero : ¬IsZero ((T.obj k).obj k) := by
  let F := (tensoringLeft (ModuleCat ℤ)).obj k
  intro hz
  obtain ⟨_, he⟩ := LeftDerivedDelta.LDexact_A F 0 presentation row_exact
  have hm : Mono ((F.leftDerived 0).map presentation.f) := he.mono_g (hz.eq_of_src _ _)
  let e := F.leftDerivedZeroIsoSelf
  have hnat := e.inv.naturality presentation.f
  have : Mono (e.inv.app Z ≫ (F.leftDerived 0).map presentation.f) := inferInstance
  have : Mono (F.map presentation.f) := mono_of_mono_fac hnat
  have z : F.map presentation.f = 0 := by
    apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro x a
    change x ⊗ₜ[ℤ] ((2 : ℕ) • (a : ℤ)) = 0
    rw [← TensorProduct.smul_tmul, ZModModule.char_nsmul_eq_zero 2 (x : ZMod 2),
      TensorProduct.zero_tmul]
  have hz' : IsZero (F.obj Z) := (IsZero.iff_id_eq_zero _).mpr (by
    rw [← cancel_mono (F.map presentation.f), z]; simp)
  have h := (hz'.of_iso (ρ_ k).symm).eq_of_src (𝟙 k) 0
  exact (by decide : (1 : ZMod 2) ≠ 0) (ConcreteCategory.congr_hom h (1 : ZMod 2))

-- For the mixed group ℤ ⊕ ℤ/2 the map from the two torsion subgroups is not a zero-to-zero
-- isomorphism. Simultaneous projection onto the two ℤ/2 summands is split epic on Tor.
private abbrev mixed := ModuleCat.of ℤ (ℤ × ZMod 2)
private def projection : mixed ⟶ k := ModuleCat.ofHom (LinearMap.snd ℤ ℤ (ZMod 2))
private def sectionMap : k ⟶ mixed := ModuleCat.ofHom (LinearMap.inr ℤ ℤ (ZMod 2))

example : (torsionPartsIso (R := ℤ) 0).hom.app (mixed, mixed) ≠ 0 := by
  let B := Functor.uncurry.obj T
  have hr : sectionMap ≫ projection = 𝟙 k := rfl
  let i : (k, k) ⟶ (mixed, mixed) := (sectionMap, sectionMap)
  let p : (mixed, mixed) ⟶ (k, k) := (projection, projection)
  have hprod : i ≫ p = 𝟙 (k, k) := Prod.ext hr hr
  have hs : B.map i ≫ B.map p = 𝟙 _ := by
    rw [← B.map_comp, hprod, B.map_id]
  intro h
  let e := (torsionPartsIso (R := ℤ) 0).app (mixed, mixed)
  have hz : IsZero (B.obj (mixed, mixed)) := (IsZero.iff_id_eq_zero _).mpr (by
    rw [← e.inv_hom_id, show e.hom = 0 from h, comp_zero])
  exact modTwo_nonzero ((IsZero.iff_id_eq_zero _).mpr (by
    change 𝟙 (B.obj (k, k)) = 0
    rw [← hs, hz.eq_of_src (B.map p) 0, comp_zero]))

-- Killing the free summand really changes the endomorphism of the mixed group, yet it acts as
-- the identity on Tor₁ in the first variable, for every second argument, including the mixed one.
example (N : ModuleCat.{0} ℤ) :
    let r := projection ≫ sectionMap
    r ≠ 𝟙 mixed ∧ (T.map r).app N = 𝟙 ((T.obj mixed).obj N) := by
  intro r
  constructor
  · intro hr
    have hh := ConcreteCategory.congr_hom hr ((1 : ℤ), (0 : ZMod 2))
    exact (by decide : (0 : ℤ) ≠ 1) (congrArg Prod.fst hh)
  · let j : (torsionPart ℤ).obj mixed ⟶ mixed := inclusion.app mixed
    have hij : j ≫ r = j := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change ((0 : ℤ), x.val.2) = x.val
      obtain ⟨a, ha⟩ := x.prop
      have hz : (a : ℤ) * x.val.1 = 0 := congrArg Prod.fst ha
      exact Prod.ext ((mul_eq_zero.mp hz).resolve_left (nonZeroDivisors.coe_ne_zero a)).symm rfl
    have : IsIso ((T.map j).app N) := (isIso_inclusion mixed N 0).1
    apply (cancel_epi ((T.map j).app N)).mp
    rw [Category.comp_id, ← NatTrans.comp_app, ← T.map_comp, hij]

-- The positive-degree hypothesis matters: the torsion of ℤ vanishes, whereas its degree-zero
-- Tor with the regular coefficient is isomorphic to ℤ, by the tensor unitor.
example : ¬IsIso (((Tor (ModuleCat ℤ) 0).obj Z).map (inclusion.app Z)) := by
  let F := (tensoringLeft (ModuleCat ℤ)).obj Z
  have hz : IsZero ((torsionPart ℤ).obj Z) := (IsZero.iff_id_eq_zero _).mpr (by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext
    have hbot := Submodule.isTorsionFree_iff_torsion_eq_bot.mp
      (inferInstance : Module.IsTorsionFree ℤ ℤ)
    exact (show Submodule.torsion ℤ ℤ ≤ ⊥ from hbot.le) x.prop)
  intro h
  let e : (F.leftDerived 0).obj ((torsionPart ℤ).obj Z) ≅ (F.leftDerived 0).obj Z :=
    @asIso _ _ _ _ ((F.leftDerived 0).map (inclusion.app Z)) h
  let u := e ≪≫ F.leftDerivedZeroIsoSelf.app Z ≪≫ (ρ_ Z)
  have hz' := ((F.leftDerived 0).map_isZero hz).of_iso u.symm
  exact (by decide : (1 : ℤ) ≠ 0) (ConcreteCategory.congr_hom (hz'.eq_of_src (𝟙 Z) 0) (1 : ℤ))

end
