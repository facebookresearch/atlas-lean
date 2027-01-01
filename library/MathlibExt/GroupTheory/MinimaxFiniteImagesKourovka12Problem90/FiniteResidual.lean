/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90.SectionBounds
public import MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90.VirtualFlags
public import Mathlib.GroupTheory.Nilpotent

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Transfer of a nilpotence law through finite images

On each residual derived layer the additive characters into an algebraic closure of `ℚ`
form a finite-dimensional space. They detect the layer modulo torsion. Vanishing of
products of differences on the dual therefore controls iterated commutators up to finite
torsion, which we avoid by passing to a smaller finite-index subgroup.
-/

open MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted
open Subgroup

namespace MathlibExt.GroupTheory.Minimax

variable {G H : Type} [Group G] [Group H]

private def powers (G : Type) [Group G] (e : ℕ) : Subgroup G :=
  closure (Set.range fun g : G ↦ g ^ e)

private def word (G : Type) [Group G] (e c : ℕ) : Subgroup G :=
  (⁅powers G e, powers G e⁆ : Subgroup G).lowerCentralSeries c

private theorem mapPowers (f : G →* H) (hf : Function.Surjective f) (e : ℕ) :
    (powers G e).map f = powers H e := by
  unfold powers
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨f g, (map_pow f g e).symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨g, rfl⟩ := hf h
    exact ⟨_, ⟨g, rfl⟩, map_pow f g e⟩

private instance powersNormal (e : ℕ) : (powers G e).Normal :=
  normal_iff_map_conj_eq.mpr fun g ↦ mapPowers _ (MulAut.conj g).surjective e

private theorem wordMap (f : G →* H) (hf : Function.Surjective f) (e c : ℕ) :
    (word G e c).map f = word H e c := by
  rw [word, map_lowerCentralSeries, map_commutator, mapPowers f hf, word]

open scoped IsMulCommutative in
private theorem finiteExponent [Group.FG G] {e : ℕ} (he : e ≠ 0)
    (h : ∀ g : G, g ^ e = 1) (n : ℕ) (hn : Subgroup.derivedSeries G n = ⊥) : Finite G := by
  induction n generalizing G with
  | zero =>
    rw [Subgroup.derivedSeries_zero] at hn
    have : Subsingleton G := ⟨fun x y ↦ by
      have ha := (eq_bot_iff_forall _).mp hn
      exact (ha x (mem_top _)).trans (ha y (mem_top _)).symm⟩
    infer_instance
  | succ n ih =>
    let N := Subgroup.derivedSeries G n
    let q := QuotientGroup.mk' N
    have hq := QuotientGroup.mk'_surjective N
    have : Finite (G ⧸ N) := by
      apply ih
      · intro x
        obtain ⟨g, rfl⟩ := hq x
        rw [← map_pow, h, map_one]
      · rw [← Subgroup.map_derivedSeries_eq hq, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have hi : N.FiniteIndex := finiteIndex_iff_finite_quotient.mpr inferInstance
    have : IsMulCommutative N := commutator_self_eq_bot_iff.mp hn
    refine (finite_iff_finite_and_finiteIndex N).mpr ⟨?_, hi⟩
    exact CommGroup.finite_of_fg_isMulTorsion N fun x ↦
      isOfFinOrder_iff_pow_eq_one.mpr ⟨e, Nat.pos_of_ne_zero he, Subtype.ext (h x)⟩

private abbrev K := AlgebraicClosure ℚ

private theorem finiteDual {A : Type} [CommGroup A] (h : IsMinimax A) :
    FiniteDimensional K (Additive A →+ K) := by
  obtain ⟨F, hF, ht, -⟩ := divisibleQuotient h
  obtain ⟨s, hs, hfin⟩ := (Subgroup.fg_iff _).mp hF
  have : Finite s := hfin.to_subtype
  let ev : (Additive A →+ K) →ₗ[K] (s → K) := {
    toFun f x := f (Additive.ofMul x.val)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  apply FiniteDimensional.of_injective ev
  intro f g he
  have hfg : Set.EqOn (f.toMultiplicativeRight : A →* Multiplicative K) g.toMultiplicativeRight s :=
    fun x hx ↦ congrFun he ⟨x, hx⟩
  have hc := MonoidHom.eqOn_closure hfg
  rw [hs] at hc
  apply AddMonoidHom.ext
  intro x
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht (QuotientGroup.mk' F x.toMul))
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
  apply (nsmul_right_inj hn.ne').mp
  rw [← map_nsmul, ← map_nsmul]
  exact hc hx

private theorem torsion_of_dual_zero {A : Type} [CommGroup A] (x : A)
    (h : ∀ f : Additive A →+ K, f (Additive.ofMul x) = 0) : IsOfFinOrder x := by
  by_contra hx
  let y := Additive.ofMul x
  have hi : Function.Injective (zmultiplesHom _ y) :=
    injective_zsmul_iff_not_isOfFinAddOrder.mpr hx
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible K).extension_property_addMonoidHom _ hi
    (Int.castAddHom K)
  have he := DFunLike.congr_fun hf (1 : ℤ)
  simp [y, h f] at he

private noncomputable def dualAction (A : Subgroup G) [A.Normal] :
    G →* (Additive A →+ K) ≃ₗ[K] (Additive A →+ K) := by
  let C : G →* MulAut A := MulAut.conjNormal
  let T : G →* Module.End K (Additive A →+ K) := {
    toFun g := {
      toFun f := f.comp (C g⁻¹).toMonoidHom.toAdditive
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    map_one' := by
      apply LinearMap.ext
      intro f
      apply AddMonoidHom.ext
      intro x
      change f (Additive.ofMul (C (1 : G)⁻¹ x.toMul)) = f x
      rw [inv_one, map_one]; rfl
    map_mul' g h := by
      apply LinearMap.ext
      intro f
      apply AddMonoidHom.ext
      intro x
      change f (Additive.ofMul (C (g * h)⁻¹ x.toMul)) =
        f (Additive.ofMul (C h⁻¹ (C g⁻¹ x.toMul)))
      rw [mul_inv_rev, map_mul]; rfl }
  exact (LinearMap.GeneralLinearGroup.generalLinearEquiv K _).toMonoidHom.comp T.toHomUnits

private theorem kill (A : Subgroup G) [A.Normal]
    (D J : Subgroup G) (hd : D ≤ ⁅J, J⁆) (c : ℕ) (hc : D.lowerCentralSeries c ≤ A)
    (n : ℕ) (f : Additive A →+ K) (hf : Vanishes (dualAction A) ⁅J, J⁆ n f) :
    D.lowerCentralSeries (c + n) ≤ f.toMultiplicativeRight.ker.map A.subtype := by
  induction n generalizing f with
  | zero =>
    have he : f = 0 := hf
    subst f
    exact fun x hx ↦ ⟨⟨x, hc hx⟩, rfl, rfl⟩
  | succ n ih =>
    rw [← Nat.add_assoc, lowerCentralSeries_succ, commutator_comm, commutator_le]
    intro g hg x hx
    obtain ⟨a, ha, rfl⟩ := ih _ (hf g⁻¹ ((⁅J, J⁆ : Subgroup G).inv_mem (hd hg))) hx
    let C : G →* MulAut A := MulAut.conjNormal
    change f (Additive.ofMul (C (g⁻¹)⁻¹ a)) - f (Additive.ofMul a) = 0 at ha
    rw [inv_inv] at ha
    refine ⟨C g a * a⁻¹, ?_, rfl⟩
    change f (Additive.ofMul (C g a) + -Additive.ofMul a) = 0
    rw [map_add, map_neg, ← sub_eq_add_neg, ha]

open scoped IsMulCommutative in
private theorem avoidTorsion [Group.ResiduallyFinite G] (A : Subgroup G)
    [IsMulCommutative A] (hA : IsMinimax A) :
    ∃ L : Subgroup G, L.FiniteIndex ∧ ∀ x : A, IsOfFinOrder x → (x : G) ∈ L → x = 1 := by
  let T := CommGroup.torsion A
  have : Finite T := finiteTorsion hA
  let X := {x : T // x ≠ 1}
  have h (x : X) : ∃ N : FiniteIndexNormalSubgroup G, (x.val.val : G) ∉ N :=
    Group.exists_finiteIndexNormalSubgroup_notMem _ fun he ↦ x.property
      (Subtype.ext (Subtype.ext he))
  choose N hN using h
  refine ⟨⨅ x, (N x).toSubgroup, finiteIndex_iInf fun _ ↦ inferInstance, ?_⟩
  intro x hx hL
  by_contra hne
  let y : X := ⟨⟨x, hx⟩, fun he ↦ hne (congrArg Subtype.val he)⟩
  exact hN y ((mem_iInf.mp hL) y)

open scoped IsMulCommutative in
private theorem actionStep [Group.FG G] [Group.IsSolvable G] [Group.ResiduallyFinite G]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] (hA : IsMinimax A) :
    ∃ (J : Subgroup G) (n : ℕ), J.FiniteIndex ∧ ∀ D : Subgroup G, D ≤ ⁅J, J⁆ →
      ∀ c, D.lowerCentralSeries c ≤ A → D.lowerCentralSeries (c + n) = ⊥ := by
  have := finiteDual hA
  obtain ⟨J, n, hJ, h⟩ := virtualFlags (dualAction A)
  obtain ⟨L, hL, hdis⟩ := avoidTorsion A hA
  refine ⟨J ⊓ L, n, inferInstance, ?_⟩
  intro D hD c hc
  have hd : D ≤ ⁅J, J⁆ := hD.trans (commutator_mono inf_le_left inf_le_left)
  have hdl : D ≤ L := hD.trans (commutator_le_self _ |>.trans inf_le_right)
  refine (eq_bot_iff_forall _).mpr fun x hx ↦ ?_
  have hxa := hc (D.lowerCentralSeries_antitone (Nat.le_add_right c n) hx)
  let a : A := ⟨x, hxa⟩
  have ht : IsOfFinOrder a := by
    apply torsion_of_dual_zero
    intro f
    obtain ⟨y, hy, he⟩ := kill A D J hd c hc n f (h f) hx
    have he' : y = a := Subtype.ext he
    exact he' ▸ (show f (Additive.ofMul y) = 0 from hy)
  exact congrArg Subtype.val (hdis a ht (hdl (D.lowerCentralSeries_le_self _ hx)))

private theorem layerStep [Group.FG G] [Group.IsSolvable G] (h : IsMinimax G) (i : ℕ) :
    ∃ (J : Subgroup G) (n : ℕ), J.FiniteIndex ∧ ∀ (D : Subgroup G), D ≤ ⁅J, J⁆ →
      ∀ c, D.lowerCentralSeries c ≤ residualTerm G i →
        D.lowerCentralSeries (c + n) ≤ residualTerm G (i + 1) := by
  let q := QuotientGroup.mk' (residualTerm G (i + 1))
  have := quotientRF G (i + 1)
  obtain ⟨J, n, hJ, hstep⟩ := actionStep (layer G i) (minimaxLayer h i)
  refine ⟨J.comap q, n, inferInstance, ?_⟩
  intro D hd c hc
  have hdq : D.map q ≤ ⁅J, J⁆ := by
    apply (map_mono hd).trans
    rw [map_commutator]
    exact commutator_mono (map_comap_le _ _) (map_comap_le _ _)
  have hcq : (D.map q).lowerCentralSeries c ≤ layer G i := by
    rw [← map_lowerCentralSeries]
    exact map_mono hc
  have he := hstep _ hdq c hcq
  rw [← map_lowerCentralSeries, Subgroup.map_eq_bot_iff, show q.ker = _ from
    QuotientGroup.ker_mk' _] at he
  exact he

private theorem powerLaw [Group.FG G] [Group.IsSolvable G] (h : IsMinimax G) :
    ∃ e c : ℕ, e ≠ 0 ∧ ∀ (Q : Type) [Group Q] [Finite Q] (f : G →* Q),
      Function.Surjective f → word Q e c = ⊥ := by
  obtain ⟨l, hl⟩ := Group.IsSolvable.solvable (G := G)
  have reach (i : ℕ) : ∃ (J : Subgroup G) (c : ℕ), J.FiniteIndex ∧
      ∀ D : Subgroup G, D ≤ ⁅J, J⁆ → D.lowerCentralSeries c ≤ residualTerm G i := by
    induction i with
    | zero =>
      refine ⟨⊤, 0, inferInstance, fun D _ ↦ ?_⟩
      simp [residualTerm]
    | succ i ih =>
      obtain ⟨J, c, hJ, hD⟩ := ih
      obtain ⟨K, n, hK, hstep⟩ := layerStep h i
      refine ⟨J ⊓ K, c + n, inferInstance, fun D hd ↦ ?_⟩
      exact hstep D (hd.trans (commutator_mono inf_le_right inf_le_right)) c
        (hD D (hd.trans (commutator_mono inf_le_left inf_le_left)))
  obtain ⟨J, c, hJ, hD⟩ := reach l
  let e := J.normalCore.index
  have hp : powers G e ≤ J := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨g, rfl⟩
    exact J.normalCore_le (J.normalCore.pow_index_mem g)
  refine ⟨e, c, index_ne_zero, ?_⟩
  intro Q _ _ f hf
  have hw : word G e c ≤ residualTerm G l := hD _ (commutator_mono hp hp)
  apply eq_bot_iff.mpr
  rw [← wordMap f hf]
  apply (map_mono hw).trans
  rw [mapResidualTerm _ hf, ← Subgroup.map_derivedSeries_eq hf, hl, Subgroup.map_bot]

private theorem trivial_of_finite_images [Group.ResiduallyFinite H] (S : Subgroup H)
    (h : ∀ (Q : Type) [Group Q] [Finite Q] (f : H →* Q), Function.Surjective f → S.map f = ⊥) :
    S = ⊥ := by
  refine (eq_bot_iff_forall S).mpr fun x hx ↦ Group.eq_one_of_forall_finiteIndexNormalSubgroup x ?_
  intro N
  have hN := (Subgroup.map_eq_bot_iff S).mp (h _ _ (QuotientGroup.mk'_surjective N.toSubgroup))
  rw [QuotientGroup.ker_mk'] at hN
  exact hN hx

/-- If all finite images of a finitely generated residually finite group occur as images of
a finitely generated soluble minimax group, a finite-index normal subgroup has nilpotent
derived subgroup, and all finite images have uniformly bounded elementary sections. -/
public theorem transfer [Group.FG G] [Group.IsSolvable G] (h : IsMinimax G)
    [Group.FG H] [Group.ResiduallyFinite H]
    (himages : ∀ (Q : Type) [Group Q] [Finite Q] (f : H →* Q), Function.Surjective f →
      ∃ g : G →* Q, Function.Surjective g) :
    (∃ r, FiniteSectionBound H r) ∧
      ∃ U : Subgroup H, U.Normal ∧ U.FiniteIndex ∧ Group.IsNilpotent (_root_.commutator U) := by
  obtain ⟨r, hr⟩ := sectionBounds h
  refine ⟨⟨r, ?_⟩, ?_⟩
  · intro Q _ _ f hf
    obtain ⟨g, hg⟩ := himages Q f hf
    exact hr Q g hg
  obtain ⟨l, hl⟩ := Group.IsSolvable.solvable (G := G)
  have hlH : Subgroup.derivedSeries H l = ⊥ := by
    apply trivial_of_finite_images
    intro Q _ _ f hf
    obtain ⟨g, hg⟩ := himages Q f hf
    rw [Subgroup.map_derivedSeries_eq hf, ← Subgroup.map_derivedSeries_eq hg, hl, Subgroup.map_bot]
  obtain ⟨e, c, he, hw⟩ := powerLaw h
  have hwH : word H e c = ⊥ := by
    apply trivial_of_finite_images
    intro Q _ _ f hf
    obtain ⟨g, hg⟩ := himages Q f hf
    rw [wordMap _ hf, hw Q g hg]
  let U := powers H e
  refine ⟨U, inferInstance, finiteIndex_iff_finite_quotient.mpr ?_, ?_⟩
  · have hq := QuotientGroup.mk'_surjective U
    apply finiteExponent he _ l
    · rw [← Subgroup.map_derivedSeries_eq hq, hlH, Subgroup.map_bot]
    · intro x
      obtain ⟨y, rfl⟩ := hq x
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact subset_closure ⟨y, rfl⟩
  · apply isNilpotent_of_lowerCentralSeries_eq_bot (n := c)
    apply map_injective U.subtype_injective
    rw [map_lowerCentralSeries, map_subtype_commutator, Subgroup.map_bot]
    exact hwH

end MathlibExt.GroupTheory.Minimax
