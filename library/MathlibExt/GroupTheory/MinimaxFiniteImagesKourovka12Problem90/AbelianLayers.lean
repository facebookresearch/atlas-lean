/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90.Series
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.Torsion
import MathlibExt.GroupTheory.FiniteAbelian.Torsion
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Order.Prod.Lex.Basic

/-! # Finitely generated subgroups of abelian minimax groups -/

open MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted
open Subgroup

namespace MathlibExt.GroupTheory.Minimax

variable {A B : Type} [CommGroup A] [CommGroup B]

private theorem minKernel (f : A →* B) (hk : HasMinCondition f.ker) (hb : HasMinCondition B) :
    HasMinCondition A := by
  let F : Subgroup A → Subgroup B × Subgroup f.ker :=
    fun S ↦ (S.map f, S.subgroupOf f.ker)
  have : WellFoundedLT (Subgroup f.ker) := hk
  have : WellFoundedLT (Subgroup B) := hb
  refine (InvImage.wf F wellFounded_lt).mono fun S T h ↦ ?_
  refine lt_of_le_not_ge ⟨map_mono h.le, comap_mono h.le⟩ fun he ↦ h.not_ge ?_
  intro x hx
  obtain ⟨y, hy, heq⟩ := he.1 (mem_map_of_mem f hx)
  have hyx : y⁻¹ * x ∈ f.ker := by simp [MonoidHom.mem_ker, heq]
  have hz : y⁻¹ * x ∈ S := he.2 (show (⟨_, hyx⟩ : f.ker) ∈ T.subgroupOf f.ker from
    T.mul_mem (T.inv_mem (h.le hy)) hx)
  simpa using S.mul_mem hy hz

private theorem minExtension (N : Subgroup A) (hN : HasMinCondition N)
    (hq : HasMinCondition (A ⧸ N)) : HasMinCondition A := by
  apply minKernel (QuotientGroup.mk' N) _ hq
  rwa [QuotientGroup.ker_mk']

private theorem liftFG (f : A →* B) (hf : Function.Surjective f) [Group.FG B] :
    ∃ L : Subgroup A, L.FG ∧ L.map f = ⊤ := by
  obtain ⟨s, hs, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG B)
  choose t ht using hf
  refine ⟨closure (t '' s), (fg_iff _).mpr ⟨_, rfl, hfin.image t⟩, ?_⟩
  rw [MonoidHom.map_closure, Set.image_image]
  simpa only [ht, Set.image_id'] using hs

private theorem fgMap {S : Subgroup A} (h : S.FG) (f : A →* B) : (S.map f).FG := by
  have := (Group.fg_iff_subgroup_fg _).mpr h
  exact (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective (f.subgroupMap_surjective S))

private def Core (A : Type) [CommGroup A] : Prop :=
  ∃ F : Subgroup A, F.FG ∧ HasMinCondition (A ⧸ F)

private theorem coreMap (h : Core A) (f : A →* B) (hf : Function.Surjective f) : Core B := by
  obtain ⟨F, hF, hm⟩ := h
  have hs := (QuotientGroup.mk'_surjective (F.map f)).comp hf
  refine ⟨_, fgMap hF f, minImage hm _ (QuotientGroup.lift_surjective_of_surjective _
    ((QuotientGroup.mk' (F.map f)).comp f) hs ?_)⟩
  intro x hx
  exact (QuotientGroup.eq_one_iff _).mpr (mem_map_of_mem f hx)

private theorem coreExtension (N : Subgroup A) (hN : Core N)
    (h : HasMaxCondition (A ⧸ N) ∨ HasMinCondition (A ⧸ N)) : Core A := by
  obtain ⟨F, hF, hm⟩ := hN
  have aux : ∃ L : Subgroup A, L.FG ∧ HasMinCondition (A ⧸ (N ⊔ L)) := by
    rcases h with h | h
    · have := Group.fg_def.mpr (h ⊤)
      obtain ⟨L, hL, he⟩ := liftFG _ (QuotientGroup.mk'_surjective N)
      have htop : N ⊔ L = ⊤ := by
        rw [sup_comm, ← QuotientGroup.ker_mk' N, ← comap_map_eq, he, Subgroup.comap_top]
      refine ⟨L, hL, ?_⟩
      have : Subsingleton (A ⧸ (N ⊔ L)) := by
        rw [htop]
        exact QuotientGroup.subsingleton_quotient_top
      exact (show WellFoundedLT (Subgroup (A ⧸ (N ⊔ L))) by infer_instance)
    · refine ⟨⊥, .bot, ?_⟩
      let e := QuotientGroup.quotientMulEquivOfEq (show N = N ⊔ ⊥ by simp)
      exact minImage h e.toMonoidHom e.surjective
  obtain ⟨L, hL, hq⟩ := aux
  let M := F.map N.subtype ⊔ L
  let q := QuotientGroup.mk' M
  refine ⟨M, (fgMap hF _).sup hL, minExtension (N.map q) ?_ ?_⟩
  · apply minImage hm _ (QuotientGroup.lift_surjective_of_surjective F (q.subgroupMap N)
      (q.subgroupMap_surjective N) _)
    intro x hx
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff _).mpr (mem_sup_left (mem_map_of_mem N.subtype hx))
  · have he : N ⊔ M = N ⊔ L := by
      unfold M
      rw [← sup_assoc, sup_eq_left.mpr (map_subtype_le F)]
    let e₀ := QuotientGroup.quotientMulEquivOfEq he.symm
    have ht := minImage hq e₀.toMonoidHom e₀.surjective
    let e := (QuotientGroup.quotientQuotientEquivQuotient M (N ⊔ M) le_sup_right).symm
    have heq := minImage ht e.toMonoidHom e.surjective
    have hx : (N ⊔ M).map q = N.map q := by
      rw [Subgroup.map_sup, show M.map q = ⊥ from (Subgroup.map_eq_bot_iff _).mpr <| by
        rw [show q.ker = M from QuotientGroup.ker_mk' _], sup_eq_left.mpr bot_le]
    exact minImage heq (QuotientGroup.quotientMulEquivOfEq hx).toMonoidHom
      (QuotientGroup.quotientMulEquivOfEq hx).surjective

private theorem core (h : IsMinimax A) : Core A := by
  obtain ⟨n, S, h0, hn, hS⟩ := h
  have hs (i : Fin (n + 1)) : Core (S i) := by
    induction i using Fin.induction with
    | zero =>
      have : Finite (S 0) := by rw [h0]; infer_instance
      exact ⟨⊥, .bot, (show WellFoundedLT (Subgroup (S 0 ⧸ (⊥ : Subgroup (S 0)))) by
        infer_instance)⟩
    | succ i ih =>
      obtain ⟨hle, _, h⟩ := hS i
      let e := (subgroupOfEquivOfLe hle).symm
      exact coreExtension _ (coreMap ih e.toMonoidHom e.surjective) h
  have htop := hs (Fin.last n)
  rw [hn] at htop
  exact coreMap htop (Subgroup.topEquiv (G := A)).toMonoidHom Subgroup.topEquiv.surjective

private theorem minFinite [Group.ResiduallyFinite A] (h : HasMinCondition A) : Finite A := by
  have hw : WellFoundedLT (Subgroup A) := h
  obtain ⟨S, hi, hmin⟩ := wellFounded_lt.has_min {S : Subgroup A | S.FiniteIndex}
    ⟨⊤, inferInstanceAs (⊤ : Subgroup A).FiniteIndex⟩
  have hS : S.FiniteIndex := hi
  suffices S = ⊥ from finiteIndex_bot_iff.mp (this ▸ hS)
  refine (eq_bot_iff_forall _).mpr fun x hx ↦ ?_
  by_contra hn
  obtain ⟨N, hN, hxN⟩ := Group.residuallyFinite_iff_exists_finiteIndex.mp inferInstance x hn
  exact hmin (S ⊓ N) (inferInstanceAs (S ⊓ N).FiniteIndex)
    (lt_of_le_not_ge inf_le_left fun hle ↦ hxN (hle hx).2)

private theorem finite_of_bounded (h : HasMinCondition A) {n : ℕ} (hn : 0 < n)
    (he : ∀ a : A, a ^ n = 1) : Finite A := by
  have : Group.ResiduallyFinite A := by
    apply Group.residuallyFinite_iff_exists_finiteIndex.mpr
    intro x hx
    obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
      (show Additive.ofMul x ≠ 0 from hx)
    change Additive A →+ AddCircle (1 : ℚ) at c
    let f := c.toMultiplicativeRight
    have : Finite f.range := by
      let T := {u : AddCircle (1 : ℚ) | n • u = 0}
      have : Finite T := (AddCircle.finite_torsion (1 : ℚ) hn).to_subtype
      have hr (y : f.range) : y.val.toAdd ∈ T := by
        obtain ⟨y, a, rfl⟩ := y
        change n • c (Additive.ofMul a) = 0
        rw [← map_nsmul]
        exact (congrArg c (show n • Additive.ofMul a = 0 from he a)).trans (map_zero c)
      exact Finite.of_injective (fun y ↦ (⟨_, hr y⟩ : T)) fun x y e ↦
        Subtype.ext (congrArg (fun t : T ↦ Multiplicative.ofAdd t.val) e)
    exact ⟨f.ker, finiteIndex_ker f, hc⟩
  exact minFinite h

private theorem minTorsion (h : HasMinCondition A) : IsMulTorsion A := by
  intro x
  by_contra hx
  have hw : WellFoundedLT (Subgroup A) := h
  obtain ⟨_, ⟨y, hy, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    {S : Subgroup A | ∃ y : A, ¬IsOfFinOrder y ∧ S = zpowers y} ⟨_, x, hx, rfl⟩
  have hy2 : ¬IsOfFinOrder (y ^ 2) := fun h ↦ hy (h.of_pow (by decide))
  apply hmin _ ⟨_, hy2, rfl⟩
  refine lt_of_le_not_ge (zpowers_le.mpr (npow_mem_zpowers _ _)) fun hle ↦ ?_
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hle (mem_zpowers y))
  have he : y ^ ((2 : ℤ) * k) = y ^ (1 : ℤ) := by rw [zpow_mul, zpow_ofNat, hk, zpow_one]
  have := injective_zpow_iff_not_isOfFinOrder.mpr hy he
  omega

private theorem divisiblePart (h : HasMinCondition A) :
    ∃ D : Subgroup A, Finite (A ⧸ D) ∧ ∀ m : ℕ, 0 < m → ∀ x ∈ D, ∃ y : A, y ^ m = x := by
  have hw : WellFoundedLT (Subgroup A) := h
  let P (n : ℕ) := (powMonoidHom (α := A) n).range
  obtain ⟨_, ⟨n, hn, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    {S : Subgroup A | ∃ n : ℕ, 0 < n ∧ S = P n} ⟨_, 1, Nat.one_pos, rfl⟩
  refine ⟨P n, ?_, ?_⟩
  · apply finite_of_bounded (minImage h _ (QuotientGroup.mk'_surjective _)) hn
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (P n) x
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨x, rfl⟩
  · intro m hm x hx
    have hle : P (n * m) ≤ P n := by
      rintro _ ⟨y, rfl⟩
      exact ⟨y ^ m, by simp [pow_mul, Nat.mul_comm n m]⟩
    have he := hle.eq_of_not_lt fun hl ↦ hmin _ ⟨_, Nat.mul_pos hn hm, rfl⟩ hl
    obtain ⟨y, hy⟩ := (show x ∈ P (n * m) from he.symm ▸ hx)
    exact ⟨y ^ n, by rw [← pow_mul]; exact hy⟩

/-- An abelian minimax group has a finitely generated subgroup with torsion divisible quotient. -/
public theorem divisibleQuotient (h : IsMinimax A) :
    ∃ F : Subgroup A, F.FG ∧ IsMulTorsion (A ⧸ F) ∧
      ∀ n : ℕ, 0 < n → Function.Surjective (fun a : A ⧸ F ↦ a ^ n) := by
  obtain ⟨F, hF, hm⟩ := core h
  obtain ⟨D, hD, hd⟩ := divisiblePart hm
  let q := QuotientGroup.mk' F
  let p := (QuotientGroup.mk' D).comp q
  obtain ⟨L, hL, hl⟩ := liftFG p ((QuotientGroup.mk'_surjective D).comp
    (QuotientGroup.mk'_surjective F))
  let v := QuotientGroup.mk' (F ⊔ L)
  have hv : F ≤ v.ker := by rw [show v.ker = F ⊔ L from QuotientGroup.ker_mk' _]; exact le_sup_left
  let u := QuotientGroup.lift F v hv
  have hu : Function.Surjective u := QuotientGroup.lift_surjective_of_surjective _ _
    (QuotientGroup.mk'_surjective _) hv
  refine ⟨F ⊔ L, hF.sup hL, ?_, ?_⟩
  · intro x
    obtain ⟨x, rfl⟩ := hu x
    obtain ⟨m, hm', hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (minTorsion hm x)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm', by rw [← map_pow, hx, map_one]⟩
  intro n hn x
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (F ⊔ L) x
  obtain ⟨y, hy, he⟩ := (show p x ∈ L.map p by rw [hl]; exact mem_top _)
  have hx : q y⁻¹ * q x ∈ D := by
    rw [map_inv]
    exact QuotientGroup.eq.mp he
  obtain ⟨z, hz⟩ := hd n hn _ hx
  refine ⟨u z, ?_⟩
  change u z ^ n = v x
  rw [← map_pow, hz, map_mul, show u (q y⁻¹) = v y⁻¹ from rfl, map_inv,
    show v y = 1 from (QuotientGroup.eq_one_iff y).mpr (mem_sup_right hy), inv_one, one_mul]
  rfl

/-- Residual finiteness forces the torsion of an abelian minimax group to be finite. -/
public theorem finiteTorsion [Group.ResiduallyFinite A] (h : IsMinimax A) :
    Finite (CommGroup.torsion A) := by
  obtain ⟨F, hF, hq⟩ := core h
  have := (Group.fg_iff_subgroup_fg _).mpr hF
  let T := CommGroup.torsion A
  let f := (QuotientGroup.mk' F).comp T.subtype
  have hf (x : f.ker) : x.val.val ∈ F := (QuotientGroup.eq_one_iff _).mp x.property
  let g : f.ker → F := fun x ↦ ⟨_, hf x⟩
  have hg (x : f.ker) : Additive.ofMul (g x) ∈ AddCommGroup.torsion (Additive F) :=
    (Function.Injective.isOfFinOrder_iff F.subtype_injective).mp x.val.property
  have := AddCommGroup.finite_torsion_of_fg (Additive F)
  have : Finite f.ker := Finite.of_injective
    (fun x ↦ (⟨_, hg x⟩ : AddCommGroup.torsion (Additive F)))
    (fun x y e ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val.toMul.val) e)))
  exact minFinite (minKernel f (show WellFoundedLT (Subgroup f.ker) by infer_instance) hq)

end MathlibExt.GroupTheory.Minimax
