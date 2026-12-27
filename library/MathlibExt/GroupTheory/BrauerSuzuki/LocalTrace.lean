/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Basic.Complex.Basic
import MathlibExt.GroupTheory.SpecificGroups.QuaternionInvolution
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination

/-! # Local trace on a generalized quaternion Sylow subgroup

Only elements of order four can fuse outside their Sylow conjugacy classes. The character
vanishes on all such elements.
-/

namespace BrauerSuzuki

open QuaternionGroup Subgroup

variable {G : Type*} [Group G] [Finite G]

-- Except at order four, the order determines a unique subgroup of the rotations.
private theorem same_zpowers {m : ℕ} [NeZero m] (P : Sylow 2 G)
    (e : (P : Subgroup G) ≃* QuaternionGroup m) (x y : P) (hx : orderOf x ≠ 4)
    (hy : orderOf y = orderOf x) : zpowers (y : G) = zpowers (x : G) := by
  let C := zpowers (e.symm (a 1) : G)
  have hC (z : P) (hz : orderOf z ≠ 4) : zpowers (z : G) ≤ C := by
    apply zpowers_le.mpr
    rw [← e.orderOf_eq] at hz
    cases h : e z with
    | xa i => exact (hz (h ▸ orderOf_xa i)).elim
    | a i =>
      have he : z = e.symm (a 1) ^ i.val := by
        apply e.injective
        rw [h, map_pow, e.apply_symm_apply, a_one_pow, ZMod.natCast_zmod_val]
      rw [he, Subgroup.coe_pow]
      exact C.pow_mem (mem_zpowers _) _
  have hyC := hC y (hy ▸ hx)
  have hxC := hC x hx
  rw [← map_subgroupOf_eq_of_le hyC, ← map_subgroupOf_eq_of_le hxC]
  congr 1
  apply IsCyclic.subgroup_eq_iff_card_eq.mpr
  rw [Nat.card_congr (subgroupOfEquivOfLe hyC).toEquiv,
    Nat.card_congr (subgroupOfEquivOfLe hxC).toEquiv, Nat.card_zpowers, Nat.card_zpowers,
    orderOf_coe, orderOf_coe, hy]

-- The automorphisms of a cyclic 2-group form a 2-group, so the image of a Sylow
-- subgroup of its normalizer already realizes every conjugation on it.
private theorem fusion (P : Sylow 2 G) (x y : P) (hxy : IsConj (x : G) (y : G))
    (h : ∀ z : P, orderOf z = orderOf x → zpowers (z : G) = zpowers (x : G)) : IsConj x y := by
  let H := zpowers (x : G)
  have hN (g : G) (hg : g * x * g⁻¹ ∈ (P : Subgroup G)) : g ∈ normalizer (H : Set G) := by
    rw [mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
    apply h ⟨_, hg⟩
    rw [orderOf_mk, ← MulAut.conj_apply, MulEquiv.orderOf_eq, orderOf_coe]
  have hP : (P : Subgroup G) ≤ normalizer (H : Set G) := fun g hg ↦
    hN g (mul_mem (mul_mem hg x.property) (inv_mem hg))
  have hA : IsPGroup 2 (MulAut H) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp P.isPGroup x
    apply IsPGroup.iff_card.mpr
    rw [IsCyclic.card_mulAut, Nat.card_zpowers, orderOf_coe, hk]
    cases k with
    | zero => exact ⟨0, by simp⟩
    | succ k => exact ⟨k, by simp [Nat.totient_prime_pow_succ Nat.prime_two]⟩
  let f := H.normalizerMonoidHom
  let S := (P.subtype hP).mapSurjective f.rangeRestrict_surjective
  have hS : ⊤ ≤ (S : Subgroup f.range) :=
    S.maximal_isPGroup.le_of_ge ((hA.to_subgroup f.range).to_subgroup ⊤) le_top
  obtain ⟨g, hg⟩ := isConj_iff.mp hxy
  let u : normalizer (H : Set G) := ⟨g, hN g (hg ▸ y.property)⟩
  have hu : f.rangeRestrict u ∈ (S : Subgroup f.range) := hS (mem_top _)
  obtain ⟨v, hv, he⟩ := mem_map.mp hu
  refine isConj_iff.mpr ⟨⟨v, hv⟩, Subtype.ext ?_⟩
  have he' : f v = f u := congrArg Subtype.val he
  exact (congrArg (fun a : MulAut H ↦ (a ⟨x, mem_zpowers _⟩ : G)) he').trans hg

open ZMod (stdAddChar)

section Matrices

variable (m : ℕ) [NeZero m]

private theorem half_turn : stdAddChar (m : ZMod (2 * m)) = -1 := by
  have hs : (m : ZMod (2 * m)) + m = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have hsq : stdAddChar (m : ZMod (2 * m)) ^ 2 = 1 := by
    rw [sq, ← AddChar.map_add_eq_mul, hs, AddChar.map_zero_eq_one]
  refine (sq_eq_one_iff.mp hsq).resolve_left fun h ↦ ?_
  rw [← (stdAddChar (N := 2 * m)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff,
    ZMod.natCast_eq_zero_iff] at h
  have hm := NeZero.pos m
  have := Nat.le_of_dvd hm h
  omega

-- Rotations act diagonally, and the other generator interchanges the eigenspaces
-- with a minus sign so that its square is the half-turn.
private noncomputable def matrices : QuaternionGroup m →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun
    | a i => !![stdAddChar i, 0; 0, stdAddChar (-i)]
    | xa i => !![0, -stdAddChar (-i); stdAddChar i, 0]
  map_one' := by simp only [one_def, neg_zero, AddChar.map_zero_eq_one, Matrix.one_fin_two]
  map_mul' := by
    have hn : stdAddChar (-(m : ZMod (2 * m))) = -1 := by
      rw [AddChar.map_neg_eq_inv, half_turn, inv_neg, inv_one]
    rintro (i | i) (j | j) <;>
      simp [sub_eq_add_neg, AddChar.map_add_eq_mul, half_turn, hn, mul_comm]

/-- `Matrix.trace_fin_two_of` on a rotation gives the sum of its two diagonal entries. -/
private theorem trace_a (i : ZMod (2 * m)) :
    (matrices m (a i)).trace = stdAddChar i + stdAddChar (-i) :=
  Matrix.trace_fin_two_of _ _ _ _

private theorem trace_range (x : QuaternionGroup m) :
    ∃ r : ℝ, (matrices m x).trace = (r : ℂ) ∧ -2 ≤ r ∧ r ≤ 2 := by
  cases x with
  | xa i => exact ⟨0, by simp [matrices], by norm_num, by norm_num⟩
  | a i =>
    have hn : ‖stdAddChar i‖ = 1 := Circle.norm_coe _
    obtain ⟨hl, hu⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans hn.le)
    refine ⟨2 * (stdAddChar i).re, ?_, by linarith, by linarith⟩
    rw [trace_a, AddChar.map_neg_eq_inv, Complex.inv_eq_conj hn, Complex.add_conj]

private theorem trace_two (x : QuaternionGroup m) : (matrices m x).trace = 2 ↔ x = 1 := by
  cases x with
  | xa i => simp [matrices, one_def, -a_zero]
  | a i =>
    rw [trace_a, one_def, a.injEq]
    constructor
    · intro h
      have hprod : stdAddChar i * stdAddChar (-i) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      apply ZMod.injective_stdAddChar
      rw [AddChar.map_zero_eq_one, ← sub_eq_zero, ← sq_eq_zero_iff]
      linear_combination stdAddChar i * h - hprod
    · rintro rfl
      norm_num

private theorem trace_zero {k : ℕ} (x : QuaternionGroup (2 ^ k)) :
    (matrices (2 ^ k) x).trace = 0 ↔ orderOf x = 4 := by
  cases x with
  | xa i => simp [matrices]
  | a i =>
    have hsq : orderOf (a i) = 4 ↔ orderOf (a i ^ 2) = 2 := by
      constructor
      · intro h
        rw [orderOf_pow, h]
        decide
      · intro h
        obtain ⟨h1, h2⟩ := orderOf_eq_prime_iff.mp h
        rw [← pow_mul] at h1
        exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h1
    rw [trace_a, hsq, orderOf_eq_two_iff_eq_half_turn, sq, a_mul_a, a_one_pow, a.injEq,
      add_eq_zero_iff_eq_neg, ← neg_one_mul (stdAddChar (-i)), ← half_turn (2 ^ k),
      ← AddChar.map_add_eq_mul, ZMod.injective_stdAddChar.eq_iff, ← sub_eq_add_neg,
      eq_sub_iff_add_eq]

private theorem trace_neg {k : ℕ} (t : QuaternionGroup (2 ^ k)) (ht : orderOf t = 2)
    (x : QuaternionGroup (2 ^ k)) :
    (matrices (2 ^ k) (t * x)).trace = -(matrices (2 ^ k) x).trace := by
  have hm : matrices (2 ^ k) t = -1 := by
    rw [(orderOf_eq_two_iff_eq_half_turn t).mp ht, a_one_pow]
    simp [matrices, AddChar.map_neg_eq_inv, half_turn, Matrix.one_fin_two, -Nat.cast_pow]
  rw [map_mul, hm, neg_one_mul, Matrix.trace_neg]

end Matrices

/-- Let `G` be finite and `P` a Sylow 2-subgroup isomorphic to `QuaternionGroup (2 ^ (n - 2))`
for a natural number `n`. This includes the cyclic group of order four when `n ≤ 2`.
There is a two-dimensional complex representation of `P` whose character is constant on
`G`-conjugate elements of `P`, is real in `[-2, 2]`, and takes the values `2`, `-2`, and `0`
precisely at elements of order one, two, and four, respectively. Left multiplication by any
involution in `P` negates the character. -/
public theorem local_trace (n : ℕ) (P : Sylow 2 G)
    (hquat : Nonempty ((P : Subgroup G) ≃* QuaternionGroup (2 ^ (n - 2)))) :
    ∃ ρ : Representation ℂ P (Fin 2 → ℂ),
      (∀ x y : P, IsConj (x : G) (y : G) → ρ.character x = ρ.character y) ∧
      (∀ x : P, ∃ r : ℝ, ρ.character x = (r : ℂ) ∧ -2 ≤ r ∧ r ≤ 2) ∧
      (∀ x : P, ρ.character x = 2 ↔ x = 1) ∧
      (∀ x : P, ρ.character x = -2 ↔ orderOf x = 2) ∧
      (∀ x : P, ρ.character x = 0 ↔ orderOf x = 4) ∧
      (∀ t : P, orderOf t = 2 → ∀ x : P, ρ.character (t * x) = -ρ.character x) := by
  obtain ⟨e⟩ := hquat
  let ρ : Representation ℂ P (Fin 2 → ℂ) :=
    Matrix.toLinAlgEquiv'.toMonoidHom.comp ((matrices (2 ^ (n - 2))).comp e.toMonoidHom)
  have hρ (x : P) : ρ.character x = (matrices (2 ^ (n - 2)) (e x)).trace :=
    Matrix.trace_toLin'_eq _
  have hzero (x : P) : ρ.character x = 0 ↔ orderOf x = 4 := by
    rw [hρ, trace_zero, e.orderOf_eq]
  refine ⟨ρ, ?_, ?_, ?_, ?_, hzero, ?_⟩
  · intro x y hxy
    by_cases hx : orderOf x = 4
    · have hy : orderOf y = 4 := by
        obtain ⟨g, hg⟩ := isConj_iff.mp hxy
        rw [← orderOf_coe, ← hg, ← MulAut.conj_apply, MulEquiv.orderOf_eq, orderOf_coe, hx]
      rw [(hzero x).mpr hx, (hzero y).mpr hy]
    · obtain ⟨g, rfl⟩ := isConj_iff.mp (fusion P x y hxy (same_zpowers P e x · hx))
      exact (ρ.char_conj x g).symm
  · intro x
    rw [hρ]
    exact trace_range _ _
  · intro x
    rw [hρ, trace_two, e.map_eq_one_iff]
  · intro x
    let t : QuaternionGroup (2 ^ (n - 2)) := a 1 ^ (2 ^ (n - 2))
    have ht : orderOf t = 2 := (orderOf_eq_two_iff_eq_half_turn t).mpr rfl
    rw [hρ, ← neg_inj, neg_neg, ← trace_neg t ht, trace_two, mul_eq_one_iff_inv_eq,
      inv_eq_self_of_orderOf_eq_two ht, ← e.orderOf_eq, orderOf_eq_two_iff_eq_half_turn]
    exact eq_comm
  · intro t ht x
    rw [hρ, map_mul, hρ]
    exact trace_neg _ ((e.orderOf_eq t).trans ht) _

/-- In a finite generalized quaternion group, any subgroup in which all elements are
killed by the fourth power has at most eight elements. -/
public theorem card_le_eight {m : ℕ} [NeZero m] (Q : Subgroup (QuaternionGroup m))
    (hq : ∀ x : Q, x ^ 4 = 1) : Nat.card Q ≤ 8 := by
  let C := Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup m)
  have hi : C.index = 2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := C))
    rw [C.index_mul_card, Nat.card_zpowers, QuaternionGroup.orderOf_a_one,
      Nat.card_eq_fintype_card, QuaternionGroup.card]
    omega
  have hrel : C.relIndex Q ≤ 2 := by
    rw [← hi, ← C.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top (by rw [C.relIndex_top_right, hi]; decide)
  have hcard : Nat.card (C ⊓ Q : Subgroup (QuaternionGroup m)) ≤ 4 := by
    have : IsCyclic (C ⊓ Q : Subgroup (QuaternionGroup m)) :=
      Subgroup.isCyclic_of_le (inf_le_left (b := Q))
    obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := ↥(C ⊓ Q))
    rw [← hx]
    apply orderOf_le_of_pow_eq_one (by decide)
    exact Subtype.ext (congrArg Q.subtype (hq ⟨x, x.property.2⟩))
  rw [← C.relIndex_mul_card Q]
  exact Nat.mul_le_mul hrel hcard

end BrauerSuzuki
