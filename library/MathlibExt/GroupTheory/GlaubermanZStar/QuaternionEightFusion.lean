/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.QuaternionNormalizer
public import Mathlib.GroupTheory.Transfer

/-!
# Fusion of order-four elements when the Sylow subgroup has order eight

A linear character of the Sylow subgroup which is constant on ambient fusion transfers
to an ambient homomorphism. If the three pairs of inverse order-four elements are not
all fused, one of the three quotient signs gives such a character.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Subgroup QuaternionGroup MulAction

/-- **Transfer of a fusion-invariant linear character.** Suppose $f:H\to A$ maps a subgroup
of a finite group to a commutative group and agrees on elements conjugate in the ambient
group. The transfer of $f$ takes each $g\in H$ to $f(g)^{[G:H]}$.

Source: Transfer form of the linear character argument in [E. C. Dade, *Character Theory
Pertaining to Finite Simple Groups* (§14, proof of Lemma 14.12)][dade1971blocknotes]. -/
public theorem transfer_on_invariant_character {G A : Type*} [Group G] [Finite G] [CommGroup A]
    (H : Subgroup G) (f : H →* A) (hf : ∀ x y : H, IsConj x.val y.val → f x = f y)
    (g : H) : MonoidHom.transfer f g.val = f g ^ H.index := by
  classical
  let instQ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let T := Quotient (orbitRel (zpowers g.val) (G ⧸ H))
  let instT : Fintype T := Fintype.ofFinite T
  let m (q : T) := Function.minimalPeriod (g.val • ·) q.out
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  calc
    _ = ∏ q : T, f g ^ m q := by
      apply Finset.prod_congr rfl
      intro q _
      rw [← map_pow]
      apply hf
      exact (isConj_iff.mpr ⟨q.out.out⁻¹, by simp only [inv_inv, coe_pow, m]⟩).symm
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, index_eq_sum_minimalPeriod H g.val]

private def axis (i : Fin 3) : QuaternionGroup 2 :=
  if i = 0 then a 1 else if i = 1 then xa 0 else xa 1

private def label (i : Fin 3) (x : QuaternionGroup 2) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (if x = 1 ∨ x = a 2 ∨ x = axis i ∨ x = (axis i)⁻¹ then 0 else 1)

private def axisSign (i : Fin 3) : QuaternionGroup 2 →* Multiplicative (ZMod 2) where
  toFun := label i
  map_one' := (by decide : ∀ i : Fin 3, label i 1 = 1) i
  map_mul' := (by decide : ∀ (i : Fin 3) (x y : QuaternionGroup 2),
    label i (x * y) = label i x * label i y) i

private theorem three_classes (R : Fin 3 → Fin 3 → Prop) (hr : ∀ x, R x x)
    (hs : ∀ {x y}, R x y → R y x) (ht : ∀ {x y z}, R x y → R y z → R x z) :
    (∀ i j, R i j) ∨ ∃ i, ∀ j, R i j → i = j := by
  by_cases h01 : R 0 1
  · by_cases h02 : R 0 2
    · left
      have h0 (i : Fin 3) : R 0 i := by fin_cases i <;> first | exact h01 | exact h02 | exact hr 0
      exact fun i j ↦ ht (hs (h0 i)) (h0 j)
    · right
      refine ⟨2, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (h02 (hs hj)).elim
      · exact (h02 (ht h01 (hs hj))).elim
      · rfl
  · by_cases h02 : R 0 2
    · right
      refine ⟨1, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (h01 (hs hj)).elim
      · rfl
      · exact (h01 (ht h02 (hs hj))).elim
    · right
      refine ⟨0, fun j hj ↦ ?_⟩
      fin_cases j
      · rfl
      · exact (h01 hj).elim
      · exact (h02 hj).elim

private theorem axis_cases : ∀ x : QuaternionGroup 2, x ^ 2 ≠ 1 →
    ∃ (i : Fin 3) (c : QuaternionGroup 2), c * axis i * c⁻¹ = x := by decide

private theorem isolated_axis_invariant {G : Type*} [Group G] (u : QuaternionGroup 2 →* G)
    (hu : Function.Injective u) (i : Fin 3)
    (hi : ∀ j, IsConj (u (axis i)) (u (axis j)) → i = j) {x y : QuaternionGroup 2}
    (h : IsConj (u x) (u y)) : axisSign i x = axisSign i y := by
  have he : x ^ 2 = 1 ↔ y ^ 2 = 1 := by
    have hpow : IsConj (u (x ^ 2)) (u (y ^ 2)) := by simpa only [map_pow] using h.pow 2
    constructor
    · intro hx
      apply hu
      rw [hx, map_one] at hpow
      exact (isConj_one_right.mp hpow).trans u.map_one.symm
    · intro hy
      apply hu
      rw [hy, map_one] at hpow
      exact (isConj_one_left.mp hpow).trans u.map_one.symm
  have hcent : ∀ (j : Fin 3) (s : QuaternionGroup 2), s ^ 2 = 1 → axisSign j s = 1 := by decide
  by_cases hx : x ^ 2 = 1
  · rw [hcent i x hx, hcent i y (he.mp hx)]
  obtain ⟨a, c, hc⟩ := axis_cases x hx
  obtain ⟨b, d, hd⟩ := axis_cases y (hx ∘ he.mpr)
  have hab := (u.map_isConj (isConj_iff.mpr ⟨c, hc⟩)).trans
    (h.trans (u.map_isConj (isConj_iff.mpr ⟨d, hd⟩)).symm)
  have hs : ∀ a b : Fin 3, axisSign a (axis b) =
      Multiplicative.ofAdd (if a = b then 0 else 1 : ZMod 2) := by decide
  rw [← hc, ← hd]
  simp only [map_mul, map_inv, mul_inv_cancel_comm, hs]
  have hiff : i = a ↔ i = b := ⟨fun h ↦ hi b (h.symm ▸ hab), fun h ↦ hi a (h.symm ▸ hab.symm)⟩
  simp only [hiff]

/-- **Order-four fusion or a proper normal kernel.** Suppose the Sylow $2$-subgroup $P$ of
a finite group $G$ is quaternion of order eight, and $v$ is its involution. Either all
noncentral elements of $P$ are conjugate in $G$, or a proper normal subgroup of $G$
contains $v$. In the second case transfer extends the sign of the quotient by one of the
three cyclic subgroups of order four.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§14, Lemma 14.12)][dade1971blocknotes]. -/
public theorem quaternion_eight_fusion_or_normal {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (e : P ≃* QuaternionGroup 2) (v : P) (hv : orderOf v = 2) :
    (∀ x y : P, x ^ 2 ≠ 1 → y ^ 2 ≠ 1 → IsConj x.val y.val) ∨
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ v.val ∈ N := by
  let u := P.toSubgroup.subtype.comp e.symm.toMonoidHom
  have hu : Function.Injective u := P.toSubgroup.subtype_injective.comp e.symm.injective
  let R (i j : Fin 3) := IsConj (u (axis i)) (u (axis j))
  have hux (x : P) : u (e x) = x.val := congrArg Subtype.val (e.symm_apply_apply x)
  rcases three_classes R (fun _ ↦ IsConj.refl _) IsConj.symm IsConj.trans with hf | ⟨i, hi⟩
  · left
    have rep (x : P) (hx : x ^ 2 ≠ 1) : ∃ j, IsConj (u (axis j)) x.val := by
      obtain ⟨j, c, h⟩ := axis_cases (e x) (fun h ↦ hx (e.injective (by rw [map_pow, h, map_one])))
      exact ⟨j, hux x ▸ u.map_isConj (isConj_iff.mpr ⟨c, h⟩)⟩
    intro x y hx hy
    obtain ⟨a, ha⟩ := rep x hx
    obtain ⟨b, hb⟩ := rep y hy
    exact ha.symm.trans ((hf a b).trans hb)
  · right
    let f := (axisSign i).comp e.toMonoidHom
    have hf (x y : P) (h : IsConj x.val y.val) : f x = f y :=
      isolated_axis_invariant u hu i hi (by
        change IsConj (u (e x)) (u (e y))
        rwa [hux, hux])
    let q := MonoidHom.transfer f
    have hp (x : P) : q x.val = f x := by
      rw [show q x.val = f x ^ P.index from transfer_on_invariant_character P.toSubgroup f hf x]
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp (fun h ↦ P.not_dvd_index (even_iff_two_dvd.mp h))
      rw [hk, pow_succ, pow_mul, show f x ^ 2 = 1 from
        (by decide : ∀ a : Multiplicative (ZMod 2), a ^ 2 = 1) _, one_pow, one_mul]
    have hfv : e v = a 2 := quaternion_order_two_iff.mp
      ((orderOf_injective e.toMonoidHom e.injective v).trans hv)
    obtain ⟨w, hw⟩ := (by decide : ∀ j : Fin 3, ∃ z : QuaternionGroup 2, axisSign j z ≠ 1) i
    refine ⟨q.ker, inferInstance, fun h ↦ hw ?_, ?_⟩
    · have he : f (e.symm w) = 1 := (hp _).symm.trans
        (show (e.symm w).val ∈ q.ker from h.ge (mem_top _))
      simpa only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.apply_symm_apply] using he
    · change q v.val = 1
      rw [hp]
      change axisSign i (e v) = 1
      rw [hfv]
      exact (by decide : ∀ j : Fin 3, axisSign j (a 2) = 1) i

end MathlibExt.GroupTheory.GlaubermanZStar
