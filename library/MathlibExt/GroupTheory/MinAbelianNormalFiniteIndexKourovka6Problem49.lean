/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# The minimal condition on abelian normal subgroups and finite index

`minAbelianNormalInheritedFiniteIndex_refuted`
refutes inheritance of the minimal condition by finite-index subgroups.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MinAbelianNormalFiniteIndexKourovka6Problem49Wanted

/-- Kourovka 6.49 (S. A. Chechin): the minimal condition for abelian normal subgroups (no strictly
descending infinite chain of abelian normal subgroups) is inherited by subgroups of finite
index. -/
def minAbelianNormalInheritedFiniteIndex : Prop :=
  ∀ (G : Type) [Group G],
    (∀ N : ℕ → Subgroup G, (∀ n, (N n).Normal ∧ ∀ a ∈ N n, ∀ b ∈ N n, a * b = b * a) →
      ¬ StrictAnti N) →
    ∀ H : Subgroup G, H.FiniteIndex →
      ∀ N : ℕ → Subgroup H, (∀ n, (N n).Normal ∧ ∀ a ∈ N n, ∀ b ∈ N n, a * b = b * a) →
        ¬ StrictAnti N

noncomputable section Helpers

private abbrev F := ZMod 3
private abbrev Plane := F × F
private abbrev Vec := ℕ →₀ Plane

-- Quarter turns preserve the alternating form on each coordinate plane.
private def turn (r : ZMod 4) (v : Plane) : Plane :=
  if r = 0 then v else if r = 1 then (-v.2, v.1) else if r = 2 then -v else (v.2, -v.1)

private def det (v w : Plane) : F := v.1 * w.2 - v.2 * w.1

@[simp] private lemma turn_zero : ∀ v, turn 0 v = v := by decide
@[simp] private lemma turn_zero_vec : ∀ r, turn r 0 = 0 := by decide
@[simp] private lemma turn_add_angle : ∀ r s v, turn (r + s) v = turn r (turn s v) := by decide
@[simp] private lemma turn_add_vec : ∀ r v w, turn r (v + w) = turn r v + turn r w := by decide
@[simp] private lemma turn_two : ∀ v, turn 2 v = -v := by decide

@[simp] private lemma det_turn : ∀ r v w, det (turn r v) (turn r w) = det v w := by decide
@[simp] private lemma det_zero_left : ∀ v, det 0 v = 0 := by decide
@[simp] private lemma det_zero_right : ∀ v, det v 0 = 0 := by decide
@[simp] private lemma det_self : ∀ v, det v v = 0 := by decide
private lemma det_add_left : ∀ u v w, det (u + v) w = det u w + det v w := by decide
private lemma det_add_right : ∀ u v w, det u (v + w) = det u v + det u w := by decide

private lemma det_turn_ne : ∀ v : Plane, v ≠ 0 → det v (turn 1 v) ≠ det (turn 1 v) v := by
  decide

private lemma turn_faithful : ∀ r, turn r (1, 0) = (1, 0) → r = 0 := by decide
private lemma neg_sub_self : ∀ v : Plane, -v - v = v := by decide

private def parity : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private lemma even_turn_axis :
    ∀ r : ZMod 4, parity r = 0 → ∀ v : Plane, v.2 = 0 → (turn r v).2 = 0 := by
  decide

private abbrev Angles := ℕ → Multiplicative (ZMod 4)

private def rotations : Subgroup Angles where
  carrier := {a | ∀ i, parity (a i).toAdd = parity (a 0).toAdd}
  one_mem' := by intro i; rfl
  mul_mem' {a b} ha hb := by
    intro i
    change parity ((a i).toAdd + (b i).toAdd) = parity ((a 0).toAdd + (b 0).toAdd)
    rw [map_add, map_add, ha i, hb i]
  inv_mem' {a} ha := by
    intro i
    change parity (-(a i).toAdd) = parity (-(a 0).toAdd)
    rw [map_neg, map_neg, ha i]

private abbrev Rot := ↥rotations

private def quarterTurn : Rot := ⟨fun _ => Multiplicative.ofAdd 1, fun _ => rfl⟩

private def halfTurnAt (i : ℕ) : Rot :=
  ⟨fun j => Multiplicative.ofAdd (if j = i then 2 else 0), by
    intro j
    change parity (if j = i then 2 else 0) = parity (if 0 = i then 2 else 0)
    split_ifs <;> decide⟩

private def rotate (r : Rot) (v : Vec) : Vec :=
  Finsupp.onFinset v.support (fun i => turn (r.val i).toAdd (v i)) (by
    intro i h
    apply Finsupp.mem_support_iff.mpr
    intro hv
    exact h (by simp [hv]))

@[simp] private lemma rotate_apply (r : Rot) (v : Vec) (i : ℕ) :
    rotate r v i = turn (r.val i).toAdd (v i) := rfl

@[simp] private lemma rotate_one (v : Vec) : rotate 1 v = v := by
  apply Finsupp.ext
  intro i
  exact turn_zero _

@[simp] private lemma rotate_mul (r s : Rot) (v : Vec) :
    rotate (r * s) v = rotate r (rotate s v) := by
  apply Finsupp.ext
  intro i
  exact turn_add_angle _ _ _

@[simp] private lemma rotate_zero (r : Rot) : rotate r 0 = 0 := by
  apply Finsupp.ext
  intro i
  simp

@[simp] private lemma rotate_add (r : Rot) (v w : Vec) :
    rotate r (v + w) = rotate r v + rotate r w := by
  apply Finsupp.ext
  intro i
  simp

@[simp] private lemma rotate_neg (r : Rot) (v : Vec) : rotate r (-v) = -rotate r v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← rotate_add, neg_add_cancel, rotate_zero]

@[simp] private lemma rotate_sub (r : Rot) (v w : Vec) :
    rotate r (v - w) = rotate r v - rotate r w := by simp [sub_eq_add_neg]

private def pairing (v w : Vec) : F := v.sum fun i vi => det vi (w i)

@[simp] private lemma pairing_zero_left (v : Vec) : pairing 0 v = 0 := by simp [pairing]
@[simp] private lemma pairing_zero_right (v : Vec) : pairing v 0 = 0 := by
  simp [pairing, Finsupp.sum]
@[simp] private lemma pairing_self (v : Vec) : pairing v v = 0 := by
  simp [pairing, Finsupp.sum]
@[simp] private lemma pairing_add_left (u v w : Vec) :
    pairing (u + v) w = pairing u w + pairing v w :=
  Finsupp.sum_add_index' (fun _ => det_zero_left _) (fun _ _ _ => det_add_left _ _ _)

@[simp] private lemma pairing_neg_self (v : Vec) : pairing (-v) v = 0 := by
  have h : pairing (-v) v + pairing v v = 0 := by
    rw [← pairing_add_left, neg_add_cancel, pairing_zero_left]
  simpa using h

@[simp] private lemma pairing_add_right (u v w : Vec) :
    pairing u (v + w) = pairing u v + pairing u w := by
  simp [pairing, Finsupp.sum, det_add_right, Finset.sum_add_distrib]

@[simp] private lemma pairing_rotate (r : Rot) (v w : Vec) :
    pairing (rotate r v) (rotate r w) = pairing v w := by
  have hs : (rotate r v).support ⊆ v.support := Finsupp.support_onFinset_subset
  unfold pairing
  rw [Finsupp.sum_of_support_subset _ hs (fun i vi => det vi (rotate r w i))
    (fun _ _ => det_zero_left _)]
  simp [Finsupp.sum]

private lemma pairing_single (i : ℕ) (v : Plane) (w : Vec) :
    pairing (Finsupp.single i v) w = det v (w i) := by
  simp [pairing, Finsupp.sum_single_index]

-- The alternating form is the central term in the group law.
@[ext] private structure Ambient where
  central : F
  vec : Vec
  rotation : Rot

private instance : Group Ambient where
  one := ⟨0, 0, 1⟩
  mul a b := ⟨a.central + b.central + pairing a.vec (rotate a.rotation b.vec),
    a.vec + rotate a.rotation b.vec, a.rotation * b.rotation⟩
  inv a := ⟨-a.central, rotate a.rotation⁻¹ (-a.vec), a.rotation⁻¹⟩
  mul_assoc a b c := by
    apply Ambient.ext
    · change a.central + b.central + pairing a.vec (rotate a.rotation b.vec) + c.central +
          pairing (a.vec + rotate a.rotation b.vec) (rotate (a.rotation * b.rotation) c.vec) =
        a.central + (b.central + c.central + pairing b.vec (rotate b.rotation c.vec)) +
          pairing a.vec (rotate a.rotation (b.vec + rotate b.rotation c.vec))
      simp
      abel
    · change (a.vec + rotate a.rotation b.vec) + rotate (a.rotation * b.rotation) c.vec =
        a.vec + rotate a.rotation (b.vec + rotate b.rotation c.vec)
      simp [add_assoc]
    · exact mul_assoc _ _ _
  one_mul a := by
    apply Ambient.ext
    · change 0 + a.central + pairing 0 (rotate 1 a.vec) = a.central
      simp
    · change 0 + rotate 1 a.vec = a.vec
      simp
    · exact one_mul _
  mul_one a := by
    apply Ambient.ext
    · change a.central + 0 + pairing a.vec (rotate a.rotation 0) = a.central
      simp
    · change a.vec + rotate a.rotation 0 = a.vec
      simp
    · exact mul_one _
  inv_mul_cancel a := by
    apply Ambient.ext
    · change -a.central + a.central +
        pairing (rotate a.rotation⁻¹ (-a.vec)) (rotate a.rotation⁻¹ a.vec) = 0
      simp only [pairing_rotate, pairing_neg_self, neg_add_cancel, zero_add]
    · change rotate a.rotation⁻¹ (-a.vec) + rotate a.rotation⁻¹ a.vec = 0
      rw [← rotate_add, neg_add_cancel, rotate_zero]
    · exact inv_mul_cancel _

@[simp] private lemma mul_central (a b : Ambient) :
    (a * b).central = a.central + b.central + pairing a.vec (rotate a.rotation b.vec) := rfl
@[simp] private lemma mul_vec (a b : Ambient) :
    (a * b).vec = a.vec + rotate a.rotation b.vec := rfl
@[simp] private lemma mul_rotation (a b : Ambient) :
    (a * b).rotation = a.rotation * b.rotation := rfl
@[simp] private lemma inv_vec (a : Ambient) :
    a⁻¹.vec = rotate a.rotation⁻¹ (-a.vec) := rfl
@[simp] private lemma inv_rotation (a : Ambient) : a⁻¹.rotation = a.rotation⁻¹ := rfl

private lemma rotate_rotate_inv (r s : Rot) (v : Vec) :
    rotate (r * s) (rotate r⁻¹ v) = rotate s v := by
  rw [← rotate_mul, mul_comm r s, mul_assoc, mul_inv_cancel, mul_one]

private lemma conj_vec (g a : Ambient) :
    (g * a * g⁻¹).vec = g.vec + rotate g.rotation a.vec - rotate a.rotation g.vec := by
  simp only [mul_vec, mul_rotation, inv_vec, rotate_rotate_inv, rotate_neg, sub_eq_add_neg]

@[simp] private lemma conj_rotation (g a : Ambient) :
    (g * a * g⁻¹).rotation = a.rotation := by simp

private lemma conj_mul_inv_mem (N : Subgroup Ambient) (hN : N.Normal)
    {a : Ambient} (ha : a ∈ N) (g : Ambient) : g * a * g⁻¹ * a⁻¹ ∈ N :=
  N.mul_mem (hN.conj_mem a ha g) (N.inv_mem ha)

private lemma commutator_vec (g a : Ambient) :
    (g * a * g⁻¹ * a⁻¹).vec =
      g.vec + rotate g.rotation a.vec - rotate a.rotation g.vec - a.vec := by
  rw [mul_vec, conj_vec, conj_rotation, inv_vec, ← rotate_mul, mul_inv_cancel, rotate_one]
  simp only [sub_eq_add_neg]

private lemma zero_vec_of_trivial_rotation (N : Subgroup Ambient) (hN : N.Normal)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) {a : Ambient} (ha : a ∈ N)
    (hr : a.rotation = 1) : a.vec = 0 := by
  apply Finsupp.ext
  intro i
  by_contra hi
  have hvi : a.vec i ≠ 0 := by simpa using hi
  let g : Ambient := ⟨0, 0, halfTurnAt i⟩
  let b := g * a * g⁻¹ * a⁻¹
  have hb := conj_mul_inv_mem N hN ha g
  have hbr : b.rotation = 1 := by simp [b]
  have hbv : b.vec = Finsupp.single i (a.vec i) := by
    apply Finsupp.ext
    intro j
    change (g * a * g⁻¹ * a⁻¹).vec j = _
    rw [commutator_vec, hr, rotate_one]
    by_cases hji : j = i
    · subst j
      simpa [g, halfTurnAt, Finsupp.single_eq_same] using neg_sub_self (a.vec i)
    · simp [g, halfTurnAt, hji, Finsupp.single_eq_of_ne]
  let j : Ambient := ⟨0, 0, quarterTurn⟩
  let c := j * b * j⁻¹
  have hc : c ∈ N := hN.conj_mem b hb j
  have hcr : c.rotation = 1 := by simp [c, hbr]
  have hcv : c.vec = Finsupp.single i (turn 1 (a.vec i)) := by
    rw [show c = j * b * j⁻¹ from rfl, conj_vec, hbv]
    apply Finsupp.ext
    intro k
    by_cases hk : k = i
    · subst k
      simp [j, quarterTurn]
    · simp [j, quarterTurn, hk, Finsupp.single_eq_of_ne]
  have he := congrArg Ambient.central (hcomm b hb c hc)
  simp only [mul_central, hbr, hcr, rotate_one] at he
  rw [add_comm c.central b.central, add_left_cancel_iff, hbv, hcv, pairing_single,
    pairing_single, Finsupp.single_eq_same, Finsupp.single_eq_same] at he
  exact det_turn_ne _ hvi he

private lemma trivial_rotation (N : Subgroup Ambient) (hN : N.Normal)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) {a : Ambient} (ha : a ∈ N) :
    a.rotation = 1 := by
  apply Subtype.ext
  funext i
  let g : Ambient := ⟨0, Finsupp.single i (1, 0), 1⟩
  let b := g * a * g⁻¹ * a⁻¹
  have hb := conj_mul_inv_mem N hN ha g
  have hbr : b.rotation = 1 := by simp [b]
  have hbv := zero_vec_of_trivial_rotation N hN hcomm hb hbr
  have h : g.vec = rotate a.rotation g.vec := by
    change (g * a * g⁻¹ * a⁻¹).vec = 0 at hbv
    rw [commutator_vec, show g.rotation = 1 from rfl, rotate_one, add_sub_right_comm,
      add_sub_cancel_right, sub_eq_zero] at hbv
    exact hbv
  have hi := congrArg (fun v : Vec => v i) h.symm
  have ht : turn (a.rotation.val i).toAdd (1, 0) = (1, 0) := by
    simpa [g] using hi
  exact turn_faithful _ ht

private lemma ambient_dcc (N : ℕ → Subgroup Ambient)
    (hN : ∀ n, (N n).Normal ∧ ∀ a ∈ N n, ∀ b ∈ N n, a * b = b * a) :
    ¬ StrictAnti N := by
  classical
  intro hanti
  let centralMembers (n : ℕ) : Set F := {z | (⟨z, 0, 1⟩ : Ambient) ∈ N n}
  apply not_injective_infinite_finite centralMembers
  intro m n heq
  apply hanti.injective
  ext a
  have central (k : ℕ) (ha : a ∈ N k) : (⟨a.central, 0, 1⟩ : Ambient) = a := by
    have hr := trivial_rotation (N k) (hN k).1 (hN k).2 ha
    exact Ambient.ext rfl (zero_vec_of_trivial_rotation (N k) (hN k).1 (hN k).2 ha hr).symm hr.symm
  constructor
  · intro ha
    have hm : a.central ∈ centralMembers m := by simpa [centralMembers, central m ha] using ha
    rw [heq] at hm
    change (⟨a.central, 0, 1⟩ : Ambient) ∈ N n at hm
    rwa [central m ha] at hm
  · intro ha
    have hn : a.central ∈ centralMembers n := by simpa [centralMembers, central n ha] using ha
    rw [← heq] at hn
    change (⟨a.central, 0, 1⟩ : Ambient) ∈ N m at hn
    rwa [central n ha] at hn

private def parityHom : Ambient →* Multiplicative (ZMod 2) where
  toFun a := Multiplicative.ofAdd (parity (a.rotation.val 0).toAdd)
  map_one' := parity.map_zero
  map_mul' a b := parity.map_add (a.rotation.val 0).toAdd (b.rotation.val 0).toAdd

private abbrev evenRotations : Subgroup Ambient := parityHom.ker

private lemma even_parity (g : evenRotations) (i : ℕ) : parity (g.val.rotation.val i).toAdd = 0 :=
  (g.val.rotation.property i).trans g.property

private def tail (n : ℕ) : Subgroup evenRotations where
  carrier := {a | a.val.rotation = 1 ∧
    (∀ i, (a.val.vec i).2 = 0) ∧ ∀ i < n, a.val.vec i = 0}
  one_mem' := ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  mul_mem' {a b} ha hb := by
    change (a.val * b.val).rotation = 1 ∧
      (∀ i, ((a.val * b.val).vec i).2 = 0) ∧ ∀ i < n, (a.val * b.val).vec i = 0
    obtain ⟨har, hay, hav⟩ := ha
    obtain ⟨hbr, hby, hbv⟩ := hb
    refine ⟨by simp [har, hbr], fun i => ?_, fun i hi => ?_⟩
    · simp [har, hay, hby]
    · simp [har, hav i hi, hbv i hi]
  inv_mem' {a} ha := by
    change a.val⁻¹.rotation = 1 ∧
      (∀ i, (a.val⁻¹.vec i).2 = 0) ∧ ∀ i < n, a.val⁻¹.vec i = 0
    obtain ⟨har, hay, hav⟩ := ha
    refine ⟨by simp [har], fun i => ?_, fun i hi => ?_⟩
    · simp [har, hay]
    · simp [har, hav i hi]

private lemma tail_normal (n : ℕ) : (tail n).Normal where
  conj_mem a ha g := by
    change (g.val * a.val * g.val⁻¹).rotation = 1 ∧
      (∀ i, ((g.val * a.val * g.val⁻¹).vec i).2 = 0) ∧
      ∀ i < n, (g.val * a.val * g.val⁻¹).vec i = 0
    obtain ⟨har, hay, hav⟩ := ha
    have hv : (g.val * a.val * g.val⁻¹).vec = rotate g.val.rotation a.val.vec := by
      rw [conj_vec, har, rotate_one, add_sub_cancel_left]
    refine ⟨(conj_rotation _ _).trans har, fun i => ?_, fun i hi => ?_⟩
    · rw [hv, rotate_apply]
      exact even_turn_axis _ (even_parity g i) _ (hay i)
    · simp [hv, hav i hi]

private lemma tail_comm (n : ℕ) (a : evenRotations) (ha : a ∈ tail n)
    (b : evenRotations) (hb : b ∈ tail n) : a * b = b * a := by
  apply Subtype.ext
  change a.val * b.val = b.val * a.val
  obtain ⟨har, hay, _⟩ := ha
  obtain ⟨hbr, hby, _⟩ := hb
  have vanishes (v w : Vec) (hv : ∀ i, (v i).2 = 0) (hw : ∀ i, (w i).2 = 0) :
      pairing v w = 0 := by simp [pairing, Finsupp.sum, det, hv, hw]
  apply Ambient.ext
  · simp [har, hbr, vanishes _ _ hay hby, vanishes _ _ hby hay, add_comm]
  · simp [har, hbr, add_comm]
  · simp [har, hbr]

private lemma tail_strict : StrictAnti tail := by
  intro m n hmn
  apply lt_of_le_not_ge
  · intro a ha
    obtain ⟨har, hay, hav⟩ := ha
    exact ⟨har, hay, fun i hi => hav i (hi.trans hmn)⟩
  · intro h
    let a : evenRotations := ⟨⟨0, Finsupp.single m (1, 0), 1⟩, parity.map_zero⟩
    have ha : a ∈ tail m := by
      refine ⟨rfl, fun i => ?_, fun i hi => ?_⟩
      · change (Finsupp.single m (1, 0) i : Plane).2 = 0
        by_cases he : m = i <;> simp [he]
      · change Finsupp.single m ((1, 0) : Plane) i = 0
        simp [hi.ne]
    obtain ⟨_, _, hn⟩ := h ha
    have hz : ((1, 0) : Plane) = 0 := by simpa [a] using hn m hmn
    exact one_ne_zero (congrArg Prod.fst hz)

end Helpers

/--
Resolved false: the Kourovka Archive answers 6.49 "No, not always" with Chechin's group (1979): a
group `G` all of whose abelian normal subgroups satisfy the minimal condition, with a subgroup `H`
of index `2` containing a strictly decreasing chain of abelian normal subgroups `E_n = A × B × C ×
⟨g^(2^n)⟩`. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 6.49
(S. A. Chechin) (not read; unverified); resolution: S. A. Chechin, Abstracts of the 15th All-USSR Algebraic Conference,
Krasnoyarsk, 1979 (not read; unverified); construction given in the Archive, Kourovka Archive, Problem 6.49: No, not
always; G = [(A × B × C × D) ⋊ (⟨g⟩ × ⟨t⟩)] ⋊ (Y × ⟨x⟩) with quasicyclic A, B, C, D, Y; all abelian
normal subgroups of G satisfy min, while in H = [(A × B × C × D) ⋊ (⟨g⟩ × ⟨t⟩)] ⋊ Y the normal
subgroups E_n = A × B × C × ⟨g^(2^n)⟩ form a strictly decreasing chain,
arXiv:1401.0300v49 (not read; unverified).
-/
public theorem minAbelianNormalInheritedFiniteIndex_refuted :
    ¬ minAbelianNormalInheritedFiniteIndex
 := by
  intro h
  let : Finite (Multiplicative (ZMod 2)) := inferInstanceAs (Finite (ZMod 2))
  exact h Ambient ambient_dcc evenRotations (Subgroup.finiteIndex_ker parityHom) tail
    (fun n => ⟨tail_normal n, tail_comm n⟩) tail_strict

end MathlibExt.GroupTheory.MinAbelianNormalFiniteIndexKourovka6Problem49Wanted
