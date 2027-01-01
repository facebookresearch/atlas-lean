/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Nilpotent

/-!
# Torsion in a relatively free group with nilpotent subsets of generators

The relatively free group on three generators with class bound two on each pair and five on
all other subsets has an element of order two. This refutes the torsion-freeness assertion
of Kourovka Problem 8.56.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record `UM-00700506` (`KOU-8.56`)), CC BY 4.0.

## References

* *Unsolved Problems in Group Theory: The Kourovka Notebook*, Problem 8.56
  (not read; unverified).
* [V. V. Bludov, V. F. Kleimenov and E. V. Khlamov, *Counterexample to a question of
  A. Yu. Ol'shanskii* (pp. 95–96)][bludov1990counterexample] (not read; unverified).
-/

public section

namespace MathlibExt.GroupTheory.RelativelyFreeNilpotentSubsetsTorsionKourovka8Problem56Wanted

/-- The relations of `G_f`: the normal closure in the free group on `X` of the terms
`γ_{f(Y)+1}⟨Y⟩` of the lower central series of the subgroups `⟨Y⟩`, `Y ⊆ X`
(`(closure Y).lowerCentralSeries c` is `γ_{c+1}⟨Y⟩`). -/
abbrev nilpotencyRelations {X : Type} (f : Set X → ℕ) : Subgroup (FreeGroup X) :=
  Subgroup.normalClosure (⋃ Y : Set X,
    ((Subgroup.closure (FreeGroup.of '' Y)).lowerCentralSeries (f Y) : Set (FreeGroup X)))

/-- The free group `G_f` relative to the condition that every subgroup `⟨Y⟩`, `Y ⊆ X`, be
nilpotent of class at most `f Y`. -/
abbrev relativelyFreeGroup (X : Type) (f : Set X → ℕ) : Type :=
  FreeGroup X ⧸ nilpotencyRelations f

/-- Kourovka 8.56 (A. Yu. Olshanskii): for every finite set `X` and every `f` from the subsets of
`X` to the positive integers, the group `G_f` is torsion-free. -/
@[expose] def relativelyFreeGroupTorsionFree : Prop :=
  ∀ (X : Type) [Finite X] (f : Set X → ℕ), (∀ Y, 0 < f Y) →
    ∀ g : relativelyFreeGroup X f, g ≠ 1 → ¬ IsOfFinOrder g

open Subgroup QuotientGroup
open scoped commutatorElement

section Collection

variable {G : Type*} [Group G] {v x y : G} {n : ℕ}

private theorem step (a : G) (hv : v ∈ upperCentralSeries G (n + 1)) :
    ⁅a, v⁆ ∈ upperCentralSeries G n := by
  rw [← commutatorElement_inv]
  exact inv_mem (mem_upperCentralSeries_succ_iff.mp hv a)

private theorem central (hv : v ∈ upperCentralSeries G 1) (a : G) : Commute a v :=
  mem_center_iff.mp (upperCentralSeries_one G ▸ hv) a

private theorem project (hv : v ∈ upperCentralSeries G (n + 1)) :
    mk' (center G) v ∈ upperCentralSeries (G ⧸ center G) n := by
  rwa [← mem_comap, comap_upperCentralSeries_quotient_center]

-- The second centre centralises the derived subgroup. Pass to successive central
-- quotients to see that bracketing with a commutator descends two steps at once.
private theorem doubleStep (a b : G) (hv : v ∈ upperCentralSeries G (n + 2)) :
    ⁅⁅a, b⁆, v⁆ ∈ upperCentralSeries G n := by
  induction n generalizing G with
  | zero =>
    let d : G →* G :=
      { toFun := fun g => ⁅v, g⁆
        map_one' := commutatorElement_one_right _
        map_mul' := fun g h => by
          rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc, mul_assoc, ← mul_assoc g,
            (central (mem_upperCentralSeries_succ_iff.mp hv h) g).mul_inv_cancel] }
    have h : ⁅v, ⁅a, b⁆⁆ = 1 := by
      change d ⁅a, b⁆ = 1
      rw [map_commutatorElement]
      exact (central (mem_upperCentralSeries_succ_iff.mp hv b) (d a)).commutator_eq
    rw [upperCentralSeries_zero, mem_bot, ← commutatorElement_inv, h, inv_one]
  | succ n ih =>
    rw [← comap_upperCentralSeries_quotient_center, mem_comap, map_commutatorElement,
      map_commutatorElement]
    exact ih _ _ (project hv)

private theorem commute_second (a b : G) (hv : v ∈ upperCentralSeries G 2) :
    Commute ⁅a, b⁆ v :=
  commutatorElement_eq_one_iff_commute.mp (mem_bot.mp (doubleStep (n := 0) a b hv))

private theorem expandConj (a b t : G) :
    MulAut.conj (a * b) t = ⁅a, ⁅b, t⁆⁆ * ⁅b, t⁆ * ⁅a, t⁆ * t := by
  rw [map_mul, MulAut.mul_apply, conj_eq_commutatorElement_mul (g₁ := b), map_mul,
    conj_eq_commutatorElement_mul, conj_eq_commutatorElement_mul, mul_assoc _ ⁅a, t⁆]

-- Interchange two adjacent operators by collecting the error on the right.
private theorem interchange (hx : Commute x ⁅x, y⁆) (hy : Commute y ⁅x, y⁆)
    (hv : ⁅⁅x, y⁆, v⁆ ∈ upperCentralSeries G 1) (hc : Commute ⁅y, v⁆ ⁅x, v⁆) :
    ⁅x, ⁅y, v⁆⁆ = ⁅y, ⁅x, v⁆⁆ * ⁅⁅x, y⁆, v⁆ := by
  have hxy : x * y = y * x * ⁅x, y⁆ := by
    rw [(hy.mul_left hx).eq, commutatorElement_def]
    simp [mul_assoc]
  have h := congrArg (fun a => MulAut.conj a v) hxy
  change MulAut.conj (x * y) v = MulAut.conj (y * x * ⁅x, y⁆) v at h
  rw [expandConj, hc.right_comm, map_mul, MulAut.mul_apply,
    conj_eq_commutatorElement_mul (g₁ := ⁅x, y⁆), map_mul, MulAut.conj_apply,
    (central hv _).mul_inv_cancel, expandConj, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← (central hv ⁅y, ⁅x, v⁆⁆).eq] at h
  exact mul_right_cancel (mul_right_cancel (mul_right_cancel h))

private theorem bracket_congr (a : G) {u w : G}
    (h : mk' (center G) u = mk' (center G) w) : ⁅a, u⁆ = ⁅a, w⁆ := by
  have hc : Commute a (u⁻¹ * w) := mem_center_iff.mp (QuotientGroup.eq.mp h) a
  calc
    ⁅a, u⁆ = ⁅a, u * (u⁻¹ * w)⁆ := by
      rw [commutatorElement_mul_right_eq_mul_conj, hc.commutator_eq, mul_one, mul_inv_cancel_right]
    _ = ⁅a, w⁆ := by simp

private theorem swap (ha : Commute x ⁅x, y⁆) (hb : Commute y ⁅x, y⁆)
    (ht : v ∈ upperCentralSeries G 3) :
    ⁅x, ⁅y, v⁆⁆ = ⁅y, ⁅x, v⁆⁆ * ⁅⁅x, y⁆, v⁆ :=
  interchange ha hb (doubleStep x y ht) (commute_second y v (step x ht))

-- In additive operator notation this is XXY + YXX = 2 XYX on the fourth centre.
private theorem cubic (hx : Commute x ⁅x, y⁆) (hy : Commute y ⁅x, y⁆)
    (hv : v ∈ upperCentralSeries G 4) :
    ⁅x, ⁅x, ⁅y, v⁆⁆⁆ * ⁅y, ⁅x, ⁅x, v⁆⁆⁆ = ⁅x, ⁅y, ⁅x, v⁆⁆⁆ ^ 2 := by
  let q := mk' (center G)
  have h₁ : ⁅x, ⁅x, ⁅y, v⁆⁆⁆ = ⁅x, ⁅y, ⁅x, v⁆⁆ * ⁅⁅x, y⁆, v⁆⁆ := by
    apply bracket_congr
    simp only [map_commutatorElement, map_mul]
    apply swap _ _ (project hv)
    · simpa only [map_commutatorElement] using hx.map q
    · simpa only [map_commutatorElement] using hy.map q
  have h₂ : ⁅x, ⁅⁅x, y⁆, v⁆⁆ = ⁅⁅x, y⁆, ⁅x, v⁆⁆ := by
    have h := interchange (x := x) (y := ⁅x, y⁆) (v := v)
      (by rw [hx.commutator_eq]; exact Commute.one_right _)
      (by rw [hx.commutator_eq]; exact Commute.one_right _)
      (by rw [hx.commutator_eq, commutatorElement_one_left]; exact one_mem _)
      (commute_second x v (doubleStep x y hv)).symm
    simpa only [hx.commutator_eq, commutatorElement_one_left, mul_one] using h
  have hc := central (doubleStep x y (step x hv))
  rw [h₁, commutatorElement_mul_right_eq_mul_conj, h₂, (hc _).right_comm,
    mul_inv_cancel_right, mul_assoc, ← (hc _).eq, ← swap hx hy (step x hv), sq]

private def torsionWord (a b c : G) :=
  ⁅a, ⁅b, ⁅a, ⁅b, c⁆⁆⁆⁆ * ⁅b, ⁅a, ⁅b, ⁅a, c⁆⁆⁆⁆⁻¹

-- Write X v = ⁅x, v⁆ and Y v = ⁅y, v⁆. Applying the cubic identity to Y v gives
-- (XYXY v)² = YXXY v. Applying it to v modulo the centre, then bracketing with y,
-- gives YXXY v = (YXYX v)². Both words are central, so their quotient squares to 1.
private theorem word_sq (hx : Commute x ⁅x, y⁆) (hy : Commute y ⁅x, y⁆)
    (hv : v ∈ upperCentralSeries G 5) (hxx : ⁅x, ⁅x, v⁆⁆ = 1) (hyy : ⁅y, ⁅y, v⁆⁆ = 1) :
    torsionWord x y v ^ 2 = 1 := by
  have h₁ := cubic hx hy (step y hv)
  simp only [hyy, commutatorElement_one_right, one_mul] at h₁
  let q := mk' (center G)
  have h₂ : ⁅y, ⁅x, ⁅x, ⁅y, v⁆⁆⁆⁆ = ⁅y, ⁅x, ⁅y, ⁅x, v⁆⁆⁆ ^ 2⁆ := by
    apply bracket_congr
    have h := cubic (x := q x) (y := q y) (v := q v)
      (by simpa only [map_commutatorElement] using hx.map q)
      (by simpa only [map_commutatorElement] using hy.map q) (project hv)
    simpa only [← map_commutatorElement, ← map_pow, hxx, commutatorElement_one_right,
      map_one, mul_one] using h
  have hc := central (step y (step x (step y (step x hv))))
  rw [← (hc _).commutatorElement_pow_right] at h₂
  unfold torsionWord
  rw [(hc _).inv_right.mul_pow, inv_pow, ← h₁, h₂, mul_inv_cancel]

end Collection

section Generators

variable {G : Type*} [Group G] {S : Set G} {n : ℕ}

-- To bound the class of the subgroup generated by S, it suffices to test iterated
-- commutators of generators. Each step is a centralizer test in a quotient.
private def vanishes (S : Set G) : ℕ → G → Prop
  | 0, t => t = 1
  | m + 1, t => ∀ a ∈ S, vanishes S m ⁅a, t⁆

private theorem upper_of_generators (v : closure S)
    (h : ∀ a : closure S, (a : G) ∈ S → ⁅a, v⁆ ∈ upperCentralSeries (closure S) n) :
    v ∈ upperCentralSeries (closure S) (n + 1) := by
  let q := mk' (upperCentralSeries (closure S) n)
  have htop : ⊤ ≤ (centralizer {q v}).comap q := by
    rw [← closure_preimage_eq_top S, closure_le]
    intro a ha
    rw [SetLike.mem_coe, mem_comap, mem_centralizer_singleton_iff,
      ← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (eq_one_iff _).mpr (h a ha)
  apply mem_upperCentralSeries_succ_iff.mpr
  intro a
  have hc := mem_centralizer_singleton_iff.mp (mem_comap.mp (htop (mem_top a)))
  rw [← eq_one_iff, ← mk'_apply, map_commutatorElement]
  exact hc.symm.commutator_eq

private theorem vanishes.upper {v : closure S} (h : vanishes S n (v : G)) :
    v ∈ upperCentralSeries (closure S) n := by
  induction n generalizing v with
  | zero => exact mem_bot.mpr (Subtype.ext h)
  | succ n ih =>
    apply upper_of_generators
    intro a ha
    apply ih
    exact h a ha

private theorem class_bound (h : ∀ a ∈ S, ∀ b ∈ S,
    vanishes S n ⁅a, b⁆ ∨ vanishes S n ⁅b, a⁆) :
    (closure S).lowerCentralSeries (n + 1) = ⊥ := by
  rw [← top_subtype_lowerCentralSeries]
  suffices upperCentralSeries (closure S) (n + 1) = ⊤ by
    rw [lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr this, Subgroup.map_bot]
  rw [eq_top_iff, ← closure_preimage_eq_top S, closure_le]
  intro b hb
  apply upper_of_generators
  intro a ha
  rcases h a ha b hb with hab | hba
  · exact vanishes.upper (v := ⁅a, b⁆) hab
  · rw [← commutatorElement_inv]
    exact inv_mem (vanishes.upper (v := ⁅b, a⁆) hba)

private theorem vanishes_one (S : Set G) (m : ℕ) : vanishes S m 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    intro a _
    rw [commutatorElement_one_right]
    exact ih

private theorem pair_bound {a b : G} (ha : ⁅a, ⁅a, b⁆⁆ = 1) (hb : ⁅b, ⁅a, b⁆⁆ = 1) :
    (closure {a, b}).lowerCentralSeries 2 = ⊥ := by
  have hab : vanishes {a, b} 1 ⁅a, b⁆ := by
    simp [vanishes, ha, hb]
  apply class_bound (n := 1)
  simp [hab, vanishes_one]

private theorem triple_bound {a b c : G}
    (hab : vanishes {a, b, c} 4 ⁅a, b⁆) (hac : vanishes {a, b, c} 4 ⁅a, c⁆)
    (hbc : vanishes {a, b, c} 4 ⁅b, c⁆) :
    (closure {a, b, c}).lowerCentralSeries 5 = ⊥ := by
  apply class_bound (n := 4)
  simp [hab, hac, hbc, vanishes_one]

end Generators

namespace Affine

-- The coordinates are in layers of sizes 1, 2, 2, 1, 1. On translations,
-- bracketing with x or y moves the support at least one layer to the right.
private structure Bits where
  z : Bool := false
  a : Bool := false
  b : Bool := false
  c : Bool := false
  d : Bool := false
  e : Bool := false
  t : Bool := false

private def tr (u : Bits) : Equiv.Perm Bits where
  toFun v := ⟨u.z ^^ v.z, u.a ^^ v.a, u.b ^^ v.b, u.c ^^ v.c, u.d ^^ v.d, u.e ^^ v.e, u.t ^^ v.t⟩
  invFun v := ⟨u.z ^^ v.z, u.a ^^ v.a, u.b ^^ v.b, u.c ^^ v.c, u.d ^^ v.d, u.e ^^ v.e, u.t ^^ v.t⟩
  left_inv v := by simp
  right_inv v := by simp

private def x : Equiv.Perm Bits where
  toFun v := { v with a := v.a ^^ v.z, c := v.c ^^ v.b, t := v.t ^^ v.c ^^ v.e }
  invFun v := { v with a := v.a ^^ v.z, c := v.c ^^ v.b, t := v.t ^^ v.c ^^ v.e ^^ v.b }
  left_inv v := by simp [Bool.xor_left_comm, Bool.xor_comm]
  right_inv v := by simp [Bool.xor_left_comm, Bool.xor_comm]

private def y : Equiv.Perm Bits where
  toFun v := { v with b := v.b ^^ v.z, d := v.d ^^ v.a, e := v.e ^^ v.c, t := v.t ^^ v.d }
  invFun v := { v with b := v.b ^^ v.z, d := v.d ^^ v.a, e := v.e ^^ v.c, t := v.t ^^ v.d ^^ v.a }
  left_inv v := by simp [Bool.xor_left_comm, Bool.xor_comm]
  right_inv v := by simp [Bool.xor_left_comm, Bool.xor_comm]

private def z := tr { z := true }

private theorem bracket_x (u : Bits) : ⁅x, tr u⁆ =
    tr { a := u.z, c := u.b, t := u.c ^^ u.e } := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Equiv.ext
  intro v
  simp [Equiv.Perm.mul_apply, x, tr, Bool.xor_left_comm, Bool.xor_comm]

private theorem bracket_y (u : Bits) : ⁅y, tr u⁆ =
    tr { b := u.z, d := u.a, e := u.c, t := u.d } := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Equiv.ext
  intro v
  simp [Equiv.Perm.mul_apply, y, tr, Bool.xor_left_comm, Bool.xor_comm]

private theorem bracket_z (u : Bits) : ⁅z, tr u⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]
  apply Equiv.ext
  intro v
  simp [Equiv.Perm.mul_apply, z, tr]

private theorem xy_apply (v : Bits) :
    ⁅x, y⁆ v = { v with c := v.c ^^ v.z, d := v.d ^^ v.z, e := v.e ^^ v.z ^^ v.b,
                         t := v.t ^^ v.z ^^ v.b ^^ v.c } := by
  simp [commutatorElement_def, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    x, y, Bool.xor_left_comm, Bool.xor_comm]

private theorem bracket_x_xy : ⁅x, ⁅x, y⁆⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]
  apply Equiv.ext
  intro v
  simp only [Equiv.Perm.mul_apply, xy_apply]
  simp [x, Bool.xor_left_comm, Bool.xor_comm]

private theorem bracket_y_xy : ⁅y, ⁅x, y⁆⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]
  apply Equiv.ext
  intro v
  simp only [Equiv.Perm.mul_apply, xy_apply]
  simp [y, Bool.xor_left_comm, Bool.xor_comm]

private theorem bracket_z_xy : ⁅z, ⁅x, y⁆⁆ = tr { c := true, d := true, e := true, t := true } := by
  rw [commutatorElement_def z, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Equiv.ext
  intro v
  simp only [Equiv.Perm.mul_apply, xy_apply]
  simp [z, tr, Bool.xor_left_comm, Bool.xor_comm]

private theorem tr_zero : tr {} = 1 := by
  apply Equiv.ext
  intro v
  simp [tr]

private theorem bracket_xz : ⁅x, z⁆ = tr { a := true } := bracket_x { z := true }

private theorem bracket_yz : ⁅y, z⁆ = tr { b := true } := bracket_y { z := true }

private theorem pair_xz : (closure {x, z}).lowerCentralSeries 2 = ⊥ := by
  apply pair_bound
  · simp [bracket_xz, bracket_x, tr_zero]
  · rw [bracket_xz, bracket_z]

private theorem pair_yz : (closure {y, z}).lowerCentralSeries 2 = ⊥ := by
  apply pair_bound
  · simp [bracket_yz, bracket_y, tr_zero]
  · rw [bracket_yz, bracket_z]

private theorem layer_two (a b c d e t : Bool) :
    vanishes {x, y, z} 4 (tr ⟨false, a, b, c, d, e, t⟩) := by
  simp [vanishes, bracket_x, bracket_y, bracket_z, tr_zero]

private theorem all_three : (closure {x, y, z}).lowerCentralSeries 5 = ⊥ := by
  apply triple_bound
  · simp [vanishes, bracket_x_xy, bracket_y_xy, bracket_z_xy, bracket_x, bracket_y,
      bracket_z, tr_zero]
  · rw [bracket_xz]
    exact layer_two _ _ _ _ _ _
  · rw [bracket_yz]
    exact layer_two _ _ _ _ _ _

-- From the origin, XYXY z flips the last bit whereas YXYX z fixes it.
private theorem distinguish : torsionWord x y z ≠ 1 := by
  simp only [torsionWord, ne_eq, mul_inv_eq_one, bracket_xz, bracket_yz, bracket_x, bracket_y]
  intro h
  exact Bool.noConfusion (congrArg (fun p : Equiv.Perm Bits => (p {}).t) h)

-- Label the three generators by none, some false and some true, respectively.
private def action : Option Bool → Equiv.Perm Bits
  | none => x
  | some false => y
  | some true => z

open Classical in
private noncomputable def bound (S : Set (Option Bool)) : ℕ :=
  if S = {none, some false} ∨ S = {none, some true} ∨ S = {some false, some true} then 2 else 5

private theorem action_bound (S : Set (Option Bool)) :
    (closure (action '' S)).lowerCentralSeries (bound S) = ⊥ := by
  unfold bound
  split
  · rename_i h
    rcases h with rfl | rfl | rfl
    · simpa only [Set.image_insert_eq, Set.image_singleton, action] using
        pair_bound bracket_x_xy bracket_y_xy
    · simpa only [Set.image_insert_eq, Set.image_singleton, action] using pair_xz
    · simpa only [Set.image_insert_eq, Set.image_singleton, action] using pair_yz
  · have h : action '' S ⊆ {x, y, z} := by
      rintro _ ⟨(_ | (_ | _)), _, rfl⟩ <;> simp [action]
    exact eq_bot_iff.mpr ((lowerCentralSeries_mono 5 (closure_mono h)).trans all_three.le)

end Affine

private theorem relations_iff {X : Type} {G : Type*} [Group G] (f : Set X → ℕ)
    (p : FreeGroup X →* G) :
    nilpotencyRelations f ≤ p.ker ↔ ∀ S : Set X,
      (closure ((p ∘ FreeGroup.of) '' S)).lowerCentralSeries (f S) = ⊥ := by
  simp only [Set.image_comp, ← MonoidHom.map_closure, ← map_lowerCentralSeries,
    Subgroup.map_eq_bot_iff]
  constructor
  · intro h S g hg
    exact h (subset_normalClosure (Set.mem_iUnion.mpr ⟨S, hg⟩))
  · intro h
    apply normalClosure_le_normal
    intro g hg
    obtain ⟨S, hS⟩ := Set.mem_iUnion.mp hg
    exact h S hS

private theorem pair_relations {G : Type*} [Group G] {a b : G}
    (h : (closure {a, b}).lowerCentralSeries 2 = ⊥) :
    ⁅a, ⁅a, b⁆⁆ = 1 ∧ ⁅b, ⁅a, b⁆⁆ = 1 := by
  have ha : a ∈ closure ({a, b} : Set G) := subset_closure (by simp)
  have hb : b ∈ closure ({a, b} : Set G) := subset_closure (by simp)
  have aux (g : G) (hg : g ∈ closure ({a, b} : Set G)) : ⁅g, ⁅a, b⁆⁆ = 1 := by
    rw [← commutatorElement_inv, ← mem_bot, ← h]
    exact inv_mem (commutator_mem_commutator (commutator_mem_commutator ha hb) hg)
  exact ⟨aux _ ha, aux _ hb⟩

open Affine in
private theorem quotient_word_sq :
    let g := mk' (nilpotencyRelations bound) ∘ FreeGroup.of
    torsionWord (g none) (g (some false)) (g (some true)) ^ 2 = 1 := by
  let q := mk' (nilpotencyRelations bound)
  let g := q ∘ FreeGroup.of
  have h := (relations_iff bound q).mp (by unfold q; rw [ker_mk'])
  have pair (i j : Option Bool) (hij : bound {i, j} = 2) :
      ⁅g i, ⁅g i, g j⁆⁆ = 1 ∧ ⁅g j, ⁅g i, g j⁆⁆ = 1 := by
    apply pair_relations
    simpa only [Set.image_insert_eq, Set.image_singleton, hij] using h {i, j}
  obtain ⟨hx, hy⟩ := pair none (some false) (by simp [bound])
  apply word_sq (commutatorElement_eq_one_iff_commute.mp hx)
    (commutatorElement_eq_one_iff_commute.mp hy) _
    (pair none (some true) (by simp [bound])).1
    (pair (some false) (some true) (by simp [bound])).1
  have hu := h Set.univ
  rw [Set.image_comp, ← MonoidHom.map_closure, Set.image_univ, FreeGroup.closure_range_of,
    Subgroup.map_top, MonoidHom.range_eq_top.mpr (mk'_surjective _)] at hu
  have h5 : bound Set.univ ≤ 5 := by unfold bound; split <;> decide
  rw [lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top] at hu
  apply upperCentralSeries_mono _ h5
  rw [hu]
  exact mem_top _

open Affine in
/-- **Groups with nilpotent subsets of generators can have torsion.** There exist a finite set
$X$ and a function $f$ assigning a positive integer to every subset of $X$ such that $G_f$ has a
nonidentity element of finite order. Here $G_f$ is the free group on $X$ modulo the normal closure
of the subgroups $\gamma_{f(Y)+1}(\langle Y\rangle)$ for all $Y \subseteq X$, where $\gamma_1$
starts the lower central series at the subgroup itself. This gives a negative answer to Kourovka
Problem 8.56.

Source: *Unsolved Problems in Group Theory: The Kourovka Notebook*, Problem 8.56
(not read; unverified); [V. V. Bludov, V. F. Kleimenov
and E. V. Khlamov, *Counterexample to a question of A. Yu. Ol'shanskii*
(pp. 95–96)][bludov1990counterexample] (not read; unverified). -/
theorem relativelyFreeGroupTorsionFree_refuted : ¬ relativelyFreeGroupTorsionFree := by
  intro h
  let q := mk' (nilpotencyRelations bound)
  let g := q ∘ FreeGroup.of
  have hpos (S) : 0 < bound S := by unfold bound; split <;> decide
  apply h (Option Bool) bound hpos (torsionWord (g none) (g (some false)) (g (some true))) _
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, quotient_word_sq⟩)
  have hker : nilpotencyRelations bound ≤ (FreeGroup.lift action).ker := by
    apply (relations_iff _ _).mpr
    simpa only [Function.comp_def, FreeGroup.lift_apply_of] using action_bound
  let p := QuotientGroup.lift _ _ hker
  have hp (i) : p (g i) = action i := by
    exact (QuotientGroup.lift_mk' _ hker _).trans FreeGroup.lift_apply_of
  intro heq
  apply distinguish
  have hw := congrArg p heq
  simpa only [torsionWord, map_mul, map_inv, map_commutatorElement, hp, action, map_one] using hw

end MathlibExt.GroupTheory.RelativelyFreeNilpotentSubsetsTorsionKourovka8Problem56Wanted
