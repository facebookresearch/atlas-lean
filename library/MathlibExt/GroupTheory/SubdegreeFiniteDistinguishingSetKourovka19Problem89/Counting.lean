/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Support

/-!
# Counting elements of a given support size and their fixed subsets

A permutation with support of size `h` leaves at least `h / 3` membership decisions
redundant in any invariant subset. For the complementary bound on the number of
group elements of that support size we count their restrictions to a base, after
conjugating so that few points of the base move.
-/

namespace DistinguishingSet

open Finset Equiv Equiv.Perm MulAction

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

private theorem independent (f : Perm Y) :
    ∃ T : Finset Y, #f.support ≤ 3 * #T ∧ ∀ x ∈ T, f x ∉ T := by
  let L := (univ : Finset (Finset Y)).filter fun T => ∀ x ∈ T, f x ∉ T
  obtain ⟨T, ht, hmax⟩ := L.exists_max_image card ⟨∅, by simp [L]⟩
  have hf := (mem_filter.mp ht).2
  refine ⟨T, ?_, hf⟩
  have sub : f.support ⊆ T ∪ T.image f ∪ T.image f.symm := by
    intro x hx
    by_contra h
    simp only [mem_union, mem_image, not_or, not_exists, not_and] at h
    have hi : insert x T ∈ L := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro y hy he
      rcases mem_insert.mp hy with rfl | hy'
      · rcases mem_insert.mp he with e | e
        · exact mem_support.mp hx e
        · exact h.2 _ e (f.symm_apply_apply _)
      · rcases mem_insert.mp he with e | e
        · exact h.1.2 _ hy' e
        · exact hf _ hy' e
    have hm := hmax _ hi
    rw [card_insert_of_notMem h.1.1] at hm
    exact Nat.not_succ_le_self _ hm
  have h := (card_le_card sub).trans (card_union_le _ _)
  exact (h.trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _)) card_image_le)).trans_eq (by ring)

private theorem fixed_count (f : Perm Y) :
    2 ^ (#f.support / 3) * Nat.card {X : Set Y // f '' X = X} ≤ 2 ^ Fintype.card Y := by
  classical
  obtain ⟨T, ht, hT⟩ := independent f
  let e (X : {X : Set Y // f '' X = X}) : Set ↥(Tᶜ : Finset Y) := {x | x.val ∈ X.val}
  have hi : Function.Injective e := by
    intro A B he
    have h (x : Y) (hx : x ∉ T) : x ∈ A.val ↔ x ∈ B.val :=
      Set.ext_iff.mp he ⟨x, mem_compl.mpr hx⟩
    have inv (X : {X : Set Y // f '' X = X}) (x : Y) : f x ∈ X.val ↔ x ∈ X.val := by
      exact (show f x ∈ X.val ↔ f x ∈ f '' X.val by rw [X.property]).trans
        f.injective.mem_set_image
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ T
    · exact (inv A x).symm.trans ((h _ (hT _ hx)).trans (inv B x))
    exact h x hx
  have h := Nat.card_le_card_of_injective e hi
  rw [Nat.card_eq_fintype_card (α := Set ↥(Tᶜ : Finset Y)), Fintype.card_set,
    Fintype.card_coe, card_compl] at h
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [← pow_add]
  have := card_le_univ T
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {P : Subgroup (Perm Y)}

omit [Fintype Y] [DecidableEq Y] in
private theorem determined {B : Finset Y} (hb : fixingSubgroup P (B : Set Y) = ⊥)
    {g f : P} (h : ∀ x ∈ B, g.val x = f.val x) : g = f := by
  have hm : f⁻¹ * g ∈ fixingSubgroup P (B : Set Y) := by
    rw [mem_fixingSubgroup_iff]
    intro x hx
    rw [mul_smul, inv_smul_eq_iff]
    exact h _ hx
  rw [hb, Subgroup.mem_bot, inv_mul_eq_one] at hm
  exact hm.symm

-- List only the changed argument-image pairs and pad with blanks.
private theorem sparse_count {B : Finset Y} (hb : fixingSubgroup P (B : Set Y) = ⊥)
    (S : Finset P) (j : ℕ) (hj : ∀ g ∈ S, #{x ∈ B | g.val x ≠ x} ≤ j) :
    #S ≤ (Fintype.card Y ^ 2 + 1) ^ j := by
  classical
  let C (g : P) := B.filter fun x => g.val x ≠ x
  have ex (g : S) : Nonempty (C g.val ↪ Fin j) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hj _ g.property)
  let f (g : S) := Classical.choice (ex g)
  let code (g : S) : Fin j → Option (Y × Y) :=
    Function.extend (f g) (fun x => some (x.val, g.val.val x.val)) (fun _ => none)
  have recover (g : S) (i : Fin j) (x y : Y) (h : code g i = some (x, y)) : g.val.val x = y := by
    by_cases hi : ∃ z, f g z = i
    · obtain ⟨z, rfl⟩ := hi
      unfold code at h
      rw [(f g).injective.extend_apply, Option.some.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ h.2
    · simp [code, hi] at h
  have hi : Function.Injective code := by
    have moved (g h : S) (e : code g = code h) (x : Y) (hx : x ∈ C g.val) :
        h.val.val x = g.val.val x := by
      let z : C g.val := ⟨x, hx⟩
      apply recover h (f g z)
      rw [← e]
      exact (f g).injective.extend_apply _ _ z
    intro g h e
    refine Subtype.ext (determined hb fun x hx => ?_)
    by_cases hg : g.val.val x = x
    · by_cases hh : h.val.val x = x
      · exact hg.trans hh.symm
      exact moved h g e.symm x (mem_filter.mpr ⟨hx, hh⟩)
    exact (moved g h e x (mem_filter.mpr ⟨hx, hg⟩)).symm
  simpa [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, sq] using
    Fintype.card_le_of_injective code hi

private theorem at_least_half {G : Type*} [Fintype G] (f : G → ℕ) {n m : ℕ}
    (hn : 0 < n) (hf : (∑ g, f g) * n ≤ Fintype.card G * m) :
    Fintype.card G ≤ 2 * #{g | f g ≤ 2 * m / n} := by
  let T := univ.filter fun g => ¬f g ≤ 2 * m / n
  have h : #T * (2 * m + 1) ≤ Fintype.card G * m := by
    calc
      _ = ∑ _ ∈ T, (2 * m + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ g ∈ T, f g * n := by
        apply sum_le_sum
        intro g hg
        exact Nat.lt_of_not_ge fun he => (mem_filter.mp hg).2 ((Nat.le_div_iff_mul_le hn).mpr he)
      _ ≤ ∑ g, f g * n := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := by rw [← sum_mul]; exact hf
  have hle : 2 * #T ≤ Fintype.card G := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (2 * m))
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2 h).trans (by rw [Nat.mul_succ, mul_left_comm]; omega)
  have eq := card_filter_add_card_filter_not (s := univ) fun g => f g ≤ 2 * m / n
  rw [card_univ] at eq
  unfold T at hle
  omega

private theorem support_count [Fintype P] [IsPretransitive P Y] (hn : 0 < Fintype.card Y)
    {B : Finset Y} (hb : fixingSubgroup P (B : Set Y) = ⊥) (h : ℕ) :
    #{g : P | #g.val.support = h} ≤
      2 * (Fintype.card Y ^ 2 + 1) ^ (2 * (#B * h) / Fintype.card Y) := by
  classical
  let S := univ.filter fun g : P => #g.val.support = h
  let j := 2 * (#B * h) / Fintype.card Y
  let f (g t : P) := #{x ∈ B | t • x ∈ g.val.support}
  let D := S.filter fun g => #{x ∈ B | g.val x ≠ x} ≤ j
  have low (g : P) (hg : g ∈ S) : Fintype.card P ≤ 2 * #{t | f g t ≤ j} := by
    have ha := translate_sum_le P univ B g.val.support (fun a _ b _ => exists_smul_eq P a b)
      (subset_univ _)
    rw [card_univ, (mem_filter.mp hg).2, mul_assoc] at ha
    exact at_least_half (f g) hn ha
  have high (t : P) : #{g ∈ S | f g t ≤ j} ≤ #D := by
    refine card_le_card_of_injOn (fun g : P => t⁻¹ * g * t) ?_ ?_
    · intro g hg
      obtain ⟨hgs, hj⟩ := mem_filter.mp hg
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · have hc := card_support_conj (σ := t.val⁻¹) (τ := g.val)
        rw [inv_inv] at hc
        exact hc.trans (mem_filter.mp hgs).2
      have eq : {x ∈ B | (t⁻¹ * g * t).val x ≠ x} = {x ∈ B | t • x ∈ g.val.support} := by
        ext x
        simp only [mem_filter, mem_support, Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply,
          Ne, Perm.inv_def, Equiv.symm_apply_eq]
        rfl
      rw [eq]
      exact hj
    · exact fun _ _ _ _ e => mul_left_cancel (mul_right_cancel e)
  have count : #S * Fintype.card P ≤ 2 * #D * Fintype.card P := by
    calc
      _ = ∑ _g ∈ S, Fintype.card P := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ g ∈ S, 2 * #{t | f g t ≤ j} := sum_le_sum low
      _ = 2 * ∑ t, #{g ∈ S | f g t ≤ j} := by
        simp only [← mul_sum, card_filter]
        rw [sum_comm]
      _ ≤ 2 * ∑ _t : P, #D := Nat.mul_le_mul_left _ (sum_le_sum fun t _ => high t)
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; ring
  exact (Nat.le_of_mul_le_mul_right count Fintype.card_pos).trans (Nat.mul_le_mul_left _
    (sparse_count hb D j fun _ hg => (mem_filter.mp hg).2))

private theorem support_exponent {n l b h : ℕ} (hn : 0 < n) (hl : 0 < l)
    (hb : 36 * l * b ≤ n) (hh : 18 * l ≤ h) :
    1 + 3 * l * (2 * (b * h) / n) + 2 * l ≤ h / 3 := by
  have he : 18 * l * (2 * (b * h) / n) ≤ h := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans ?_
    calc
      _ = 36 * l * b * h := by ring
      _ ≤ n * h := Nat.mul_le_mul_right _ hb
      _ = h * n := mul_comm _ _
  rw [show 18 * l = 6 * (3 * l) by ring, mul_assoc] at he
  omega

private theorem fixed_sum [IsPretransitive P Y] {l : ℕ} (hl : 0 < l)
    (hn : 0 < Fintype.card Y) (hnl : Fintype.card Y < 2 ^ l)
    {B : Finset Y} (hb : fixingSubgroup P (B : Set Y) = ⊥)
    (hsmall : 36 * l * #B ≤ Fintype.card Y) (h : ℕ) (hh : 18 * l ≤ h)
    (S : Finset P) (hs : ∀ g ∈ S, #g.val.support = h) :
    2 ^ (2 * l) * (∑ g ∈ S, Nat.card {X : Set Y // g.val '' X = X}) ≤
      2 ^ Fintype.card Y := by
  let j := 2 * (#B * h) / Fintype.card Y
  let := Fintype.ofFinite P
  have hsq : Fintype.card Y ^ 2 + 1 ≤ 2 ^ (3 * l) := by
    have ht := Nat.pow_lt_pow_left hnl (by decide : 2 ≠ 0)
    rw [← pow_mul] at ht
    exact ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hcard : #S ≤ 2 ^ (1 + 3 * l * j) := by
    have sub : S ⊆ univ.filter fun g : P => #g.val.support = h :=
      fun g hg => mem_filter.mpr ⟨mem_univ _, hs g hg⟩
    rw [pow_add, pow_one, pow_mul _ (3 * l)]
    exact ((card_le_card sub).trans (support_count hn hb h)).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hsq j))
  have hpow : 2 ^ (2 * l) * #S ≤ 2 ^ (h / 3) := by
    refine (Nat.mul_le_mul_left _ hcard).trans ?_
    rw [← pow_add, add_comm]
    exact Nat.pow_le_pow_right (by decide) (support_exponent hn hl hsmall hh)
  have hsum : 2 ^ (h / 3) * (∑ g ∈ S, Nat.card {X : Set Y // g.val '' X = X}) ≤
      #S * 2 ^ Fintype.card Y := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro g hg
    rw [← hs g hg]
    exact fixed_count g.val
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ (h / 3) by positivity)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ hsum).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hpow)

private theorem regular_count [IsPretransitive P Y] {l : ℕ} (hl : 0 < l)
    (hn : 0 < Fintype.card Y) (hnl : Fintype.card Y < 2 ^ l)
    {B : Finset Y} (hb : fixingSubgroup P (B : Set Y) = ⊥)
    (hsmall : 36 * l * #B ≤ Fintype.card Y)
    (hmin : ∀ g : P, g ≠ 1 → 18 * l ≤ #g.val.support)
    (R : Finset (Set Y)) (hr : ∀ X, X ∈ R ↔ ∀ g : P, g.val '' X = X → g = 1) :
    2 ^ Fintype.card Y ≤ 2 * #R := by
  classical
  let := Fintype.ofFinite P
  let S := univ.erase (1 : P)
  let f (g : P) := Nat.card {X : Set Y // g.val '' X = X}
  let U := Icc 1 (Fintype.card Y)
  have hm : ∀ g ∈ S, #g.val.support ∈ U := by
    intro g hg
    exact mem_Icc.mpr ⟨le_trans (by omega) (hmin g (mem_erase.mp hg).1), card_le_univ _⟩
  have hsum : 2 ^ (2 * l) * (∑ g ∈ S, f g) ≤ Fintype.card Y * 2 ^ Fintype.card Y := by
    rw [← sum_fiberwise_of_maps_to (g := fun g : P => #g.val.support) hm, mul_sum]
    have hu : #U = Fintype.card Y := by simp [U]
    conv_rhs => lhs; rw [← hu]
    conv_rhs => rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro h _
    by_cases hh : 18 * l ≤ h
    · exact fixed_sum hl hn hnl hb hsmall h hh _ fun _ hg => (mem_filter.mp hg).2
    have he : {g ∈ S | #g.val.support = h} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro g hg
      obtain ⟨hg', rfl⟩ := mem_filter.mp hg
      exact hh (hmin _ (mem_erase.mp hg').1)
    simp [he]
  have hn2 : 2 * Fintype.card Y ≤ 2 ^ (2 * l) := by
    refine (Nat.mul_le_mul_left _ hnl.le).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have half : 2 * (∑ g ∈ S, f g) ≤ 2 ^ Fintype.card Y := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [← mul_assoc, mul_comm _ 2]
    exact (Nat.mul_le_mul_right _ hn2).trans hsum
  let F (g : P) := univ.filter fun X : Set Y => g.val '' X = X
  have sub : univ \ R ⊆ S.biUnion F := by
    intro X hx
    have hx' := (mem_sdiff.mp hx).2
    rw [hr] at hx'
    push Not at hx'
    obtain ⟨g, hfix, hg⟩ := hx'
    exact mem_biUnion.mpr ⟨g, mem_erase.mpr ⟨hg, mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _, hfix⟩⟩
  have bad : #(univ \ R) ≤ ∑ g ∈ S, f g := by
    refine ((card_le_card sub).trans card_biUnion_le).trans_eq ?_
    apply sum_congr rfl
    intro g _
    unfold f F
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have eq := card_sdiff_add_card_eq_card (subset_univ R)
  rw [card_univ, Fintype.card_set] at eq
  omega

omit [DecidableEq Y] in
private theorem choose_orbits [Fintype P] (R : Finset (Set Y))
    (hr : ∀ X, X ∈ R ↔ ∀ g : P, g.val '' X = X → g = 1)
    (hc : Fintype.card Y * Fintype.card P < #R) :
    ∃ A : Fin (Fintype.card Y + 1) → Set Y,
      ∀ i j (g : P), g.val '' A i = A j → i = j ∧ g = 1 := by
  classical
  let q (X : Set Y) := univ.image fun g : P => g.val '' X
  have sub : R ⊆ (R.image q).biUnion id := by
    intro X hx
    exact mem_biUnion.mpr ⟨q X, mem_image_of_mem _ hx,
      mem_image.mpr ⟨(1 : P), mem_univ _, by simp⟩⟩
  have bound : #R ≤ #(R.image q) * Fintype.card P := by
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro X hx
    obtain ⟨A, _, rfl⟩ := mem_image.mp hx
    exact card_image_le.trans_eq card_univ
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card Y + 1) ↪ ↥(R.image q)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact Nat.lt_of_mul_lt_mul_right (hc.trans_le bound))
  choose A hA hq using fun i => mem_image.mp (e i).property
  have he (X : Set Y) (g : P) : q (g.val '' X) = q X := by
    ext Z
    simp only [q, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t * g, by rw [Set.image_image]; rfl⟩
    rintro ⟨t, rfl⟩
    refine ⟨t * g⁻¹, ?_⟩
    rw [Set.image_image]
    change ((t * g⁻¹) * g).val '' X = _
    rw [inv_mul_cancel_right]
  refine ⟨A, fun i j g h => ?_⟩
  have hij : i = j := by
    apply e.injective
    apply Subtype.ext
    rw [← hq, ← hq, ← h, he]
  subst j
  exact ⟨rfl, (hr _).mp (hA _) g h⟩

/-- Let `l` be positive. A transitive permutation group of finite degree `n` with
`18 l ≤ n < 2 ^ l` has at least `n + 1` inequivalent subsets with trivial setwise
stabilizers if it has a base of size at most `n / (36 l)` and every nonidentity
element moves at least `18 l` points. -/
public theorem many_regular [IsPretransitive P Y] {l : ℕ} (hl : 0 < l)
    (hn : 18 * l ≤ Fintype.card Y) (hnl : Fintype.card Y < 2 ^ l)
    {B : Finset Y} (hb : fixingSubgroup P (B : Set Y) = ⊥)
    (hsmall : 36 * l * #B ≤ Fintype.card Y)
    (hmin : ∀ g : P, g ≠ 1 → 18 * l ≤ #g.val.support) :
    ∃ A : Fin (Fintype.card Y + 1) → Set Y,
      ∀ i j (g : P), g.val '' A i = A j → i = j ∧ g = 1 := by
  classical
  let := Fintype.ofFinite P
  let R := univ.filter fun X : Set Y => ∀ g : P, g.val '' X = X → g = 1
  have hr (X) : X ∈ R ↔ ∀ g : P, g.val '' X = X → g = 1 := by simp [R]
  have hR := regular_count hl (by omega) hnl hb hsmall hmin R hr
  have hc : Fintype.card P ≤ Fintype.card Y ^ #B := by
    have hi : Function.Injective (fun g : P => fun x : B => g.val x.val) :=
      fun _ _ he => determined hb fun x hx => congrFun he ⟨x, hx⟩
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hi
  apply choose_orbits R hr
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  refine lt_of_lt_of_le ?_ hR
  have hs : 1 + (l + l * #B) < Fintype.card Y := by
    rw [mul_assoc] at hsmall
    omega
  calc
    _ ≤ 2 * (2 ^ l * (2 ^ l) ^ #B) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul hnl.le (hc.trans (Nat.pow_le_pow_left hnl.le _)))
    _ = 2 ^ (1 + (l + l * #B)) := by rw [pow_add, pow_one, pow_add, pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) hs

end DistinguishingSet
