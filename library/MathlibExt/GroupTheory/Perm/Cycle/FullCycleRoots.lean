/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Option
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount

/-!
# Full cycles: roots, ratios, and deletion

A full cycle acts transitively on the entire alphabet, not just on its support. On a nonempty
finite alphabet of size `n` it has a square root exactly when `n` is odd. The root is then the
`(n / 2 + 1)`st power of the given cycle. On the same nonempty alphabet, a full cycle is a
ratio `p * q⁻¹` of two full cycles exactly when `n` is odd; its root and the inverse root give
such a pair.

For deletion we use `Equiv.removeNone`: `none` marks the letter to erase, and `some x` labels
a surviving letter. An arbitrary letter `a` can play this role via `Equiv.optionSubtypeNe a`.
Deletion skips a visit to the marked letter without changing which surviving letters lie in
the same cycle. The ratio of two permutations has a two-transposition correction after deletion.
-/

@[expose] public section

namespace Equiv.Perm

variable {α : Type*}

private theorem orderOf_fullCycle [Fintype α] [Nonempty α] {p : Perm α}
    (h : p.IsCycleOn _root_.Set.univ) : orderOf p = Fintype.card α := by
  have h' : p.IsCycleOn (Finset.univ : Finset α) := by simpa using h
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one (Perm.ext fun x => h'.pow_card_apply (Finset.mem_univ x))
  · obtain ⟨x⟩ := ‹Nonempty α›
    exact (h'.pow_apply_eq (Finset.mem_univ x)).mp (by rw [pow_orderOf_eq_one]; rfl)

/-- A permutation squares to a given full cycle on a nonempty finite alphabet precisely when the
alphabet size `n` is odd and the permutation equals the `(n / 2 + 1)`st power of the cycle. -/
theorem IsCycleOn.sq_eq_iff [Fintype α] [Nonempty α] {c : Perm α} (hc : c.IsCycleOn _root_.Set.univ)
    (r : Perm α) : r ^ 2 = c ↔ Odd (Fintype.card α) ∧ r = c ^ (Fintype.card α / 2 + 1) := by
  let n := Fintype.card α
  have hcorder : orderOf c = n := orderOf_fullCycle hc
  have hcperiod : c ^ n = 1 := hcorder ▸ pow_orderOf_eq_one c
  constructor
  · intro h
    have hs : (r ^ 2).IsCycleOn _root_.Set.univ := h.symm ▸ hc
    have hrorder : orderOf r = n := orderOf_fullCycle (hs.of_pow r.bijective.bijOn_univ)
    have hrperiod : r ^ n = 1 := hrorder ▸ pow_orderOf_eq_one r
    have hn : 0 < n := Fintype.card_pos
    have hodd : Odd n := by
      by_contra he
      have hd : 2 ∣ orderOf r := by
        rw [hrorder]
        exact even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)
      have ho := orderOf_pow_of_dvd (by decide : 2 ≠ 0) hd
      rw [h, hcorder, hrorder] at ho
      omega
    refine ⟨hodd, ?_⟩
    obtain ⟨m, hm⟩ := hodd
    change r = c ^ (n / 2 + 1)
    rw [← h, ← pow_mul, show 2 * (n / 2 + 1) = n + 1 by omega, pow_succ, hrperiod, one_mul]
  · rintro ⟨⟨m, hm⟩, rfl⟩
    change (c ^ (n / 2 + 1)) ^ 2 = c
    rw [← pow_mul, show (n / 2 + 1) * 2 = n + 1 by dsimp [n]; omega, pow_succ, hcperiod,
      one_mul]

/-- A full cycle on a nonempty finite alphabet has exactly one square root among all
permutations if the cardinality is odd, and no square root if it is even. The empty alphabet
is excluded: its identity permutation satisfies `IsCycleOn Set.univ` and squares to itself. -/
theorem IsCycleOn.existsUnique_sq_eq_iff [Fintype α] [Nonempty α] {c : Perm α}
    (hc : c.IsCycleOn _root_.Set.univ) : (∃! r : Perm α, r ^ 2 = c) ↔ Odd (Fintype.card α) := by
  constructor
  · rintro ⟨r, hr, _⟩
    exact ((hc.sq_eq_iff r).mp hr).1
  · intro hn
    exact ⟨_, (hc.sq_eq_iff _).mpr ⟨hn, rfl⟩, fun r hr => ((hc.sq_eq_iff r).mp hr).2⟩

private theorem sign_fullCycle [Fintype α] [DecidableEq α] [Nonempty α] {p : Perm α}
    (hp : p.IsCycleOn _root_.Set.univ) : p.sign = -(-1 : ℤˣ) ^ Fintype.card α := by
  cases subsingleton_or_nontrivial α with
  | inl h =>
    let := h
    let := uniqueOfSubsingleton (Classical.choice ‹Nonempty α›)
    simp [Subsingleton.elim p 1]
  | inr h =>
    let := h
    have hn : (_root_.Set.univ : Set α).Nontrivial := Set.nontrivial_univ
    have hp' := isCycle_iff_exists_isCycleOn.mpr ⟨_root_.Set.univ, hn, hp, by simp⟩
    have hs : p.supportFinset = Finset.univ := Finset.eq_univ_of_forall fun x =>
      mem_supportFinset_iff.mpr (hp.apply_ne hn (Set.mem_univ x))
    simpa [hs] using hp'.sign

section Ratios

/-- The ratio `p * q⁻¹` is a complete invariant for simultaneous right multiplication: two
ordered pairs give the same ratio precisely when a single multiplier takes one pair to the
other. This group identity makes no assertion about which multipliers are allowed as moves. -/
theorem _root_.mul_inv_eq_mul_inv_iff_existsUnique_common_right_factor {G : Type*} [Group G]
    (p q p' q' : G) : p' * q'⁻¹ = p * q⁻¹ ↔ ∃! u : G, p * u = p' ∧ q * u = q' := by
  constructor
  · intro h
    refine ⟨q⁻¹ * q', ⟨?_, by simp⟩, ?_⟩
    · rw [← mul_assoc, ← h]
      simp
    · intro u hu
      rw [← hu.2]
      simp
  · rintro ⟨u, ⟨rfl, rfl⟩, _⟩
    simp [mul_assoc]

/-- A full cycle on a nonempty finite alphabet is a ratio of two full cycles if and only if the
alphabet size is odd. For odd size one may use the square root and its inverse as the pair. -/
theorem IsCycleOn.exists_fullCycle_ratio_iff [Fintype α] [Nonempty α] {c : Perm α}
    (hc : c.IsCycleOn _root_.Set.univ) :
    (∃ p q : Perm α, p.IsCycleOn _root_.Set.univ ∧ q.IsCycleOn _root_.Set.univ ∧ p * q⁻¹ = c) ↔
      Odd (Fintype.card α) := by
  classical
  constructor
  · rintro ⟨p, q, hp, hq, hr⟩
    have hsign : c.sign = 1 := by
      rw [← hr, map_mul, map_inv, sign_fullCycle hp, sign_fullCycle hq, mul_inv_cancel]
    by_contra h
    rw [sign_fullCycle hc, (Nat.not_odd_iff_even.mp h).neg_one_pow] at hsign
    exact (by decide : (-1 : ℤˣ) ≠ 1) hsign
  · intro h
    obtain ⟨r, hr, _⟩ := hc.existsUnique_sq_eq_iff.mpr h
    have hsq : (r ^ 2).IsCycleOn _root_.Set.univ := hr.symm ▸ hc
    have hfull := hsq.of_pow r.bijective.bijOn_univ
    exact ⟨r, r⁻¹, hfull, hfull.inv, by simpa [pow_two] using hr⟩

end Ratios

/-- Deleting a letter from cycle notation preserves and reflects the orbit relation on the
surviving letters, including fixed points. No finiteness or full-cycle hypothesis is required. -/
theorem sameCycle_removeNone_iff (p : Perm (Option α)) (x y : α) :
    SameCycle p.removeNone x y ↔ p.SameCycle (some x) (some y) := by
  constructor
  · suffices h : SameCycle.setoid p.removeNone ≤ Setoid.comap some (SameCycle.setoid p) from
      fun hxy => h hxy
    apply MetaMathlibExt.sameCycle_setoid_le_iff.mpr
    intro z
    change p.SameCycle (some z) (some (p.removeNone z))
    cases hz : p (some z) with
    | none =>
      rw [p.removeNone_none hz, ← hz]
      exact SameCycle.rfl.apply_right.apply_right
    | some b =>
      rw [p.removeNone_some ⟨b, hz⟩]
      exact SameCycle.rfl.apply_right
  · let f (t : Option α) : α := t.getD ((p none).getD x)
    suffices h : SameCycle.setoid p ≤ Setoid.comap f (SameCycle.setoid p.removeNone) from
      fun hxy => h hxy
    apply MetaMathlibExt.sameCycle_setoid_le_iff.mpr
    intro z
    change SameCycle p.removeNone (f z) (f (p z))
    cases z with
    | none => cases hz : p none <;> simp [f, hz, SameCycle.rfl]
    | some a =>
      have ha : f (p (some a)) = p.removeNone a := by
        cases hz : p (some a) with
        | none => simp [f, ← p.removeNone_none hz]
        | some b => simp [f, Option.some.inj ((p.removeNone_some ⟨b, hz⟩).trans hz)]
      rw [ha]
      exact SameCycle.rfl.apply_right

/-- Deleting the marked letter from a full cycle gives a full cycle on the remaining alphabet. -/
theorem IsCycleOn.removeNone {p : Perm (Option α)} (hp : p.IsCycleOn _root_.Set.univ) :
    IsCycleOn p.removeNone _root_.Set.univ := by
  refine ⟨p.removeNone.bijective.bijOn_univ, ?_⟩
  intro x _ y _
  exact (sameCycle_removeNone_iff _ x y).mpr (hp.2 (Set.mem_univ _) (Set.mem_univ _))

/-- Delete the letter `a = none` from `p` and `q`, take their ratio, then extend it by fixing `a`.
The result is `(a, p(a)) · (p q⁻¹) · (a, q(a))`, where `(a, b)` swaps `a` and `b` and is the
identity when `a = b`. -/
theorem removeNone_ratio_optionCongr [DecidableEq α] (p q : Perm (Option α)) :
    (p.removeNone * q.removeNone⁻¹).optionCongr =
      swap none (p none) * (p * q⁻¹) * swap none (q none) := by
  have h : (p.removeNone * q.removeNone⁻¹).optionCongr =
      p.removeNone.optionCongr * (q.removeNone.optionCongr)⁻¹ := by
    ext (_ | x) <;> rfl
  rw [h, map_equiv_removeNone, map_equiv_removeNone]
  simp only [mul_inv_rev, swap_inv, mul_assoc]

/-- Erase a distinguished letter from the cycles of a permutation and act on its complement.
This is `Equiv.removeNone` with only the distinguished letter relabeled as `none`. -/
def deletePoint [DecidableEq α] (p : Perm α) (a : α) : Perm {x : α // x ≠ a} :=
  ((optionSubtypeNe a).symm.permCongr p).removeNone

/-- A surviving letter keeps its old successor, unless that successor was the deleted letter;
in that case it is sent to the deleted letter's successor. This also covers fixed points and
transpositions and makes no assumption on the cycles or the size of the alphabet. -/
theorem deletePoint_apply [DecidableEq α] (p : Perm α) (a : α) (x : {x : α // x ≠ a}) :
    ↑(p.deletePoint a x) = if p x = a then p a else p x := by
  let e := optionSubtypeNe a
  let g := e.symm.permCongr p
  change e (some (g.removeNone x)) = _
  have he (t) : e (g t) = p (e t) := e.apply_symm_apply _
  by_cases h : p x = a
  · have hx : g (some x) = none := e.injective ((he (some x)).trans h)
    rw [ite_eq_left h, g.removeNone_none hx]
    exact he none
  · have hx : g (some x) = some ⟨p x, h⟩ := e.injective (he (some x))
    rw [ite_eq_right h, g.removeNone_some ⟨_, hx⟩, hx]
    rfl

/-- If both permutations have the same successor at the deleted letter, the ratio after deletion
(extended by a fixed point) is conjugate to the original ratio, hence has the same cycle type. -/
theorem isConj_removeNone_ratio {p q : Perm (Option α)} (h : p none = q none) :
    IsConj (p * q⁻¹) ((p.removeNone * q.removeNone⁻¹).optionCongr) := by
  classical
  refine isConj_iff.mpr ⟨swap none (p none), ?_⟩
  rw [removeNone_ratio_optionCongr, swap_inv, h]

end Equiv.Perm
