/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.Transposition.Budget
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.Crossings

/-!
# Ordered triples in a simple permutation

A nonfixed point on an odd cycle of length at most three lies on a triple. Starting at its
least position gives increasing order or decreasing order. The former admits a single gain.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph

open Equiv Equiv.Perm MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

/-- An ordered triple forming a backward cycle of the given permutation. -/
structure BackTriple {α : Type*} [LinearOrder α] (f : Perm α) where
  /-- Least marked position. -/
  a : α
  /-- Middle marked position. -/
  b : α
  /-- Greatest marked position. -/
  c : α
  /-- The first mark lies to the left of the second. -/
  ab : a < b
  /-- The second mark lies to the left of the third. -/
  bc : b < c
  /-- The least mark has the greatest mark as successor. -/
  fa : f a = c
  /-- The middle mark has the least mark as successor. -/
  fb : f b = a
  /-- The greatest mark has the middle mark as successor. -/
  fc : f c = b

namespace BackTriple
variable {α : Type*} [Finite α] [LinearOrder α] {f : Perm α}

/-- The first, second, or third marked point of the triple. -/
def pt (T : BackTriple f) (i : ℕ) : α := if i = 0 then T.a else if i = 1 then T.b else T.c

/-- The points on the cycle of the least mark are precisely the three marks. -/
lemma contains_iff {T : BackTriple f}
    {y : α} : f.SameCycle T.a y ↔ y = T.a ∨ y = T.b ∨ y = T.c := by
  let enum : Fintype α := Fintype.ofFinite α
  have hcls := cls_three T.fa T.fc T.fb
  change (SameCycle.setoid f) T.a y ↔ _
  rw [← mem_cls, hcls]
  simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Every marked point is on the triple’s cycle. -/
lemma pt_mem (T : BackTriple f) (i : ℕ) : f.SameCycle T.a (T.pt i) := by
  rw [contains_iff (T := T)]; unfold pt; split_ifs <;> simp

/-- Every member of this cycle is one of its three marked positions. -/
lemma of_mem (T : BackTriple f) {y : α} (hy : f.SameCycle T.a y) : ∃ i < 3, T.pt i = y := by
  rcases (contains_iff (T := T)).1 hy with rfl | rfl | rfl
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩

omit [Finite α] in
/-- The three labels enumerate the positions in strictly increasing order. -/
lemma pt_ord (T : BackTriple f) {u v : ℕ} (hu : u < 3) (hv : v < 3)
    (h : u < v) : T.pt u < T.pt v := by
  have e : (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by omega
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact T.ab
  · exact T.ab.trans T.bc
  · exact T.bc

omit [Finite α] in
/-- The three labels denote distinct positions. -/
lemma pt_inj (T : BackTriple f) {u v : ℕ} (hu : u < 3) (hv : v < 3)
    (he : T.pt u = T.pt v) : u = v := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact (T.pt_ord hu hv h).ne he
  · exact (T.pt_ord hv hu h).ne he.symm

omit [Finite α] in
/-- The successor moves back one label modulo three. -/
lemma pt_back (T : BackTriple f) (i : ℕ) (hi : i < 3) : f (T.pt i) = T.pt ((i + 2) % 3) := by
  have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases e with rfl | rfl | rfl
  · exact T.fa
  · exact T.fb
  · exact T.fc

end BackTriple

private lemma cube_of_card_three {α : Type*} [Fintype α] (f : Perm α) (x : α)
    (hc : (cls (SameCycle.setoid f) x).card = 3) : f x ≠ x ∧ f (f x) ≠ x ∧ f (f (f x)) = x := by
  classical
  have h1 : f x ≠ x := fun h => by simp [cls_fixed h] at hc
  have h2 : f (f x) ≠ x := fun h => by
    have hle := card_cls_le_of_period (k := 2) (σ := f) (x := x) (by decide) (by simpa [pow_two,
        Perm.mul_apply] using h)
    omega
  refine ⟨h1, h2, ?_⟩
  by_contra h3
  let S := cls (SameCycle.setoid f) x
  have mem (k : ℕ) : (f ^ k) x ∈ S := mem_cls.2 (show f.SameCycle x _ from ⟨k, by simp⟩)
  have m0 := mem 0; have m1 := mem 1; have m2 := mem 2; have m3 := mem 3
  simp only [pow_succ', pow_zero, Perm.one_apply, Perm.mul_apply] at m0 m1 m2 m3
  have sub : {x, f x, f (f x), f (f (f x))} ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have hle := Finset.card_le_card sub
  have card : ({x, f x, f (f x), f (f (f x))} : Finset α).card = 4 := by
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, f.injective.eq_iff]
  rw [card] at hle
  change 4 ≤ (cls (SameCycle.setoid f) x).card at hle
  omega

/-- No single legal cut gains two odd cycles. -/
abbrev NoSingle (n : ℕ) (p : List ℕ) :=
  ∀ o : Cut, Legal n o → oddCycles n (transposition p o.1 o.2.1 o.2.2) < oddCycles n p + 2

/-- Every alternating cycle has one or three edges. -/
abbrev OneOrThree (n : ℕ) (p : List ℕ) :=
  ∀ i ∈ Finset.Icc 1 (n + 1), (cycleOf n p i).card = 1 ∨ (cycleOf n p i).card = 3

/-- Without a single efficient cut, each moved point of an odd simple permutation belongs to a
backward triple. -/
lemma Framed.backTriple_of_moved {n : ℕ} {p : List ℕ} (h : Framed n p) (simple : OneOrThree n p)
    (no : NoSingle n p) {x : Fin (n + 2)} (hx : h.cyc x ≠ x) :
    ∃ T : BackTriple h.cyc, h.cyc.SameCycle x T.a := by
  classical
  have hx0 : x ≠ 0 := fun e => hx (e ▸ h.cyc_apply_zero)
  have hxv : x.val ≠ 0 := fun e => hx0 (Fin.ext e)
  have hi : x.val ∈ Finset.Icc 1 (n + 1) :=
    Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero hxv, Nat.le_of_lt_succ x.isLt⟩
  have hc := simple x.val hi
  rw [h.cycleOf_eq_map hx0, Finset.card_map] at hc
  have hbig : 1 < (cls (SameCycle.setoid h.cyc) x).card := Finset.one_lt_card.2
    ⟨x, mem_cls.2 (SameCycle.refl _ _), h.cyc x, mem_cls.2 (show h.cyc.SameCycle x _ from ⟨1,
        by simp⟩), hx.symm⟩
  let S := cls (SameCycle.setoid h.cyc) x
  have non : S.Nonempty := ⟨x, mem_cls.2 (SameCycle.refl _ _)⟩
  let a := S.min' non
  have ha : a ∈ S := S.min'_mem non
  have sc : h.cyc.SameCycle x a := mem_cls.1 ha
  have cardA : (cls (SameCycle.setoid h.cyc) a).card = 3 := by
    rw [cls_eq_of_rel (s := SameCycle.setoid h.cyc) sc]; omega
  obtain ⟨h1, h2, h3⟩ := cube_of_card_three h.cyc a cardA
  let u := h.cyc a
  let v := h.cyc u
  have ma : h.cyc.SameCycle a u := ⟨1, by simp [u]⟩
  have mb : h.cyc.SameCycle a v := ⟨2, by simp [v, u, pow_two, Perm.mul_apply]⟩
  have au : a < u := lt_of_le_of_ne (S.min'_le u (mem_cls.2 (sc.trans ma))) h1.symm
  have av : a < v := lt_of_le_of_ne (S.min'_le v (mem_cls.2 (sc.trans mb))) h2.symm
  have ha0 : 0 < a.val := by
    have hne : a ≠ 0 := fun eq => h1 (eq ▸ h.cyc_apply_zero)
    exact Nat.pos_of_ne_zero (fun eq => hne (Fin.ext eq))
  by_cases uv : u < v
  · have gain := h.gain_of_forward a u v ha0 au uv rfl h3
    have imposs := no (a, u, v) ⟨ha0, au, uv, Nat.le_of_lt_succ v.isLt⟩
    change oddCycles n (transposition p a u v) < oddCycles n p + 2 at imposs
    exact False.elim ((not_lt_of_ge gain.ge) imposs)
  · have vu : v < u := lt_of_le_of_ne (le_of_not_gt uv) (fun eq => h1 (h.cyc.injective eq))
    exact ⟨⟨a, v, u, av, vu, rfl, h3, rfl⟩, sc⟩

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph
