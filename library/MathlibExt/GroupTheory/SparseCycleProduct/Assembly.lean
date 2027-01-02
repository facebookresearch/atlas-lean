/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SparseCycleProduct.Counters

/-!
# Assembling sparse cycle types

Start three long parts on five letters and induct on the number of unused parts.
When all parts have been started, the three remaining increments coincide. Evenness
of all three requested types and the product-one condition make this increment even.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SparseCycleProduct

/-- The permutation sign computed from the entries at least two is positive. -/
def PositiveSign (s : Multiset ℕ) : Prop :=
  let t := s.filter (2 ≤ ·)
  (-1 : ℤˣ) ^ (t.sum + t.card) = 1

/-- A realization with prescribed combined profiles, without specifying
which part in each profile contains the mark. -/
def Built (n : ℕ) (a b c : Multiset ℕ) : Prop :=
  ∃ X Y Z : Profile, Realized n X Y Z ∧
    X.1 ::ₘ X.2 = a ∧ Y.1 ::ₘ Y.2 = b ∧ Z.1 ::ₘ Z.2 = c

variable {T R n : ℕ} {x y z : Counter}

private theorem last_sign {α : Type} [Fintype α] [DecidableEq α] {p : α} {A : Equiv.Perm α}
    (ha : Marked A p x.now) (h : Valid T x) (hx : x.rest = 0)
    (he : PositiveSign x.target) : Equiv.Perm.sign A = (-1 : ℤˣ) ^ T := by
  have ht := h.balance
  rw [hx, Multiset.sum_zero, Nat.add_zero] at ht
  have hu : 2 ≤ x.now.1 + x.left := h.active.trans (Nat.le_add_right ..)
  simp only [PositiveSign, Counter.target, hx, add_zero, Multiset.filter_cons_of_pos _ hu,
    Multiset.sum_cons, Multiset.card_cons] at he
  rw [Equiv.Perm.sign_of_cycleType, ha.type, Multiset.filter_cons_of_pos _ h.active,
    Multiset.sum_cons, Multiset.card_cons, ht]
  rw [← Int.units_inv_eq_self ((-1 : ℤˣ) ^ x.left), ← mul_eq_one_iff_eq_inv, ← pow_add]
  convert he using 2
  omega

private theorem parity (h : State T 0 x y z) (hr : Realized n x.now y.now z.now)
    (ha : PositiveSign x.target) (hb : PositiveSign y.target) (hc : PositiveSign z.target)
    (hx : x.rest = 0) (hy : y.rest = 0) (hz : z.rest = 0) : T % 2 = 0 := by
  obtain ⟨α, _, _, p, A, B, C, _, hA, hB, hC, hs⟩ := hr
  obtain ⟨u, v, w, _, _, _, hu, hv, hw, hp⟩ := hs 1 1 1
  have he := congrArg Equiv.Perm.sign hp
  simp only [map_mul, map_inv, hu, hv, hw, inv_one, map_one, one_mul, mul_one,
    last_sign hA h.first hx ha, last_sign hB h.second hy hb, last_sign hC h.third hz hc,
    Int.units_mul_self] at he
  exact Nat.even_iff.mp ((neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp he)

private theorem finish (h : State T R x y z) (hr : Realized n x.now y.now z.now)
    (ha : PositiveSign x.target) (hb : PositiveSign y.target) (hc : PositiveSign z.target) :
    Built (n + T) x.target y.target z.target := by
  induction R using Nat.strong_induction_on generalizing n T x y z with
  | ind R ih =>
    by_cases hR : R = 0
    · subst R
      have hsum := h.count
      have hx : x.rest = 0 := Multiset.card_eq_zero.mp (by omega)
      have hy : y.rest = 0 := Multiset.card_eq_zero.mp (by omega)
      have hz : z.rest = 0 := Multiset.card_eq_zero.mp (by omega)
      have done' {v : Counter} (hv : Valid T v) (hn : v.rest = 0) :
          (v.now.1 + T) ::ₘ v.now.2 = v.target := by
        simp [Counter.target, hv.balance, hn]
      exact ⟨_, _, _, hr.fill (parity h hr ha hb hc hx hy hz),
        done' h.first hx, done' h.second hy, done' h.third hz⟩
    obtain ⟨t, r, a, b, c, hlt, hs, ea, eb, ec, step⟩ := h.progress (by omega)
    obtain ⟨n', hn, hr'⟩ := step n hr
    rw [← hn, ← ea, ← eb, ← ec]
    exact ih r hlt hs hr' (ea.symm ▸ ha) (eb.symm ▸ hb) (ec.symm ▸ hc)

private theorem start (s : Multiset ℕ) (hs : s.sum = n) (hp : ∀ i ∈ s, 1 ≤ i)
    (hn : 256 ≤ n) (hc : 128 * s.card ≤ n) :
    ∃ x, Valid (n - 5) x ∧ x.now = (5, 0) ∧ x.target = s ∧ x.rest.card + 1 = s.card := by
  have hex : ∃ k ∈ s, 14 ≤ k := by
    by_contra! h
    have hu := s.sum_le_card_nsmul 13 (fun i hi => by have := h i hi; omega)
    rw [smul_eq_mul] at hu
    omega
  obtain ⟨k, hk, hl⟩ := hex
  obtain ⟨l, rfl⟩ := Multiset.exists_cons_of_mem hk
  rw [Multiset.sum_cons] at hs
  refine ⟨⟨(5, 0), k - 5, l⟩, ⟨show 2 ≤ 5 by decide, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · dsimp; omega
  · exact fun i hi => hp i (Multiset.mem_cons_of_mem hi)
  · dsimp; omega
  · simp [Counter.target, Nat.add_sub_of_le (show 5 ≤ k by omega)]
  · exact (Multiset.card_cons ..).symm

/-- Three multisets of positive lengths with the same sum `n ≥ 256`, each
having positive permutation sign and at most `n / 128` parts, admit a realization
with all three combined profiles prescribed. -/
theorem assemble (a b c : Multiset ℕ) (hn : 256 ≤ n)
    (sa : a.sum = n) (sb : b.sum = n) (sc : c.sum = n)
    (pa : ∀ i ∈ a, 1 ≤ i) (pb : ∀ i ∈ b, 1 ≤ i) (pc : ∀ i ∈ c, 1 ≤ i)
    (ha : PositiveSign a) (hb : PositiveSign b) (hc : PositiveSign c)
    (ka : 128 * a.card ≤ n) (kb : 128 * b.card ≤ n) (kc : 128 * c.card ≤ n) :
    Built n a b c := by
  obtain ⟨x, hx, ax, tx, cx⟩ := start a sa pa hn ka
  obtain ⟨y, hy, ay, ty, cy⟩ := start b sb pb hn kb
  obtain ⟨z, hz, az, tz, cz⟩ := start c sc pc hn kc
  have h : State (n - 5) (x.rest.card + y.rest.card + z.rest.card) x y z :=
    ⟨hx, hy, hz, rfl, by intro; omega⟩
  have hr : Realized 5 x.now y.now z.now := by rw [ax, ay, az]; exact initial
  have hf := finish h hr (tx.symm ▸ ha) (ty.symm ▸ hb) (tz.symm ▸ hc)
  rwa [Nat.add_sub_of_le (show 5 ≤ n by omega), tx, ty, tz] at hf

end MathlibExt.GroupTheory.SparseCycleProduct
