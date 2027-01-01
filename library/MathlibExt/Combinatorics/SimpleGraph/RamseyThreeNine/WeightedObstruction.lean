/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Realization

/-!
# Weighted obstruction to extending a labeled core

For a finite triangle-free graph, the neighbors of a root are independent. Each neighbor defines a
row of adjacent vertices outside the closed neighborhood. If the graph has no independent
eight-set, at most one row misses a given independent six-set there. Assigning nonnegative
integer weights to these tests bounds the total weight missed by all rows.

For weights below `2 ^ 20`, intersecting 20-bit blocks masks out the tests hit by any
vertex of a row. Reduction modulo `2 ^ 20 - 1` gives a lower bound for the sum of the
remaining weights.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

/-- Encode missed weights in base `2 ^ 20`, using zero for each hit.
When every weight is below the base, each occupies a separate 20-bit block. -/
def blocks (s : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (t, w) :: ts => 2 ^ 20 * blocks s ts + (if s &&& t == 0 then w else 0)

/-- Start with `blocks 0 ts` and take its bitwise intersection with `blocks (2 ^ i) ts`
for each set bit `i < n` of `s`. -/
def tally (ts : List (ℕ × ℕ)) (s : ℕ) : ℕ → ℕ
  | 0 => blocks 0 ts
  | n + 1 => if s.testBit n then tally ts s n &&& blocks (2 ^ n) ts else tally ts s n

/-- Pair the enumerated independent six-sets with `ws` in order, stopping at the shorter
list. For every enumerated independent `k`-set, check that its mask fits in `r.size` bits and
that `b * k` plus the tally modulo `2 ^ 20 - 1` is at least `a`. -/
def audit (r : Array ℕ) (ws : List ℕ) (a b k : ℕ) : Bool :=
  let ts := (indeps r r.size 0 6).zip ws
  (indeps r r.size 0 k).all fun s =>
    decide (s < 2 ^ r.size ∧ a ≤ b * k + tally ts s r.size % (2 ^ 20 - 1))

private def charge (s : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (t, w) :: ts => charge s ts + (if s &&& t == 0 then w else 0)

private lemma blocks_and (s u : ℕ) (ts : List (ℕ × ℕ))
    (h : ∀ p ∈ ts, p.2 < 2 ^ 20) :
    blocks s ts &&& blocks u ts = blocks (s ||| u) ts := by
  induction ts with
  | nil => simp [blocks]
  | cons p ts ih =>
    obtain ⟨t, w⟩ := p
    have hw : w < 2 ^ 20 := h _ List.mem_cons_self
    let digit (v : ℕ) := if v &&& t == 0 then w else 0
    have small (v : ℕ) : digit v < 2 ^ 20 := by unfold digit; split <;> omega
    have hd : digit s &&& digit u = digit (s ||| u) := by
      have iff : (s ||| u) &&& t = 0 ↔ s &&& t = 0 ∧ u &&& t = 0 := by
        rw [Nat.and_or_distrib_right]
        constructor
        · intro he
          exact ⟨Nat.eq_zero_of_le_zero (Nat.le_trans Nat.left_le_or (le_of_eq he)),
            Nat.eq_zero_of_le_zero (Nat.le_trans Nat.right_le_or (le_of_eq he))⟩
        · rintro ⟨hs, hu⟩
          simp [hs, hu]
      simp only [digit, beq_iff_eq, iff]
      split_ifs <;> simp_all only [Nat.and_zero, Nat.zero_and, Nat.and_self]
      grind
    have ht := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    apply Nat.eq_of_testBit_eq
    intro j
    change ((2 ^ 20 * blocks s ts + digit s) &&& (2 ^ 20 * blocks u ts + digit u)).testBit j =
      (2 ^ 20 * blocks (s ||| u) ts + digit (s ||| u)).testBit j
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (small _),
      Nat.testBit_two_pow_mul_add _ (small _), Nat.testBit_two_pow_mul_add _ (small _)]
    split
    · rw [← Nat.testBit_and, hd]
    · rw [← Nat.testBit_and, ht]

/-- By `Nat.mod_pow_succ` and `Nat.or_two_pow_eq_add_of_lt`, the low `n + 1` bits of
a number are the bitwise union of its low `n` bits and the contribution of bit `n`. -/
theorem low_succ (s n : ℕ) :
    s % 2 ^ (n + 1) = (s % 2 ^ n) ||| (if s.testBit n then 2 ^ n else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ n) with h | h
  · simp [h]
  · simp [h, Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt s (Nat.two_pow_pos n))]

private lemma tally_eq (ts : List (ℕ × ℕ)) (s n : ℕ)
    (h : ∀ p ∈ ts, p.2 < 2 ^ 20) : tally ts s n = blocks (s % 2 ^ n) ts := by
  induction n with
  | zero => simp [tally, Nat.mod_one]
  | succ n ih =>
    rw [tally, ih, low_succ]
    split
    · exact blocks_and _ _ _ h
    · simp

private lemma charge_lower (s : ℕ) (ts : List (ℕ × ℕ)) :
    blocks s ts % (2 ^ 20 - 1) ≤ charge s ts := by
  induction ts with
  | nil => simp [blocks, charge]
  | cons p ts ih =>
    obtain ⟨t, w⟩ := p
    rw [blocks, charge, Nat.add_mod, Nat.mul_mod,
      show 2 ^ 20 % (2 ^ 20 - 1) = 1 by decide, one_mul, Nat.mod_mod]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add ih (Nat.mod_le _ _))

/-- There exist a list of natural weights below `2 ^ 20` and natural coefficients `a, b` such
that the audits at sizes three through six pass and the paired weights sum to less than `d * a`
after adding `b * room`. This obstructs `d` independent rows of total size at most `room` in
that size range if each independent six-set is missed by at most one row. -/
def Blocked (r : Array ℕ) (d room : ℕ) : Prop :=
  ∃ (ws : List ℕ) (a b : ℕ),
    (∀ w ∈ ws, w < 2 ^ 20) ∧
    (((indeps r r.size 0 6).zip ws).map Prod.snd).sum + b * room < d * a ∧
    ∀ k, 3 ≤ k → k ≤ 6 → audit r ws a b k = true

private theorem charge_upper {V : Type} (N : Finset V) (key : V → ℕ) (ts : List (ℕ × ℕ))
    (h : ∀ p ∈ ts, (N.filter fun x => key x &&& p.1 == 0).card ≤ 1) :
    ∑ x ∈ N, charge (key x) ts ≤ (ts.map Prod.snd).sum := by
  induction ts with
  | nil => simp [charge]
  | cons p ts ih =>
    obtain ⟨t, w⟩ := p
    simp only [charge, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [add_comm w]
    apply Nat.add_le_add (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right w (h _ List.mem_cons_self)).trans (le_of_eq (one_mul _))

/-- Suppose a weight list and coefficients witness `Blocked r d room`. A degree-`d` root in a
finite triangle-free graph cannot have its core labeled by `r` if the rows have sizes three
through six, total size at most `room`, and each independent core set together with all
neighbors of the root missing it has size at most seven. -/
theorem Blocked.elim {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Array ℕ} {d room : ℕ} (h : Blocked r d room)
    (ht : G.CliqueFree 3) (v : V) (hd : G.degree v = d)
    (L : Labels G (Gᶜ.neighborFinset v) r)
    (sizes : ∀ x ∈ G.neighborFinset v, let s := (Gᶜ.neighborFinset v).filter (G.Adj x)
      3 ≤ s.card ∧ s.card ≤ 6)
    (budget : ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card ≤ room)
    (cut : ∀ s ⊆ Gᶜ.neighborFinset v, G.IsIndepSet s →
      s.card + ((G.neighborFinset v).filter (fun x => ∀ y ∈ s, ¬ G.Adj x y)).card ≤ 7) :
    False := by
  obtain ⟨ws, a, b, small, strict, ok⟩ := h
  let M := Gᶜ.neighborFinset v
  let N := G.neighborFinset v
  let row (x : V) := M.filter (G.Adj x)
  let key (x : V) := enc ((row x).map L.f)
  let ts := (indeps r r.size 0 6).zip ws
  have he (x : V) : dec (key x) = (row x).map L.f :=
    Finset.equivBitIndices.apply_symm_apply _
  have lower (x : V) (hx : x ∈ N) : a ≤ b * (row x).card + charge (key x) ts := by
    have mem : key x ∈ indeps r r.size 0 (row x).card := by
      refine (sets_exact L _ _).mpr ⟨row x, Finset.filter_subset .., ?_, rfl, (he x).symm⟩
      exact (G.isIndepSet_neighborSet_of_triangleFree ht x).mono
        (fun _ hy => (Finset.mem_filter.mp hy).2)
    obtain ⟨lo, hi⟩ := sizes x hx
    obtain ⟨hl, hb⟩ := of_decide_eq_true
      (List.all_eq_true.mp (ok (row x).card lo hi) (key x) mem)
    have sm : ∀ p ∈ ts, p.2 < 2 ^ 20 := fun p hp => small p.2 (List.of_mem_zip hp).2
    rw [tally_eq ts _ _ sm, Nat.mod_eq_of_lt hl] at hb
    exact hb.trans (Nat.add_le_add_left (charge_lower _ _) _)
  have upper : ∑ x ∈ N, charge (key x) ts ≤ (ts.map Prod.snd).sum := by
    apply charge_upper
    rintro ⟨t, w⟩ hp
    obtain ⟨s, hs, hi, hc, heq⟩ := (sets_exact L 6 t).mp (List.of_mem_zip hp).1
    have hcut := cut s hs hi
    refine (Finset.card_le_card ?_).trans
      (show (N.filter (fun x => ∀ y ∈ s, ¬ G.Adj x y)).card ≤ 1 from by
        change s.card + (N.filter (fun x => ∀ y ∈ s, ¬ G.Adj x y)).card ≤ 7 at hcut
        omega)
    intro x hx
    obtain ⟨hx, hm⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hx, fun y hy hxy => ?_⟩
    have hdis := (dec_disjoint (key x) t).mpr (beq_iff_eq.mp hm)
    rw [he, ← heq] at hdis
    exact Finset.disjoint_left.mp hdis
      (Finset.mem_map_of_mem L.f (Finset.mem_filter.mpr ⟨hs hy, hxy⟩))
      (Finset.mem_map_of_mem L.f hy)
  have hsum := Finset.sum_le_sum lower
  rw [Finset.sum_const, smul_eq_mul, show N.card = d from hd, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum
  apply Nat.not_le_of_lt strict
  rw [add_comm]
  exact hsum.trans (Nat.add_le_add (Nat.mul_le_mul_left b budget) upper)

/-- If the audits at sizes three through six pass for `ws` and `a, b`, each weight is below
`2 ^ 20` and the paired weights sum to less than `d * a` after adding `b * room`, then this
list and these coefficients witness `Blocked r d room`. -/
theorem of_audits (r : Array ℕ) (d room : ℕ) (ws : List ℕ) (a b : ℕ)
    (small : ws.all (fun w => decide (w < 2 ^ 20)) = true)
    (strict : (((indeps r r.size 0 6).zip ws).map Prod.snd).sum + b * room < d * a)
    (h3 : audit r ws a b 3 = true) (h4 : audit r ws a b 4 = true)
    (h5 : audit r ws a b 5 = true) (h6 : audit r ws a b 6 = true) :
    Blocked r d room := by
  refine ⟨ws, a, b, fun w hw => of_decide_eq_true (List.all_eq_true.mp small w hw),
    strict, ?_⟩
  intro k lo hi
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with rfl | rfl | rfl | rfl
  · exact h3
  · exact h4
  · exact h5
  · exact h6

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
