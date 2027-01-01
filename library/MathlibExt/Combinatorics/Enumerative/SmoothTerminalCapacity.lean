/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SmoothPlateauAreaDist
public import MathlibExt.Combinatorics.Enumerative.CatalanCapacityRecurrence

/-!
# Capacity of smooth words ending at their maximum

Cut just after the penultimate visit to the maximum. In a nonempty intervening block,
smoothness forces both endpoint heights to be one below the maximum. Its contribution to
capacity is the area of the enclosing rectangle minus the sum of its letters. The cut adapts
the Catalan-word decomposition in `CatalanCapacityRecurrence` to steps of size at most one
in either direction.
-/

namespace MetaMathlibExt.SmoothTerminal

open Finset Polynomial LaurentPolynomial catalanCapacityDist_recurrence
  smoothCapacityDist_recurrence

private abbrev Word (n : ℕ) := Fin n → ℕ
private abbrev Step (a b : ℕ) := b ≤ a + 1 ∧ a ≤ b + 1
private abbrev Walk {n} (w : Word n) := ∀ a b : Fin n, b.val = a.val + 1 → Step (w a) (w b)
private abbrev bounded {n} (w : Word n) (i : ℕ) := ∀ k, w k ≤ i
private abbrev ending (n i : ℕ) := wordsBoundedBy (wordsEndingIn (smoothWords n) i) i
private abbrev prior (n i : ℕ) := (smoothWords (n + 1)).filter fun w ↦
  bounded w i ∧ i ≤ w (Fin.last n) + 1
private abbrev low (n i : ℕ) := (prior n i).filter fun w ↦ ∀ k, w k < i
private noncomputable abbrev gaps (n i m : ℕ) := gapsIn (prior n i) i m

private lemma end_mem {n i : ℕ} {w : Word (n + 1)} : w ∈ ending (n + 1) i ↔
    w ∈ smoothWords (n + 1) ∧ w (Fin.last n) = i ∧ bounded w i := by
  simp only [ending, wordsBoundedBy, ending_succ, mem_filter, and_assoc, bounded]

private lemma smooth_append {p m} (v : Word (p + 1)) (u : Word (m + 1)) :
    Fin.append v u ∈ smoothWords (p + 1 + (m + 1)) ↔
      v ∈ smoothWords (p + 1) ∧ (∀ b, 1 ≤ u b) ∧ Walk u ∧ Step (v (Fin.last p)) (u 0) := by
  rw [mem_smoothWords_iff, mem_smoothWords_iff]
  exact append_steps Step v u

private lemma snoc_mem {n i} (hi : 1 ≤ i) (v : Word (n + 1)) :
    Fin.snoc (α := fun _ ↦ ℕ) v i ∈ ending (n + 2) i ↔ v ∈ prior n i := by
  let u : Word 1 := fun _ ↦ i
  have eq : Fin.append v u = Fin.snoc (α := fun _ ↦ ℕ) v i := Fin.append_right_eq_snoc ..
  rw [end_mem, Fin.snoc_last, ← eq, smooth_append]
  simp only [bounded, Fin.forall_fin_add (m := n + 1) (n := 1), Fin.append_left,
    Fin.append_right, u, Walk, Step, hi, forall_const, le_rfl, and_true, true_and, prior,
    mem_filter]
  grind

private lemma sum_prior (n i : ℕ) (hi : 1 ≤ i) : toLaurent (smoothMaxEndCapacityDist (n + 2) i) =
    ∑ w ∈ prior n i, snocWeight i w :=
  dist_eq_sum_snoc_of_iff (fun _ hw ↦ (end_mem.mp hw).2.1) (snoc_mem hi)

private lemma low_sum (n i : ℕ) : (∑ w ∈ low n i, snocWeight i w) =
    toLaurent (smoothMaxEndCapacityDist (n + 1) (i - 1)) := by
  have eq : low n i = ending (n + 1) (i - 1) := by
    ext w
    rw [end_mem]; simp only [low, prior, mem_filter, bounded]
    constructor
    · rintro ⟨⟨hw, _, hl⟩, hlt⟩
      exact ⟨hw, by have := hlt (Fin.last n); omega, fun j ↦ by have := hlt j; omega⟩
    · rintro ⟨hw, he, hb⟩
      have hpos := ((mem_smoothWords_iff w).mp hw).1 (Fin.last n)
      exact ⟨⟨hw, fun j ↦ (hb j).trans (Nat.sub_le ..), by omega⟩, fun j ↦ by have := hb j; omega⟩
  rw [eq]; exact sum_snocWeight_max (smoothWords (n + 1)) (i - 1) i

private lemma zero_sum (n i : ℕ) : (∑ w ∈ gaps n i 0, snocWeight i w) =
    toLaurent (smoothMaxEndCapacityDist (n + 1) i) := by
  have eq : gaps n i 0 = ending (n + 1) i := by
    ext w
    rw [mem_gapsIn_zero, end_mem]; simp only [prior, mem_filter]
    constructor
    · rintro ⟨⟨hw, hb, _⟩, hi⟩; exact ⟨hw, le_antisymm (hb _) hi, hb⟩
    · rintro ⟨hw, he, hb⟩; exact ⟨⟨hw, hb, by omega⟩, he.ge⟩
  rw [eq]; exact sum_snocWeight_max (smoothWords (n + 1)) i i

private lemma split_prior (n i : ℕ) : (∑ w ∈ prior n i, snocWeight i w) =
    (∑ w ∈ low n i, snocWeight i w) +
      ∑ m ∈ Icc 0 (n + 1 - i), ∑ w ∈ gaps n i m, snocWeight i w := by
  refine sum_partition_by_gap (prior n i) i (Icc 0 (n + 1 - i)) fun w hw k hki ↦ ?_
  obtain ⟨hp, hz, hs⟩ := (mem_smoothWords_iff w).mp (mem_filter.mp hw).1
  have ht := height_le_index ((mem_catalanWords_iff w).mpr ⟨hp, hz, fun a b h ↦ (hs a b h).1⟩) k
  exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩

-- The letters of a gap form a smooth walk from i-1 to itself below height i.
private abbrev plateau (m j : ℕ) := wordsEndingIn
  ((Fintype.piFinset (fun _ : Fin m ↦ Icc 1 j)).filter fun u ↦
    (∀ a : Fin m, a.val = 0 → u a = j) ∧ Walk u) j

private lemma plateau_mem {m j} {u : Word (m + 1)} : u ∈ plateau (m + 1) j ↔
    (∀ b, 1 ≤ u b ∧ u b ≤ j) ∧ u 0 = j ∧ Walk u ∧ u (Fin.last m) = j := by
  simp only [plateau, ending_succ, mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨⟨hb, hf, hs⟩, hl⟩; exact ⟨hb, hf 0 rfl, hs, hl⟩
  · rintro ⟨hb, hf, hs, hl⟩
    exact ⟨⟨hb, fun k hk ↦ (show k = 0 from Fin.ext hk) ▸ hf, hs⟩, hl⟩

private lemma append_gap {p m i : ℕ} (hi : 1 < i) (v : Word (p + 1)) (u : Word (m + 1)) :
    Fin.append (m := p + 1) (n := m + 1) v u ∈ gaps (p + 1 + m) i (m + 1) ↔
      v ∈ ending (p + 1) i ∧ u ∈ plateau (m + 1) (i - 1) := by
  classical
  have ht : Fin.append (m := p + 1) (n := m + 1) v u (Fin.last (p + 1 + m)) = u (Fin.last m) := by
    rw [← Fin.natAdd_last]; exact Fin.append_right ..
  have hb : bounded (Fin.append (m := p + 1) (n := m + 1) v u) i ↔ bounded v i ∧ bounded u i := by
    unfold bounded; rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
    simp only [Fin.append_left, Fin.append_right]
  simp only [gapsIn, prior, mem_filter, isGap_append v u, ht, end_mem, plateau_mem]
  have ha := smooth_append v u
  change (Fin.append (m := p + 1) (n := m + 1) v u ∈ smoothWords (p + 1 + (m + 1)) ∧ _) ∧ _ ↔ _
  rw [ha]; unfold bounded Step; grind

private lemma weighted_gap (p m i : ℕ) (hi : 1 < i) :
    (∑ w ∈ gaps (p + 1 + m) i (m + 1), snocWeight i w) =
      T (((m + 1) * i : ℕ) : ℤ) * toLaurent (smoothMaxEndCapacityDist (p + 1) i) *
        invert (toLaurent (smoothPlateauAreaDist (m + 1) (i - 1))) :=
  sum_append_snoc (ending (p + 1) i) (plateau (m + 1) (i - 1)) _ (append_gap hi)
    (fun _ hv ↦ (end_mem.mp hv).2.1.ge)
    fun _ hu b ↦ ((plateau_mem.mp hu).1 b).2.trans (Nat.sub_le ..)

private lemma positive_sum {n i m : ℕ} (hi : 1 < i) (hm : m ∈ Icc 1 (n + 1 - i)) :
    (∑ w ∈ gaps n i m, snocWeight i w) =
      T ((m * i : ℕ) : ℤ) * toLaurent (smoothMaxEndCapacityDist (n + 1 - m) i) *
        invert (toLaurent (smoothPlateauAreaDist m (i - 1))) := by
  obtain ⟨_, _⟩ := mem_Icc.mp hm
  have e := weighted_gap (n - m) (m - 1) i hi
  rwa [show n - m + 1 = n + 1 - m by omega,
    show n + 1 - m + (m - 1) = n by omega, show m - 1 + 1 = m by omega] at e

end MetaMathlibExt.SmoothTerminal

namespace MetaMathlibExt

open Polynomial LaurentPolynomial

/-- **Recurrence for the capacity distribution of smooth words ending in their largest letter.**
Let $s(n, i; q)$ be the capacity distribution of the smooth words of length $n$ that end in $i$ and
have largest letter $i$, and let $t(m, j; q)$ be the area distribution (the area of a word is the
sum of its letters) of the words of length $m$ over $\{1, \dots, j\}$ that begin and end with $j$
and whose adjacent letters differ by at most $1$. For $1 < i < n$, in the ring
$\mathbb{Z}[q, q^{-1}]$ of Laurent polynomials,
$$
s(n, i; q) = s(n - 1, i; q) + s(n - 1, i - 1; q) +
\sum_{m=1}^{n-i-1} q^{mi}\, s(n - m - 1, i; q)\, t(m, i - 1; 1/q).
$$

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 7 (`integers-2025-A5-lem-7`). -/
public theorem smoothMaxEndCapacityDist_recurrence (n i : ℕ) (hi : 1 < i) (hin : i < n) :
    toLaurent (smoothMaxEndCapacityDist n i) =
      toLaurent (smoothMaxEndCapacityDist (n - 1) i) +
        toLaurent (smoothMaxEndCapacityDist (n - 1) (i - 1)) +
        ∑ m ∈ Finset.Icc 1 (n - i - 1),
          T ((m * i : ℕ) : ℤ) * toLaurent (smoothMaxEndCapacityDist (n - m - 1) i) *
            invert (toLaurent (smoothPlateauAreaDist m (i - 1))) := by
  classical
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  have range_eq : Finset.Icc 0 (p + 1 - i) = insert 0 (Finset.Icc 1 (p + 1 - i)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [SmoothTerminal.sum_prior p i (by omega), SmoothTerminal.split_prior, range_eq,
    Finset.sum_insert (by simp), SmoothTerminal.zero_sum, SmoothTerminal.low_sum]
  simp only [show p + 2 - 1 = p + 1 by omega, show p + 2 - i - 1 = p + 1 - i by omega,
    show ∀ m, p + 2 - m - 1 = p + 1 - m from fun m ↦ by omega]
  rw [add_left_comm, ← add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun m hm ↦ SmoothTerminal.positive_sum hi hm

end MetaMathlibExt
