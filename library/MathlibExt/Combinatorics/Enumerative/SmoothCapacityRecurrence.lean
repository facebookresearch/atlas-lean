/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacity
public import MathlibExt.Combinatorics.Enumerative.SmoothPlateauAreaDist
public import MathlibExt.Combinatorics.Enumerative.CatalanCapacityRecurrence

/-!
# Capacity recurrence for smooth words

Delete the final letter `i` of a smooth word, then split at the rightmost remaining letter at
least `i`, if there is one. A nonempty intervening block of length `m` stays below `i`, so it
starts and ends with `i - 1`, and it contributes `m * i - wordArea` to the capacity.
-/

namespace MetaMathlibExt

open Finset Polynomial LaurentPolynomial catalanCapacityDist_recurrence

namespace smoothCapacityDist_recurrence

private theorem smooth_catalan {n : ℕ} {w : Fin n → ℕ} (hw : w ∈ smoothWords n) :
    w ∈ catalanWords n := by
  obtain ⟨h1, h0, hs⟩ := (mem_smoothWords_iff w).mp hw
  exact (mem_catalanWords_iff w).mpr ⟨h1, h0, fun a b h => (hs a b h).1⟩

/-- A concatenation of two nonempty words has positive letters, starts at one and follows
`R` at every step iff the left word satisfies all three conditions, the right word is positive
and follows `R`, and their boundary letters are related by `R`. -/
public theorem append_steps (R : ℕ → ℕ → Prop) {p m : ℕ}
    (v : Fin (p + 1) → ℕ) (u : Fin (m + 1) → ℕ) :
    ((∀ a, 1 ≤ Fin.append v u a) ∧ (∀ a, a.val = 0 → Fin.append v u a = 1) ∧
      ∀ a b, b.val = a.val + 1 → R (Fin.append v u a) (Fin.append v u b)) ↔
      ((∀ a, 1 ≤ v a) ∧ (∀ a, a.val = 0 → v a = 1) ∧ ∀ a b, b.val = a.val + 1 → R (v a) (v b)) ∧
      (∀ b, 1 ≤ u b) ∧ (∀ a b, b.val = a.val + 1 → R (u a) (u b)) ∧ R (v (Fin.last p)) (u 0) := by
  constructor
  · rintro ⟨hpos, hzero, hstep⟩
    have hj := hstep ((Fin.last p).castAdd (m + 1)) ((0 : Fin (m + 1)).natAdd (p + 1)) rfl
    refine ⟨⟨fun a => ?_, fun a ha => ?_, fun a b hab => ?_⟩, fun b => ?_,
      fun a b hab => ?_, ?_⟩
    · simpa using hpos (a.castAdd (m + 1))
    · simpa using hzero (a.castAdd (m + 1)) ha
    · simpa using hstep (a.castAdd (m + 1)) (b.castAdd (m + 1)) hab
    · simpa using hpos (b.natAdd (p + 1))
    · simpa using hstep (a.natAdd (p + 1)) (b.natAdd (p + 1)) (by simp [hab, Nat.add_assoc])
    · simpa using hj
  · rintro ⟨⟨hp, hz, hs⟩, ht, hs', hj⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
      simpa only [Fin.append_left, Fin.append_right] using And.intro hp ht
    · rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right]
      exact ⟨hz, fun _ h => by omega⟩
    · rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
      constructor <;> intro a <;> rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)] <;>
        simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right]
      · refine ⟨hs a, ?_⟩
        intro b hab
        have ea : a = Fin.last p := Fin.ext (by have := a.isLt; simp; omega)
        have eb : b = 0 := Fin.ext (by rw [Fin.val_zero]; have := a.isLt; omega)
        rw [ea, eb]
        exact hj
      · refine ⟨fun b hab => ?_, fun b hab => hs' a b (by omega)⟩
        have := b.isLt
        omega

private theorem append_mem {p m : ℕ} (v : Fin (p + 1) → ℕ) (u : Fin (m + 1) → ℕ) :
    Fin.append v u ∈ smoothWords (p + 1 + (m + 1)) ↔
      v ∈ smoothWords (p + 1) ∧ (∀ b, 1 ≤ u b) ∧
      (∀ a b : Fin (m + 1), b.val = a.val + 1 → u b ≤ u a + 1 ∧ u a ≤ u b + 1) ∧
      u 0 ≤ v (Fin.last p) + 1 ∧ v (Fin.last p) ≤ u 0 + 1 := by
  rw [mem_smoothWords_iff, mem_smoothWords_iff]
  exact append_steps (fun a b => b ≤ a + 1 ∧ a ≤ b + 1) v u

-- The prefixes that a final letter `i` extends to a smooth word.
private def preceding (n i : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (smoothWords (n + 1)).filter fun w => i ≤ w (Fin.last n) + 1 ∧ w (Fin.last n) ≤ i + 1

private theorem mem_snoc_ending {n i : ℕ} (hi : 1 ≤ i) (v : Fin (n + 1) → ℕ) :
    Fin.snoc (α := fun _ => ℕ) v i ∈ wordsEndingIn (smoothWords (n + 2)) i ↔
      v ∈ preceding n i := by
  let u : Fin 1 → ℕ := fun _ => i
  have e : Fin.append v u = Fin.snoc (α := fun _ => ℕ) v i := Fin.append_right_eq_snoc ..
  rw [ending_succ, mem_filter, Fin.snoc_last, ← e, append_mem (m := 0)]
  simp [u, hi, preceding]

/-- If every word in `S` ends in `i` and appending `i` to a prefix gives a word in `S`
exactly for prefixes in `P`, the capacity distribution of `S` is the sum of the resulting
Laurent weights over `P`. -/
public theorem dist_eq_sum_snoc_of_iff {n i : ℕ} {S : Finset (Fin (n + 2) → ℕ)}
    {P : Finset (Fin (n + 1) → ℕ)} (hl : ∀ w ∈ S, w (Fin.last (n + 1)) = i)
    (hp : ∀ v, Fin.snoc (α := fun _ => ℕ) v i ∈ S ↔ v ∈ P) :
    toLaurent (capacityDist S) = ∑ v ∈ P, snocWeight i v := by
  have last : ∀ w ∈ S, Fin.snoc (α := fun _ => ℕ) (Fin.init w) i = w := by
    intro w hw
    rw [← hl w hw, Fin.snoc_init_self]
  simp only [capacityDist, map_sum, toLaurent_X_pow]
  symm
  refine sum_nbij' (Fin.snoc (α := fun _ => ℕ) · i) Fin.init (fun w hw => (hp w).mpr hw)
    ?_ (fun w _ => Fin.init_snoc ..) last (fun _ _ => rfl)
  intro w hw
  apply (hp _).mp
  rwa [last w hw]

private theorem dist_eq_sum_snoc {n i : ℕ} (hi : 1 ≤ i) :
    toLaurent (smoothCapacityDist (n + 2) i) = ∑ v ∈ preceding n i, snocWeight i v := by
  apply dist_eq_sum_snoc_of_iff _ (mem_snoc_ending hi)
  intro w hw
  rw [ending_succ, mem_filter] at hw
  exact hw.2

/-- The words in `S` whose rightmost letter at least `i` is followed by exactly `m` letters. -/
@[expose] public noncomputable def gapsIn {n : ℕ} (S : Finset (Fin (n + 1) → ℕ)) (i m : ℕ) :
    Finset (Fin (n + 1) → ℕ) := by
  classical
  exact S.filter (IsGap i m)

private noncomputable abbrev gapWords (n i m : ℕ) := gapsIn (preceding n i) i m

private noncomputable def lowWords (n i : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (preceding n i).filter fun w => ∀ k, w k < i

/-- The suffix after the rightmost letter at least `i` is empty exactly for words in `S`
whose last letter is at least `i`. -/
public theorem mem_gapsIn_zero {n i : ℕ} {S : Finset (Fin (n + 1) → ℕ)} {w : Fin (n + 1) → ℕ} :
    w ∈ gapsIn S i 0 ↔ w ∈ S ∧ i ≤ w (Fin.last n) := by
  classical
  rw [gapsIn, mem_filter]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨k, hk, hki, _⟩
    rwa [← show k = Fin.last n from Fin.ext hk]
  · exact fun h => ⟨Fin.last n, rfl, h, fun a ha => ((Fin.le_last a).not_gt ha).elim⟩

-- With no gap, the penultimate letter is `i` or `i + 1` and the final letter adds no water.
private theorem gap_zero (n i : ℕ) :
    gapWords n i 0 = ((smoothWords (n + 1)).filter fun w => w (Fin.last n) = i) ∪
      (smoothWords (n + 1)).filter fun w => w (Fin.last n) = i + 1 := by
  ext w
  simp only [gapWords, mem_gapsIn_zero, preceding, mem_filter, mem_union]
  constructor
  · rintro ⟨⟨hw, _, h2⟩, hki⟩
    rcases Nat.eq_or_lt_of_le hki with h | h
    · exact Or.inl ⟨hw, h.symm⟩
    · exact Or.inr ⟨hw, by omega⟩
  · rintro (⟨hw, h⟩ | ⟨hw, h⟩) <;> exact ⟨⟨hw, by omega, by omega⟩, by omega⟩

private theorem sum_gap_zero (n i : ℕ) :
    (∑ w ∈ gapWords n i 0, snocWeight i w) =
      toLaurent (smoothCapacityDist (n + 1) i) +
        toLaurent (smoothCapacityDist (n + 1) (i + 1)) := by
  rw [gap_zero, sum_union (disjoint_filter.mpr fun _ _ h h' => by omega)]
  simp only [smoothCapacityDist, ending_succ, capacityDist, map_sum, toLaurent_X_pow]
  congr 1
  · refine sum_congr rfl fun w hw => ?_
    rw [snocWeight, capacity_snoc w i (Or.inr (mem_filter.mp hw).2.ge)]
  · refine sum_congr rfl fun w hw => ?_
    rw [snocWeight, capacity_snoc w i (Or.inr (by rw [(mem_filter.mp hw).2]; omega))]

private theorem lowWords_eq (n i : ℕ) :
    lowWords n i = wordsBoundedBy (wordsEndingIn (smoothWords (n + 1)) (i - 1)) (i - 1) := by
  ext w
  simp only [lowWords, preceding, wordsBoundedBy, ending_succ, mem_filter]
  constructor
  · rintro ⟨⟨hw, hl, _⟩, ha⟩
    have := ha (Fin.last n)
    exact ⟨⟨hw, by omega⟩, fun k => by have := ha k; omega⟩
  · rintro ⟨⟨hw, hl⟩, ha⟩
    have hp := ((mem_smoothWords_iff w).mp hw).1 (Fin.last n)
    exact ⟨⟨hw, by omega, by omega⟩, fun k => by have := ha k; omega⟩

/-- On the words of `S` ending at their maximum `j`, summing the capacity weights after
appending any letter `i` gives the original capacity distribution in the Laurent ring. -/
public theorem sum_snocWeight_max {n : ℕ} (S : Finset (Fin (n + 1) → ℕ)) (j i : ℕ) :
    (∑ w ∈ wordsBoundedBy (wordsEndingIn S j) j, snocWeight i w) =
      toLaurent (capacityDist (wordsBoundedBy (wordsEndingIn S j) j)) := by
  simp only [capacityDist, map_sum, toLaurent_X_pow, wordsBoundedBy, ending_succ]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨hw, hbound⟩ := mem_filter.mp hw
  have e := (mem_filter.mp hw).2
  rw [snocWeight, capacity_snoc w i (Or.inl fun k => e.symm ▸ hbound k)]

private theorem sum_low (n i : ℕ) :
    (∑ w ∈ lowWords n i, snocWeight i w) =
      toLaurent (smoothMaxEndCapacityDist (n + 1) (i - 1)) := by
  rw [lowWords_eq, sum_snocWeight_max]
  rfl

/-- Split the sum of the capacity weights after appending `i` to words in `S` according to
whether the original word stays below `i`, and otherwise by the number of letters after its
rightmost letter at least `i`. For every occurrence of a letter at least `i` in a word in `S`,
`I` must contain the length of the suffix after that occurrence. -/
public theorem sum_partition_by_gap {n : ℕ} (S : Finset (Fin (n + 1) → ℕ)) (i : ℕ) (I : Finset ℕ)
    (hI : ∀ w ∈ S, ∀ k, i ≤ w k → n - k.val ∈ I) :
    (∑ w ∈ S, snocWeight i w) =
      (∑ w ∈ S.filter (fun w => ∀ k, w k < i), snocWeight i w) +
        ∑ m ∈ I, ∑ w ∈ gapsIn S i m, snocWeight i w := by
  classical
  have partition : S = S.filter (fun w => ∀ k, w k < i) ∪ I.biUnion (gapsIn S i) := by
    ext w
    constructor
    · intro hw
      let s := (univ : Finset (Fin (n + 1))).filter fun k => i ≤ w k
      by_cases hs : s.Nonempty
      · let k := s.max' hs
        have ht : i ≤ w k := (mem_filter.mp (max'_mem s hs)).2
        refine mem_union_right _ (mem_biUnion.mpr ⟨n - k.val, hI w hw k ht, ?_⟩)
        refine mem_filter.mpr ⟨hw, k, ?_, ht, fun a ha => ?_⟩
        · have := k.isLt
          omega
        · exact lt_of_not_ge fun h => ha.not_ge (le_max' s a (mem_filter.mpr ⟨mem_univ _, h⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hw, fun a => lt_of_not_ge fun ha =>
          hs ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩⟩)
    · intro hw
      rcases mem_union.mp hw with hl | ht
      · exact (mem_filter.mp hl).1
      · obtain ⟨m, _, hm⟩ := mem_biUnion.mp ht
        exact (mem_filter.mp hm).1
  conv_lhs => rw [partition]
  rw [sum_union, sum_biUnion]
  · intro m _ m' _ hne
    exact disjoint_left.mpr fun w hm hm' =>
      hne (gap_unique (mem_filter.mp hm).2 (mem_filter.mp hm').2)
  · apply disjoint_left.mpr
    intro w hl ht
    obtain ⟨m, _, hm⟩ := mem_biUnion.mp ht
    obtain ⟨k, _, hk, _⟩ := (mem_filter.mp hm).2
    exact ((mem_filter.mp hl).2 k).not_ge hk

private theorem sum_partition (n i : ℕ) :
    (∑ w ∈ preceding n i, snocWeight i w) =
      (∑ w ∈ lowWords n i, snocWeight i w) +
        ∑ m ∈ Icc 0 (n + 1 - i), ∑ w ∈ gapWords n i m, snocWeight i w := by
  apply sum_partition_by_gap (preceding n i) i (Icc 0 (n + 1 - i))
  intro w hw k ht
  have hkl := ht.trans (height_le_index (smooth_catalan (mem_filter.mp hw).1) k)
  exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩

/-- Length-`m` words with letters in `[1, j]`, both endpoints equal to `j` and consecutive
letters related by `R`. There are none at length zero. -/
@[expose] public def plateauWordsFor (R : ℕ → ℕ → Prop) [DecidableRel R] (m j : ℕ) :
    Finset (Fin m → ℕ) :=
  wordsEndingIn ((Fintype.piFinset fun _ : Fin m => Finset.Icc 1 j).filter fun w =>
    (∀ i : Fin m, i.val = 0 → w i = j) ∧
      ∀ i k : Fin m, k.val = i.val + 1 → R (w i) (w k)) j

/-- A word of positive length belongs to `plateauWordsFor R` at height `j` iff all its letters
lie between `1` and `j`, it starts and ends at `j` and each adjacent pair satisfies `R`. -/
public theorem plateau_mem (R : ℕ → ℕ → Prop) [DecidableRel R] {m j : ℕ} (u : Fin (m + 1) → ℕ) :
    u ∈ plateauWordsFor R (m + 1) j ↔
      (∀ b, 1 ≤ u b ∧ u b ≤ j) ∧ u 0 = j ∧
      (∀ a b : Fin (m + 1), b.val = a.val + 1 → R (u a) (u b)) ∧ u (Fin.last m) = j := by
  rw [plateauWordsFor, ending_succ]
  simp only [mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨⟨hb, h0, hs⟩, hl⟩
    exact ⟨hb, h0 0 rfl, hs, hl⟩
  · rintro ⟨hb, h0, hs, hl⟩
    exact ⟨⟨hb, fun a ha => by rwa [show a = 0 from Fin.ext ha], hs⟩, hl⟩

private abbrev plateauWords := plateauWordsFor (fun a b => b ≤ a + 1 ∧ a ≤ b + 1)

/-- In the concatenation of two nonempty words, the rightmost letter at least `i` is at the
end of the left block iff that block ends at or above `i` and the right block stays below `i`. -/
public theorem isGap_append {p m i : ℕ} (v : Fin (p + 1) → ℕ) (u : Fin (m + 1) → ℕ) :
    IsGap (n := p + 1 + m) i (m + 1) (Fin.append (m := p + 1) (n := m + 1) v u) ↔
      i ≤ v (Fin.last p) ∧ ∀ b, u b < i := by
  let w : Fin (p + 1 + m + 1) → ℕ := Fin.append (m := p + 1) (n := m + 1) v u
  let k := (Fin.last p).castAdd (m + 1)
  have hk : k.val + (m + 1) = p + 1 + m := by
    change p + (m + 1) = p + 1 + m
    omega
  have hkt : ∀ a : Fin (p + 1), ¬ k < a.castAdd (m + 1) := fun a h =>
    (Fin.le_last a).not_gt (show Fin.last p < a from h)
  have hkr (b : Fin (m + 1)) : k < b.natAdd (p + 1) := by
    exact castAdd_lt_natAdd (Fin.last p) b
  constructor
  · rintro ⟨a, ha, hv, hu⟩
    have e : a = k := Fin.ext (by omega)
    subst a
    exact ⟨by simpa only [w, k, Fin.append_left] using hv,
      fun b => by simpa only [w, Fin.append_right] using hu _ (hkr b)⟩
  · rintro ⟨hv, hu⟩
    refine ⟨k, hk, by simpa only [w, k, Fin.append_left] using hv, ?_⟩
    change ∀ a : Fin (p + 1 + (m + 1)), k < a → w a < i
    rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
    exact ⟨fun a ha => (hkt a ha).elim,
      fun b _ => by simpa only [w, Fin.append_right] using hu b⟩

-- For a prescribed positive gap, splitting and concatenating are inverse operations: the letter
-- before the gap must be `i` and the gap a word from `i - 1` to `i - 1` below `i`.
private theorem append_mem_gap {p m i : ℕ} (v : Fin (p + 1) → ℕ) (u : Fin (m + 1) → ℕ) :
    Fin.append v u ∈ gapWords (p + 1 + m) i (m + 1) ↔
      v ∈ wordsEndingIn (smoothWords (p + 1)) i ∧ u ∈ plateauWords (m + 1) (i - 1) := by
  let w : Fin (p + 1 + m + 1) → ℕ := Fin.append (m := p + 1) (n := m + 1) v u
  have ht : w (Fin.last (p + 1 + m)) = u (Fin.last m) := by
    rw [← Fin.natAdd_last]
    exact Fin.append_right ..
  have hgap : IsGap (n := p + 1 + m) i (m + 1) w ↔
      i ≤ v (Fin.last p) ∧ ∀ b, u b < i := isGap_append v u
  have hmem : w ∈ smoothWords (p + 1 + m + 1) ↔
      v ∈ smoothWords (p + 1) ∧ (∀ b, 1 ≤ u b) ∧
      (∀ a b : Fin (m + 1), b.val = a.val + 1 → u b ≤ u a + 1 ∧ u a ≤ u b + 1) ∧
      u 0 ≤ v (Fin.last p) + 1 ∧ v (Fin.last p) ≤ u 0 + 1 := append_mem v u
  change w ∈ gapWords (p + 1 + m) i (m + 1) ↔ _
  simp only [gapWords, gapsIn, preceding, mem_filter, hgap, ht, hmem, plateauWords,
    plateau_mem, ending_succ]
  constructor
  · rintro ⟨⟨⟨hv, hpos, hstep, hj, hj'⟩, hl, _⟩, hvi, hlt⟩
    have h0 := hlt 0
    have hL := hlt (Fin.last m)
    exact ⟨⟨hv, by omega⟩, fun b => ⟨hpos b, by have := hlt b; omega⟩, by omega, hstep,
      by omega⟩
  · rintro ⟨⟨hv, hvi⟩, hb, h0, hstep, hl⟩
    have hi : 1 < i := by have := (hb 0).1; omega
    exact ⟨⟨⟨hv, fun b => (hb b).1, hstep, by omega, by omega⟩, by omega, by omega⟩, by omega,
      fun b => by have := (hb b).2; omega⟩

/-- Suppose `G` consists exactly of the concatenations of words in `S` and `U`, where words
in `S` end at or above `i` and letters in `U` are at most `i`. After appending `i`, the suffix
contributes its length times `i` minus its area to the capacity, giving a product of Laurent
polynomials. -/
public theorem sum_append_snoc {p m i : ℕ} (S : Finset (Fin (p + 1) → ℕ))
    (U : Finset (Fin (m + 1) → ℕ)) (G : Finset (Fin (p + 1 + m + 1) → ℕ))
    (hG : ∀ v u, Fin.append (m := p + 1) (n := m + 1) v u ∈ G ↔ v ∈ S ∧ u ∈ U)
    (hS : ∀ v ∈ S, i ≤ v (Fin.last p)) (hU : ∀ u ∈ U, ∀ b, u b ≤ i) :
    (∑ w ∈ G, snocWeight i w) =
      T (((m + 1) * i : ℕ) : ℤ) * toLaurent (capacityDist S) * invert (toLaurent (areaDist U)) := by
  let L : LaurentPolynomial ℤ := T (((m + 1) * i : ℕ) : ℤ)
  change _ = L * toLaurent (capacityDist S) * invert (toLaurent (areaDist U))
  simp only [capacityDist, areaDist, map_sum, toLaurent_X_pow, invert_T, mul_sum, sum_mul]
  rw [sum_comm]
  rw [← Finset.sum_product (f := fun x : (Fin (p + 1) → ℕ) × (Fin (m + 1) → ℕ) =>
    L * T (wordCapacity x.1 : ℤ) * T (-(wordArea x.2 : ℤ)))]
  symm
  refine Finset.sum_nbij' (fun x => Fin.append (m := p + 1) (n := m + 1) x.1 x.2)
    (fun w => (fun a => w (a.castAdd (m + 1)), fun b => w (b.natAdd (p + 1))))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (hG x.1 x.2).mpr (mem_product.mp hx)
  · intro w hw
    apply mem_product.mpr
    apply (hG _ _).mp
    rwa [Fin.append_castAdd_natAdd]
  · rintro ⟨v, u⟩ _
    simp only [Fin.append_left, Fin.append_right]
  · intro w _
    exact Fin.append_castAdd_natAdd
  · rintro ⟨v, u⟩ hx
    have hm := mem_product.mp hx
    have hv := hS v hm.1
    have hu' := hU u hm.2
    have ha := area_le_mul u hu'
    simp only [snocWeight, capacity_append_snoc v u hv hu', Nat.cast_add, Nat.cast_sub ha, L,
      ← T_add]
    congr 1
    abel

private theorem sum_gap_pos (p m i : ℕ) :
    (∑ w ∈ gapWords (p + 1 + m) i (m + 1), snocWeight i w) =
      T (((m + 1) * i : ℕ) : ℤ) * toLaurent (smoothCapacityDist (p + 1) i) *
        invert (toLaurent (smoothPlateauAreaDist (m + 1) (i - 1))) := by
  apply sum_append_snoc (wordsEndingIn (smoothWords (p + 1)) i) (plateauWords (m + 1) (i - 1))
    _ append_mem_gap
  · intro v hv
    rw [ending_succ, mem_filter] at hv
    exact hv.2.ge
  · intro u hu b
    exact (((plateau_mem _ u).mp hu).1 b).2.trans (Nat.sub_le ..)

private theorem sum_gap (n i m : ℕ) (hi : 1 < i) (hm : m ∈ Icc 1 (n + 1 - i)) :
    (∑ w ∈ gapWords n i m, snocWeight i w) =
      T ((m * i : ℕ) : ℤ) * toLaurent (smoothCapacityDist (n + 1 - m) i) *
        invert (toLaurent (smoothPlateauAreaDist m (i - 1))) := by
  rw [mem_Icc] at hm
  have h : n + 1 - m + (m - 1) = n := by omega
  have h' : n + 1 - m = (n - m) + 1 := by omega
  have hs : (m - 1) + 1 = m := by omega
  have e := sum_gap_pos (n - m) (m - 1) i
  rwa [← h', hs, h] at e

end smoothCapacityDist_recurrence

open smoothCapacityDist_recurrence in
/-- **Recurrence for the capacity distribution of smooth words by last letter.** Let $r(n, i; q)$
be the capacity distribution of the smooth words of length $n$ ending in $i$, let $s(n, i; q)$ be
that of those smooth words of length $n$ ending in $i$ whose largest letter is $i$, and let
$t(m, j; q)$ be the area distribution (the area of a word is the sum of its letters) of the words
of length $m$ over $\{1, \dots, j\}$ that begin and end with $j$ and whose adjacent letters
differ by at most $1$. For $1 < i < n$, in the ring $\mathbb{Z}[q, q^{-1}]$ of Laurent
polynomials,
$$
r(n, i; q) = r(n - 1, i; q) + r(n - 1, i + 1; q) + s(n - 1, i - 1; q) +
\sum_{m=1}^{n-i-1} q^{mi}\, r(n - m - 1, i; q)\, t(m, i - 1; 1/q).
$$

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 7 (`integers-2025-A5-lem-7`). -/
public theorem smoothCapacityDist_recurrence (n i : ℕ) (hi : 1 < i) (hin : i < n) :
    toLaurent (smoothCapacityDist n i) =
      toLaurent (smoothCapacityDist (n - 1) i) + toLaurent (smoothCapacityDist (n - 1) (i + 1)) +
        toLaurent (smoothMaxEndCapacityDist (n - 1) (i - 1)) +
        ∑ m ∈ Finset.Icc 1 (n - i - 1),
          T ((m * i : ℕ) : ℤ) * toLaurent (smoothCapacityDist (n - m - 1) i) *
            invert (toLaurent (smoothPlateauAreaDist m (i - 1))) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  rw [dist_eq_sum_snoc (by omega : 1 ≤ i), sum_partition, sum_low]
  have hIcc : Icc 0 (k + 1 - i) = insert 0 (Icc 1 (k + 1 - i)) := by
    ext m
    simp only [mem_Icc, mem_insert]
    omega
  rw [hIcc, sum_insert (by simp), sum_gap_zero, sum_congr rfl fun m hm => sum_gap k i m hi hm]
  simp only [show k + 2 - 1 = k + 1 by omega,
    show k + 2 - i - 1 = k + 1 - i by omega,
    show ∀ m, k + 2 - m - 1 = k + 1 - m from fun m => by omega]
  abel

end MetaMathlibExt
