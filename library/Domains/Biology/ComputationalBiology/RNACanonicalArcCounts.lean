/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.RNAEndpointDistance
public import Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics

/-!
# Arc counts of canonical RNA secondary structures

For every minimum arc length and minimum stack length, the counts by number of arcs
sum to the number of canonical structures. At stack bound one this sum is a Waterman
number. At minimum arc length two the unmarked series is the length series of
`RNAEndpointDistance`.
-/

public section

namespace Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics

open Cslib.Bioinformatics.RNA.PartitionFunction
open RNAEndpointDistance (StackBound stackBound_one)
open Finset

open Classical in
/-- **Canonical secondary structures.** On the positions $0,\ldots,n-1$, take noncrossing
sets of arcs $(i,j)$ with distinct endpoints, $i<j$ and $j-i\ge\lambda$. Each maximal run
of nested consecutive arcs $(i,j),(i+1,j-1),\ldots$ must have at least $r$ arcs. All pairs
are compatible. Bounds zero and one impose the same restriction for either parameter. -/
noncomputable def canonicalStructs (lam r n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (structs (lam - 1) n).filter (StackBound r)

/-- **Arc counts.** The number of canonical structures on $n$ positions with minimum arc
length $\lambda$, minimum stack length $r$ and exactly $l$ arcs. -/
noncomputable def canonicalArcCount (lam r n l : ℕ) : ℕ :=
  ((canonicalStructs lam r n).filter fun P => P.card = l).card

/-- **Arc-marked series.** For a real marker $y$, the coefficient of $x^n$ is the sum of
$y^l$ over canonical structures on $n$ positions with minimum arc length $\lambda$ and
minimum stack length $r$, where $l$ is the number of arcs of the structure. -/
noncomputable def canonicalArcSeries (lam r : ℕ) (y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑ l ∈ range (n / 2 + 1), (canonicalArcCount lam r n l : ℝ) * y ^ l

/-- **Arc frequencies.** The probability of exactly $l$ arcs under the uniform distribution
on canonical structures on $n$ positions with minimum arc length $\lambda$ and minimum
stack length $r$, including the empty structure at $n=0$. -/
noncomputable def canonicalArcFrequency (lam r n l : ℕ) : ℝ :=
  (canonicalArcCount lam r n l : ℝ) / (canonicalStructs lam r n).card

variable {lam r n l : ℕ} {P : Finset (ℕ × ℕ)}

theorem mem_canonicalStructs : P ∈ canonicalStructs lam r n ↔
    P ∈ structs (lam - 1) n ∧ StackBound r P := by
  classical
  rw [canonicalStructs, mem_filter]

theorem canonicalArcCount_eq (lam r n l : ℕ) :
    canonicalArcCount lam r n l = ((canonicalStructs lam r n).filter fun P => P.card = l).card := by
  rw [canonicalArcCount]

theorem coeff_canonicalArcSeries (lam r n : ℕ) (y : ℝ) :
    PowerSeries.coeff n (canonicalArcSeries lam r y) =
      ∑ l ∈ range (n / 2 + 1), (canonicalArcCount lam r n l : ℝ) * y ^ l := by
  rw [canonicalArcSeries, PowerSeries.coeff_mk]

theorem canonicalArcFrequency_eq (lam r n l : ℕ) :
    canonicalArcFrequency lam r n l =
      (canonicalArcCount lam r n l : ℝ) / (canonicalStructs lam r n).card := by
  rw [canonicalArcFrequency]

theorem canonicalArcFrequency_nonneg (lam r n l : ℕ) :
    0 ≤ canonicalArcFrequency lam r n l := by
  rw [canonicalArcFrequency_eq]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Empty structure.** For all lengths and both bounds, the empty arc set is canonical. -/
theorem empty_mem_canonicalStructs (lam r n : ℕ) : ∅ ∈ canonicalStructs lam r n := by
  rw [mem_canonicalStructs, structs, mem_structures]
  exact ⟨by constructor <;> simp, by simp [StackBound]⟩

/-- **Zero arcs.** Exactly one canonical structure on $n$ positions has no arcs, for any
minimum arc length $\lambda$ and minimum stack length $r$. -/
theorem canonicalArcCount_zero (lam r n : ℕ) : canonicalArcCount lam r n 0 = 1 := by
  have h : ((canonicalStructs lam r n).filter fun P => P.card = 0) = {∅} := by
    ext P
    rw [mem_filter, card_eq_zero, mem_singleton]
    exact ⟨And.right, fun h => ⟨h.symm ▸ empty_mem_canonicalStructs lam r n, h⟩⟩
  rw [canonicalArcCount, h, card_singleton]

private theorem card_le_half (hP : P ∈ canonicalStructs lam r n) : P.card ≤ n / 2 := by
  have := unpaired_add_two_mul_card (mem_canonicalStructs.mp hP).1
  omega

-- An arc with largest left endpoint has no immediately inner arc. The required
-- outward extensions have distinct right endpoints.
private theorem stackBound_le_card (h : StackBound r P) (hne : P.Nonempty) : r ≤ P.card := by
  obtain ⟨p, hp, hmax⟩ := P.exists_max_image Prod.fst hne
  have hinner : ¬ ∃ q ∈ P, q.1 = p.1 + 1 ∧ p.2 = q.2 + 1 := by
    rintro ⟨q, hq, heq, -⟩
    have := hmax q hq
    omega
  have hsub : (range r).image (fun j => p.2 + j) ⊆ P.image Prod.snd := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    obtain ⟨q, hq, -, hright⟩ := h p hp hinner j (mem_range.mp hj)
    exact mem_image.mpr ⟨q, hq, hright⟩
  have hcard := (card_le_card hsub).trans card_image_le
  rwa [card_image_of_injective _ (add_right_injective p.2), card_range] at hcard

/-- **Support of the arc counts.** A nonzero count at $l$ arcs requires $2l\le n$ and
either $l=0$ or $r\le l$, for every minimum arc length $\lambda$. -/
theorem canonicalArcCount_support (h : canonicalArcCount lam r n l ≠ 0) :
    2 * l ≤ n ∧ (l = 0 ∨ r ≤ l) := by
  unfold canonicalArcCount at h
  obtain ⟨P, hP⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hP, hcard⟩ := mem_filter.mp hP
  rw [← hcard]
  constructor
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (card_le_half hP)
  · rcases Nat.eq_zero_or_pos P.card with hz | hp
    · exact Or.inl hz
    · exact Or.inr (stackBound_le_card (mem_canonicalStructs.mp hP).2 (card_pos.mp hp))

/-- **Too many arcs.** No canonical structure on $n$ positions has $l$ arcs if $2l>n$,
regardless of the two length bounds. -/
theorem canonicalArcCount_eq_zero (h : n < 2 * l) : canonicalArcCount lam r n l = 0 := by
  by_contra hne
  exact h.not_ge (canonicalArcCount_support hne).1

/-- **Total count.** For all $\lambda,r,n$, summing the counts from zero through
$\lfloor n/2\rfloor$ gives the number of canonical structures on $n$ positions with
minimum arc length $\lambda$ and minimum stack length $r$. -/
theorem sum_canonicalArcCount (lam r n : ℕ) :
    ∑ l ∈ range (n / 2 + 1), canonicalArcCount lam r n l = (canonicalStructs lam r n).card := by
  symm
  apply card_eq_sum_card_fiberwise (f := Finset.card)
  intro P hP
  exact mem_range.mpr (Nat.lt_succ_of_le (card_le_half hP))

/-- **Waterman count.** At stack bound one, the sum of all arc counts on $n$ positions
with minimum arc length $\lambda$ is the Waterman number for hairpin bound $\lambda-1$
(truncated at zero). -/
theorem sum_canonicalArcCount_one (lam n : ℕ) :
    ∑ l ∈ range (n / 2 + 1), canonicalArcCount lam 1 n l = watermanNumber (lam - 1) n := by
  rw [sum_canonicalArcCount]
  simpa [canonicalStructs, structs, stackBound_one] using
    card_structures_eq_watermanNumber (lam - 1) n

/-- **Unmarked series at minimum arc length two.** With marker one and any minimum stack
length $r$, the series counts the structures of the endpoint-distance model by length. -/
theorem canonicalArcSeries_two_one (r : ℕ) :
    canonicalArcSeries 2 r 1 = RNAEndpointDistance.totalSeries r := by
  ext n
  simp only [canonicalArcSeries, RNAEndpointDistance.totalSeries, PowerSeries.coeff_mk,
    one_pow, mul_one, ← Nat.cast_sum, sum_canonicalArcCount]
  rfl

/-- **Normalisation.** For every length $n$, minimum arc length $\lambda$ and minimum stack
length $r$, the arc frequencies from zero through $\lfloor n/2\rfloor$ sum to one. -/
theorem sum_canonicalArcFrequency (lam r n : ℕ) :
    ∑ l ∈ range (n / 2 + 1), canonicalArcFrequency lam r n l = 1 := by
  have hpos : 0 < (canonicalStructs lam r n).card :=
    card_pos.mpr ⟨∅, empty_mem_canonicalStructs lam r n⟩
  simp only [canonicalArcFrequency, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum,
    sum_canonicalArcCount]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')

end Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics
