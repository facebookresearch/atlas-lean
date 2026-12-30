/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.Labels
public import MathlibExt.NumberTheory.DisjointUnitSums.FactorialDigits
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Separating the three parts of each sum

For a system of labels, take initial denominators free of reserved prime
factors. A correction at a prime power has exactly the reserved primes
of its tag. A final denominator has its own large prime and no other
label's large prime. These rules preserve pairwise disjointness of the
initial sets when the two families of corrections are added.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open Finset

variable {k T Y n : ℕ} {R A U F : Finset ℕ} {σ : ℝ}

/-- The elements of `R` that divide `n`. -/
def marks (R : Finset ℕ) (n : ℕ) := R.filter (· ∣ n)

/-- By `Finset.filter_eq_empty_iff`, an integer with no divisor in `R` has no marks in `R`. -/
theorem Free.marks_eq (h : Free R n) : marks R n = ∅ :=
  filter_eq_empty_iff.mpr h

namespace Labels

variable (L : Labels T k) {i j : Fin k}

/-- For a system of labels `L`, the reserved primes dividing any member of a set of corrections
for tag `L.B i` at stages in `(T, Y]` are exactly the primes in that tag. -/
theorem repair_marks (hu : Repairs L.R σ T Y (L.B i) U) (hn : n ∈ U) :
    marks L.R n = L.B i := by
  obtain ⟨q, _, p, a, d, _, _, hq, hd, rfl⟩ := hu n hn
  ext r
  rw [marks, mem_filter]
  constructor
  · rintro ⟨hr, h⟩
    have hp := (L.odd r hr).1
    have h' := ((hp.dvd_mul.mp (hp.dvd_mul.mp h |>.resolve_right
      (hd.free L.odd r hr))).resolve_left (hq r hr))
    by_contra hh
    apply hp.coprime_iff_not_dvd.mp _ h'
    refine Nat.coprime_prod_right_iff.mpr fun s hs =>
      (Nat.coprime_primes hp (L.odd _ ((L.tag i).subset hs)).1).mpr ?_
    exact fun e => hh (e ▸ hs)
  · intro hr
    have h : r ∣ label (L.B i) := dvd_prod_of_mem (fun x => x) hr
    exact ⟨(L.tag i).subset hr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _⟩

/-- For a system of labels `L` and a final denominator `n` of the form `L.τ i` times a positive
divisor of `T!`, the prime `L.τ j` divides `n` if and only if `j = i`. -/
theorem final_dvd (hf : Final T (L.τ i) n) : L.τ j ∣ n ↔ j = i := by
  obtain ⟨d, _, hd, rfl⟩ := hf
  have hp := (L.odd _ (L.large j).1).1
  have hq := (L.odd _ (L.large i).1).1
  have h : ¬ L.τ j ∣ d := fun e =>
    (L.large j).2.1.not_ge ((Nat.Prime.dvd_factorial hp).mp (e.trans hd))
  rw [hp.dvd_mul, or_iff_left h, Nat.dvd_prime hq, or_iff_right hp.ne_one, L.distinct.eq_iff]

/-- For a system of labels `L`, a set of corrections for tag `L.B i` at stages in `(T, Y]` is
disjoint from every set of final denominators for `L.τ j`, even when `i = j`. -/
theorem different (hu : Repairs L.R σ T Y (L.B i) U)
    (hf : ∀ n ∈ F, Final T (L.τ j) n) : Disjoint U F := by
  refine disjoint_left.mpr fun n hn hn' => ?_
  have h : L.τ j ∈ marks L.R n :=
    mem_filter.mpr ⟨(L.large j).1, (L.final_dvd (hf n hn')).mpr rfl⟩
  rw [L.repair_marks hu hn] at h
  exact (L.large j).2.1.not_ge ((L.tag i).small _ h)

/-- For a system of labels `L`, if no member of `A` has a divisor in `L.R`, then `A` is disjoint
from the union of any set of corrections for `L.B i` at stages in `(T, Y]` and any set of final
denominators for `L.τ i`. -/
theorem initial (ha : ∀ n ∈ A, Free L.R n) (hu : Repairs L.R σ T Y (L.B i) U)
    (hf : ∀ n ∈ F, Final T (L.τ i) n) : Disjoint A (U ∪ F) := by
  refine disjoint_left.mpr fun n hn hn' => ?_
  rcases mem_union.mp hn' with h | h
  · exact (L.nonempty i).ne_empty ((L.repair_marks hu h).symm.trans (ha _ hn).marks_eq)
  exact ha _ hn _ (L.large i).1 ((L.final_dvd (hf _ h)).mpr rfl)

/-- For a system of labels `L`, suppose the sets `A i` are pairwise disjoint and their elements
have no divisors in `L.R`. Adjoining to each `A i` a set of corrections for tag `L.B i` at stages
in `(T, Y]` and a set of final denominators for `L.τ i` preserves pairwise disjointness. -/
theorem separate {A U F : Fin k → Finset ℕ} (ha : ∀ i, ∀ n ∈ A i, Free L.R n)
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hu : ∀ i, Repairs L.R σ T Y (L.B i) (U i)) (hf : ∀ i, ∀ n ∈ F i, Final T (L.τ i) n) :
    Pairwise fun i j => Disjoint (A i ∪ (U i ∪ F i)) (A j ∪ (U j ∪ F j)) := by
  intro i j hij
  refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨hd hij, L.initial (ha i) (hu j) (hf j)⟩, disjoint_union_right.mpr
    ⟨(L.initial (ha j) (hu i) (hf i)).symm, ?_⟩⟩
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  refine ⟨⟨?_, L.different (hu i) (hf j)⟩, (L.different (hu j) (hf i)).symm, ?_⟩
  · exact disjoint_left.mpr fun _ h h' =>
      hij (L.inj ((L.repair_marks (hu i) h).symm.trans (L.repair_marks (hu j) h')))
  · exact disjoint_left.mpr fun n h h' =>
      hij ((L.final_dvd (hf j n h')).mp ((L.final_dvd (hf i n h)).mpr rfl))

end Labels
end MathlibExt.NumberTheory.DisjointUnitSums
