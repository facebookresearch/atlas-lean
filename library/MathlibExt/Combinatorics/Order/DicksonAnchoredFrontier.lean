/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.WellFoundedSet
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Set.Card

/-!
# Recovering minimal vectors from coordinate slices

Remarks (checked in the tests or the proofs, not stated by the theorems): being a slice minimum
does not by itself make a candidate globally minimal; in dimension zero the candidate collection
consists of the anchor alone; and the planar bound is attained by the set of all pairs whose
sum is $a+b$, the witness used in the proof of `sharp_planar_bound`.
-/

public section

namespace DicksonFrontier

open Set

variable {ι : Type*}

/-- **Minimality passes to a fixed-coordinate slice.**
Let $S$ be a set of natural-valued vectors in the coordinatewise order. If $p$ is minimal in
$S$, then for every coordinate $i$, it is minimal among those elements of $S$ having coordinate
$p_i$ at $i$. No finiteness of $S$ or its index type is needed for this implication.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.10.1, Lemma 2.10.3, p. 78. The book slices a finite-dimensional product
at levels below a chosen minimum. Here every level and any index type are allowed. -/
theorem minimal_in_slice {S : Set (ι → ℕ)} {p : ι → ℕ} (hp : Minimal (· ∈ S) p) (i : ι) :
    Minimal (fun r => r ∈ S ∧ r i = p i) p := hp.and_right rfl

/-- **Candidates from the slices below an anchor.**
For a set $S$ of natural-valued vectors and a vector $q$, keep $q$ and the minima of each
slice $\{p\in S:p_i=k\}$ for every coordinate $i$ and every $0\le k<q_i$. Duplicates do
not add elements, and a slice with no points contributes nothing.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.10.1, equation (2.7) and Lemma 2.10.3, p. 78. Their decomposition uses
a minimal anchor and levels starting at one. This candidate set uses local minima, includes
level zero for zero-based natural coordinates, and allows a nonminimal anchor. -/
@[expose] def candidates (S : Set (ι → ℕ)) (q : ι → ℕ) : Set (ι → ℕ) :=
  {p | p = q ∨ ∃ i, p i < q i ∧ Minimal (fun r => r ∈ S ∧ r i = p i) p}

private theorem belongs {S : Set (ι → ℕ)} {q p : ι → ℕ} (hq : q ∈ S)
    (hp : Minimal (· ∈ S) p) : p ∈ candidates S q := by
  by_cases h : q ≤ p
  · exact Or.inl (hp.eq_of_ge hq h)
  · have hi : ∃ i, p i < q i := by
      by_contra! hn
      exact h hn
    obtain ⟨i, hi⟩ := hi
    exact Or.inr ⟨i, hi, minimal_in_slice hp i⟩

/-- **Decomposition of a minimal frontier below an anchor.**
Fix a minimal point $q$ of a set $S$ of vectors of natural numbers. The other minimal points of
$S$ are exactly the union, over coordinates $i$ and levels $k<q_i$, of the global minima with
coordinate $k$ at $i$. Each such point is minimal even within that slice. Levels include zero,
and a point may occur in several slices. This identity does not require a finite index type.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.10.1, equation (2.7) and Lemma 2.10.3, p. 78, in the finite-dimensional
proof of Theorem 2.10.2. Here zero-based coordinates use all levels strictly below the anchor,
including zero, rather than the displayed list starting at one. -/
theorem frontier_slices {S : Set (ι → ℕ)} {q : ι → ℕ} (hq : Minimal (· ∈ S) q) :
    {p | Minimal (· ∈ S) p ∧ p ≠ q} =
      ⋃ i, ⋃ k : Fin (q i), {p | Minimal (· ∈ S) p ∧ p i = k.val ∧
        Minimal (fun r => r ∈ S ∧ r i = k.val) p} := by
  ext p
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hp, hne⟩
    rcases belongs hq.prop hp with h | ⟨i, hi, hmin⟩
    · exact (hne h).elim
    · exact ⟨i, ⟨p i, hi⟩, hp, rfl, hmin⟩
  · rintro ⟨i, k, hp, hk, _⟩
    exact ⟨hp, fun he => (Nat.ne_of_lt k.isLt) (hk.symm.trans (congrFun he i))⟩

private theorem included {S : Set (ι → ℕ)} {q : ι → ℕ} (hq : q ∈ S) : candidates S q ⊆ S := by
  rintro p (rfl | ⟨_, _, h⟩)
  · exact hq
  · exact h.prop.1

private theorem minima_finite [Finite ι] (P : (ι → ℕ) → Prop) : {x | Minimal P x}.Finite :=
  (setOfPred_minimal_antichain P).finite_of_partiallyWellOrderedOn
    (Set.isPWO_of_wellQuasiOrderedLE _)

/-- **Pruning the finite slice candidates gives the entire frontier.**
Fix finitely many coordinates, a set $S$ of vectors of nonnegative integers, and any $q\in S$.
Collect the anchor and the local minima in the slices below $q$ in at least one coordinate.
This collection is finite, and its minimal members are exactly the minimal members of $S$.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.10.1, Theorem 2.10.2, pp. 77–78, equation (2.7) and Lemma 2.10.3, p. 78.
The source covers global minima other than a chosen minimum by lower slices and proves their
inclusion among local minima. The equality after pruning and the arbitrary anchor are added here. -/
theorem finite_candidates_and_minima [Finite ι] (S : Set (ι → ℕ)) {q : ι → ℕ} (hq : q ∈ S) :
    (candidates S q).Finite ∧ {p | Minimal (· ∈ candidates S q) p} = {p | Minimal (· ∈ S) p} := by
  constructor
  · let B := ⋃ i, ⋃ k : Fin (q i), {p | Minimal (fun r => r ∈ S ∧ r i = k.val) p}
    have hb : B.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun k => minima_finite _
    apply (hb.insert q).subset
    rintro p (rfl | ⟨i, h, hm⟩)
    · exact Set.mem_insert _ _
    · right
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨⟨p i, h⟩, hm⟩⟩
  · ext p
    constructor
    · intro hp
      have hp' : Minimal (· ∈ candidates S q) p := hp
      have hs := included hq hp'.prop
      obtain ⟨z, hzp, hz⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hs
      exact hp'.eq_of_le (belongs hq hz) hzp ▸ hz
    · intro hp
      exact hp.mono (included hq) (belongs hq hp)

private theorem same_first {S : Set (ℕ × ℕ)} {p r : ℕ × ℕ}
    (hp : Minimal (· ∈ S) p) (hr : Minimal (· ∈ S) r) (h : p.1 = r.1) : p = r := by
  rcases le_total p.2 r.2 with h₂ | h₂
  · exact hr.eq_of_le hp.prop ⟨h.le, h₂⟩
  · exact hp.eq_of_ge hr.prop ⟨h.ge, h₂⟩

private theorem same_second {S : Set (ℕ × ℕ)} {p r : ℕ × ℕ}
    (hp : Minimal (· ∈ S) p) (hr : Minimal (· ∈ S) r) (h : p.2 = r.2) : p = r := by
  rcases le_total p.1 r.1 with h₁ | h₁
  · exact hr.eq_of_le hp.prop ⟨h₁, h.le⟩
  · exact hp.eq_of_ge hr.prop ⟨h₁, h.ge⟩

/-- **Sharp anchored bound on a planar Pareto frontier.**
For any set $S$ of pairs of nonnegative integers containing $(a,b)$, its coordinatewise minimal
points form a finite set of cardinality at most $a+b+1$. The anchor need not be minimal. For
every anchor $(a,b)$ the bound is attained: some set containing $(a,b)$ has exactly $a+b+1$
minimal points.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.10.1, Theorem 2.10.2 and Lemma 2.10.3, pp. 77–78. The book proves finite
minimality by slicing below a minimal vector; the optimized count in dimension two and its
attainment are derived here, allowing zero coordinates. -/
theorem sharp_planar_bound (q : ℕ × ℕ) :
    (∀ S : Set (ℕ × ℕ), q ∈ S → {p | Minimal (· ∈ S) p}.Finite ∧
      {p | Minimal (· ∈ S) p}.ncard ≤ q.1 + q.2 + 1) ∧
    (∃ S : Set (ℕ × ℕ), q ∈ S ∧ {p | Minimal (· ∈ S) p}.ncard = q.1 + q.2 + 1) := by
  constructor
  · intro S hq
    let M := {p | Minimal (· ∈ S) p}
    let rank (p : ℕ × ℕ) := if p.1 < q.1 then p.1 else if p.2 < q.2 then q.1+p.2 else q.1+q.2
    have bounds (p) : rank p < q.1 + q.2 + 1 := by dsimp [rank]; split_ifs <;> omega
    let enc (p : M) : Fin (q.1+q.2+1) := ⟨rank p.val, bounds _⟩
    have inj : Function.Injective enc := by
      rintro ⟨p, hp⟩ ⟨r, hr⟩ hh
      apply Subtype.ext
      have h : rank p = rank r := congrArg Fin.val hh
      change Minimal (· ∈ S) p at hp
      change Minimal (· ∈ S) r at hr
      by_cases p₁ : p.1 < q.1 <;> by_cases r₁ : r.1 < q.1 <;>
        by_cases p₂ : p.2 < q.2 <;> by_cases r₂ : r.2 < q.2 <;>
        simp only [rank, p₁, r₁, p₂, r₂, ↓reduceIte] at h <;>
        first | omega | (apply same_first hp hr; omega) | (apply same_second hp hr; omega) |
          exact (hp.eq_of_ge hq ⟨by omega, by omega⟩).trans
            (hr.eq_of_ge hq ⟨by omega, by omega⟩).symm
    let : Finite M := Finite.of_injective enc inj
    refine ⟨Set.toFinite M, ?_⟩
    simpa only [Nat.card_coe_set_eq, Nat.card_fin] using Nat.card_le_card_of_injective enc inj
  · let D := (Finset.antidiagonal (q.1+q.2) : Finset (ℕ × ℕ))
    have hD : IsAntichain (· ≤ ·) (D : Set (ℕ × ℕ)) := by
      intro p hp r hr hne hle
      have h₁ := Finset.mem_antidiagonal.mp hp
      have h₂ := Finset.mem_antidiagonal.mp hr
      have hleft : p.1 ≤ r.1 := hle.1
      have hright : p.2 ≤ r.2 := hle.2
      apply hne
      exact Prod.ext (by omega) (by omega)
    refine ⟨D, Finset.mem_antidiagonal.mpr rfl, ?_⟩
    have he : {p | Minimal (· ∈ (D : Set (ℕ × ℕ))) p} = (D : Set (ℕ × ℕ)) := by
      ext p; exact hD.minimal_mem_iff
    rw [he, Set.ncard_coe_finset, Finset.Nat.card_antidiagonal]

end DicksonFrontier
