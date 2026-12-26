/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Combinatorics.Enumerative.LinearChordBubbles
public import MathlibExt.Combinatorics.Enumerative.PartitionGenus
public import MathlibExt.Combinatorics.Enumerative.Stirling

/-!
# Genus of partial chord diagrams and the Harer–Zagier series

A partial chord diagram on `n` vertices `0, …, n - 1`, laid out on a line, is an involution
`σ` of `Fin n`: a vertex `i < σ i` carries the chord `(i, σ i)` and a fixed point is unpaired.
Contracting the line to one disk turns the diagram into a one-vertex fatgraph whose boundary
components are the cycles of `γ ∘ σ`, where `γ = finRotate n` is the cyclic successor map.
`PartialChordDiagram.boundaryCount` counts these cycles by their least elements, which
`PartialChordDiagram.boundaryCount_eq_cycleQuotientCount` identifies with
`MetaMathlibExt.cycleQuotientCount`, and `PartialChordDiagram.genus` reads the genus off Euler's
formula `2 - 2g = 1 - (number of chords) + (number of boundary components)`.

`HarerZagier.chordCount g m` is the number `c_g(m)` of linear chord diagrams of genus `g` with `m`
chords (`MetaMathlibExt.IsLinearChordDiagram`), `HarerZagier.chordSeries g` its generating
function `𝐂_g(x)`, `HarerZagier.kappa g n` the coefficients `κ_g(n)` of the Li–Reidys recursion,
and `HarerZagier.chordFormula g` the Harer–Zagier form
`∑_{n=2g}^{3g-1} κ_g(n) xⁿ / (1 - 4x)^{n+1/2}`.
The closed form of `𝐂_g` and the integrality of `κ_g(n)` are stated in
`WantedExt.Combinatorics.Enumerative.TopologicalChordDiagramsWanted`.

A partial chord diagram is also a set partition of `{0, …, n - 1}` into blocks of size at most
`2`, the cycles of `σ`, so `MathlibExt.Combinatorics.Enumerative.PartitionGenus` applies to it.
`PartialChordDiagram.genus_eq_setPartitionGenus` proves `σ.genus = setPartitionGenus σ.1`, and
`HarerZagier.chordCount_eq_partitionGenusCount` proves
`chordCount g m = partitionGenusCount (2 * m) (Multiset.replicate m 2) g`. The definitions here
are kept as separate decidable definitions for computation: the tests evaluate `genus` and
`chordCount` by `decide`, and the two theorems transfer results between them and the
`PartitionGenus` definitions.

## Main results

* `PartialChordDiagram.arcCount_le`: a diagram on `n` vertices has at most `n` chords.
* `PartialChordDiagram.boundaryCount_eq_cycleQuotientCount`: the boundary count is the number of
  cycles of `γ ∘ σ`, fixed points included.
* `PartialChordDiagram.genus_eq_setPartitionGenus` and
  `HarerZagier.chordCount_eq_partitionGenusCount`: the genus and `c_g(m)` agree with
  `MetaMathlibExt.setPartitionGenus` and `MetaMathlibExt.partitionGenusCount`.
* `HarerZagier.kappa_eq_zero_of_lt`, `HarerZagier.kappa_eq_zero_of_le`,
  `HarerZagier.kappa_nonneg` and `HarerZagier.kappa_pos`: `κ_g(n)` is `0` for `n < 2g` and for
  `n ≥ 3g`, is nonnegative, and is positive for `2g ≤ n < 3g` (which forces `g ≥ 1`).

## References

* T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*, arXiv:1606.06956
  (2016), Section 2 and Theorems 2 and 3.
* J. Harer and D. Zagier, *The Euler characteristic of the moduli space of curves*,
  Invent. Math. 85 (1986).
* R. Coquereaux and J.-B. Zuber, *Counting partitions by genus: a compendium of results*,
  Journal of Integer Sequences 27 (2024), Article 24.2.6, Section 2.4.
-/

@[expose] public section

namespace MetaMathlibExt

open Finset

/-- **Partial chord diagram on `n` vertices** (Li–Reidys 2016, Section 2): an involution `σ` of
the vertices `Fin n = {0, …, n - 1}` of a line. A vertex `i` with `i < σ i` carries the chord
`(i, σ i)` and a vertex with `σ i = i` is unpaired. Vertices are numbered from `0`; the source
numbers them `1, …, n`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 (diagrams). -/
abbrev PartialChordDiagram (n : ℕ) : Type := {σ : Equiv.Perm (Fin n) // σ * σ = 1}

-- Two points in one cycle of an involution are equal or swapped by it.
private theorem sameCycle_of_mul_self {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : τ * τ = 1)
    {x y : Fin n} (h : τ.SameCycle x y) : y = x ∨ y = τ x := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  have h2 : τ ^ 2 = 1 := by rw [sq]; exact hτ
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · left
    rw [pow_mul, h2, one_pow, Equiv.Perm.one_apply]
  · right
    rw [pow_succ, pow_mul, h2, one_pow, one_mul]

-- An involution is an increasing-cycle permutation: its cycles have at most two points.
private theorem isIncreasingCyclePerm_of_mul_self {n : ℕ} {τ : Equiv.Perm (Fin n)}
    (hτ : τ * τ = 1) : IsIncreasingCyclePerm τ := by
  intro x y hx hxy
  rcases sameCycle_of_mul_self hτ hxy with rfl | rfl
  · exact hx
  · exact le_rfl

private theorem card_parts_eq_cycleQuotientCount {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.partition.parts.card = cycleQuotientCount π := by
  simp only [cycleQuotientCount_eq, Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType,
    Equiv.Perm.parts_partition, Multiset.card_add, Multiset.card_replicate]

namespace PartialChordDiagram

variable {n : ℕ}

/-- **Number of chords of a partial chord diagram**: the number of vertices `i` with `i < σ i`,
one for each chord `(i, σ i)`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
def arcCount (σ : PartialChordDiagram n) : ℕ :=
  (univ.filter fun i => i < σ.1 i).card

/-- **Boundary permutation of a partial chord diagram**: `γ ∘ σ`, where `γ = finRotate n` sends
`i` to `i + 1` for `i < n - 1` and `n - 1` to `0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 (the fatgraph of a diagram). -/
def boundaryPerm (σ : PartialChordDiagram n) : Equiv.Perm (Fin n) :=
  finRotate n * σ.1

/-- **Number of boundary components of a partial chord diagram**: the number of vertices `i`
with `i ≤ π ^ k i` for every `k < n`, where `π = σ.boundaryPerm`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 (the number `r` of boundary components). -/
def boundaryCount (σ : PartialChordDiagram n) : ℕ :=
  (univ.filter fun i => ∀ k < n, i ≤ (σ.boundaryPerm ^ k) i).card

/-- **Genus of a partial chord diagram** (Li–Reidys 2016, Section 2):
`(σ.arcCount + 1 - σ.boundaryCount) / 2` in natural-number arithmetic: the source's
`g = 1 - χ / 2` with `χ = v - e + r`, read with the line contracted to one disk, `v = 1`,
`e = σ.arcCount` and `r = σ.boundaryCount`. On `0` vertices both counts are `0` and the genus is
`0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
def genus (σ : PartialChordDiagram n) : ℕ :=
  (σ.arcCount + 1 - σ.boundaryCount) / 2

/-- **A partial chord diagram has at most as many chords as vertices**: `σ.arcCount ≤ n`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
theorem arcCount_le (σ : PartialChordDiagram n) : σ.arcCount ≤ n :=
  (card_filter_le _ _).trans (by simp)

private theorem forall_pow_le_iff (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (∀ k < n, i ≤ (π ^ k) i) ↔ ∀ j, π.SameCycle i j → i ≤ j := by
  constructor
  · intro h j hj
    by_cases hi : i ∈ π.supportFinset
    · obtain ⟨k, hk, rfl⟩ := hj.exists_pow_eq_of_mem_support hi
      exact h k (lt_of_lt_of_le hk ((card_le_univ _).trans (by simp)))
    · exact le_of_eq (hj.eq_of_left (Equiv.Perm.notMem_support.mp hi))
  · intro h k _
    exact h _ ⟨k, by simp⟩

private theorem card_least_eq_cycleQuotientCount (π : Equiv.Perm (Fin n)) :
    (univ.filter fun i => ∀ j, π.SameCycle i j → i ≤ j).card = cycleQuotientCount π := by
  classical
  let P : Fin n → Prop := fun i => ∀ j, π.SameCycle i j → i ≤ j
  let f : {i // P i} → Quotient (Equiv.Perm.SameCycle.setoid π) := fun i => ⟦i.1⟧
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ h
      have hij : π.SameCycle i j := Quotient.exact h
      exact Subtype.ext (le_antisymm (hi j hij) (hj i hij.symm))
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        let s := univ.filter fun j => π.SameCycle x j
        have hs : s.Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩⟩
        have hm : s.min' hs ∈ s := min'_mem s hs
        have hxm : π.SameCycle x (s.min' hs) := by simpa [s] using hm
        refine ⟨⟨s.min' hs, fun j hj => min'_le s j (by simpa [s] using hxm.trans hj)⟩, ?_⟩
        exact Quotient.sound hxm.symm
  rw [cycleQuotientCount, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- **Boundary components are the cycles of the boundary permutation**: for every partial chord
diagram `σ`, `σ.boundaryCount` is the number of cycles of `σ.boundaryPerm`, fixed points counted
as cycles, that is `cycleQuotientCount σ.boundaryPerm`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 (boundary components of the fatgraph of a diagram). -/
theorem boundaryCount_eq_cycleQuotientCount (σ : PartialChordDiagram n) :
    σ.boundaryCount = cycleQuotientCount σ.boundaryPerm := by
  rw [boundaryCount, ← card_least_eq_cycleQuotientCount]
  simp_rw [forall_pow_le_iff]

/-- **The genus of a partial chord diagram is its genus as a set partition**: for every partial
chord diagram `σ`, `σ.genus = MetaMathlibExt.setPartitionGenus σ.1`, the genus of the involution
`σ` read as the set partition whose blocks are its cycles (its chords and unpaired vertices).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 (the genus of a diagram); R. Coquereaux and J.-B. Zuber,
*Counting partitions by genus: a compendium of results*, Journal of Integer Sequences 27 (2024),
Article 24.2.6, Section 2.4 (the genus of a set partition). -/
theorem genus_eq_setPartitionGenus (σ : PartialChordDiagram n) :
    σ.genus = setPartitionGenus σ.1 := by
  -- With `a = σ.arcCount` the involution has `n - a` cycles and `σ⁻¹ = σ`, so both sides are
  -- `(a + 1 - σ.boundaryCount) / 2`.
  have hσσ (i : Fin n) : σ.1 (σ.1 i) = i := by
    rw [← Equiv.Perm.mul_apply, σ.2, Equiv.Perm.one_apply]
  have hleast : σ.1.partition.parts.card = #{i | i ≤ σ.1 i} := by
    rw [card_parts_eq_cycleQuotientCount, ← card_least_eq_cycleQuotientCount]
    congr 1
    refine filter_congr fun i _ => ⟨fun h => h (σ.1 i) (Equiv.Perm.SameCycle.refl _ i).apply_right,
      fun h j hj => ?_⟩
    rcases sameCycle_of_mul_self σ.2 hj with rfl | rfl
    · exact le_rfl
    · exact h
  have hswap : #{i | σ.1 i < i} = σ.arcCount := by
    unfold arcCount
    refine card_nbij' σ.1 σ.1 (fun i hi => ?_) (fun i hi => ?_) (fun i _ => hσσ i)
      (fun i _ => hσσ i)
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
      rw [hσσ]
      exact hi
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
      rw [hσσ]
      exact hi
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    fun i => i ≤ σ.1 i
  simp only [not_le, card_univ, Fintype.card_fin] at hsplit
  have hb : (finRotate n * σ.1⁻¹).partition.parts.card = σ.boundaryCount := by
    rw [inv_eq_of_mul_eq_one_right σ.2, card_parts_eq_cycleQuotientCount]
    exact (boundaryCount_eq_cycleQuotientCount σ).symm
  rw [genus, setPartitionGenus, hleast, hb, ← hswap]
  omega

end PartialChordDiagram

namespace HarerZagier

/-- **Number `c_g(m)` of linear chord diagrams of genus `g` with `m` chords** (Li–Reidys 2016,
Section 2): the number of partial chord diagrams `σ` on `2m` vertices with
`MetaMathlibExt.IsLinearChordDiagram m σ` and `σ.genus = g`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 (the numbers `c_g(n)`). -/
def chordCount (g m : ℕ) : ℕ :=
  (univ.filter fun σ : PartialChordDiagram (2 * m) =>
    IsLinearChordDiagram m σ.1 ∧ σ.genus = g).card

-- A permutation of `Fin (2 * m)` is a linear chord diagram exactly when its cycle type is `m`
-- copies of `2`.
open Equiv.Perm in
private theorem isLinearChordDiagram_iff_cycleType {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) :
    IsLinearChordDiagram m π ↔ π.cycleType = Multiset.replicate m 2 := by
  have hsum := π.sum_cycleType
  constructor
  · intro h
    have hs : π.supportFinset = univ := eq_univ_of_forall fun i => mem_supportFinset_iff.mpr (h i).1
    have hpow : π ^ 2 = 1 := Equiv.ext fun i => (h i).2
    have htype := cycleType_of_pow_prime_eq_one hpow
    rw [htype, hs] at hsum
    simp at hsum
    rwa [show π.cycleType.card = m by omega] at htype
  · intro h
    have hpow : π ^ 2 = 1 := pow_prime_eq_one_iff.mpr fun c hc =>
      Multiset.eq_of_mem_replicate (h ▸ hc)
    have hs : π.supportFinset = univ := by
      apply eq_univ_of_card
      simp [← hsum, h, mul_comm]
    intro i
    exact ⟨mem_supportFinset_iff.mp (hs ▸ mem_univ i), DFunLike.congr_fun hpow i⟩

-- The same condition read on the set partition of the cycles: `m` blocks of size `2`.
private theorem isLinearChordDiagram_iff_parts {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) :
    IsLinearChordDiagram m π ↔ π.partition.parts = Multiset.replicate m 2 := by
  rw [isLinearChordDiagram_iff_cycleType]
  constructor
  · intro h
    have hs : #π.supportFinset = 2 * m := by
      rw [← Equiv.Perm.sum_cycleType, h, Multiset.sum_replicate, smul_eq_mul, mul_comm]
    rw [Equiv.Perm.parts_partition, h, hs, Fintype.card_fin, Nat.sub_self,
      Multiset.replicate_zero, add_zero]
  · intro h
    rw [← Equiv.Perm.filter_parts_partition_eq_cycleType, h]
    exact Multiset.filter_eq_self.mpr fun a ha => (Multiset.eq_of_mem_replicate ha).ge

/-- **`c_g(m)` counts set partitions into blocks of size `2` by genus**: for all `g` and `m`,
`chordCount g m = MetaMathlibExt.partitionGenusCount (2 * m) (Multiset.replicate m 2) g`. A linear
chord diagram on `2m` vertices is the set partition of `{0, …, 2m - 1}` into its `m` chords,
encoded by the increasing-cycle permutation whose cycles are the chords (the involution itself),
and by `PartialChordDiagram.genus_eq_setPartitionGenus` the two genera agree.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 (the numbers `c_g(n)`); R. Coquereaux and J.-B. Zuber,
*Counting partitions by genus: a compendium of results*, Journal of Integer Sequences 27 (2024),
Article 24.2.6, Section 2.4 (the numbers `C_{n,[α]}^{(g)}`). -/
theorem chordCount_eq_partitionGenusCount (g m : ℕ) :
    chordCount g m = partitionGenusCount (2 * m) (Multiset.replicate m 2) g := by
  unfold chordCount partitionGenusCount
  refine card_bij (fun σ _ => σ.1) (fun σ hσ => ?_) (fun σ _ τ _ h => Subtype.ext h)
    (fun τ hτ => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact ⟨isIncreasingCyclePerm_of_mul_self σ.2, (isLinearChordDiagram_iff_parts σ.1).mp hσ.1,
      σ.genus_eq_setPartitionGenus.symm.trans hσ.2⟩
  · simp only [mem_filter, mem_univ, true_and] at hτ
    have hD := (isLinearChordDiagram_iff_parts τ).mpr hτ.2.1
    have hττ : τ * τ = 1 := Equiv.ext fun i => by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, (hD i).2]
    refine ⟨⟨τ, hττ⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hD, (PartialChordDiagram.genus_eq_setPartitionGenus ⟨τ, hττ⟩).trans hτ.2.2⟩

/-- **Chord-diagram generating function `𝐂_g(x)`** (Li–Reidys 2016, Section 2):
`∑_m c_g(m) xᵐ`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 and Theorem 2. -/
def chordSeries (g : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => (chordCount g m : ℚ)

/-- **Coefficients `κ_g(n)`** (Li–Reidys 2016, Theorem 3, equation (2)): `κ_0(n) = 0`;
`κ_1(n)` is `1` for `n = 2` and `0` otherwise; and for `g ≥ 2`, in `ℚ`, `(n + 1) κ_g(n)` is
`(n - 1)(2n - 1)(2n - 3) κ_{g-1}(n - 2)` plus `2(2n - 1)(2n - 3)(2n - 5) κ_{g-1}(n - 3)`, where a
term whose index `n - 2` or `n - 3` is negative is `0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 3, equation (2). -/
def kappa : ℕ → ℕ → ℚ
  | 0, _ => 0
  | 1, n => if n = 2 then 1 else 0
  | g + 2, n =>
    ((if 2 ≤ n then ((n : ℚ) - 1) * (2 * n - 1) * (2 * n - 3) * kappa (g + 1) (n - 2) else 0) +
      (if 3 ≤ n then 2 * (2 * (n : ℚ) - 1) * (2 * n - 3) * (2 * n - 5) * kappa (g + 1) (n - 3)
        else 0)) / (n + 1)

/-- **Central binomial series** `∑_k C(2k, k) xᵏ`, used here for the source's
`(1 - 4x)^{-1/2}`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorems 2 and 5. -/
def centralBinomSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k => (k.centralBinom : ℚ)

/-- **Harer–Zagier series** (Li–Reidys 2016, Theorem 2):
`∑_{n=2g}^{3g-1} κ_g(n) xⁿ (1 - 4x)^{-(n + 1/2)}`, where `(1 - 4x)^{-(n + 1/2)}` is read as the
`(2n + 1)`-st power of `centralBinomSeries`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 2. -/
noncomputable def chordFormula (g : ℕ) : PowerSeries ℚ :=
  ∑ n ∈ Ico (2 * g) (3 * g),
    PowerSeries.C (kappa g n) * PowerSeries.X ^ n * centralBinomSeries ^ (2 * n + 1)

/-- **`κ_g(n)` vanishes for `n < 2g`**: for all `g` and `n` with `n < 2g`, `κ_g(n) = 0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 3. -/
theorem kappa_eq_zero_of_lt : ∀ {g n : ℕ}, n < 2 * g → kappa g n = 0
  | 0, _, _ => rfl
  | 1, n, h => by
    simp only [kappa]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  | g + 2, n, h => by
    have h1 : n - 2 < 2 * (g + 1) := by omega
    have h2 : n - 3 < 2 * (g + 1) := by omega
    rw [kappa, kappa_eq_zero_of_lt h1, kappa_eq_zero_of_lt h2]
    simp

/-- **`κ_g(n)` vanishes for `n ≥ 3g`**: for all `g` and `n` with `3g ≤ n`, `κ_g(n) = 0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 3. -/
theorem kappa_eq_zero_of_le : ∀ {g n : ℕ}, 3 * g ≤ n → kappa g n = 0
  | 0, _, _ => rfl
  | 1, n, h => by
    simp only [kappa]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  | g + 2, n, h => by
    have h1 : 3 * (g + 1) ≤ n - 2 := by omega
    have h2 : 3 * (g + 1) ≤ n - 3 := by omega
    rw [kappa, kappa_eq_zero_of_le h1, kappa_eq_zero_of_le h2]
    simp

/-- **`κ_g(n)` is nonnegative**: for all `g` and `n`, `0 ≤ κ_g(n)`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 3. -/
theorem kappa_nonneg : ∀ (g n : ℕ), 0 ≤ kappa g n
  | 0, _ => le_rfl
  | 1, n => by
    simp only [kappa]
    split_ifs <;> norm_num
  | g + 2, n => by
    have h1 := kappa_nonneg (g + 1) (n - 2)
    have h2 := kappa_nonneg (g + 1) (n - 3)
    rw [kappa]
    apply div_nonneg ?_ (by positivity)
    apply add_nonneg
    · split_ifs with h
      · have : (2 : ℚ) ≤ n := by exact_mod_cast h
        have a : (0 : ℚ) ≤ (n : ℚ) - 1 := by linarith
        have b : (0 : ℚ) ≤ 2 * (n : ℚ) - 1 := by linarith
        have c : (0 : ℚ) ≤ 2 * (n : ℚ) - 3 := by linarith
        exact mul_nonneg (mul_nonneg (mul_nonneg a b) c) h1
      · exact le_rfl
    · split_ifs with h
      · have : (3 : ℚ) ≤ n := by exact_mod_cast h
        have b : (0 : ℚ) ≤ 2 * (n : ℚ) - 1 := by linarith
        have c : (0 : ℚ) ≤ 2 * (n : ℚ) - 3 := by linarith
        have d : (0 : ℚ) ≤ 2 * (n : ℚ) - 5 := by linarith
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) b) c) d) h2
      · exact le_rfl

/-- **`κ_g(n)` is positive in its range** (Li–Reidys 2016, Theorem 3): for
`2g ≤ n < 3g`, `0 < κ_g(n)`. These bounds force `g ≥ 1`, which the source assumes; this is
derived here.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 3. -/
theorem kappa_pos : ∀ {g n : ℕ}, 2 * g ≤ n → n < 3 * g → 0 < kappa g n
  | 0, _, _, h2 => absurd h2 (by omega)
  | 1, n, h1, h2 => by
    have : n = 2 := by omega
    subst this
    simp [kappa]
  | g + 2, n, h1, h2 => by
    have n1 := kappa_nonneg (g + 1) (n - 2)
    have n2 := kappa_nonneg (g + 1) (n - 3)
    have hn : (3 : ℚ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have a : (0 : ℚ) < (n : ℚ) - 1 := by linarith
    have b : (0 : ℚ) < 2 * (n : ℚ) - 1 := by linarith
    have c : (0 : ℚ) < 2 * (n : ℚ) - 3 := by linarith
    have d : (0 : ℚ) < 2 * (n : ℚ) - 5 := by linarith
    have p1 : (0 : ℚ) < ((n : ℚ) - 1) * (2 * n - 1) * (2 * n - 3) := by positivity
    have p2 : (0 : ℚ) < 2 * (2 * (n : ℚ) - 1) * (2 * n - 3) * (2 * n - 5) := by positivity
    rw [kappa]
    simp only [show 2 ≤ n by omega, show 3 ≤ n by omega, ↓reduceIte]
    apply div_pos ?_ (by positivity)
    rcases (show (n ≤ 3 * (g + 1) + 1 ∧ 2 * (g + 1) ≤ n - 2) ∨ 2 * (g + 1) + 3 ≤ n by omega) with
      ⟨h3, h4⟩ | h3
    · have p := kappa_pos (g := g + 1) (n := n - 2) h4 (by omega)
      have := mul_pos p1 p
      have := mul_nonneg p2.le n2
      linarith
    · have p := kappa_pos (g := g + 1) (n := n - 3) (by omega) (by omega)
      have := mul_nonneg p1.le n1
      have := mul_pos p2 p
      linarith

end HarerZagier

end MetaMathlibExt
