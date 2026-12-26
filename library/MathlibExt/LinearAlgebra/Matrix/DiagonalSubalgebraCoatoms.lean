/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Atoms
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basis

/-!
# Maximal matrix subalgebras containing the diagonal

A subalgebra containing the diagonal can isolate any nonzero entry between two diagonal
matrix units. Its matrix units therefore form a reflexive and transitive relation. If any unit
is missing, one column of this relation gives a nontrivial invariant coordinate subspace.
-/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Subalgebra preserving a coordinate subspace.** For a finite index set and a subset $S$, this
is the unital matrix algebra preserving the span of the coordinate vectors indexed by $S$.
Equivalently, $A_{ij}=0$ whenever $i\notin S$ and $j\in S$.

Source: A. Kosyak, *Irreducibility criterion for the set of two matrices*,
[arXiv:0807.4696v2](https://arxiv.org/pdf/0807.4696v2#page=7) (2008), §2, Theorem 7, (7), p. 7,
gives this zero pattern over $\mathbb C$. The arbitrary-field subalgebra is defined here. -/
@[expose] public def coordinateCutSubalgebra (K : Type*) [Field K] (s : Finset ι) :
    Subalgebra K (Matrix ι ι K) :=
  blockTriangularSubalgebra K K (fun i => if i ∈ s then 0 else 1 : ι → ℕ)

namespace DiagonalCoatom

variable {K : Type*} [Field K]

private abbrev Cut (K : Type*) [Field K] (s : Finset ι) := coordinateCutSubalgebra K s
private abbrev D (ι K : Type*) [Fintype ι] [DecidableEq ι] [Field K] :=
  (Matrix.diagonalAlgHom (n := ι) (α := K) K).range
private abbrev E (K : Type*) [Field K] (i j : ι) := single i j (1 : K)
private abbrev Cuts (ι : Type*) [Fintype ι] :=
  {s : Finset ι // s.Nonempty ∧ s ≠ Finset.univ}
private abbrev Maximal (ι K : Type*) [Fintype ι] [DecidableEq ι] [Field K] :=
  {B : Subalgebra K (Matrix ι ι K) // D ι K ≤ B ∧ IsCoatom B}

private theorem mem_cut {s : Finset ι} {A : Matrix ι ι K} :
    A ∈ Cut K s ↔ ∀ i ∉ s, ∀ j ∈ s, A i j = 0 := by
  change (∀ ⦃i j⦄, (if j ∈ s then 0 else 1 : ℕ) < (if i ∈ s then 0 else 1) → _) ↔ _
  constructor
  · intro h i hi j hj; exact h (by simp [hi, hj])
  · intro h i j hj; by_cases hi : i ∈ s <;> by_cases hs : j ∈ s <;> simp_all

private theorem diag_le (s : Finset ι) : D ι K ≤ Cut K s := by
  rintro _ ⟨d, rfl⟩; exact blockTriangular_diagonal _

private theorem unit_cut {i j : ι} {s : Finset ι} : E K i j ∈ Cut K s ↔ (j ∈ s → i ∈ s) := by
  rw [mem_cut]; constructor
  · intro h hj; by_contra hi; exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [E] using h i hi j hj)
  · intro h a ha b hb; apply single_apply_of_ne; rintro ⟨rfl, rfl⟩; exact ha (h hb)

omit [DecidableEq ι] in
private theorem outside {s : Finset ι} (hs : s ≠ Finset.univ) : ∃ i, i ∉ s := by
  classical
  by_contra! h; exact hs (Finset.eq_univ_of_forall h)

private theorem cut_proper (s : Cuts ι) : Cut K s.val ≠ ⊤ := by
  obtain ⟨j, hj⟩ := s.prop.1
  obtain ⟨i, hi⟩ := outside s.prop.2
  intro he; have h : E K i j ∈ Cut K s.val := by rw [he]; trivial
  exact hi (unit_cut.mp h hj)

private theorem unit_diag (j : ι) : E K j j ∈ D ι K := ⟨Pi.single j 1, diagonal_single j 1⟩

private theorem extract {B : Subalgebra K (Matrix ι ι K)} (hD : D ι K ≤ B)
    {A : Matrix ι ι K} (hA : A ∈ B) {i j : ι} (hn : A i j ≠ 0) : E K i j ∈ B := by
  have h := B.mul_mem (B.mul_mem (hD (unit_diag i)) hA) (hD (unit_diag j))
  change single i i 1 * A * single j j 1 ∈ B at h
  rw [single_mul_mul_single, one_mul, mul_one] at h
  simpa [smul_single, smul_eq_mul, hn, E] using B.smul_mem h (A i j)⁻¹

private theorem unit_trans {B : Subalgebra K (Matrix ι ι K)} {i j k : ι}
    (h : E K i j ∈ B) (h' : E K j k ∈ B) : E K i k ∈ B := by
  simpa [E] using B.mul_mem h h'

private theorem missing {B : Subalgebra K (Matrix ι ι K)} (hB : B ≠ ⊤) : ∃ i j, E K i j ∉ B := by
  by_contra! hall; apply hB; apply top_unique; intro A _
  rw [matrix_eq_sum_single A]; apply B.sum_mem; intro i _; apply B.sum_mem; intro j _
  simpa [E, smul_single, smul_eq_mul] using B.smul_mem (hall i j) (A i j)

private theorem cover {B : Subalgebra K (Matrix ι ι K)} (hD : D ι K ≤ B) (hB : B ≠ ⊤) :
    ∃ s : Cuts ι, B ≤ Cut K s.val := by
  classical
  obtain ⟨i, j, hmiss⟩ := missing hB
  let s := Finset.univ.filter fun r => E K r j ∈ B
  have mem (r : ι) : r ∈ s ↔ E K r j ∈ B := by simp [s]
  have hs : s ≠ Finset.univ := fun h => hmiss ((mem i).mp (h ▸ Finset.mem_univ i))
  refine ⟨⟨s, ⟨j, (mem j).mpr (hD (unit_diag j))⟩, hs⟩, ?_⟩
  intro A hA; apply mem_cut.mpr; intro u hu v hv
  by_contra hn; exact hu ((mem u).mpr (unit_trans (extract hD hA hn) ((mem v).mp hv)))

private theorem le_cut {s t : Cuts ι} (h : Cut K s.val ≤ Cut K t.val) : s = t := by
  classical
  have block (i j : ι) (hi : i ∉ t.val) (hj : j ∈ t.val) : i ∉ s.val ∧ j ∈ s.val := by
    have hn : ¬ (j ∈ s.val → i ∈ s.val) := fun g => hi (unit_cut.mp (h (unit_cut.mpr g)) hj)
    tauto
  obtain ⟨u, hu⟩ := outside t.prop.2
  obtain ⟨v, hv⟩ := t.prop.1
  apply Subtype.ext; ext i; constructor
  · intro hi; by_contra hn; exact (block i v hn hv).1 hi
  · exact fun hi => (block u i hu hi).2

private theorem maximal (s : Cuts ι) : IsCoatom (Cut K s.val) := by
  refine ⟨cut_proper s, fun B h => ?_⟩; by_contra hn
  obtain ⟨t, ht⟩ := cover ((diag_le s.val).trans h.le) hn
  have eq := le_cut (h.le.trans ht); subst t; exact h.not_ge ht

private noncomputable def correspondence : Cuts ι ≃ Maximal ι K := by
  let f (s : Cuts ι) : Maximal ι K := ⟨Cut K s.val, diag_le _, maximal s⟩
  apply Equiv.ofBijective f; constructor
  · intro s t h; exact le_cut (show Cut K s.val = Cut K t.val from congrArg Subtype.val h).le
  · rintro ⟨B, hD, hB⟩
    obtain ⟨s, hs⟩ := cover hD hB.1
    refine ⟨s, Subtype.ext ?_⟩
    exact (hs.eq_of_not_lt (fun h => cut_proper s (hB.2 _ h))).symm

private theorem numCuts (ι : Type*) [Fintype ι] [Nonempty ι] :
    Nat.card (Cuts ι) = 2 ^ Fintype.card ι - 2 := by
  classical
  let s : Finset (Finset ι) := (Finset.univ.erase ∅).erase Finset.univ
  let e : Cuts ι ≃ s := Equiv.subtypeEquivRight fun t => by
    change (t.Nonempty ∧ t ≠ Finset.univ) ↔ t ∈ s
    simp only [s, Finset.mem_erase, Finset.mem_univ, true_and,
      Finset.ne_empty_iff_nonempty, and_comm]
  have h : (Finset.univ : Finset ι) ∈ (Finset.univ : Finset (Finset ι)).erase ∅ :=
    Finset.mem_erase.mpr ⟨Finset.univ_nonempty.ne_empty, Finset.mem_univ _⟩
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, show s.card = _ from Finset.card_erase_of_mem h,
    Finset.card_erase_of_mem (Finset.mem_univ (∅ : Finset ι)), Finset.card_univ,
    Fintype.card_finset]
  omega

end DiagonalCoatom

open DiagonalCoatom

/-- **Containment in a coordinate cut.** Over a field, every proper unital subalgebra of the
finite square matrix algebra that contains every diagonal matrix preserves a nonzero proper
coordinate subspace: for some nonempty proper subset $S$, every matrix in the subalgebra has
zero entries in $S^c\times S$.

Source: A. Kosyak, *Irreducibility criterion for the set of two matrices*,
[arXiv:0807.4696v2](https://arxiv.org/pdf/0807.4696v2#page=7) (2008), §2, Theorem 7, (6)–(7), p. 7,
classifies maximal proper complex algebras spanned by matrix units. The containment statement
for arbitrary fields and all subalgebras containing the diagonal is derived here. -/
public theorem exists_le_coordinateCutSubalgebra {K : Type*} [Field K]
    {B : Subalgebra K (Matrix ι ι K)} (hD : (diagonalAlgHom (n := ι) (α := K) K).range ≤ B)
    (hB : B ≠ ⊤) :
    ∃ s : Finset ι, s.Nonempty ∧ s ≠ Finset.univ ∧ B ≤ coordinateCutSubalgebra K s := by
  obtain ⟨s, h⟩ := cover hD hB; exact ⟨s.val, s.prop.1, s.prop.2, h⟩

/-- **Classification of maximal proper matrix subalgebras containing the diagonal.** Over any
field $K$, nonempty proper subsets $S$ of the finite index set biject with the maximal proper
unital subalgebras of the square matrix algebra containing all diagonal matrices. The map sends
$S$ to the matrices vanishing on $S^c\times S$. Maximality is in the full lattice of unital
$K$-subalgebras, not merely among a chosen list of patterns.

Source: A. Kosyak, *Irreducibility criterion for the set of two matrices*,
[arXiv:0807.4696v2](https://arxiv.org/pdf/0807.4696v2#page=7) (2008), §2, Theorem 7, (6)–(7), p. 7,
gives the complex matrix-unit-pattern classification. The bijection for all fields and all
subalgebras containing the diagonal is derived here. -/
public theorem exists_equiv_coatom_subalgebras_containing_diagonal (K : Type*) [Field K] :
    ∃ e : {s : Finset ι // s.Nonempty ∧ s ≠ Finset.univ} ≃
      {B : Subalgebra K (Matrix ι ι K) // (diagonalAlgHom (n := ι) (α := K) K).range ≤ B ∧
        IsCoatom B}, ∀ s, (e s).val = coordinateCutSubalgebra K s.val :=
  ⟨correspondence, fun _ => rfl⟩

/-- **Number of maximal matrix subalgebras containing the diagonal.** For $n\ge1$ and any field
$K$, exactly $2^n-2$ maximal proper unital subalgebras of $M_n(K)$ contain all diagonal matrices.
This counts subalgebras, not conjugacy classes.

Source: A. Kosyak, *Irreducibility criterion for the set of two matrices*,
[arXiv:0807.4696v2](https://arxiv.org/pdf/0807.4696v2#page=7) (2008), §2, Theorem 7, (7), p. 7,
indexes the complex matrix-unit patterns by proper coordinate subsets. The count over every
field is derived here. -/
public theorem natCard_coatom_subalgebras_containing_diagonal (K : Type*) [Field K] {n : ℕ}
    (hn : 0 < n) : Nat.card {B : Subalgebra K (Matrix (Fin n) (Fin n) K) //
      (diagonalAlgHom (n := Fin n) (α := K) K).range ≤ B ∧ IsCoatom B} = 2 ^ n - 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [Fintype.card_fin] using
    (Nat.card_congr (correspondence (ι := Fin n) (K := K)).symm).trans (numCuts (Fin n))

end Matrix
