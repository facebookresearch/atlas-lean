/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Odd-indexed Fibonacci numbers via pattern-avoiding permutations

Statements from Juan B. Gil, Felix H. Xu, and William
Y. Zhu, "Odd-Indexed Fibonacci Numbers via
Pattern-Avoiding Permutations", *INTEGERS* 25 (2025),
Article A79 (<https://math.colgate.edu/~integers/vol25.html>).

Pattern containment is classical: `HasPattern σ π` says
some subsequence of `σ` is order-isomorphic to `π`
(patterns are given as `0`-based value functions, so
`pat321 = ![2, 1, 0]`, etc.). Stated here are the counts
`|Sₙ(321, 4123)| = |Sₙ(321, 3412)| = |Sₙ(231, 3124)| =
F_{2n-1}` (Propositions 1, 7, 10), the position-of-`1`
refinements for the first and third classes
(Propositions 2, 11, counts only: the bivariate
generating-function clauses reach the extraction in
garbled form and are not stated), and the first clause of
Proposition 8 (positions `1` and `2` of the entry `1` in
the `(321, 3412)` class). All were verified by brute force
for `n ≤ 7`.

With the journal text (revisit): Propositions 4, 5, 6 for
the vincular pattern `2143` (`HasVincular2143`; the
extraction lost the underline, and the classical-pattern
counts `1, 2, 5, 13, 33, 80, 185` are not `F_{2n-1}`), and
the bijection statements (Corollary 1, Propositions 3, 6,
12) as `Nonempty (A ≃ B)` over Mathlib `DyckWord`s,
block fountains, noncrossing/nonnesting set partitions and
directed column-convex polyominoes, each brute-forced for
`n ≤ 7`. The theorem `indecomposable_ncnn_equiv_avoid_321_3412`
is proved in
`MathlibExt.Combinatorics.Enumerative.OddFibonacciIndecomposableNcnnEquivAvoid3213412`,
where `IsPartitionArc`, `IsNoncrossingNonnesting`,
`IsIndecomposablePartition` and `IsIndecomposablePerm` are
defined.

Not stated (see the source audit table): Proposition 8's
clause for positions `≥ 3`, whose extracted form
`|Sₙ^{k→1}| = |S_{n-1}|` is numerically false (the values
are `F_{2n-2k+1}`).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import MathlibExt.Combinatorics.Enumerative.Avoid3214123
public import MathlibExt.Combinatorics.Enumerative.Avoid2313124
public import MathlibExt.Combinatorics.NoncrossingPartition.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import MathlibExt.Combinatorics.Enumerative.Avoid3214123PositionZero
public import MathlibExt.Combinatorics.Enumerative.OddFibonacciIndecomposableNcnnEquivAvoid3213412

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

/-- **$(321, 3412)$-avoiding permutations are counted by odd-indexed Fibonacci numbers.** For
every $n \ge 1$, the number of permutations of $\{0, 1, \dots, n-1\}$ that avoid both patterns
$321$ and $3412$, that is, contain neither of them, is the Fibonacci number $F_{2n-1}$, where
$F_0 = 0$ and $F_1 = 1$.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", Proposition 7. -/
theorem_wanted card_avoid_321_3412 (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412} =
      Nat.fib (2 * n - 1)

/-- **Smallest entry in the first two positions of $(321, 3412)$-avoiding permutations.** Let
$n \ge 2$. Among the permutations $\sigma$ of $\{0, 1, \dots, n-1\}$ that avoid both patterns
$321$ and $3412$, that is, contain neither of them, the number with $\sigma(0) = 0$ and the
number with $\sigma(1) = 0$ are both equal to the Fibonacci number $F_{2n-3}$, where $F_0 = 0$
and $F_1 = 1$.

In the source's indexing from $1$, these are the permutations with $\sigma(1) = 1$ and with
$\sigma(2) = 1$.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", Proposition 8. -/
theorem_wanted card_avoid_321_3412_pos_zero_le (n : ℕ)
    (hn : 2 ≤ n) :
    Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412 ∧
        σ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩} =
      Nat.fib (2 * n - 3) ∧
    Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412 ∧
        σ ⟨1, hn⟩ = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩} =
      Nat.fib (2 * n - 3)

/-! ### Revisit with the journal text: vincular `2143`,
bijection partner classes -/

/-- The vincular pattern `2143`: a classical `2143`
occurrence at positions `i₁ < i₂ < i₃ < i₄` with
`i₂ = i₁ + 1`, i.e. `σ(i₁ + 1) < σ(i₁) < σ(i₄) < σ(i₃)`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 1 (vincular
pattern `2143`). -/
def HasVincular2143 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ i i' j k : Fin n, i'.val = i.val + 1 ∧ i' < j ∧ j < k ∧
    σ i' < σ i ∧ σ i < σ k ∧ σ k < σ j

/-- The identity permutation avoids the vincular pattern
`2143`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 1. -/
theorem not_hasVincular2143_one (n : ℕ) :
    ¬ HasVincular2143 (1 : Equiv.Perm (Fin n)) := by
  rintro ⟨i, i', j, k, hi, -, -, h, -, -⟩
  have h' : i'.val < i.val := h
  rw [hi] at h'
  exact Nat.lt_irrefl _ (Nat.lt_of_succ_lt h')

/-- Rows of coins stacked on a row occupying the positions
`a, …, a + l - 1`: each further row `(a', l')` is a nonempty
contiguous block whose coin at position `p` rests on the
coins at positions `p` and `p + 1` of the row beneath, i.e.
`a ≤ a'` and `a' + l' + 1 ≤ a + l` (a row at height `h`
is drawn shifted right by `h/2`). A block `n`-fountain is a
list `rows` with `IsBlockFountainAbove 0 n rows`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 3.1
(block `n`-fountains). -/
def IsBlockFountainAbove : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | a, l, (a', l') :: rows =>
      a ≤ a' ∧ 1 ≤ l' ∧ a' + l' + 1 ≤ a + l ∧ IsBlockFountainAbove a' l' rows

/-- The bare bottom row is a block fountain, and so is a
single row of `l - 1` coins on a row of `l ≥ 2` coins.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 3.1. -/
theorem isBlockFountainAbove_small (a l : ℕ) (hl : 2 ≤ l) :
    IsBlockFountainAbove a l [] ∧ IsBlockFountainAbove a l [(a, l - 1)] := by
  refine ⟨trivial, le_rfl, Nat.sub_le_sub_right hl 1, le_of_eq ?_, trivial⟩
  rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_succ_le hl)]

/-- The partition into singletons has no arcs, so it is
noncrossing and nonnesting.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 4.1. -/
theorem isNoncrossingNonnesting_bot (n : ℕ) :
    IsNoncrossingNonnesting (⊥ : Finpartition (Finset.univ : Finset (Fin n))) := by
  have key : ∀ b ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts,
      ∀ x ∈ b, ∀ y ∈ b, x = y := by
    intro b hb x hx y hy
    rw [Finpartition.parts_bot] at hb
    obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hb
    exact (Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, hab, hbc, -, hac, -, -⟩
    have hc : c ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin n))).part a :=
      hac ▸ NoncrossingPartition.mem_part_self _ c
    exact absurd (key _ (NoncrossingPartition.part_mem_parts _ a) a
      (NoncrossingPartition.mem_part_self _ a) c hc) (hab.trans hbc).ne
  · rintro i₁ j₁ - - ⟨hlt, b, hb, hi, hj, -⟩
    exact absurd (key b hb i₁ hi j₁ hj) hlt.ne

/-- The identity of `[n]` is indecomposable exactly when
`n ≤ 1`; here the forward direction for `n = 2`: the
identity of `[2]` is decomposable.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 4.1, footnote 2. -/
theorem not_isIndecomposablePerm_one_two :
    ¬ IsIndecomposablePerm (1 : Equiv.Perm (Fin 2)) := by
  intro h
  exact h 1 le_rfl (by norm_num) fun x hx => by simpa using hx

/-- A directed column-convex polyomino, as a finite set of
unit cells `(x, y) ∈ ℤ × ℤ` translated so that its source
cell is the origin: it contains `(0, 0)`, every other cell
has its south or west neighbour in the set (so it is built
from `(0, 0)` by adding cells on the right or on top of
existing cells), and every column is contiguous. Its area is
its cardinality.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 5.1. -/
def IsDCCPolyomino (S : Finset (ℤ × ℤ)) : Prop :=
  (0, 0) ∈ S ∧ (∀ c ∈ S, c ≠ (0, 0) → (c.1, c.2 - 1) ∈ S ∨ (c.1 - 1, c.2) ∈ S) ∧
    ∀ c ∈ S, ∀ d ∈ S, c.1 = d.1 → ∀ y : ℤ, c.2 ≤ y → y ≤ d.2 → (c.1, y) ∈ S

/-- The single cell is the directed column-convex polyomino
of area `1`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 5.1. -/
theorem isDCCPolyomino_singleton : IsDCCPolyomino {((0 : ℤ), (0 : ℤ))} := by
  refine ⟨Finset.mem_singleton_self _, ?_, ?_⟩
  · intro c hc hne
    exact absurd (Finset.mem_singleton.1 hc) hne
  · intro c hc d hd _ y h1 h2
    rw [Finset.mem_singleton] at hc hd ⊢
    subst hc hd
    exact Prod.ext rfl (le_antisymm h2 h1)




/-- **Proposition 4**: `|Sₙ(321, 2143)| = F_{2n-1}` for the
vincular pattern `2143`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 4. -/
theorem_wanted card_avoid_321_vincular2143 (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasVincular2143 σ} =
      Nat.fib (2 * n - 1)

/-- **Proposition 5**: with `a(n, k)` the number of
`σ ∈ Sₙ(321, 2143)` (vincular `2143`) with `σ(k) = n`
(1-based), `a(n, 1) = 1` for `n ≥ 1`, `a(n, n) = F_{2n-3}`
for `n > 1`, `a(n, k) = a(n-1, k-1) + a(n-1, k)` for
`1 < k < n`, and `g(x, t) = Σ_{n ≥ 1} Σ_{k=1}^n a(n, k) tᵏ xⁿ`
satisfies
`(1 - x - tx)(1 - 3tx + t²x²) g = tx(1 - tx)(1 - 2tx)`
in `ℚ[t][[x]]`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 5. -/
theorem_wanted avoid_321_vincular2143_max_position :
    let a : ℕ → ℕ → ℕ := fun n k => Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasVincular2143 σ ∧
        ∃ j : Fin n, j.val + 1 = k ∧ (σ j).val + 1 = n}
    let t : PowerSeries (Polynomial ℚ) := PowerSeries.C Polynomial.X
    (∀ n : ℕ, 1 ≤ n → a n 1 = 1) ∧
      (∀ n : ℕ, 1 < n → a n n = Nat.fib (2 * n - 3)) ∧
      (∀ n k : ℕ, 1 < k → k < n → a n k = a (n - 1) (k - 1) + a (n - 1) k) ∧
      (1 - PowerSeries.X - t * PowerSeries.X) *
          (1 - 3 * t * PowerSeries.X + t ^ 2 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n => ∑ k ∈ Finset.Icc 1 n,
            (a n k : Polynomial ℚ) * Polynomial.X ^ k) =
        t * PowerSeries.X * (1 - t * PowerSeries.X) * (1 - 2 * t * PowerSeries.X)

/-- **Proposition 6**: the block `n`-fountains (see
`IsBlockFountainAbove`) are in bijection with
`Sₙ(321, 2143)` (vincular `2143`).

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 6. -/
theorem_wanted blockFountain_equiv_avoid_321_vincular2143 (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ({rows : List (ℕ × ℕ) // IsBlockFountainAbove 0 n rows} ≃
      {σ : Equiv.Perm (Fin n) // ¬ HasPattern σ pat321 ∧ ¬ HasVincular2143 σ})

/-- **Corollary 1**: the noncrossing, nonnesting set
partitions of `[n]` are in bijection with `Sₙ(321, 3412)`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Corollary 1. -/
theorem_wanted ncnn_equiv_avoid_321_3412 (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ({P : Finpartition (Finset.univ : Finset (Fin n)) //
        IsNoncrossingNonnesting P} ≃
      {σ : Equiv.Perm (Fin n) // ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412})

/-- **Proposition 12**: the directed column-convex
polyominoes of area `n` (see `IsDCCPolyomino`) are in
bijection with `Sₙ(231, 3124)`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 12. -/
theorem_wanted dccPolyomino_equiv_avoid_231_3124 (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ({S : Finset (ℤ × ℤ) // IsDCCPolyomino S ∧ S.card = n} ≃
      {σ : Equiv.Perm (Fin n) // ¬ HasPattern σ pat231 ∧ ¬ HasPattern σ pat3124})

end MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted
