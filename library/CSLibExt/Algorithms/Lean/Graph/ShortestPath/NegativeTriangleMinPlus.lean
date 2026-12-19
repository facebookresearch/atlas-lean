/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.NegativeTriangle
public import Mathlib.Algebra.Tropical.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negative triangles and the (min,+) product

For finite index types, the (min,+) product `(A ⋆ B) i j = min_k (A i k + B k j)` of two
extended-integer matrices is the matrix product of their images in the min-plus semiring. A
tripartite graph with edge matrices `A`, `B` and `C` has a negative triangle exactly when the
minimum over all pairs of `(A ⋆ B) i j + C i j` is negative, so detection takes one (min,+)
product. Conversely, when the entries of `A` and `B` lie in `{-W, …, W} ∪ {⊤}`, a simultaneous
binary search computes `A ⋆ B` with `⌈log₂ (4W + 2)⌉` calls to an all-pairs negative triangle
procedure: each round asks, for every pair at once, whether the product entry lies below the
midpoint of its interval.

## Main results

* `hasNegativeTriangle_iff_inf_minPlusProduct_add_lt`: detection with one (min,+) product.
* `minPlusProduct_eq_entryOfCode_minPlusSearch`: the (min,+) product by simultaneous binary search
  over all-pairs negative triangle detection.

## Implementation notes

* The APNT procedure is main's `negativeTrianglePairs`, the set of pairs that lie on a negative
  triangle; the search calls it once per round, on the round's query matrix.
* The search codes the product entry `⊤` as `2W + 1`, so that all `4W + 2` possible entries are
  integers of `[-2W, 2W + 1]`.

## References

* Virginia Vassilevska Williams and R. Ryan Williams, *Subcubic Equivalences Between Path,
  Matrix, and Triangle Problems*, in the authors' version posted on V. Vassilevska Williams's MIT
  page (the version read), Section 4, Theorems 4.1 and 4.2 and their proofs (pp. 15 and 19);
  published in Journal of the ACM 65(5) (2018), Article 27 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Matrix

open MinTropical

variable {I J K : Type*}

/-! ### The (min,+) product -/

-- The (min,+) product of extended-integer matrices: the matrix product of their images in the
-- min-plus semiring.
@[nolint docBlame]
def minPlusProduct [Fintype K] (A : Matrix I K (WithTop ℤ)) (B : Matrix K J (WithTop ℤ)) :
    Matrix I J (WithTop ℤ) :=
  fun i j => untrop ((A.map trop * B.map trop) i j)

theorem minPlusProduct_apply [Fintype K] (A : Matrix I K (WithTop ℤ))
    (B : Matrix K J (WithTop ℤ)) (i : I) (j : J) :
    minPlusProduct A B i j = Finset.univ.inf fun k => A i k + B k j := by
  simp only [minPlusProduct, Matrix.mul_apply, Finset.untrop_sum', Function.comp_def, untrop_mul,
    Matrix.map_apply, untrop_trop]

-- A pair lies on a negative triangle exactly when its product entry plus its weight is negative.
theorem minPlusProduct_add_lt_zero_iff [Fintype K] {A : Matrix I K (WithTop ℤ)}
    {B : Matrix K J (WithTop ℤ)} {C : Matrix I J (WithTop ℤ)} {i : I} {j : J} :
    minPlusProduct A B i j + C i j < 0 ↔ ∃ k, IsNegativeTriangle A B C i j k := by
  simp_rw [isNegativeTriangle_iff, minPlusProduct_apply]
  constructor
  · intro h
    rcases (Finset.univ : Finset K).eq_empty_or_nonempty with hK | hK
    · rw [hK, Finset.inf_empty, WithTop.top_add] at h
      exact absurd h not_top_lt
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf _ hK fun k => A i k + B k j
      exact ⟨k, hk ▸ h⟩
  · rintro ⟨k, hk⟩
    refine lt_of_le_of_lt ?_ hk
    gcongr
    exact Finset.inf_le (Finset.mem_univ k)

/-- **Negative triangle detection with one (min,+) product.** Let $A$, $B$ and $C$ be matrices
with entries in $\mathbb{Z} \cup \{+\infty\}$, indexed by $I \times K$, $K \times J$ and
$I \times J$ for finite sets $I$, $J$ and $K$. They give the edge weights of a tripartite graph on
$I \cup J \cup K$, with $+\infty$ for an absent edge, and $(i, j, k)$ is a negative triangle when
$A_{ik} + B_{kj} + C_{ij} < 0$. Let $(A \star B)_{ij} = \min_{k \in K} (A_{ik} + B_{kj})$ be
the $(\min, +)$ product of $A$ and $B$, which is $+\infty$ when $K$ is empty. Then the graph has
a negative triangle if and only if
$\min_{(i, j) \in I \times J} \bigl((A \star B)_{ij} + C_{ij}\bigr) < 0$, the minimum of no
values being $+\infty$. So detecting a negative triangle takes one
$(\min, +)$ product and a minimum over the $|I|\,|J|$ pairs.

Here the $(\min, +)$ product is the matrix product over the min-plus semiring.

Source's version: Vassilevska Williams and Williams reduce the detection of a negative triangle to
the verification of a matrix product, for square matrices over a general $(\min, \odot)$
structure; the proof restates detection as the existence of $i$, $j$ and $k$ with
$A_{ik} \odot B_{kj} < C'_{ij}$, where $C'_{ij} = -C_{ij}$. The equivalence with one product and
a minimum over the pairs is derived here.

Source: V. Vassilevska Williams and R. Williams, *Subcubic equivalences between path, matrix, and
triangle problems*, in the authors' version posted on V. Vassilevska Williams's MIT page (the
version read), Section 4.1, Theorem 4.1 and its proof (p. 15); published in J. ACM 65(5) (2018),
Article 27 (not read; unverified). -/
theorem hasNegativeTriangle_iff_inf_minPlusProduct_add_lt [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I K (WithTop ℤ)) (B : Matrix K J (WithTop ℤ)) (C : Matrix I J (WithTop ℤ)) :
    HasNegativeTriangle A B C ↔
      (Finset.univ.inf fun p : I × J => minPlusProduct A B p.1 p.2 + C p.1 p.2) < 0 := by
  rw [hasNegativeTriangle_iff, Finset.inf_lt_iff]
  constructor
  · rintro ⟨⟨i, j⟩, h⟩
    exact ⟨(i, j), Finset.mem_univ _,
      minPlusProduct_add_lt_zero_iff.mpr (mem_negativeTrianglePairs.mp h)⟩
  · rintro ⟨⟨i, j⟩, -, h⟩
    exact ⟨(i, j), mem_negativeTrianglePairs.mpr (minPlusProduct_add_lt_zero_iff.mp h)⟩

/-! ### Simultaneous binary search -/

-- The code of a product entry: `⊤` becomes `2W + 1`.
@[nolint docBlame]
def entryCode (W : ℕ) (x : WithTop ℤ) : ℤ := x.untopD (2 * W + 1)

-- The product entry with code `z`.
@[nolint docBlame]
def entryOfCode (W : ℕ) (z : ℤ) : WithTop ℤ := if z = 2 * W + 1 then ⊤ else z

-- The midpoint of the interval of the pair `(i, j)`.
@[nolint docBlame]
def searchMid (s : I → J → ℤ × ℤ) (i : I) (j : J) : ℤ := ((s i j).1 + (s i j).2) / 2

-- The query of a round: minus the midpoints.
@[nolint docBlame]
def searchQuery (s : I → J → ℤ × ℤ) : Matrix I J (WithTop ℤ) :=
  fun i j => ((-searchMid s i j : ℤ) : WithTop ℤ)

-- One round, given the answer `P` to the round's query: a returned pair keeps the lower half of
-- its interval, any other pair the upper half.
@[nolint docBlame]
noncomputable def searchStep (P : Set (I × J)) (s : I → J → ℤ × ℤ) : I → J → ℤ × ℤ := by
  classical
  exact fun i j => if (i, j) ∈ P then ((s i j).1, searchMid s i j) else (searchMid s i j, (s i j).2)

-- The search: `R` rounds from the intervals `[-2W, 2W + 2)`, each with one call to the APNT
-- procedure on the round's query.
@[nolint docBlame]
noncomputable def minPlusSearch (A : Matrix I K (WithTop ℤ))
    (B : Matrix K J (WithTop ℤ)) (W R : ℕ) : I → J → ℤ × ℤ :=
  (fun s => searchStep (negativeTrianglePairs A B (searchQuery s)) s)^[R]
    fun _ _ => (-(2 * W : ℤ), 2 * W + 2)

-- With entries in `{-W, …, W} ∪ {⊤}`, the product entries lie in `{-2W, …, 2W} ∪ {⊤}`.
theorem minPlusProduct_bounded [Fintype K] {W : ℕ} {A : Matrix I K (WithTop ℤ)}
    {B : Matrix K J (WithTop ℤ)} (hA : ∀ i k, A i k = ⊤ ∨ ∃ z : ℤ, |z| ≤ W ∧ A i k = z)
    (hB : ∀ k j, B k j = ⊤ ∨ ∃ z : ℤ, |z| ≤ W ∧ B k j = z) (i : I) (j : J) :
    minPlusProduct A B i j = ⊤ ∨ ∃ z : ℤ, |z| ≤ 2 * W ∧ minPlusProduct A B i j = z := by
  rw [minPlusProduct_apply]
  rcases (Finset.univ : Finset K).eq_empty_or_nonempty with hK | hK
  · left
    rw [hK, Finset.inf_empty]
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf _ hK fun k => A i k + B k j
    rw [hk]
    rcases hA i k with ha | ⟨a, ha, ha'⟩
    · left
      rw [ha, WithTop.top_add]
    rcases hB k j with hb | ⟨b, hb, hb'⟩
    · left
      rw [hb, WithTop.add_top]
    · right
      refine ⟨a + b, ?_, ?_⟩
      · calc |a + b| ≤ |a| + |b| := abs_add_le a b
          _ ≤ W + W := add_le_add ha hb
          _ = 2 * W := by ring
      · rw [ha', hb', WithTop.coe_add]

-- The code of a product entry lies in `[-2W, 2W + 1]` and determines the entry.
theorem entryCode_minPlusProduct [Fintype K] {W : ℕ} {A : Matrix I K (WithTop ℤ)}
    {B : Matrix K J (WithTop ℤ)} (hA : ∀ i k, A i k = ⊤ ∨ ∃ z : ℤ, |z| ≤ W ∧ A i k = z)
    (hB : ∀ k j, B k j = ⊤ ∨ ∃ z : ℤ, |z| ≤ W ∧ B k j = z) (i : I) (j : J) :
    -(2 * W : ℤ) ≤ entryCode W (minPlusProduct A B i j) ∧
      entryCode W (minPlusProduct A B i j) ≤ 2 * W + 1 ∧
      entryOfCode W (entryCode W (minPlusProduct A B i j)) = minPlusProduct A B i j := by
  rcases minPlusProduct_bounded hA hB i j with h | ⟨z, hz, h⟩ <;> rw [h]
  · simp only [entryCode, WithTop.untopD_top, entryOfCode, ↓reduceIte]
    exact ⟨by omega, le_rfl, trivial⟩
  · simp only [entryCode, WithTop.untopD_coe, entryOfCode]
    have := abs_le.mp hz
    refine ⟨by omega, by omega, ?_⟩
    have hz' : z ≠ 2 * W + 1 := by omega
    simp [hz']

-- The APNT answer to a round's query returns `(i, j)` exactly when the code of the product entry
-- lies below the midpoint, provided the midpoint is at most `2W + 1`.
theorem mem_negativeTrianglePairs_searchQuery_iff [Fintype K] {W : ℕ}
    {A : Matrix I K (WithTop ℤ)} {B : Matrix K J (WithTop ℤ)}
    (hA : ∀ i k, A i k = ⊤ ∨ ∃ z : ℤ, |z| ≤ W ∧ A i k = z)
    (hB : ∀ k j, B k j = ⊤ ∨ ∃ z : ℤ, |z| ≤ W ∧ B k j = z) {s : I → J → ℤ × ℤ} {i : I} {j : J}
    (hmid : searchMid s i j ≤ 2 * W + 1) :
    (i, j) ∈ negativeTrianglePairs A B (searchQuery s) ↔
      entryCode W (minPlusProduct A B i j) < searchMid s i j := by
  rw [mem_negativeTrianglePairs, ← minPlusProduct_add_lt_zero_iff, searchQuery]
  rcases minPlusProduct_bounded hA hB i j with h | ⟨z, -, h⟩ <;> rw [h]
  · simp only [WithTop.top_add, entryCode, WithTop.untopD_top]
    exact iff_of_false not_top_lt (by omega)
  · simp only [entryCode, WithTop.untopD_coe, ← WithTop.coe_add]
    rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_lt_coe]
    omega

-- The APNT answer to a round's query returns `(i, j)` exactly when the product entry lies below
-- the midpoint.
theorem mem_negativeTrianglePairs_searchQuery_iff' [Fintype K] {A : Matrix I K (WithTop ℤ)}
    {B : Matrix K J (WithTop ℤ)} (s : I → J → ℤ × ℤ) {i : I} {j : J} :
    (i, j) ∈ negativeTrianglePairs A B (searchQuery s) ↔
      minPlusProduct A B i j < ((searchMid s i j : ℤ) : WithTop ℤ) := by
  rw [mem_negativeTrianglePairs, ← minPlusProduct_add_lt_zero_iff, searchQuery]
  induction minPlusProduct A B i j using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    rw [← WithTop.coe_add, show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl,
      WithTop.coe_lt_coe, WithTop.coe_lt_coe]
    omega

-- One round of the search, unfolded.
theorem minPlusSearch_succ (A : Matrix I K (WithTop ℤ)) (B : Matrix K J (WithTop ℤ))
    (W R : ℕ) :
    minPlusSearch A B W (R + 1) = searchStep
      (negativeTrianglePairs A B (searchQuery (minPlusSearch A B W R))) (minPlusSearch A B W R) :=
  Function.iterate_succ_apply' _ _ _

-- The invariant of the search: after `r` rounds the interval of `(i, j)` contains the code of the
-- product entry, ends at most at `2W + 2`, and has length `ℓ` with `(ℓ - 1) 2 ^ r ≤ 4W + 1`.
theorem minPlusSearch_invariant [Fintype K] {W : ℕ} {A : Matrix I K (WithTop ℤ)}
    {B : Matrix K J (WithTop ℤ)} (hA : ∀ i k, A i k = ⊤ ∨ ∃ z : ℤ, |z| ≤ W ∧ A i k = z)
    (hB : ∀ k j, B k j = ⊤ ∨ ∃ z : ℤ, |z| ≤ W ∧ B k j = z) (r : ℕ) (i : I) (j : J) :
    (minPlusSearch A B W r i j).1 ≤ entryCode W (minPlusProduct A B i j) ∧
      entryCode W (minPlusProduct A B i j) < (minPlusSearch A B W r i j).2 ∧
      (minPlusSearch A B W r i j).2 ≤ 2 * W + 2 ∧
      ((minPlusSearch A B W r i j).2 - (minPlusSearch A B W r i j).1 - 1) * 2 ^ r ≤ 4 * W + 1 := by
  obtain ⟨hlo, hhi, -⟩ := entryCode_minPlusProduct hA hB i j
  induction r with
  | zero =>
    simp only [minPlusSearch, Function.iterate_zero, id_eq, pow_zero, mul_one]
    omega
  | succ r ih =>
    rw [minPlusSearch_succ]
    simp only [searchStep]
    obtain ⟨h1, h2, h3, h4⟩ := ih
    set s := minPlusSearch A B W r
    set v := entryCode W (minPlusProduct A B i j)
    have hmdef : searchMid s i j = ((s i j).1 + (s i j).2) / 2 := rfl
    have hmid : searchMid s i j ≤ 2 * W + 1 := by omega
    have hmem := mem_negativeTrianglePairs_searchQuery_iff hA hB hmid
    have hpow : (0 : ℤ) ≤ 2 ^ r := by positivity
    split_ifs with hP
    · rw [hmem] at hP
      dsimp only
      refine ⟨h1, hP, by omega, ?_⟩
      have hle : 2 * (searchMid s i j - (s i j).1 - 1) ≤ (s i j).2 - (s i j).1 - 1 := by omega
      rw [pow_succ]
      nlinarith
    · rw [hmem] at hP
      dsimp only
      refine ⟨by omega, h2, h3, ?_⟩
      have hle : 2 * ((s i j).2 - searchMid s i j - 1) ≤ (s i j).2 - (s i j).1 - 1 := by omega
      rw [pow_succ]
      nlinarith

/-- **The (min,+) product by simultaneous binary search over APNT.** Let $W \ge 0$ be an integer
and let $A$ and $B$ be matrices indexed by $I \times K$ and $K \times J$, for finite sets $I$, $J$
and $K$, with entries in $\{-W, \dots, W\} \cup \{+\infty\}$. Every entry of their $(\min, +)$
product $(A \star B)_{ij} = \min_{k \in K} (A_{ik} + B_{kj})$ is one of the $4W + 2$ values
$\{-2W, \dots, 2W\} \cup \{+\infty\}$. An APNT procedure returns, for a matrix $C$ indexed by
$I \times J$, the set of pairs $(i, j)$ that lie on a negative triangle $(i, j, k)$, that is,
$A_{ik} + B_{kj} + C_{ij} < 0$ for some $k$. Code $+\infty$ as $2W + 1$, give every pair $(i, j)$
the interval $[\ell_{ij}, h_{ij}) = [-2W, 2W + 2)$, and in each round call the procedure once, on
$C_{ij} = -m_{ij}$ with $m_{ij} = \lfloor (\ell_{ij} + h_{ij}) / 2 \rfloor$: replace $h_{ij}$
by $m_{ij}$ when the procedure returns $(i, j)$, which happens exactly when
$(A \star B)_{ij} < m_{ij}$, and $\ell_{ij}$ by $m_{ij}$ otherwise. After
$R \ge \lceil \log_2 (4W + 2) \rceil$ rounds, for every pair, $(A \star B)_{ij} = +\infty$ if
$\ell_{ij} = 2W + 1$ and $(A \star B)_{ij} = \ell_{ij}$ otherwise. So the $(\min, +)$ product
takes $\lceil \log_2 (4W + 2) \rceil$ calls to the procedure.

Here the procedure's answer is the set of pairs that lie on a negative triangle.

Source's version: Vassilevska Williams and Williams search, for every pair at once, the interval
$[-W, W]$ of the finite entries of the product, where $W$ is the largest integer of a general
$(\min, \odot)$ structure, with an oracle that lists negative triangles on pairwise distinct
pairs $(i, j)$, and bound the number of rounds by $O(\log W)$. The count
$\lceil \log_2 (4W + 2) \rceil$ for entries of $A$ and $B$ in
$\{-W, \dots, W\} \cup \{+\infty\}$, the code $2W + 1$ of $+\infty$ and the use of the set of
all pairs on a negative triangle are derived here.

Source: V. Vassilevska Williams and R. Williams, *Subcubic equivalences between path, matrix, and
triangle problems*, in the authors' version posted on V. Vassilevska Williams's MIT page (the
version read), Section 4.2, the proof of Theorem 4.2 (p. 19); published in J. ACM 65(5) (2018),
Article 27 (not read; unverified). -/
theorem minPlusProduct_eq_entryOfCode_minPlusSearch [Fintype K] {W : ℕ}
    {A : Matrix I K (WithTop ℤ)} {B : Matrix K J (WithTop ℤ)}
    (hA : ∀ i k, A i k = ⊤ ∨ ∃ z : ℤ, |z| ≤ W ∧ A i k = z)
    (hB : ∀ k j, B k j = ⊤ ∨ ∃ z : ℤ, |z| ≤ W ∧ B k j = z) {R : ℕ}
    (hR : Nat.clog 2 (4 * W + 2) ≤ R) (i : I) (j : J) :
    (minPlusProduct A B i j = ⊤ ∨ ∃ z : ℤ, |z| ≤ 2 * W ∧ minPlusProduct A B i j = z) ∧
      (∀ s : I → J → ℤ × ℤ, (i, j) ∈ negativeTrianglePairs A B (searchQuery s) ↔
        minPlusProduct A B i j < ((searchMid s i j : ℤ) : WithTop ℤ)) ∧
      minPlusProduct A B i j = entryOfCode W (minPlusSearch A B W R i j).1 := by
  refine ⟨minPlusProduct_bounded hA hB i j, fun s ↦ mem_negativeTrianglePairs_searchQuery_iff' s,
    ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := minPlusSearch_invariant hA hB R i j
  obtain ⟨-, -, hcode⟩ := entryCode_minPlusProduct hA hB i j
  have hpowN : 4 * W + 2 ≤ 2 ^ R :=
    (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) hR)
  have hpow : (4 * W + 2 : ℤ) ≤ 2 ^ R := by exact_mod_cast hpowN
  have hlen : (minPlusSearch A B W R i j).2 - (minPlusSearch A B W R i j).1 - 1 < 1 := by
    by_contra hge
    have hge' := not_lt.mp hge
    nlinarith
  rw [show (minPlusSearch A B W R i j).1 = entryCode W (minPlusProduct A B i j) by omega, hcode]

end Cslib.Algorithms.Lean.Matrix
