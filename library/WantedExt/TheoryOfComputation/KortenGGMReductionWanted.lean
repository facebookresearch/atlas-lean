/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.TheoryOfComputation.GGMTreeEvaluationWanted
public import Mathlib.Data.List.MinMax

@[expose] public section

set_option autoImplicit false

namespace Cslib.KortenGGMReductionWanted

open Cslib.Circuits Cslib.GGMTreeEvaluationWanted

/-- The rank of an `n`-bit string in lexicographic order, with bit `0` most significant and
`false` before `true`. -/
def lexRank {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ q : Fin n, if x q then 2 ^ (n - 1 - q.val) else 0

/-- The lexicographically first `x` with `C x = y`, if there is one. -/
noncomputable def lexFirstPreimage {n : ℕ} (C : Circuit Boolean.signature n (2 * n))
    (y : List Bool) : Option (Fin n → Bool) :=
  (Finset.univ.filter fun x : Fin n → Bool =>
    List.ofFn (C.eval Boolean.interpretation x) = y).toList.argmin lexRank

/-- Leaf `j`'s value: block `j` of `f`, `n` bits long, padded with `false` beyond the end
of `f`. -/
def leafBlock (n : ℕ) (f : List Bool) (j : ℕ) : Fin n → Bool :=
  fun q => f.getD (j * n + q.val) false

/-- An `n`-bit value read from the first `n` entries of a list, padded with `false`. -/
def ofPrefix (n : ℕ) (p : List Bool) : Fin n → Bool :=
  fun q => p.getD q.val false

/-- A partially assigned tree: the value at vertex `(i, j)` (vertex `j` of level `i`), or
`none` (`⊥`). -/
abbrev PartialTree (n : ℕ) := ℕ → ℕ → Option (Fin n → Bool)

/-- The concatenated values of the two children `(i + 1, 2 j)` and `(i + 1, 2 j + 1)` of
`(i, j)`, an unassigned child reading as `false`s. -/
def childrenValue {n : ℕ} (tree : PartialTree n) (i j : ℕ) : List Bool :=
  List.ofFn ((tree (i + 1) (2 * j)).getD fun _ => false) ++
    List.ofFn ((tree (i + 1) (2 * j + 1)).getD fun _ => false)

/-- `tree` with the value at `(i, j)` replaced by `v`. -/
def setVertex {n : ℕ} (tree : PartialTree n) (i j : ℕ) (v : Option (Fin n → Bool)) :
    PartialTree n :=
  fun i' j' => if i' = i ∧ j' = j then v else tree i' j'

/-- States of Korten's algorithm: load leaf `j`, visit internal vertex `(i, j)` with the
existence query, extend the preimage prefix `p` of `(i, j)` bit by bit, or halt with a
non-image `y` of `C` or with every vertex assigned. -/
inductive KortenState (n : ℕ) where
  | load (j : ℕ) (tree : PartialTree n)
  | visit (i j : ℕ) (tree : PartialTree n)
  | search (i j : ℕ) (p : List Bool) (tree : PartialTree n)
  | found (y : List Bool) (tree : PartialTree n)
  | exhausted (tree : PartialTree n)

/-- The internal vertex visited after `(i, j)` in the bottom-up order: each level from right
to left (`j` decreasing), then the level above, ending at the root; `none` after the root. -/
def nextVertex (i j : ℕ) : Option (ℕ × ℕ) :=
  if 0 < j then some (i, j - 1)
  else if 0 < i then some (i - 1, 2 ^ (i - 1) - 1)
  else none

/-- The state after the visit of `(i, j)` ends with a value assigned to it. -/
def afterAssign {n : ℕ} (tree : PartialTree n) (i j : ℕ) : KortenState n :=
  match nextVertex i j with
  | some (i', j') => .visit i' j' tree
  | none => .exhausted tree

/-- **Korten's algorithm.** One transition, for a circuit `C : {0,1}ⁿ → {0,1}²ⁿ`, a tree of
height `k`, a string `f` and an oracle `oracle y p` meant to answer whether some `x` with
`C x = y` begins with the bits `p`. The leaves `(k, j)` receive the blocks of `f`, padded with
`false`; then the internal vertices are visited bottom up (`nextVertex`). At a vertex whose
children's values concatenate to `y`, one query asks whether `y` has a preimage; if not, the
algorithm halts with `y`. Otherwise `n` more queries find the lexicographically first
preimage bit by bit, and it is assigned to the vertex. Each transition is one oracle query or
a bounded number of operations on `n`-bit words. -/
def kortenStep {n : ℕ} (k : ℕ) (f : List Bool) (oracle : List Bool → List Bool → Bool) :
    KortenState n → Option (KortenState n)
  | .load j tree =>
      if j < 2 ^ k then some (.load (j + 1) (setVertex tree k j (some (leafBlock n f j))))
      else if 0 < k then some (.visit (k - 1) (2 ^ (k - 1) - 1) tree)
      else some (.exhausted tree)
  | .visit i j tree =>
      if oracle (childrenValue tree i j) [] then some (.search i j [] tree)
      else some (.found (childrenValue tree i j) tree)
  | .search i j p tree =>
      if p.length < n then
        some (.search i j (p ++ [!oracle (childrenValue tree i j) (p ++ [false])]) tree)
      else some (afterAssign (setVertex tree i j (some (ofPrefix n p))) i j)
  | .found _ _ => none
  | .exhausted _ => none

/-- Whether the internal vertex `(i', j')` comes before `(i, j)` in the bottom-up order of
`nextVertex`: on a lower level, or on the same level to the right. -/
def VisitedBefore (i' j' i j : ℕ) : Prop :=
  i < i' ∨ (i' = i ∧ j < j')

/-- **Local checks on a partially assigned tree.** For a tree of height `k` and a string `f`:
every leaf `(k, j)` holds block `j` of `f`; an internal vertex `(i, j)` holds `⊥` when the
vertex visited just before it (`nextVertex` of that vertex is `(i, j)`) holds `⊥` or when no
preimage of its children's values exists, and otherwise holds the lexicographically first
preimage of its children's values. Each check reads the values at a vertex, its two children
and the vertex visited before it. -/
def LocallyConsistent {n : ℕ} (C : Circuit Boolean.signature n (2 * n)) (k : ℕ)
    (f : List Bool) (tree : PartialTree n) : Prop :=
  (∀ j < 2 ^ k, tree k j = some (leafBlock n f j)) ∧
  ∀ i < k, ∀ j < 2 ^ i,
    ((∃ i' j', i' < k ∧ j' < 2 ^ i' ∧ nextVertex i' j' = some (i, j) ∧ tree i' j' = none) →
      tree i j = none) ∧
    ((¬ ∃ i' j', i' < k ∧ j' < 2 ^ i' ∧ nextVertex i' j' = some (i, j) ∧ tree i' j' = none) →
      tree i j = lexFirstPreimage C (childrenValue tree i j))

/-- The concatenation of all `2n`-bit strings in lexicographic order, a string of length
`n * 2 ^ (2 * n + 1)`. -/
def allStrings (n : ℕ) : List Bool :=
  (List.range (2 ^ (2 * n))).flatMap fun m =>
    List.ofFn fun q : Fin (2 * n) => m.testBit (2 * n - 1 - q.val)

/-- **Korten's reduction: from a non-image of the GGM tree, an NP oracle finds a non-image of
`C`.** Let `C : {0,1}ⁿ → {0,1}²ⁿ` be a De Morgan circuit, `T ≥ 4n`, `k` the least height with
`2^k n ≥ T`, and `GGM_T[C] = treeOutput C T k`. Let the oracle answer correctly whether some
`x` with `C x = y` begins with given bits, an NP predicate of `(C, y, p)`. Then:

1. For every `f ∈ {0,1}^T` outside the image of `GGM_T[C]`, Korten's algorithm (`kortenStep`,
   from all vertices `⊥`) halts within `a (T + n + 1)^d` transitions, for constants `a` and `d`
   independent of the instance, with a `2n`-bit string `y` outside the image of `C`.
2. Its computation history, the final partially assigned tree, contains the solution: some
   internal vertex `u = (i, j)` holds `⊥`, every internal vertex visited before `u` is assigned,
   and `y` is the concatenation of the values of `u`'s children.
3. The history passes the local checks (`LocallyConsistent`), and it is the only tree that
   passes them on the vertices of the tree of height `k`: each check reads a constant number of
   vertex values.
4. For `n ≥ 1` and `T = n · 2^(2n+1)` (so `k = 2n + 1`), the concatenation of all `2n`-bit
   strings is outside the image of `GGM_T[C]`.

Bit `0` of an `n`-bit string is its most significant bit for lexicographic order, and the
left child of a vertex holds the first half of `C`'s output. Within a level the vertices are
visited from right to left, as in Li's description; the leaves of a final partial block of `f`
and those beyond `f` are padded with `false`. Each transition is an oracle query or a bounded
number of operations on `n`-bit words; the encoding of `C` and the cost of the oracle's
queries are not modeled.

Source: [Z. Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified,
Truly Uniform* (§1.2.1 and §1.2.2, pp. 3–5; §3.1, Definition 3.1, and §3.2,
p. 7)][li2024symmetric], which describes the bottom-up algorithm with lexicographically first
preimages, the partially assigned GGM tree as its history, its local verifiability and the
non-image for `T = 2n · 2^(2n)`; Li notes that the lexicographically first requirement was
added to Korten's reduction by later work.

Source: [O. Korten, *The Hardest Explicit Construction* (proof of Theorem 7,
pp. 17–18)][korten2021hardest], which works back from the output layer of the tree of copies of `C`,
finding preimages with an inverter oracle until a block outside the image of `C` is found. -/
public theorem_wanted korten_reduction_ggm_tree :
    ∃ a d : ℕ, ∀ (n T k : ℕ) (C : Circuit Boolean.signature n (2 * n))
      (oracle : List Bool → List Bool → Bool)
      (_hT : 4 * n ≤ T) (_hcover : T ≤ 2 ^ k * n) (_hminimal : ∀ r < k, 2 ^ r * n < T)
      (_horacle : ∀ y p : List Bool, oracle y p = true ↔
        ∃ x : Fin n → Bool, List.ofFn (C.eval Boolean.interpretation x) = y ∧
          p <+: List.ofFn x),
      (∀ f : List Bool, f.length = T → f ∉ Set.range (treeOutput C T k) →
        ∃ (y : List Bool) (tree : PartialTree n),
          Nonempty (StateTransition.EvalsToInTime (kortenStep k f oracle)
            (.load 0 fun _ _ => none) (some (.found y tree)) (a * (T + n + 1) ^ d)) ∧
          y.length = 2 * n ∧
          (∀ x : Fin n → Bool, List.ofFn (C.eval Boolean.interpretation x) ≠ y) ∧
          (∃ i j, i < k ∧ j < 2 ^ i ∧ tree i j = none ∧
            (∀ i' j', i' < k → j' < 2 ^ i' → VisitedBefore i' j' i j → tree i' j' ≠ none) ∧
            y = childrenValue tree i j) ∧
          LocallyConsistent C k f tree ∧
          ∀ tree' : PartialTree n, LocallyConsistent C k f tree' →
            ∀ i ≤ k, ∀ j < 2 ^ i, tree' i j = tree i j) ∧
      (1 ≤ n → T = n * 2 ^ (2 * n + 1) → allStrings n ∉ Set.range (treeOutput C T k))

end Cslib.KortenGGMReductionWanted
