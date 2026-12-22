/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.HirschbergAlignment
public import CSLibExt.Algorithms.Lean.DynamicProgramming.SequenceAlignment
public import CSLibExt.Bioinformatics.Clustering.OptimalLeafOrdering
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.ReduceOption
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.BundledFun

/-!
# Direct optimization for the tree alignment problem

The tree alignment problem asks, for a rooted binary tree whose leaves carry sequences, for
sequences at the internal vertices minimizing the sum of the edit distances along the edges.
Letters and the indel symbol are `Option α` (`none` is the indel), and `d` is a distance on them
with natural-number values (Mathlib's bundled `PseudoMetric (Option α) ℕ` in the theorems). The
edit distance `seqDist` of two sequences is the Needleman–Wunsch recursion with substitution
costs `d (some a) (some b)` and indel costs `d (some a) none`.

A reduced alignment graph (RAG) is a list of finite sets of letters and indels; it contains the
sequences obtained by choosing one element from each set and deleting the indels (`Contains`).
The RAG edit distance `ragDist` is the same recursion with the set distance
`setDist d X Y = min {d x y | x ∈ X, y ∈ Y}` (`0` when `X` or `Y` is empty), and the median of
two aligned RAGs keeps, at every column, the elements that realize the set distance
(`medianSet`, `medianRAG`). Direct optimization (`directOpt`) assigns a RAG to every vertex in
a post-order pass and adds up the RAG edit distances of the children. Trees are the dendrograms
of `CSLibExt.Bioinformatics.Clustering.OptimalLeafOrdering` with sequences at the leaves, and a
labelling of the vertices is a sequence for every path from the root (`false` for a left turn).

## Main results

* `ragDist_le_seqDist` and `exists_contains_ragDist_eq_seqDist`: the RAG edit distance is at
  most the edit distance of any two contained sequences and, for RAGs of nonempty sets, equal to
  that of some two contained sequences.
* `exists_contains_ragDist_eq`: the median property of the median RAG of an optimal alignment.
* `exists_agrees_labellingCost_eq_directOptWith` and `le_directOptWith`: some labelling of the
  tree that agrees with the leaf sequences has total cost equal to the direct-optimization cost,
  and every lower bound for the costs of such labellings is at most that cost.
* `encard_contains_le`: a RAG contains at most as many sequences as it has choices.

## Implementation notes

The edit distances are built from `Cslib.Algorithms.Lean.nwScore` of
`CSLibExt.Algorithms.Lean.DynamicProgramming.SequenceAlignment`: an alignment cost with a
substitution cost `c` and indel costs `g` per letter is the sum of the indel costs of both
sequences minus the Needleman–Wunsch score for the substitution score `g x + g y - c x y` and gap
score `0` (`nwCost`). The optimal alignment that direct optimization uses is Hirschberg's
alignment (`Cslib.Algorithms.Lean.hirschberg`) for that score.

## References

* [A. Varón and W. C. Wheeler, *The tree alignment problem*][varon2012tree]
-/

public section

namespace Cslib.Bioinformatics.Phylogenetics.DirectOptimization

open Cslib.Algorithms.Lean
open Cslib.Bioinformatics.Clustering.OptimalLeafOrdering (Dendrogram)

/-! ### Alignment costs with indel costs per letter -/

section Cost

variable {β : Type*} (c : β → β → ℤ) (g : β → ℤ)

/-- **Cost of an alignment column.** Given integer substitution costs $c(x, y)$ for letters $x, y$
and integer indel costs $g(x)$ for letters $x$, a column pairing letters $x$ and $y$ costs
$c(x, y)$, a column pairing a letter $x$ with a gap (on either side) costs $g(x)$, and a column with
a gap on both sides costs $0$.

Source: derived here. -/
def columnCost : Option β × Option β → ℤ
  | (some x, some y) => c x y
  | (some x, none) => g x
  | (none, some y) => g y
  | (none, none) => 0

-- The cost of each kind of column.
@[simp] theorem columnCost_some_some (x y : β) : columnCost c g (some x, some y) = c x y := by
  simp only [columnCost]

@[simp] theorem columnCost_some_none (x : β) : columnCost c g (some x, none) = g x := by
  simp only [columnCost]

@[simp] theorem columnCost_none_some (y : β) : columnCost c g (none, some y) = g y := by
  simp only [columnCost]

@[simp] theorem columnCost_none_none : columnCost c g (none, none) = 0 := by
  simp only [columnCost]

/-- **Cost of an alignment.** Given integer substitution costs $c(x, y)$ and integer indel costs
$g(x)$ for letters $x, y$, the cost of an alignment is the sum of the costs of its columns:
$c(x, y)$ for a column pairing letters $x$ and $y$, $g(x)$ for a column pairing a letter $x$ with a
gap, and $0$ for a column with a gap on both sides.

Source: derived here. -/
def alignmentCost (A : Alignment β) : ℤ :=
  (A.map (columnCost c g)).sum

-- `alignmentCost`, unfolded.
theorem alignmentCost_def (A : Alignment β) :
    alignmentCost c g A = (A.map (columnCost c g)).sum := by
  rw [alignmentCost]

/-- **Needleman–Wunsch cost.** Given integer substitution costs $c(x, y)$ for letters $x, y$ and
integer indel costs $g(x)$ for letters $x$, the cost of two sequences $x = x_1 \dots x_m$ and
$y = y_1 \dots y_n$ is

$$E(x, y) = \sum_i g(x_i) + \sum_j g(y_j) - \mathrm{NW}(x, y),$$

where $\mathrm{NW}$ is the Needleman–Wunsch score for the substitution score $g(a) + g(b) - c(a, b)$
and the gap score $0$. It satisfies $E(\langle\rangle, y) = \sum_j g(y_j)$,
$E(x, \langle\rangle) = \sum_i g(x_i)$ and

$$E(a x, b y) = \min\bigl(E(x, y) + c(a, b),\ E(x, b y) + g(a),\ E(a x, y) + g(b)\bigr),$$

where $a x$ is the sequence with first letter $a$ followed by $x$.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Eq. (1))][varon2012tree], which
states the recursion and its base cases for $c(a, b) = d(a, b)$ and $g(a) = d(a, \mathrm{indel})$
given by a distance $d$; the expression through the Needleman–Wunsch score is derived here. -/
def nwCost (xs ys : List β) : ℤ :=
  (xs.map g).sum + (ys.map g).sum - nwScore (fun x y => g x + g y - c x y) 0 xs ys

-- `nwCost`, unfolded.
theorem nwCost_def (xs ys : List β) :
    nwCost c g xs ys =
      (xs.map g).sum + (ys.map g).sum - nwScore (fun x y => g x + g y - c x y) 0 xs ys := by
  rw [nwCost]

/-- **Base case with the first sequence empty.** Given integer substitution costs $c$ and integer
indel costs $g$, with Needleman–Wunsch cost $E$, the cost of the empty sequence and a sequence
$y_1 \dots y_n$ is $E(\langle\rangle, y) = \sum_j g(y_j)$, the sum of the indel costs of the letters
of $y$.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Eq. (1), base
cases)][varon2012tree], stated there for $g(a) = d(a, \mathrm{indel})$ given by a distance $d$; the
statement for any integer costs is derived here. -/
theorem nwCost_nil_left (ys : List β) : nwCost c g [] ys = (ys.map g).sum := by
  simp [nwCost, nwScore_nil_left]

/-- **Base case with the second sequence empty.** Given integer substitution costs $c$ and integer
indel costs $g$, with Needleman–Wunsch cost $E$, the cost of a sequence $x_1 \dots x_m$ and the
empty sequence is $E(x, \langle\rangle) = \sum_i g(x_i)$, the sum of the indel costs of the letters
of $x$.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Eq. (1), base
cases)][varon2012tree], stated there for $g(a) = d(a, \mathrm{indel})$ given by a distance $d$; the
statement for any integer costs is derived here. -/
theorem nwCost_nil_right (xs : List β) : nwCost c g xs [] = (xs.map g).sum := by
  simp [nwCost, nwScore_nil_right]

/-- **The Needleman–Wunsch recursion for costs.** Given integer substitution costs $c$ and integer
indel costs $g$, with Needleman–Wunsch cost $E$, for letters $a, b$ and sequences $x, y$,
$$E(a x, b y) = \min\bigl(E(x, y) + c(a, b),\ E(x, b y) + g(a),\ E(a x, y) + g(b)\bigr).$$

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Eq. (1))][varon2012tree], stated
there for $c(a, b) = d(a, b)$ and $g(a) = d(a, \mathrm{indel})$ given by a distance $d$; the
statement for any integer costs is derived here. -/
theorem nwCost_cons_cons (a b : β) (xs ys : List β) :
    nwCost c g (a :: xs) (b :: ys) =
      min (min (nwCost c g xs ys + c a b) (nwCost c g xs (b :: ys) + g a))
        (nwCost c g (a :: xs) ys + g b) := by
  simp only [nwCost, nwScore_eq, List.map_cons, List.sum_cons, add_zero]
  generalize nwScore (fun x y => g x + g y - c x y) 0 xs ys = p
  generalize nwScore (fun x y => g x + g y - c x y) 0 xs (b :: ys) = q
  generalize nwScore (fun x y => g x + g y - c x y) 0 (a :: xs) ys = r
  rw [max_def, max_def, min_def, min_def]
  split_ifs <;> omega

/-- **Deleting a first letter.** Given integer substitution costs $c$ and integer indel costs $g$,
with Needleman–Wunsch cost $E$, $E(a x, y) \le E(x, y) + g(a)$ for every letter $a$ and all
sequences $x, y$.

Source: derived here. -/
theorem nwCost_cons_left_le (a : β) (xs ys : List β) :
    nwCost c g (a :: xs) ys ≤ nwCost c g xs ys + g a := by
  cases ys with
  | nil =>
    simp only [nwCost_nil_right, List.map_cons, List.sum_cons]
    omega
  | cons b ys =>
    rw [nwCost_cons_cons]
    exact min_le_of_left_le (min_le_right _ _)

/-- **Inserting a first letter.** Given integer substitution costs $c$ and integer indel costs $g$,
with Needleman–Wunsch cost $E$, $E(x, b y) \le E(x, y) + g(b)$ for every letter $b$ and all
sequences $x, y$.

Source: derived here. -/
theorem nwCost_cons_right_le (b : β) (xs ys : List β) :
    nwCost c g xs (b :: ys) ≤ nwCost c g xs ys + g b := by
  cases xs with
  | nil =>
    simp only [nwCost_nil_left, List.map_cons, List.sum_cons]
    omega
  | cons a xs =>
    rw [nwCost_cons_cons]
    exact min_le_right _ _

/-- **Substituting first letters.** Given integer substitution costs $c$ and integer indel costs
$g$, with Needleman–Wunsch cost $E$, $E(a x, b y) \le E(x, y) + c(a, b)$ for all letters $a, b$ and
sequences $x, y$.

Source: derived here. -/
theorem nwCost_cons_cons_le (a b : β) (xs ys : List β) :
    nwCost c g (a :: xs) (b :: ys) ≤ nwCost c g xs ys + c a b := by
  rw [nwCost_cons_cons]
  exact min_le_of_left_le (min_le_left _ _)

private theorem nwCost_cons_cons_cases (a b : β) (xs ys : List β) :
    nwCost c g (a :: xs) (b :: ys) = nwCost c g xs ys + c a b ∨
      nwCost c g (a :: xs) (b :: ys) = nwCost c g xs (b :: ys) + g a ∨
      nwCost c g (a :: xs) (b :: ys) = nwCost c g (a :: xs) ys + g b := by
  rw [nwCost_cons_cons]
  rcases min_choice (min (nwCost c g xs ys + c a b) (nwCost c g xs (b :: ys) + g a))
      (nwCost c g (a :: xs) ys + g b) with h | h <;> rw [h]
  · rcases min_choice (nwCost c g xs ys + c a b) (nwCost c g xs (b :: ys) + g a) with h' | h' <;>
      simp [h']
  · simp

/-- **Costs are nonnegative.** If all substitution costs $c(x, y)$ and all indel costs $g(x)$ are
nonnegative integers, then so is the Needleman–Wunsch cost $E(x, y)$ of any two sequences.

Source: derived here. -/
theorem nwCost_nonneg (hc : ∀ x y, 0 ≤ c x y) (hg : ∀ x, 0 ≤ g x) :
    ∀ xs ys : List β, 0 ≤ nwCost c g xs ys
  | [], ys => by
    rw [nwCost_nil_left]
    exact List.sum_nonneg fun y hy => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
      exact hg x
  | a :: xs, [] => by
    rw [nwCost_nil_right]
    exact List.sum_nonneg fun y hy => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
      exact hg x
  | a :: xs, b :: ys => by
    rw [nwCost_cons_cons]
    have h1 := nwCost_nonneg hc hg xs ys
    have h2 := nwCost_nonneg hc hg xs (b :: ys)
    have h3 := nwCost_nonneg hc hg (a :: xs) ys
    have := hc a b
    have := hg a
    have := hg b
    exact le_min (le_min (by omega) (by omega)) (by omega)

/-- **The cost is symmetric.** Given integer substitution costs $c$ and integer indel costs $g$,
with Needleman–Wunsch cost $E$, if $c$ is symmetric, $c(x, y) = c(y, x)$, then $E(x, y) = E(y, x)$
for all sequences $x, y$.

Source: derived here. -/
theorem nwCost_comm (hc : ∀ x y, c x y = c y x) :
    ∀ xs ys : List β, nwCost c g xs ys = nwCost c g ys xs
  | [], ys => by rw [nwCost_nil_left, nwCost_nil_right]
  | a :: xs, [] => by rw [nwCost_nil_left, nwCost_nil_right]
  | a :: xs, b :: ys => by
    rw [nwCost_cons_cons, nwCost_cons_cons, nwCost_comm hc xs ys, nwCost_comm hc xs (b :: ys),
      nwCost_comm hc (a :: xs) ys, hc a b, min_right_comm]

private theorem nwCost_triangle_aux (hc : ∀ x y, 0 ≤ c x y) (hg : ∀ x, 0 ≤ g x)
    (hsymm : ∀ x y, c x y = c y x) (htri : ∀ x y z, c x z ≤ c x y + c y z)
    (hgap : ∀ x y, g x ≤ c x y + g y) :
    ∀ n (xs ys zs : List β), xs.length + ys.length + zs.length = n →
      nwCost c g ys zs ≤ nwCost c g ys xs + nwCost c g xs zs := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro xs ys zs hn
  have IH : ∀ xs' ys' zs' : List β, xs'.length + ys'.length + zs'.length < n →
      nwCost c g ys' zs' ≤ nwCost c g ys' xs' + nwCost c g xs' zs' :=
    fun xs' ys' zs' h => ih _ h xs' ys' zs' rfl
  have N0 := nwCost_nonneg c g hc hg
  match ys, xs, zs with
  | y :: ys, [], zs =>
    have h1 := nwCost_cons_left_le c g y ys zs
    have h2 := IH [] ys zs (by simp at hn ⊢; omega)
    have h3 : nwCost c g (y :: ys) [] = nwCost c g ys [] + g y := by
      simp only [nwCost_nil_right, List.map_cons, List.sum_cons]; ring
    omega
  | y :: ys, x :: xs, zs =>
    rcases nwCost_cons_cons_cases c g y x ys xs with h | h | h
    · -- `y` is aligned with `x`
      match zs with
      | [] =>
        have h1 : nwCost c g (y :: ys) [] = nwCost c g ys [] + g y := by
          simp only [nwCost_nil_right, List.map_cons, List.sum_cons]; ring
        have h2 : nwCost c g (x :: xs) [] = nwCost c g xs [] + g x := by
          simp only [nwCost_nil_right, List.map_cons, List.sum_cons]; ring
        have h3 := IH xs ys [] (by simp at hn ⊢; omega)
        have h4 := hgap y x
        omega
      | z :: zs =>
        rcases nwCost_cons_cons_cases c g x z xs zs with h' | h' | h'
        · have h1 := nwCost_cons_cons_le c g y z ys zs
          have h2 := IH xs ys zs (by simp at hn ⊢; omega)
          have h3 := htri y x z
          omega
        · have h1 := nwCost_cons_left_le c g y ys (z :: zs)
          have h2 := IH xs ys (z :: zs) (by simp at hn ⊢; omega)
          have h3 := hgap y x
          omega
        · have h1 := nwCost_cons_right_le c g z (y :: ys) zs
          have h2 := IH (x :: xs) (y :: ys) zs (by simp at hn ⊢; omega)
          omega
    · -- `y` is deleted
      have h1 := nwCost_cons_left_le c g y ys zs
      have h2 := IH (x :: xs) ys zs (by simp at hn ⊢; omega)
      omega
    · -- `x` is inserted
      match zs with
      | [] =>
        have h1 := IH xs (y :: ys) [] (by simp at hn ⊢; omega)
        have h2 : nwCost c g (x :: xs) [] = nwCost c g xs [] + g x := by
          simp only [nwCost_nil_right, List.map_cons, List.sum_cons]; ring
        have := hg x
        omega
      | z :: zs =>
        rcases nwCost_cons_cons_cases c g x z xs zs with h' | h' | h'
        · have h1 := nwCost_cons_right_le c g z (y :: ys) zs
          have h2 := IH xs (y :: ys) zs (by simp at hn ⊢; omega)
          have h3 := hgap z x
          have h4 := hsymm z x
          omega
        · have h1 := IH xs (y :: ys) (z :: zs) (by simp at hn ⊢; omega)
          have := hg x
          omega
        · have h1 := nwCost_cons_right_le c g z (y :: ys) zs
          have h2 := IH (x :: xs) (y :: ys) zs (by simp at hn ⊢; omega)
          omega
  | [], [], zs =>
    have h1 : nwCost c g [] ([] : List β) = 0 := by simp [nwCost_nil_left]
    omega
  | [], x :: xs, [] =>
    have h1 : nwCost c g [] ([] : List β) = 0 := by simp [nwCost_nil_left]
    have := N0 [] (x :: xs)
    have := N0 (x :: xs) []
    omega
  | [], x :: xs, z :: zs =>
    have hx : nwCost c g [] (x :: xs) = nwCost c g [] xs + g x := by
      simp only [nwCost_nil_left, List.map_cons, List.sum_cons]; ring
    have hz : nwCost c g [] (z :: zs) = nwCost c g [] zs + g z := by
      simp only [nwCost_nil_left, List.map_cons, List.sum_cons]; ring
    rcases nwCost_cons_cons_cases c g x z xs zs with h' | h' | h'
    · have h2 := IH xs [] zs (by simp at hn ⊢; omega)
      have h3 := hgap z x
      have h4 := hsymm z x
      omega
    · have h2 := IH xs [] (z :: zs) (by simp at hn ⊢; omega)
      have := hg x
      omega
    · have h2 := IH (x :: xs) [] zs (by simp at hn ⊢; omega)
      omega

/-- **The triangle inequality for costs.** Given integer substitution costs $c$ and integer indel
costs $g$, with Needleman–Wunsch cost $E$, suppose that $c$ and $g$ are nonnegative, that $c$ is
symmetric and satisfies the triangle inequality $c(x, z) \le c(x, y) + c(y, z)$, and that
$g(x) \le c(x, y) + g(y)$ for all letters $x, y$. Then $E(y, z) \le E(y, x) + E(x, z)$ for all
sequences $x, y, z$.

Source: derived here. -/
theorem nwCost_triangle (hc : ∀ x y, 0 ≤ c x y) (hg : ∀ x, 0 ≤ g x)
    (hsymm : ∀ x y, c x y = c y x) (htri : ∀ x y z, c x z ≤ c x y + c y z)
    (hgap : ∀ x y, g x ≤ c x y + g y) (xs ys zs : List β) :
    nwCost c g ys zs ≤ nwCost c g ys xs + nwCost c g xs zs :=
  nwCost_triangle_aux c g hc hg hsymm htri hgap _ xs ys zs rfl

/-- The indel cost of an alignment's letters minus its score for the substitution score
`g x + g y - c x y` and gap score `0` is its cost. -/
private theorem alignmentCost_eq (A : Alignment β) :
    alignmentCost c g A = ((A.filterMap Prod.fst).map g).sum + ((A.filterMap Prod.snd).map g).sum -
      alignmentScore (fun x y => g x + g y - c x y) 0 A := by
  induction A with
  | nil => simp [alignmentCost, alignmentScore]
  | cons p A ih =>
    rcases p with ⟨_ | x, _ | y⟩ <;>
      simp only [alignmentCost, alignmentScore, List.map_cons, List.sum_cons, List.filterMap_cons,
        columnCost, columnScore] at ih ⊢ <;> omega

-- From the optimality of the Needleman–Wunsch score, `alignmentScore_le_nwScore`.
/-- **The Needleman–Wunsch cost is optimal.** Given integer substitution costs $c$ and integer indel
costs $g$, with Needleman–Wunsch cost $E$, every valid alignment of two sequences $x, y$ has cost at
least $E(x, y)$.

Source: derived here. -/
theorem nwCost_le_alignmentCost {xs ys : List β} {A : Alignment β} (hA : IsAlignment A xs ys) :
    nwCost c g xs ys ≤ alignmentCost c g A := by
  rw [alignmentCost_eq, hA.2.1, hA.2.2, nwCost]
  have := alignmentScore_le_nwScore (fun x y => g x + g y - c x y) 0 xs ys A hA
  omega

/-- **An optimal score gives the least cost.** Given integer substitution costs $c(x, y)$ and
integer indel costs $g(x)$, with Needleman–Wunsch cost $E$, let $A$ be a valid alignment of
sequences $x$ and $y$ whose Needleman–Wunsch alignment score, for the substitution score
$g(a) + g(b) - c(a, b)$ and the gap score $0$, is the Needleman–Wunsch score of $x$ and $y$. Then
the cost of $A$ is $E(x, y)$.

Source: derived here. -/
theorem alignmentCost_eq_nwCost {xs ys : List β} {A : Alignment β} (hA : IsAlignment A xs ys)
    (hopt : alignmentScore (fun x y => g x + g y - c x y) 0 A =
      nwScore (fun x y => g x + g y - c x y) 0 xs ys) :
    alignmentCost c g A = nwCost c g xs ys := by
  rw [alignmentCost_eq, hA.2.1, hA.2.2, hopt, nwCost]

end Cost

/-! ### Sequences, RAGs and their edit distances -/

variable {α : Type*} (d : Option α → Option α → ℕ)

/-- **Edit distance of sequences.** Let $d$ be a function with natural-number values on pairs of
elements of an alphabet $\alpha$ extended by an indel symbol. For sequences over $\alpha$, the edit
distance $e(x, y)$ is the Needleman–Wunsch recursion with substitution cost $d(a, b)$ and indel cost
$d(a, \mathrm{indel})$ for letters $a, b$:

$$e(a x, b y) = \min\bigl(e(x, y) + d(a, b),\ e(x, b y) + d(a, \mathrm{indel}),
\ e(a x, y) + d(b, \mathrm{indel})\bigr),$$

with $e(\langle\rangle, y) = \sum_j d(y_j, \mathrm{indel})$ and
$e(x, \langle\rangle) = \sum_i d(x_i, \mathrm{indel})$.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Eq. (1))][varon2012tree], for a
distance $d$. -/
def seqDist (xs ys : List α) : ℤ :=
  nwCost (fun a b => (d (some a) (some b) : ℤ)) (fun a => (d (some a) none : ℤ)) xs ys

-- `seqDist`, unfolded.
theorem seqDist_def (xs ys : List α) :
    seqDist d xs ys =
      nwCost (fun a b => (d (some a) (some b) : ℤ)) (fun a => (d (some a) none : ℤ)) xs ys := by
  rw [seqDist]

/-- **Sequences contained in a RAG.** A reduced alignment graph (RAG) is a list of finite sets of
letters and indels. It contains a sequence $x$ when choosing one element from each set, in order,
and deleting the indels gives $x$.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (section "Sets of Sequences,
Edition Distance, and Medians")][varon2012tree], where the sets of a RAG are nonempty. -/
def Contains (A : List (Finset (Option α))) (xs : List α) : Prop :=
  ∃ cs : List (Option α), List.Forall₂ (fun o X => o ∈ X) cs A ∧ cs.reduceOption = xs

-- `Contains`, unfolded.
theorem contains_iff (A : List (Finset (Option α))) (xs : List α) :
    Contains A xs ↔
      ∃ cs : List (Option α), List.Forall₂ (fun o X => o ∈ X) cs A ∧ cs.reduceOption = xs := by
  rw [Contains]

/-- **Distance between sets.** Let $d$ be a function with natural-number values on pairs of letters
and indels. For finite sets $X, Y$ of letters and indels,
$d_P(X, Y) = \min\{d(x, y) : x \in X, y \in Y\}$; it is $0$ when $X$ or $Y$ is empty.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (section "Sets of Sequences,
Edition Distance, and Medians", before Observation 2)][varon2012tree], for nonempty sets. -/
def setDist (X Y : Finset (Option α)) : ℕ :=
  if h : (X ×ˢ Y).Nonempty then (X ×ˢ Y).inf' h fun p => d p.1 p.2 else 0

-- `setDist`, unfolded.
theorem setDist_def (X Y : Finset (Option α)) :
    setDist d X Y = if h : (X ×ˢ Y).Nonempty then (X ×ˢ Y).inf' h fun p => d p.1 p.2 else 0 := by
  rw [setDist]

/-- **Substitution cost of RAG letters.** Let $d$ be a function with natural-number values on pairs
of letters and indels. For finite sets $X, Y$ of letters and indels, the cost of aligning $X$ with
$Y$ is the set distance $d_P(X, Y) = \min\{d(x, y) : x \in X, y \in Y\}$ ($0$ when $X$ or $Y$ is
empty).

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (section "Sets of Sequences,
Edition Distance, and Medians", after Observation 2)][varon2012tree], for nonempty sets. -/
def ragSubCost (X Y : Finset (Option α)) : ℤ := setDist d X Y

-- `ragSubCost`, unfolded.
theorem ragSubCost_def (X Y : Finset (Option α)) : ragSubCost d X Y = setDist d X Y := by
  rw [ragSubCost]

/-- **Indel cost of a RAG letter.** Let $d$ be a function with natural-number values on pairs of
letters and indels. For a finite set $X$ of letters and indels, the cost of aligning $X$ with a gap
is the set distance $d_P(X, \{\mathrm{indel}\}) = \min\{d(x, \mathrm{indel}) : x \in X\}$ ($0$ when
$X$ is empty).

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (section "Sets of Sequences,
Edition Distance, and Medians", after Observation 2)][varon2012tree], for nonempty sets. -/
def ragIndelCost (X : Finset (Option α)) : ℤ := setDist d X {none}

-- `ragIndelCost`, unfolded.
theorem ragIndelCost_def (X : Finset (Option α)) : ragIndelCost d X = setDist d X {none} := by
  rw [ragIndelCost]

/-- **Edit distance of RAGs.** Let $d$ be a function with natural-number values on pairs of letters
and indels, with set distance $d_P(X, Y) = \min\{d(x, y) : x \in X, y \in Y\}$ ($0$ when $X$ or $Y$
is empty). The RAG edit distance $e_P(A, B)$ of two RAGs is the Needleman–Wunsch recursion of the
edit distance of sequences with $d$ replaced by $d_P$: the substitution cost of sets $X, Y$ is
$d_P(X, Y)$ and the indel cost of $X$ is $d_P(X, \{\mathrm{indel}\})$.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (section "Sets of Sequences,
Edition Distance, and Medians", after Observation 2)][varon2012tree], for RAGs of nonempty sets. -/
def ragDist (A B : List (Finset (Option α))) : ℤ :=
  nwCost (ragSubCost d) (ragIndelCost d) A B

-- `ragDist`, unfolded.
theorem ragDist_def (A B : List (Finset (Option α))) :
    ragDist d A B = nwCost (ragSubCost d) (ragIndelCost d) A B := by
  rw [ragDist]

/-- **Median of two sets.** Let $d$ be a function with natural-number values on pairs of letters and
indels, with set distance $d_P(X, Y) = \min\{d(x, y) : x \in X, y \in Y\}$ ($0$ when $X$ or $Y$ is
empty). For finite sets $X, Y$ of letters and indels, $m(X, Y)$ is the set of the elements of $X$
and of $Y$ that realize $d_P(X, Y)$: the $x \in X$ with $d(x, y) = d_P(X, Y)$ for some $y \in Y$,
and the $y \in Y$ with $d(x, y) = d_P(X, Y)$ for some $x \in X$.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (section "The DO
Algorithm")][varon2012tree], for nonempty sets. -/
def medianSet [DecidableEq α] (X Y : Finset (Option α)) : Finset (Option α) :=
  X.filter (fun x => ∃ y ∈ Y, d x y = setDist d X Y) ∪
    Y.filter (fun y => ∃ x ∈ X, d x y = setDist d X Y)

-- Membership in `medianSet`.
theorem mem_medianSet_iff [DecidableEq α] (X Y : Finset (Option α)) (o : Option α) :
    o ∈ medianSet d X Y ↔
      (o ∈ X ∧ ∃ y ∈ Y, d o y = setDist d X Y) ∨ (o ∈ Y ∧ ∃ x ∈ X, d x o = setDist d X Y) := by
  simp only [medianSet, Finset.mem_union, Finset.mem_filter]

/-- **Median RAG.** Let $d$ be a function with natural-number values on pairs of letters and indels,
and $m(X, Y)$ the median of two sets for $d$ (the elements of $X$ and of $Y$ that realize the set
distance). For aligned RAGs $A, B$ of equal length $n$, the median RAG is
$m_P(A, B) = \langle m(A_1, B_1), \dots, m(A_n, B_n) \rangle$; for RAGs of different lengths, the
longer one is cut to the length of the shorter.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (section "The DO
Algorithm")][varon2012tree], for aligned RAGs of equal length. -/
def medianRAG [DecidableEq α] (A B : List (Finset (Option α))) : List (Finset (Option α)) :=
  List.zipWith (medianSet d) A B

-- `medianRAG`, unfolded.
theorem medianRAG_def [DecidableEq α] (A B : List (Finset (Option α))) :
    medianRAG d A B = List.zipWith (medianSet d) A B := by
  rw [medianRAG]

/-- **Aligned RAGs of an alignment.** An alignment of two RAGs, a list of columns pairing sets
or a set with a gap, gives two aligned RAGs of equal length: its two rows, with every gap written
as the set $\{\mathrm{indel}\}$.

Source: derived here. -/
def alignedRows (A : Alignment (Finset (Option α))) :
    List (Finset (Option α)) × List (Finset (Option α)) :=
  (A.map fun p => p.1.getD {none}, A.map fun p => p.2.getD {none})

-- `alignedRows`, unfolded.
theorem alignedRows_def (A : Alignment (Finset (Option α))) :
    alignedRows A = (A.map fun p => p.1.getD {none}, A.map fun p => p.2.getD {none}) := by
  rw [alignedRows]

/-! ### Counting the sequences in a RAG -/

/-- The finite set of the sequences contained in a RAG. -/
private def containedSeqs [DecidableEq α] : List (Finset (Option α)) → Finset (List α)
  | [] => {[]}
  | X :: A => X.biUnion fun o => (containedSeqs A).image fun ys => o.toList ++ ys

private theorem reduceOption_cons (o : Option α) (cs : List (Option α)) :
    (o :: cs).reduceOption = o.toList ++ cs.reduceOption := by
  rcases o with _ | a
  · rw [List.reduceOption_cons_of_none]; rfl
  · rw [List.reduceOption_cons_of_some]; rfl

private theorem mem_containedSeqs [DecidableEq α] :
    ∀ (A : List (Finset (Option α))) (xs : List α), xs ∈ containedSeqs A ↔ Contains A xs
  | [], xs => by
    simp only [containedSeqs, Finset.mem_singleton, Contains, List.forall₂_nil_right_iff]
    constructor
    · rintro rfl
      exact ⟨[], rfl, rfl⟩
    · rintro ⟨cs, rfl, rfl⟩
      rfl
  | X :: A, xs => by
    simp only [containedSeqs, Finset.mem_biUnion, Finset.mem_image, mem_containedSeqs A]
    constructor
    · rintro ⟨o, ho, ys, ⟨cs, hcs, rfl⟩, rfl⟩
      exact ⟨o :: cs, List.Forall₂.cons ho hcs, reduceOption_cons o cs⟩
    · rintro ⟨cs, hcs, rfl⟩
      obtain ⟨o, cs', ho, hcs', rfl⟩ := List.forall₂_cons_right_iff.mp hcs
      exact ⟨o, ho, cs'.reduceOption, ⟨cs', hcs', rfl⟩, (reduceOption_cons o cs').symm⟩

private theorem card_containedSeqs_le [DecidableEq α] :
    ∀ A : List (Finset (Option α)), (containedSeqs A).card ≤ (A.map Finset.card).prod
  | [] => by simp [containedSeqs]
  | X :: A => by
    simp only [containedSeqs, List.map_cons, List.prod_cons]
    calc (X.biUnion fun o => (containedSeqs A).image fun ys => o.toList ++ ys).card
        ≤ ∑ o ∈ X, ((containedSeqs A).image fun ys => o.toList ++ ys).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _o ∈ X, (containedSeqs A).card := Finset.sum_le_sum fun o _ => Finset.card_image_le
      _ = X.card * (containedSeqs A).card := by rw [Finset.sum_const]; simp
      _ ≤ X.card * (A.map Finset.card).prod := Nat.mul_le_mul_left _ (card_containedSeqs_le A)

/-- **Number of sequences in a RAG.** A RAG $A$ contains at most $\prod_{X \in A} |X|$ sequences,
the number of ways to choose one element from each of its sets; in particular it contains finitely
many.

Source: the ATLAS roadmap page *Feasibility of direct optimization tree costs*; [A. Varón and W. C.
Wheeler, *The tree alignment problem* (Observation 1)][varon2012tree] counts $\prod_{X \in A} |X|$
sequences in a RAG $A$. -/
theorem encard_contains_le (A : List (Finset (Option α))) :
    {xs | Contains A xs}.encard ≤ ((A.map Finset.card).prod : ℕ∞) := by
  classical
  have h : {xs | Contains A xs} = ↑(containedSeqs A) := by
    ext xs
    simp [mem_containedSeqs]
  rw [h, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast card_containedSeqs_le A

/-! ### Properties of the set distance and of the edit distances -/

section Properties

variable {d}

/-- **The set distance is at most every distance it minimizes.** Let $d$ be a function with
natural-number values on pairs of letters and indels, with set distance $d_P$. If $x \in X$ and
$y \in Y$, then $d_P(X, Y) \le d(x, y)$.

Source: derived here. -/
theorem setDist_le {X Y : Finset (Option α)} {x y : Option α} (hx : x ∈ X) (hy : y ∈ Y) :
    setDist d X Y ≤ d x y := by
  have hp : (x, y) ∈ X ×ˢ Y := Finset.mem_product.mpr ⟨hx, hy⟩
  rw [setDist, dite_eq_left_of_eq_true (eq_true ⟨_, hp⟩)]
  exact Finset.inf'_le (fun p => d p.1 p.2) hp

/-- **The set distance is realized.** Let $d$ be a function with natural-number values on pairs of
letters and indels, with set distance $d_P$. For nonempty finite sets $X, Y$ there are $x \in X$ and
$y \in Y$ with $d_P(X, Y) = d(x, y)$.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Observation 2)][varon2012tree].
-/
theorem exists_setDist_eq {X Y : Finset (Option α)} (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ x ∈ X, ∃ y ∈ Y, setDist d X Y = d x y := by
  have h : (X ×ˢ Y).Nonempty := Finset.nonempty_product.mpr ⟨hX, hY⟩
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_inf' h (fun p => d p.1 p.2)
  exact ⟨p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2, by
    rw [setDist, dite_eq_left_of_eq_true (eq_true h), hpe]⟩

private theorem setDist_comm (hsymm : ∀ x y, d x y = d y x) (X Y : Finset (Option α)) :
    setDist d X Y = setDist d Y X := by
  by_cases h : X.Nonempty ∧ Y.Nonempty
  · obtain ⟨x, hx, y, hy, hxy⟩ := exists_setDist_eq (d := d) h.1 h.2
    obtain ⟨y', hy', x', hx', hyx⟩ := exists_setDist_eq (d := d) h.2 h.1
    have h1 := setDist_le (d := d) hy hx
    have h2 := setDist_le (d := d) hx' hy'
    rw [hsymm] at h1
    rw [hsymm] at h2
    omega
  · have h1 : ¬ (X ×ˢ Y).Nonempty := by rwa [Finset.nonempty_product]
    have h2 : ¬ (Y ×ˢ X).Nonempty := by rwa [Finset.nonempty_product, and_comm]
    rw [setDist, setDist, dite_eq_right_of_eq_false (eq_false h1),
      dite_eq_right_of_eq_false (eq_false h2)]

private theorem setDist_singleton (a b : Option α) : setDist d {a} {b} = d a b := by
  simp [setDist]

private theorem setDist_eq_zero_of_mem (hself : ∀ x, d x x = 0) {X : Finset (Option α)}
    (h : none ∈ X) : setDist d X {none} = 0 :=
  Nat.eq_zero_of_le_zero ((setDist_le h (Finset.mem_singleton_self _)).trans (hself none).le)

private theorem seqDist_nil_cons (b : α) (ys : List α) :
    seqDist d [] (b :: ys) = seqDist d [] ys + d (some b) none := by
  simp only [seqDist, nwCost_nil_left, List.map_cons, List.sum_cons]
  ring

private theorem seqDist_cons_nil (a : α) (xs : List α) :
    seqDist d (a :: xs) [] = seqDist d xs [] + d (some a) none := by
  simp only [seqDist, nwCost_nil_right, List.map_cons, List.sum_cons]
  ring

private theorem seqDist_cons_cons (a b : α) (xs ys : List α) :
    seqDist d (a :: xs) (b :: ys) =
      min (min (seqDist d xs ys + d (some a) (some b)) (seqDist d xs (b :: ys) + d (some a) none))
        (seqDist d (a :: xs) ys + d (some b) none) :=
  nwCost_cons_cons _ _ a b xs ys

private theorem ragDist_nil_cons (Y : Finset (Option α)) (B : List (Finset (Option α))) :
    ragDist d [] (Y :: B) = ragDist d [] B + setDist d Y {none} := by
  simp only [ragDist, nwCost_nil_left, List.map_cons, List.sum_cons, ragIndelCost]
  ring

private theorem ragDist_cons_nil (X : Finset (Option α)) (A : List (Finset (Option α))) :
    ragDist d (X :: A) [] = ragDist d A [] + setDist d X {none} := by
  simp only [ragDist, nwCost_nil_right, List.map_cons, List.sum_cons, ragIndelCost]
  ring

/-- **The edit distance is symmetric.** Let $d$ be a pseudometric with natural-number values on
letters and indels: $d(x, x) = 0$, $d(x, y) = d(y, x)$ and $d(x, z) \le d(x, y) + d(y, z)$. Then its
edit distance of sequences satisfies $e(x, y) = e(y, x)$ for all sequences $x, y$.

Source: derived here. -/
theorem seqDist_comm (d : PseudoMetric (Option α) ℕ) (xs ys : List α) :
    seqDist d xs ys = seqDist d ys xs :=
  nwCost_comm _ _ (fun a b => by simp [d.symm (some a)]) xs ys

/-- **The triangle inequality for the edit distance.** Let $d$ be a pseudometric with natural-number
values on letters and indels: $d(x, x) = 0$, $d(x, y) = d(y, x)$ and
$d(x, z) \le d(x, y) + d(y, z)$. Then its edit distance of sequences satisfies
$e(y, z) \le e(y, x) + e(x, z)$ for all sequences $x, y, z$.

Source: derived here. -/
theorem seqDist_triangle (d : PseudoMetric (Option α) ℕ) (xs ys zs : List α) :
    seqDist d ys zs ≤ seqDist d ys xs + seqDist d xs zs :=
  nwCost_triangle _ _ (fun _ _ => by positivity) (fun _ => by positivity)
    (fun a b => by simp [d.symm (some a)])
    (fun a b c' => by exact_mod_cast d.triangle (some a) (some b) (some c'))
    (fun a b => by exact_mod_cast d.triangle (some a) (some b) none) xs ys zs

/-- A step of an alignment column: prepending choices `a`, `b` raises the edit distance of the
reduced sequences by at most `d a b`. -/
private theorem seqDist_step (d : PseudoMetric (Option α) ℕ) (a b : Option α)
    (cs ds : List (Option α)) :
    seqDist d (a :: cs).reduceOption (b :: ds).reduceOption ≤
      seqDist d cs.reduceOption ds.reduceOption + d a b := by
  rcases a with _ | x <;> rcases b with _ | y
  · simp [List.reduceOption_cons_of_none]
  · rw [List.reduceOption_cons_of_none, List.reduceOption_cons_of_some, d.symm]
    exact nwCost_cons_right_le _ _ y _ _
  · rw [List.reduceOption_cons_of_some, List.reduceOption_cons_of_none]
    exact nwCost_cons_left_le _ _ x _ _
  · rw [List.reduceOption_cons_of_some, List.reduceOption_cons_of_some]
    exact nwCost_cons_cons_le _ _ x y _ _

private theorem ragDist_le_seqDist_aux (d : PseudoMetric (Option α) ℕ) :
    ∀ {cA : List (Option α)} {A : List (Finset (Option α))},
      List.Forall₂ (fun o X => o ∈ X) cA A →
      ∀ {cB : List (Option α)} {B : List (Finset (Option α))},
        List.Forall₂ (fun o X => o ∈ X) cB B →
        ragDist d A B ≤ seqDist d cA.reduceOption cB.reduceOption := by
  intro cA A hA
  induction hA with
  | nil =>
    intro cB B hB
    induction hB with
    | nil => simp [ragDist, seqDist, nwCost_nil_left]
    | @cons o Y cB B ho hB ih =>
      rw [ragDist_nil_cons]
      rcases o with _ | v
      · rw [List.reduceOption_cons_of_none, setDist_eq_zero_of_mem d.refl ho]
        simpa using ih
      · rw [List.reduceOption_cons_of_some, List.reduceOption_nil, seqDist_nil_cons]
        have := setDist_le (d := d) ho (Finset.mem_singleton_self none)
        rw [List.reduceOption_nil] at ih
        omega
  | @cons o X cA A ho hA ihA =>
    intro cB B hB
    induction hB with
    | nil =>
      rw [ragDist_cons_nil]
      rcases o with _ | u
      · rw [List.reduceOption_cons_of_none, setDist_eq_zero_of_mem d.refl ho]
        simpa using ihA List.Forall₂.nil
      · rw [List.reduceOption_cons_of_some, List.reduceOption_nil, seqDist_cons_nil]
        have := setDist_le (d := d) ho (Finset.mem_singleton_self none)
        have := ihA List.Forall₂.nil
        rw [List.reduceOption_nil] at this
        omega
    | @cons o' Y cB B ho' hB ihB =>
      rcases o with _ | u
      · rw [List.reduceOption_cons_of_none]
        have h1 := nwCost_cons_left_le (ragSubCost d) (ragIndelCost d) X A (Y :: B)
        have h2 := ihA (List.Forall₂.cons ho' hB)
        have h3 := setDist_eq_zero_of_mem d.refl ho
        simp only [ragDist, ragIndelCost] at h1 h2 ⊢
        rw [h3] at h1
        push_cast at h1
        omega
      · rcases o' with _ | v
        · rw [List.reduceOption_cons_of_none]
          have h1 := nwCost_cons_right_le (ragSubCost d) (ragIndelCost d) Y (X :: A) B
          have h3 := setDist_eq_zero_of_mem d.refl ho'
          simp only [ragDist, ragIndelCost] at h1 ihB ⊢
          rw [h3] at h1
          push_cast at h1
          omega
        · rw [List.reduceOption_cons_of_some, List.reduceOption_cons_of_some, seqDist_cons_cons]
          have h1 := nwCost_cons_cons_le (ragSubCost d) (ragIndelCost d) X Y A B
          have h2 := nwCost_cons_left_le (ragSubCost d) (ragIndelCost d) X A (Y :: B)
          have h3 := nwCost_cons_right_le (ragSubCost d) (ragIndelCost d) Y (X :: A) B
          have e1 := ihA hB
          have e2 := ihA (List.Forall₂.cons ho' hB)
          rw [List.reduceOption_cons_of_some] at e2
          have s1 := setDist_le (d := d) ho ho'
          have s2 := setDist_le (d := d) ho (Finset.mem_singleton_self none)
          have s3 := setDist_le (d := d) ho' (Finset.mem_singleton_self none)
          simp only [ragDist, ragSubCost, ragIndelCost] at h1 h2 h3 e1 e2 ihB ⊢
          rw [List.reduceOption_cons_of_some] at ihB
          refine le_min (le_min ?_ ?_) ?_ <;> omega

/-- **Sequences in RAGs are no closer than the RAGs.** Let $d$ be a pseudometric with natural-number
values on letters and indels: $d(x, x) = 0$, $d(x, y) = d(y, x)$ and
$d(x, z) \le d(x, y) + d(y, z)$. Let $e$ and $e_P$ be its edit distances of sequences and of RAGs.
If the RAGs $A$ and $B$ contain the sequences $x$ and $y$, then $e_P(A, B) \le e(x, y)$.

Source: derived here. -/
theorem ragDist_le_seqDist (d : PseudoMetric (Option α) ℕ) {A B : List (Finset (Option α))}
    {xs ys : List α} (hA : Contains A xs) (hB : Contains B ys) :
    ragDist d A B ≤ seqDist d xs ys := by
  obtain ⟨cA, hcA, rfl⟩ := hA
  obtain ⟨cB, hcB, rfl⟩ := hB
  exact ragDist_le_seqDist_aux d hcA hcB

end Properties

/-! ### The median property -/

section Median

variable {d}

private theorem setDist_rows (d : PseudoMetric (Option α) ℕ) (p : Option (Finset (Option α)) ×
    Option (Finset (Option α))) :
    (setDist d (p.1.getD {none}) (p.2.getD {none}) : ℤ) =
      columnCost (ragSubCost d) (ragIndelCost d) p := by
  rcases p with ⟨_ | X, _ | Y⟩
  · simp [columnCost, setDist_singleton, d.refl]
  · simp [columnCost, ragIndelCost, setDist_comm d.symm]
  · simp [columnCost, ragIndelCost]
  · simp [columnCost, ragSubCost]

private theorem contains_of_rows (f : Option (Finset (Option α)) × Option (Finset (Option α)) →
    Option (Finset (Option α))) :
    ∀ (A : Alignment (Finset (Option α))) (ys : List (Option α)),
      List.Forall₂ (fun o X => o ∈ X) ys (A.map fun p => (f p).getD {none}) →
      Contains (A.filterMap f) ys.reduceOption
  | [], ys, h => by
    obtain rfl : ys = [] := List.forall₂_nil_right_iff.mp h
    exact ⟨[], List.Forall₂.nil, rfl⟩
  | p :: A, ys, h => by
    obtain ⟨y, ys', hy, hys', rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain ⟨cs, hcs, hred⟩ := contains_of_rows f A ys' hys'
    change y ∈ (f p).getD {none} at hy
    rcases hf : f p with _ | X
    · rw [hf] at hy
      obtain rfl : y = none := Finset.mem_singleton.mp hy
      refine ⟨cs, ?_, ?_⟩
      · simpa [List.filterMap_cons, hf] using hcs
      · rw [List.reduceOption_cons_of_none, hred]
    · rw [hf] at hy
      refine ⟨y :: cs, ?_, ?_⟩
      · simpa [List.filterMap_cons, hf] using List.Forall₂.cons (R := fun o X => o ∈ X) hy hcs
      · rcases y with _ | y
        · rw [List.reduceOption_cons_of_none, List.reduceOption_cons_of_none, hred]
        · rw [List.reduceOption_cons_of_some, List.reduceOption_cons_of_some, hred]

private theorem exists_contains_of_nonempty :
    ∀ {C : List (Finset (Option α))}, (∀ X ∈ C, X.Nonempty) → ∃ xs, Contains C xs
  | [], _ => ⟨[], [], List.Forall₂.nil, rfl⟩
  | X :: C, h => by
    obtain ⟨xs, cs, hcs, rfl⟩ :=
      exists_contains_of_nonempty fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    obtain ⟨o, ho⟩ := h X List.mem_cons_self
    exact ⟨_, o :: cs, List.Forall₂.cons ho hcs, rfl⟩

variable [DecidableEq α]

private theorem exists_of_mem_medianSet (d : PseudoMetric (Option α) ℕ) {X Y : Finset (Option α)}
    {o : Option α} (ho : o ∈ medianSet d X Y) :
    ∃ y ∈ X, ∃ z ∈ Y, d o y + d o z = setDist d X Y ∧ d y z = setDist d X Y := by
  rcases Finset.mem_union.mp ho with h | h
  · obtain ⟨hoX, w, hw, hwe⟩ := Finset.mem_filter.mp h
    exact ⟨o, hoX, w, hw, by rw [d.refl, hwe, zero_add], hwe⟩
  · obtain ⟨hoY, u, hu, hue⟩ := Finset.mem_filter.mp h
    exact ⟨u, hu, o, hoY, by rw [d.refl, d.symm, hue, add_zero], hue⟩

/-- **The median of two nonempty sets is nonempty.** For every function $d$ with natural-number
values on pairs of letters and indels, the median $m(X, Y)$ of two nonempty finite sets $X, Y$ is
nonempty.

Source: derived here. -/
theorem medianSet_nonempty {X Y : Finset (Option α)} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (medianSet d X Y).Nonempty := by
  obtain ⟨x, hx, y, hy, h⟩ := exists_setDist_eq (d := d) hX hY
  exact ⟨x, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, y, hy, h.symm⟩)⟩

private theorem medianRAG_alignedRows (A : Alignment (Finset (Option α))) :
    medianRAG d (alignedRows A).1 (alignedRows A).2 =
      A.map fun p => medianSet d (p.1.getD {none}) (p.2.getD {none}) := by
  induction A with
  | nil => rfl
  | cons p A ih => simp [medianRAG, alignedRows]

private theorem median_aux (d : PseudoMetric (Option α) ℕ) :
    ∀ (A : Alignment (Finset (Option α))) (cs : List (Option α)),
      List.Forall₂ (fun o X => o ∈ X) cs
          (A.map fun p => medianSet d (p.1.getD {none}) (p.2.getD {none})) →
      ∃ ys zs : List (Option α),
        List.Forall₂ (fun o X => o ∈ X) ys (A.map fun p => p.1.getD {none}) ∧
        List.Forall₂ (fun o X => o ∈ X) zs (A.map fun p => p.2.getD {none}) ∧
        seqDist d cs.reduceOption ys.reduceOption + seqDist d cs.reduceOption zs.reduceOption ≤
          alignmentCost (ragSubCost d) (ragIndelCost d) A ∧
        seqDist d ys.reduceOption zs.reduceOption ≤ alignmentCost (ragSubCost d) (ragIndelCost d) A
  | [], cs, h => by
    obtain rfl : cs = [] := List.forall₂_nil_right_iff.mp h
    exact ⟨[], [], List.Forall₂.nil, List.Forall₂.nil, by simp [seqDist, nwCost_nil_left,
      alignmentCost], by simp [seqDist, nwCost_nil_left, alignmentCost]⟩
  | p :: A, cs, h => by
    obtain ⟨o, cs', ho, hcs', rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain ⟨ys, zs, hys, hzs, h1, h2⟩ := median_aux d A cs' hcs'
    obtain ⟨y, hy, z, hz, e1, e2⟩ := exists_of_mem_medianSet d ho
    refine ⟨y :: ys, z :: zs, List.Forall₂.cons hy hys, List.Forall₂.cons hz hzs, ?_, ?_⟩
    · have s1 := seqDist_step d o y cs' ys
      have s2 := seqDist_step d o z cs' zs
      have hc := setDist_rows d p
      simp only [alignmentCost, List.map_cons, List.sum_cons] at h1 ⊢
      have : ((d o y : ℕ) : ℤ) + d o z = setDist d (p.1.getD {none}) (p.2.getD {none}) := by
        exact_mod_cast e1
      omega
    · have s := seqDist_step d y z ys zs
      have hc := setDist_rows d p
      simp only [alignmentCost, List.map_cons, List.sum_cons] at h2 ⊢
      have : ((d y z : ℕ) : ℤ) = setDist d (p.1.getD {none}) (p.2.getD {none}) := by
        exact_mod_cast e2
      omega

/-- **The median property.** Let $d$ be a pseudometric with natural-number values on letters and
indels: $d(x, x) = 0$, $d(x, y) = d(y, x)$ and $d(x, z) \le d(x, y) + d(y, z)$. Let $e$ and $e_P$ be
its edit distances of sequences and of RAGs, let $A, B$ be RAGs, and let an optimal alignment of $A$
and $B$ (an alignment of cost $e_P(A, B)$) give the aligned RAGs $U, W$. Then for every sequence $x$
contained in the median RAG $C = m_P(U, W)$ there are sequences $y$ contained in $A$ and $z$
contained in $B$ with
$$e_P(A, B) = e(y, z) = e(x, y) + e(x, z).$$

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Lemma 2)][varon2012tree], which
states it, for a distance with a constant indel cost $d(a, \mathrm{indel}) = b$, for the median
$C = m_P(A, B)$ of two aligned RAGs; the statement here, for the median of the rows of an optimal
alignment and with an indel cost for each letter, is derived here. -/
theorem exists_contains_ragDist_eq (d : PseudoMetric (Option α) ℕ) {A B : List (Finset (Option α))}
    {Al : Alignment (Finset (Option α))} (hAl : IsAlignment Al A B)
    (hopt : alignmentCost (ragSubCost d) (ragIndelCost d) Al = ragDist d A B) {xs : List α}
    (hxs : Contains (medianRAG d (alignedRows Al).1 (alignedRows Al).2) xs) :
    ∃ ys zs : List α, Contains A ys ∧ Contains B zs ∧ ragDist d A B = seqDist d ys zs ∧
      seqDist d ys zs = seqDist d xs ys + seqDist d xs zs := by
  obtain ⟨cs, hcs, rfl⟩ := hxs
  rw [medianRAG_alignedRows] at hcs
  obtain ⟨ys, zs, hys, hzs, h1, h2⟩ := median_aux d Al cs hcs
  have hA : Contains A ys.reduceOption := hAl.2.1 ▸ contains_of_rows Prod.fst Al ys hys
  have hB : Contains B zs.reduceOption := hAl.2.2 ▸ contains_of_rows Prod.snd Al zs hzs
  refine ⟨_, _, hA, hB, ?_⟩
  have hlift := ragDist_le_seqDist d hA hB
  have htri := seqDist_triangle d cs.reduceOption ys.reduceOption zs.reduceOption
  have hcomm := seqDist_comm d ys.reduceOption cs.reduceOption
  constructor <;> omega

private theorem median_nonempty {A B : List (Finset (Option α))}
    {Al : Alignment (Finset (Option α))} (hAl : IsAlignment Al A B) (hA : ∀ X ∈ A, X.Nonempty)
    (hB : ∀ Y ∈ B, Y.Nonempty) :
    ∀ Z ∈ medianRAG d (alignedRows Al).1 (alignedRows Al).2, Z.Nonempty := by
  rw [medianRAG_alignedRows]
  intro Z hZ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hZ
  have h1 : (p.1.getD {none}).Nonempty := by
    rcases h : p.1 with _ | X
    · simp
    · exact hA X (hAl.2.1 ▸ List.mem_filterMap.mpr ⟨p, hp, h⟩)
  have h2 : (p.2.getD {none}).Nonempty := by
    rcases h : p.2 with _ | Y
    · simp
    · exact hB Y (hAl.2.2 ▸ List.mem_filterMap.mpr ⟨p, hp, h⟩)
  exact medianSet_nonempty h1 h2

omit [DecidableEq α] in
/-- **The RAG edit distance is realized by contained sequences.** Let $d$ be a pseudometric with
natural-number values on letters and indels: $d(x, x) = 0$, $d(x, y) = d(y, x)$ and
$d(x, z) \le d(x, y) + d(y, z)$. Let $e$ and $e_P$ be its edit distances of sequences and of RAGs,
and let $A, B$ be RAGs of nonempty sets. Then there are sequences $x$ contained in $A$ and $y$
contained in $B$ with $e_P(A, B) = e(x, y)$.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Lemma 1)][varon2012tree], for a
distance $d$. -/
theorem exists_contains_ragDist_eq_seqDist (d : PseudoMetric (Option α) ℕ)
    {A B : List (Finset (Option α))} (hA : ∀ X ∈ A, X.Nonempty) (hB : ∀ Y ∈ B, Y.Nonempty) :
    ∃ xs ys : List α, Contains A xs ∧ Contains B ys ∧ ragDist d A B = seqDist d xs ys := by
  classical
  obtain ⟨Al, hAl, hscore⟩ := exists_alignmentScore_eq_nwScore
    (fun X Y => ragIndelCost d X + ragIndelCost d Y - ragSubCost d X Y) 0 A B
  obtain ⟨zs, hzs⟩ := exists_contains_of_nonempty (median_nonempty (d := d) hAl hA hB)
  obtain ⟨xs, ys, hxs, hys, h, -⟩ := exists_contains_ragDist_eq d hAl
    (alignmentCost_eq_nwCost _ _ hAl hscore) hzs
  exact ⟨xs, ys, hxs, hys, h⟩

end Median

/-! ### Direct optimization on trees -/

/-- **Agreeing with the leaf sequences.** Let $T$ be a rooted binary tree whose leaves carry
sequences, and address its vertices by their paths from the root, lists of left and right turns
(false for the left child, true for the right one). A labelling $\chi'$, a sequence $\chi'(p)$
for every path $p$, agrees with the leaf sequences when $\chi'(p)$ is the sequence of the leaf
at the end of $p$, for every leaf of $T$.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Definition 1)][varon2012tree]. -/
def Agrees : Dendrogram (List α) → (List Bool → List α) → Prop
  | .leaf s, χ => χ [] = s
  | .node l r, χ => Agrees l (fun p => χ (false :: p)) ∧ Agrees r (fun p => χ (true :: p))

-- `Agrees` on a leaf and on an internal vertex.
@[simp] theorem agrees_leaf (s : List α) (χ : List Bool → List α) :
    Agrees (.leaf s) χ ↔ χ [] = s := by
  simp only [Agrees]

@[simp] theorem agrees_node (l r : Dendrogram (List α)) (χ : List Bool → List α) :
    Agrees (.node l r) χ ↔
      Agrees l (fun p => χ (false :: p)) ∧ Agrees r (fun p => χ (true :: p)) := by
  simp only [Agrees]

/-- **Cost of a labelling.** Let $d$ be a function with natural-number values on pairs of letters
and indels, with edit distance $e$ of sequences. For a rooted binary tree $T$ and a labelling
$\chi'$ of its vertices (a sequence $\chi'(p)$ for every path $p$ from the root), the cost is the
sum over the edges $(u, v)$ of $T$ of $e(\chi'(u), \chi'(v))$.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Theorem 1, right-hand
side)][varon2012tree]. -/
def labellingCost : Dendrogram (List α) → (List Bool → List α) → ℤ
  | .leaf _, _ => 0
  | .node l r, χ =>
    seqDist d (χ []) (χ [false]) + seqDist d (χ []) (χ [true]) +
      labellingCost l (fun p => χ (false :: p)) + labellingCost r (fun p => χ (true :: p))

-- `labellingCost` on a leaf and on an internal vertex.
@[simp] theorem labellingCost_leaf (s : List α) (χ : List Bool → List α) :
    labellingCost d (.leaf s) χ = 0 := by
  simp only [labellingCost]

@[simp] theorem labellingCost_node (l r : Dendrogram (List α)) (χ : List Bool → List α) :
    labellingCost d (.node l r) χ =
      seqDist d (χ []) (χ [false]) + seqDist d (χ []) (χ [true]) +
        labellingCost d l (fun p => χ (false :: p)) +
          labellingCost d r (fun p => χ (true :: p)) := by
  simp only [labellingCost]

/-- **Direct optimization with chosen alignments.** Let $d$ be a function with natural-number values
on pairs of letters and indels, with median RAG $m_P$ and RAG edit distance $e_P$. Given a choice of
an alignment for every pair of RAGs, direct optimization assigns a RAG to every vertex of a rooted
binary tree whose leaves carry sequences, in a post-order pass, and returns it together with a cost:
a leaf with sequence $a_1 \dots a_n$ gets the RAG $\{a_1\} \dots \{a_n\}$ and cost $0$; an internal
vertex whose children got RAGs $A, B$ and costs $c_A, c_B$ gets the median RAG $m_P(U, W)$ of the
aligned RAGs $U, W$ of the chosen alignment of $A$ and $B$, and the cost $c_A + c_B + e_P(A, B)$.
The cost at the root is $\mathrm{DO}(T, \chi)$, where $\chi$ gives the leaf sequences: the sum of
$e_P(S(u), S(w))$ over the internal vertices with children $u, w$, where $S$ is the assigned RAG.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Algorithm DO(T, χ) in the section
"The DO Algorithm")][varon2012tree]. -/
def directOptWith [DecidableEq α]
    (al : List (Finset (Option α)) → List (Finset (Option α)) → Alignment (Finset (Option α))) :
    Dendrogram (List α) → List (Finset (Option α)) × ℤ
  | .leaf s => (s.map fun a => {some a}, 0)
  | .node l r =>
    let A := (directOptWith al l).1
    let B := (directOptWith al r).1
    let rows := alignedRows (al A B)
    (medianRAG d rows.1 rows.2, (directOptWith al l).2 + (directOptWith al r).2 + ragDist d A B)

-- `directOptWith` on a leaf and on an internal vertex.
@[simp] theorem directOptWith_leaf [DecidableEq α]
    (al : List (Finset (Option α)) → List (Finset (Option α)) → Alignment (Finset (Option α)))
    (s : List α) : directOptWith d al (.leaf s) = (s.map fun a => {some a}, 0) := by
  simp only [directOptWith]

theorem directOptWith_node [DecidableEq α]
    (al : List (Finset (Option α)) → List (Finset (Option α)) → Alignment (Finset (Option α)))
    (l r : Dendrogram (List α)) :
    directOptWith d al (.node l r) =
      (medianRAG d (alignedRows (al (directOptWith d al l).1 (directOptWith d al r).1)).1
          (alignedRows (al (directOptWith d al l).1 (directOptWith d al r).1)).2,
        (directOptWith d al l).2 + (directOptWith d al r).2 +
          ragDist d (directOptWith d al l).1 (directOptWith d al r).1) := by
  simp only [directOptWith]

/-- **Direct optimization.** Let $d$ be a function with natural-number values on pairs of letters
and indels, with set distance $d_P$ and RAG edit distance $e_P$. Direct optimization on a rooted
binary tree whose leaves carry sequences, with, as the alignment of every pair of RAGs $A, B$,
Hirschberg's alignment for the substitution score
$d_P(X, \{\mathrm{indel}\}) + d_P(Y, \{\mathrm{indel}\}) - d_P(X, Y)$ and the gap score $0$: an
alignment of least cost $e_P(A, B)$.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Algorithm DO(T, χ) in the section
"The DO Algorithm")][varon2012tree]. -/
def directOpt [DecidableEq α] : Dendrogram (List α) → List (Finset (Option α)) × ℤ :=
  directOptWith d
    (hirschberg (fun X Y => ragIndelCost d X + ragIndelCost d Y - ragSubCost d X Y) 0)

-- `directOpt`, unfolded.
theorem directOpt_def [DecidableEq α] :
    directOpt d =
      directOptWith d
        (hirschberg (fun X Y => ragIndelCost d X + ragIndelCost d Y - ragSubCost d X Y) 0) := by
  rw [directOpt]

section Feasibility

variable {d}

private theorem reduceOption_of_forall₂_singleton :
    ∀ (s : List α) (cs : List (Option α)),
      List.Forall₂ (fun o X => o ∈ X) cs (s.map fun a => ({some a} : Finset (Option α))) →
      cs.reduceOption = s
  | [], cs, h => by
    simp only [List.map_nil, List.forall₂_nil_right_iff] at h
    subst h
    rfl
  | a :: s, cs, h => by
    simp only [List.map_cons, List.forall₂_cons_right_iff] at h
    obtain ⟨o, cs', ho, hcs', rfl⟩ := h
    obtain rfl : o = some a := Finset.mem_singleton.mp ho
    rw [List.reduceOption_cons_of_some, reduceOption_of_forall₂_singleton s cs' hcs']

/-- The labelling with `xs` at the root and the labellings `χl`, `χr` on the two subtrees. -/
private def joinLabelling (xs : List α) (χl χr : List Bool → List α) : List Bool → List α
  | [] => xs
  | false :: p => χl p
  | true :: p => χr p

variable [DecidableEq α]
  {al : List (Finset (Option α)) → List (Finset (Option α)) → Alignment (Finset (Option α))}

private theorem directOptWith_spec (d : PseudoMetric (Option α) ℕ)
    (hal : ∀ A B, IsAlignment (al A B) A B ∧
      alignmentCost (ragSubCost d) (ragIndelCost d) (al A B) = ragDist d A B) :
    ∀ T : Dendrogram (List α), (∀ X ∈ (directOptWith d al T).1, X.Nonempty) ∧
      ∀ xs, Contains (directOptWith d al T).1 xs →
        ∃ χ : List Bool → List α, Agrees T χ ∧ χ [] = xs ∧
          labellingCost d T χ = (directOptWith d al T).2
  | .leaf s => by
    refine ⟨by simp [directOptWith], fun xs hxs => ?_⟩
    obtain ⟨cs, hcs, rfl⟩ := hxs
    exact ⟨fun _ => s, rfl, (reduceOption_of_forall₂_singleton s cs hcs).symm, rfl⟩
  | .node l r => by
    obtain ⟨hl, hl'⟩ := directOptWith_spec d hal l
    obtain ⟨hr, hr'⟩ := directOptWith_spec d hal r
    obtain ⟨hAl, hopt⟩ := hal (directOptWith d al l).1 (directOptWith d al r).1
    refine ⟨median_nonempty hAl hl hr, fun xs hxs => ?_⟩
    obtain ⟨ys, zs, hys, hzs, h1, h2⟩ := exists_contains_ragDist_eq d hAl hopt hxs
    obtain ⟨χl, hχl, hχl1, hχl2⟩ := hl' ys hys
    obtain ⟨χr, hχr, hχr1, hχr2⟩ := hr' zs hzs
    refine ⟨joinLabelling xs χl χr, ⟨hχl, hχr⟩, rfl, ?_⟩
    simp only [labellingCost, joinLabelling, hχl1, hχr1, hχl2, hχr2, directOptWith]
    omega

/-- **Direct optimization costs are feasible.** Let $d$ be a pseudometric with natural-number values
on letters and indels: $d(x, x) = 0$, $d(x, y) = d(y, x)$ and $d(x, z) \le d(x, y) + d(y, z)$. Let
$e$ and $e_P$ be its edit distances of sequences and of RAGs, let $T$ be a rooted binary tree with
edge set $E$ whose leaves carry the sequences $\chi$, and run direct optimization with an optimal
alignment (one of cost $e_P(A, B)$) of every pair of RAGs $A, B$. Then some labelling $\chi'$ of the
vertices of $T$ that agrees with $\chi$ at the leaves has total cost
$$\mathrm{DO}(T, \chi) = \sum_{(u, v) \in E} e(\chi'(u), \chi'(v)).$$

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Theorem 1)][varon2012tree], which
states it for a distance with a constant indel cost $d(a, \mathrm{indel}) = b$; the statement with
an indel cost for each letter is derived here. -/
theorem exists_agrees_labellingCost_eq_directOptWith (d : PseudoMetric (Option α) ℕ)
    (hal : ∀ A B, IsAlignment (al A B) A B ∧
      alignmentCost (ragSubCost d) (ragIndelCost d) (al A B) = ragDist d A B)
    (T : Dendrogram (List α)) :
    ∃ χ : List Bool → List α, Agrees T χ ∧ labellingCost d T χ = (directOptWith d al T).2 := by
  obtain ⟨hne, h⟩ := directOptWith_spec d hal T
  obtain ⟨xs, hxs⟩ := exists_contains_of_nonempty hne
  obtain ⟨χ, hχ, -, hc⟩ := h xs hxs
  exact ⟨χ, hχ, hc⟩

/-- **Direct optimization costs are feasible, with Hirschberg's alignments.** Let $d$ be a
pseudometric with natural-number values on letters and indels: $d(x, x) = 0$, $d(x, y) = d(y, x)$
and $d(x, z) \le d(x, y) + d(y, z)$. Let $e$ be its edit distance of sequences, and let $T$ be a
rooted binary tree with edge set $E$ whose leaves carry the sequences $\chi$. Then some labelling
$\chi'$ of the vertices of $T$ that agrees with $\chi$ at the leaves has total cost
$\mathrm{DO}(T, \chi) = \sum_{(u, v) \in E} e(\chi'(u), \chi'(v))$, where direct optimization aligns
every pair of RAGs by Hirschberg's alignment for the RAG edit distance.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Theorem 1)][varon2012tree], which
states it for a distance with a constant indel cost $d(a, \mathrm{indel}) = b$; the statement with
an indel cost for each letter is derived here. -/
theorem exists_agrees_labellingCost_eq_directOpt (d : PseudoMetric (Option α) ℕ)
    (T : Dendrogram (List α)) :
    ∃ χ : List Bool → List α, Agrees T χ ∧ labellingCost d T χ = (directOpt d T).2 :=
  exists_agrees_labellingCost_eq_directOptWith d
    (fun A B => ⟨isAlignment_hirschberg _ _ A B, alignmentCost_eq_nwCost _ _
      (isAlignment_hirschberg _ _ A B) (alignmentScore_hirschberg _ _ A B)⟩) T

/-- **Direct optimization bounds the optimal tree alignment cost.** Let $d$ be a pseudometric with
natural-number values on letters and indels: $d(x, x) = 0$, $d(x, y) = d(y, x)$ and
$d(x, z) \le d(x, y) + d(y, z)$. Let $T$ be a rooted binary tree whose leaves carry the sequences
$\chi$, and run direct optimization with an optimal alignment of every pair of RAGs. Every integer
that is at most the cost of every labelling of $T$ agreeing with $\chi$ at the leaves is at most
$\mathrm{DO}(T, \chi)$; that is, the optimal tree alignment cost is at most $\mathrm{DO}(T, \chi)$.

Source: [A. Varón and W. C. Wheeler, *The tree alignment problem* (Algorithm DO(T, χ), "Result"
line)][varon2012tree], which states it for a distance with a constant indel cost
$d(a, \mathrm{indel}) = b$; the statement with an indel cost for each letter is derived here. -/
theorem le_directOptWith (d : PseudoMetric (Option α) ℕ)
    (hal : ∀ A B, IsAlignment (al A B) A B ∧
      alignmentCost (ragSubCost d) (ragIndelCost d) (al A B) = ragDist d A B)
    (T : Dendrogram (List α)) {c : ℤ}
    (hc : ∀ χ : List Bool → List α, Agrees T χ → c ≤ labellingCost d T χ) :
    c ≤ (directOptWith d al T).2 := by
  obtain ⟨χ, hχ, hcost⟩ := exists_agrees_labellingCost_eq_directOptWith d hal T
  exact hcost ▸ hc χ hχ

end Feasibility

end Cslib.Bioinformatics.Phylogenetics.DirectOptimization
