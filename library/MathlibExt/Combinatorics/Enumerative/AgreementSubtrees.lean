/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import MathlibExt.Combinatorics.Enumerative.HortonPruning
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Restrictions, agreement subtrees, relabellings and blobs of rooted binary trees

A rooted binary tree with leaves labelled bijectively by a finite set `X` is a class
`RootedBinaryTree X` of planar drawings modulo exchanging the two children of internal
vertices. This module defines, for such trees:

* `RootedBinaryTree.restrict`: the restriction `T|Y` to a set `Y` of labels, which keeps the
  leaves labelled in `Y` and the vertices above them and suppresses the vertices left with one
  child (`PlaneTree.restrict` on drawings), recorded up to isomorphism;
* `RootedBinaryTree.mast`: the size of a maximum agreement subtree of two trees on `X`, the
  largest `|Y|` with `Y ⊆ X` such that `T₁|Y` and `T₂|Y` are isomorphic;
* the relabelling action of the permutations of a finite type `α` on the trees on
  `Finset.univ`, `RootedBinaryTree.shape` (the unlabelled shape), the finiteness of
  `RootedBinaryTree X`, and `RootedBinaryTree.IsExchangeable` (distributions invariant under
  relabelling);
* `RootedBinaryTree.clades` (the cherry blobs), `RootedBinaryTree.IsBlob` and
  `RootedBinaryTree.IsBlobification` (`k`-blobifications).

## Main results

* `RootedBinaryTree.isBlobification_eq_empty`: for `k = 1`, or `k` larger than the number of
  leaves, every `k`-blobification is empty, while `n / (4k) > 0`.
* `div_ceil_sqrt_mem_Icc` and `one_sub_exp_neg_one_mul_div_ceil_sqrt_mem_Icc`: for `n ≥ 1`,
  `√n / 2 ≤ n / ⌈√n⌉ ≤ √n` and `(1 - e⁻¹) √n / 8 ≤ (1 - e⁻¹) n / (4 ⌈√n⌉) ≤ (1 - e⁻¹) √n / 4`.
* `one_sub_exp_neg_one_mul_div_ceil_sqrt_of_isSquare`: for a perfect square `n` (with `x / 0 = 0`
  at `n = 0`), `(1 - e⁻¹) n / (4 ⌈√n⌉) = (1 - e⁻¹) √n / 4`.

## Implementation notes

The restriction of a drawing is computed with `Option.merge`: a vertex both of whose subtrees
keep a leaf stays, a vertex with only one such subtree is replaced by that subtree, and a
subtree without such leaves disappears. The restriction of a tree is recorded as a class in the
quotient of all drawings by exchanges of children. The `smul` of the relabelling action is
adapted from `RootedBinaryTree.relabel` of `MathlibExt.Combinatorics.Enumerative.CollessIndex`: it
relabels drawings with `PlaneTree.relabel`, and a permutation keeps the label set `Finset.univ`.

## References

* [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree for
  a given tree shape*][misra2018mast]
-/

public section

namespace MathlibExt.Biology.Phylogenetics.TreeCount

universe u

variable {α : Type u}

namespace PlaneTree

/-- Joining two optional drawings at a new root, as `restrict` does, respects exchanges of
children inside them. -/
private theorem map_mk_merge_node {A A' B B' : Option (PlaneTree α)}
    (hA : A.map (Quot.mk Swap) = A'.map (Quot.mk Swap))
    (hB : B.map (Quot.mk Swap) = B'.map (Quot.mk Swap)) :
    (Option.merge node A B).map (Quot.mk Swap) =
      (Option.merge node A' B').map (Quot.mk Swap) := by
  rcases A with _ | a <;> rcases A' with _ | a' <;> rcases B with _ | b <;>
    rcases B' with _ | b' <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Option.merge] at hA hB ⊢
  all_goals first
    | assumption
    | exact Quot.eqvGen_sound (eqvGen_swap_node (Quot.eqvGen_exact hA) (Quot.eqvGen_exact hB))

section DecidableEq

variable [DecidableEq α]

/-- **Restriction of a planar drawing.** For a planar rooted binary tree $t$ with leaves
labelled by elements of $\alpha$ and a finite set $Y$ of labels, the restriction $t|_Y$ keeps
the leaves whose labels are in $Y$ and the vertices above them, then suppresses every vertex left
with a single child, keeping the left-to-right order of the remaining children. When no leaf of
$t$ has its label in $Y$, the result is empty.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (§1)][misra2018mast], where it is defined for trees. -/
def restrict (Y : Finset α) : PlaneTree α → Option (PlaneTree α)
  | leaf a => if a ∈ Y then some (leaf a) else none
  | node l r => Option.merge node (l.restrict Y) (r.restrict Y)

/-- Restricting two drawings that differ by an exchange of children gives drawings that differ
by exchanges of children. -/
private theorem Swap.restrict_map_mk {s t : PlaneTree α} (h : Swap s t) (Y : Finset α) :
    (s.restrict Y).map (Quot.mk Swap) = (t.restrict Y).map (Quot.mk Swap) := by
  induction h with
  | root l r =>
    simp only [restrict]
    rcases l.restrict Y with _ | a <;> rcases r.restrict Y with _ | b <;>
      simp only [Option.merge, Option.map_none, Option.map_some]
    exact congrArg some (Quot.sound (.root a b))
  | left r _ ih => exact map_mk_merge_node ih rfl
  | right l _ ih => exact map_mk_merge_node rfl ih

/-- **Clades of a planar drawing.** For a planar rooted binary tree $t$ with leaves labelled by
elements of $\alpha$, the clades of $t$ form the finite set of the sets of labels of the leaves
below the vertices of $t$; a leaf gives the one-element set of its label.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (§2)][misra2018mast], where they are defined for trees. -/
def clades : PlaneTree α → Finset (Finset α)
  | leaf a => {{a}}
  | node l r => insert (node l r).leaves.toFinset (l.clades ∪ r.clades)

/-- Exchanging two children does not change the clades. -/
private theorem Swap.clades_eq {s t : PlaneTree α} (h : Swap s t) : s.clades = t.clades := by
  induction h with
  | root => rw [clades, clades, leaves, leaves, add_comm, Finset.union_comm]
  | left _ h ih | right _ h ih => rw [clades, clades, leaves, leaves, swap_leaves h, ih]

/-- Every clade of a drawing consists of labels of its leaves. -/
private theorem subset_leaves_of_mem_clades {t : PlaneTree α} {C : Finset α}
    (h : C ∈ t.clades) : C ⊆ t.leaves.toFinset := by
  induction t with
  | leaf a =>
    rw [clades, Finset.mem_singleton] at h
    simp [h, leaves]
  | node l r hl hr =>
    rw [clades, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact subset_rfl
    · exact (hl h).trans (by simp [leaves, Multiset.toFinset_add])
    · exact (hr h).trans (by simp [leaves, Multiset.toFinset_add])

end DecidableEq

/-- Relabelling a drawing along the identity leaves it unchanged. -/
private theorem relabel_id' (t : PlaneTree α) : t.relabel id = t := by
  induction t with
  | leaf a => rfl
  | node l r hl hr => simp only [relabel, hl, hr]

/-- Relabelling along a composite is relabelling twice. -/
private theorem relabel_comp' (f g : α → α) (t : PlaneTree α) :
    t.relabel (f ∘ g) = (t.relabel g).relabel f := by
  induction t with
  | leaf a => rfl
  | node l r hl hr => simp only [relabel, hl, hr]

end PlaneTree

namespace RootedBinaryTree

variable {X : Finset α}

section DecidableEq

variable [DecidableEq α]

/-- **Restriction of a rooted binary tree.** For a rooted binary tree $T$ with leaves labelled
bijectively by a finite set $X$ and a finite set $Y$ of labels, the restriction $T|_Y$ keeps the
leaves whose labels are in $Y$ and the vertices above them, then suppresses every vertex left
with a single child. It is recorded as a leaf-labelled rooted binary tree up to isomorphism, that
is, by one of its planar drawings up to exchanging the two children of internal vertices. When
$Y$ contains no element of $X$, the result is empty.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (§1)][misra2018mast]. -/
def restrict (T : RootedBinaryTree X) (Y : Finset α) : Option (Quot (PlaneTree.Swap (α := α))) :=
  lift (fun t => (t.restrict Y).map (Quot.mk _)) (fun h => by exact h.restrict_map_mk Y) T

open Classical in
/-- **Size of a maximum agreement subtree.** For rooted binary trees $T_1$ and $T_2$ with leaves
labelled bijectively by the same finite set $X$, $\mathrm{mast}(T_1, T_2)$ is the largest size
$|Y|$ of a set $Y \subseteq X$ of labels such that the restrictions $T_1|_Y$ and $T_2|_Y$ are
isomorphic as leaf-labelled trees; each restriction keeps the leaves labelled in $Y$ and the
vertices above them, then suppresses every vertex left with a single child.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (§1)][misra2018mast]. -/
noncomputable def mast (T₁ T₂ : RootedBinaryTree X) : ℕ :=
  (X.powerset.filter fun Y => T₁.restrict Y = T₂.restrict Y).sup Finset.card

/-- **Clades of a rooted binary tree.** For a rooted binary tree $T$ with leaves labelled
bijectively by a finite set $X$, the clades of $T$, also called its cherry blobs, are the sets of
labels of the leaves below the vertices of $T$; a leaf gives the one-element set of its label.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (§2)][misra2018mast]. -/
def clades (T : RootedBinaryTree X) : Finset (Finset α) :=
  lift PlaneTree.clades (fun h => by exact h.clades_eq) T

/-- **Blobs of a rooted binary tree.** For a rooted binary tree $T$ with leaves labelled
bijectively by a finite set $X$, a blob of $T$ is a set $B$ of labels that is either a clade of
$T$, the set of labels of the leaves below a vertex (a cherry blob), or a nonempty difference
$C_1 \setminus C_2$ of two clades $C_1$ and $C_2$ of $T$ (an edge blob).

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (§2)][misra2018mast]. -/
def IsBlob (T : RootedBinaryTree X) (B : Finset α) : Prop :=
  B ∈ T.clades ∨ ∃ C₁ ∈ T.clades, ∃ C₂ ∈ T.clades, B = C₁ \ C₂ ∧ B.Nonempty

/-- **Blobifications of a rooted binary tree.** Consider a rooted binary tree $T$ whose leaves
are labelled bijectively by a finite set $X$, and an integer $k$. A finite family $\mathcal B$ of
pairwise disjoint blobs of $T$ (clades of $T$, that is, the sets of labels of the leaves below the
vertices of $T$, or nonempty differences $C_1 \setminus C_2$ of two clades), each with at least
$k$ and at most $2k - 2$ elements, is called a $k$-blobification of $T$.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (Definition 2.1)][misra2018mast]. -/
def IsBlobification (T : RootedBinaryTree X) (k : ℤ) (ℬ : Finset (Finset α)) : Prop :=
  (∀ B ∈ ℬ, T.IsBlob B ∧ k ≤ B.card ∧ (B.card : ℤ) ≤ 2 * k - 2) ∧
    ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ → Disjoint B₁ B₂

/-- Every clade of a tree on `X` is a subset of `X`. -/
private theorem subset_of_mem_clades (T : RootedBinaryTree X) {C : Finset α}
    (h : C ∈ T.clades) : C ⊆ X := by
  induction T using Quotient.inductionOn with
  | _ s =>
    have hX : s.1.leaves.toFinset = X := by rw [s.2]; exact X.val_toFinset
    exact hX ▸ PlaneTree.subset_leaves_of_mem_clades h

/-- Every blob of a tree on `X` is a subset of `X`. -/
private theorem IsBlob.subset {T : RootedBinaryTree X} {B : Finset α} (h : T.IsBlob B) :
    B ⊆ X := by
  rcases h with h | ⟨C₁, h₁, C₂, -, rfl, -⟩
  · exact T.subset_of_mem_clades h
  · exact Finset.sdiff_subset.trans (T.subset_of_mem_clades h₁)

/-- **Blobifications with parameter one or above the number of leaves are empty.** Consider a
rooted binary tree $T$ whose leaves are labelled bijectively by a finite set $X$ with $n$
elements, and an integer $k$ with $k = 1$ or $k > n$. Then every $k$-blobification of $T$, that
is, every finite family of pairwise disjoint blobs of $T$ (clades of $T$, which are the sets of
labels of the leaves below its vertices, or nonempty differences of two clades) each with at
least $k$ and at most $2k - 2$ elements, is empty, while $n / (4k) > 0$.

Source: the ATLAS roadmap page *Expected maximum agreement subtree of a tree and a random
relabelling is order square root*. -/
theorem isBlobification_eq_empty (T : RootedBinaryTree X) {k : ℤ}
    (hk : k = 1 ∨ (X.card : ℤ) < k) :
    (∀ ℬ : Finset (Finset α), T.IsBlobification k ℬ → ℬ = ∅) ∧ 0 < (X.card : ℝ) / (4 * k) := by
  have hX : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => IsEmpty.false (h ▸ T)
  have hk₀ : (0 : ℝ) < k := by
    have : (0 : ℤ) < k := by rcases hk with rfl | hk <;> omega
    exact_mod_cast this
  refine ⟨fun ℬ hℬ => Finset.eq_empty_of_forall_notMem fun B hB => ?_, ?_⟩
  · obtain ⟨hblob, hlo, hhi⟩ := hℬ.1 B hB
    have hle : (B.card : ℤ) ≤ X.card := by exact_mod_cast Finset.card_le_card hblob.subset
    rcases hk with rfl | hk <;> omega
  · exact div_pos (by exact_mod_cast hX.card_pos) (by positivity)

end DecidableEq

/-- **Finitely many trees.** For a finite set $X$, there are finitely many rooted binary trees
whose leaves are labelled bijectively by $X$.

Source: derived here. -/
instance instFinite : Finite (RootedBinaryTree X) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · infer_instance
  · exact Nat.finite_of_card_ne_zero <| by
      rw [nat_card_rootedBinaryTree X hX]
      exact (Nat.doubleFactorial_pos _).ne'

/-- **Shape of a rooted binary tree.** The shape of a rooted binary tree $T$ with labelled leaves
is the unlabelled rooted binary tree obtained by forgetting the labels of its leaves, up to
exchanging the two children of internal vertices.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (§1, p. 2)][misra2018mast]. -/
def shape (T : RootedBinaryTree X) : MathlibExt.Combinatorics.Horton.Shape :=
  lift (fun t => MathlibExt.Combinatorics.Horton.shape (t.relabel fun _ => ()))
    (fun h => Quot.sound (h.relabel _)) T

section Relabel

variable [Fintype α]

/-- **Relabelling the leaves of a rooted binary tree.** A permutation $\sigma$ of a finite type
$\alpha$ acts on the set of rooted binary trees whose leaves are labelled bijectively by
$\alpha$: the tree $\sigma \cdot T$ is $T$ with each leaf label $a$ replaced by $\sigma(a)$.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (§1, p. 2)][misra2018mast]. -/
instance instMulActionPerm :
    MulAction (Equiv.Perm α) (RootedBinaryTree (Finset.univ : Finset α)) where
  smul σ := Quotient.map
    (fun s => ⟨s.1.relabel σ, by
      rw [PlaneTree.leaves_relabel, s.2]
      simp⟩)
    fun _ _ h => Quot.eqvGen_exact <| congrArg
      (Quot.map (PlaneTree.relabel σ) fun _ _ e => e.relabel σ) (Quot.eqvGen_sound h)
  one_smul T := Quotient.inductionOn T fun s => by
    exact congrArg (Quotient.mk _) (Subtype.ext (PlaneTree.relabel_id' s.1))
  mul_smul σ τ T := Quotient.inductionOn T fun s => by
    exact congrArg (Quotient.mk _) (Subtype.ext (PlaneTree.relabel_comp' σ τ s.1))

/-- **Exchangeable distributions on rooted binary trees.** A probability distribution $P$ on the
set of rooted binary trees whose leaves are labelled bijectively by a finite type $\alpha$ is
exchangeable when relabelling does not change probabilities: $P(\sigma \cdot T) = P(T)$ for
every permutation $\sigma$ of $\alpha$ and every tree $T$, where $\sigma \cdot T$ is $T$ with each
leaf label $a$ replaced by $\sigma(a)$.

Source: [P. Misra and S. Sullivant, *Bounds on the expected size of the maximum agreement subtree
for a given tree shape* (Definition 3.1)][misra2018mast]. -/
def IsExchangeable (P : PMF (RootedBinaryTree (Finset.univ : Finset α))) : Prop :=
  ∀ (σ : Equiv.Perm α) (T : RootedBinaryTree (Finset.univ : Finset α)), P (σ • T) = P T

end Relabel

end RootedBinaryTree

/-! ### The ceiling of the square root -/

/-- **Dividing by the ceiling of the square root.** For every natural number $n \ge 1$,

$$\frac{\sqrt n}{2} \le \frac{n}{\lceil \sqrt n \rceil} \le \sqrt n.$$

Source: derived here. -/
theorem div_ceil_sqrt_mem_Icc (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / ⌈Real.sqrt n⌉₊ ∈ Set.Icc (Real.sqrt n / 2) (Real.sqrt n) := by
  have hs₁ : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hc₁ : Real.sqrt n ≤ ⌈Real.sqrt n⌉₊ := Nat.le_ceil _
  have hc₂ : (⌈Real.sqrt n⌉₊ : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hc : (0 : ℝ) < ⌈Real.sqrt n⌉₊ := by linarith
  have hn' : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
    (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  constructor
  · rw [le_div_iff₀ hc]
    nlinarith
  · rw [div_le_iff₀ hc]
    nlinarith

/-- **The ceiling form of a square-root bound.** For every natural number $n \ge 1$, with
$k = \lceil \sqrt n \rceil$,

$$\frac{(1 - e^{-1}) \sqrt n}{8} \le \frac{(1 - e^{-1})\, n}{4k}
\le \frac{(1 - e^{-1}) \sqrt n}{4}.$$

Source: the ATLAS roadmap page *Expected maximum agreement subtree of a tree and a random
relabelling is order square root* for the first inequality; the second is derived here. -/
theorem one_sub_exp_neg_one_mul_div_ceil_sqrt_mem_Icc (n : ℕ) (hn : 1 ≤ n) :
    (1 - Real.exp (-1)) * n / (4 * ⌈Real.sqrt n⌉₊) ∈
      Set.Icc ((1 - Real.exp (-1)) * Real.sqrt n / 8) ((1 - Real.exp (-1)) * Real.sqrt n / 4) := by
  obtain ⟨h₁, h₂⟩ := div_ceil_sqrt_mem_Icc n hn
  have he : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := by simp
    linarith
  have hr : (1 - Real.exp (-1)) * n / (4 * ⌈Real.sqrt n⌉₊) =
      (1 - Real.exp (-1)) / 4 * (n / ⌈Real.sqrt n⌉₊) := by ring
  rw [hr]
  constructor <;> nlinarith

/-- **The ceiling form of a square-root bound at perfect squares.** For every perfect square
$n$, with $k = \lceil \sqrt n \rceil$ and a quotient by $0$ read as $0$ (both sides are then $0$
for $n = 0$),

$$\frac{(1 - e^{-1})\, n}{4k} = \frac{(1 - e^{-1}) \sqrt n}{4}.$$

Source: the ATLAS roadmap page *Expected maximum agreement subtree of a tree and a random
relabelling is order square root*. -/
theorem one_sub_exp_neg_one_mul_div_ceil_sqrt_of_isSquare {n : ℕ} (hn : IsSquare n) :
    (1 - Real.exp (-1)) * n / (4 * ⌈Real.sqrt n⌉₊) = (1 - Real.exp (-1)) * Real.sqrt n / 4 := by
  obtain ⟨m, rfl⟩ := hn
  have hs : Real.sqrt ((m * m : ℕ) : ℝ) = m := by
    rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg m)]
  rw [hs, Nat.ceil_natCast]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp

end MathlibExt.Biology.Phylogenetics.TreeCount
