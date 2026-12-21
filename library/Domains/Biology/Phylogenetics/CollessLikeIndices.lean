/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Sort
public import MathlibExt.Combinatorics.Enumerative.CollessIndex
import MathlibExt.NumberTheory.Lindemann
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sound Colless-like balance indices of multifurcating trees

Mir, Rotger and Rosselló generalize the Colless index of bifurcating trees to rooted trees without
nodes of out-degree $1$. For a function $f : \mathbb N \to \mathbb R$, the $f$-size
$\delta_f(T) = \sum_v f(\deg v)$ of a tree sums $f$ over the out-degrees of its nodes, and for a
dissimilarity $D$, a function of lists of reals that is nonnegative on the non-empty lists, does not
change when the entries of a list are permuted, and vanishes on a non-empty list exactly when its
entries are all equal, the Colless-like index $C_{D,f}(T)$ sums over the internal nodes the value
of $D$ at the $f$-sizes of the subtrees rooted at the children. The index is sound when it vanishes
exactly on the fully symmetric trees, those whose nodes have pairwise isomorphic child subtrees.

## Main results

- `fSize_leafCount_nodeCount`: the number of leaves and the number of nodes are $f$-sizes.
- `isSound_iff`: for a dissimilarity $D$, $C_{D,f}$ is sound exactly when non-isomorphic fully
  symmetric trees without nodes of out-degree $1$ have different $f$-sizes.
- `isSound_exp` and `isSound_log`: for $f(n) = e^n$ and for $f(n) = \ln(n + e)$, $C_{D,f}$ is sound
  for every dissimilarity $D$.
- `isDissimilarity_mdm_sampleSd_sampleVar`: the mean deviation from the median, the sample standard
  deviation and the sample variance are dissimilarities.
- `collessLike_ofPlaneTree`: for $f(0) + f(2) \ge 0$, on bifurcating trees the three indices are
  multiples of the Colless index and of the quadratic Colless index.

## Notes

Trees are represented by nodes with ordered lists of children (`RTree`), and the unlabeled trees of
the source are their classes under isomorphism (`RTree.Iso`); the $f$-size and the Colless-like
index of a dissimilarity do not change under isomorphism (`fSize_iso`, `collessLike_iso`). The
bifurcating trees are the rooted binary trees of `MathlibExt.Biology.Phylogenetics.TreeCount`,
whose Colless index is used. The proofs of `isSound_exp` and `isSound_log` use the transcendence of
$e$ from the Hermite–Lindemann theorem. Not stated here: the linear-time computation of
$C_{D,f}$ (Proposition 8 of the source).

## References

- A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating trees",
  PLOS ONE 13(9) (2018), e0203401, https://doi.org/10.1371/journal.pone.0203401, read as the Europe
  PMC full text (PMCID PMC6155497): sections "Notations and conventions", "Colless-like indices"
  (Definition 4, Propositions 6–8) and "Sound Colless-like indices" (Definition 9, Lemma 10,
  Propositions 16 and 17).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.CollessLikeIndices

open Finset

-- A rooted tree: a node with the list `ts` of its children, a leaf when `ts = []`.
@[nolint docBlame]
inductive RTree where
  | node (ts : List RTree)

namespace RTree

theorem sizeOf_getElem_lt (ts : List RTree) (i : Fin ts.length) :
    sizeOf ts[i] < sizeOf (node ts) := by
  have := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
  simp only [node.sizeOf_spec, Fin.getElem_fin]
  omega

-- Two trees have the same shape: a bijection between the children matches them in shape.
@[nolint docBlame]
def Iso : RTree → RTree → Prop
  | node ts, node us => ∃ σ : Fin ts.length ≃ Fin us.length, ∀ i, Iso ts[i] us[σ i]
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

theorem iso_node {ts us : List RTree} :
    Iso (node ts) (node us) ↔ ∃ σ : Fin ts.length ≃ Fin us.length, ∀ i, Iso ts[i] us[σ i] := by
  rw [Iso]

theorem Iso.refl : ∀ t : RTree, Iso t t
  | node ts => iso_node.2 ⟨Equiv.refl _, fun i => Iso.refl ts[i]⟩
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

theorem Iso.symm : ∀ {t u : RTree}, Iso t u → Iso u t
  | node ts, node us, h => by
    obtain ⟨σ, hσ⟩ := iso_node.1 h
    refine iso_node.2 ⟨σ.symm, fun j => ?_⟩
    have := hσ (σ.symm j)
    simp only [Equiv.apply_symm_apply] at this
    exact Iso.symm this
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts _

theorem Iso.trans : ∀ {t u w : RTree}, Iso t u → Iso u w → Iso t w
  | node ts, node us, node ws, h₁, h₂ => by
    obtain ⟨σ, hσ⟩ := iso_node.1 h₁
    obtain ⟨τ, hτ⟩ := iso_node.1 h₂
    exact iso_node.2 ⟨σ.trans τ, fun i => Iso.trans (hσ i) (hτ (σ i))⟩
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

theorem Iso.length_eq {ts us : List RTree} (h : Iso (node ts) (node us)) :
    ts.length = us.length := by
  obtain ⟨σ, -⟩ := iso_node.1 h
  simpa using Fintype.card_congr σ

-- The trees without nodes of out-degree `1`.
@[nolint docBlame]
def NoUnary : RTree → Prop
  | node ts => ts.length ≠ 1 ∧ ∀ i : Fin ts.length, NoUnary ts[i]
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

theorem noUnary_node {ts : List RTree} :
    NoUnary (node ts) ↔ ts.length ≠ 1 ∧ ∀ i : Fin ts.length, NoUnary ts[i] := by
  rw [NoUnary]

end RTree

open RTree

/-- **The $f$-size of a rooted tree.** A rooted tree here is a node with a finite list of children,
each of them a rooted tree; a leaf is a node without children, an internal node is one with
children, and the out-degree $\deg v$ of a node $v$ is its number of children. For a function
$f : \mathbb N \to \mathbb R$, the $f$-size of a tree $T$ is $\delta_f(T) = \sum_{v} f(\deg v)$, the
sum over the nodes $v$ of $T$, computed by the recursion
$\delta_f(T_1 \star \cdots \star T_k) = \delta_f(T_1) + \cdots + \delta_f(T_k) + f(k)$ for the tree
$T_1 \star \cdots \star T_k$ whose root has the children $T_1, \dots, T_k$, with $k = 0$ for a leaf.

Source: introduced here, for the $f$-size of A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like
balance indices for multifurcating trees", PLOS ONE 13(9) (2018), e0203401, section "Colless-like
indices", which is defined there for trees without nodes of out-degree $1$ and functions
$f : \mathbb N \to \mathbb R_{\ge 0}$. -/
noncomputable def fSize (f : ℕ → ℝ) : RTree → ℝ
  | node ts => f ts.length + ∑ i : Fin ts.length, fSize f ts[i]
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

theorem fSize_node (f : ℕ → ℝ) (ts : List RTree) :
    fSize f (node ts) = f ts.length + ∑ i : Fin ts.length, fSize f ts[i] := by
  rw [fSize]

-- The number of leaves.
@[nolint docBlame]
def leafCount : RTree → ℕ
  | node ts => if ts.length = 0 then 1 else ∑ i : Fin ts.length, leafCount ts[i]
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

-- The number of nodes.
@[nolint docBlame]
def nodeCount : RTree → ℕ
  | node ts => 1 + ∑ i : Fin ts.length, nodeCount ts[i]
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

private theorem fSize_leafCount : ∀ t : RTree,
    fSize (fun n => if n = 0 then 1 else 0) t = leafCount t
  | node ts => by
    rw [fSize_node, leafCount]
    by_cases h0 : ts.length = 0
    · have : IsEmpty (Fin ts.length) := by rw [h0]; infer_instance
      simp [h0]
    · simp only [h0, ↓reduceIte, zero_add, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => fSize_leafCount ts[i]
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

private theorem fSize_nodeCount : ∀ t : RTree, fSize (fun _ => 1) t = nodeCount t
  | node ts => by
    rw [fSize_node, nodeCount]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun i _ => fSize_nodeCount ts[i]
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

/-- **The number of leaves and the number of nodes are $f$-sizes.** A rooted tree here is a node
with a finite list of children, each of them a rooted tree; a leaf is a node without children, an
internal node is one with children, and the out-degree $\deg v$ of a node $v$ is its number of
children. For a function $f : \mathbb N \to \mathbb R$, the $f$-size of a tree $T$ is
$\delta_f(T) = \sum_{v} f(\deg v)$, the sum over the nodes $v$ of $T$. For $f(0) = 1$ and $f(n) = 0$
for $n \ge 1$, $\delta_f(T)$ is the number of leaves of $T$, and for $f(n) = 1$ for every $n$ it is
the number of nodes of $T$.

Source: A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating
trees", PLOS ONE 13(9) (2018), e0203401, section "Colless-like indices", which is stated there for
trees without nodes of out-degree $1$; here the tree is any rooted tree, and the proofs are derived
here. -/
theorem fSize_leafCount_nodeCount (t : RTree) :
    fSize (fun n => if n = 0 then 1 else 0) t = leafCount t ∧
      fSize (fun _ => 1) t = nodeCount t :=
  ⟨fSize_leafCount t, fSize_nodeCount t⟩

/-- **Dissimilarities.** A function $D$ from the finite lists of reals to $\mathbb R$ is a
dissimilarity when it satisfies the following.

- $D(x_1, \dots, x_k) \ge 0$ for every non-empty list $(x_1, \dots, x_k)$ of reals.
- $D(x_{\sigma(1)}, \dots, x_{\sigma(k)}) = D(x_1, \dots, x_k)$ for every list $(x_1, \dots, x_k)$
  and every permutation $\sigma$ of $\{1, \dots, k\}$.
- For every non-empty list, $D(x_1, \dots, x_k) = 0$ exactly when $x_1 = \cdots = x_k$.

The value at the empty list plays no role.

Source: introduced here, for the dissimilarities of A. Mir, L. Rotger and F. Rosselló, "Sound
Colless-like balance indices for multifurcating trees", PLOS ONE 13(9) (2018), e0203401, section
"Colless-like indices", which are defined there as maps from the non-empty finite sequences of reals
to $\mathbb R_{\ge 0}$. -/
def IsDissimilarity (D : List ℝ → ℝ) : Prop :=
  (∀ l : List ℝ, l ≠ [] → 0 ≤ D l) ∧ (∀ l l' : List ℝ, l.Perm l' → D l = D l') ∧
    ∀ l : List ℝ, l ≠ [] → (D l = 0 ↔ ∀ x ∈ l, ∀ y ∈ l, x = y)

/-- **The Colless-like index of a rooted tree.** A rooted tree here is a node with a finite list of
children, each of them a rooted tree; a leaf is a node without children, an internal node is one
with children, and the out-degree $\deg v$ of a node $v$ is its number of children. For a function
$f : \mathbb N \to \mathbb R$, the $f$-size of a tree $T$ is $\delta_f(T) = \sum_{v} f(\deg v)$, the
sum over the nodes $v$ of $T$. For a function $D$ from the finite lists of reals to $\mathbb R$, the
balance value of an internal node $v$ with children $v_1, \dots, v_k$ is
$D(\delta_f(T_{v_1}), \dots, \delta_f(T_{v_k}))$, where $T_u$ is the subtree rooted at $u$, and the
Colless-like index $C_{D,f}(T)$ is the sum of the balance values of the internal nodes of $T$, which
is $0$ for a leaf.

Source: introduced here, for the Colless-like indices of A. Mir, L. Rotger and F. Rosselló, "Sound
Colless-like balance indices for multifurcating trees", PLOS ONE 13(9) (2018), e0203401, section
"Colless-like indices", Definition 4, which is defined there for trees without nodes of out-degree
$1$, dissimilarities $D$ and functions $f : \mathbb N \to \mathbb R_{\ge 0}$. -/
noncomputable def collessLike (D : List ℝ → ℝ) (f : ℕ → ℝ) : RTree → ℝ
  | node ts => (if ts.length = 0 then 0 else D (List.ofFn fun i : Fin ts.length => fSize f ts[i])) +
      ∑ i : Fin ts.length, collessLike D f ts[i]
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

theorem collessLike_node (D : List ℝ → ℝ) (f : ℕ → ℝ) (ts : List RTree) :
    collessLike D f (node ts) =
      (if ts.length = 0 then 0 else D (List.ofFn fun i : Fin ts.length => fSize f ts[i])) +
        ∑ i : Fin ts.length, collessLike D f ts[i] := by
  rw [collessLike]

/-- **Fully symmetric trees.** A rooted tree here is a node with a finite list of children, each of
them a rooted tree; a leaf is a node without children, an internal node is one with children, and
the out-degree $\deg v$ of a node $v$ is its number of children. Two trees are isomorphic when some
bijection between the children of their roots matches each child with an isomorphic one. A tree is
fully symmetric when, at each of its nodes, the subtrees rooted at the children are pairwise
isomorphic; a leaf is fully symmetric.

Source: introduced here, for the fully symmetric trees of A. Mir, L. Rotger and F. Rosselló, "Sound
Colless-like balance indices for multifurcating trees", PLOS ONE 13(9) (2018), e0203401, section
"Notations and conventions", which are defined there for trees without nodes of out-degree $1$. -/
def FullySymmetric : RTree → Prop
  | node ts => (∀ i : Fin ts.length, FullySymmetric ts[i]) ∧
      ∀ i j : Fin ts.length, Iso ts[i] ts[j]
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

theorem fullySymmetric_node {ts : List RTree} :
    FullySymmetric (node ts) ↔ (∀ i : Fin ts.length, FullySymmetric ts[i]) ∧
      ∀ i j : Fin ts.length, Iso ts[i] ts[j] := by
  rw [FullySymmetric]

/-- **Sound Colless-like indices.** A rooted tree here is a node with a finite list of children,
each of them a rooted tree; a leaf is a node without children, an internal node is one with
children, and the out-degree $\deg v$ of a node $v$ is its number of children. Two trees are
isomorphic when some bijection between the children of their roots matches each child with an
isomorphic one. For a function $f : \mathbb N \to \mathbb R$, the $f$-size of a tree $T$ is
$\delta_f(T) = \sum_{v} f(\deg v)$, the sum over the nodes $v$ of $T$. For a function $D$ from the
finite lists of reals to $\mathbb R$, the Colless-like index $C_{D,f}(T)$ is the sum, over the
internal nodes $v$ of $T$ with children $v_1, \dots, v_k$, of
$D(\delta_f(T_{v_1}), \dots, \delta_f(T_{v_k}))$, where $T_u$ is the subtree rooted at $u$. A tree
is fully symmetric when, at each of its nodes, the subtrees rooted at the children are pairwise
isomorphic. The index $C_{D,f}$ is sound when every tree $T$ without nodes of out-degree $1$ has
$C_{D,f}(T) = 0$ exactly when $T$ is fully symmetric.

Source: introduced here, for the sound Colless-like indices of A. Mir, L. Rotger and F. Rosselló,
"Sound Colless-like balance indices for multifurcating trees", PLOS ONE 13(9) (2018), e0203401,
section "Sound Colless-like indices", Definition 9, which is defined there for dissimilarities $D$
and functions $f : \mathbb N \to \mathbb R_{\ge 0}$. -/
def IsSound (D : List ℝ → ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ T : RTree, NoUnary T → (collessLike D f T = 0 ↔ FullySymmetric T)

/-! ### Invariance under isomorphism -/

private theorem ofFn_comp_equiv_perm {n m : ℕ} (σ : Fin n ≃ Fin m) (g : Fin m → ℝ) :
    (List.ofFn fun i => g (σ i)).Perm (List.ofFn g) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  have h1 : ((List.finRange n).map σ).Perm (List.finRange m) := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact (List.nodup_finRange n).map σ.injective
    · exact List.nodup_finRange m
    · ext x
      simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm x, σ.apply_symm_apply x⟩
  have := h1.map g
  rwa [List.map_map] at this

theorem fSize_iso (f : ℕ → ℝ) : ∀ {t u : RTree}, Iso t u → fSize f t = fSize f u
  | node ts, node us, h => by
    obtain ⟨σ, hσ⟩ := iso_node.1 h
    rw [fSize_node, fSize_node]
    congr 1
    · rw [h.length_eq]
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ => fSize_iso f (hσ i)
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

theorem collessLike_iso {D : List ℝ → ℝ} (hD : IsDissimilarity D) (f : ℕ → ℝ) :
    ∀ {t u : RTree}, Iso t u → collessLike D f t = collessLike D f u
  | node ts, node us, h => by
    obtain ⟨σ, hσ⟩ := iso_node.1 h
    rw [collessLike_node, collessLike_node]
    congr 1
    · by_cases h0 : ts.length = 0
      · have h0' : us.length = 0 := h.length_eq ▸ h0
        simp only [h0, h0', ↓reduceIte]
      · have h0' : ¬us.length = 0 := h.length_eq ▸ h0
        simp only [h0, h0', ↓reduceIte]
        apply hD.2.1
        have e : (List.ofFn fun i : Fin ts.length => fSize f ts[i]) =
            List.ofFn fun i : Fin ts.length => fSize f us[σ i] :=
          congrArg List.ofFn (funext fun i => fSize_iso f (hσ i))
        rw [e]
        exact ofFn_comp_equiv_perm σ fun j => fSize f us[j]
    · rw [← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun i _ => collessLike_iso hD f (hσ i)
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

theorem collessLike_nonneg {D : List ℝ → ℝ} (hD : IsDissimilarity D) (f : ℕ → ℝ) :
    ∀ t : RTree, 0 ≤ collessLike D f t
  | node ts => by
    rw [collessLike_node]
    refine add_nonneg ?_ (Finset.sum_nonneg fun i _ => collessLike_nonneg hD f ts[i])
    split_ifs with h0
    · exact le_rfl
    · exact hD.1 _ (by simpa [List.ofFn_eq_nil_iff] using h0)
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

theorem collessLike_eq_zero_of_fullySymmetric {D : List ℝ → ℝ} (hD : IsDissimilarity D)
    (f : ℕ → ℝ) : ∀ t : RTree, FullySymmetric t → collessLike D f t = 0
  | node ts, h => by
    obtain ⟨hfs, hiso⟩ := fullySymmetric_node.1 h
    rw [collessLike_node]
    have hsum : ∑ i : Fin ts.length, collessLike D f ts[i] = 0 :=
      Finset.sum_eq_zero fun i _ => collessLike_eq_zero_of_fullySymmetric hD f ts[i] (hfs i)
    rw [hsum, add_zero]
    split_ifs with h0
    · rfl
    · refine (hD.2.2 _ (by simpa [List.ofFn_eq_nil_iff] using h0)).2 ?_
      intro x hx y hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
      exact fSize_iso f (hiso i j)
termination_by t => sizeOf t
decreasing_by exact sizeOf_getElem_lt ts i

private theorem fullySymmetric_of_collessLike_eq_zero {D : List ℝ → ℝ} (hD : IsDissimilarity D)
    (f : ℕ → ℝ) (hdist : ∀ T₁ T₂ : RTree, NoUnary T₁ → NoUnary T₂ → FullySymmetric T₁ →
      FullySymmetric T₂ → ¬Iso T₁ T₂ → fSize f T₁ ≠ fSize f T₂) :
    ∀ T : RTree, NoUnary T → collessLike D f T = 0 → FullySymmetric T
  | node ts, hT, hC => by
    rw [collessLike_node] at hC
    have hn := noUnary_node.1 hT
    have hDnn : 0 ≤ (if ts.length = 0 then 0 else
        D (List.ofFn fun i : Fin ts.length => fSize f ts[i])) := by
      split_ifs with h0
      · exact le_rfl
      · exact hD.1 _ (by simpa [List.ofFn_eq_nil_iff] using h0)
    have hsum_nn : 0 ≤ ∑ i : Fin ts.length, collessLike D f ts[i] :=
      Finset.sum_nonneg fun i _ => collessLike_nonneg hD f _
    obtain ⟨hD0, hs0⟩ := (add_eq_zero_iff_of_nonneg hDnn hsum_nn).1 hC
    have hchild : ∀ i : Fin ts.length, collessLike D f ts[i] = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => collessLike_nonneg hD f _).1 hs0 i
        (Finset.mem_univ _)
    have hfs : ∀ i : Fin ts.length, FullySymmetric ts[i] := fun i =>
      fullySymmetric_of_collessLike_eq_zero hD f hdist ts[i] (hn.2 i) (hchild i)
    refine fullySymmetric_node.2 ⟨hfs, fun i j => ?_⟩
    by_contra hne
    have hlen : ts.length ≠ 0 := by have := i.isLt; omega
    simp only [hlen, ↓reduceIte] at hD0
    have hconst := (hD.2.2 _ (by simpa [List.ofFn_eq_nil_iff] using hlen)).1 hD0
    have heq : fSize f ts[i] = fSize f ts[j] :=
      hconst _ (List.mem_ofFn.2 ⟨i, rfl⟩) _ (List.mem_ofFn.2 ⟨j, rfl⟩)
    exact hdist _ _ (hn.2 i) (hn.2 j) (hfs i) (hfs j) hne heq
termination_by T => sizeOf T
decreasing_by exact sizeOf_getElem_lt ts i

/-- **The soundness criterion for Colless-like indices.** A rooted tree here is a node with a finite
list of children, each of them a rooted tree; a leaf is a node without children, an internal node is
one with children, and the out-degree $\deg v$ of a node $v$ is its number of children. Two trees
are isomorphic when some bijection between the children of their roots matches each child with an
isomorphic one. Let $\mathcal T^*$ be the set of the trees without nodes of out-degree $1$. For a
function $f : \mathbb N \to \mathbb R$, the $f$-size of a tree $T$ is
$\delta_f(T) = \sum_{v} f(\deg v)$, the sum over the nodes $v$ of $T$. Let $D$ be a dissimilarity, a
function from the finite lists of reals to $\mathbb R$ that is nonnegative on the non-empty lists,
does not change when the entries of a list are permuted, and vanishes on a non-empty list exactly
when its entries are all equal. The Colless-like index $C_{D,f}(T)$ is the sum, over the internal
nodes $v$ of $T$ with children $v_1, \dots, v_k$, of the balance value
$D(\delta_f(T_{v_1}), \dots, \delta_f(T_{v_k}))$, where $T_u$ is the subtree rooted at $u$. A tree
is fully symmetric when, at each of its nodes, the subtrees rooted at the children are pairwise
isomorphic, and $C_{D,f}$ is sound when every $T \in \mathcal T^*$ has $C_{D,f}(T) = 0$ exactly when
it is fully symmetric. Then $C_{D,f}$ is sound if and only if $\delta_f(T_1) \ne \delta_f(T_2)$ for
every two fully symmetric trees $T_1, T_2 \in \mathcal T^*$ that are not isomorphic.

Source: A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating
trees", PLOS ONE 13(9) (2018), e0203401, section "Sound Colless-like indices", Lemma 10, which is
stated there for functions $f : \mathbb N \to \mathbb R_{\ge 0}$; here $f$ is any function
$\mathbb N \to \mathbb R$. -/
theorem isSound_iff {D : List ℝ → ℝ} (hD : IsDissimilarity D) (f : ℕ → ℝ) :
    IsSound D f ↔ ∀ T₁ T₂ : RTree, NoUnary T₁ → NoUnary T₂ → FullySymmetric T₁ →
      FullySymmetric T₂ → ¬Iso T₁ T₂ → fSize f T₁ ≠ fSize f T₂ := by
  constructor
  · intro hS T₁ T₂ hn₁ hn₂ hf₁ hf₂ hni heq
    have hn : NoUnary (node [T₁, T₂]) := by
      refine noUnary_node.2 ⟨by simp, fun i => ?_⟩
      fin_cases i
      · exact hn₁
      · exact hn₂
    have hC : collessLike D f (node [T₁, T₂]) = 0 := by
      rw [collessLike_node]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, OfNat.ofNat_ne_zero,
        ↓reduceIte, Fin.sum_univ_two, List.ofFn_succ, List.ofFn_zero]
      have h1 := collessLike_eq_zero_of_fullySymmetric hD f T₁ hf₁
      have h2 := collessLike_eq_zero_of_fullySymmetric hD f T₂ hf₂
      have h3 : D [fSize f T₁, fSize f T₂] = 0 := by
        refine (hD.2.2 _ (by simp)).2 ?_
        intro x hx y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [heq]
      simp [h1, h2, h3]
    have hFS := (hS _ hn).1 hC
    have := (fullySymmetric_node.1 hFS).2 ⟨0, by simp⟩ ⟨1, by simp⟩
    exact hni (by simpa using this)
  · intro hdist T hT
    exact ⟨fullySymmetric_of_collessLike_eq_zero hD f hdist T hT,
      collessLike_eq_zero_of_fullySymmetric hD f T⟩

/-! ### Three dissimilarities -/

-- The mean of a list of reals.
@[nolint docBlame]
noncomputable def mean (l : List ℝ) : ℝ := l.sum / l.length

-- The median of a list of reals: the middle entry of the sorted list, or the average of the two
-- middle entries when the length is even.
@[nolint docBlame]
noncomputable def median (l : List ℝ) : ℝ :=
  let s := l.mergeSort (· ≤ ·)
  if l.length % 2 = 1 then s.getD (l.length / 2) 0
  else (s.getD (l.length / 2 - 1) 0 + s.getD (l.length / 2) 0) / 2

-- The mean deviation from the median.
@[nolint docBlame]
noncomputable def mdm (l : List ℝ) : ℝ := (l.map fun x => |x - median l|).sum / l.length

-- The sample variance, `0` for a single entry.
@[nolint docBlame]
noncomputable def sampleVar (l : List ℝ) : ℝ :=
  (l.map fun x => (x - mean l) ^ 2).sum / ((l.length : ℝ) - 1)

-- The sample standard deviation.
@[nolint docBlame]
noncomputable def sampleSd (l : List ℝ) : ℝ := √(sampleVar l)

private theorem mergeSort_eq_of_perm {l l' : List ℝ} (h : l.Perm l') :
    l.mergeSort (· ≤ ·) = l'.mergeSort (· ≤ ·) :=
  List.Perm.eq_of_sortedLE List.sortedLE_mergeSort List.sortedLE_mergeSort
    (((List.mergeSort_perm l _).trans h).trans (List.mergeSort_perm l' _).symm)

private theorem median_perm {l l' : List ℝ} (h : l.Perm l') : median l = median l' := by
  unfold median
  rw [mergeSort_eq_of_perm h, h.length_eq]

private theorem mean_perm {l l' : List ℝ} (h : l.Perm l') : mean l = mean l' := by
  unfold mean; rw [h.sum_eq, h.length_eq]

-- The entries of the sorted list of a constant list are that constant.
private theorem median_const {l : List ℝ} {c : ℝ} (hl : l ≠ []) (hc : ∀ x ∈ l, x = c) :
    median l = c := by
  have hs : ∀ k, k < l.length → (l.mergeSort (· ≤ ·)).getD k 0 = c := by
    intro k hk
    have hk' : k < (l.mergeSort (· ≤ ·)).length := by simpa using hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    exact hc _ (List.mem_mergeSort.1 (List.getElem_mem _))
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  unfold median
  simp only
  split_ifs with h
  · exact hs _ (Nat.div_lt_self hpos one_lt_two)
  · rw [hs _ (by omega), hs _ (Nat.div_lt_self hpos one_lt_two)]
    ring

private theorem sum_abs_eq_zero_iff (l : List ℝ) (m : ℝ) :
    (l.map fun x => |x - m|).sum = 0 ↔ ∀ x ∈ l, x = m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have h1 : 0 ≤ |a - m| := abs_nonneg _
    have h2 : 0 ≤ (l.map fun x => |x - m|).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg _
    rw [add_eq_zero_iff_of_nonneg h1 h2, abs_eq_zero, sub_eq_zero, ih]

private theorem sum_sq_eq_zero_iff (l : List ℝ) (m : ℝ) :
    (l.map fun x => (x - m) ^ 2).sum = 0 ↔ ∀ x ∈ l, x = m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have h1 : 0 ≤ (a - m) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (l.map fun x => (x - m) ^ 2).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact sq_nonneg _
    rw [add_eq_zero_iff_of_nonneg h1 h2, pow_eq_zero_iff two_ne_zero, sub_eq_zero, ih]

private theorem const_iff {l : List ℝ} (hl : l ≠ []) :
    (∀ x ∈ l, ∀ y ∈ l, x = y) ↔ ∃ c, ∀ x ∈ l, x = c := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
    exact ⟨a, fun x hx => h x hx a ha⟩
  · rintro ⟨c, hc⟩ x hx y hy
    rw [hc x hx, hc y hy]

/-- **MDM, the sample standard deviation and the sample variance are dissimilarities.** For a
non-empty list $x = (x_1, \dots, x_k)$ of reals, let $\bar x = \frac{1}{k}\sum_{i=1}^k x_i$ be its
mean and $\operatorname{Median}(x)$ its median, the middle entry of the list sorted in increasing
order when $k$ is odd and the average of its two middle entries when $k$ is even. Let
$\mathrm{MDM}(x) = \frac{1}{k}\sum_{i=1}^k |x_i - \operatorname{Median}(x)|$, let
$\mathrm{var}(x) = \frac{1}{k-1}\sum_{i=1}^k (x_i - \bar x)^2$ for $k \ge 2$ and
$\mathrm{var}(x) = 0$ for $k = 1$, and let $\mathrm{sd}(x) = \sqrt{\mathrm{var}(x)}$. Then MDM, sd
and var are dissimilarities: on the non-empty lists each of them is nonnegative and vanishes exactly
when the entries are all equal, and none of them changes when the entries of a list are permuted.

Source: A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating
trees", PLOS ONE 13(9) (2018), e0203401, section "Colless-like indices", which defines MDM, var and
sd for the non-empty finite sequences of reals, with $\frac{1}{k-1}$ in var, and uses them as
dissimilarities; here $\mathrm{var}(x) = 0$ for a list $x$ of one entry, and the proofs are derived
here. -/
theorem isDissimilarity_mdm_sampleSd_sampleVar :
    IsDissimilarity mdm ∧ IsDissimilarity sampleSd ∧ IsDissimilarity sampleVar := by
  have hvar : IsDissimilarity sampleVar := by
    refine ⟨fun l hl => ?_, fun l l' h => ?_, fun l hl => ?_⟩
    · unfold sampleVar
      have : (1 : ℝ) ≤ l.length := by exact_mod_cast List.length_pos_iff.2 hl
      exact div_nonneg (List.sum_nonneg fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact sq_nonneg _) (by linarith)
    · unfold sampleVar
      rw [mean_perm h, (h.map _).sum_eq, h.length_eq]
    · rw [const_iff hl]
      unfold sampleVar
      by_cases h1 : l.length = 1
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
        simp
      · have hden : ((l.length : ℝ) - 1) ≠ 0 := by
          have : (2 : ℝ) ≤ l.length := by
            have := List.length_pos_iff.2 hl
            exact_mod_cast (by omega : 2 ≤ l.length)
          linarith
        rw [div_eq_zero_iff, or_iff_left hden, sum_sq_eq_zero_iff]
        constructor
        · exact fun h => ⟨_, h⟩
        · rintro ⟨c, hc⟩
          have hm : mean l = c := by
            unfold mean
            have hl0 : (l.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.2 hl).ne'
            have : l.sum = l.length * c := by
              rw [List.sum_eq_length_nsmul l c hc]; simp
            rw [this]; field_simp
          rw [hm]; exact hc
  refine ⟨⟨fun l hl => ?_, fun l l' h => ?_, fun l hl => ?_⟩, ⟨fun l hl => Real.sqrt_nonneg _,
    fun l l' h => by unfold sampleSd; rw [hvar.2.1 l l' h], fun l hl => ?_⟩, hvar⟩
  · unfold mdm
    exact div_nonneg (List.sum_nonneg fun y hy => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg _) (Nat.cast_nonneg _)
  · unfold mdm
    rw [median_perm h, (h.map _).sum_eq, h.length_eq]
  · rw [const_iff hl]
    unfold mdm
    have hl0 : (l.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.2 hl).ne'
    rw [div_eq_zero_iff, or_iff_left hl0, sum_abs_eq_zero_iff]
    constructor
    · exact fun h => ⟨_, h⟩
    · rintro ⟨c, hc⟩
      rw [median_const hl hc]; exact hc
  · unfold sampleSd
    rw [Real.sqrt_eq_zero (hvar.1 l hl)]
    exact hvar.2.2 l hl

/-! ### Bifurcating trees -/

open MathlibExt.Biology.Phylogenetics.TreeCount

-- The rooted tree of a planar rooted binary tree.
@[nolint docBlame]
def ofPlaneTree {α : Type*} : PlaneTree α → RTree
  | .leaf _ => node []
  | .node l r => node [ofPlaneTree l, ofPlaneTree r]

-- The quadratic Colless index: the sum of the squared balance values.
@[nolint docBlame]
def quadCollessIndex {α : Type*} (t : PlaneTree α) : ℕ := (t.balanceValues.map fun b => b ^ 2).sum

private theorem quadCollessIndex_node {α : Type*} (l r : PlaneTree α) :
    quadCollessIndex (.node l r) =
      quadCollessIndex l + quadCollessIndex r + Nat.dist l.leaves.card r.leaves.card ^ 2 := by
  simp [quadCollessIndex, PlaneTree.balanceValues, Multiset.map_add, Multiset.sum_add, add_comm]

private theorem cast_dist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (by
      have : (a : ℝ) ≤ b := by exact_mod_cast h
      linarith)]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (by
      have : (b : ℝ) ≤ a := by exact_mod_cast h
      linarith)]

private theorem fSize_ofPlaneTree {α : Type*} (f : ℕ → ℝ) :
    ∀ t : PlaneTree α, fSize f (ofPlaneTree t) = (f 0 + f 2) * t.leaves.card - f 2
  | .leaf _ => by simp [ofPlaneTree, fSize_node, PlaneTree.leaves]
  | .node l r => by
    rw [ofPlaneTree, fSize_node]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two, Fin.isValue,
      Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_one, List.getElem_cons_succ]
    rw [fSize_ofPlaneTree f l, fSize_ofPlaneTree f r]
    simp only [PlaneTree.leaves, Multiset.card_add, Nat.cast_add]
    ring

private theorem collessLike_ofPlaneTree_node {α : Type*} (D : List ℝ → ℝ) (f : ℕ → ℝ)
    (l r : PlaneTree α) :
    collessLike D f (ofPlaneTree (.node l r)) =
      D [fSize f (ofPlaneTree l), fSize f (ofPlaneTree r)] + collessLike D f (ofPlaneTree l) +
        collessLike D f (ofPlaneTree r) := by
  rw [ofPlaneTree, collessLike_node]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, OfNat.ofNat_ne_zero, ↓reduceIte,
    Fin.sum_univ_two, List.ofFn_succ, List.ofFn_zero]
  simp only [Fin.isValue, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero,
    Fin.succ_zero_eq_one, Fin.val_one, List.getElem_cons_succ]
  ring

private theorem collessLike_ofPlaneTree_abs {α : Type*} {D : List ℝ → ℝ} {a : ℝ}
    (hD : ∀ x y, D [x, y] = a * |x - y|) (f : ℕ → ℝ) (hf : 0 ≤ f 0 + f 2) :
    ∀ t : PlaneTree α, collessLike D f (ofPlaneTree t) = a * (f 0 + f 2) * t.collessIndex
  | .leaf _ => by simp [ofPlaneTree, collessLike_node]
  | .node l r => by
    rw [collessLike_ofPlaneTree_node, hD, fSize_ofPlaneTree, fSize_ofPlaneTree,
      collessLike_ofPlaneTree_abs hD f hf l, collessLike_ofPlaneTree_abs hD f hf r,
      PlaneTree.collessIndex_node]
    push_cast
    rw [cast_dist, show (f 0 + f 2) * (l.leaves.card : ℝ) - f 2 -
      ((f 0 + f 2) * r.leaves.card - f 2) = (f 0 + f 2) * ((l.leaves.card : ℝ) - r.leaves.card) by
      ring, abs_mul, abs_of_nonneg hf]
    ring

private theorem collessLike_ofPlaneTree_sq {α : Type*} {D : List ℝ → ℝ}
    (hD : ∀ x y, D [x, y] = (x - y) ^ 2 / 2) (f : ℕ → ℝ) :
    ∀ t : PlaneTree α,
      collessLike D f (ofPlaneTree t) = (f 0 + f 2) ^ 2 / 2 * quadCollessIndex t
  | .leaf _ => by simp [ofPlaneTree, collessLike_node, quadCollessIndex, PlaneTree.balanceValues]
  | .node l r => by
    rw [collessLike_ofPlaneTree_node, hD, fSize_ofPlaneTree, fSize_ofPlaneTree,
      collessLike_ofPlaneTree_sq hD f l, collessLike_ofPlaneTree_sq hD f r, quadCollessIndex_node]
    push_cast
    rw [cast_dist, sq_abs]
    ring

private theorem median_pair (x y : ℝ) : median [x, y] = (x + y) / 2 := by
  have hs : ([x, y].mergeSort fun a b => decide (a ≤ b)) = if x ≤ y then [x, y] else [y, x] := by
    simp
  unfold median
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod, zero_ne_one,
    ↓reduceIte, Nat.reduceDiv, Nat.sub_self]
  rw [hs]
  split_ifs
  · simp
  · simp only [List.getD_cons_zero, List.getD_cons_succ]; ring

private theorem mdm_pair (x y : ℝ) : mdm [x, y] = 1 / 2 * |x - y| := by
  unfold mdm
  rw [median_pair]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat]
  rw [show x - (x + y) / 2 = (x - y) / 2 by ring, show y - (x + y) / 2 = -((x - y) / 2) by ring,
    abs_neg, abs_div, abs_two]
  ring

private theorem sampleVar_pair (x y : ℝ) : sampleVar [x, y] = (x - y) ^ 2 / 2 := by
  unfold sampleVar mean
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat]
  ring

private theorem sampleSd_pair (x y : ℝ) : sampleSd [x, y] = 1 / √2 * |x - y| := by
  unfold sampleSd
  rw [sampleVar_pair, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs]
  ring

/-- **Colless-like indices of bifurcating trees.** A rooted binary tree $t$ is a leaf or an internal
node with two subtrees; its internal nodes have out-degree $2$. For a node $v$ of $t$ let
$\kappa(v)$ be the number of leaves of the subtree rooted at $v$ ($1$ for a leaf), and let

$$C(t) = \sum_{v} |\kappa(v_1) - \kappa(v_2)|, \qquad
C^{(2)}(t) = \sum_{v} (\kappa(v_1) - \kappa(v_2))^2$$

be the Colless index and the quadratic Colless index of $t$, the sums over the internal nodes $v$ of
$t$ with children $v_1, v_2$. For a function $f : \mathbb N \to \mathbb R$, the $f$-size
$\delta_f(s) = \sum_w f(\deg w)$ of a tree $s$ sums $f$ over the out-degrees of its nodes $w$, and
for a function $D$ from the finite lists of reals to $\mathbb R$ the Colless-like index $C_{D,f}(t)$
is the sum, over the internal nodes $v$ of $t$ with children $v_1, v_2$, of
$D(\delta_f(t_{v_1}), \delta_f(t_{v_2}))$, where $t_u$ is the subtree rooted at $u$. For a non-empty
list $x = (x_1, \dots, x_k)$ of reals with mean $\bar x$ and median $\operatorname{Median}(x)$ (the
middle entry of the sorted list, or the average of its two middle entries when $k$ is even), let
$\mathrm{MDM}(x) = \frac{1}{k}\sum_{i=1}^k |x_i - \operatorname{Median}(x)|$,
$\mathrm{var}(x) = \frac{1}{k-1}\sum_{i=1}^k (x_i - \bar x)^2$ for $k \ge 2$ and $0$ for $k = 1$,
and $\mathrm{sd}(x) = \sqrt{\mathrm{var}(x)}$. If $f(0) + f(2) \ge 0$, then

$$C_{\mathrm{MDM},f}(t) = \frac{f(0) + f(2)}{2}\, C(t), \qquad
C_{\mathrm{sd},f}(t) = \frac{f(0) + f(2)}{\sqrt 2}\, C(t), \qquad
C_{\mathrm{var},f}(t) = \frac{(f(0) + f(2))^2}{2}\, C^{(2)}(t).$$

Source: A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating
trees", PLOS ONE 13(9) (2018), e0203401, section "Colless-like indices", Propositions 6 and 7, which
are stated there for bifurcating trees and functions $f : \mathbb N \to \mathbb R_{\ge 0}$; here
$f$ is any function $\mathbb N \to \mathbb R$ with $f(0) + f(2) \ge 0$. -/
theorem collessLike_ofPlaneTree {α : Type*} (f : ℕ → ℝ) (hf : 0 ≤ f 0 + f 2) (t : PlaneTree α) :
    collessLike mdm f (ofPlaneTree t) = (f 0 + f 2) / 2 * t.collessIndex ∧
      collessLike sampleSd f (ofPlaneTree t) = (f 0 + f 2) / √2 * t.collessIndex ∧
      collessLike sampleVar f (ofPlaneTree t) = (f 0 + f 2) ^ 2 / 2 * quadCollessIndex t := by
  refine ⟨?_, ?_, collessLike_ofPlaneTree_sq sampleVar_pair f t⟩
  · rw [collessLike_ofPlaneTree_abs mdm_pair f hf t]; ring
  · rw [collessLike_ofPlaneTree_abs sampleSd_pair f hf t]; ring

/-! ### Fully symmetric trees and their level degrees -/

-- The fully symmetric tree whose nodes at depth `j` all have `s[j]` children.
@[nolint docBlame]
def fs : List ℕ → RTree
  | [] => node []
  | n :: s => node (List.replicate n (fs s))

private theorem fSize_fs (f : ℕ → ℝ) (n : ℕ) (s : List ℕ) :
    fSize f (fs (n :: s)) = f n + n * fSize f (fs s) := by
  rw [fs, fSize_node]
  simp only [List.length_replicate, Fin.getElem_fin, List.getElem_replicate, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem exists_iso_fs : ∀ T : RTree, NoUnary T → FullySymmetric T →
    ∃ s : List ℕ, (∀ n ∈ s, 2 ≤ n) ∧ Iso T (fs s)
  | node ts, hn, hf => by
    obtain ⟨hn1, hnc⟩ := noUnary_node.1 hn
    obtain ⟨hfc, hiso⟩ := fullySymmetric_node.1 hf
    by_cases h0 : ts.length = 0
    · refine ⟨[], by simp, ?_⟩
      rw [List.length_eq_zero_iff] at h0
      subst h0
      exact Iso.refl _
    · have hpos : 0 < ts.length := Nat.pos_of_ne_zero h0
      obtain ⟨s0, hs0, hiso0⟩ := exists_iso_fs ts[(⟨0, hpos⟩ : Fin ts.length)] (hnc _) (hfc _)
      refine ⟨ts.length :: s0, ?_, ?_⟩
      · intro n hn'
        rcases List.mem_cons.1 hn' with rfl | h
        · omega
        · exact hs0 n h
      · rw [fs]
        refine iso_node.2 ⟨finCongr (by simp), fun i => ?_⟩
        simp only [Fin.getElem_fin, finCongr_apply, Fin.val_cast, List.getElem_replicate]
        exact (hiso i ⟨0, hpos⟩).trans hiso0
termination_by T => sizeOf T
decreasing_by exact sizeOf_getElem_lt ts _

/-! ### The profile of a level-degree sequence -/

-- `mu s e` sums, over the depths `j` with `s[j] = e`, the number of nodes at depth `j`.
private def mu : List ℕ → ℕ → ℕ
  | [], _ => 0
  | n :: s, e => (if e = n then 1 else 0) + n * mu s e

private theorem mu_snoc (e m : ℕ) : ∀ s : List ℕ,
    mu (s ++ [m]) e = mu s e + if e = m then s.prod else 0
  | [] => by simp [mu]
  | n :: s => by
    simp only [List.cons_append, mu, mu_snoc e m s, List.prod_cons]
    split_ifs <;> ring

private theorem mu_add_one_le (e : ℕ) : ∀ s : List ℕ, (∀ n ∈ s, 2 ≤ n) → mu s e + 1 ≤ s.prod
  | [], _ => by simp [mu]
  | n :: s, h => by
    have hn : 2 ≤ n := h n List.mem_cons_self
    have ih := mu_add_one_le e s fun k hk => h k (List.mem_cons_of_mem n hk)
    simp only [mu, List.prod_cons]
    have : (if e = n then 1 else 0) ≤ 1 := by split_ifs <;> omega
    nlinarith

private theorem eq_of_mu_eq_of_prod_eq : ∀ (k : ℕ) (s s' : List ℕ), s.length + s'.length ≤ k →
    (∀ n ∈ s, 2 ≤ n) → (∀ n ∈ s', 2 ≤ n) → (∀ e, mu s e = mu s' e) → s.prod = s'.prod → s = s'
  | 0, s, s', hk, _, _, _, _ => by
    have h1 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : s' = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h1, h2]
  | k + 1, s, s', hk, h, h', hmu, hprod => by
    obtain rfl | ⟨p, m, rfl⟩ := List.eq_nil_or_concat s <;>
      obtain rfl | ⟨p', m', rfl⟩ := List.eq_nil_or_concat s' <;>
      simp only [List.concat_eq_append] at *
    · exfalso
      have := hmu m'
      rw [mu_snoc] at this
      have hp' : 1 ≤ p'.prod := Nat.one_le_iff_ne_zero.2 (List.prod_ne_zero (fun h0 =>
        by have := h' 0 (List.mem_append_left _ h0); omega))
      simp only [ite_true, mu] at this
      omega
    · exfalso
      have := hmu m
      rw [mu_snoc] at this
      have hp : 1 ≤ p.prod := Nat.one_le_iff_ne_zero.2 (List.prod_ne_zero (fun h0 =>
        by have := h 0 (List.mem_append_left _ h0); omega))
      simp only [ite_true, mu] at this
      omega
    · have hp : ∀ n ∈ p, 2 ≤ n := fun n hn => h n (List.mem_append_left _ hn)
      have hp' : ∀ n ∈ p', 2 ≤ n := fun n hn => h' n (List.mem_append_left _ hn)
      have hm : 2 ≤ m := h m (List.mem_append_right _ (List.mem_singleton_self _))
      have hm' : 2 ≤ m' := h' m' (List.mem_append_right _ (List.mem_singleton_self _))
      have hmm : m = m' := by
        by_contra hne
        have e1 := hmu m
        have e2 := hmu m'
        rw [mu_snoc, mu_snoc] at e1 e2
        simp only [hne, Ne.symm hne, ↓reduceIte, add_zero] at e1 e2
        have b1 := mu_add_one_le m p' hp'
        have b2 := mu_add_one_le m' p hp
        omega
      subst hmm
      rw [List.prod_append, List.prod_append] at hprod
      simp only [List.prod_singleton] at hprod
      have hpp : p.prod = p'.prod := Nat.eq_of_mul_eq_mul_right (by omega) hprod
      have hmu' : ∀ e, mu p e = mu p' e := by
        intro e
        have := hmu e
        rw [mu_snoc, mu_snoc, hpp] at this
        omega
      have := eq_of_mu_eq_of_prod_eq k p p' (by simp at hk; omega) hp hp' hmu' hpp
      rw [this]

private theorem mu_zero : ∀ s : List ℕ, (∀ n ∈ s, 1 ≤ n) → mu s 0 = 0
  | [], _ => rfl
  | n :: s, h => by
    have hn : 1 ≤ n := h n List.mem_cons_self
    simp only [mu, mu_zero s fun k hk => h k (List.mem_cons_of_mem n hk), mul_zero, add_zero]
    split_ifs <;> omega

/-! ### The polynomials of the two weight functions -/

open Polynomial

-- For `f(n) = e^n`, the `f`-size of a fully symmetric tree is the value at `e` of this polynomial.
private noncomputable def pexp : List ℕ → ℤ[X]
  | [] => 1
  | n :: s => X ^ n + C (n : ℤ) * pexp s

-- For `f(n) = ln(n + e)`, the exponential of the `f`-size of a fully symmetric tree is the value at
-- `e` of this polynomial.
private noncomputable def plog : List ℕ → ℤ[X]
  | [] => X
  | n :: s => (X + C (n : ℤ)) * plog s ^ n

private theorem coeff_pexp {e : ℕ} (he : 1 ≤ e) : ∀ s : List ℕ, (pexp s).coeff e = mu s e
  | [] => by simp [pexp, mu, coeff_one]; omega
  | n :: s => by
    simp only [pexp, mu, coeff_add, coeff_X_pow, coeff_C_mul, coeff_pexp he s]
    split_ifs <;> push_cast <;> ring

private theorem coeff_zero_pexp : ∀ s : List ℕ, (∀ n ∈ s, 1 ≤ n) → (pexp s).coeff 0 = s.prod
  | [], _ => by simp [pexp]
  | n :: s, h => by
    have hn : 1 ≤ n := h n List.mem_cons_self
    simp only [pexp, coeff_add, coeff_X_pow, coeff_C_mul,
      coeff_zero_pexp s fun k hk => h k (List.mem_cons_of_mem n hk), List.prod_cons]
    simp only [(show (0 : ℕ) ≠ n by omega), ↓reduceIte]
    push_cast; ring

private theorem plog_ne_zero : ∀ s : List ℕ, plog s ≠ 0
  | [] => X_ne_zero
  | n :: s => by
    rw [plog]
    refine mul_ne_zero ?_ (pow_ne_zero _ (plog_ne_zero s))
    rw [← sub_neg_eq_add, ← C_neg]
    exact X_sub_C_ne_zero _

private theorem rootMultiplicity_pow {p : ℤ[X]} (hp : p ≠ 0) (a : ℤ) :
    ∀ k : ℕ, rootMultiplicity a (p ^ k) = k * rootMultiplicity a p
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp),
      rootMultiplicity_pow hp a k]
    ring

private theorem rootMultiplicity_X_add_C (a n : ℤ) :
    rootMultiplicity a (X + C n) = if a = -n then 1 else 0 := by
  classical
  rw [← sub_neg_eq_add, ← C_neg, rootMultiplicity_X_sub_C]

private theorem rootMultiplicity_plog {e : ℕ} (he : 1 ≤ e) :
    ∀ s : List ℕ, rootMultiplicity (-(e : ℤ)) (plog s) = mu s e
  | [] => by
    simp only [plog, mu]
    apply rootMultiplicity_eq_zero
    simp only [IsRoot.def, eval_X]
    omega
  | n :: s => by
    have hX : (X + C (n : ℤ)) ≠ 0 := by
      rw [← sub_neg_eq_add, ← C_neg]; exact X_sub_C_ne_zero _
    rw [plog, rootMultiplicity_mul (mul_ne_zero hX (pow_ne_zero _ (plog_ne_zero s))),
      rootMultiplicity_X_add_C, rootMultiplicity_pow (plog_ne_zero s), rootMultiplicity_plog he s,
      mu]
    simp only [neg_inj, Nat.cast_inj]

private theorem rootMultiplicity_zero_plog :
    ∀ s : List ℕ, (∀ n ∈ s, 1 ≤ n) → rootMultiplicity 0 (plog s) = s.prod
  | [], _ => by
    simp only [plog, List.prod_nil]
    have := rootMultiplicity_X_sub_C_self (x := (0 : ℤ))
    simpa using this
  | n :: s, h => by
    have hn : 1 ≤ n := h n List.mem_cons_self
    have hX : (X + C (n : ℤ)) ≠ 0 := by
      rw [← sub_neg_eq_add, ← C_neg]; exact X_sub_C_ne_zero _
    rw [plog, rootMultiplicity_mul (mul_ne_zero hX (pow_ne_zero _ (plog_ne_zero s))),
      rootMultiplicity_X_add_C, rootMultiplicity_pow (plog_ne_zero s),
      rootMultiplicity_zero_plog s fun k hk => h k (List.mem_cons_of_mem n hk), List.prod_cons]
    simp only [(show (0 : ℤ) ≠ -(n : ℤ) by omega), ↓reduceIte]
    ring

private theorem aeval_pexp : ∀ s : List ℕ,
    aeval (Real.exp 1) (pexp s) = fSize (fun n => Real.exp n) (fs s)
  | [] => by simp [pexp, fs, fSize_node]
  | n :: s => by
    rw [fSize_fs, ← aeval_pexp s, pexp]
    simp only [map_add, map_pow, aeval_X, map_mul, map_natCast]
    rw [← Real.exp_nat_mul, mul_one]

private theorem aeval_plog : ∀ s : List ℕ,
    aeval (Real.exp 1) (plog s) = Real.exp (fSize (fun n => Real.log (n + Real.exp 1)) (fs s))
  | [] => by simp [plog, fs, fSize_node]
  | n :: s => by
    rw [fSize_fs, Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, ← aeval_plog s,
      plog]
    simp only [map_mul, map_add, aeval_X, map_natCast, map_pow]
    ring

-- `e` is transcendental (Hermite–Lindemann), so its values separate integer polynomials.
private theorem eq_of_aeval_exp_one_eq {P Q : ℤ[X]}
    (h : aeval (Real.exp 1) P = aeval (Real.exp 1) Q) : P = Q := by
  by_contra hne
  have halg : IsAlgebraic ℤ (Real.exp 1) :=
    ⟨P - Q, sub_ne_zero.2 hne, by rw [map_sub, h, sub_self]⟩
  have h1 : IsAlgebraic ℤ (algebraMap ℝ ℂ (Real.exp 1)) := IsAlgebraic.algebraMap halg
  have h2 : algebraMap ℝ ℂ (Real.exp 1) = Complex.exp 1 := by
    rw [Complex.coe_algebraMap, Complex.ofReal_exp, Complex.ofReal_one]
  rw [h2] at h1
  exact MathlibExt.NumberTheory.LindemannWanted.hermite_lindemann 1 one_ne_zero isAlgebraic_one
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mp h1)

/-- **The Colless-like indices of $f(n) = e^n$ are sound.** A rooted tree here is a node with a
finite list of children, each of them a rooted tree; a leaf is a node without children, an internal
node is one with children, and the out-degree $\deg v$ of a node $v$ is its number of children. Two
trees are isomorphic when some bijection between the children of their roots matches each child with
an isomorphic one. Let $\mathcal T^*$ be the set of the trees without nodes of out-degree $1$. For a
function $f : \mathbb N \to \mathbb R$, the $f$-size of a tree $T$ is
$\delta_f(T) = \sum_{v} f(\deg v)$, the sum over the nodes $v$ of $T$. A dissimilarity is a function
$D$ from the finite lists of reals to $\mathbb R$ that is nonnegative on the non-empty lists, does
not change when the entries of a list are permuted, and vanishes on a non-empty list exactly when
its entries are all equal. For a function $D$ from the finite lists of reals to $\mathbb R$, the
Colless-like index $C_{D,f}(T)$ is the sum, over the internal nodes $v$ of $T$ with children
$v_1, \dots, v_k$, of the balance value $D(\delta_f(T_{v_1}), \dots, \delta_f(T_{v_k}))$, where
$T_u$ is the subtree rooted at $u$. A tree is fully symmetric when, at each of its nodes, the
subtrees rooted at the children are pairwise isomorphic, and $C_{D,f}$ is sound when every
$T \in \mathcal T^*$ has $C_{D,f}(T) = 0$ exactly when it is fully symmetric. For $f(n) = e^n$ and
every dissimilarity $D$, the index $C_{D,f}$ is sound.

Source: A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating
trees", PLOS ONE 13(9) (2018), e0203401, section "Sound Colless-like indices", Proposition 16, which
is stated there for every dissimilarity. -/
theorem isSound_exp {D : List ℝ → ℝ} (hD : IsDissimilarity D) :
    IsSound D (fun n => Real.exp n) := by
  rw [isSound_iff hD]
  intro T₁ T₂ hn₁ hn₂ hf₁ hf₂ hni heq
  obtain ⟨s₁, hs₁, hi₁⟩ := exists_iso_fs T₁ hn₁ hf₁
  obtain ⟨s₂, hs₂, hi₂⟩ := exists_iso_fs T₂ hn₂ hf₂
  rw [fSize_iso _ hi₁, fSize_iso _ hi₂, ← aeval_pexp, ← aeval_pexp] at heq
  have hP := eq_of_aeval_exp_one_eq heq
  have h1 : ∀ n ∈ s₁, 1 ≤ n := fun n hn => by have := hs₁ n hn; omega
  have h2 : ∀ n ∈ s₂, 1 ≤ n := fun n hn => by have := hs₂ n hn; omega
  have hmu : ∀ e, mu s₁ e = mu s₂ e := by
    intro e
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [mu_zero s₁ h1, mu_zero s₂ h2]
    · have := congrArg (fun P => P.coeff e) hP
      simp only [coeff_pexp he] at this
      exact_mod_cast this
  have hprod : s₁.prod = s₂.prod := by
    have := congrArg (fun P => P.coeff 0) hP
    simp only [coeff_zero_pexp s₁ h1, coeff_zero_pexp s₂ h2] at this
    exact_mod_cast this
  have hs := eq_of_mu_eq_of_prod_eq _ s₁ s₂ le_rfl hs₁ hs₂ hmu hprod
  subst hs
  exact hni (hi₁.trans hi₂.symm)

/-- **The Colless-like indices of $f(n) = \ln(n + e)$ are sound.** A rooted tree here is a node with
a finite list of children, each of them a rooted tree; a leaf is a node without children, an
internal node is one with children, and the out-degree $\deg v$ of a node $v$ is its number of
children. Two trees are isomorphic when some bijection between the children of their roots matches
each child with an isomorphic one. Let $\mathcal T^*$ be the set of the trees without nodes of
out-degree $1$. For a function $f : \mathbb N \to \mathbb R$, the $f$-size of a tree $T$ is
$\delta_f(T) = \sum_{v} f(\deg v)$, the sum over the nodes $v$ of $T$. A dissimilarity is a function
$D$ from the finite lists of reals to $\mathbb R$ that is nonnegative on the non-empty lists, does
not change when the entries of a list are permuted, and vanishes on a non-empty list exactly when
its entries are all equal. For a function $D$ from the finite lists of reals to $\mathbb R$, the
Colless-like index $C_{D,f}(T)$ is the sum, over the internal nodes $v$ of $T$ with children
$v_1, \dots, v_k$, of the balance value $D(\delta_f(T_{v_1}), \dots, \delta_f(T_{v_k}))$, where
$T_u$ is the subtree rooted at $u$. A tree is fully symmetric when, at each of its nodes, the
subtrees rooted at the children are pairwise isomorphic, and $C_{D,f}$ is sound when every
$T \in \mathcal T^*$ has $C_{D,f}(T) = 0$ exactly when it is fully symmetric. For
$f(n) = \ln(n + e)$ and every dissimilarity $D$, the index $C_{D,f}$ is sound.

Source: A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating
trees", PLOS ONE 13(9) (2018), e0203401, section "Sound Colless-like indices", Proposition 17, which
is stated there for every dissimilarity. -/
theorem isSound_log {D : List ℝ → ℝ} (hD : IsDissimilarity D) :
    IsSound D (fun n => Real.log (n + Real.exp 1)) := by
  rw [isSound_iff hD]
  intro T₁ T₂ hn₁ hn₂ hf₁ hf₂ hni heq
  obtain ⟨s₁, hs₁, hi₁⟩ := exists_iso_fs T₁ hn₁ hf₁
  obtain ⟨s₂, hs₂, hi₂⟩ := exists_iso_fs T₂ hn₂ hf₂
  rw [fSize_iso _ hi₁, fSize_iso _ hi₂] at heq
  have heq' := congrArg Real.exp heq
  rw [← aeval_plog, ← aeval_plog] at heq'
  have hP := eq_of_aeval_exp_one_eq heq'
  have h1 : ∀ n ∈ s₁, 1 ≤ n := fun n hn => by have := hs₁ n hn; omega
  have h2 : ∀ n ∈ s₂, 1 ≤ n := fun n hn => by have := hs₂ n hn; omega
  have hmu : ∀ e, mu s₁ e = mu s₂ e := by
    intro e
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [mu_zero s₁ h1, mu_zero s₂ h2]
    · rw [← rootMultiplicity_plog he, ← rootMultiplicity_plog he, hP]
  have hprod : s₁.prod = s₂.prod := by
    rw [← rootMultiplicity_zero_plog s₁ h1, ← rootMultiplicity_zero_plog s₂ h2, hP]
  have hs := eq_of_mu_eq_of_prod_eq _ s₁ s₂ le_rfl hs₁ hs₂ hmu hprod
  subst hs
  exact hni (hi₁.trans hi₂.symm)

end Domains.Biology.Phylogenetics.CollessLikeIndices
