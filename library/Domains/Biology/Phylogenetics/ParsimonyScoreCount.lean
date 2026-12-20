/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
public import MathlibExt.Combinatorics.SimpleGraph.MengerEdge
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
import MathlibExt.NumberTheory.Recurrences.GFPFibSumChoose

/-! # Number of binary characters with parsimony score `k` on a binary tree

Let `T : UnrootedBinaryTree X` be a binary phylogenetic tree on the taxa `X`, with `n = |X|`
leaves. A binary character is a map `f : X → Bool`; the states `a` and `b` are `false` and
`true`. Its parsimony score `l(f, T)` is the least number of edges whose endpoints get different
states under an extension of `f` to all vertices of `T`. This is the existing
`charLength T.G (fun x => T.label x) f`, built from `IsExtension` and `changeNumber`, as
`StateConcatenation` uses it. For a taxon `x₀`, the alignment `A_k(T)` (`inducedAlignment T x₀ k`)
is the set of characters with `f x₀ = false` and score `k`.

## Main definitions

* `inducedAlignment`: the alignment `A_k(T)`, the characters with `f x₀ = false` and score `k`.
* `StatePath`: a path of `T` from the leaf of a taxon in state `false` to the leaf of a taxon in
  state `true`.

## Main results

* `card_inducedAlignment_and_charLength_eq_max`: **Steel's count**: for `1 ≤ k` and `2 k ≤ n`,
  `|A_k(T)| = (2 n - 3 k) / k · C(n - k - 1, k - 1) · 2 ^ (k - 1)`; `|A_1(T)|` is the number of
  edges of `T`, which is `2 n - 3`; and **the Menger characterization**: `l(f, T)` is the largest
  number of pairwise edge-disjoint paths of `T` (`StatePath`), each joining a leaf in state `false`
  to a leaf in state `true`.

The three parts are also stated separately, as `card_inducedAlignment`, `card_inducedAlignment_one`
and `charLength_eq_max_statePaths`.

## Proof

The paper cited below quotes these results without proof, so the following argument is derived
here. Root `T` at the leaf of `x₀`. An extension with root state `false` is determined by its
changed edges, each named by its endpoint farther from the root, and its state at a vertex is the
parity of the changed edges on the path from the root. So the score of `f` is the least number of
clusters seen from `x₀` (`clusterSet T x₀`) whose sum modulo two is the set of taxa in state
`true`. These clusters form a binary hierarchy (`isBinaryHierarchy_clusterSet`). Splitting a
cluster into its two children gives Fitch's recursion for the two least costs of a cluster, with
its edge to the parent in state `false` or `true`. The generating polynomials of the three classes
of subsets that this recursion distinguishes (Fitch root sets `{a}`, `{a, b}` and `{b}`) then
follow the recursion of the Fibonacci polynomials in `2 X`
(`generalizedFibonacciPolynomial 0 1 1 (2 * X)`), so they depend only on the size of the cluster,
and their coefficients, read off the binomial expansion `gfp_fib_eq_sum_choose`, give the count.
The Menger characterization follows from the edge form of Menger's theorem (`menger_edge_max_min`)
on the tree with a source joined to the leaves in state `false` and a sink joined to the leaves in
state `true`.

## References

* [M. Fischer, *Defining binary phylogenetic trees using parsimony*
  (§2.1, §2.2)][fischer2022defining]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.ParsimonyScoreCount

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
open Finset

variable {X : Type}

/-! ### Definitions -/

section Definitions

variable [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X)

/-- **The alignment induced by a tree and a parsimony score.** Let $T$ be a binary phylogenetic
$X$-tree: a finite tree whose leaves (vertices of degree one) are labeled bijectively by the finite
set $X$ and whose other vertices have degree three. Let the two character states $a$ and $b$ be the
Boolean values false and true. For a binary character $f : X \to \{a, b\}$, an extension of $f$
assigns a state to every vertex of $T$ and agrees with $f$ at the leaf of every taxon; its changing
number is the number of edges of $T$ whose endpoints get different states; and the parsimony score
$l(f, T)$ is the least changing number of an extension of $f$. For a taxon $x_0 \in X$ and
$k \in \mathbb{N}$, the alignment $A_k(T)$ is the set of binary characters $f$ with $f(x_0) = a$
and $l(f, T) = k$.

Source: [M. Fischer, *Defining binary phylogenetic trees using parsimony*
(§2.1, normalized there by $f(1) = a$)][fischer2022defining]. -/
noncomputable def inducedAlignment (x₀ : X) (k : ℕ) : Finset (X → Bool) :=
  open Classical in
  univ.filter fun f => f x₀ = false ∧ charLength T.G (fun x => (T.label x : T.V)) f = k

/-- **Paths joining the two states.** Let $T$ be a binary phylogenetic $X$-tree (a finite tree
whose leaves, the vertices of degree one, are labeled bijectively by the finite set $X$, and whose
other vertices have degree three) and $f : X \to \{a, b\}$ a binary character, the states $a$ and
$b$ being the Boolean values false and true. A path joining the two states is a path of $T$ (a walk
with no repeated vertex) from the leaf of a taxon $x$ with $f(x) = a$ to the leaf of a taxon $y$
with $f(y) = b$, recorded with the taxa $x$ and $y$.

Source: [M. Fischer, *Defining binary phylogenetic trees using parsimony*
(§2.2, Proposition 1)][fischer2022defining]. -/
structure StatePath (f : X → Bool) where
  /-- The taxon at the start of the path, in state `false`. -/
  start : X
  /-- The taxon at the end of the path, in state `true`. -/
  finish : X
  /-- The start is in state `false`. -/
  start_state : f start = false
  /-- The end is in state `true`. -/
  finish_state : f finish = true
  /-- The path, from the leaf of `start` to the leaf of `finish`. -/
  path : T.G.Path (T.label start) (T.label finish)

end Definitions

/-! ### Extensions and the parsimony score -/

section Score

variable (T : UnrootedBinaryTree X)

/-- Every binary character has an extension. -/
private theorem exists_isExtension (f : X → Bool) :
    ∃ g : T.V → Bool, IsExtension (fun x => (T.label x : T.V)) f g := by
  classical
  refine ⟨fun v => if h : T.G.degree v = 1 then f (T.label.symm ⟨v, h⟩) else false, fun x => ?_⟩
  simp [(T.label x).2]

/-- The score is attained by an extension. -/
private theorem exists_changeNumber_eq (f : X → Bool) :
    ∃ g : T.V → Bool, IsExtension (fun x => (T.label x : T.V)) f g ∧
      changeNumber T.G g = charLength T.G (fun x => (T.label x : T.V)) f := by
  obtain ⟨g, hg⟩ := exists_isExtension T f
  obtain ⟨σ, hσ, he⟩ := Nat.sInf_mem (s := {c | ∃ σ : T.V → Bool,
    IsExtension (fun x => (T.label x : T.V)) f σ ∧ changeNumber T.G σ = c}) ⟨_, g, hg, rfl⟩
  exact ⟨σ, hσ, he⟩

open Classical in
/-- The changing number, with the tree's own decidable adjacency. -/
private theorem changeNumber_eq (g : T.V → Bool) :
    changeNumber T.G g = (T.G.edgeFinset.filter (Changed g)).card := by
  unfold changeNumber
  convert rfl

/-- The score is at most the changing number of every extension. -/
private theorem charLength_le_changeNumber {f : X → Bool} {g : T.V → Bool}
    (hg : IsExtension (fun x => (T.label x : T.V)) f g) :
    charLength T.G (fun x => (T.label x : T.V)) f ≤ changeNumber T.G g :=
  Nat.sInf_le ⟨g, hg, rfl⟩

end Score

/-! ### The tree rooted at a leaf -/

section Rooted

variable (T : UnrootedBinaryTree X)

/-- `v` lies on the path from the root `r` to `w`. -/
private def IsAnc (r v w : T.V) : Prop :=
  T.G.dist r v + T.G.dist v w = T.G.dist r w

private noncomputable instance instDecidableIsAnc (r v w : T.V) : Decidable (IsAnc T r v w) :=
  inferInstanceAs (Decidable (_ = _))

/-- `p` is the neighbor of `w` one step closer to the root `r`. -/
private def IsParent (r w p : T.V) : Prop :=
  T.G.Adj w p ∧ T.G.dist r p + 1 = T.G.dist r w

variable {T}

private theorem isParent_unique {r w p₁ p₂ : T.V} (h₁ : IsParent T r w p₁)
    (h₂ : IsParent T r w p₂) : p₁ = p₂ := by
  obtain ⟨q₁, hq₁⟩ := T.isTree.connected.exists_walk_length_eq_dist r p₁
  obtain ⟨q₂, hq₂⟩ := T.isTree.connected.exists_walk_length_eq_dist r p₂
  have hp₁ : (q₁.concat h₁.1.symm).IsPath :=
    (q₁.concat h₁.1.symm).isPath_of_length_eq_dist (by simp [hq₁, h₁.2])
  have hp₂ : (q₂.concat h₂.1.symm).IsPath :=
    (q₂.concat h₂.1.symm).isPath_of_length_eq_dist (by simp [hq₂, h₂.2])
  have := (T.isTree.isAcyclic.subsingleton_path r w).elim ⟨_, hp₁⟩ ⟨_, hp₂⟩
  obtain ⟨hv, -⟩ := SimpleGraph.Walk.concat_inj (congrArg Subtype.val this)
  exact hv

private theorem exists_isParent {r w : T.V} (hw : w ≠ r) : ∃ p, IsParent T r w p :=
  SimpleGraph.exists_parent T.isTree.connected hw

/-- A chosen parent of every vertex other than the root (the root is its own). -/
private noncomputable def par (r w : T.V) : T.V := by
  classical
  exact if h : w = r then r else Classical.choose (exists_isParent (T := T) h)

private theorem isParent_par {r w : T.V} (hw : w ≠ r) : IsParent T r w (par r w) := by
  unfold par
  split_ifs with h
  · exact absurd h hw
  · exact Classical.choose_spec (exists_isParent (T := T) h)

private theorem par_eq {r w p : T.V} (h : IsParent T r w p) : par r w = p := by
  have hw : w ≠ r := by
    rintro rfl
    have := h.2
    simp at this
  exact isParent_unique (isParent_par hw) h

private theorem isAnc_root_iff {r v : T.V} : IsAnc T r v r ↔ v = r := by
  unfold IsAnc
  constructor
  · intro h
    rw [SimpleGraph.dist_self] at h
    have h0 : T.G.dist r v = 0 := by omega
    exact ((T.isTree.connected.preconnected r v).dist_eq_zero_iff.mp h0).symm
  · rintro rfl
    simp

/-- The vertices on the path from the root to `w` are `w` and those on the path to its parent. -/
private theorem isAnc_iff_of_isParent {r w p : T.V} (h : IsParent T r w p) (v : T.V) :
    IsAnc T r v w ↔ v = w ∨ IsAnc T r v p := by
  have hc := T.isTree.connected
  have hpw : T.G.dist p w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.1.symm
  unfold IsAnc
  constructor
  · intro hv
    by_cases hvw : v = w
    · exact Or.inl hvw
    right
    obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist w v
    cases q with
    | nil => exact absurd rfl hvw
    | cons hu q' =>
      rename_i u
      have hq' : T.G.dist u v ≤ q'.length := SimpleGraph.dist_le q'
      simp only [SimpleGraph.Walk.length_cons] at hq
      have h1 : T.G.dist r u ≤ T.G.dist r v + T.G.dist v u := hc.dist_triangle
      have h2 : T.G.dist r w ≤ T.G.dist r u + T.G.dist u w := hc.dist_triangle
      have huw : T.G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hu.symm
      have e1 : T.G.dist v u = T.G.dist u v := SimpleGraph.dist_comm
      have e2 : T.G.dist v w = T.G.dist w v := SimpleGraph.dist_comm
      have hpar : IsParent T r w u := ⟨hu, by omega⟩
      have hup := isParent_unique hpar h
      subst hup
      have h3 : T.G.dist r u ≤ T.G.dist r v + T.G.dist v u := hc.dist_triangle
      omega
  · rintro (rfl | hv)
    · simp
    · have h1 : T.G.dist v w ≤ T.G.dist v p + T.G.dist p w := hc.dist_triangle
      have h2 : T.G.dist r w ≤ T.G.dist r v + T.G.dist v w := hc.dist_triangle
      have := h.2
      omega

private theorem not_isAnc_of_isParent {r w p : T.V} (h : IsParent T r w p) : ¬ IsAnc T r w p := by
  unfold IsAnc
  have hpw : T.G.dist w p = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.1
  have := h.2
  omega

open Classical in
/-- The changing number counts, for each changed edge, its endpoint farther from the root. -/
private theorem changeNumber_eq_card (r : T.V) (g : T.V → Bool) :
    changeNumber T.G g = (univ.filter fun w => w ≠ r ∧ g w ≠ g (par r w)).card := by
  rw [changeNumber_eq]
  symm
  refine Finset.card_bij (fun w _ => s(w, par r w)) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨(isParent_par hw.1).1, hw.2⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [mem_filter, mem_univ, true_and] at hw₁ hw₂
    rcases Sym2.eq_iff.mp heq with ⟨h, -⟩ | ⟨h₁, h₂⟩
    · exact h
    · have a₁ := (isParent_par hw₁.1).2
      have a₂ := (isParent_par hw₂.1).2
      rw [h₂] at a₁
      rw [← h₁] at a₂
      omega
  · intro e he
    simp only [mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨he, hch⟩ := he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Changed, Sym2.lift_mk] at hch
      rw [SimpleGraph.mem_edgeSet] at he
      rcases T.isTree.dist_eq_dist_add_one_of_adj r he with h | h
      · have hp : IsParent T r u v := ⟨he, h.symm⟩
        have hur : u ≠ r := by
          rintro rfl
          simp at h
        refine ⟨u, by simp [hur, par_eq hp, hch], by rw [par_eq hp]⟩
      · have hp : IsParent T r v u := ⟨he.symm, h.symm⟩
        have hvr : v ≠ r := by
          rintro rfl
          simp at h
        refine ⟨v, by simp [hvr, par_eq hp, Ne.symm hch], by rw [par_eq hp, Sym2.eq_swap]⟩

/-! ### Labelings as sums of edge flips -/

/-- The number, modulo two, of the vertices of `E` on the path from the root `r` to `w`. -/
private noncomputable def parity (r : T.V) (E : Finset T.V) (w : T.V) : ZMod 2 :=
  ∑ v ∈ E, if IsAnc T r v w then 1 else 0

open Classical in
private theorem parity_of_isParent {r w p : T.V} (h : IsParent T r w p) (E : Finset T.V) :
    parity r E w = parity r E p + if w ∈ E then 1 else 0 := by
  have key : ∀ v, (if IsAnc T r v w then (1 : ZMod 2) else 0) =
      (if IsAnc T r v p then 1 else 0) + if v = w then 1 else 0 := by
    intro v
    by_cases hvw : v = w
    · subst hvw
      have h1 : IsAnc T r v v := by simp [IsAnc]
      simp [h1, not_isAnc_of_isParent h]
    · have h1 : IsAnc T r v w ↔ IsAnc T r v p := by
        rw [isAnc_iff_of_isParent h v]
        simp [hvw]
      simp [h1, hvw]
  unfold parity
  rw [Finset.sum_congr rfl fun v _ => key v, Finset.sum_add_distrib, Finset.sum_ite_eq']

private theorem parity_root (r : T.V) {E : Finset T.V} (hr : r ∉ E) : parity r E r = 0 := by
  unfold parity
  refine Finset.sum_eq_zero fun v hv => ?_
  have : ¬ IsAnc T r v r := by
    rw [isAnc_root_iff]
    rintro rfl
    exact hr hv
  simp [this]

/-- Read in `ZMod 2`, a Boolean is the other one plus one exactly when they differ. -/
private theorem toNat_cast_eq_add {a b : Bool} :
    (a.toNat : ZMod 2) = b.toNat + if a ≠ b then 1 else 0 := by
  cases a <;> cases b <;> decide

open Classical in
/-- The edges changed by a labeling with root state `false`, read off as flips: the state of every
vertex is the parity of the changed edges on its path to the root. -/
private theorem toNat_cast_eq_parity (r : T.V) {g : T.V → Bool} (hg : g r = false) (w : T.V) :
    ((g w).toNat : ZMod 2) = parity r (univ.filter fun v => v ≠ r ∧ g v ≠ g (par r v)) w := by
  induction h : T.G.dist r w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : w = r
    · subst hw
      rw [parity_root, hg]
      · rfl
      · simp
    · have hp := isParent_par (T := T) hw
      rw [parity_of_isParent hp, ← ih _ (by have := hp.2; omega) _ rfl,
        toNat_cast_eq_add (a := g w) (b := g (par r w))]
      congr 1
      simp [hw]

open Classical in
/-- Flipping the states along the edges above the vertices of `E` (not containing the root)
changes exactly those edges. -/
private theorem changeNumber_flip (r : T.V) {E : Finset T.V} (hr : r ∉ E) :
    changeNumber T.G (fun w => decide (parity r E w = 1)) = E.card := by
  rw [changeNumber_eq_card r]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hw, hne⟩
    rw [parity_of_isParent (isParent_par hw)] at hne
    by_contra hwE
    simp [hwE] at hne
  · intro hw
    have hwr : w ≠ r := fun h => hr (h ▸ hw)
    refine ⟨hwr, ?_⟩
    rw [parity_of_isParent (isParent_par hwr)]
    simp only [hw, ite_true]
    generalize parity r E (par r w) = z
    revert z
    decide

end Rooted

/-! ### Sums of sets modulo two -/

section SumsTo

variable {α : Type*} [DecidableEq α]

/-- The family `F` of sets sums to `Y` modulo two: every point lies in an odd number of members of
`F` exactly when it lies in `Y`. -/
private def SumsTo (F : Finset (Finset α)) (Y : Finset α) : Prop :=
  ∀ x, (∑ B ∈ F, if x ∈ B then (1 : ZMod 2) else 0) = if x ∈ Y then 1 else 0

/-- The least number of members of `H` whose sum modulo two (symmetric difference) is `Y`. -/
private noncomputable def clusterLen (H : Finset (Finset α)) (Y : Finset α) : ℕ :=
  sInf {k | ∃ F ⊆ H, F.card = k ∧ SumsTo F Y}

end SumsTo

/-! ### Least cluster sums in a binary hierarchy -/

section Hierarchy

variable {α : Type*} [DecidableEq α] {S : Finset α} {H : Finset (Finset α)}

/-- The members of `H` contained in `C`. -/
private def below (H : Finset (Finset α)) (C : Finset α) : Finset (Finset α) :=
  H.filter (· ⊆ C)

/-- The least number of members of `H` inside `C` summing to `Y` modulo two. -/
private noncomputable def lenIn (H : Finset (Finset α)) (C Y : Finset α) : ℕ :=
  clusterLen (below H C) Y

private theorem sumsTo_image_singleton (Y : Finset α) : SumsTo (Y.image ({·})) Y := by
  intro x
  rw [sum_image fun a _ b _ h => Finset.singleton_injective h]
  simp only [mem_singleton]
  rw [sum_ite_eq]

private theorem lenIn_le {C Y : Finset α} {F : Finset (Finset α)} (hF : F ⊆ below H C)
    (hs : SumsTo F Y) : lenIn H C Y ≤ F.card :=
  Nat.sInf_le ⟨F, hF, rfl, hs⟩

private theorem exists_lenIn (hH : IsBinaryHierarchy S H) {C Y : Finset α} (hC : C ∈ H)
    (hY : Y ⊆ C) : ∃ F ⊆ below H C, F.card = lenIn H C Y ∧ SumsTo F Y := by
  have hsub : Y.image ({·}) ⊆ below H C := by
    intro B hB
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hB
    exact mem_filter.mpr ⟨hH.2.2.1 y ((hH.2.1 C hC).2 (hY hy)), singleton_subset_iff.mpr (hY hy)⟩
  obtain ⟨F, h1, h2, h3⟩ := Nat.sInf_mem (s := {k | ∃ F ⊆ below H C, F.card = k ∧ SumsTo F Y})
    ⟨_, _, hsub, rfl, sumsTo_image_singleton Y⟩
  exact ⟨F, h1, h2, h3⟩

private theorem mem_below_self {C : Finset α} (hC : C ∈ H) : C ∈ below H C :=
  mem_filter.mpr ⟨hC, subset_refl C⟩

/-- Complementing inside `C` costs at most the member `C` itself. -/
private theorem lenIn_sdiff_le (hH : IsBinaryHierarchy S H) {C Y : Finset α} (hC : C ∈ H)
    (hY : Y ⊆ C) : lenIn H C (C \ Y) ≤ lenIn H C Y + 1 := by
  obtain ⟨F, hF, hcard, hs⟩ := exists_lenIn hH hC hY
  by_cases hCF : C ∈ F
  · refine (lenIn_le (F := F.erase C) ((erase_subset _ _).trans hF) fun x => ?_).trans ?_
    · have h := hs x
      rw [← add_sum_erase _ _ hCF] at h
      generalize (∑ B ∈ F.erase C, if x ∈ B then (1 : ZMod 2) else 0) = z at h ⊢
      have hYC : x ∈ Y → x ∈ C := fun h => hY h
      by_cases hxC : x ∈ C <;> by_cases hxY : x ∈ Y <;>
        [skip; skip; exact absurd (hYC hxY) hxC; skip] <;>
        rcases (show ∀ w : ZMod 2, w = 0 ∨ w = 1 by decide) z with rfl | rfl <;>
        simp only [hxC, hxY, mem_sdiff, not_true_eq_false, not_false_eq_true, and_true,
          and_false, ite_true, ite_false] at h ⊢ <;> revert h <;> decide
    · rw [card_erase_of_mem hCF]
      omega
  · refine (lenIn_le (F := insert C F) (insert_subset (mem_below_self hC) hF)
      fun x => ?_).trans ?_
    · have h := hs x
      rw [sum_insert hCF]
      generalize (∑ B ∈ F, if x ∈ B then (1 : ZMod 2) else 0) = z at h ⊢
      have hYC : x ∈ Y → x ∈ C := fun h => hY h
      by_cases hxC : x ∈ C <;> by_cases hxY : x ∈ Y <;>
        [skip; skip; exact absurd (hYC hxY) hxC; skip] <;>
        rcases (show ∀ w : ZMod 2, w = 0 ∨ w = 1 by decide) z with rfl | rfl <;>
        simp only [hxC, hxY, mem_sdiff, not_true_eq_false, not_false_eq_true, and_true,
          and_false, ite_true, ite_false] at h ⊢ <;> revert h <;> decide
    · rw [card_insert_of_notMem hCF]
      omega

/-- A member of a binary hierarchy inside `C = D₁ ∪ D₂`, other than `C`, lies inside `D₁` or inside
`D₂`. -/
private theorem subset_or_subset (hH : IsBinaryHierarchy S H) {C D₁ D₂ B : Finset α}
    (h₁ : D₁ ∈ H) (h₂ : D₂ ∈ H) (hd : Disjoint D₁ D₂) (hu : D₁ ∪ D₂ = C)
    (hB : B ∈ H) (hBC : B ⊆ C) (hne : B ≠ C) : B ⊆ D₁ ∨ B ⊆ D₂ := by
  -- If `B` meets `Dᵢ`, it lies inside `Dᵢ`, the other part being `Dⱼ`.
  have key : ∀ {Dᵢ Dⱼ : Finset α}, Dᵢ ∈ H → Dⱼ ∈ H → Disjoint Dᵢ Dⱼ → Dᵢ ∪ Dⱼ = C →
      ∀ b ∈ B, b ∈ Dᵢ → B ⊆ Dᵢ := by
    intro Dᵢ Dⱼ hi hj hdij huij b hb hbi
    rcases hH.2.2.2.1 B hB Dᵢ hi with hsub | hsup | hdis
    · exact hsub
    · rcases hH.2.2.2.1 B hB Dⱼ hj with hsub2 | hsup2 | hdis2
      · exfalso
        obtain ⟨d, hdi⟩ := (hH.2.1 Dᵢ hi).1
        exact disjoint_left.mp hdij hdi (hsub2 (hsup hdi))
      · exfalso
        apply hne
        refine subset_antisymm hBC ?_
        rw [← huij]
        exact union_subset hsup hsup2
      · intro y hy
        have hyC := hBC hy
        rw [← huij, mem_union] at hyC
        exact hyC.resolve_right fun h => disjoint_left.mp hdis2 hy h
    · exact absurd hbi (disjoint_left.mp hdis hb)
  obtain ⟨b, hb⟩ := (hH.2.1 B hB).1
  have hbC := hBC hb
  rw [← hu, mem_union] at hbC
  rcases hbC with hb₁ | hb₂
  · exact Or.inl (key h₁ h₂ hd hu b hb hb₁)
  · exact Or.inr (key h₂ h₁ hd.symm (by rw [union_comm]; exact hu) b hb hb₂)

private theorem sum_eq_zero_of_notMem {F : Finset (Finset α)} {D : Finset α}
    (hF : ∀ B ∈ F, B ⊆ D) {x : α} (hx : x ∉ D) :
    (∑ B ∈ F, if x ∈ B then (1 : ZMod 2) else 0) = 0 :=
  sum_eq_zero fun B hB => by
    have : x ∉ B := fun h => hx (hF B hB h)
    simp [this]

/-- **The recursion of least cluster sums.** For `C = D₁ ∪ D₂` split into two disjoint members of
a binary hierarchy and `Y ⊆ C`, either the member `C` is not used, and `Y` splits into its parts
inside `D₁` and `D₂`, or `C` is used once, and the parts are complemented. -/
private theorem lenIn_eq_min (hH : IsBinaryHierarchy S H) {C D₁ D₂ Y : Finset α} (hC : C ∈ H)
    (h₁ : D₁ ∈ H) (h₂ : D₂ ∈ H) (hd : Disjoint D₁ D₂) (hu : D₁ ∪ D₂ = C) (hY : Y ⊆ C) :
    lenIn H C Y = min (lenIn H D₁ (Y ∩ D₁) + lenIn H D₂ (Y ∩ D₂))
      (1 + lenIn H D₁ (D₁ \ Y) + lenIn H D₂ (D₂ \ Y)) := by
  have hne : ∀ B ∈ H, B.Nonempty := fun B hB => (hH.2.1 B hB).1
  have hsub₁ : D₁ ⊆ C := hu ▸ subset_union_left
  have hsub₂ : D₂ ⊆ C := hu ▸ subset_union_right
  have hbelow : ∀ {D}, D ⊆ C → below H D ⊆ below H C := fun hD B hB => by
    rw [below, mem_filter] at hB ⊢
    exact ⟨hB.1, hB.2.trans hD⟩
  have hdisj : Disjoint (below H D₁) (below H D₂) := by
    rw [disjoint_left]
    intro B hB₁ hB₂
    rw [below, mem_filter] at hB₁ hB₂
    obtain ⟨b, hb⟩ := hne B hB₁.1
    exact disjoint_left.mp hd (hB₁.2 hb) (hB₂.2 hb)
  have hCnot : ∀ {Dᵢ Dⱼ : Finset α}, Dⱼ ∈ H → Disjoint Dᵢ Dⱼ → Dᵢ ∪ Dⱼ = C → ¬ C ⊆ Dᵢ := by
    intro Dᵢ Dⱼ hj hdij huij hCD
    obtain ⟨d, hdj⟩ := hne Dⱼ hj
    exact disjoint_left.mp hdij (hCD (huij ▸ mem_union_right _ hdj)) hdj
  have hC₁ : ¬ C ⊆ D₁ := hCnot h₂ hd hu
  have hC₂ : ¬ C ⊆ D₂ := hCnot h₁ hd.symm (by rw [union_comm]; exact hu)
  have hYx : ∀ x, x ∈ Y → x ∈ D₁ ∨ x ∈ D₂ := fun x hx => by
    have := hY hx
    rwa [← hu, mem_union] at this
  have hnot₂ : ∀ x, x ∈ D₁ → x ∉ D₂ := fun x h h' => disjoint_left.mp hd h h'
  apply le_antisymm
  · apply le_min
    · obtain ⟨F₁, hF₁, hc₁, hs₁⟩ := exists_lenIn hH h₁ (inter_subset_right (s₁ := Y))
      obtain ⟨F₂, hF₂, hc₂, hs₂⟩ := exists_lenIn hH h₂ (inter_subset_right (s₁ := Y))
      have hF : Disjoint F₁ F₂ := hdisj.mono hF₁ hF₂
      refine (lenIn_le (union_subset (hF₁.trans (hbelow hsub₁)) (hF₂.trans (hbelow hsub₂)))
        fun x => ?_).trans ?_
      · rw [sum_union hF, hs₁ x, hs₂ x]
        by_cases hx₁ : x ∈ D₁
        · simp [hx₁, hnot₂ x hx₁]
        · by_cases hx₂ : x ∈ D₂
          · simp [hx₁, hx₂]
          · have hxY : x ∉ Y := fun h => (hYx x h).elim hx₁ hx₂
            simp [hx₁, hx₂, hxY]
      · rw [card_union_of_disjoint hF, hc₁, hc₂]
    · obtain ⟨G₁, hG₁, hc₁, hs₁⟩ := exists_lenIn hH h₁ (sdiff_subset (s := D₁) (t := Y))
      obtain ⟨G₂, hG₂, hc₂, hs₂⟩ := exists_lenIn hH h₂ (sdiff_subset (s := D₂) (t := Y))
      have hG : Disjoint G₁ G₂ := hdisj.mono hG₁ hG₂
      have hCG : C ∉ G₁ ∪ G₂ := by
        rw [mem_union]
        rintro (h | h)
        · exact hC₁ (mem_filter.mp (hG₁ h)).2
        · exact hC₂ (mem_filter.mp (hG₂ h)).2
      refine (lenIn_le (insert_subset (mem_below_self hC)
        (union_subset (hG₁.trans (hbelow hsub₁)) (hG₂.trans (hbelow hsub₂)))) fun x => ?_).trans ?_
      · rw [sum_insert hCG, sum_union hG, hs₁ x, hs₂ x]
        by_cases hx₁ : x ∈ D₁
        · have hxC : x ∈ C := hsub₁ hx₁
          by_cases hxY : x ∈ Y
          · simp [hx₁, hnot₂ x hx₁, hxC, hxY]
          · simp [hx₁, hnot₂ x hx₁, hxC, hxY, CharTwo.add_self_eq_zero]
        · by_cases hx₂ : x ∈ D₂
          · have hxC : x ∈ C := hsub₂ hx₂
            by_cases hxY : x ∈ Y
            · simp [hx₁, hx₂, hxC, hxY]
            · simp [hx₁, hx₂, hxC, hxY, CharTwo.add_self_eq_zero]
          · have hxY : x ∉ Y := fun h => (hYx x h).elim hx₁ hx₂
            have hxC : x ∉ C := by rw [← hu, mem_union]; tauto
            simp [hx₁, hx₂, hxY, hxC]
      · rw [card_insert_of_notMem hCG, card_union_of_disjoint hG, hc₁, hc₂]
        omega
  · obtain ⟨F, hF, hc, hs⟩ := exists_lenIn hH hC hY
    set F₁ := F.filter (· ⊆ D₁) with hF₁
    set F₂ := F.filter (· ⊆ D₂) with hF₂
    have hF₁b : F₁ ⊆ below H D₁ := fun B hB => by
      rw [hF₁, mem_filter] at hB
      exact mem_filter.mpr ⟨(mem_filter.mp (hF hB.1)).1, hB.2⟩
    have hF₂b : F₂ ⊆ below H D₂ := fun B hB => by
      rw [hF₂, mem_filter] at hB
      exact mem_filter.mpr ⟨(mem_filter.mp (hF hB.1)).1, hB.2⟩
    have hF₁₂ : Disjoint F₁ F₂ := hdisj.mono hF₁b hF₂b
    have herase : F.erase C = F₁ ∪ F₂ := by
      ext B
      rw [mem_erase, mem_union, hF₁, hF₂, mem_filter, mem_filter]
      constructor
      · rintro ⟨hBC, hBF⟩
        have hB := mem_filter.mp (hF hBF)
        rcases subset_or_subset hH h₁ h₂ hd hu hB.1 hB.2 hBC with h | h
        · exact Or.inl ⟨hBF, h⟩
        · exact Or.inr ⟨hBF, h⟩
      · rintro (⟨hBF, h⟩ | ⟨hBF, h⟩)
        · exact ⟨fun hBC => hC₁ (hBC ▸ h), hBF⟩
        · exact ⟨fun hBC => hC₂ (hBC ▸ h), hBF⟩
    have hz₁ : ∀ x, x ∉ D₁ → (∑ B ∈ F₁, if x ∈ B then (1 : ZMod 2) else 0) = 0 :=
      fun x hx => sum_eq_zero_of_notMem (fun B hB => (mem_filter.mp hB).2) hx
    have hz₂ : ∀ x, x ∉ D₂ → (∑ B ∈ F₂, if x ∈ B then (1 : ZMod 2) else 0) = 0 :=
      fun x hx => sum_eq_zero_of_notMem (fun B hB => (mem_filter.mp hB).2) hx
    by_cases hCF : C ∈ F
    · -- `C` is used: the parts are complemented.
      have hsum : ∀ x, (if x ∈ C then (1 : ZMod 2) else 0) +
          ((∑ B ∈ F₁, if x ∈ B then (1 : ZMod 2) else 0) +
            ∑ B ∈ F₂, if x ∈ B then (1 : ZMod 2) else 0) = if x ∈ Y then 1 else 0 := by
        intro x
        have he := add_sum_erase F (fun B => if x ∈ B then (1 : ZMod 2) else 0) hCF
        rw [← sum_union hF₁₂, ← herase, he]
        exact hs x
      have hs₁ : SumsTo F₁ (D₁ \ Y) := by
        intro x
        by_cases hx₁ : x ∈ D₁
        · have h := hsum x
          rw [hz₂ x (hnot₂ x hx₁)] at h
          simp only [hsub₁ hx₁, ite_true] at h
          generalize (∑ B ∈ F₁, if x ∈ B then (1 : ZMod 2) else 0) = z at h ⊢
          by_cases hxY : x ∈ Y <;>
            rcases (show ∀ w : ZMod 2, w = 0 ∨ w = 1 by decide) z with rfl | rfl <;>
            simp only [hxY, hx₁, mem_sdiff, not_true_eq_false, not_false_eq_true, and_true,
              and_false, ite_true, ite_false] at h ⊢ <;> revert h <;> decide
        · rw [hz₁ x hx₁]
          simp [hx₁]
      have hs₂ : SumsTo F₂ (D₂ \ Y) := by
        intro x
        by_cases hx₂ : x ∈ D₂
        · have hx₁ : x ∉ D₁ := fun h => hnot₂ x h hx₂
          have h := hsum x
          rw [hz₁ x hx₁] at h
          simp only [hsub₂ hx₂, ite_true] at h
          generalize (∑ B ∈ F₂, if x ∈ B then (1 : ZMod 2) else 0) = z at h ⊢
          by_cases hxY : x ∈ Y <;>
            rcases (show ∀ w : ZMod 2, w = 0 ∨ w = 1 by decide) z with rfl | rfl <;>
            simp only [hxY, hx₂, mem_sdiff, not_true_eq_false, not_false_eq_true, and_true,
              and_false, ite_true, ite_false] at h ⊢ <;> revert h <;> decide
        · rw [hz₂ x hx₂]
          simp [hx₂]
      have hcard : F.card = 1 + F₁.card + F₂.card := by
        rw [← card_erase_add_one hCF, herase, card_union_of_disjoint hF₁₂]
        omega
      refine min_le_of_right_le ?_
      rw [← hc, hcard]
      have := lenIn_le hF₁b hs₁
      have := lenIn_le hF₂b hs₂
      omega
    · -- `C` is not used: `Y` splits into its parts.
      have hsum : ∀ x, ((∑ B ∈ F₁, if x ∈ B then (1 : ZMod 2) else 0) +
            ∑ B ∈ F₂, if x ∈ B then (1 : ZMod 2) else 0) = if x ∈ Y then 1 else 0 := by
        intro x
        rw [← sum_union hF₁₂, ← herase, erase_eq_of_notMem hCF]
        exact hs x
      have hs₁ : SumsTo F₁ (Y ∩ D₁) := by
        intro x
        by_cases hx₁ : x ∈ D₁
        · have h := hsum x
          rw [hz₂ x (hnot₂ x hx₁), add_zero] at h
          rw [h]
          simp [hx₁]
        · rw [hz₁ x hx₁]
          simp [hx₁]
      have hs₂ : SumsTo F₂ (Y ∩ D₂) := by
        intro x
        by_cases hx₂ : x ∈ D₂
        · have hx₁ : x ∉ D₁ := fun h => hnot₂ x h hx₂
          have h := hsum x
          rw [hz₁ x hx₁, zero_add] at h
          rw [h]
          simp [hx₂]
        · rw [hz₂ x hx₂]
          simp [hx₂]
      have hcard : F.card = F₁.card + F₂.card := by
        rw [← erase_eq_of_notMem hCF, herase, card_union_of_disjoint hF₁₂]
      refine min_le_of_left_le ?_
      rw [← hc, hcard]
      exact add_le_add (lenIn_le hF₁b hs₁) (lenIn_le hF₂b hs₂)

end Hierarchy

/-! ### Counting by generating polynomials -/

section Counting

open Polynomial

variable {α : Type*} [DecidableEq α] {S : Finset α} {H : Finset (Finset α)}

open MetaMathlibExt

-- The Fibonacci polynomials in `2X`: the generalized Fibonacci polynomials with initial terms `0`
-- and `1` and recurrence `fibP (n + 2) = 1 · fibP (n + 1) + 2 X · fibP n`.
local notation "fibP" => generalizedFibonacciPolynomial 0 1 1 (2 * Polynomial.X)

private theorem fibP_two : fibP 2 = 1 := by
  simp

/-- The addition formula of the Fibonacci polynomials. -/
private theorem fibP_add (a b : ℕ) :
    fibP (a + b + 1) = fibP (a + 1) * fibP (b + 1) + 2 * Polynomial.X * fibP a * fibP b := by
  induction b using Nat.twoStepInduction with
  | zero => simp
  | one => rw [generalizedFibonacciPolynomial_add_two, fibP_two]; simp
  | more n ih₁ ih₂ =>
    rw [show a + (n + 2) + 1 = a + n + 1 + 2 by omega, generalizedFibonacciPolynomial_add_two,
      show a + n + 1 + 1 = a + (n + 1) + 1 by omega, ih₂, ih₁,
      generalizedFibonacciPolynomial_add_two _ _ _ _ (n + 1),
      generalizedFibonacciPolynomial_add_two _ _ _ _ n]
    ring

/-- The coefficients of the Fibonacci polynomials in `2X`, from their binomial expansion. -/
private theorem coeff_fibP (m k : ℕ) :
    (fibP (m + 1)).coeff k = (((m - k).choose k * 2 ^ k : ℕ) : ℤ) := by
  rw [gfp_fib_eq_sum_choose 1 (2 * Polynomial.X) (Nat.le_add_left 1 m), finsetSum_coeff]
  have hterm : ∀ i, ((((m + 1 - i - 1).choose i : ℕ) : ℤ[X]) * 1 ^ (m + 1 - 2 * i - 1) *
      (2 * Polynomial.X) ^ i).coeff k =
        if k = i then (((m - i).choose i * 2 ^ i : ℕ) : ℤ) else 0 := by
    intro i
    rw [one_pow, mul_one, mul_pow, ← mul_assoc, Nat.sub_right_comm, Nat.add_sub_cancel,
      ← C_eq_natCast, ← C_ofNat, ← C_pow, ← C_mul, coeff_C_mul_X_pow]
    push_cast
    rfl
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : m - k < k)]
    simp

/-- The case split of the recursion for the subsets of type `q = p + 1`. -/
private theorem pointA (p₁ q₁ p₂ q₂ : ℕ)
    (h₁ : q₁ = p₁ + 1 ∨ q₁ = p₁ ∨ p₁ = q₁ + 1) (h₂ : q₂ = p₂ + 1 ∨ q₂ = p₂ ∨ p₂ = q₂ + 1) :
    (if min (q₁ + q₂) (1 + p₁ + p₂) = min (p₁ + p₂) (1 + q₁ + q₂) + 1
      then (Polynomial.X : ℤ[X]) ^ min (p₁ + p₂) (1 + q₁ + q₂) else 0) =
    (if q₁ = p₁ + 1 then Polynomial.X ^ p₁ else 0) *
        (if q₂ = p₂ + 1 then Polynomial.X ^ p₂ else 0) +
      (if q₁ = p₁ + 1 then Polynomial.X ^ p₁ else 0) * (if q₂ = p₂ then Polynomial.X ^ p₂ else 0) +
      (if q₁ = p₁ then Polynomial.X ^ p₁ else 0) *
        (if q₂ = p₂ + 1 then Polynomial.X ^ p₂ else 0) := by
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    simp only [Nat.min_def] <;> split_ifs <;> first | omega | simp [← pow_add]

/-- The case split of the recursion for the subsets of type `q = p`. -/
private theorem pointB (p₁ q₁ p₂ q₂ : ℕ)
    (h₁ : q₁ = p₁ + 1 ∨ q₁ = p₁ ∨ p₁ = q₁ + 1) (h₂ : q₂ = p₂ + 1 ∨ q₂ = p₂ ∨ p₂ = q₂ + 1) :
    (if min (q₁ + q₂) (1 + p₁ + p₂) = min (p₁ + p₂) (1 + q₁ + q₂)
      then (Polynomial.X : ℤ[X]) ^ min (p₁ + p₂) (1 + q₁ + q₂) else 0) =
    (if q₁ = p₁ then Polynomial.X ^ p₁ else 0) * (if q₂ = p₂ then Polynomial.X ^ p₂ else 0) +
      Polynomial.X * ((if q₁ = p₁ + 1 then Polynomial.X ^ p₁ else 0) *
          (if p₂ = q₂ + 1 then Polynomial.X ^ q₂ else 0) +
        (if p₁ = q₁ + 1 then Polynomial.X ^ q₁ else 0) *
          (if q₂ = p₂ + 1 then Polynomial.X ^ p₂ else 0)) := by
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    simp only [Nat.min_def] <;> split_ifs <;>
    first | omega | (simp [← pow_add]; done) | (simp [← pow_add]; ring)

/-- The case split of the recursion for the subsets of type `p = q + 1`. -/
private theorem pointC (p₁ q₁ p₂ q₂ : ℕ)
    (h₁ : q₁ = p₁ + 1 ∨ q₁ = p₁ ∨ p₁ = q₁ + 1) (h₂ : q₂ = p₂ + 1 ∨ q₂ = p₂ ∨ p₂ = q₂ + 1) :
    (if min (p₁ + p₂) (1 + q₁ + q₂) = min (q₁ + q₂) (1 + p₁ + p₂) + 1
      then (Polynomial.X : ℤ[X]) ^ min (q₁ + q₂) (1 + p₁ + p₂) else 0) =
    (if p₁ = q₁ + 1 then Polynomial.X ^ q₁ else 0) *
        (if p₂ = q₂ + 1 then Polynomial.X ^ q₂ else 0) +
      (if p₁ = q₁ + 1 then Polynomial.X ^ q₁ else 0) * (if q₂ = p₂ then Polynomial.X ^ p₂ else 0) +
      (if q₁ = p₁ then Polynomial.X ^ p₁ else 0) *
        (if p₂ = q₂ + 1 then Polynomial.X ^ q₂ else 0) := by
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    simp only [Nat.min_def] <;> split_ifs <;> first | omega | simp [← pow_add]

/-- Subsets of a disjoint union are pairs of subsets. -/
private theorem sum_powerset_union {M : Type*} [AddCommMonoid M] {D₁ D₂ : Finset α}
    (hd : Disjoint D₁ D₂) (φ : Finset α → M) :
    ∑ Y ∈ (D₁ ∪ D₂).powerset, φ Y = ∑ Y₁ ∈ D₁.powerset, ∑ Y₂ ∈ D₂.powerset, φ (Y₁ ∪ Y₂) := by
  rw [← sum_product' (f := fun Y₁ Y₂ => φ (Y₁ ∪ Y₂))]
  refine sum_nbij' (fun Y => (Y ∩ D₁, Y ∩ D₂)) (fun P => P.1 ∪ P.2) ?_ ?_ ?_ ?_ ?_
  · intro Y _
    simp
  · intro P hP
    simp only [mem_product, mem_powerset] at hP ⊢
    exact union_subset_union hP.1 hP.2
  · intro Y hY
    simp only [mem_powerset] at hY
    rw [← inter_union_distrib_left, inter_eq_left.mpr hY]
  · intro P hP
    simp only [mem_product, mem_powerset] at hP
    have h1 : (P.1 ∪ P.2) ∩ D₁ = P.1 := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hP.1,
        disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hP.2), union_empty]
    have h2 : (P.1 ∪ P.2) ∩ D₂ = P.2 := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hP.2,
        disjoint_iff_inter_eq_empty.mp (hd.mono_left hP.1), empty_union]
    simp [h1, h2]
  · intro Y hY
    simp only [mem_powerset] at hY
    rw [← inter_union_distrib_left, inter_eq_left.mpr hY]

/-- The subsets `Y ⊆ C` with `lenIn H C (C \ Y) = lenIn H C Y + 1`, counted by `lenIn H C Y`. -/
private noncomputable def polyA (H : Finset (Finset α)) (C : Finset α) : ℤ[X] :=
  ∑ Y ∈ C.powerset,
    if lenIn H C (C \ Y) = lenIn H C Y + 1 then Polynomial.X ^ lenIn H C Y else 0

/-- The subsets `Y ⊆ C` with `lenIn H C (C \ Y) = lenIn H C Y`, counted by `lenIn H C Y`. -/
private noncomputable def polyB (H : Finset (Finset α)) (C : Finset α) : ℤ[X] :=
  ∑ Y ∈ C.powerset,
    if lenIn H C (C \ Y) = lenIn H C Y then Polynomial.X ^ lenIn H C Y else 0

/-- The subsets `Y ⊆ C` with `lenIn H C Y = lenIn H C (C \ Y) + 1`, counted by
`lenIn H C (C \ Y)`. -/
private noncomputable def polyC (H : Finset (Finset α)) (C : Finset α) : ℤ[X] :=
  ∑ Y ∈ C.powerset,
    if lenIn H C Y = lenIn H C (C \ Y) + 1 then Polynomial.X ^ lenIn H C (C \ Y) else 0

private theorem lenIn_trichotomy (hH : IsBinaryHierarchy S H) {D Y : Finset α} (hD : D ∈ H)
    (hY : Y ⊆ D) : lenIn H D (D \ Y) = lenIn H D Y + 1 ∨ lenIn H D (D \ Y) = lenIn H D Y ∨
      lenIn H D Y = lenIn H D (D \ Y) + 1 := by
  have h1 := lenIn_sdiff_le hH hD hY
  have h2 := lenIn_sdiff_le hH hD (sdiff_subset (s := D) (t := Y))
  rw [Finset.sdiff_sdiff_eq_self hY] at h2
  omega

/-- The two least cluster sums of `Y₁ ∪ Y₂` and of its complement in `C = D₁ ∪ D₂`, from those
of the parts. -/
private theorem lenIn_union (hH : IsBinaryHierarchy S H) {C D₁ D₂ Y₁ Y₂ : Finset α} (hC : C ∈ H)
    (h₁ : D₁ ∈ H) (h₂ : D₂ ∈ H) (hd : Disjoint D₁ D₂) (hu : D₁ ∪ D₂ = C) (hY₁ : Y₁ ⊆ D₁)
    (hY₂ : Y₂ ⊆ D₂) :
    lenIn H C (Y₁ ∪ Y₂) = min (lenIn H D₁ Y₁ + lenIn H D₂ Y₂)
        (1 + lenIn H D₁ (D₁ \ Y₁) + lenIn H D₂ (D₂ \ Y₂)) ∧
      lenIn H C (C \ (Y₁ ∪ Y₂)) = min (lenIn H D₁ (D₁ \ Y₁) + lenIn H D₂ (D₂ \ Y₂))
        (1 + lenIn H D₁ Y₁ + lenIn H D₂ Y₂) := by
  have hYC : Y₁ ∪ Y₂ ⊆ C := hu ▸ union_subset_union hY₁ hY₂
  have hdx : ∀ x, x ∈ D₁ → x ∉ D₂ := fun x h h' => disjoint_left.mp hd h h'
  have e1 : (Y₁ ∪ Y₂) ∩ D₁ = Y₁ := by
    ext x
    have := @hY₁ x; have := @hY₂ x; have := hdx x
    simp only [mem_inter, mem_union]
    tauto
  have e2 : (Y₁ ∪ Y₂) ∩ D₂ = Y₂ := by
    ext x
    have := @hY₁ x; have := @hY₂ x; have := hdx x
    simp only [mem_inter, mem_union]
    tauto
  have e3 : D₁ \ (Y₁ ∪ Y₂) = D₁ \ Y₁ := by
    ext x
    have := @hY₁ x; have := @hY₂ x; have := hdx x
    simp only [mem_sdiff, mem_union]
    tauto
  have e4 : D₂ \ (Y₁ ∪ Y₂) = D₂ \ Y₂ := by
    ext x
    have := @hY₁ x; have := @hY₂ x; have := hdx x
    simp only [mem_sdiff, mem_union]
    tauto
  have e5 : (C \ (Y₁ ∪ Y₂)) ∩ D₁ = D₁ \ Y₁ := by
    ext x
    have := @hY₁ x; have := @hY₂ x; have := hdx x
    simp only [mem_inter, mem_sdiff, mem_union, ← hu]
    tauto
  have e6 : (C \ (Y₁ ∪ Y₂)) ∩ D₂ = D₂ \ Y₂ := by
    ext x
    have := @hY₁ x; have := @hY₂ x; have := hdx x
    simp only [mem_inter, mem_sdiff, mem_union, ← hu]
    tauto
  have e7 : D₁ \ (C \ (Y₁ ∪ Y₂)) = Y₁ := by
    ext x
    have := @hY₁ x; have := @hY₂ x; have := hdx x
    simp only [mem_sdiff, mem_union, ← hu]
    tauto
  have e8 : D₂ \ (C \ (Y₁ ∪ Y₂)) = Y₂ := by
    ext x
    have := @hY₁ x; have := @hY₂ x; have := hdx x
    simp only [mem_sdiff, mem_union, ← hu]
    tauto
  refine ⟨?_, ?_⟩
  · rw [lenIn_eq_min hH hC h₁ h₂ hd hu hYC, e1, e2, e3, e4]
  · rw [lenIn_eq_min hH hC h₁ h₂ hd hu sdiff_subset, e5, e6, e7, e8]

/-- **The recursion of the counting polynomials** for `C = D₁ ∪ D₂` split into two disjoint
members of a binary hierarchy. -/
private theorem polys_rec (hH : IsBinaryHierarchy S H) {C D₁ D₂ : Finset α} (hC : C ∈ H)
    (h₁ : D₁ ∈ H) (h₂ : D₂ ∈ H) (hd : Disjoint D₁ D₂) (hu : D₁ ∪ D₂ = C) :
    polyA H C = polyA H D₁ * polyA H D₂ + polyA H D₁ * polyB H D₂ + polyB H D₁ * polyA H D₂ ∧
    polyB H C = polyB H D₁ * polyB H D₂ +
      Polynomial.X * (polyA H D₁ * polyC H D₂ + polyC H D₁ * polyA H D₂) ∧
    polyC H C = polyC H D₁ * polyC H D₂ + polyC H D₁ * polyB H D₂ + polyB H D₁ * polyC H D₂ := by
  have hP : C.powerset = (D₁ ∪ D₂).powerset := by rw [hu]
  refine ⟨?_, ?_, ?_⟩
  · unfold polyA polyB
    rw [hP, sum_powerset_union hd]
    simp only [sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun Y₁ hY₁ => sum_congr rfl fun Y₂ hY₂ => ?_
    rw [mem_powerset] at hY₁ hY₂
    obtain ⟨k1, k2⟩ := lenIn_union hH hC h₁ h₂ hd hu hY₁ hY₂
    rw [k1, k2]
    exact pointA _ _ _ _ (lenIn_trichotomy hH h₁ hY₁) (lenIn_trichotomy hH h₂ hY₂)
  · unfold polyB polyA polyC
    rw [hP, sum_powerset_union hd]
    simp only [sum_mul_sum]
    simp only [← sum_add_distrib]
    simp only [mul_sum]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun Y₁ hY₁ => sum_congr rfl fun Y₂ hY₂ => ?_
    rw [mem_powerset] at hY₁ hY₂
    obtain ⟨k1, k2⟩ := lenIn_union hH hC h₁ h₂ hd hu hY₁ hY₂
    rw [k1, k2, pointB _ _ _ _ (lenIn_trichotomy hH h₁ hY₁) (lenIn_trichotomy hH h₂ hY₂)]
  · unfold polyC polyB
    rw [hP, sum_powerset_union hd]
    simp only [sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun Y₁ hY₁ => sum_congr rfl fun Y₂ hY₂ => ?_
    rw [mem_powerset] at hY₁ hY₂
    obtain ⟨k1, k2⟩ := lenIn_union hH hC h₁ h₂ hd hu hY₁ hY₂
    rw [k1, k2]
    exact pointC _ _ _ _ (lenIn_trichotomy hH h₁ hY₁) (lenIn_trichotomy hH h₂ hY₂)

/-- On a singleton member, the empty set needs no member and the singleton needs one. -/
private theorem lenIn_singleton (hH : IsBinaryHierarchy S H) {a : α} (ha : {a} ∈ H) :
    lenIn H {a} ∅ = 0 ∧ lenIn H {a} {a} = 1 := by
  have hs0 : SumsTo (∅ : Finset (Finset α)) ∅ := fun x => by simp
  have hs1 : SumsTo ({{a}} : Finset (Finset α)) {a} := fun x => by rw [sum_singleton]
  constructor
  · exact Nat.le_zero.mp ((lenIn_le (empty_subset _) hs0).trans (by rw [card_empty]))
  · apply le_antisymm
    · exact (lenIn_le (singleton_subset_iff.mpr (mem_below_self ha)) hs1).trans
        (by rw [card_singleton])
    · obtain ⟨F, -, hc, hs⟩ := exists_lenIn hH ha (subset_refl _)
      rw [← hc]
      by_contra h0
      have hF : F = ∅ := card_eq_zero.mp (by omega)
      have := hs a
      simp [hF] at this

private theorem powerset_singleton' (a : α) : ({a} : Finset α).powerset = {∅, {a}} := by
  ext Y
  simp [Finset.subset_singleton_iff]

private theorem polys_singleton (hH : IsBinaryHierarchy S H) {a : α} (ha : {a} ∈ H) :
    polyA H {a} = 1 ∧ polyB H {a} = 0 ∧ polyC H {a} = 1 := by
  obtain ⟨h0, h1⟩ := lenIn_singleton hH ha
  have hne : (∅ : Finset α) ∉ ({{a}} : Finset (Finset α)) := by simp
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [polyA, polyB, polyC, powerset_singleton', sum_insert hne, sum_singleton,
      sdiff_empty, Finset.sdiff_self, h0, h1] <;> simp

/-- **The counting polynomials of a member depend only on its size.** -/
private theorem polys_eq (hH : IsBinaryHierarchy S H) {C : Finset α} (hC : C ∈ H) :
    polyA H C = fibP C.card ∧ polyB H C = 2 * Polynomial.X * fibP (C.card - 1) ∧
      polyC H C = fibP C.card := by
  induction h : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    obtain ⟨c, hc⟩ := (hH.2.1 C hC).1
    rcases Nat.lt_or_ge 1 C.card with hlt | hle
    · obtain ⟨D₁, h₁, D₂, h₂, hd, hu⟩ := hH.2.2.2.2 C hC hlt
      have hcard : D₁.card + D₂.card = C.card := by rw [← hu, card_union_of_disjoint hd]
      have hp₁ : 0 < D₁.card := card_pos.mpr (hH.2.1 D₁ h₁).1
      have hp₂ : 0 < D₂.card := card_pos.mpr (hH.2.1 D₂ h₂).1
      obtain ⟨a₁, b₁, c₁⟩ := ih D₁.card (by omega) h₁ rfl
      obtain ⟨a₂, b₂, c₂⟩ := ih D₂.card (by omega) h₂ rfl
      obtain ⟨rA, rB, rC⟩ := polys_rec hH hC h₁ h₂ hd hu
      obtain ⟨m₁, hm₁⟩ : ∃ m, D₁.card = m + 1 := ⟨D₁.card - 1, by omega⟩
      obtain ⟨m₂, hm₂⟩ : ∃ m, D₂.card = m + 1 := ⟨D₂.card - 1, by omega⟩
      rw [← h, ← hcard, hm₁, hm₂]
      rw [hm₁] at a₁ b₁ c₁
      rw [hm₂] at a₂ b₂ c₂
      simp only [Nat.add_sub_cancel] at b₁ b₂
      have eA : fibP (m₁ + 1 + (m₂ + 1)) = fibP (m₁ + 1) * fibP (m₂ + 1) +
          fibP (m₁ + 1) * (2 * Polynomial.X * fibP m₂) +
          2 * Polynomial.X * fibP m₁ * fibP (m₂ + 1) := by
        rw [show m₁ + 1 + (m₂ + 1) = m₁ + (m₂ + 1) + 1 by omega, fibP_add m₁ (m₂ + 1),
          generalizedFibonacciPolynomial_add_two, one_mul]
        ring
      have eB : 2 * Polynomial.X * fibP (m₁ + 1 + (m₂ + 1) - 1) =
          2 * Polynomial.X * fibP m₁ * (2 * Polynomial.X * fibP m₂) +
          Polynomial.X * (fibP (m₁ + 1) * fibP (m₂ + 1) + fibP (m₁ + 1) * fibP (m₂ + 1)) := by
        rw [show m₁ + 1 + (m₂ + 1) - 1 = m₁ + m₂ + 1 by omega, fibP_add m₁ m₂]
        ring
      refine ⟨?_, ?_, ?_⟩
      · rw [rA, a₁, a₂, b₁, b₂, eA]
      · rw [rB, a₁, a₂, b₁, b₂, c₁, c₂, eB]
      · rw [rC, c₁, c₂, b₁, b₂, eA]
    · have h1 : C.card = 1 := le_antisymm hle (card_pos.mpr ⟨c, hc⟩)
      obtain ⟨a, rfl⟩ := card_eq_one.mp h1
      obtain ⟨pa, pb, pc⟩ := polys_singleton hH hC
      rw [← h]
      simp [pa, pb, pc]

/-- The number of subsets of a member `C` with least cluster sum `k ≥ 1`, read off the counting
polynomials. -/
private theorem card_lenIn_eq (hH : IsBinaryHierarchy S H) {C : Finset α} (hC : C ∈ H) {k : ℕ}
    (hk : 1 ≤ k) : ((C.powerset.filter fun Y => lenIn H C Y = k).card : ℤ) =
      (polyA H C).coeff k + (polyB H C).coeff k + (polyC H C).coeff (k - 1) := by
  have hco : ∀ (c : Prop) [Decidable c] (m j : ℕ),
      (if c then (Polynomial.X : ℤ[X]) ^ m else 0).coeff j = if c ∧ j = m then 1 else 0 := by
    intro c _ m j
    by_cases hc : c <;> simp [hc, coeff_X_pow]
  rw [card_filter]
  push_cast
  simp only [polyA, polyB, polyC, finsetSum_coeff, hco, ← sum_add_distrib]
  refine sum_congr rfl fun Y hY => ?_
  rw [mem_powerset] at hY
  have ht := lenIn_trichotomy hH hC hY
  split_ifs <;> omega

end Counting

/-! ### The score as the least number of clusters summing to the character -/

section Clusters

variable [Fintype X] [DecidableEq X] {T : UnrootedBinaryTree X}

private theorem mem_cluster_iff {x₀ x : X} {v : T.V} :
    x ∈ cluster T x₀ v ↔ x ≠ x₀ ∧ IsAnc T (T.label x₀) v (T.label x) := by
  simp [cluster, IsAnc]

/-- Every cluster seen from `x₀` is the cluster of a vertex other than the leaf of `x₀`. -/
private theorem exists_vertex_cluster_eq (x₀ : X) {C : Finset X} (hC : C ∈ clusterSet T x₀) :
    ∃ v : T.V, v ≠ T.label x₀ ∧ cluster T x₀ v = C := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hC
  by_cases hv : v = T.label x₀
  · subst hv
    obtain ⟨u, hu, huniq⟩ :=
      SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (T.label x₀).2
    refine ⟨u, hu.ne.symm, ?_⟩
    ext x
    rw [mem_cluster_iff, mem_cluster_iff]
    refine and_congr_right fun hx => ?_
    have hne : (T.label x₀ : T.V) ≠ T.label x := fun h =>
      hx (T.label.injective (Subtype.ext h)).symm
    obtain ⟨p, hp, hdp⟩ := SimpleGraph.exists_parent T.isTree.connected hne
    have hpu : p = u := huniq p hp
    subst hpu
    have h1 : T.G.dist (T.label x₀) p = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hp
    have e1 : T.G.dist (T.label x) p = T.G.dist p (T.label x) := SimpleGraph.dist_comm
    have e2 : T.G.dist (T.label x) (T.label x₀) = T.G.dist (T.label x₀) (T.label x) :=
      SimpleGraph.dist_comm
    have hanc : IsAnc T (T.label x₀) p (T.label x) := by
      unfold IsAnc
      omega
    have hroot : IsAnc T (T.label x₀) (T.label x₀) (T.label x) := by
      simp [IsAnc]
    exact iff_of_true hanc hroot
  · exact ⟨v, hv, rfl⟩

/-- A family of vertices, read through their clusters, can be replaced by the clusters met an odd
number of times: they are at most as many and have the same sum modulo two. -/
private theorem exists_clusters_of_vertices (x₀ : X) (E : Finset T.V) :
    ∃ F ⊆ clusterSet T x₀, F.card ≤ E.card ∧ ∀ x,
      (∑ C ∈ F, if x ∈ C then (1 : ZMod 2) else 0) =
        ∑ v ∈ E, if x ∈ cluster T x₀ v then 1 else 0 := by
  classical
  set H := clusterSet T x₀
  let cnt : Finset X → ZMod 2 := fun C => ∑ v ∈ E, if cluster T x₀ v = C then 1 else 0
  refine ⟨H.filter fun C => cnt C = 1, filter_subset _ _, ?_, fun x => ?_⟩
  · refine (card_le_card (t := E.image (cluster T x₀)) fun C hC => ?_).trans card_image_le
    rw [mem_filter] at hC
    rw [mem_image]
    by_contra hne
    simp only [not_exists, not_and] at hne
    have : cnt C = 0 := Finset.sum_eq_zero fun v hv => by simp [hne v hv]
    rw [this] at hC
    exact zero_ne_one hC.2
  · have hmem : ∀ v, cluster T x₀ v ∈ H := fun v => mem_image_of_mem _ (mem_univ v)
    calc (∑ C ∈ H.filter fun C => cnt C = 1, if x ∈ C then (1 : ZMod 2) else 0)
        = ∑ C ∈ H, cnt C * if x ∈ C then 1 else 0 := by
          rw [sum_filter]
          refine sum_congr rfl fun C _ => ?_
          by_cases h : cnt C = 1
          · simp [h]
          · have h0 : cnt C = 0 := by
              revert h
              generalize cnt C = z
              revert z
              decide
            simp [h0]
      _ = ∑ v ∈ E, ∑ C ∈ H, (if cluster T x₀ v = C then 1 else 0) * if x ∈ C then 1 else 0 := by
          simp only [cnt, sum_mul]
          exact sum_comm
      _ = ∑ v ∈ E, if x ∈ cluster T x₀ v then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          simp only [ite_mul, one_mul, zero_mul]
          rw [sum_ite_eq]
          simp [hmem v]

open Classical in
/-- **The score as a least number of clusters.** For a character in state `false` at `x₀`, its
score is the least number of clusters seen from the leaf of `x₀` whose sum modulo two is the set
of taxa in state `true`. -/
private theorem charLength_eq_clusterLen (x₀ : X) {f : X → Bool} (hf : f x₀ = false) :
    charLength T.G (fun x => (T.label x : T.V)) f =
      clusterLen (clusterSet T x₀) (Cslib.Bioinformatics.Phylogenetics.Splits.charSplit f) := by
  set r : T.V := (↑(T.label x₀) : T.V) with hr
  set Y := Cslib.Bioinformatics.Phylogenetics.Splits.charSplit f with hY
  have hYmem : ∀ x, x ∈ Y ↔ f x = true := fun x => by
    simp [hY, Cslib.Bioinformatics.Phylogenetics.Splits.charSplit]
  -- An optimal extension gives a family of clusters with as many members as its changes.
  obtain ⟨g, hg, hgl⟩ := exists_changeNumber_eq T f
  have hgr : g r = false := by rw [hr, hg x₀, hf]
  set E := univ.filter fun v => v ≠ r ∧ g v ≠ g (par r v) with hE
  have hrepE : ∀ x, (∑ v ∈ E, if x ∈ cluster T x₀ v then (1 : ZMod 2) else 0) =
      if x ∈ Y then 1 else 0 := by
    intro x
    by_cases hx : x = x₀
    · subst hx
      simp [mem_cluster_iff, hYmem, hf]
    · have hc : ∀ v, (x ∈ cluster T x₀ v ↔ IsAnc T r v (T.label x)) := fun v => by
        rw [mem_cluster_iff]
        simp [hx, hr]
      simp only [hc]
      have hb := toNat_cast_eq_parity r hgr (T.label x)
      unfold parity at hb
      rw [← hE] at hb
      rw [← hb, hg x]
      by_cases hfx : f x = true
      · simp [hfx, hYmem]
      · simp [hfx, hYmem]
  obtain ⟨F, hFH, hFcard, hFrep⟩ := exists_clusters_of_vertices x₀ E
  have hEcard : E.card = charLength T.G (fun x => (T.label x : T.V)) f := by
    rw [← hgl, changeNumber_eq_card r]
  have hmemF : F.card ∈ {k | ∃ F ⊆ clusterSet T x₀, F.card = k ∧ SumsTo F Y} :=
    ⟨F, hFH, rfl, fun x => (hFrep x).trans (hrepE x)⟩
  apply le_antisymm
  · -- A family of clusters gives an extension with at most as many changes.
    obtain ⟨F', hF'H, hF'card, hF'rep⟩ := Nat.sInf_mem ⟨_, hmemF⟩
    let vtx : Finset X → T.V := fun C =>
      if h : ∃ v : T.V, v ≠ r ∧ cluster T x₀ v = C then Classical.choose h else r
    have hvtx : ∀ C ∈ clusterSet T x₀, vtx C ≠ r ∧ cluster T x₀ (vtx C) = C := by
      intro C hC
      have h : ∃ v : T.V, v ≠ r ∧ cluster T x₀ v = C := exists_vertex_cluster_eq x₀ hC
      simp only [vtx, h, dite_true]
      exact Classical.choose_spec h
    have hinj : Set.InjOn vtx F' := fun C₁ h₁ C₂ h₂ he => by
      rw [← (hvtx C₁ (hF'H h₁)).2, ← (hvtx C₂ (hF'H h₂)).2, he]
    set E' := F'.image vtx
    have hrE' : r ∉ E' := by
      rw [mem_image]
      rintro ⟨C, hC, hCr⟩
      exact (hvtx C (hF'H hC)).1 hCr
    have hext : IsExtension (fun x => (T.label x : T.V)) f
        (fun w => decide (parity r E' w = 1)) := by
      intro x
      by_cases hx : x = x₀
      · subst hx
        change decide (parity r E' r = 1) = f x
        simp [parity_root r hrE', hf]
      · have hsum : parity r E' (T.label x) = if x ∈ Y then 1 else 0 := by
          unfold parity
          rw [sum_image hinj, ← hF'rep x]
          refine sum_congr rfl fun C hC => ?_
          have h2 := (hvtx C (hF'H hC)).2
          have : IsAnc T r (vtx C) (T.label x) ↔ x ∈ C := by
            have hm := mem_cluster_iff (T := T) (x₀ := x₀) (x := x) (v := vtx C)
            rw [h2] at hm
            rw [hm]
            simp [hx, hr]
          simp only [this]
        change decide (parity r E' (T.label x) = 1) = f x
        rw [hsum]
        by_cases hfx : f x = true
        · simp [hfx, hYmem]
        · simp [hfx, hYmem]
    calc charLength T.G (fun x => (T.label x : T.V)) f
        ≤ changeNumber T.G (fun w => decide (parity r E' w = 1)) :=
          charLength_le_changeNumber T hext
      _ = E'.card := changeNumber_flip r hrE'
      _ = F'.card := card_image_of_injOn hinj
      _ = _ := hF'card
  · rw [← hEcard]
    exact (Nat.sInf_le hmemF).trans hFcard

end Clusters

/-! ### Steel's count -/

section Count

variable [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X)

/-- Normalized characters correspond to the subsets of the other taxa (those in state `true`), and
the score of a character is the least cluster sum of its subset. -/
private theorem card_inducedAlignment_eq_card (x₀ : X) (k : ℕ) :
    (inducedAlignment T x₀ k).card = ((univ.erase x₀).powerset.filter fun Y =>
      lenIn (clusterSet T x₀) (univ.erase x₀) Y = k).card := by
  classical
  have hH := isBinaryHierarchy_clusterSet T x₀
  have hbelow : below (clusterSet T x₀) (univ.erase x₀) = clusterSet T x₀ :=
    filter_true_of_mem fun C hC => (hH.2.1 C hC).2
  have hlen : ∀ Y, lenIn (clusterSet T x₀) (univ.erase x₀) Y = clusterLen (clusterSet T x₀) Y :=
    fun Y => by rw [lenIn, hbelow]
  have hsplit : ∀ Y : Finset X,
      Cslib.Bioinformatics.Phylogenetics.Splits.charSplit (fun x => decide (x ∈ Y)) = Y := by
    intro Y
    ext x
    simp [Cslib.Bioinformatics.Phylogenetics.Splits.charSplit]
  refine card_nbij' (fun f => Cslib.Bioinformatics.Phylogenetics.Splits.charSplit f)
    (fun Y x => decide (x ∈ Y)) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [inducedAlignment, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq]
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [Cslib.Bioinformatics.Phylogenetics.Splits.charSplit, mem_filter, mem_univ,
        true_and] at hx
      exact mem_erase.mpr ⟨fun h => by rw [h, hf.1] at hx; exact Bool.false_ne_true hx,
        mem_univ x⟩
    · rw [hlen, ← charLength_eq_clusterLen x₀ hf.1, hf.2]
  · intro Y hY
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hY
    simp only [inducedAlignment, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    have hx₀ : x₀ ∉ Y := fun h => (mem_erase.mp (hY.1 h)).1 rfl
    refine ⟨by simp [hx₀], ?_⟩
    rw [charLength_eq_clusterLen x₀ (by simp [hx₀]), hsplit, ← hlen, hY.2]
  · intro f _
    funext x
    simp [Cslib.Bioinformatics.Phylogenetics.Splits.charSplit]
  · intro Y _
    exact hsplit Y

open Polynomial in
-- Steel's count: the first statement of `card_inducedAlignment_and_charLength_eq_max`.
theorem card_inducedAlignment (x₀ : X) {k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ Fintype.card X) :
    ((inducedAlignment T x₀ k).card : ℚ) = (2 * Fintype.card X - 3 * k : ℚ) / k *
      ((Fintype.card X - k - 1).choose (k - 1) : ℕ) * 2 ^ (k - 1) := by
  have hH := isBinaryHierarchy_clusterSet T x₀
  have hS : univ.erase x₀ ∈ clusterSet T x₀ := hH.1
  have hScard : (univ.erase x₀).card = Fintype.card X - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
  obtain ⟨pA, pB, pC⟩ := polys_eq hH hS
  have hc := card_lenIn_eq hH hS hk
  rw [pA, pB, pC, hScard] at hc
  rw [card_inducedAlignment_eq_card, ← Int.cast_natCast (R := ℚ) (Finset.card _), hc]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card X = m + 2 := ⟨Fintype.card X - 2, by omega⟩
  rw [hm] at hkn ⊢
  simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
    show j + 1 - 1 = j by omega]
  rw [coeff_fibP, coeff_fibP,
    show (2 : ℤ[X]) * Polynomial.X * MetaMathlibExt.generalizedFibonacciPolynomial 0 1 1
        (2 * Polynomial.X) m =
      Polynomial.X * (C 2 * MetaMathlibExt.generalizedFibonacciPolynomial 0 1 1
        (2 * Polynomial.X) m) by
      rw [← C_ofNat]; ring, coeff_X_mul, coeff_C_mul]
  rcases m with _ | m
  · have hj : j = 0 := by omega
    subst hj
    norm_num
  · rw [coeff_fibP]
    obtain ⟨a, rfl⟩ : ∃ a, m = a + j := ⟨m - j, by omega⟩
    simp only [show a + j + 1 - (j + 1) = a by omega, show a + j - j = a by omega,
      show a + j + 1 - j = a + 1 by omega, show a + j + 1 + 2 - (j + 1) - 1 = a + 1 by omega]
    have hj : j ≤ a + 1 := by omega
    have hcq : ((a + 1).choose (j + 1) : ℚ) * (j + 1) = (a + 1).choose j * ((a : ℚ) + 1 - j) := by
      have hc := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq (a + 1) j)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj] at hc
      push_cast at hc
      exact hc
    have hpq : (a.choose (j + 1) : ℚ) + a.choose j = (a + 1).choose (j + 1) := by
      exact_mod_cast (by rw [Nat.choose_succ_succ' a j]; ring)
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination (2 ^ (j + 1) * ((j : ℚ) + 1)) * hpq + 2 ^ (j + 1) * hcq

omit [DecidableEq X] in
/-- **Counting by degrees.** A binary tree on `n` taxa has `2 n - 3` edges, and `n ≥ 2`. -/
private theorem card_edgeSet_add_three :
    Nat.card T.G.edgeSet + 3 = 2 * Fintype.card X ∧ 2 ≤ Fintype.card X := by
  classical
  have hdeg := T.G.sum_degrees_eq_twice_card_edges
  have htree := T.isTree.card_edgeFinset
  have hne : Nonempty T.V := T.isTree.connected.nonempty
  have hV : 0 < Fintype.card T.V := Fintype.card_pos
  have hL : (univ.filter fun v : T.V => T.G.degree v = 1).card = Fintype.card X := by
    rw [← Fintype.card_congr T.label.symm, Fintype.card_subtype]
  have hsplit := sum_filter_add_sum_filter_not univ (fun v : T.V => T.G.degree v = 1)
    (fun v => T.G.degree v)
  have h1 : ∑ v ∈ univ.filter (fun v : T.V => T.G.degree v = 1), T.G.degree v =
      (univ.filter fun v : T.V => T.G.degree v = 1).card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun v hv => (mem_filter.mp hv).2
  have h3 : ∑ v ∈ univ.filter (fun v : T.V => ¬ T.G.degree v = 1), T.G.degree v =
      3 * (univ.filter fun v : T.V => ¬ T.G.degree v = 1).card := by
    rw [card_eq_sum_ones, mul_sum]
    exact sum_congr rfl fun v hv => by rw [T.degree_eq_three v (mem_filter.mp hv).2, mul_one]
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset T.V))
    (fun v : T.V => T.G.degree v = 1)
  rw [card_univ] at hcard
  have hE : ∀ [Fintype T.G.edgeSet], T.G.edgeFinset.card = Nat.card T.G.edgeSet := by
    intro _
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [hE] at hdeg htree
  omega

-- The case `k = 1`: the second statement of `card_inducedAlignment_and_charLength_eq_max`.
theorem card_inducedAlignment_one (x₀ : X) :
    (inducedAlignment T x₀ 1).card = Nat.card T.G.edgeSet ∧
      Nat.card T.G.edgeSet = 2 * Fintype.card X - 3 := by
  obtain ⟨hE, h2⟩ := card_edgeSet_add_three T
  have h := card_inducedAlignment T x₀ (le_refl 1) (by omega)
  have h3 : 3 ≤ 2 * Fintype.card X := by omega
  have hA : (inducedAlignment T x₀ 1).card = 2 * Fintype.card X - 3 := by
    have : ((inducedAlignment T x₀ 1).card : ℚ) = ((2 * Fintype.card X - 3 : ℕ) : ℚ) := by
      rw [h, Nat.cast_sub h3]
      simp
    exact_mod_cast this
  omega

end Count

/-! ### The Menger characterization -/

section Menger

variable [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X)

omit [Fintype X] [DecidableEq X] in
/-- Every family of pairwise edge-disjoint paths joining the two states has at most as many paths
as the score: each path crosses a changed edge of an optimal extension. -/
private theorem le_charLength_of_disjoint (f : X → Bool) {k : ℕ} (P : Fin k → StatePath T f)
    (hP : ∀ i j, i ≠ j → ∀ e ∈ (P i).path.1.edges, e ∉ (P j).path.1.edges) :
    k ≤ charLength T.G (fun x => (T.label x : T.V)) f := by
  classical
  obtain ⟨g, hg, hgl⟩ := exists_changeNumber_eq T f
  rw [← hgl, changeNumber_eq]
  have hex : ∀ i, ∃ e ∈ (P i).path.1.edges, e ∈ T.G.edgeFinset.filter (Changed g) := by
    intro i
    obtain ⟨d, hd, hd₁, hd₂⟩ := (P i).path.1.exists_boundary_dart {v | g v = false}
      (by simp [hg (P i).start, (P i).start_state])
      (by simp [hg (P i).finish, (P i).finish_state])
    refine ⟨d.edge, List.mem_map.mpr ⟨d, hd, rfl⟩, ?_⟩
    rw [mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨d.edge_mem, ?_⟩
    have hd₂' : g d.toProd.2 = true := by simpa using hd₂
    have hd₁' : g d.toProd.1 = false := hd₁
    obtain ⟨⟨a, b⟩, hab⟩ := d
    change g a ≠ g b
    rw [show g a = false from hd₁', show g b = true from hd₂']
    decide
  choose e he using hex
  calc k = (univ : Finset (Fin k)).card := by simp
    _ ≤ _ := card_le_card_of_injOn e (fun i _ => (he i).2) fun i _ j _ hij => by
      by_contra hne
      exact hP i j hne (e i) (he i).1 (hij ▸ (he j).1)

/-- The tree with a source vertex joined to the leaves in state `false` and a sink vertex joined to
the leaves in state `true`. -/
private def auxGraph (f : X → Bool) : SimpleGraph (T.V ⊕ Bool) where
  Adj a b := match a, b with
    | .inl u, .inl v => T.G.Adj u v
    | .inl u, .inr c => ∃ x, (T.label x : T.V) = u ∧ f x = c
    | .inr c, .inl u => ∃ x, (T.label x : T.V) = u ∧ f x = c
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | c) (v | d) h
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | c) h
    · exact SimpleGraph.Adj.ne h rfl
    · exact h⟩

omit [Fintype X] [DecidableEq X] in
/-- A walk of the auxiliary graph from a tree vertex `u` to the sink, avoiding the source, gives a
walk of the tree from `u` to a leaf in state `true`, along edges of the walk. -/
private theorem exists_walk_of_auxWalk (f : X → Bool) {a b : T.V ⊕ Bool}
    (q : (auxGraph T f).Walk a b) : ∀ u, a = Sum.inl u → b = Sum.inr true →
      Sum.inr false ∉ q.support → ∃ y, f y = true ∧ ∃ w : T.G.Walk u (T.label y),
        ∀ e ∈ w.edges, e.map Sum.inl ∈ q.edges := by
  induction q with
  | nil =>
    intro u hu hb _
    rw [hu] at hb
    exact absurd hb Sum.inl_ne_inr
  | @cons a c b h q ih =>
    intro u hu hb hs
    subst hu
    rcases c with u' | c
    · obtain ⟨y, hy, w, hw⟩ := ih u' rfl hb fun h' => hs (List.mem_cons_of_mem _ h')
      refine ⟨y, hy, SimpleGraph.Walk.cons (show T.G.Adj u u' from h) w, fun e he => ?_⟩
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · simp [SimpleGraph.Walk.edges_cons]
      · exact List.mem_cons_of_mem _ (hw e he)
    · cases c
      · exact absurd (List.mem_cons_of_mem _ q.start_mem_support) hs
      · obtain ⟨y, hyu, hy⟩ := h
        subst hyu
        exact ⟨y, hy, SimpleGraph.Walk.nil, by simp⟩

omit [Fintype X] [DecidableEq X] in
/-- A path of the auxiliary graph from the source to the sink gives a path of the tree joining the
two states, along edges of the path. -/
private theorem exists_statePath (f : X → Bool)
    (p : (auxGraph T f).Path (Sum.inr false) (Sum.inr true)) :
    ∃ P : StatePath T f, ∀ e ∈ P.path.1.edges, e.map Sum.inl ∈ p.1.edges := by
  classical
  obtain ⟨w, hw⟩ := p
  cases w with
  | cons h q =>
    rename_i c
    rcases c with u | c
    · have hw₂ := ((SimpleGraph.Walk.cons_isPath_iff h q).mp hw).2
      obtain ⟨x, hxu, hx⟩ : ∃ x, (T.label x : T.V) = u ∧ f x = false := id h
      obtain ⟨y, hy, w', hw'⟩ := exists_walk_of_auxWalk T f q u rfl rfl hw₂
      subst hxu
      refine ⟨⟨x, y, hx, hy, w'.toPath⟩, fun e he => ?_⟩
      exact List.mem_cons_of_mem _ (hw' e (SimpleGraph.Walk.edges_toPath_subset_edges w' he))
    · exact absurd h id

omit [Fintype X] [DecidableEq X] in
/-- Two edges of a tree through the same leaf are equal. -/
private theorem eq_of_mem_of_degree_eq_one {v : T.V} (hv : T.G.degree v = 1) {e₁ e₂ : Sym2 T.V}
    (h₁ : e₁ ∈ T.G.edgeSet) (h₂ : e₂ ∈ T.G.edgeSet) (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
  obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
  obtain ⟨u, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  rw [SimpleGraph.mem_edgeSet] at h₁ h₂
  rw [huniq w₁ h₁, huniq w₂ h₂]

omit [Fintype X] [DecidableEq X] in
/-- An edge cut between the source and the sink of the auxiliary graph gives an extension of the
character changing at most as many edges as the cut has. -/
private theorem charLength_le_card_of_cut (f : X → Bool) [DecidableEq (T.V ⊕ Bool)]
    [DecidableRel (auxGraph T f).Adj] (C : Finset (Sym2 (T.V ⊕ Bool)))
    (hC : MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted.IsSTEdgeCut (auxGraph T f)
      (Sum.inr false) (Sum.inr true) C) :
    charLength T.G (fun x => (T.label x : T.V)) f ≤ C.card := by
  classical
  -- The tree edges of the cut, with the pendant edge of every leaf whose terminal edge is cut.
  set CT : Finset (Sym2 T.V) := T.G.edgeFinset.filter fun e => e.map Sum.inl ∈ C ∨
    ∃ x, (T.label x : T.V) ∈ e ∧ s(Sum.inr (f x), Sum.inl (T.label x : T.V)) ∈ C with hCT
  have hcard : CT.card ≤ C.card := by
    let φ : Sym2 T.V → Sym2 (T.V ⊕ Bool) := fun e =>
      if e.map Sum.inl ∈ C then e.map Sum.inl
      else if h : ∃ x, (T.label x : T.V) ∈ e ∧ s(Sum.inr (f x), Sum.inl (T.label x : T.V)) ∈ C
        then s(Sum.inr (f h.choose), Sum.inl (T.label h.choose : T.V)) else e.map Sum.inl
    refine card_le_card_of_injOn φ ?_ ?_
    · intro e he
      rw [mem_coe, hCT, mem_filter] at he
      rw [mem_coe]
      by_cases h' : e.map Sum.inl ∈ C
      · simp only [φ, h', ite_true]
      · have h := he.2.resolve_left h'
        simp only [φ, h', ite_false, dite_eq_left h]
        exact h.choose_spec.2
    · intro e₁ he₁ e₂ he₂ heq
      rw [mem_coe, hCT, mem_filter] at he₁ he₂
      have hinl : ∀ (e : Sym2 T.V) (c : Bool) (v : T.V), e.map Sum.inl ≠ s(Sum.inr c, Sum.inl v) :=
        fun e c v h => by
          have hm : (Sum.inr c : T.V ⊕ Bool) ∈ e.map Sum.inl := h ▸ Sym2.mem_mk_left _ _
          obtain ⟨a, -, ha⟩ := Sym2.mem_map.mp hm
          exact Sum.inl_ne_inr ha
      by_cases h₁ : e₁.map Sum.inl ∈ C <;> by_cases h₂ : e₂.map Sum.inl ∈ C
      · simp only [φ, h₁, h₂, ite_true] at heq
        exact Sym2.map.injective Sum.inl_injective heq
      · have k₂ := he₂.2.resolve_left h₂
        simp only [φ, h₁, h₂, ite_true, ite_false, dite_eq_left k₂] at heq
        exact absurd heq (hinl _ _ _)
      · have k₁ := he₁.2.resolve_left h₁
        simp only [φ, h₁, h₂, ite_true, ite_false, dite_eq_left k₁] at heq
        exact absurd heq.symm (hinl _ _ _)
      · have k₁ := he₁.2.resolve_left h₁
        have k₂ := he₂.2.resolve_left h₂
        simp only [φ, h₁, h₂, ite_false, dite_eq_left k₁, dite_eq_left k₂] at heq
        have hl : (T.label k₁.choose : T.V) = T.label k₂.choose := by
          rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨h, -⟩
          · exact Sum.inl_injective h
          · exact absurd h Sum.inr_ne_inl
        refine eq_of_mem_of_degree_eq_one T (T.label k₁.choose).2
          (SimpleGraph.mem_edgeFinset.mp he₁.1) (SimpleGraph.mem_edgeFinset.mp he₂.1)
          k₁.choose_spec.1 ?_
        rw [hl]
        exact k₂.choose_spec.1
  -- The extension: state `true` exactly at the vertices still joined to a leaf in state `true`.
  let g : T.V → Bool := fun v =>
    decide (∃ y, f y = true ∧ (T.G.deleteEdges ↑CT).Reachable v (T.label y))
  have hsame : ∀ u v, T.G.Adj u v → s(u, v) ∉ CT → g u = g v := by
    intro u v huv hn
    have hadj : (T.G.deleteEdges ↑CT).Adj u v := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨huv, by simpa using hn⟩
    simp only [g]
    congr 1
    apply propext
    constructor
    · rintro ⟨y, hy, hr⟩
      exact ⟨y, hy, hadj.symm.reachable.trans hr⟩
    · rintro ⟨y, hy, hr⟩
      exact ⟨y, hy, hadj.reachable.trans hr⟩
  have hch : changeNumber T.G g ≤ CT.card := by
    rw [changeNumber_eq]
    refine card_le_card fun e he => ?_
    rw [mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨he, hc⟩ := he
    by_contra hn
    induction e using Sym2.ind with
    | _ u v =>
      exact hc (hsame u v he hn)
  have hext : IsExtension (fun x => (T.label x : T.V)) f g := by
    intro x
    cases hfx : f x
    · simp only [g, decide_eq_false_iff_not]
      rintro ⟨y, hy, hr⟩
      have hxy : (T.label x : T.V) ≠ T.label y := fun h => by
        have := T.label.injective (Subtype.ext h)
        subst this
        rw [hfx] at hy
        exact Bool.false_ne_true hy
      have hsx : s(Sum.inr false, Sum.inl (T.label x : T.V)) ∉ C := by
        intro hmem
        obtain ⟨W⟩ := hr
        obtain ⟨c, h', -, -⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hxy W
        rw [SimpleGraph.deleteEdges_adj] at h'
        apply h'.2
        rw [mem_coe, hCT, mem_filter]
        exact ⟨SimpleGraph.mem_edgeFinset.mpr h'.1,
          Or.inr ⟨x, Sym2.mem_mk_left _ _, by rw [hfx]; exact hmem⟩⟩
      have hsy : s(Sum.inl (T.label y : T.V), Sum.inr true) ∉ C := by
        intro hmem
        obtain ⟨W⟩ := hr.symm
        obtain ⟨c, h', -, -⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hxy.symm W
        rw [SimpleGraph.deleteEdges_adj] at h'
        apply h'.2
        rw [mem_coe, hCT, mem_filter]
        exact ⟨SimpleGraph.mem_edgeFinset.mpr h'.1,
          Or.inr ⟨y, Sym2.mem_mk_left _ _, by rw [hy, Sym2.eq_swap]; exact hmem⟩⟩
      let φ : (T.G.deleteEdges ↑CT) →g ((auxGraph T f).deleteEdges ↑C) :=
        ⟨Sum.inl, fun {u v} h => by
          rw [SimpleGraph.deleteEdges_adj] at h ⊢
          refine ⟨h.1, fun hm => h.2 ?_⟩
          rw [mem_coe, hCT, mem_filter]
          refine ⟨SimpleGraph.mem_edgeFinset.mpr h.1, Or.inl ?_⟩
          rw [Sym2.map_mk]
          exact hm⟩
      apply hC.2
      have h₁ : ((auxGraph T f).deleteEdges ↑C).Adj (Sum.inr false)
          (Sum.inl (T.label x : T.V)) := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨⟨x, rfl, hfx⟩, hsx⟩
      have h₂ : ((auxGraph T f).deleteEdges ↑C).Adj (Sum.inl (T.label y : T.V)) (Sum.inr true) := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨⟨y, rfl, hy⟩, hsy⟩
      exact h₁.reachable.trans ((hr.map φ).trans h₂.reachable)
    · simp only [g, decide_eq_true_iff]
      exact ⟨x, hfx, SimpleGraph.Reachable.refl _⟩
  exact (charLength_le_changeNumber T hext).trans (hch.trans hcard)

omit [Fintype X] [DecidableEq X] in
-- The Menger characterization: the third statement of
-- `card_inducedAlignment_and_charLength_eq_max`.
theorem charLength_eq_max_statePaths (f : X → Bool) :
    IsGreatest {k | ∃ P : Fin k → StatePath T f,
        ∀ i j, i ≠ j → ∀ e ∈ (P i).path.1.edges, e ∉ (P j).path.1.edges}
      (charLength T.G (fun x => (T.label x : T.V)) f) := by
  classical
  refine ⟨?_, fun k ⟨P, hP⟩ => le_charLength_of_disjoint T f P hP⟩
  obtain ⟨k, paths, C, hdisj, hcut, hcard, -, -⟩ :=
    MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted.menger_edge_max_min
      (G := auxGraph T f) (Sum.inr false) (Sum.inr true) (by simp)
  choose P hP using fun i => exists_statePath T f (paths i)
  have hPdisj : ∀ i j, i ≠ j → ∀ e ∈ (P i).path.1.edges, e ∉ (P j).path.1.edges :=
    fun i j hij e hi hj => hdisj i j hij _ (hP i e hi) (hP j e hj)
  have hk : k = charLength T.G (fun x => (T.label x : T.V)) f :=
    le_antisymm (le_charLength_of_disjoint T f P hPdisj)
      (hcard ▸ charLength_le_card_of_cut T f C hcut)
  rw [← hk]
  exact ⟨P, hPdisj⟩

end Menger

/-! ### The statement of the page -/

section Page

variable [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X)

/-- **Number of binary characters with parsimony score $k$ on a binary tree.** Let $T$ be a binary
phylogenetic $X$-tree with $n = |X|$ leaves: a finite tree whose leaves (vertices of degree one)
are labeled bijectively by the finite set $X$ and whose other vertices have degree three. Let the
two character states $a$ and $b$ be the Boolean values false and true. For a binary character
$f : X \to \{a, b\}$, an extension of $f$ assigns a state to every vertex of $T$ and agrees with $f$
at the leaf of every taxon; its changing number is the number of edges of $T$ whose endpoints get
different states; and the parsimony score $l(f, T)$ is the least changing number of an extension
of $f$. Fix a taxon $x_0 \in X$ and, for $k \in \mathbb{N}$, let $A_k(T)$ be the set of binary
characters $f$ with $f(x_0) = a$ and $l(f, T) = k$. Then:

1. for every $k \ge 1$ with $2k \le n$,
   $|A_k(T)| = \frac{2n - 3k}{k}\binom{n - k - 1}{k - 1}\,2^{k-1}$, which depends only on $n$
   and $k$;
2. $|A_1(T)|$ is the number of edges of $T$, and $T$ has $2n - 3$ edges;
3. for every binary character $f$, $l(f, T)$ is the largest number $m$ such that $T$ has $m$
   paths, no two of them sharing an edge, each joining the leaf of a taxon in state $a$ to the
   leaf of a taxon in state $b$.

Source: [M. Fischer, *Defining binary phylogenetic trees using parsimony* (§2.1 for the definitions
and the $2n - 3$ splits induced by the edges; §2.2, Theorem 1, stated there without a range for $k$
and credited there to M. Steel, *Phylogeny: Discrete and Random Processes in Evolution*, for the
count, and Proposition 1, there adapted from C. Semple and M. Steel, *Phylogenetics*,
Corollary 5.1.8, for the last statement)][fischer2022defining]. -/
theorem card_inducedAlignment_and_charLength_eq_max (x₀ : X) :
    (∀ k : ℕ, 1 ≤ k → 2 * k ≤ Fintype.card X →
      ((inducedAlignment T x₀ k).card : ℚ) = (2 * Fintype.card X - 3 * k : ℚ) / k *
        ((Fintype.card X - k - 1).choose (k - 1) : ℕ) * 2 ^ (k - 1)) ∧
    ((inducedAlignment T x₀ 1).card = Nat.card T.G.edgeSet ∧
      Nat.card T.G.edgeSet = 2 * Fintype.card X - 3) ∧
    ∀ f : X → Bool, IsGreatest {m | ∃ P : Fin m → StatePath T f,
        ∀ i j, i ≠ j → ∀ e ∈ (P i).path.1.edges, e ∉ (P j).path.1.edges}
      (charLength T.G (fun x => (T.label x : T.V)) f) :=
  ⟨fun _ hk hkn => card_inducedAlignment T x₀ hk hkn, card_inducedAlignment_one T x₀,
    charLength_eq_max_statePaths T⟩

end Page

end Domains.Biology.Phylogenetics.ParsimonyScoreCount
