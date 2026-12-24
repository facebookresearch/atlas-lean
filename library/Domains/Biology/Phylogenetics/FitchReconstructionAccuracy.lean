/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
public import CSLibExt.Bioinformatics.Phylogenetics.PhyloCSF
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StickyKernel

/-!
# Reconstruction accuracy of Fitch's algorithm under the symmetric model

A character with states in a nonempty finite set `S` of `r` states evolves along a rooted binary
tree `t : Tree L S ℝ` of `FelsensteinPruning`, whose leaves are labelled by the taxa `L` and whose
child edges carry real weights. For a character `f : L → S` and a state `α`,
`bruteLik (leafData f) t α`, Felsenstein's likelihood with the indicator of `f` as leaf data, is
the total weight of `f` given the root state `α`, and `leafStateProb t x α β` is the total weight
of the characters in which the taxon `x` is in state `β`. Under the symmetric `r`-state model
`N_r` (`IsSymmetricModel`), on every edge the state changes to each other state with the same
probability `p_e`, where `0 ≤ p_e ≤ 1 / r`; when moreover every taxon labels exactly one leaf
(`leafLabels t = Finset.univ.val`), these total weights are, given that the root is in state
`α`, the probability of `f` and the probability that the taxon `x` is in state `β`.

Fitch's algorithm (`Parsimony.fitch`) applied to a character on a tree `t'` returns a set of
states at the root. `reconstructionAccuracy t t' α` is the reconstruction accuracy of Herbst and
Fischer: the sum, over the sets `R` of states containing `α`, of `1 / |R|` times the total weight
of the characters for which Fitch's algorithm on `t'` returns `R` (under `N_r`, with every taxon
labelling exactly one leaf, the probability that it returns `R`). Fitch's algorithm uses all
taxa with `t' = t`, the taxon `x` alone with `t' = leaf x`, and the two taxa `x₁` and `x₂` with
`t' = node P (leaf x₁) Q (leaf x₂)`.

## Main results

* `reconstructionAccuracy_leaf_eq`: under `N_r`, with every taxon labelling exactly one leaf,
  the accuracy of Fitch's algorithm applied to one taxon `x` is `1 - (r - 1) p` when `x` is in
  each state `β ≠ α` with probability `p`, given the root state `α`.
* `reconstructionAccuracy_pair_eq`: under the same assumptions, the accuracy of Fitch's
  algorithm applied to two taxa `x₁` and `x₂`, each in every state `β ≠ α` with probability `p`,
  is `1 - (r - 1) p`, wherever the two taxa sit in the tree.

The source's bounds for all taxa on ultrametric trees are stated in
`WantedExt.Biology.FitchReconstructionAccuracyWanted`.

The definitions unfold through `leafLabels_leaf`, `leafLabels_node`, `isSymmetricEdge_iff`,
`isSymmetricEdge_iff_apply`, `isSymmetricModel_leaf`, `isSymmetricModel_node`,
`reconstructionAccuracy_def` and `leafStateProb_def`.

## Implementation notes

The model is set up on the binary trees of `FelsensteinPruning`, on which `Parsimony.fitch`
runs. The weights of an edge of `N_r` are the sticky kernel `ProbabilityTheory.stickyKernel`
with uniform redraw probabilities `1 / r` and persistence `1 - r p_e` (`IsSymmetricEdge`).
`NoCommonMechanismParsimonyIsGreatestCharProbRooted` defines the same symmetric model on rooted
phylogenetic trees given as graphs (`extProb`), with the total change probability `(r - 1) p_e`
as the parameter of an edge, and `NoCommonMechanismParsimonyRootStates` its maximum-parsimony
root states on such trees; Fitch's algorithm is not defined there. `leafLabels` and the
condition `leafLabels t = Finset.univ.val` follow `leafLabels` and `WellFormed` of
`MonotypicAlignment`, which are stated there for its own tree type.

Two further results: for every tree with real edge weights, the accuracy of Fitch's algorithm
on two taxa `x₁` and `x₂` is the mean of the total weights `leafStateProb t x₁ α α` and
`leafStateProb t x₂ α α` of the characters in which each of them is in the root state
(`reconstructionAccuracy_pair`); under `N_r`, with every taxon labelling exactly one leaf, the
probability that a taxon is in a state `β ≠ α` does not depend on `β` (`leafStateProb_eq_of_ne`).

## References

* [L. Herbst and M. Fischer, *On the accuracy of ancestral sequence reconstruction for
  ultrametric trees with parsimony*][herbst2017accuracy]
-/

public section

namespace Domains.Biology.Phylogenetics.FitchReconstructionAccuracy

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Cslib.Bioinformatics.Phylogenetics.Parsimony (fitch)
open Cslib.Bioinformatics.Phylogenetics.PhyloCSF (leafData)
open ProbabilityTheory (stickyKernel stickyKernel_apply sum_stickyKernel)
open Finset

variable {L S : Type*}

-- The labels of the leaves of `t`, with multiplicities.
@[nolint docBlame]
def leafLabels {W : Type*} : Tree L S W → Multiset L
  | .leaf l => {l}
  | .node _ l _ r => leafLabels l + leafLabels r

-- Unfolds `leafLabels` at a leaf.
@[simp]
theorem leafLabels_leaf {W : Type*} (l : L) : leafLabels (.leaf l : Tree L S W) = {l} := by
  simp only [leafLabels]

-- Unfolds `leafLabels` at an internal vertex.
@[simp]
theorem leafLabels_node {W : Type*} (P : S → S → W) (l : Tree L S W) (Q : S → S → W)
    (r : Tree L S W) : leafLabels (.node P l Q r) = leafLabels l + leafLabels r := by
  simp only [leafLabels]

section Model

variable [Fintype S] [DecidableEq S]

-- The edge weights `P` are those of the symmetric model: there is `p` with `0 ≤ p ≤ 1 / r`, where
-- `r` is the number of states, such that `P` is the sticky kernel with uniform redraw
-- probabilities `1 / r` and persistence `1 - r p`, that is `P a b = p` for `b ≠ a` and
-- `P a a = 1 - (r - 1) p`.
@[nolint docBlame]
def IsSymmetricEdge (P : S → S → ℝ) : Prop :=
  ∃ p : ℝ, 0 ≤ p ∧ p ≤ (Fintype.card S : ℝ)⁻¹ ∧
    ∀ a b, P a b = stickyKernel (fun _ => (Fintype.card S : ℝ)⁻¹) (1 - Fintype.card S * p) a b

-- Unfolds `IsSymmetricEdge`: the weights are the uniform sticky kernel with persistence `1 - r p`.
theorem isSymmetricEdge_iff (P : S → S → ℝ) :
    IsSymmetricEdge P ↔ ∃ p : ℝ, 0 ≤ p ∧ p ≤ (Fintype.card S : ℝ)⁻¹ ∧
      ∀ a b, P a b = stickyKernel (fun _ => (Fintype.card S : ℝ)⁻¹) (1 - Fintype.card S * p) a b :=
  Iff.rfl

-- `IsSymmetricEdge` entrywise: weight `p` to each other state, `1 - (r - 1) p` to the same state.
theorem isSymmetricEdge_iff_apply (P : S → S → ℝ) :
    IsSymmetricEdge P ↔ ∃ p : ℝ, 0 ≤ p ∧ p ≤ (Fintype.card S : ℝ)⁻¹ ∧
      ∀ a b, P a b = if a = b then 1 - ((Fintype.card S : ℝ) - 1) * p else p := by
  refine exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun a => forall_congr' fun b => ?_
  rw [stickyKernel_apply]
  have hr : (Fintype.card S : ℝ) ≠ 0 := by
    have : Nonempty S := ⟨a⟩
    exact_mod_cast Fintype.card_ne_zero
  split_ifs <;> constructor <;> intro h <;> rw [h] <;> field_simp <;> ring

/-- **The symmetric $r$-state model $N_r$ on the edges of a tree.** Let $S$ be a finite set of
$r$ states and $t$ a rooted binary tree whose leaves are labelled by $L$ and whose two child
edges at every internal vertex carry real weights $P(a, b)$, from a state $a$ of the upper end
of the edge to a state $b$ of its lower end. The tree carries the model $N_r$ on its edges when
every edge $e$ has a number $p_e$ with $0 \le p_e \le 1/r$ (for empty $S$, $1/r$ is read as $0$)
such that $P(a, b) = p_e$ for all states $b \ne a$ and $P(a, a) = 1 - (r - 1) p_e$: along $e$ the
state changes to each other state with probability $p_e$.

Source: [L. Herbst and M. Fischer, *On the accuracy of ancestral sequence reconstruction for
ultrametric trees with parsimony* (Section 2, p. 3)][herbst2017accuracy], whose model $N_r$ also
draws the root state uniformly. -/
def IsSymmetricModel : Tree L S ℝ → Prop
  | .leaf _ => True
  | .node P l Q r =>
    IsSymmetricEdge P ∧ IsSymmetricEdge Q ∧ IsSymmetricModel l ∧ IsSymmetricModel r

-- Unfolds `IsSymmetricModel` at a leaf.
@[simp]
theorem isSymmetricModel_leaf (l : L) : IsSymmetricModel (.leaf l : Tree L S ℝ) := trivial

-- Unfolds `IsSymmetricModel` at an internal vertex.
@[simp]
theorem isSymmetricModel_node (P : S → S → ℝ) (l : Tree L S ℝ) (Q : S → S → ℝ)
    (r : Tree L S ℝ) :
    IsSymmetricModel (.node P l Q r) ↔
      IsSymmetricEdge P ∧ IsSymmetricEdge Q ∧ IsSymmetricModel l ∧ IsSymmetricModel r :=
  Iff.rfl

variable [Fintype L] [DecidableEq L]

/-- **Reconstruction accuracy of Fitch's algorithm.** Let $S$ be a finite set of states, $L$ a
finite set of taxa, $t$ a rooted binary tree with leaves labelled by $L$ whose two child edges at
every internal vertex carry real weights $P(a, b)$, from a state $a$ of the upper end to a state
$b$ of the lower end, $t'$ a rooted binary tree with leaves labelled by $L$ (its edge weights are
not used) and $\alpha \in S$. The weight of a character $f : L \to S$ given the root state
$\alpha$ is the sum, over all assignments of states to the vertices of $t$ that give the root the
state $\alpha$ and each leaf the state $f$ assigns to its label, of the product over the edges
of the weight from the state of the upper end to the state of the lower end. Fitch's
algorithm applied to $f$ on $t'$ gives each leaf the set holding the state of its label, and
each internal vertex whose children have the sets $A$ and $B$ the set $A \cap B$ if it is
nonempty and $A \cup B$ otherwise; the set at the root is $\mathrm{MP}(f, t')$. With $\rho$ the
root of $t$ and $\mathbb{P}(\mathrm{MP}(f, t') = R \mid \rho = \alpha)$ the total weight of the
characters $f$ with $\mathrm{MP}(f, t') = R$, the reconstruction accuracy is

$$RA = \sum_{R \subseteq S,\ \alpha \in R} \frac{1}{|R|}\,
\mathbb{P}(\mathrm{MP}(f, t') = R \mid \rho = \alpha).$$

Fitch's algorithm uses all taxa with $t' = t$, the taxon $x$ alone when $t'$ is the leaf $x$,
and the two taxa $x_1$ and $x_2$ when $t'$ is the tree whose root has the two leaves $x_1$ and
$x_2$.

Source: [L. Herbst and M. Fischer, *On the accuracy of ancestral sequence reconstruction for
ultrametric trees with parsimony* (Section 2, pp. 4–5; Section 3, Equation (1),
p. 6)][herbst2017accuracy]. -/
noncomputable def reconstructionAccuracy {W : Type*} (t : Tree L S ℝ) (t' : Tree L S W)
    (α : S) : ℝ :=
  ∑ R ∈ univ.filter (fun R : Finset S => α ∈ R), ((R.card : ℝ))⁻¹ *
    ∑ f ∈ univ.filter (fun f : L → S => (fitch f t').1 = R), bruteLik (leafData f) t α

-- Unfolds `reconstructionAccuracy`.
theorem reconstructionAccuracy_def {W : Type*} (t : Tree L S ℝ) (t' : Tree L S W) (α : S) :
    reconstructionAccuracy t t' α =
      ∑ R ∈ univ.filter (fun R : Finset S => α ∈ R), ((R.card : ℝ))⁻¹ *
        ∑ f ∈ univ.filter (fun f : L → S => (fitch f t').1 = R), bruteLik (leafData f) t α := by
  rw [reconstructionAccuracy]

-- The total weight, given the root state `α`, of the characters `f` with `f x = β`; under `N_r`,
-- with every taxon labelling exactly one leaf, the probability that the taxon `x` is in state `β`.
@[nolint docBlame]
noncomputable def leafStateProb (t : Tree L S ℝ) (x : L) (α β : S) : ℝ :=
  ∑ f ∈ univ.filter (fun f : L → S => f x = β), bruteLik (leafData f) t α

-- Unfolds `leafStateProb`.
theorem leafStateProb_def (t : Tree L S ℝ) (x : L) (α β : S) :
    leafStateProb t x α β =
      ∑ f ∈ univ.filter (fun f : L → S => f x = β), bruteLik (leafData f) t α := by
  rw [leafStateProb]

end Model

/-! ### The accuracy as a sum over characters -/

section Sum

variable [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]

-- The reconstruction accuracy is the sum over characters of their weight times the chance `1 / |R|`
-- that a uniform draw from Fitch's root set `R` is the root state.
theorem reconstructionAccuracy_eq_sum {W : Type*} (t : Tree L S ℝ) (t' : Tree L S W) (α : S) :
    reconstructionAccuracy t t' α = ∑ f : L → S, bruteLik (leafData f) t α *
      if α ∈ (fitch f t').1 then (((fitch f t').1.card : ℝ))⁻¹ else 0 := by
  symm
  calc ∑ f : L → S, bruteLik (leafData f) t α *
        (if α ∈ (fitch f t').1 then (((fitch f t').1.card : ℝ))⁻¹ else 0)
      = ∑ f : L → S, ∑ R ∈ univ.filter (fun R : Finset S => α ∈ R),
          if (fitch f t').1 = R then ((R.card : ℝ))⁻¹ * bruteLik (leafData f) t α else 0 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> ring
    _ = reconstructionAccuracy t t' α := by
        rw [Finset.sum_comm, reconstructionAccuracy]
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]

-- Fitch's algorithm on one taxon `x` recovers the root state exactly when `x` is in that state.
theorem reconstructionAccuracy_leaf {W : Type*} (t : Tree L S ℝ) (x : L) (α : S) :
    reconstructionAccuracy t (.leaf x : Tree L S W) α = leafStateProb t x α α := by
  rw [reconstructionAccuracy_eq_sum, leafStateProb, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : f x = α
  · subst h
    simp [fitch]
  · have h' : ¬ α = f x := fun e => h e.symm
    simp [fitch, h, h']

omit [Fintype S] [Fintype L] [DecidableEq L] in
-- The chance that a uniform draw from Fitch's root set on two taxa is `α`: the mean of the
-- indicators that the two taxa are in state `α`.
private theorem credit_pair {W : Type*} (f : L → S) (x₁ x₂ : L) (P Q : S → S → W) (α : S) :
    (if α ∈ (fitch f (.node P (.leaf x₁) Q (.leaf x₂) : Tree L S W)).1 then
        (((fitch f (.node P (.leaf x₁) Q (.leaf x₂) : Tree L S W)).1.card : ℝ))⁻¹ else 0) =
      ((if f x₁ = α then 1 else 0) + (if f x₂ = α then 1 else 0)) / 2 := by
  by_cases h : f x₁ = f x₂
  · have hF : (fitch f (.node P (.leaf x₁) Q (.leaf x₂) : Tree L S W)).1 = {f x₂} := by
      simp [fitch, h]
    rw [hF]
    by_cases hα : f x₂ = α
    · simp [h, hα]
    · have hα' : ¬ α = f x₂ := fun e => hα e.symm
      simp [h, hα, hα']
  · have hF : (fitch f (.node P (.leaf x₁) Q (.leaf x₂) : Tree L S W)).1 = {f x₁, f x₂} := by
      have hne : ¬ ({f x₁} ∩ {f x₂} : Finset S).Nonempty := by
        rw [Finset.singleton_inter_of_notMem (by simpa using h)]
        exact Finset.not_nonempty_empty
      simp only [fitch, hne, ↓reduceIte, Finset.insert_eq]
    rw [hF, Finset.card_pair_eq_two_iff.2 h]
    by_cases h₁ : f x₁ = α
    · have h₂ : ¬ f x₂ = α := fun h' => h (h₁.trans h'.symm)
      simp [h₁, h₂]
    · by_cases h₂ : f x₂ = α
      · simp [h₁, h₂]
      · have hmem : α ∉ ({f x₁, f x₂} : Finset S) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => h₁ e.symm, fun e => h₂ e.symm⟩
        simp [hmem, h₁, h₂]

-- Fitch's algorithm on two taxa has the mean accuracy of the two taxa, for every model.
theorem reconstructionAccuracy_pair {W : Type*} (t : Tree L S ℝ) (x₁ x₂ : L) (P Q : S → S → W)
    (α : S) :
    reconstructionAccuracy t (.node P (.leaf x₁) Q (.leaf x₂)) α =
      (leafStateProb t x₁ α α + leafStateProb t x₂ α α) / 2 := by
  rw [reconstructionAccuracy_eq_sum, leafStateProb, leafStateProb, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [credit_pair]
  split_ifs <;> ring

end Sum

/-! ### The leaf probabilities of a character sum to one -/

section Disjoint

variable [Fintype S] [Fintype L] [DecidableEq L]

-- Summing a product of two functions of the characters that depend on disjoint sets of taxa.
private theorem card_mul_sum_mul_of_disjoint {U V : Finset L} (hUV : Disjoint U V)
    (A B : (L → S) → ℝ) (hA : ∀ f g : L → S, (∀ l ∈ U, f l = g l) → A f = A g)
    (hB : ∀ f g : L → S, (∀ l ∈ V, f l = g l) → B f = B g) :
    (Fintype.card (L → S) : ℝ) * ∑ f, A f * B f = (∑ f, A f) * ∑ f, B f := by
  let e : (L → S) × (L → S) → (L → S) × (L → S) :=
    fun x => (U.piecewise x.1 x.2, U.piecewise x.2 x.1)
  have he : Function.Involutive e := by
    intro x
    refine Prod.ext (funext fun l => ?_) (funext fun l => ?_) <;>
      by_cases hl : l ∈ U <;> simp [e, hl]
  have hterm : ∀ x : (L → S) × (L → S), A x.1 * B x.2 = A (e x).1 * B (e x).1 := by
    intro x
    congr 1
    · exact hA _ _ fun l hl => by simp [e, hl]
    · exact hB _ _ fun l hl => by simp [e, Finset.disjoint_right.1 hUV hl]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [Finset.sum_congr rfl fun x _ => hterm x]
  rw [show (∑ x, A (e x).1 * B (e x).1) = ∑ x : (L → S) × (L → S), A x.1 * B x.1 from
    Equiv.sum_comp he.toPerm (fun x => A x.1 * B x.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

end Disjoint

section Normalization

variable [Fintype S] [DecidableEq S]

-- Every row of the weights of every edge of `t` sums to one.
private def RowSumOne : Tree L S ℝ → Prop
  | .leaf _ => True
  | .node P l Q r =>
    (∀ a, ∑ b, P a b = 1) ∧ (∀ a, ∑ b, Q a b = 1) ∧ RowSumOne l ∧ RowSumOne r

private theorem rowSumOne_of_isSymmetricModel {t : Tree L S ℝ} (ht : IsSymmetricModel t) :
    RowSumOne t := by
  -- the edges of `N_r` are sticky kernels with uniform redraw probabilities
  have hedge : ∀ {P : S → S → ℝ}, IsSymmetricEdge P → ∀ a, ∑ b, P a b = 1 := by
    rintro P ⟨p, -, -, hP⟩ a
    have hr : (Fintype.card S : ℝ) ≠ 0 := by
      have : Nonempty S := ⟨a⟩
      exact_mod_cast Fintype.card_ne_zero
    simp only [hP]
    exact sum_stickyKernel (by simp [Finset.card_univ, hr]) _ a
  induction t with
  | leaf _ => trivial
  | node P l Q r ihl ihr =>
    obtain ⟨hP, hQ, hl, hr⟩ := ht
    exact ⟨hedge hP, hedge hQ, ihl hl, ihr hr⟩

-- The likelihood of the indicator of a character depends only on its values at the leaves.
private theorem prune_leafData_congr (f g : L → S) : ∀ (t : Tree L S ℝ),
    (∀ l ∈ leafLabels t, f l = g l) → ∀ a, prune (leafData f) t a = prune (leafData g) t a
  | .leaf l, h, a => by
      simp [prune, leafData, h l (by simp [leafLabels])]
  | .node P l Q r, h, a => by
      have hl := prune_leafData_congr f g l
        (fun x hx => h x (by simp [leafLabels, hx]))
      have hr := prune_leafData_congr f g r
        (fun x hx => h x (by simp [leafLabels, hx]))
      simp only [prune, hl, hr]

variable [Fintype L] [DecidableEq L]

-- With rows summing to one and distinct leaf labels, the weights of all characters, times
-- `|S| ^ n` for the number `n` of leaves, sum to the number of characters.
private theorem sum_prune_leafData_mul : ∀ (t : Tree L S ℝ), RowSumOne t →
    (leafLabels t).Nodup → ∀ a,
      (∑ f : L → S, prune (leafData f) t a) * (Fintype.card S : ℝ) ^ Multiset.card (leafLabels t) =
        Fintype.card (L → S)
  | .leaf x, _, _, a => by
      -- the number of maps `L → S` with the value `a` at `x`
      have hcount := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset S) x (mem_univ a)
      rw [Fintype.piFinset_univ] at hcount
      have : Nonempty L := ⟨x⟩
      simp only [prune, leafLabels, leafData, Finset.sum_boole, hcount, Finset.card_univ,
        Fintype.card_fun, Multiset.card_singleton, pow_one]
      push_cast
      exact pow_sub_one_mul Fintype.card_ne_zero _
  | .node P l Q r, ⟨hP, hQ, hl, hr⟩, hnd, a => by
      rw [leafLabels, Multiset.nodup_add] at hnd
      obtain ⟨hndl, hndr, hdisj⟩ := hnd
      have hcard : (Fintype.card (L → S) : ℝ) ≠ 0 := by
        have : Nonempty S := ⟨a⟩
        exact_mod_cast Fintype.card_ne_zero
      have hUV : Disjoint (leafLabels l).toFinset (leafLabels r).toFinset := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact Multiset.disjoint_left.1 hdisj (Multiset.mem_toFinset.1 hx)
          (Multiset.mem_toFinset.1 hx')
      set K := (Fintype.card S : ℝ) ^ (Multiset.card (leafLabels l) + Multiset.card (leafLabels r))
        with hK
      have hpair : ∀ b c,
          (∑ f : L → S, prune (leafData f) l b * prune (leafData f) r c) * K =
            Fintype.card (L → S) := by
        intro b c
        have hind := card_mul_sum_mul_of_disjoint hUV
          (fun f => prune (leafData f) l b) (fun f => prune (leafData f) r c)
          (fun f g h => prune_leafData_congr f g l (fun x hx => h x (by simpa using hx)) b)
          (fun f g h => prune_leafData_congr f g r (fun x hx => h x (by simpa using hx)) c)
        have hl' := sum_prune_leafData_mul l hl hndl b
        have hr' := sum_prune_leafData_mul r hr hndr c
        apply mul_left_cancel₀ hcard
        calc (Fintype.card (L → S) : ℝ) *
              ((∑ f : L → S, prune (leafData f) l b * prune (leafData f) r c) * K)
            = ((Fintype.card (L → S) : ℝ) *
                ∑ f : L → S, prune (leafData f) l b * prune (leafData f) r c) *
                ((Fintype.card S : ℝ) ^ Multiset.card (leafLabels l) *
                  (Fintype.card S : ℝ) ^ Multiset.card (leafLabels r)) := by
              rw [hK, pow_add]
              ring
          _ = ((∑ f : L → S, prune (leafData f) l b) * ∑ f : L → S, prune (leafData f) r c) *
                ((Fintype.card S : ℝ) ^ Multiset.card (leafLabels l) *
                  (Fintype.card S : ℝ) ^ Multiset.card (leafLabels r)) := by
              rw [hind]
          _ = ((∑ f : L → S, prune (leafData f) l b) *
                (Fintype.card S : ℝ) ^ Multiset.card (leafLabels l)) *
              ((∑ f : L → S, prune (leafData f) r c) *
                (Fintype.card S : ℝ) ^ Multiset.card (leafLabels r)) := by ring
          _ = (Fintype.card (L → S) : ℝ) * Fintype.card (L → S) := by rw [hl', hr']
      calc (∑ f : L → S, prune (leafData f) (.node P l Q r) a) *
            (Fintype.card S : ℝ) ^ Multiset.card (leafLabels (.node P l Q r))
          = ∑ f : L → S, ∑ b, ∑ c, P a b * Q a c *
              (prune (leafData f) l b * prune (leafData f) r c) * K := by
            rw [leafLabels, Multiset.card_add, ← hK, Finset.sum_mul]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [prune, Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_
            ring
        _ = ∑ b, ∑ c, ∑ f : L → S, P a b * Q a c *
              (prune (leafData f) l b * prune (leafData f) r c) * K := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
        _ = ∑ b, ∑ c, P a b * Q a c *
              ((∑ f : L → S, prune (leafData f) l b * prune (leafData f) r c) * K) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun f _ => ?_
            ring
        _ = ∑ b, ∑ c, P a b * Q a c * Fintype.card (L → S) := by simp only [hpair]
        _ = Fintype.card (L → S) := by
            rw [Finset.sum_congr rfl fun b _ => by
              rw [← Finset.sum_mul, ← Finset.mul_sum, hQ a, mul_one]]
            rw [← Finset.sum_mul, hP a, one_mul]

-- Under the symmetric model, with every taxon labelling exactly one leaf, the probabilities of
-- the characters given the root state sum to one.
theorem sum_bruteLik_leafData (t : Tree L S ℝ) (ht : IsSymmetricModel t)
    (hlab : leafLabels t = (univ : Finset L).val) (α : S) :
    ∑ f : L → S, bruteLik (leafData f) t α = 1 := by
  have hnd : (leafLabels t).Nodup := by
    rw [hlab]
    exact univ.nodup
  have h := sum_prune_leafData_mul t (rowSumOne_of_isSymmetricModel ht) hnd α
  rw [hlab, Finset.card_val, Finset.card_univ, Fintype.card_fun, Nat.cast_pow] at h
  have hS : (Fintype.card S : ℝ) ^ Fintype.card L ≠ 0 := by
    have : Nonempty S := ⟨α⟩
    exact pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  simp only [← prune_eq_bruteLik]
  exact mul_right_cancel₀ hS (h.trans (one_mul _).symm)

-- Under the symmetric model, with every taxon labelling exactly one leaf, the probabilities of
-- the states of a taxon given the root state sum to one.
theorem sum_leafStateProb (t : Tree L S ℝ) (ht : IsSymmetricModel t)
    (hlab : leafLabels t = (univ : Finset L).val) (x : L) (α : S) :
    ∑ β, leafStateProb t x α β = 1 := by
  rw [← sum_bruteLik_leafData t ht hlab α]
  exact Finset.sum_fiberwise univ (fun f : L → S => f x) _

-- A taxon that is in each state `β ≠ α` with probability `p` is in state `α` with probability
-- `1 - (r - 1) p`.
theorem leafStateProb_self (t : Tree L S ℝ) (ht : IsSymmetricModel t)
    (hlab : leafLabels t = (univ : Finset L).val) (x : L) (α : S) (p : ℝ)
    (hp : ∀ β, β ≠ α → leafStateProb t x α β = p) :
    leafStateProb t x α α = 1 - ((Fintype.card S : ℝ) - 1) * p := by
  have h := sum_leafStateProb t ht hlab x α
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α),
    Finset.sum_congr rfl fun β hβ => hp β (Finset.ne_of_mem_erase hβ), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.2 ⟨α⟩), Nat.cast_one] at h
  linarith

end Normalization

/-! ### Symmetry of the model -/

section Symmetry

variable [Fintype S] [DecidableEq S]

private theorem IsSymmetricEdge.apply_perm {P : S → S → ℝ} (h : IsSymmetricEdge P) (π : S ≃ S)
    (a b : S) : P (π a) (π b) = P a b := by
  obtain ⟨p, -, -, hP⟩ := h
  simp only [hP, stickyKernel_apply, π.injective.eq_iff]

-- Relabelling the states by a permutation leaves the symmetric model unchanged.
private theorem prune_leafData_perm (π : S ≃ S) : ∀ (t : Tree L S ℝ), IsSymmetricModel t →
    ∀ (f : L → S) (a : S), prune (leafData (π ∘ f)) t (π a) = prune (leafData f) t a
  | .leaf l, _, f, a => by
      simp [prune, leafData, π.injective.eq_iff]
  | .node P l Q r, ⟨hP, hQ, hl, hr⟩, f, a => by
      simp only [prune]
      rw [← π.sum_comp (fun b => P (π a) b * prune (leafData (π ∘ f)) l b),
        ← π.sum_comp (fun b => Q (π a) b * prune (leafData (π ∘ f)) r b)]
      simp only [hP.apply_perm π, hQ.apply_perm π, prune_leafData_perm π l hl f,
        prune_leafData_perm π r hr f]

variable [Fintype L] [DecidableEq L]

-- Under the symmetric model the probability that a taxon is in a state other than the root state
-- does not depend on that state.
theorem leafStateProb_eq_of_ne (t : Tree L S ℝ) (ht : IsSymmetricModel t) (x : L)
    {α β β' : S} (hβ : β ≠ α) (hβ' : β' ≠ α) :
    leafStateProb t x α β = leafStateProb t x α β' := by
  let π : S ≃ S := Equiv.swap β β'
  have hπα : π α = α := Equiv.swap_apply_of_ne_of_ne hβ.symm hβ'.symm
  rw [leafStateProb, leafStateProb, Finset.sum_filter, Finset.sum_filter,
    ← (Equiv.arrowCongr (Equiv.refl L) π).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Equiv.refl_symm, Function.comp_id]
  have hcond : (π ∘ f) x = β ↔ f x = β' := by
    simp only [Function.comp_apply, π]
    exact Equiv.swap_apply_eq_iff.trans (by rw [Equiv.swap_apply_left])
  rw [← prune_eq_bruteLik, ← prune_eq_bruteLik]
  by_cases hf : f x = β'
  · have h₁ : (π ∘ f) x = β := hcond.2 hf
    simp only [h₁, hf, ↓reduceIte]
    conv_lhs => rw [← hπα]
    exact prune_leafData_perm π t ht f α
  · have h₁ : ¬ (π ∘ f) x = β := fun h => hf (hcond.1 h)
    simp only [h₁, hf, ↓reduceIte]

end Symmetry

/-! ### One and two taxa -/

section Accuracy

variable [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]

/-- **Accuracy of Fitch's algorithm on one taxon: $1 - (r - 1)p$.**
Let $S$ be a nonempty finite set of $r$ states, $L$ a finite set of taxa and $t$ a rooted binary
tree whose leaves are labelled by $L$, every taxon labelling exactly one leaf, carrying the
symmetric model $N_r$ on its edges: along every edge $e$ the state changes to each other state
with probability $p_e$, where $0 \le p_e \le 1/r$. Let $\alpha \in S$, $x \in L$ and
$p \in \mathbb{R}$ be such that, given that the root is in state $\alpha$, the taxon $x$ is in
state $\beta$ with probability $p$ for every state $\beta \ne \alpha$. Then the reconstruction
accuracy of Fitch's algorithm applied to $x$ alone, the sum over the sets $R$ of states
containing $\alpha$ of $1/|R|$ times the probability, given the root state $\alpha$, that
Fitch's algorithm on the leaf $x$ returns $R$, is $1 - (r - 1)p$.

Source: derived here; [L. Herbst and M. Fischer, *On the accuracy of ancestral sequence
reconstruction for ultrametric trees with parsimony* (Section 3, p. 7)][herbst2017accuracy]
states it for $r = 4$. -/
theorem reconstructionAccuracy_leaf_eq {W : Type*} (t : Tree L S ℝ) (ht : IsSymmetricModel t)
    (hlab : leafLabels t = (univ : Finset L).val) (x : L) (α : S) (p : ℝ)
    (hp : ∀ β, β ≠ α → leafStateProb t x α β = p) :
    reconstructionAccuracy t (.leaf x : Tree L S W) α = 1 - ((Fintype.card S : ℝ) - 1) * p := by
  rw [reconstructionAccuracy_leaf, leafStateProb_self t ht hlab x α p hp]

/-- **Accuracy of Fitch's algorithm on any two taxa: $1 - (r - 1)p$.**
Let $S$ be a nonempty finite set of $r$ states, $L$ a finite set of taxa and $t$ a rooted binary
tree whose leaves are labelled by $L$, every taxon labelling exactly one leaf, carrying the
symmetric model $N_r$ on its edges: along every edge $e$ the state changes to each other state
with probability $p_e$, where $0 \le p_e \le 1/r$. Let $\alpha \in S$, $x_1, x_2 \in L$ (possibly
equal) and $p \in \mathbb{R}$ be such that, given that the root is in state $\alpha$, each of
$x_1$ and $x_2$ is in state $\beta$ with probability $p$ for every state $\beta \ne \alpha$. Then
the reconstruction accuracy of Fitch's algorithm applied to $x_1$ and $x_2$, run on a tree whose
root has the two leaves $x_1$ and $x_2$, the sum over the sets $R$ of states containing
$\alpha$ of $1/|R|$ times the probability, given the root state $\alpha$, that it returns $R$,
is $1 - (r - 1)p$, wherever $x_1$ and $x_2$ sit in $t$. In particular, when $t$ itself has
exactly the two leaves $x_1$ and $x_2$, the reconstruction accuracy of Fitch's algorithm applied
to all taxa is $1 - (r - 1)p$.

Source: derived here; [L. Herbst and M. Fischer, *On the accuracy of ancestral sequence
reconstruction for ultrametric trees with parsimony* (Corollary 1 and Proposition 1,
pp. 12–13; Corollary 3 and Proposition 2, p. 40)][herbst2017accuracy] states it for $r = 4$
and $r = 3$ on ultrametric trees. -/
theorem reconstructionAccuracy_pair_eq {W : Type*} (t : Tree L S ℝ) (ht : IsSymmetricModel t)
    (hlab : leafLabels t = (univ : Finset L).val) (x₁ x₂ : L) (P Q : S → S → W) (α : S) (p : ℝ)
    (hp₁ : ∀ β, β ≠ α → leafStateProb t x₁ α β = p)
    (hp₂ : ∀ β, β ≠ α → leafStateProb t x₂ α β = p) :
    reconstructionAccuracy t (.node P (.leaf x₁) Q (.leaf x₂)) α =
      1 - ((Fintype.card S : ℝ) - 1) * p := by
  rw [reconstructionAccuracy_pair, leafStateProb_self t ht hlab x₁ α p hp₁,
    leafStateProb_self t ht hlab x₂ α p hp₂]
  ring

end Accuracy

end Domains.Biology.Phylogenetics.FitchReconstructionAccuracy
