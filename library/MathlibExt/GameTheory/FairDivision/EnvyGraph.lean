/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice.Nat

/-!
# The envy graph and most envious agents of a partial allocation, and envy-cycle rotation

For monotone valuations `v` and a partial allocation `X` (pairwise disjoint bundles, some goods
possibly unallocated), this file defines the envy graph of `X`, the smallest size of an envied
subset of a set of goods, the most envious agents of a set and the champions of an unallocated
good, and proves that rotating the bundles along a directed cycle of the envy graph preserves EFX
and weakly improves every agent, and that repeated rotation reaches an EFX allocation whose envy
graph is acyclic.

## Main definitions

* `envyGraph v X`: the envy graph, a `Digraph` on the agents.
* `minEnviedCard v X S`: the smallest size of a subset of `S` that some agent envies.
* `IsMostEnviousAgent v X S i`: agent `i` is a most envious agent of `S`.
* `Champions v X j i g`: agent `j` champions the unallocated good `g` with respect to agent `i`.
* `rotate X c` and `IsRotationStep v X Y`: rotation of the bundles along a list of agents, and one
  rotation along a directed cycle of the envy graph.

## Main results

* `rotate_spec`: rotating an EFX allocation along a directed cycle of its envy graph gives an EFX
  allocation in which every agent is weakly better off, every agent on the cycle strictly, with
  the same multiset of bundles and the same pool.
* `exists_reflTransGen_isRotationStep`: from an EFX allocation, repeated rotation reaches an EFX
  allocation whose envy graph is acyclic, without decreasing any agent's value.

## Implementation notes

* **Model.** Valuations and partial allocations are `ValuationProfile` and `PartialAllocation`
  of `MathlibExt.GameTheory.FairDivision.PartialEFXAllocation`: nonnegative monotone valuations
  with `v i ∅ = 0`, and pairwise disjoint bundles. A partial allocation is EFX when
  `(partialEFXPredicate v X).1` holds.
* **The smallest envied size.** `minEnviedCard v X S` is the infimum of the sizes of the subsets
  of `S` that some agent envies; it is `0` when no agent envies `S`, a case in which the source
  leaves it undefined. As `v k ∅ = 0`, an envied set is nonempty, and the infimum is positive
  exactly when some agent envies `S`, which `IsMostEnviousAgent` asks for explicitly.
* **Cycles.** A directed cycle `i₁ → ⋯ → iₖ → i₁` is the list `[i₁, …, iₖ]` of distinct agents
  with an arc from each `i` in it to `c.formPerm i` (Mathlib's `List.formPerm` sends `iₗ` to
  `iₗ₊₁` and `iₖ` to `i₁`). The envy graph has no loops, and its directed cycles have length at
  least `2`. Acyclicity is `Digraph.IsAcyclic`: no agent reaches itself by a directed walk of
  positive length. A closed walk is reduced to a directed cycle by
  `Digraph.exists_cycle_of_not_isAcyclic`, which holds for any digraph.
* **Main's envy-cycle rotations.** Main's `Indivisible.rotateAlloc` rotates complete allocations
  for additive valuations, preserving EF1 (`Indivisible.rotate_isEF1`). Main's
  `MathlibExt.GameTheory.FairDivision.EnvyCycleElimination` has envy cycles (`Cycle`, indexed by
  `ZMod`) and their rotation (`reassign`) for partial allocations encoded as `A : γ → Option ι`
  with real-valued valuations, proves that rotation preserves EF1, and bounds the rotations by the
  number of envy edges, which each rotation decreases (`Cycle.card_envyEdges_lt`). Neither is
  stated on `PartialAllocation` and `ValuationProfile`, the model of `partialEFXPredicate`, and
  neither states EFX preservation or the strict gains on the cycle.
* **Reaching an acyclic envy graph.** Each rotation strictly increases the sum of the agents'
  values, and rotations only permute the bundles, of which there are finitely many permutations;
  the proof inducts on the number of permutations of the bundles of `X` with a larger sum.
* **Related notions.** The most envious agents here are those of Chaudhury, Garg and Mehlhorn,
  through the smallest envied size. Chaudhury, Kavitha, Mehlhorn and Sgouritsa call an agent most
  envious of `S` when it envies an inclusion-wise minimal envied subset of `S`, a weaker
  condition.

## References

* B. R. Chaudhury, T. Kavitha, K. Mehlhorn and A. Sgouritsa, *A little charity guarantees almost
  envy-freeness*, SIAM Journal on Computing 50(4) (2021), 1336–1358 (SODA 2020); numbering of
  arXiv:1907.04596v3 (the version read).
* B. R. Chaudhury, J. Garg and K. Mehlhorn, *EFX exists for three agents*, Journal of the ACM
  71(1) (2024), 1–27 (EC 2020); numbering of arXiv:2002.05119v3 (the version read).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.EnvyGraph

open Finset MathlibExt.GameTheory.FairDivision.PartialEFXAllocation

variable {ι γ : Type*}

/-- **Envy graph.** Let each agent $i$ have a monotone valuation $v_i$ on the finite sets of goods,
with $v_i(\emptyset) = 0$, and let $X$ be a partial allocation: pairwise disjoint finite bundles
$X_i$ of goods, one for each agent, with some goods possibly unallocated. The envy graph of $X$ is
the directed graph on the agents with an arc $i \to j$ exactly when $v_i(X_i) < v_i(X_j)$, that is,
when agent $i$ envies the bundle of agent $j$.

Source: B. R. Chaudhury, T. Kavitha, K. Mehlhorn and A. Sgouritsa, *A little charity guarantees
almost envy-freeness*, SIAM Journal on Computing 50(4) (2021), 1336–1358, Definition 1 (p. 8;
numbering of arXiv:1907.04596v3, the version read); also B. R. Chaudhury, J. Garg and K. Mehlhorn,
*EFX exists for three agents*, Journal of the ACM 71(1) (2024), 1–27, the envy graph $E_X$ in §2 (p.
7; numbering of arXiv:2002.05119v3, the version read), which is stated there for three agents with
additive valuations. -/
def envyGraph (v : ValuationProfile ι γ) (X : PartialAllocation ι γ) : Digraph ι where
  Adj i j := v.val i (X.val i) < v.val i (X.val j)

/-- **Smallest size of an envied subset.** Let each agent $i$ have a monotone valuation $v_i$ on the
finite sets of goods, with $v_i(\emptyset) = 0$, and let $X$ be a partial allocation: pairwise
disjoint finite bundles $X_i$ of goods, one for each agent, with some goods possibly unallocated.
For a finite set $S$ of goods, $\kappa_X(S)$ is the smallest size $|Z|$ of a subset $Z \subseteq S$
that some agent $k$ envies, $v_k(X_k) < v_k(Z)$, and $\kappa_X(S) = 0$ when no agent envies a subset
of $S$.

Source: introduced here, for $\kappa_X(S)$ of B. R. Chaudhury, J. Garg and K. Mehlhorn, *EFX exists
for three agents*, Journal of the ACM 71(1) (2024), 1–27, §2 (p. 6; numbering of arXiv:2002.05119v3,
the version read), which is stated there for three agents with additive valuations and a set $S$
that some agent envies. -/
noncomputable def minEnviedCard (v : ValuationProfile ι γ) (X : PartialAllocation ι γ)
    (S : Finset γ) : ℕ :=
  sInf {n | ∃ Z ⊆ S, Z.card = n ∧ ∃ k, v.val k (X.val k) < v.val k Z}

/-- **Most envious agent.** Let each agent $i$ have a monotone valuation $v_i$ on the finite sets of
goods, with $v_i(\emptyset) = 0$, and let $X$ be a partial allocation: pairwise disjoint finite
bundles $X_i$ of goods, one for each agent, with some goods possibly unallocated. For a finite set
$S$ of goods, let $\kappa_X(S)$ be the smallest size $|Z|$ of a subset $Z \subseteq S$ that some
agent $k$ envies, $v_k(X_k) < v_k(Z)$. If some agent envies $S$, agent $i$ is a most envious agent
of $S$ when $v_i(X_i) < v_i(Z)$ for some $Z \subseteq S$ with $|Z| = \kappa_X(S)$.

Source: introduced here, for the most envious agents $A_X(S)$ of B. R. Chaudhury, J. Garg and K.
Mehlhorn, *EFX exists for three agents*, Journal of the ACM 71(1) (2024), 1–27, §2 (p. 6; numbering
of arXiv:2002.05119v3, the version read), which are stated there for three agents with additive
valuations. -/
def IsMostEnviousAgent (v : ValuationProfile ι γ) (X : PartialAllocation ι γ) (S : Finset γ)
    (i : ι) : Prop :=
  (∃ k, v.val k (X.val k) < v.val k S) ∧
    ∃ Z ⊆ S, Z.card = minEnviedCard v X S ∧ v.val i (X.val i) < v.val i Z

/-- **Champion.** Let the agents and the goods form finite sets, each agent $i$ with a monotone
valuation $v_i$ on the sets of goods, with $v_i(\emptyset) = 0$, and let $X$ be a partial
allocation: pairwise disjoint bundles $X_i$ of goods, one for each agent, with the goods of no
bundle forming the pool $P_X$. For a set $S$ of goods, let $\kappa_X(S)$ be the smallest size $|Z|$
of a subset $Z \subseteq S$ that some agent $k$ envies, $v_k(X_k) < v_k(Z)$. Agent $j$ champions a
good $g \in P_X$ with respect to agent $i$ when some agent envies $X_i \cup \{g\}$ and
$v_j(X_j) < v_j(Z)$ for some $Z \subseteq X_i \cup \{g\}$ with $|Z| = \kappa_X(X_i \cup \{g\})$.

Source: introduced here, for the champions of B. R. Chaudhury, J. Garg and K. Mehlhorn, *EFX exists
for three agents*, Journal of the ACM 71(1) (2024), 1–27, §2 (p. 6; numbering of arXiv:2002.05119v3,
the version read), which are stated there for three agents with additive valuations, with the roles
of $i$ and $j$ exchanged. -/
def Champions [Fintype ι] [Fintype γ] [DecidableEq γ] (v : ValuationProfile ι γ)
    (X : PartialAllocation ι γ) (j i : ι) (g : γ) : Prop :=
  g ∈ unallocatedPool X ∧ IsMostEnviousAgent v X (insert g (X.val i)) j

section Rotation

variable [DecidableEq ι]

-- The rotation of `X` along `c`: each agent `i` gets the bundle of `c.formPerm i`, so each agent
-- of `c` gets the bundle of the next one and every other agent keeps its bundle.
@[nolint docBlame]
def rotate (X : PartialAllocation ι γ) (c : List ι) : PartialAllocation ι γ :=
  ⟨fun i => X.val (c.formPerm i), fun _ _ hij => X.property ((c.formPerm).injective.ne hij)⟩

-- One rotation of the bundles along a directed cycle `i₁ → ⋯ → iₖ → i₁` of the envy graph, given
-- as the nonempty list `c = [i₁, …, iₖ]` of distinct agents with an arc from each `i` in it to
-- `c.formPerm i`.
@[nolint docBlame]
def IsRotationStep (v : ValuationProfile ι γ) (X Y : PartialAllocation ι γ) : Prop :=
  ∃ c : List ι, c ≠ [] ∧ (c.Nodup ∧ ∀ i ∈ c, (envyGraph v X).Adj i (c.formPerm i)) ∧
    Y = rotate X c

-- The bundle of an agent after the rotation is the bundle of the next agent of the list.
theorem rotate_val (X : PartialAllocation ι γ) (c : List ι) (i : ι) :
    (rotate X c).val i = X.val (c.formPerm i) :=
  rfl

-- An agent off the list keeps its bundle.
theorem rotate_val_of_notMem (X : PartialAllocation ι γ) {c : List ι} {i : ι} (hi : i ∉ c) :
    (rotate X c).val i = X.val i := by
  rw [rotate_val, List.formPerm_apply_of_notMem hi]

-- Along a directed cycle of the envy graph, every agent weakly gains, an agent of the cycle
-- strictly.
private theorem le_rotate {v : ValuationProfile ι γ} {X : PartialAllocation ι γ} {c : List ι}
    (hc : ∀ i ∈ c, (envyGraph v X).Adj i (c.formPerm i)) (i : ι) :
    v.val i (X.val i) ≤ v.val i ((rotate X c).val i) := by
  by_cases hi : i ∈ c
  · exact (hc i hi).le
  · rw [rotate_val_of_notMem X hi]

-- Rotation only permutes the bundles, so it keeps their union.
private theorem biUnion_rotate [Fintype ι] [DecidableEq γ] (X : PartialAllocation ι γ)
    (c : List ι) : univ.biUnion (rotate X c).val = univ.biUnion X.val := by
  ext g
  simp only [mem_biUnion, mem_univ, true_and, rotate_val]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨c.formPerm.symm j, by rwa [Equiv.apply_symm_apply]⟩

/-- **Envy-cycle rotation preserves EFX and weakly improves every agent.** Let the agents and the
goods form finite sets, each agent $i$ with a monotone valuation $v_i$ on the sets of goods, with
$v_i(\emptyset) = 0$. Let $X$ be a partial allocation, pairwise disjoint bundles $X_i$ of goods with
the goods of no bundle forming the pool $P_X$, that is EFX: $v_i(X_j \setminus \{g\}) \le v_i(X_i)$
for all agents $i, j$ and every $g \in X_j$. Let $i_1 \to i_2 \to \dots \to i_k \to i_1$, with
$k \ge 0$, be a directed cycle of distinct agents in the envy graph of $X$, which has an arc
$i \to j$ when $v_i(X_i) < v_i(X_j)$. Let $X'$ give each $i_l$ the bundle $X_{i_{l+1}}$, with
$i_{k+1} = i_1$, and keep every other bundle. Then $X'$ is EFX, $v_i(X_i) \le v_i(X'_i)$ for every
agent $i$, with strict inequality for the agents of the cycle, the bundles of $X'$ are those of $X$,
counted with multiplicity, and $P_{X'} = P_X$.

Source: B. R. Chaudhury, T. Kavitha, K. Mehlhorn and A. Sgouritsa, *A little charity guarantees
almost envy-freeness*, SIAM Journal on Computing 50(4) (2021), 1336–1358, Lemma 2 and its proof (pp.
8–9; numbering of arXiv:1907.04596v3, the version read). -/
theorem rotate_spec [Fintype ι] [Fintype γ] [DecidableEq γ] {v : ValuationProfile ι γ}
    {X : PartialAllocation ι γ} (hX : (partialEFXPredicate v X).1) {c : List ι}
    (hc : c.Nodup ∧ ∀ i ∈ c, (envyGraph v X).Adj i (c.formPerm i)) :
    (partialEFXPredicate v (rotate X c)).1 ∧
      (∀ i, v.val i (X.val i) ≤ v.val i ((rotate X c).val i)) ∧
      (∀ i ∈ c, v.val i (X.val i) < v.val i ((rotate X c).val i)) ∧
      Multiset.map (rotate X c).val univ.val = Multiset.map X.val univ.val ∧
      unallocatedPool (rotate X c) = unallocatedPool X := by
  refine ⟨(partialEFXPredicate v (rotate X c)).2.2 fun i j g hg => ?_, le_rotate hc.2,
    fun i hi => hc.2 i hi, ?_, ?_⟩
  · rw [rotate_val] at hg ⊢
    exact ((partialEFXPredicate v X).2.1 hX i _ g hg).trans (le_rotate hc.2 i)
  · change Multiset.map (X.val ∘ c.formPerm) univ.val = _
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  · rw [unallocatedPool, unallocatedPool, biUnion_rotate]

-- The sum of the agents' values for their bundles.
private noncomputable def welfare [Fintype ι] (v : ValuationProfile ι γ)
    (Y : ι → Finset γ) : NNReal :=
  ∑ i, v.val i (Y i)

-- A rotation along a directed cycle of the envy graph strictly increases the sum of the values.
private theorem welfare_lt_rotate [Fintype ι] {v : ValuationProfile ι γ}
    {X : PartialAllocation ι γ} {c : List ι} (hne : c ≠ [])
    (hc : ∀ i ∈ c, (envyGraph v X).Adj i (c.formPerm i)) :
    welfare v X.val < welfare v (rotate X c).val := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil c hne
  exact Finset.sum_lt_sum (fun j _ => le_rotate hc j) ⟨i, mem_univ i, hc i hi⟩

/-- **Envy-cycle elimination reaches an acyclic envy graph.** Let the agents and the goods form
finite sets, each agent $i$ with a monotone valuation $v_i$ on the sets of goods, with
$v_i(\emptyset) = 0$, and let $X$ be a partial allocation, pairwise disjoint bundles $X_i$ of goods,
that is EFX: $v_i(X_j \setminus \{g\}) \le v_i(X_i)$ for all agents $i, j$ and every $g \in X_j$.
The envy graph of an allocation $Y$ has an arc $i \to j$ when $v_i(Y_i) < v_i(Y_j)$, and rotating
$Y$ along a directed cycle $i_1 \to \dots \to i_k \to i_1$ of distinct agents, $k \ge 1$, gives each
$i_l$ the bundle $Y_{i_{l+1}}$, with $i_{k+1} = i_1$, and keeps every other bundle. Then finitely
many such rotations lead from $X$ to a partial allocation $Y$ that is EFX, whose envy graph is
acyclic (no agent reaches itself by a directed walk of positive length), and with
$v_i(X_i) \le v_i(Y_i)$ for every agent $i$.

Source: derived here, for the remark after Definition 1 (p. 8) of B. R. Chaudhury, T. Kavitha, K.
Mehlhorn and A. Sgouritsa, *A little charity guarantees almost envy-freeness*, SIAM Journal on
Computing 50(4) (2021), 1336–1358 (numbering of arXiv:1907.04596v3, the version read), which, with
their Lemma 2, says that cycles can be removed from the envy graph, keeping it acyclic. -/
theorem exists_reflTransGen_isRotationStep [Fintype ι] [Fintype γ] [DecidableEq γ]
    {v : ValuationProfile ι γ} {X : PartialAllocation ι γ} (hX : (partialEFXPredicate v X).1) :
    ∃ Y, Relation.ReflTransGen (IsRotationStep v) X Y ∧ (partialEFXPredicate v Y).1 ∧
      (envyGraph v Y).IsAcyclic ∧ ∀ i, v.val i (X.val i) ≤ v.val i (Y.val i) := by
  classical
  -- The permutations of the bundles of `X` whose sum of values exceeds that of `Y`.
  let above : NNReal → Finset (Equiv.Perm ι) := fun w =>
    univ.filter fun σ => w < welfare v (X.val ∘ σ)
  suffices h : ∀ n, ∀ Y : PartialAllocation ι γ, (above (welfare v Y.val)).card = n →
      (∃ τ : Equiv.Perm ι, Y.val = X.val ∘ τ) → (partialEFXPredicate v Y).1 →
      (∀ i, v.val i (X.val i) ≤ v.val i (Y.val i)) →
      ∃ Z, Relation.ReflTransGen (IsRotationStep v) Y Z ∧ (partialEFXPredicate v Z).1 ∧
        (envyGraph v Z).IsAcyclic ∧ ∀ i, v.val i (X.val i) ≤ v.val i (Z.val i) by
    exact h _ X rfl ⟨1, rfl⟩ hX fun _ => le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y hn ⟨τ, hτ⟩ hY hXY
  by_cases hacyc : (envyGraph v Y).IsAcyclic
  · exact ⟨Y, Relation.ReflTransGen.refl, hY, hacyc, hXY⟩
  · obtain ⟨c, hne, hc⟩ := (envyGraph v Y).exists_cycle_of_not_isAcyclic hacyc
    obtain ⟨hY', hle, -, -, -⟩ := rotate_spec hY hc
    have hlt := welfare_lt_rotate hne hc.2
    have hτ' : (rotate Y c).val = X.val ∘ (τ * c.formPerm) := by
      funext i
      simp [rotate_val, hτ]
    have hsub : above (welfare v (rotate Y c).val) ⊂ above (welfare v Y.val) := by
      refine Finset.ssubset_iff_of_subset (fun σ hσ => ?_) |>.2 ⟨τ * c.formPerm, ?_, ?_⟩
      · simp only [above, mem_filter, mem_univ, true_and] at hσ ⊢
        exact hlt.trans hσ
      · exact Finset.mem_filter.2 ⟨mem_univ _, hτ' ▸ hlt⟩
      · intro hmem
        have h := (Finset.mem_filter.1 hmem).2
        rw [← hτ'] at h
        exact lt_irrefl _ h
    obtain ⟨Z, hYZ, hZ, hZc, hXZ⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) (rotate Y c) rfl
      ⟨τ * c.formPerm, hτ'⟩ hY' fun i => (hXY i).trans (hle i)
    exact ⟨Z, Relation.ReflTransGen.head ⟨c, hne, hc, rfl⟩ hYZ, hZ, hZc, hXZ⟩

end Rotation

end MathlibExt.GameTheory.FairDivision.EnvyGraph
