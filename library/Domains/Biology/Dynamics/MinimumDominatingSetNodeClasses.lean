/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.OneStepControllability
public import MathlibExt.Combinatorics.SimpleGraph.Domination
public import Mathlib.Data.Fin.Embedding

/-!
# Critical, redundant and neutral nodes in minimum dominating set control

A set $U$ of nodes of a directed network $E$ on finitely many nodes is a dominating set when every
node outside $U$ has an in-neighbour in $U$, and a minimum dominating set (MDS) when no dominating
set has fewer nodes; $N_D(E)$ is the number of nodes of an MDS. An undirected graph is read as the
directed network with an edge each way along every edge.

Nodes are classified in two ways:

* by their membership in the minimum dominating sets: a node is critical when it lies in every MDS,
  redundant when it lies in no MDS, and intermittent otherwise;
* by the effect of deleting the node $v$ with its incident edges, giving the network $E - v$: the
  node is indispensable when $N_D(E - v) > N_D(E)$, dispensable when $N_D(E - v) < N_D(E)$ and
  neutral when $N_D(E - v) = N_D(E)$.

Every indispensable node is critical and every redundant node is neutral, in every network. The
converses fail: a simple graph on six nodes has a node that is critical and neutral.

## Main definitions

* `dominationNumber`: the least number $N_D(E)$ of nodes of a dominating set of $E$.
* `deleteNode`: the network $E - v$.
* `IsCriticalNode`, `IsRedundantNode`, `IsIntermittentNode`: the classes by membership in the
  minimum dominating sets.
* `IsIndispensableNode`, `IsDispensableNode`, `IsNeutralNode`: the classes by the effect of
  deleting the node.

## Main results

* `IsIndispensableNode.isCriticalNode`: every indispensable node is critical.
* `IsRedundantNode.isNeutralNode`: every redundant node is neutral.
* `exists_isCriticalNode_isNeutralNode`: a simple graph on six nodes with a critical neutral node.
* `isCriticalNode_of_isIndispensableNode_and_isNeutralNode_of_isRedundantNode`: the three
  statements together.
* `dominationNumber_adj`: for a simple graph, $N_D$ is its domination number.

## Implementation notes

A network on `n` nodes is a relation `E : Fin n → Fin n → Prop`, with `E j i` an edge from `j` to
`i`, as for `IsDominatingSet` and `IsMinimumDominatingSet`. The network `deleteNode E v` numbers
the nodes other than `v` through `Fin.succAbove v`. In the example of a critical neutral node, the
graph is the 4-cycle `0 - 4 - 1 - 5 - 0` with the path `0 - 2 - 3` attached at `0`: its only
minimum dominating set is `{1, 2}`, and after deleting node `1` the sets `{0, 2}` and `{0, 3}`
still dominate with two nodes, while no single node does.

## References

* [V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha, G. Bagler,
  J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular
  signalling reveals viruses are actively controlling molecular systems*][ravindran2019network]
* [A. Vinayagam, T. E. Gibson, H.-J. Lee, B. Yilmazel, C. Roesel, Y. Hu, Y. Kwon, A. Sharma,
  Y.-Y. Liu, N. Perrimon and A.-L. Barabási, *Controllability analysis of the directed human
  protein interaction network identifies disease genes and drug targets*
  (not read; unverified)][vinayagam2016controllability]
-/

@[expose] public section

namespace Domains.Biology.Dynamics.MinimumDominatingSetNodeClasses

open WantedExt.Biology.OneStepControllabilityWanted

variable {n : ℕ}

/-- **Size of a minimum dominating set.** Let $E$ be a directed network on the nodes
$0, \dots, n - 1$ (none when $n = 0$), where $E(j, i)$ means an edge from $j$ to $i$ (an undirected
graph is read as the network with an edge each way along every edge). A set $U$ of nodes is a
dominating set of $E$ when every node $i$ outside $U$ has an in-neighbour in $U$, that is a node
$j \in U$ with $E(j, i)$. The number $N_D(E)$ is the least number of nodes of a dominating set of
$E$.

Source: [V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha,
G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular
signalling reveals viruses are actively controlling molecular systems* (Methods, minimum
dominating set method)][ravindran2019network]. -/
noncomputable def dominationNumber (E : Fin n → Fin n → Prop) : ℕ :=
  sInf {k : ℕ | ∃ U : Finset (Fin n), IsDominatingSet E U ∧ U.card = k}

/-- **Deleting a node.** Let $E$ be a directed network on the nodes $0, \dots, n$, where $E(j, i)$
means an edge from $j$ to $i$, and let $v$ be one of its nodes. The network $E - v$ is obtained by
deleting $v$ together with its incident edges: its nodes are the $n$ nodes other than $v$,
renumbered $0, \dots, n - 1$ in increasing order (no nodes when $n = 0$), and its edges are the
edges of $E$ between them.

Source: [V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha,
G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular
signalling reveals viruses are actively controlling molecular systems* (Methods, proofs of
Propositions 1 and 2)][ravindran2019network], which deletes a node with its incident edges; the
renumbering is introduced here. -/
def deleteNode (E : Fin (n + 1) → Fin (n + 1) → Prop) (v : Fin (n + 1)) :
    Fin n → Fin n → Prop :=
  fun i j => E (v.succAbove i) (v.succAbove j)

/-- **Critical node.** Let $E$ be a directed network on the nodes $0, \dots, n - 1$ (none when
$n = 0$), where $E(j, i)$ means an edge from $j$ to $i$. A set $U$ of nodes is a dominating set of
$E$ when every node outside $U$ has an in-neighbour in $U$, and a minimum dominating set when,
moreover, no dominating set has fewer nodes. A node $v$ is critical when it belongs to every
minimum dominating set of $E$.

Source: [V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha,
G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular
signalling reveals viruses are actively controlling molecular systems* (Methods, minimum
dominating set method)][ravindran2019network]. -/
def IsCriticalNode (E : Fin n → Fin n → Prop) (v : Fin n) : Prop :=
  ∀ U : Finset (Fin n), IsMinimumDominatingSet E U → v ∈ U

/-- **Redundant node.** Let $E$ be a directed network on the nodes $0, \dots, n - 1$ (none when
$n = 0$), where $E(j, i)$ means an edge from $j$ to $i$. A set $U$ of nodes is a dominating set of
$E$ when every node outside $U$ has an in-neighbour in $U$, and a minimum dominating set when,
moreover, no dominating set has fewer nodes. A node $v$ is redundant when it belongs to no minimum
dominating set of $E$.

Source: [V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha,
G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular
signalling reveals viruses are actively controlling molecular systems* (Methods, minimum
dominating set method)][ravindran2019network]. -/
def IsRedundantNode (E : Fin n → Fin n → Prop) (v : Fin n) : Prop :=
  ∀ U : Finset (Fin n), IsMinimumDominatingSet E U → v ∉ U

/-- **Intermittent node.** Let $E$ be a directed network on the nodes $0, \dots, n - 1$ (none when
$n = 0$), where $E(j, i)$ means an edge from $j$ to $i$. A set $U$ of nodes is a dominating set of
$E$ when every node outside $U$ has an in-neighbour in $U$, and a minimum dominating set when,
moreover, no dominating set has fewer nodes. A node $v$ is intermittent when it is neither in every
minimum dominating set of $E$ nor in none of them: some minimum dominating set of $E$ contains $v$
and some does not.

Source: [V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha,
G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular
signalling reveals viruses are actively controlling molecular systems* (Methods, minimum
dominating set method)][ravindran2019network]. -/
def IsIntermittentNode (E : Fin n → Fin n → Prop) (v : Fin n) : Prop :=
  ¬ IsCriticalNode E v ∧ ¬ IsRedundantNode E v

/-- **Indispensable node.** Let $E$ be a directed network on the nodes $0, \dots, n$, where
$E(j, i)$ means an edge from $j$ to $i$, and let $v$ be one of its nodes. Write $N_D(E)$ for the
least number of nodes of a dominating set of $E$, a set $U$ of nodes such that every node outside
$U$ has an in-neighbour in $U$, and $E - v$ for the network obtained by deleting $v$ with its
incident edges, on the other $n$ nodes renumbered $0, \dots, n - 1$ in increasing order (none when
$n = 0$). The node $v$ is indispensable when deleting it increases the size of a minimum dominating
set: $N_D(E - v) > N_D(E)$.

Source: [V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha,
G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular
signalling reveals viruses are actively controlling molecular systems* (Methods, classification
of nodes by their impact on the size of a minimum dominating set, and Propositions 1 and
2)][ravindran2019network], whose proofs of Propositions 1 and 2 use the class as here; its
classification paragraph writes the inequality the other way round, $N_D > N_D'$ for an
indispensable node, where $N_D'$ is the size after the deletion. The classification of nodes as
indispensable, dispensable or neutral originates in [A. Vinayagam et al., *Controllability
analysis of the directed human protein interaction network identifies disease genes and drug
targets* (Results, "Characterizing the Controllability of the Directed PPI Network", and
Fig. 1A) (not read; unverified)][vinayagam2016controllability], for the minimum number of driver
nodes of structural controllability; the source applies it with $N_D$ the size of a minimum
dominating set. -/
def IsIndispensableNode (E : Fin (n + 1) → Fin (n + 1) → Prop) (v : Fin (n + 1)) : Prop :=
  dominationNumber E < dominationNumber (deleteNode E v)

/-- **Dispensable node.** Let $E$ be a directed network on the nodes $0, \dots, n$, where
$E(j, i)$ means an edge from $j$ to $i$, and let $v$ be one of its nodes. Write $N_D(E)$ for the
least number of nodes of a dominating set of $E$, a set $U$ of nodes such that every node outside
$U$ has an in-neighbour in $U$, and $E - v$ for the network obtained by deleting $v$ with its
incident edges, on the other $n$ nodes renumbered $0, \dots, n - 1$ in increasing order (none when
$n = 0$). The node $v$ is dispensable when deleting it decreases the size of a minimum dominating
set: $N_D(E - v) < N_D(E)$.

Source: [V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha,
G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular
signalling reveals viruses are actively controlling molecular systems* (Methods, classification
of nodes by their impact on the size of a minimum dominating set, and Propositions 1 and
2)][ravindran2019network], whose proofs of Propositions 1 and 2 use the class as here; its
classification paragraph writes the inequality the other way round, $N_D < N_D'$ for a
dispensable node, where $N_D'$ is the size after the deletion. The classification of nodes as
indispensable, dispensable or neutral originates in [A. Vinayagam et al., *Controllability
analysis of the directed human protein interaction network identifies disease genes and drug
targets* (Results, "Characterizing the Controllability of the Directed PPI Network", and
Fig. 1A) (not read; unverified)][vinayagam2016controllability], for the minimum number of driver
nodes of structural controllability; the source applies it with $N_D$ the size of a minimum
dominating set. -/
def IsDispensableNode (E : Fin (n + 1) → Fin (n + 1) → Prop) (v : Fin (n + 1)) : Prop :=
  dominationNumber (deleteNode E v) < dominationNumber E

/-- **Neutral node.** Let $E$ be a directed network on the nodes $0, \dots, n$, where $E(j, i)$
means an edge from $j$ to $i$, and let $v$ be one of its nodes. Write $N_D(E)$ for the least number
of nodes of a dominating set of $E$, a set $U$ of nodes such that every node outside $U$ has an
in-neighbour in $U$, and $E - v$ for the network obtained by deleting $v$ with its incident edges,
on the other $n$ nodes renumbered $0, \dots, n - 1$ in increasing order (none when $n = 0$). The
node $v$ is neutral when deleting it leaves the size of a minimum dominating set unchanged:
$N_D(E - v) = N_D(E)$.

Source: [V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha,
G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular
signalling reveals viruses are actively controlling molecular systems* (Methods, classification
of nodes by their impact on the size of a minimum dominating set, and Propositions 1 and
2)][ravindran2019network]. The classification of nodes as indispensable, dispensable or neutral
originates in [A. Vinayagam et al., *Controllability analysis of the directed human protein
interaction network identifies disease genes and drug targets* (Results,
"Characterizing the Controllability of the Directed PPI Network", and
Fig. 1A) (not read; unverified)][vinayagam2016controllability], for the minimum number of driver
nodes of structural controllability; the source applies it with $N_D$ the size of a minimum
dominating set. -/
def IsNeutralNode (E : Fin (n + 1) → Fin (n + 1) → Prop) (v : Fin (n + 1)) : Prop :=
  dominationNumber (deleteNode E v) = dominationNumber E

section Basic

variable {E : Fin n → Fin n → Prop}

theorem isDominatingSet_univ (E : Fin n → Fin n → Prop) : IsDominatingSet E Finset.univ :=
  fun i hi => absurd (Finset.mem_univ i) hi

theorem exists_isDominatingSet_card_eq_dominationNumber (E : Fin n → Fin n → Prop) :
    ∃ U : Finset (Fin n), IsDominatingSet E U ∧ U.card = dominationNumber E := by
  have hne : {k : ℕ | ∃ U : Finset (Fin n), IsDominatingSet E U ∧ U.card = k}.Nonempty :=
    ⟨_, Finset.univ, isDominatingSet_univ E, rfl⟩
  exact Nat.sInf_mem hne

theorem dominationNumber_le_card {U : Finset (Fin n)} (hU : IsDominatingSet E U) :
    dominationNumber E ≤ U.card :=
  Nat.sInf_le ⟨U, hU, rfl⟩

theorem isMinimumDominatingSet_iff {U : Finset (Fin n)} :
    IsMinimumDominatingSet E U ↔ IsDominatingSet E U ∧ U.card = dominationNumber E := by
  refine ⟨fun hU => ⟨hU.1, le_antisymm ?_ (dominationNumber_le_card hU.1)⟩,
    fun hU => ⟨hU.1, fun V hV => hU.2 ▸ dominationNumber_le_card hV⟩⟩
  obtain ⟨V, hV, hVc⟩ := exists_isDominatingSet_card_eq_dominationNumber E
  exact hVc ▸ hU.2 V hV

theorem exists_isMinimumDominatingSet (E : Fin n → Fin n → Prop) :
    ∃ U : Finset (Fin n), IsMinimumDominatingSet E U := by
  obtain ⟨U, hU, hc⟩ := exists_isDominatingSet_card_eq_dominationNumber E
  exact ⟨U, isMinimumDominatingSet_iff.2 ⟨hU, hc⟩⟩

theorem IsCriticalNode.not_isRedundantNode {v : Fin n} (h : IsCriticalNode E v) :
    ¬ IsRedundantNode E v := fun h' => by
  obtain ⟨U, hU⟩ := exists_isMinimumDominatingSet E
  exact h' U hU (h U hU)

theorem isIntermittentNode_iff {v : Fin n} :
    IsIntermittentNode E v ↔ (∃ U : Finset (Fin n), IsMinimumDominatingSet E U ∧ v ∈ U) ∧
      ∃ U : Finset (Fin n), IsMinimumDominatingSet E U ∧ v ∉ U := by
  simp only [IsIntermittentNode, IsCriticalNode, IsRedundantNode, not_forall, not_not,
    exists_prop]
  exact and_comm

end Basic

section Delete

variable {E : Fin (n + 1) → Fin (n + 1) → Prop} {v : Fin (n + 1)}

theorem isDominatingSet_deleteNode_of_map {T : Finset (Fin n)}
    (hT : IsDominatingSet E (T.map v.succAboveEmb)) : IsDominatingSet (deleteNode E v) T := by
  intro i hi
  obtain ⟨j, hj, hji⟩ := hT (v.succAbove i) fun h => hi ((Finset.mem_map' v.succAboveEmb).1 h)
  obtain ⟨j', hj'T, rfl⟩ := Finset.mem_map.1 hj
  exact ⟨j', hj'T, hji⟩

theorem isDominatingSet_insert_map_of_deleteNode {T : Finset (Fin n)}
    (hT : IsDominatingSet (deleteNode E v) T) :
    IsDominatingSet E (insert v (T.map v.succAboveEmb)) := by
  intro i hi
  rw [Finset.mem_insert, not_or] at hi
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi.1
  obtain ⟨j, hjT, hji⟩ := hT i' fun h => hi.2 (Finset.mem_map_of_mem v.succAboveEmb h)
  exact ⟨v.succAbove j, Finset.mem_insert_of_mem (Finset.mem_map_of_mem v.succAboveEmb hjT), hji⟩

private theorem card_insert_map_succAboveEmb (T : Finset (Fin n)) :
    (insert v (T.map v.succAboveEmb)).card = T.card + 1 := by
  rw [Finset.card_insert_of_notMem, Finset.card_map]
  simp [Fin.succAbove_ne]

private theorem exists_map_succAboveEmb_eq {U : Finset (Fin (n + 1))} (hv : v ∉ U) :
    ∃ T : Finset (Fin n), T.map v.succAboveEmb = U := by
  have hsub : U ⊆ Finset.univ.map v.succAboveEmb := by
    intro x hx
    rw [Finset.map_eq_image, Fin.coe_succAboveEmb, Fin.image_succAbove_univ, Finset.mem_compl,
      Finset.mem_singleton]
    rintro rfl
    exact hv hx
  obtain ⟨T, -, hT⟩ := Finset.subset_map_iff.1 hsub
  exact ⟨T, hT.symm⟩

theorem dominationNumber_deleteNode_le_of_not_isCriticalNode (h : ¬ IsCriticalNode E v) :
    dominationNumber (deleteNode E v) ≤ dominationNumber E := by
  simp only [IsCriticalNode, not_forall, exists_prop] at h
  obtain ⟨U, hU, hvU⟩ := h
  obtain ⟨T, rfl⟩ := exists_map_succAboveEmb_eq hvU
  calc dominationNumber (deleteNode E v) ≤ T.card :=
        dominationNumber_le_card (isDominatingSet_deleteNode_of_map hU.1)
    _ = dominationNumber E := by
        rw [← Finset.card_map v.succAboveEmb, (isMinimumDominatingSet_iff.1 hU).2]

theorem dominationNumber_le_dominationNumber_deleteNode_add_one :
    dominationNumber E ≤ dominationNumber (deleteNode E v) + 1 := by
  obtain ⟨T, hT, hTc⟩ := exists_isDominatingSet_card_eq_dominationNumber (deleteNode E v)
  calc dominationNumber E ≤ (insert v (T.map v.succAboveEmb)).card :=
        dominationNumber_le_card (isDominatingSet_insert_map_of_deleteNode hT)
    _ = dominationNumber (deleteNode E v) + 1 := by rw [card_insert_map_succAboveEmb, hTc]

/-- **Indispensable nodes are critical.** Let $E$ be a directed network on the nodes
$0, \dots, n$, where $E(j, i)$ means an edge from $j$ to $i$ (an undirected graph is read as the
network with an edge each way along every edge), and let $v$ be one of its nodes. Write $N_D(E)$
for the least number of nodes of a dominating set of $E$, a set $U$ of nodes such that every node
outside $U$ has an in-neighbour in $U$, and $E - v$ for the network obtained by deleting $v$ with
its incident edges, on the other $n$ nodes renumbered $0, \dots, n - 1$ in increasing order (none
when $n = 0$). If $N_D(E - v) > N_D(E)$, then $v$ belongs to every minimum dominating set of $E$,
that is to every dominating set of $E$ with the least number of nodes.

Source: [V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha,
G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular
signalling reveals viruses are actively controlling molecular systems* (Methods, Proposition
1)][ravindran2019network], which is proved there for undirected graphs, with the remark that the
proofs apply to directed networks too. -/
theorem IsIndispensableNode.isCriticalNode (h : IsIndispensableNode E v) :
    IsCriticalNode E v := by
  by_contra hc
  exact (dominationNumber_deleteNode_le_of_not_isCriticalNode hc).not_gt h

/-- **Redundant nodes are neutral.** Let $E$ be a directed network on the nodes $0, \dots, n$,
where $E(j, i)$ means an edge from $j$ to $i$ (an undirected graph is read as the network with an
edge each way along every edge), and let $v$ be one of its nodes. Write $N_D(E)$ for the least
number of nodes of a dominating set of $E$, a set $U$ of nodes such that every node outside $U$
has an in-neighbour in $U$, and $E - v$ for the network obtained by deleting $v$ with its incident
edges, on the other $n$ nodes renumbered $0, \dots, n - 1$ in increasing order (none when $n = 0$).
If $v$ belongs to no minimum dominating set of $E$, that is to no dominating set of $E$ with the
least number of nodes, then $N_D(E - v) = N_D(E)$.

Source: [V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha,
G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular
signalling reveals viruses are actively controlling molecular systems* (Methods, Proposition
2)][ravindran2019network], which is proved there for undirected graphs, with the remark that the
proofs apply to directed networks too. -/
theorem IsRedundantNode.isNeutralNode (h : IsRedundantNode E v) : IsNeutralNode E v := by
  have hnc : ¬ IsCriticalNode E v := fun hc => hc.not_isRedundantNode h
  refine le_antisymm (dominationNumber_deleteNode_le_of_not_isCriticalNode hnc) ?_
  by_contra hlt
  obtain ⟨T, hT, hTc⟩ := exists_isDominatingSet_card_eq_dominationNumber (deleteNode E v)
  have hU := isDominatingSet_insert_map_of_deleteNode hT
  have hcard : (insert v (T.map v.succAboveEmb)).card = dominationNumber E :=
    le_antisymm (by rw [card_insert_map_succAboveEmb, hTc]; omega) (dominationNumber_le_card hU)
  exact h _ (isMinimumDominatingSet_iff.2 ⟨hU, hcard⟩) (Finset.mem_insert_self v _)

end Delete

section Example

-- The edges of the example graph: the 4-cycle `0 - 4 - 1 - 5 - 0` and the path `0 - 2 - 3`.
private def exampleEdges : List (ℕ × ℕ) := [(0, 2), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3)]

private def exampleGraph : SimpleGraph (Fin 6) where
  Adj i j := (i.val, j.val) ∈ exampleEdges ∨ (j.val, i.val) ∈ exampleEdges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelExampleGraphAdj : DecidableRel exampleGraph.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val, j.val) ∈ exampleEdges ∨ (j.val, i.val) ∈ exampleEdges))

private theorem two_le_dominationNumber {m : ℕ} {E : Fin m → Fin m → Prop}
    (h0 : ¬ IsDominatingSet E ∅) (h1 : ∀ a, ¬ IsDominatingSet E {a}) :
    2 ≤ dominationNumber E := by
  obtain ⟨U, hU, hc⟩ := exists_isDominatingSet_card_eq_dominationNumber E
  rw [← hc]
  by_contra hlt
  rcases (show U.card = 0 ∨ U.card = 1 by omega) with h | h
  · exact h0 (Finset.card_eq_zero.1 h ▸ hU)
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    exact h1 a hU

private theorem isCriticalNode_of_dominationNumber_eq_two {m : ℕ} {E : Fin m → Fin m → Prop}
    {v : Fin m} (h2 : dominationNumber E = 2)
    (hpair : ∀ a b, IsDominatingSet E {a, b} → a ≠ b → a = v ∨ b = v) : IsCriticalNode E v := by
  intro U hU
  obtain ⟨hdom, hc⟩ := isMinimumDominatingSet_iff.1 hU
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (hc.trans h2)
  rcases hpair a b hdom hab with rfl | rfl <;> simp

private theorem example_dominationNumber : dominationNumber exampleGraph.Adj = 2 := by
  refine le_antisymm ((dominationNumber_le_card (U := {1, 2}) ?_).trans (by decide)) ?_
  · unfold IsDominatingSet
    decide
  · apply two_le_dominationNumber <;> unfold IsDominatingSet <;> decide

private theorem example_dominationNumber_deleteNode :
    dominationNumber (deleteNode exampleGraph.Adj 1) = 2 := by
  refine le_antisymm ((dominationNumber_le_card (U := {0, 1}) ?_).trans (by decide)) ?_
  · unfold IsDominatingSet deleteNode
    decide
  · apply two_le_dominationNumber <;> unfold IsDominatingSet deleteNode <;> decide

/-- **A critical neutral node.** There are a simple graph $G$ on the nodes $0, \dots, 5$ and a
node $v$ of $G$ such that, reading $G$ as the directed network with an edge each way along every
edge, $v$ is critical and neutral for minimum dominating sets. Here a set $U$ of nodes is a
dominating set when every node outside $U$ is adjacent to a node of $U$, and a minimum dominating
set when, moreover, no dominating set has fewer nodes; $N_D$ denotes the least number of nodes of
a dominating set. The node $v$ belongs to every minimum dominating set of $G$, and deleting $v$
with its incident edges, which leaves a graph on the other five nodes renumbered $0, \dots, 4$ in
increasing order, does not change $N_D$.

Source: derived here. [V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco,
V. Sunitha, G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of
intracellular signalling reveals viruses are actively controlling molecular systems* (Methods,
before Proposition 1)][ravindran2019network] states that a node can be critical and neutral, for
undirected and for directed networks. -/
theorem exists_isCriticalNode_isNeutralNode :
    ∃ (G : SimpleGraph (Fin 6)) (v : Fin 6), IsCriticalNode G.Adj v ∧ IsNeutralNode G.Adj v := by
  refine ⟨exampleGraph, 1, isCriticalNode_of_dominationNumber_eq_two example_dominationNumber ?_,
    example_dominationNumber_deleteNode.trans example_dominationNumber.symm⟩
  unfold IsDominatingSet
  decide

end Example

/-- **Node classes in minimum dominating set control.** For a directed network $E$ on the nodes
$0, \dots, n$, where $E(j, i)$ means an edge from $j$ to $i$ (an undirected graph is read as the
network with an edge each way along every edge), a set $U$ of nodes is a dominating set when every
node outside $U$ has an in-neighbour in $U$, and a minimum dominating set when, moreover, no
dominating set has fewer nodes; $N_D(E)$ is the least number of nodes of a dominating set. For a
node $v$, the network $E - v$ is obtained by deleting $v$ with its incident edges, on the other
$n$ nodes renumbered $0, \dots, n - 1$ in increasing order (none when $n = 0$). A node is critical
when it belongs to every minimum dominating set, redundant when it belongs to none, indispensable
when $N_D(E - v) > N_D(E)$ and neutral when $N_D(E - v) = N_D(E)$. Then:

1. in every such network, every indispensable node is critical;
2. in every such network, every redundant node is neutral;
3. some simple graph on the nodes $0, \dots, 5$, read as the network with an edge each way along
   every edge, has a node that is critical and neutral.

Source: [V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha,
G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular
signalling reveals viruses are actively controlling molecular systems* (Methods, Propositions 1
and 2, and the example before them)][ravindran2019network], which proves the first two statements
for undirected graphs, with the remark that the proofs apply to directed networks too; the
example graph of the third statement is derived here. -/
theorem isCriticalNode_of_isIndispensableNode_and_isNeutralNode_of_isRedundantNode :
    (∀ (n : ℕ) (E : Fin (n + 1) → Fin (n + 1) → Prop) (v : Fin (n + 1)),
      IsIndispensableNode E v → IsCriticalNode E v) ∧
    (∀ (n : ℕ) (E : Fin (n + 1) → Fin (n + 1) → Prop) (v : Fin (n + 1)),
      IsRedundantNode E v → IsNeutralNode E v) ∧
    ∃ (G : SimpleGraph (Fin 6)) (v : Fin 6), IsCriticalNode G.Adj v ∧ IsNeutralNode G.Adj v :=
  ⟨fun _ _ _ h => h.isCriticalNode, fun _ _ _ h => h.isNeutralNode,
    exists_isCriticalNode_isNeutralNode⟩

theorem isDominatingSet_adj_iff (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    IsDominatingSet G.Adj U ↔ G.IsDominating ↑U := by
  simp only [IsDominatingSet, SimpleGraph.IsDominating, Finset.mem_coe]
  exact forall_congr' fun i => by tauto

/-- **Minimum dominating sets of a simple graph.** Let $G$ be a simple graph on the nodes
$0, \dots, n - 1$ (none when $n = 0$), read as the directed network with an edge each way along
every edge of $G$. The least number of nodes of a dominating set of this network, a set $U$ of
nodes such that every node outside $U$ is adjacent to a node of $U$, equals the domination number
of $G$, the least number of vertices of a set $S$ such that every vertex lies in $S$ or is adjacent
to a vertex of $S$.

Source: derived here. -/
theorem dominationNumber_adj (G : SimpleGraph (Fin n)) :
    dominationNumber G.Adj = G.dominationNumber := by
  obtain ⟨S, hS, hSd⟩ := G.exists_dominationNumber_eq_card
  obtain ⟨U, hU, hUc⟩ := exists_isDominatingSet_card_eq_dominationNumber G.Adj
  refine le_antisymm ?_ ?_
  · exact hS ▸ dominationNumber_le_card ((isDominatingSet_adj_iff G S).2 hSd)
  · exact hUc ▸ G.dominationNumber_le_card ((isDominatingSet_adj_iff G U).1 hU)

end Domains.Biology.Dynamics.MinimumDominatingSetNodeClasses
