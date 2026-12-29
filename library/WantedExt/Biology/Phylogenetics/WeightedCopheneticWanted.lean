/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.RealExpRAM
public import Domains.Biology.Phylogenetics.WeightedCophenetic
public import WantedExt.Biology.SupportTreeRankingWanted

/-!
# Targets for the weighted total cophenetic index

The targets concern block roots, block weights and the time bound for general networks
presented as arc arrays. The tree identity is
`Domains.Biology.Phylogenetics.WeightedCophenetic.weightedTotal_of_tree`.

The ATLAS page *Weighted total cophenetic index of a phylogenetic network* credits
Linda Knüver, Mareike Fischer, Marc Hellmuth and Kristina Wicke, *The weighted total
cophenetic index: A novel balance index for phylogenetic networks*, Discrete Applied
Mathematics 359 (2024), 89–142, with numbering here from arXiv:2307.08654v2,
Lemmas A.3 and A.6(1) and Propositions B.9, D.3 and D.5 (not read; unverified).
-/

public section

namespace Domains.Biology.Phylogenetics.WeightedCophenetic

open Finset FewReticulationNetworkCounts
open Cslib.Computability.RealExpRAM
open WantedExt.Biology.SupportTreeRankingWanted (networkInput networkGraph)

variable {V : Type*} [Fintype V] {G : Digraph V} {r : V} {B : Finset V}

/-- Knüver, Fischer, Hellmuth and Wicke state that each non-trivial block of a rooted
phylogenetic network has exactly one vertex from which all vertices of the block are reachable.

Source: Knüver, Fischer, Hellmuth and Wicke, arXiv:2307.08654v2,
Lemma A.3 (not read; unverified). -/
theorem_wanted rootedBlock_existsUnique (hG : IsPhyloDAG G r) (hB : IsNontrivialBlock G B) :
    ∃! b, IsBlockRoot G B b

/-- In a lantern with root $b$ and lowest vertex $z$, each other vertex lies on a two-arc
path from $b$ to $z$. The only additional arc allowed in the block is $b \to z$. -/
def IsLantern (G : Digraph V) (B : Finset V) (b z : V) : Prop :=
  (∀ x ∈ B, x ≠ b → x ≠ z → G.Adj b x ∧ G.Adj x z) ∧
    ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → x = b ∨ y = z

open Classical in
/-- A crescent with root $b$ and lowest vertex $z$ has a directed Hamiltonian path from $b$
to $z$ and the direct arc $b \to z$; all other arcs inside it must also end at $z$. -/
def IsCrescent (G : Digraph V) (B : Finset V) (b z : V) : Prop :=
  G.Adj b z ∧ ∃ p ∈ G.paths, p.head? = some b ∧ p.getLast? = some z ∧ p.toFinset = B ∧
    ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → (x, y) ∈ p.zip p.tail ∨ y = z

open Classical in
/-- A full moon with root $b$ and lowest vertex $z$ consists of two directed paths from $b$
to $z$ with disjoint interiors and lengths differing by at most one. -/
def IsFullMoon (G : Digraph V) (B : Finset V) (b z : V) : Prop :=
  ∃ p ∈ G.paths, ∃ q ∈ G.paths,
    p.head? = some b ∧ q.head? = some b ∧ p.getLast? = some z ∧ q.getLast? = some z ∧
    p.toFinset ∪ q.toFinset = B ∧ p.toFinset ∩ q.toFinset = {b, z} ∧
    p.length ≤ q.length + 1 ∧ q.length ≤ p.length + 1 ∧
    ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → (x, y) ∈ p.zip p.tail ∨ (x, y) ∈ q.zip q.tail

/-- Knüver, Fischer, Hellmuth and Wicke state that for a non-trivial block on $m$ vertices
in a level-1 phylogenetic network, weight $m-2$ characterizes lanterns and weight
$\binom{m}{3}$ characterizes crescents.

Source: ATLAS, *Weighted total cophenetic index of a phylogenetic network*, Property 1;
Knüver, Fischer, Hellmuth and Wicke, arXiv:2307.08654v2, Proposition D.3 (not read; unverified). -/
theorem_wanted blockWeight_extrema (hG : IsPhyloDAG G r) (h₁ : IsLevelOne G)
    (hB : IsNontrivialBlock G B) {b z : V} (hb : IsBlockRoot G B b)
    (hz : z ∈ B ∧ ∀ x ∈ B, Relation.ReflTransGen G.Adj x z) :
    (blockWeight G B b = B.card - 2 ↔ IsLantern G B b z) ∧
      (blockWeight G B b = B.card.choose 3 ↔ IsCrescent G B b z)

/-- Knüver, Fischer, Hellmuth and Wicke state that in a binary level-1 phylogenetic network,
a non-trivial block on $m$ vertices has weight at least
$\binom{\lceil m/2\rceil+1}{3}+\binom{\lfloor m/2\rfloor+1}{3}$, with equality precisely
for a full moon. Here the network root has two children.

Source: ATLAS, *Weighted total cophenetic index of a phylogenetic network*, Property 1;
Knüver, Fischer, Hellmuth and Wicke, arXiv:2307.08654v2, Proposition D.5 (not read; unverified). -/
theorem_wanted blockWeight_binary (hG : IsNetwork G r) (h₁ : IsLevelOne G)
    (hB : IsNontrivialBlock G B) {b z : V} (hb : IsBlockRoot G B b)
    (hz : z ∈ B ∧ ∀ x ∈ B, Relation.ReflTransGen G.Adj x z) :
    let bound := ((B.card + 1) / 2 + 1).choose 3 + (B.card / 2 + 1).choose 3
    bound ≤ blockWeight G B b ∧ (blockWeight G B b = bound ↔ IsFullMoon G B b z)

/-- Knüver, Fischer, Hellmuth and Wicke state that a vertex of a rooted phylogenetic network
belongs to at most one non-trivial block of which it is not the root.

Source: Knüver, Fischer, Hellmuth and Wicke, arXiv:2307.08654v2,
Lemma A.6(1) (not read; unverified). -/
theorem_wanted unique_block_above (hG : IsPhyloDAG G r) {v : V} {C : Finset V}
    (hB : IsNontrivialBlock G B) (hvB : v ∈ B) (hb : ¬ IsBlockRoot G B v)
    (hC : IsNontrivialBlock G C) (hvC : v ∈ C) (hc : ¬ IsBlockRoot G C v) : B = C

/-- A uniform arithmetic RAM time bound for the weighted total index on all rooted phylogenetic
networks, or just level-1 inputs when the flag is true. Input words are $\epsilon$ in $[0,2]$,
vertex and arc counts, root, then the endpoints of each arc in any order, without duplicates;
all other words start at zero. The program starts at instruction zero and must halt with the
exact answer in word zero. Random access, arithmetic and comparisons cost one per instruction;
exponentiation is excluded. The constant multiplying the bound is independent of all inputs. -/
def computesWeightedTotal (levelOne : Bool) (bound : ℕ → ℕ → ℕ) : Prop :=
  ∃ (code : List Instruction) (C : ℕ), 0 < C ∧ (∀ d a, Instruction.exp d a ∉ code) ∧
    ∀ (n m : ℕ) (a : Fin m → Fin n × Fin n) (r : Fin n) (ε : Set.Icc (0 : ℝ) 2),
      Function.Injective a → IsPhyloDAG (networkGraph a) r →
      (levelOne = true → IsLevelOne (networkGraph a)) →
      let input := ε.val :: (networkInput a r).map (fun x ↦ (x : ℝ))
      ∃ out, run code (C * bound n m) 0 (fun i ↦ input[i]?.getD 0) = some out ∧
        out 0 = weightedTotalCophenetic (networkGraph a) r ε

/-- Knüver, Fischer, Hellmuth and Wicke state that the weighted total cophenetic index of a
rooted phylogenetic network with $n$ vertices and $m$ arcs can be computed in $O(n^2+nm)$
time. Here time counts instructions on an exact unit-cost arithmetic RAM.

Source: ATLAS, *Weighted total cophenetic index of a phylogenetic network*, Property 3;
Knüver, Fischer, Hellmuth and Wicke, arXiv:2307.08654v2, Proposition B.9 (not read; unverified). -/
theorem_wanted weightedTotal_time_general : computesWeightedTotal false (fun n m ↦ n ^ 2 + n * m)

end Domains.Biology.Phylogenetics.WeightedCophenetic
