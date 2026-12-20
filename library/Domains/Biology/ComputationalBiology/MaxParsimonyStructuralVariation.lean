/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Combinatorics.SetFamily.IndependentSet
public import MathlibExt.Combinatorics.SimpleGraph.Domination
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Maximum parsimony structural variation with conflict resolution

Hormozdiari et al.'s MPSV-CR problem chooses which candidate structural-variant (SV) clusters to
report. Discordant paired-end reads $R$ have finite sets of candidate alignments, and each
cluster $V$ of the candidate clusters $\mathrm{MC}$ is a set of alignments implying one SV; $V$
covers a read when it contains one of the read's alignments (`Instance.Covers`). Clusters that
cannot both hold on one haplotype conflict, a relation given as a simple graph $G$ on the
clusters. For a genome with $p$ haplotypes the conflict hypergraph (`conflictHypergraph`) has a
hyperedge for each set of $p + 1$ pairwise conflicting clusters: the conflict graph's edges for a
haploid genome ($p = 1$) and the triples of pairwise conflicting clusters for a diploid genome
($p = 2$). A set of clusters is satisfiable (`Instance.IsSatisfiable`) when it contains no
hyperedge, and for weights $k, l > 0$ the problem asks for a satisfiable set $\mathrm{SC}$
minimizing (`Instance.cost`, `Instance.IsOptimal`)

$$g(\mathrm{SC}) = k\,|\mathrm{SC}| + l \sum_{pe \in R} \delta(\mathrm{SC}, pe),$$

where $\delta(\mathrm{SC}, pe)$ is $1$ when no cluster of $\mathrm{SC}$ covers $pe$ and $0$
otherwise (`Instance.delta`).

## Main declarations

* `not_haplotypeCompatible_of_pairwise_adj`, `haplotypeCompatible_of_card_le`,
  `diploid_pair_compatible`, `diploid_triple_not_compatible`: SVs placed on $p$ haplotypes with no
  two conflicting SVs on one haplotype (`HaplotypeCompatible`); more than $p$ pairwise
  conflicting SVs never fit, and at most $p$ SVs always do;
  `Instance.isSatisfiable_of_haplotypeCompatible`: such a placement contains no hyperedge;
* `Instance.isSatisfiable_iff`, `Instance.isSatisfiable_one_iff`: a satisfiable set contains no
  $p + 1$ pairwise conflicting clusters; in the haploid case, the satisfiable sets are the
  independent sets of the conflict graph;
* `Instance.coversCoverable_of_isOptimal`, `Instance.isOptimal_iff_of_hypergraph_eq_empty`: with
  no hyperedges and $l > k$, the optimal sets are the smallest sets of clusters covering every
  read that some cluster covers (minimum set cover);
  `Instance.cost_le_mul_of_coversCoverable`: a cover within a factor $\rho \ge 1$ of the smallest
  cover is then within the factor $\rho$ of the optimum;
* `setCoverInstance`, `exists_cover_iff`: for every $k, l > 0$ and $p \ge 1$, a set-cover instance
  has a cover by at most $t$ sets exactly when its elements are coverable and the conflict-free
  MPSV-CR instance with $\lceil k / l \rceil$ reads per element has a satisfiable set of cost at
  most $k t$ (the reduction behind the NP-hardness);
* `dominationInstance`, `cost_eq_indepDominationNumber_of_isOptimal`,
  `exists_isIndepDominating_card_le_mul`: the haploid instance of a graph whose clusters are the
  closed neighbourhoods has, for $k = l = 1$, optimum equal to the independent domination number,
  and turns each satisfiable set into an independent dominating set no larger than its cost (the
  reduction behind Theorem 4.1);
* `RawInstance`, `mpsvcrDec`: instances as finite data, the threshold decision problem over the
  canonical bitstring encoding, and the decoding of a list of cluster indices as a solution.

Lean conventions: the conflict relation is a `SimpleGraph` on the clusters, so it is symmetric
and irreflexive; a placement of SVs on $p$ haplotypes is a proper colouring with $p$ colours of
the conflict graph restricted to them; the weights and costs are real numbers.

## References

* F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler and
  S. C. Sahinalp, *Next-generation VariationHunter: combinatorial algorithms for transposon
  insertion discovery*, Bioinformatics 26 (2010), i350–i357,
  <https://doi.org/10.1093/bioinformatics/btq216>, PMCID PMC2881400: Sections 4.1, 4.2 and
  4.2.1, and Supplementary Material, Section 2.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation

open Finset SimpleGraph

/-! ### The problem -/

section Model

variable {ρ κ α : Type*}

/-- **MPSV-CR instances.** An instance has a finite set $R$ of discordant paired-end reads, a
finite set $\mathrm{MC}$ of candidate SV clusters, a finite set of candidate alignments for each
read, and, for each cluster, the finite set of alignments it consists of.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2. -/
structure Instance (ρ κ α : Type*) where
  /-- The discordant paired-end reads $R$. -/
  reads : Finset ρ
  /-- The candidate SV clusters $\mathrm{MC}$. -/
  clusters : Finset κ
  /-- The candidate alignments of each read. -/
  alignments : ρ → Finset α
  /-- The alignments that make up each cluster. -/
  members : κ → Finset α

/-- **Conflict hypergraph.** For a genome with $p$ haplotypes, a conflict graph $G$ on the
clusters and a finite set $\mathrm{MC}$ of clusters, the conflict hypergraph has a hyperedge for
each set of $p + 1$ clusters of $\mathrm{MC}$ that pairwise conflict in $G$: the edges of $G$
inside $\mathrm{MC}$ for a haploid genome ($p = 1$), and the triples of pairwise conflicting
clusters for a diploid genome ($p = 2$).

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Sections 4.1 and 4.2. -/
def conflictHypergraph [DecidableEq κ] (p : ℕ) (G : SimpleGraph κ) [DecidableRel G.Adj]
    (MC : Finset κ) : Finset (Finset κ) :=
  (MC.powersetCard (p + 1)).filter fun e => ∀ u ∈ e, ∀ v ∈ e, u ≠ v → G.Adj u v

namespace Instance

variable (I : Instance ρ κ α)

/-- **A cluster covers a read.** A cluster $V$ covers a read $pe$ when $V$ contains one of the
candidate alignments of $pe$.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Sections 4.2 and 4.3. -/
def Covers (V : κ) (pe : ρ) : Prop :=
  ∃ a ∈ I.alignments pe, a ∈ I.members V

instance [DecidableEq α] (V : κ) (pe : ρ) : Decidable (I.Covers V pe) :=
  inferInstanceAs (Decidable (∃ a ∈ I.alignments pe, a ∈ I.members V))

/-- **Penalty of an unassigned read.** For a set $\mathrm{SC}$ of clusters and a read $pe$,
$\delta(\mathrm{SC}, pe)$ is $0$ when some cluster of $\mathrm{SC}$ covers $pe$ and $1$
otherwise.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2. -/
def delta [DecidableEq α] (SC : Finset κ) (pe : ρ) : ℕ :=
  if ∃ V ∈ SC, I.Covers V pe then 0 else 1

/-- **Number of unassigned reads.** For a set $\mathrm{SC}$ of clusters, the number of
unassigned reads is $\sum_{pe \in R} \delta(\mathrm{SC}, pe)$, the number of reads of $R$ that
no cluster of $\mathrm{SC}$ covers.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2. -/
def uncovered [DecidableEq α] (SC : Finset κ) : ℕ :=
  ∑ pe ∈ I.reads, I.delta SC pe

/-- **Cost of a set of clusters.** For weights $k$ and $l$ and a set $\mathrm{SC}$ of clusters,
the cost is $g(\mathrm{SC}) = k\,|\mathrm{SC}| + l \sum_{pe \in R} \delta(\mathrm{SC}, pe)$.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Sections 4.2 and 4.2.1. -/
noncomputable def cost [DecidableEq α] (k l : ℝ) (SC : Finset κ) : ℝ :=
  k * SC.card + l * I.uncovered SC

/-- **Satisfiable sets of clusters.** For a genome with $p$ haplotypes and a conflict graph $G$,
a set $\mathrm{SC}$ of clusters is satisfiable when $\mathrm{SC} \subseteq \mathrm{MC}$ and
$\mathrm{SC}$ contains no hyperedge of the conflict hypergraph: no $p + 1$ clusters of
$\mathrm{SC}$ pairwise conflict.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2. -/
def IsSatisfiable [DecidableEq κ] (p : ℕ) (G : SimpleGraph κ) [DecidableRel G.Adj]
    (SC : Finset κ) : Prop :=
  SC ⊆ I.clusters ∧ SetFamily.IsIndependent (conflictHypergraph p G I.clusters) SC

instance [DecidableEq κ] (p : ℕ) (G : SimpleGraph κ) [DecidableRel G.Adj] (SC : Finset κ) :
    Decidable (I.IsSatisfiable p G SC) :=
  inferInstanceAs
    (Decidable (SC ⊆ I.clusters ∧ ∀ e ∈ conflictHypergraph p G I.clusters, ¬ e ⊆ SC))

/-- **Optimal sets of clusters.** For a genome with $p$ haplotypes, a conflict graph $G$ and
weights $k$ and $l$, a set $\mathrm{SC}$ of clusters solves MPSV-CR when it is satisfiable and
its cost $g(\mathrm{SC})$ is at most the cost of every satisfiable set.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Sections 4.2 and 4.2.1. -/
def IsOptimal [DecidableEq α] [DecidableEq κ] (p : ℕ) (G : SimpleGraph κ) [DecidableRel G.Adj]
    (k l : ℝ) (SC : Finset κ) : Prop :=
  I.IsSatisfiable p G SC ∧ ∀ SC', I.IsSatisfiable p G SC' → I.cost k l SC ≤ I.cost k l SC'

/-- **Sets covering every coverable read.** A set $\mathrm{SC}$ of clusters covers every
coverable read when every read of $R$ that some cluster of $\mathrm{MC}$ covers is covered by a
cluster of $\mathrm{SC}$.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Sections 4 and 4.2.1. -/
def CoversCoverable (SC : Finset κ) : Prop :=
  ∀ pe ∈ I.reads, (∃ V ∈ I.clusters, I.Covers V pe) → ∃ V ∈ SC, I.Covers V pe

instance [DecidableEq α] (SC : Finset κ) : Decidable (I.CoversCoverable SC) :=
  inferInstanceAs
    (Decidable (∀ pe ∈ I.reads, (∃ V ∈ I.clusters, I.Covers V pe) → ∃ V ∈ SC, I.Covers V pe))

/-- **Number of uncoverable reads.** The number of reads of $R$ that no cluster of
$\mathrm{MC}$ covers.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Sections 4 and 4.2.1. -/
def uncoverable [DecidableEq α] : ℕ :=
  (I.reads.filter fun pe => ¬ ∃ V ∈ I.clusters, I.Covers V pe).card

end Instance

/-! ### Haplotypes and conflicts -/

/-- **SVs placed on haplotypes.** A finite set $S$ of SVs can be placed on $p$ haplotypes when
the conflict graph $G$ restricted to $S$ has a proper colouring with $p$ colours: each SV of $S$
lies on one of $p$ haplotypes and no two SVs of $S$ that conflict in $G$ lie on the same
haplotype.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.1. -/
def HaplotypeCompatible (p : ℕ) (G : SimpleGraph κ) (S : Finset κ) : Prop :=
  (G.induce (S : Set κ)).Colorable p

/-- **Placed SVs that pairwise conflict number at most the haplotypes.** If a finite set $S$ of
SVs can be placed on $p$ haplotypes and the SVs of $T \subseteq S$ pairwise conflict in $G$,
then $T$ has at most $p$ elements.

The haplotypes of the SVs of $T$ are pairwise distinct (the pigeonhole principle).

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.1. -/
theorem card_le_of_haplotypeCompatible {p : ℕ} {G : SimpleGraph κ} {S T : Finset κ}
    (h : HaplotypeCompatible p G S) (hT : T ⊆ S)
    (hpw : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) : T.card ≤ p := by
  have hc := Colorable.card_le_of_pairwise_adj h
    (fun t : T => (⟨t.1, hT t.2⟩ : (S : Set κ)))
    (fun i j hij => hpw i.1 i.2 j.1 j.2 (fun h' => hij (Subtype.ext h')))
  simpa using hc

/-- **Pairwise conflicting SVs exceeding the haplotypes cannot coexist.** Let $S$ be a finite
set of SVs that pairwise conflict in $G$. If $S$ has more than $p$ elements, then $S$ cannot be
placed on $p$ haplotypes.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.1. -/
theorem not_haplotypeCompatible_of_pairwise_adj {p : ℕ} {G : SimpleGraph κ} {S : Finset κ}
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) (hp : p < S.card) :
    ¬ HaplotypeCompatible p G S := fun h => by
  have := card_le_of_haplotypeCompatible h subset_rfl hS
  omega

/-- **At most as many SVs as haplotypes always coexist.** Every finite set of at most $p$ SVs
can be placed on $p$ haplotypes, whatever their conflicts.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.1. -/
theorem haplotypeCompatible_of_card_le {p : ℕ} {G : SimpleGraph κ} {S : Finset κ}
    (hS : S.card ≤ p) : HaplotypeCompatible p G S := by
  have hc := (G.induce (S : Set κ)).colorable_of_fintype
  have hcard : Fintype.card (S : Set κ) = S.card := by simp
  exact hc.mono (hcard.trans_le hS)

/-- **Two conflicting SVs can coexist in a diploid genome.** Any two SVs $u$ and $v$, in
particular two that conflict in a haploid genome, can be placed on the two haplotypes of a
diploid genome.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.1. -/
theorem diploid_pair_compatible [DecidableEq κ] (G : SimpleGraph κ) (u v : κ) :
    HaplotypeCompatible 2 G {u, v} :=
  haplotypeCompatible_of_card_le Finset.card_le_two

/-- **Three pairwise conflicting SVs cannot coexist in a diploid genome.** If the SVs $u$, $v$
and $w$ pairwise conflict in a haploid genome, then they cannot be placed on the two haplotypes
of a diploid genome.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.1. -/
theorem diploid_triple_not_compatible [DecidableEq κ] {G : SimpleGraph κ} {u v w : κ}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) :
    ¬ HaplotypeCompatible 2 G {u, v, w} := by
  apply not_haplotypeCompatible_of_pairwise_adj
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hab
        | assumption
        | exact SimpleGraph.Adj.symm ‹_›
  · rw [Finset.card_eq_three.2 ⟨u, v, w, G.ne_of_adj huv, G.ne_of_adj huw, G.ne_of_adj hvw, rfl⟩]
    omega

namespace Instance

variable (I : Instance ρ κ α)

/-- **SVs placed on haplotypes form a satisfiable set.** Let $\mathrm{SC} \subseteq
\mathrm{MC}$ be a set of clusters that can be placed on $p$ haplotypes with no two conflicting
clusters on one haplotype. Then $\mathrm{SC}$ is satisfiable for $p$ haplotypes.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Sections 4.1 and 4.2. -/
theorem isSatisfiable_of_haplotypeCompatible [DecidableEq κ] {p : ℕ} {G : SimpleGraph κ}
    [DecidableRel G.Adj] {SC : Finset κ} (hsub : SC ⊆ I.clusters) (h : HaplotypeCompatible p G SC) :
    I.IsSatisfiable p G SC := by
  refine ⟨hsub, fun e he hes => ?_⟩
  rw [conflictHypergraph, Finset.mem_filter, Finset.mem_powersetCard] at he
  have := card_le_of_haplotypeCompatible h hes he.2
  omega

/-- **Satisfiable sets contain no large cliques of conflicts.** For $p$ haplotypes, a set
$\mathrm{SC}$ of clusters is satisfiable if and only if $\mathrm{SC} \subseteq \mathrm{MC}$ and
no $p + 1$ clusters of $\mathrm{SC}$ pairwise conflict.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2. -/
theorem isSatisfiable_iff [DecidableEq κ] {p : ℕ} {G : SimpleGraph κ} [DecidableRel G.Adj]
    {SC : Finset κ} :
    I.IsSatisfiable p G SC ↔ SC ⊆ I.clusters ∧ ∀ s ⊆ SC, ¬ G.IsNClique (p + 1) s := by
  constructor
  · rintro ⟨hsub, hind⟩
    refine ⟨hsub, fun s hs hcl => hind s ?_ hs⟩
    rw [conflictHypergraph, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨hs.trans hsub, hcl.card_eq⟩, fun u hu v hv huv => hcl.isClique hu hv huv⟩
  · rintro ⟨hsub, hno⟩
    refine ⟨hsub, fun e he hes => hno e hes ?_⟩
    rw [conflictHypergraph, Finset.mem_filter, Finset.mem_powersetCard] at he
    exact ⟨fun u hu v hv huv => he.2 u hu v hv huv, he.1.2⟩

/-- **Haploid satisfiable sets are independent sets.** For a haploid genome, a set
$\mathrm{SC}$ of clusters is satisfiable if and only if $\mathrm{SC} \subseteq \mathrm{MC}$ and
$\mathrm{SC}$ is an independent set of the conflict graph.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.1. -/
theorem isSatisfiable_one_iff [DecidableEq κ] {G : SimpleGraph κ} [DecidableRel G.Adj]
    {SC : Finset κ} :
    I.IsSatisfiable 1 G SC ↔ SC ⊆ I.clusters ∧ G.IsIndepSet (SC : Set κ) := by
  rw [isSatisfiable_iff]
  refine and_congr_right fun _ => ⟨fun h u hu v hv huv hadj => h {u, v} ?_ ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · refine ⟨?_, Finset.card_pair huv⟩
    rw [Finset.coe_pair, SimpleGraph.isClique_pair]
    exact fun _ => hadj
  · intro h s hs hcl
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hcl.card_eq
    have hc := hcl.isClique
    rw [Finset.coe_pair, SimpleGraph.isClique_pair] at hc
    exact h (hs (by simp)) (hs (by simp)) huv (hc huv)

/-! ### Conflict-free instances and set cover -/

variable {I}

private theorem delta_anti [DecidableEq α] {SC SC' : Finset κ} (h : SC ⊆ SC') (pe : ρ) :
    I.delta SC' pe ≤ I.delta SC pe := by
  unfold delta
  by_cases h1 : ∃ V ∈ SC', I.Covers V pe
  · rw [ite_eq_left h1]
    exact Nat.zero_le _
  · have h2 : ¬ ∃ V ∈ SC, I.Covers V pe := fun ⟨V, hV, hc⟩ => h1 ⟨V, h hV, hc⟩
    rw [ite_eq_right h1, ite_eq_right h2]

private theorem uncovered_insert_lt [DecidableEq α] [DecidableEq κ] {SC : Finset κ} {V : κ} {pe : ρ}
    (hpe : pe ∈ I.reads) (hcov : I.Covers V pe) (hunc : ¬ ∃ W ∈ SC, I.Covers W pe) :
    I.uncovered (insert V SC) < I.uncovered SC := by
  unfold uncovered
  refine Finset.sum_lt_sum (fun pe' _ => delta_anti (Finset.subset_insert V SC) pe')
    ⟨pe, hpe, ?_⟩
  have h1 : ∃ W ∈ insert V SC, I.Covers W pe := ⟨V, Finset.mem_insert_self V SC, hcov⟩
  unfold delta
  rw [ite_eq_left h1, ite_eq_right hunc]
  exact Nat.zero_lt_one

private theorem uncovered_eq_add [DecidableEq α] {SC : Finset κ} (hsub : SC ⊆ I.clusters) :
    I.uncovered SC = I.uncoverable + (I.reads.filter fun pe =>
      (∃ V ∈ I.clusters, I.Covers V pe) ∧ ¬ ∃ V ∈ SC, I.Covers V pe).card := by
  unfold uncovered uncoverable
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun pe _ => ?_
  unfold delta
  by_cases hc : ∃ V ∈ I.clusters, I.Covers V pe
  · by_cases hs : ∃ V ∈ SC, I.Covers V pe
    · rw [ite_eq_left hs, ite_eq_right (not_not_intro hc), ite_eq_right (fun h => h.2 hs)]
    · rw [ite_eq_right hs, ite_eq_right (not_not_intro hc), ite_eq_left ⟨hc, hs⟩]
  · have hs : ¬ ∃ V ∈ SC, I.Covers V pe := fun ⟨V, hV, h⟩ => hc ⟨V, hsub hV, h⟩
    rw [ite_eq_right hs, ite_eq_left hc, ite_eq_right (fun h => hc h.1)]

/-- **Sets covering every coverable read leave only the uncoverable reads unassigned.** If
$\mathrm{SC} \subseteq \mathrm{MC}$ covers every read that some cluster of $\mathrm{MC}$
covers, then $\sum_{pe \in R} \delta(\mathrm{SC}, pe)$ is the number of reads that no cluster
of $\mathrm{MC}$ covers.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1. -/
theorem uncovered_eq_uncoverable [DecidableEq α] {SC : Finset κ} (hsub : SC ⊆ I.clusters)
    (hcov : I.CoversCoverable SC) : I.uncovered SC = I.uncoverable := by
  rw [uncovered_eq_add hsub, Finset.card_eq_zero.2, add_zero]
  rw [Finset.filter_eq_empty_iff]
  intro pe hpe h
  exact h.2 (hcov pe hpe h.1)

/-- **Completing a set of clusters to cover every coverable read.** For every set
$\mathrm{SC} \subseteq \mathrm{MC}$ of clusters there is a set $\mathrm{SC}'$ with
$\mathrm{SC} \subseteq \mathrm{SC}' \subseteq \mathrm{MC}$ that covers every coverable read and
satisfies $|\mathrm{SC}'| + u \le |\mathrm{SC}| + \sum_{pe \in R} \delta(\mathrm{SC}, pe)$,
where $u$ is the number of uncoverable reads.

One cluster is added for each coverable read that $\mathrm{SC}$ leaves unassigned.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1 and
Supplementary Material, Section 2. -/
theorem exists_coversCoverable_extension [DecidableEq α] {SC : Finset κ}
    (hsub : SC ⊆ I.clusters) :
    ∃ SC', SC ⊆ SC' ∧ SC' ⊆ I.clusters ∧ I.CoversCoverable SC' ∧
      SC'.card + I.uncoverable ≤ SC.card + I.uncovered SC := by
  classical
  set W := I.reads.filter fun pe =>
    (∃ V ∈ I.clusters, I.Covers V pe) ∧ ¬ ∃ V ∈ SC, I.Covers V pe with hW
  have hchoose : ∀ pe ∈ W, ∃ V ∈ I.clusters, I.Covers V pe :=
    fun pe h => (Finset.mem_filter.1 h).2.1
  let f : W → κ := fun pe => Classical.choose (hchoose pe.1 pe.2)
  have hf : ∀ pe : W, f pe ∈ I.clusters ∧ I.Covers (f pe) pe.1 :=
    fun pe => Classical.choose_spec (hchoose pe.1 pe.2)
  refine ⟨SC ∪ W.attach.image f, Finset.subset_union_left, ?_, ?_, ?_⟩
  · intro V hV
    rcases Finset.mem_union.1 hV with h | h
    · exact hsub h
    · obtain ⟨pe, -, rfl⟩ := Finset.mem_image.1 h
      exact (hf pe).1
  · intro pe hpe hc
    by_cases h : ∃ V ∈ SC, I.Covers V pe
    · obtain ⟨V, hV, hcv⟩ := h
      exact ⟨V, Finset.mem_union_left _ hV, hcv⟩
    · have hpW : pe ∈ W := Finset.mem_filter.2 ⟨hpe, hc, h⟩
      exact ⟨f ⟨pe, hpW⟩, Finset.mem_union_right _
        (Finset.mem_image_of_mem f (Finset.mem_attach W ⟨pe, hpW⟩)), (hf ⟨pe, hpW⟩).2⟩
  · have h1 := Finset.card_union_le SC (W.attach.image f)
    have h2 := Finset.card_image_le (s := W.attach) (f := f)
    rw [Finset.card_attach] at h2
    have h3 := uncovered_eq_add (I := I) hsub
    rw [← hW] at h3
    omega

variable {p : ℕ} {G : SimpleGraph κ} [DecidableRel G.Adj] {k l : ℝ}

/-- **Without hyperedges every subset of the clusters is satisfiable.** If the conflict
hypergraph has no hyperedges, then every set $\mathrm{SC} \subseteq \mathrm{MC}$ is
satisfiable.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1. -/
theorem isSatisfiable_of_hypergraph_eq_empty [DecidableEq κ]
    (hH : conflictHypergraph p G I.clusters = ∅) {SC : Finset κ} (hsub : SC ⊆ I.clusters) :
    I.IsSatisfiable p G SC :=
  ⟨hsub, by rw [hH]; exact SetFamily.isIndependent_empty_hypergraph SC⟩

/-- **Without conflicts, optimal sets cover every coverable read.** Let the conflict hypergraph
have no hyperedges and let $0 < k < l$. Then every optimal set of clusters covers every read
that some cluster of $\mathrm{MC}$ covers.

Adding a cluster covering an unassigned read raises the cost by $k$ and lowers it by at least
$l$.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Sections 4 and 4.2.1. -/
theorem coversCoverable_of_isOptimal [DecidableEq α] [DecidableEq κ]
    (hH : conflictHypergraph p G I.clusters = ∅) (hk : 0 < k) (hkl : k < l) {SC : Finset κ}
    (h : I.IsOptimal p G k l SC) : I.CoversCoverable SC := by
  rintro pe hpe ⟨V, hV, hcov⟩
  by_contra hunc
  have hVSC : V ∉ SC := fun hmem => hunc ⟨V, hmem, hcov⟩
  have hlt := uncovered_insert_lt hpe hcov hunc
  have hle := h.2 _ (isSatisfiable_of_hypergraph_eq_empty hH (Finset.insert_subset hV h.1.1))
  unfold cost at hle
  rw [Finset.card_insert_of_notMem hVSC] at hle
  have hlt' : (I.uncovered (insert V SC) : ℝ) + 1 ≤ I.uncovered SC := by exact_mod_cast hlt
  have hmul := mul_le_mul_of_nonneg_left hlt' (le_of_lt (hk.trans hkl))
  push_cast at hle
  linarith

/-- **Without conflicts, MPSV-CR is minimum set cover.** Let the conflict hypergraph have no
hyperedges and let $0 < k < l$. A set $\mathrm{SC}$ of clusters is optimal if and only if
$\mathrm{SC} \subseteq \mathrm{MC}$, $\mathrm{SC}$ covers every read that some cluster of
$\mathrm{MC}$ covers, and no set $\mathrm{SC}' \subseteq \mathrm{MC}$ covering every such read
has fewer clusters.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Sections 4 and 4.2.1. -/
theorem isOptimal_iff_of_hypergraph_eq_empty [DecidableEq α] [DecidableEq κ]
    (hH : conflictHypergraph p G I.clusters = ∅)
    (hk : 0 < k) (hkl : k < l) (SC : Finset κ) :
    I.IsOptimal p G k l SC ↔ SC ⊆ I.clusters ∧ I.CoversCoverable SC ∧
      ∀ SC' ⊆ I.clusters, I.CoversCoverable SC' → SC.card ≤ SC'.card := by
  constructor
  · intro h
    have hcov := coversCoverable_of_isOptimal hH hk hkl h
    refine ⟨h.1.1, hcov, fun SC' hsub' hcov' => ?_⟩
    have hle := h.2 SC' (isSatisfiable_of_hypergraph_eq_empty hH hsub')
    unfold cost at hle
    rw [uncovered_eq_uncoverable h.1.1 hcov, uncovered_eq_uncoverable hsub' hcov'] at hle
    have : (SC.card : ℝ) ≤ SC'.card := le_of_mul_le_mul_left (by linarith) hk
    exact_mod_cast this
  · rintro ⟨hsub, hcov, hmin⟩
    refine ⟨isSatisfiable_of_hypergraph_eq_empty hH hsub, fun SC' hsat' => ?_⟩
    obtain ⟨SC'', hss, hsub'', hcov'', hcard⟩ := exists_coversCoverable_extension hsat'.1
    have h1 : (SC.card : ℝ) ≤ SC''.card := by exact_mod_cast hmin SC'' hsub'' hcov''
    have h2 : (SC''.card : ℝ) + I.uncoverable ≤ SC'.card + I.uncovered SC' := by
      exact_mod_cast hcard
    have h3 : (SC'.card : ℝ) ≤ SC''.card := by exact_mod_cast Finset.card_le_card hss
    unfold cost
    rw [uncovered_eq_uncoverable hsub hcov]
    have hd : (0 : ℝ) ≤ I.uncovered SC' - I.uncoverable := by linarith
    have hkd := mul_le_mul_of_nonneg_right hkl.le hd
    nlinarith

/-- **Set-cover approximations solve conflict-free MPSV-CR approximately.** Let the conflict
hypergraph have no hyperedges, let $0 < k \le l$ and $\rho \ge 1$, and let
$\mathrm{SC} \subseteq \mathrm{MC}$ cover every coverable read with
$|\mathrm{SC}| \le \rho\,|C|$ for every $C \subseteq \mathrm{MC}$ covering every coverable read.
Then $\mathrm{SC}$ is satisfiable and $g(\mathrm{SC}) \le \rho\, g(\mathrm{SC}')$ for every
satisfiable $\mathrm{SC}'$.

The hypothesis on $r$ is the guarantee of a set-cover approximation run on the sets of coverable
reads that the clusters cover; CSLibExt's `Cslib.Algorithms.Lean.TimeM.greedySetCover_approx_log`
gives it for the greedy algorithm with $r = \ln m' + 1$, where $m'$ is the number of coverable
reads.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4 and Section 4.3
(the greedy set-cover phase). -/
theorem cost_le_mul_of_coversCoverable [DecidableEq α] [DecidableEq κ]
    (hH : conflictHypergraph p G I.clusters = ∅)
    (hk : 0 < k) (hkl : k ≤ l) {r : ℝ} (hr : 1 ≤ r) {SC : Finset κ} (hsub : SC ⊆ I.clusters)
    (hcov : I.CoversCoverable SC)
    (happ : ∀ C ⊆ I.clusters, I.CoversCoverable C → (SC.card : ℝ) ≤ r * C.card) :
    I.IsSatisfiable p G SC ∧
      ∀ SC', I.IsSatisfiable p G SC' → I.cost k l SC ≤ r * I.cost k l SC' := by
  refine ⟨isSatisfiable_of_hypergraph_eq_empty hH hsub, fun SC' hsat' => ?_⟩
  obtain ⟨SC'', hss, hsub'', hcov'', hcard⟩ := exists_coversCoverable_extension hsat'.1
  have h1 := happ SC'' hsub'' hcov''
  have h2 : (SC''.card : ℝ) + I.uncoverable ≤ SC'.card + I.uncovered SC' := by
    exact_mod_cast hcard
  have h3 : (SC'.card : ℝ) ≤ SC''.card := by exact_mod_cast Finset.card_le_card hss
  unfold cost
  rw [uncovered_eq_uncoverable hsub hcov]
  set d : ℝ := I.uncovered SC' - I.uncoverable with hd_def
  have hd : 0 ≤ d := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hl0 : (0 : ℝ) ≤ l := by linarith
  have e1 : k * (SC.card : ℝ) ≤ k * (r * SC''.card) := mul_le_mul_of_nonneg_left h1 hk.le
  have e2 : r * (SC''.card : ℝ) ≤ r * (SC'.card + d) := mul_le_mul_of_nonneg_left (by linarith) hr0
  have e3 : k * (r * SC''.card) ≤ k * (r * (SC'.card + d)) := mul_le_mul_of_nonneg_left e2 hk.le
  have e4 : r * (k * d) ≤ r * (l * d) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkl hd) hr0
  have e5 : l * (I.uncoverable : ℝ) ≤ r * (l * I.uncoverable) :=
    le_mul_of_one_le_left (mul_nonneg hl0 (Nat.cast_nonneg _)) hr
  have hv : (I.uncovered SC' : ℝ) = I.uncoverable + d := by rw [hd_def]; ring
  rw [hv]
  nlinarith

end Instance

end Model

/-! ### The reduction from set cover -/

section SetCover

variable {ε κ : Type*}

/-- **The MPSV-CR instance of a set-cover instance.** For a finite universe $U$, a finite family
$F$ of indices of sets $S(V) \subseteq U$ and a number $c$ of copies, the instance has $c$ reads
$(e, 0), \dots, (e, c - 1)$ for each element $e \in U$, each with the single alignment $e$, and
one cluster for each index $V \in F$, consisting of the alignments $S(V)$. Cluster $V$ covers
the reads $(e, i)$ with $e \in S(V)$.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1 and
Supplementary Material, Section 2 (Cases 1 and 2 of the reduction). -/
def setCoverInstance (U : Finset ε) (F : Finset κ) (S : κ → Finset ε) (c : ℕ) :
    Instance (ε × ℕ) κ ε where
  reads := U ×ˢ range c
  clusters := F
  alignments := fun pe => {pe.1}
  members := S

private theorem setCoverInstance_covers {U : Finset ε} {F : Finset κ} {S : κ → Finset ε} {c : ℕ}
    {V : κ} {pe : ε × ℕ} : (setCoverInstance U F S c).Covers V pe ↔ pe.1 ∈ S V := by
  simp [Instance.Covers, setCoverInstance]

private theorem uncovered_setCoverInstance [DecidableEq ε] (U : Finset ε) (F : Finset κ)
    (S : κ → Finset ε) (c : ℕ) (SC : Finset κ) : (setCoverInstance U F S c).uncovered SC =
      c * (U.filter fun e => ¬ ∃ V ∈ SC, e ∈ S V).card := by
  unfold Instance.uncovered
  have hd : ∀ pe : ε × ℕ, (setCoverInstance U F S c).delta SC pe =
      if ¬ ∃ V ∈ SC, pe.1 ∈ S V then 1 else 0 := by
    intro pe
    unfold Instance.delta
    simp only [setCoverInstance_covers]
    by_cases h : ∃ V ∈ SC, pe.1 ∈ S V
    · rw [ite_eq_left h, ite_eq_right (not_not_intro h)]
    · rw [ite_eq_right h, ite_eq_left h]
  simp only [hd]
  rw [show (setCoverInstance U F S c).reads = U ×ˢ range c from rfl, Finset.sum_product,
    Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => if ¬ ∃ V ∈ SC, e ∈ S V then 1 else 0)
    (fun _ _ => rfl), Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **Graphs without edges give no hyperedges.** For $p \ge 1$ haplotypes and the conflict
graph with no conflicts, the conflict hypergraph has no hyperedges.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1 and
Supplementary Material, Section 2. -/
theorem conflictHypergraph_bot [DecidableEq κ] {p : ℕ} (hp : 1 ≤ p) (MC : Finset κ) :
    conflictHypergraph p (⊥ : SimpleGraph κ) MC = ∅ := by
  rw [conflictHypergraph, Finset.filter_eq_empty_iff]
  intro e he hcl
  rw [Finset.mem_powersetCard] at he
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (by omega : 1 < e.card)
  simpa using hcl u hu v hv huv

/-- **MPSV-CR encodes set cover for all positive weights.** Let $k, l > 0$, let $p \ge 1$, let
$U$ be a finite universe, $F$ a finite family of indices of sets $S(V)$, and $t$ a natural
number. Then some $C \subseteq F$ with $|C| \le t$ covers $U$ if and only if every element of
$U$ lies in some $S(V)$ with $V \in F$ and the conflict-free MPSV-CR instance with
$\lceil k / l \rceil$ reads per element (`setCoverInstance`) has a satisfiable set of clusters
of cost at most $k t$.

An uncovered element leaves $\lceil k / l \rceil$ reads unassigned, at a cost of at least $k$,
so it can be traded for one more set of the cover.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1 and
Supplementary Material, Section 2 (Cases 1 and 2 of the reduction). -/
theorem exists_cover_iff [DecidableEq ε] [DecidableEq κ] {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    {p : ℕ} (hp : 1 ≤ p) (U : Finset ε) (F : Finset κ) (S : κ → Finset ε) (t : ℕ) :
    (∃ C ⊆ F, C.card ≤ t ∧ ∀ e ∈ U, ∃ V ∈ C, e ∈ S V) ↔
      (∀ e ∈ U, ∃ V ∈ F, e ∈ S V) ∧
        ∃ SC, (setCoverInstance U F S ⌈k / l⌉₊).IsSatisfiable p ⊥ SC ∧
          (setCoverInstance U F S ⌈k / l⌉₊).cost k l SC ≤ k * t := by
  set c := ⌈k / l⌉₊ with hc
  have hsat : ∀ SC ⊆ F, (setCoverInstance U F S c).IsSatisfiable p ⊥ SC := fun SC hSC =>
    Instance.isSatisfiable_of_hypergraph_eq_empty (conflictHypergraph_bot hp _) hSC
  constructor
  · rintro ⟨C, hCF, hCt, hCU⟩
    refine ⟨fun e he => ?_, C, hsat C hCF, ?_⟩
    · obtain ⟨V, hV, heV⟩ := hCU e he
      exact ⟨V, hCF hV, heV⟩
    · have h0 : (U.filter fun e => ¬ ∃ V ∈ C, e ∈ S V).card = 0 :=
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he h => h (hCU e he))
      unfold Instance.cost
      rw [uncovered_setCoverInstance, h0, mul_zero, Nat.cast_zero, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hCt) hk.le
  · rintro ⟨hcov, SC, hSC, hcost⟩
    set W := U.filter fun e => ¬ ∃ V ∈ SC, e ∈ S V with hW
    unfold Instance.cost at hcost
    rw [uncovered_setCoverInstance, ← hW] at hcost
    have hlc : k ≤ l * c := by
      have := Nat.le_ceil (k / l)
      rw [div_le_iff₀ hl] at this
      linarith
    have hle : ((SC.card + W.card : ℕ) : ℝ) ≤ t := by
      push_cast
      have h1 : k * W.card ≤ l * ((c * W.card : ℕ) : ℝ) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) W.card]
      have h2 : k * (SC.card + W.card) ≤ k * t := by nlinarith
      exact le_of_mul_le_mul_left h2 hk
    have hle' : SC.card + W.card ≤ t := by exact_mod_cast hle
    have hchoose : ∀ e ∈ W, ∃ V ∈ F, e ∈ S V := fun e he => hcov e (Finset.mem_filter.1 he).1
    let f : W → κ := fun e => Classical.choose (hchoose e.1 e.2)
    have hf : ∀ e : W, f e ∈ F ∧ e.1 ∈ S (f e) :=
      fun e => Classical.choose_spec (hchoose e.1 e.2)
    refine ⟨SC ∪ W.attach.image f, ?_, ?_, ?_⟩
    · intro V hV
      rcases Finset.mem_union.1 hV with h | h
      · exact hSC.1 h
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 h
        exact (hf e).1
    · have h1 := Finset.card_union_le SC (W.attach.image f)
      have h2 := Finset.card_image_le (s := W.attach) (f := f)
      rw [Finset.card_attach] at h2
      omega
    · intro e he
      by_cases h : ∃ V ∈ SC, e ∈ S V
      · obtain ⟨V, hV, heV⟩ := h
        exact ⟨V, Finset.mem_union_left _ hV, heV⟩
      · have heW : e ∈ W := Finset.mem_filter.2 ⟨he, h⟩
        exact ⟨f ⟨e, heW⟩, Finset.mem_union_right _
          (Finset.mem_image_of_mem f (Finset.mem_attach W ⟨e, heW⟩)), (hf ⟨e, heW⟩).2⟩

end SetCover

/-! ### The reduction from minimum independent dominating set -/

section Domination

variable {ν : Type*} [Fintype ν] [DecidableEq ν] (G : SimpleGraph ν) [DecidableRel G.Adj]

/-- **The MPSV-CR instance of a graph.** For a simple graph $G$ on a finite vertex set, the
instance has one read and one cluster for each vertex; read $v$ has the single alignment $v$,
and cluster $u$ consists of $u$ and the neighbours of $u$ (its closed neighbourhood). Its
haploid conflict graph is $G$ itself, so cluster $u$ covers read $v$ exactly when $v = u$ or
$v$ is adjacent to $u$.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1 and
Supplementary Material, Section 2 (proof of Theorem 4.1). -/
def dominationInstance : Instance ν ν ν where
  reads := univ
  clusters := univ
  alignments := fun v => {v}
  members := fun u => univ.filter fun v => v = u ∨ G.Adj u v

private theorem dominationInstance_covers {u v : ν} :
    (dominationInstance G).Covers u v ↔ v = u ∨ G.Adj u v := by
  simp [Instance.Covers, dominationInstance]

private theorem uncovered_dominationInstance (SC : Finset ν) :
    (dominationInstance G).uncovered SC =
      (univ.filter fun v => ¬ (v ∈ SC ∨ ∃ u ∈ SC, G.Adj u v)).card := by
  unfold Instance.uncovered
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold Instance.delta
  have hiff : (∃ u ∈ SC, (dominationInstance G).Covers u v) ↔ v ∈ SC ∨ ∃ u ∈ SC, G.Adj u v := by
    simp only [dominationInstance_covers]
    constructor
    · rintro ⟨u, hu, rfl | h⟩
      · exact Or.inl hu
      · exact Or.inr ⟨u, hu, h⟩
    · rintro (h | ⟨u, hu, h⟩)
      · exact ⟨v, h, Or.inl rfl⟩
      · exact ⟨u, hu, Or.inr h⟩
  by_cases h : v ∈ SC ∨ ∃ u ∈ SC, G.Adj u v
  · rw [ite_eq_left (hiff.2 h), ite_eq_right (not_not_intro h)]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_left h]

/-- **Haploid satisfiable sets of the graph instance are independent sets.** A set of clusters
of the MPSV-CR instance of $G$ is satisfiable for a haploid genome with conflict graph $G$ if
and only if it is an independent set of $G$.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Supplementary Material,
Section 2 (proof of Theorem 4.1). -/
theorem isSatisfiable_dominationInstance_iff {SC : Finset ν} :
    (dominationInstance G).IsSatisfiable 1 G SC ↔ G.IsIndepSet (SC : Set ν) := by
  rw [Instance.isSatisfiable_one_iff]
  exact and_iff_right (Finset.subset_univ SC)

/-- **Independent dominating sets cost their size.** If $S$ is a dominating set of $G$, then
its cost in the MPSV-CR instance of $G$ with weights $k = l = 1$ is $|S|$.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Supplementary Material,
Section 2 (proof of Theorem 4.1). -/
theorem cost_dominationInstance_of_isDominating {S : Finset ν}
    (hS : G.IsDominating (S : Set ν)) : (dominationInstance G).cost 1 1 S = S.card := by
  have h0 : (univ.filter fun v => ¬ (v ∈ S ∨ ∃ u ∈ S, G.Adj u v)).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ h => h (hS v))
  unfold Instance.cost
  rw [uncovered_dominationInstance, h0]
  simp

/-- **Satisfiable sets extend to independent dominating sets no larger than their cost.** Let
$\mathrm{SC}$ be a satisfiable set of clusters of the MPSV-CR instance of $G$ for a haploid
genome with conflict graph $G$. Then some independent dominating set $S$ of $G$ contains
$\mathrm{SC}$ and has $|S| \le g(\mathrm{SC})$ for the weights $k = l = 1$.

A vertex that $\mathrm{SC}$ does not dominate is adjacent to no vertex of $\mathrm{SC}$, so adding
it keeps the set independent, raises $|\mathrm{SC}|$ by one and assigns at least that read.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Supplementary Material,
Section 2 (proof of Theorem 4.1). -/
theorem exists_isIndepDominating_of_isSatisfiable {SC : Finset ν}
    (h : (dominationInstance G).IsSatisfiable 1 G SC) :
    ∃ S : Finset ν, SC ⊆ S ∧ G.IsIndepDominating (S : Set ν) ∧
      (S.card : ℝ) ≤ (dominationInstance G).cost 1 1 SC := by
  rw [isSatisfiable_dominationInstance_iff] at h
  suffices H : ∀ n, ∀ SC : Finset ν, G.IsIndepSet (SC : Set ν) →
      (dominationInstance G).uncovered SC = n →
        ∃ S : Finset ν, SC ⊆ S ∧ G.IsIndepDominating (S : Set ν) ∧ S.card ≤ SC.card + n by
    obtain ⟨S, h1, h2, h3⟩ := H _ SC h rfl
    refine ⟨S, h1, h2, ?_⟩
    unfold Instance.cost
    rw [one_mul, one_mul]
    exact_mod_cast h3
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro SC hind hn
    by_cases hdom : G.IsDominating (SC : Set ν)
    · exact ⟨SC, subset_rfl, ⟨hind, hdom⟩, by omega⟩
    · simp only [SimpleGraph.IsDominating, not_forall, not_or, not_exists, not_and] at hdom
      obtain ⟨v, hvS, hvadj⟩ := hdom
      have hvS' : v ∉ SC := by simpa using hvS
      have hind' : G.IsIndepSet ((insert v SC : Finset ν) : Set ν) := by
        rw [Finset.coe_insert]
        intro a ha b hb hab hadj
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact hab rfl
        · exact hvadj b hb hadj.symm
        · exact hvadj a ha hadj
        · exact hind ha hb hab hadj
      have hunc : ¬ ∃ u ∈ SC, (dominationInstance G).Covers u v := by
        rintro ⟨u, hu, hc⟩
        rcases (dominationInstance_covers G).1 hc with rfl | hc
        · exact hvS' hu
        · exact hvadj u hu hc
      have hlt := Instance.uncovered_insert_lt (I := dominationInstance G) (V := v)
        (Finset.mem_univ v) ((dominationInstance_covers G).2 (Or.inl rfl)) hunc
      obtain ⟨S, h1, h2, h3⟩ := ih _ (hn ▸ hlt) (insert v SC) hind' rfl
      refine ⟨S, (Finset.subset_insert v SC).trans h1, h2, ?_⟩
      rw [Finset.card_insert_of_notMem hvS'] at h3
      omega

/-- **Optimal cost of the graph instance is the independent domination number.** Every optimal
set of clusters of the MPSV-CR instance of $G$, for a haploid genome with conflict graph $G$
and weights $k = l = 1$, has cost equal to the independent domination number of $G$, the least
size of an independent dominating set.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Supplementary Material,
Section 2 (proof of Theorem 4.1). -/
theorem cost_eq_indepDominationNumber_of_isOptimal {SC : Finset ν}
    (h : (dominationInstance G).IsOptimal 1 G 1 1 SC) :
    (dominationInstance G).cost 1 1 SC = G.indepDominationNumber := by
  obtain ⟨S, -, hS, hle⟩ := exists_isIndepDominating_of_isSatisfiable G h.1
  obtain ⟨T, hT, hTind⟩ := G.exists_indepDominationNumber_eq_card
  apply le_antisymm
  · have := h.2 T ((isSatisfiable_dominationInstance_iff G).2 hTind.1)
    rwa [cost_dominationInstance_of_isDominating G hTind.2, hT] at this
  · calc (G.indepDominationNumber : ℝ) ≤ S.card := by
          exact_mod_cast G.indepDominationNumber_le_card hS
      _ ≤ _ := hle

/-- **Smallest independent dominating sets are optimal.** If $S$ is an independent dominating
set of $G$ of size equal to the independent domination number of $G$, then $S$ is an optimal set
of clusters of the MPSV-CR instance of $G$ for a haploid genome with conflict graph $G$ and
weights $k = l = 1$.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Supplementary Material,
Section 2 (proof of Theorem 4.1). -/
theorem isOptimal_of_isIndepDominating {S : Finset ν} (hS : G.IsIndepDominating (S : Set ν))
    (hcard : S.card = G.indepDominationNumber) :
    (dominationInstance G).IsOptimal 1 G 1 1 S := by
  refine ⟨(isSatisfiable_dominationInstance_iff G).2 hS.1, fun SC' h' => ?_⟩
  obtain ⟨T, -, hT, hle⟩ := exists_isIndepDominating_of_isSatisfiable G h'
  rw [cost_dominationInstance_of_isDominating G hS.2, hcard]
  calc (G.indepDominationNumber : ℝ) ≤ T.card := by
        exact_mod_cast G.indepDominationNumber_le_card hT
    _ ≤ _ := hle

/-- **Approximate solutions give approximate independent dominating sets.** Let $r$ be a real
number and $\mathrm{SC}$ a satisfiable set of clusters of the MPSV-CR instance of $G$, for a
haploid genome with conflict graph $G$ and weights $k = l = 1$, with
$g(\mathrm{SC}) \le r\, g(\mathrm{SC}')$ for every satisfiable $\mathrm{SC}'$. Then $G$ has an
independent dominating set of size at most $r$ times the independent domination number of $G$.

So, instance by instance, an approximation of haploid MPSV-CR within a factor $r$ yields an
approximation of minimum independent dominating set within the same factor, on a graph with as
many vertices as the instance has clusters.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1, Theorem 4.1
and Supplementary Material, Section 2 (its proof). -/
theorem exists_isIndepDominating_card_le_mul {SC : Finset ν} {r : ℝ}
    (h : (dominationInstance G).IsSatisfiable 1 G SC)
    (happ : ∀ SC', (dominationInstance G).IsSatisfiable 1 G SC' →
      (dominationInstance G).cost 1 1 SC ≤ r * (dominationInstance G).cost 1 1 SC') :
    ∃ S : Finset ν, G.IsIndepDominating (S : Set ν) ∧
      (S.card : ℝ) ≤ r * G.indepDominationNumber := by
  obtain ⟨S, -, hS, hle⟩ := exists_isIndepDominating_of_isSatisfiable G h
  obtain ⟨T, hT, hTind⟩ := G.exists_indepDominationNumber_eq_card
  have := happ T ((isSatisfiable_dominationInstance_iff G).2 hTind.1)
  rw [cost_dominationInstance_of_isDominating G hTind.2, hT] at this
  exact ⟨S, hS, hle.trans this⟩

end Domination

/-! ### Instances as finite data -/

section Encoded

open MetaMathlibExt

/-- **MPSV-CR instances as finite data.** A triple $(A, M, E)$ of a list $A$ of lists of natural
numbers, the candidate alignments of reads $0, \dots, |A| - 1$; a list $M$ of lists of natural
numbers, the alignments of clusters $0, \dots, |M| - 1$; and a list $E$ of pairs of cluster
indices, the conflicting pairs of clusters in a haploid genome.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2. -/
abbrev RawInstance := List (List ℕ) × List (List ℕ) × List (ℕ × ℕ)

namespace RawInstance

variable (x : RawInstance)

/-- **The instance of finite data.** The MPSV-CR instance of $(A, M, E)$ has the reads
$0, \dots, |A| - 1$ and the clusters $0, \dots, |M| - 1$; read $i$ has the alignments listed in
$A_i$ and cluster $j$ consists of the alignments listed in $M_j$.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2. -/
def toInstance : Instance (Fin x.1.length) (Fin x.2.1.length) ℕ where
  reads := univ
  clusters := univ
  alignments := fun i => x.1[i].toFinset
  members := fun j => x.2.1[j].toFinset

/-- **The conflict graph of finite data.** For $(A, M, E)$, two distinct clusters $u$ and $v$
conflict when $(u, v)$ or $(v, u)$ belongs to $E$; pairs of $E$ naming an index of no cluster,
or the same cluster twice, add no conflict.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Sections 4.1 and 4.2. -/
def conflictGraph : SimpleGraph (Fin x.2.1.length) :=
  SimpleGraph.fromRel fun u v => (u.1, v.1) ∈ x.2.2

instance : DecidableRel x.conflictGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.1, v.1) ∈ x.2.2 ∨ (v.1, u.1) ∈ x.2.2)))

/-- **The solution named by a list of cluster indices.** For $(A, M, E)$ and a list $L$ of
natural numbers, the set of the clusters $j < |M|$ with $j \in L$.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2. -/
def solutionOf (L : List ℕ) : Finset (Fin x.2.1.length) :=
  univ.filter fun j => j.1 ∈ L

end RawInstance

open Classical in
/-- **MPSV-CR as a decision problem.** For $p$ haplotypes and rational weights $k$ and $l$, the
decision problem accepts a bitstring exactly when it decodes, under the canonical bitstring
encoding, to a pair of finite data $(A, M, E)$ and a threshold $(a, b)$ such that some set of
clusters of the instance of $(A, M, E)$ is satisfiable for $p$ haplotypes and the conflict graph
of $E$ and has cost $g(\mathrm{SC}) = k\,|\mathrm{SC}| + l \sum_{pe} \delta(\mathrm{SC}, pe)$
at most $a / b$ (which is $0$ when $b = 0$); it rejects every bitstring that decodes to no such
pair.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Sections 4.2 and 4.2.1. -/
noncomputable def mpsvcrDec (p : ℕ) (k l : ℚ) : ComplexityTheory.DecisionProblem := fun s =>
  match BitstringEncoding.bitDecode (α := RawInstance × ℕ × ℕ) s with
  | some (x, a, b) => decide (∃ SC, x.toInstance.IsSatisfiable p x.conflictGraph SC ∧
      x.toInstance.cost k l SC ≤ (a : ℝ) / b)
  | none => false

/-- **The decision problem on encoded instances.** For $p$ haplotypes, rational weights $k$ and
$l$, finite data $x = (A, M, E)$ and a threshold $(a, b)$, the decision problem accepts the
canonical encoding of $(x, (a, b))$ exactly when some satisfiable set of clusters of the
instance of $x$ has cost at most $a / b$.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Sections 4.2 and 4.2.1. -/
theorem mpsvcrDec_bitEncode (p : ℕ) (k l : ℚ) (x : RawInstance) (a b : ℕ) :
    mpsvcrDec p k l (BitstringEncoding.bitEncode (x, a, b)) = true ↔
      ∃ SC, x.toInstance.IsSatisfiable p x.conflictGraph SC ∧
        x.toInstance.cost k l SC ≤ (a : ℝ) / b := by
  unfold mpsvcrDec
  rw [BitstringEncoding.bitDecode_bitEncode]
  exact decide_eq_true_iff

end Encoded

end Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation
