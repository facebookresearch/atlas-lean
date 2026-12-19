/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Partition
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leakage-minimizing data splitting

Joeres, Blumenthal and Kalinina's (k, R, C)-DataSAIL problem splits a finite set of data elements
(biomolecules such as proteins, compounds or sequences, or clusters of them) into $k$ folds so
that similar elements rarely fall into different folds, while every fold keeps a prescribed share
of each entity type and of each class.

A dataset (`Dataset`) has $n$ elements $x$, each with an entity type $t(x)$, a cardinality
$\kappa(x)$ and a set of classes $\sigma(x)$, and a similarity $\mathrm{sim}(x, x')$ for each
ordered pair of elements. A split into $k$ folds is a map $\pi$ from the elements to the folds.
Its leakage (Eq. (2)) is

$$L(\pi) = \sum_{x < x'} [\pi(x) \ne \pi(x')]\, \mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x'),$$

and it is feasible for split fractions $s_i$ and tolerances $\epsilon$ and $\delta$ when it
satisfies the size constraints (Eq. (3)) and the stratification constraints (Eq. (4)). The
problem (Eqs. (5)–(6)) asks for a feasible split of least leakage (`Dataset.IsOptimalSplit`).

## Main declarations

* `Dataset.leakage`, `Dataset.IsFeasibleSplit`, `Dataset.IsOptimalSplit`: the leakage, the
  constraints and the optimization problem;
* `dataSAILDec`: the threshold decision version of the (k, R, C)-DataSAIL problem (is there a
  feasible split of leakage at most $B$?) over the canonical bitstring encoding of instances
  with rational data;
* `isFeasibleSplit_iff_of_isValid_one`: for data whose elements carry only the class $0$, the
  feasible splits for $C \ge 1$ classes are those for one class (Step 1 of the source's proof);
* `graphDataset`, `leakage_graphDataset`, `isOptimalSplit_graphDataset_iff`: the dataset of a
  simple graph, whose leakage is the number of cut edges and whose optimal splits are the
  minimum $k$-sections when $k$ divides the number of vertices (Step 3 of the source's proof);
* `fromPartition`, `dataSAILDec_fromPartition`: a map from PARTITION instances to encoded
  (k, R, C)-DataSAIL instances which, for $k \ge 2$ and $R \ge 1$, preserves the answer on every
  encoded PARTITION instance.

Lean conventions: elements are indexed by `Fin n`; entity types, classes and folds are numbered
from $0$ (the source numbers them from $1$); and the leakage reads the similarity at $(x, x')$
for $x < x'$ in the order of `Fin n`.

## References

* R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information leakage
  with DataSAIL*, Nature Communications 16 (2025), 3337,
  <https://doi.org/10.1038/s41467-025-58606-8>, PMCID PMC11978981: section
  "The (k, R, C)-DataSAIL problem", Eqs. (2)–(6) and Theorem 1; Methods, section
  "Proof of Theorem 1", Steps 1 and 3 and Eqs. (10)–(11).
* M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), PARTITION [SP12].
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting

open Finset

/-- **Datasets for leakage-minimizing data splitting.** A dataset has $n$ data elements, indexed
by `Fin n`; each element $x$ has an entity type $t(x) \in \mathbb{N}$, a cardinality
$\kappa(x) \in \mathbb{N}$ and a finite set of classes $\sigma(x) \subseteq \mathbb{N}$, and each
ordered pair of elements has a similarity $\mathrm{sim}(x, x') \in \mathbb{R}$. Entity types and
classes are numbered from $0$.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, section
"The (k, R, C)-DataSAIL problem". -/
structure Dataset where
  /-- The number $n$ of data elements. -/
  size : ℕ
  /-- The entity type $t(x)$ of an element. -/
  type : Fin size → ℕ
  /-- The cardinality $\kappa(x)$ of an element. -/
  card : Fin size → ℕ
  /-- The set of classes $\sigma(x)$ of an element. -/
  classes : Fin size → Finset ℕ
  /-- The similarity $\mathrm{sim}(x, x')$ of an ordered pair of elements. -/
  sim : Fin size → Fin size → ℝ

namespace Dataset

variable (d : Dataset) {k : ℕ}

/-- **Total cardinality of an entity type.** For an entity type $r$,
$n_r = \sum_{x :\, t(x) = r} \kappa(x)$.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, section
"The (k, R, C)-DataSAIL problem", the definition of $n_r$. -/
def typeTotal (r : ℕ) : ℕ :=
  ∑ x ∈ univ.filter (fun x => d.type x = r), d.card x

/-- **Total cardinality of a class within an entity type.** For an entity type $r$ and a class
$c$, $n_r^c = \sum_{x :\, t(x) = r,\ c \in \sigma(x)} \kappa(x)$.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, the definition of $n_r^c$ after
Eq. (4). -/
def classTotal (r c : ℕ) : ℕ :=
  ∑ x ∈ univ.filter (fun x => d.type x = r ∧ c ∈ d.classes x), d.card x

/-- **Cardinality of an entity type in a fold.** For a split $\pi$ into $k$ folds, a fold $i$
and an entity type $r$, the sum $\sum_{x \in \mathcal{D}_i^\pi,\ t(x) = r} \kappa(x)$ over the
fold $\mathcal{D}_i^\pi = \pi^{-1}(i)$, the left-hand side of Eq. (3).

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eq. (3). -/
def foldTypeTotal (π : Fin d.size → Fin k) (i : Fin k) (r : ℕ) : ℕ :=
  ∑ x ∈ (univ.filter fun x => d.type x = r).filter (fun x => π x = i), d.card x

/-- **Cardinality of a class within an entity type in a fold.** For a split $\pi$ into $k$
folds, a fold $i$, an entity type $r$ and a class $c$, the sum
$\sum_{x \in \mathcal{D}_i^\pi,\ t(x) = r,\ c \in \sigma(x)} \kappa(x)$ over the fold
$\mathcal{D}_i^\pi = \pi^{-1}(i)$, the left-hand side of Eq. (4).

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eq. (4). -/
def foldClassTotal (π : Fin d.size → Fin k) (i : Fin k) (r c : ℕ) : ℕ :=
  ∑ x ∈ (univ.filter fun x => d.type x = r ∧ c ∈ d.classes x).filter (fun x => π x = i),
    d.card x

/-- **Information leakage of a split.** For a split $\pi$ into $k$ folds,

$$L(\pi) = \sum_{x < x'} [\pi(x) \ne \pi(x')]\, \mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x'),$$

where the sum runs over the pairs $x < x'$ of elements in the order of `Fin n`, so over each
unordered pair of distinct elements once with the similarity read at $(x, x')$, and $[\cdot]$ is
the Iverson bracket.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eq. (2). -/
def leakage (π : Fin d.size → Fin k) : ℝ :=
  ∑ p ∈ (univ : Finset (Fin d.size × Fin d.size)).filter (fun p => p.1 < p.2),
    if π p.1 = π p.2 then 0 else d.sim p.1 p.2 * d.card p.1 * d.card p.2

/-- **Size constraints.** A split $\pi$ into $k$ folds satisfies the size constraints for $R$
entity types, split fractions $s_0, \dots, s_{k-1}$ and a tolerance $\epsilon$ when

$$\sum_{x \in \mathcal{D}_i^\pi,\ t(x) = r} \kappa(x) \ge (1 - \epsilon)\, s_i\, n_r$$

for every fold $i$ and every entity type $r < R$.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eq. (3). -/
def SatisfiesSizeConstraints (R : ℕ) (s : Fin k → ℝ) (ε : ℝ) (π : Fin d.size → Fin k) :
    Prop :=
  ∀ i, ∀ r < R, (1 - ε) * s i * d.typeTotal r ≤ d.foldTypeTotal π i r

/-- **Stratification constraints.** A split $\pi$ into $k$ folds satisfies the stratification
constraints for $R$ entity types, $C$ classes, split fractions $s_0, \dots, s_{k-1}$ and a
tolerance $\delta$ when

$$\sum_{x \in \mathcal{D}_i^\pi,\ t(x) = r,\ c \in \sigma(x)} \kappa(x) \ge
(1 - \delta)\, s_i\, n_r^c$$

for every fold $i$, every entity type $r < R$ and every class $c < C$.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eq. (4). -/
def SatisfiesStratificationConstraints (R C : ℕ) (s : Fin k → ℝ) (δ : ℝ)
    (π : Fin d.size → Fin k) : Prop :=
  ∀ i, ∀ r < R, ∀ c < C, (1 - δ) * s i * d.classTotal r c ≤ d.foldClassTotal π i r c

/-- **Feasible splits.** A split $\pi$ into $k$ folds is feasible for $R$ entity types, $C$
classes, split fractions $s$ and tolerances $\epsilon$ and $\delta$ when it satisfies the size
constraints (`SatisfiesSizeConstraints`) and the stratification constraints
(`SatisfiesStratificationConstraints`).

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eq. (6). -/
def IsFeasibleSplit (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (π : Fin d.size → Fin k) : Prop :=
  d.SatisfiesSizeConstraints R s ε π ∧ d.SatisfiesStratificationConstraints R C s δ π

/-- **Optimal splits.** A split $\pi$ into $k$ folds is optimal for $R$ entity types, $C$
classes, split fractions $s$ and tolerances $\epsilon$ and $\delta$ when it is feasible and
$L(\pi) \le L(\pi')$ for every feasible split $\pi'$ into $k$ folds.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eqs. (5)–(6). -/
def IsOptimalSplit (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (π : Fin d.size → Fin k) : Prop :=
  d.IsFeasibleSplit R C s ε δ π ∧
    ∀ π' : Fin d.size → Fin k, d.IsFeasibleSplit R C s ε δ π' → d.leakage π ≤ d.leakage π'

/-- **Feasible splits of bounded leakage.** For $k$ folds, $R$ entity types, $C$ classes, split
fractions $s$, tolerances $\epsilon$ and $\delta$ and a threshold $B$, some split $\pi$ into $k$
folds is feasible (`IsFeasibleSplit`) and has leakage $L(\pi) \le B$.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eqs. (2)–(6). -/
def HasFeasibleSplitWithin (R C : ℕ) (s : Fin k → ℝ) (ε δ B : ℝ) : Prop :=
  ∃ π : Fin d.size → Fin k, d.IsFeasibleSplit R C s ε δ π ∧ d.leakage π ≤ B

/-- **Datasets of the (k, R, C)-DataSAIL problem.** For $R$ entity types and $C$ classes, every
element $x$ has entity type $t(x) < R$, cardinality $\kappa(x) \ge 1$ and classes
$\sigma(x) \subseteq \{0, \dots, C - 1\}$.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, section
"The (k, R, C)-DataSAIL problem": $t(x) \in [R]$, $\kappa(x) \in \mathbb{N}_{\ge 1}$ and
$\sigma(x) \subseteq [C]$. -/
def IsValid (R C : ℕ) : Prop :=
  ∀ x, d.type x < R ∧ 1 ≤ d.card x ∧ ∀ c ∈ d.classes x, c < C

end Dataset

/-- **Admissible split fractions and tolerances.** Split fractions $s_0, \dots, s_{k-1}$ with
$s_i \in (0, 1)$ for every $i$ and $\sum_i s_i = 1$, and tolerances $\epsilon \in [0, 1)$ and
$\delta \in [0, 1]$.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, the conditions before Eqs. (3)
and (4). -/
def ValidParameters {k : ℕ} (s : Fin k → ℝ) (ε δ : ℝ) : Prop :=
  (∀ i, 0 < s i ∧ s i < 1) ∧ ∑ i, s i = 1 ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ ≤ 1

/-! ### Folds and constraints -/

namespace Dataset

variable (d : Dataset) {k : ℕ}

/-- **The folds of a split share out each entity type.** For a dataset, a split $\pi$ into $k$
folds and an entity type $r$, the cardinalities of type $r$ in the $k$ folds add up to the total
cardinality of type $r$: $\sum_i \sum_{x \in \mathcal{D}_i^\pi,\ t(x) = r} \kappa(x) = n_r$.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eq. (3) and the definition of
$n_r$. -/
theorem sum_foldTypeTotal (π : Fin d.size → Fin k) (r : ℕ) :
    ∑ i, d.foldTypeTotal π i r = d.typeTotal r := by
  unfold foldTypeTotal typeTotal
  exact Finset.sum_fiberwise _ _ _

private theorem forall_le_iff_forall_eq {f : Fin k → ℝ} {m : ℝ} (hsum : ∑ i, f i = k * m) :
    (∀ i, m ≤ f i) ↔ ∀ i, f i = m := by
  refine ⟨fun h => ?_, fun h i => (h i).ge⟩
  have h2 : ∑ _i : Fin k, m = ∑ i, f i := by
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  intro i
  exact ((Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp h2 i (mem_univ i)).symm

private theorem satisfiesStratificationConstraints_one (R C : ℕ) (s : Fin k → ℝ)
    (π : Fin d.size → Fin k) : d.SatisfiesStratificationConstraints R C s 1 π := by
  intro i r _ c _
  simp only [sub_self, zero_mul]
  exact Nat.cast_nonneg _

/-- **Data with one class have the same feasible splits for more classes** (Step 1 of the proof
of Theorem 1). Let $d$ be a dataset whose elements have entity types less than $R$, cardinalities
at least $1$ and no class other than $0$ (`IsValid R 1`), and let $C \ge 1$. Then for all split
fractions $s$, tolerances $\epsilon$ and $\delta$ and every split $\pi$ into $k$ folds, $\pi$
is feasible for $R$ entity types and $C$ classes if and only if it is feasible for $R$ entity
types and one class: the stratification constraints of the classes $c \ge 1$ hold for every
split.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Methods, section
"Proof of Theorem 1", Step 1. -/
theorem isFeasibleSplit_iff_of_isValid_one {R C : ℕ} (hd : d.IsValid R 1) (hC : 1 ≤ C)
    (s : Fin k → ℝ) (ε δ : ℝ) (π : Fin d.size → Fin k) :
    d.IsFeasibleSplit R C s ε δ π ↔ d.IsFeasibleSplit R 1 s ε δ π := by
  have hzero : ∀ r c, 1 ≤ c → d.classTotal r c = 0 := by
    intro r c hc
    unfold classTotal
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [mem_filter, mem_univ, true_and] at hx
    have := (hd x).2.2 c hx.2
    omega
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨hs, fun i r hr c hc => ht i r hr c (by omega)⟩
  · rintro ⟨hs, ht⟩
    refine ⟨hs, fun i r hr c _ => ?_⟩
    rcases Nat.eq_zero_or_pos c with rfl | hc'
    · exact ht i r hr 0 Nat.one_pos
    · rw [hzero r c hc']
      simp only [Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _

end Dataset

/-! ### The dataset of a graph -/

section Graph

variable {n k : ℕ}

/-- **The dataset of a graph.** For a simple graph $G$ on the vertices `Fin n`, the dataset whose
elements are the vertices, each of entity type $0$, cardinality $1$ and class set $\{0\}$, with
similarity $\mathrm{sim}(x, x') = 1$ when $x$ and $x'$ are adjacent and $0$ otherwise.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Methods, section
"Proof of Theorem 1", Step 3. -/
def graphDataset (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Dataset where
  size := n
  type _ := 0
  card _ := 1
  classes _ := {0}
  sim x y := if G.Adj x y then 1 else 0

/-- **Cut size of a split of a graph.** For a simple graph $G$ on `Fin n` and a split $\pi$ of
its vertices into $k$ folds, the number of pairs $(x, x')$ with $x < x'$, $x$ adjacent to $x'$
and $\pi(x) \ne \pi(x')$, so each edge whose ends lie in different folds is counted once.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Methods, section
"Proof of Theorem 1", Step 3 (the objective of the minimum $k$-section problem). -/
def cutSize (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (π : Fin n → Fin k) : ℕ :=
  ((univ : Finset (Fin n × Fin n)).filter
    fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ π p.1 ≠ π p.2).card

/-- **Balanced splits.** A split $\pi$ of `Fin n` into $k$ folds is balanced with fold size $q$
when every fold has exactly $q$ elements, $|\pi^{-1}(i)| = q$ for every fold $i$.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Methods, section
"Proof of Theorem 1", Eq. (11). -/
def IsBalanced (q : ℕ) (π : Fin n → Fin k) : Prop :=
  ∀ i, (univ.filter fun x => π x = i).card = q

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- **The leakage of a split of a graph's dataset is its cut size** (Step 3 of the proof of
Theorem 1). For a simple graph $G$ on `Fin n` and every split $\pi$ of its vertices into $k$
folds, the leakage of $\pi$ on the dataset of $G$ (`graphDataset`) is the number of edges whose
ends lie in different folds, $L(\pi) = \sum_{uv \in E} [\pi(u) \ne \pi(v)]$ (`cutSize`).

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Methods, section
"Proof of Theorem 1", Step 3. -/
theorem leakage_graphDataset (π : Fin n → Fin k) :
    (graphDataset G).leakage π = cutSize G π := by
  have h : ∀ p : Fin n × Fin n,
      (if π p.1 = π p.2 then (0 : ℝ) else
        (if G.Adj p.1 p.2 then (1 : ℝ) else 0) * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) =
      if G.Adj p.1 p.2 ∧ π p.1 ≠ π p.2 then 1 else 0 := by
    intro p
    by_cases h1 : π p.1 = π p.2 <;> by_cases h2 : G.Adj p.1 p.2 <;> simp [h1, h2]
  unfold Dataset.leakage cutSize
  simp only [graphDataset, h]
  rw [Finset.sum_boole]
  congr 2
  ext p
  simp only [ne_eq, mem_filter, mem_univ, true_and, and_congr_left_iff, and_imp]
  exact fun _ _ => ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

private theorem foldTypeTotal_graphDataset (π : Fin n → Fin k) (i : Fin k) :
    (graphDataset G).foldTypeTotal π i 0 = (univ.filter fun x => π x = i).card := by
  change ∑ x ∈ ((univ : Finset (Fin n)).filter fun _ => (0 : ℕ) = 0).filter
    (fun x => π x = i), (1 : ℕ) = _
  simp

private theorem typeTotal_graphDataset : (graphDataset G).typeTotal 0 = n := by
  change ∑ x ∈ (univ : Finset (Fin n)).filter (fun _ => (0 : ℕ) = 0), (1 : ℕ) = n
  simp

/-- **Size constraints of a graph's dataset are balance** (Step 3 of the proof of Theorem 1,
Eq. (11)). Let $G$ be a simple graph on `Fin n`, let $k \ge 1$ and let $q$ satisfy $n = k q$.
Then a split $\pi$ of the vertices into $k$ folds satisfies the size constraints of the dataset
of $G$ for one entity type, split fractions $s_i = 1/k$ and tolerance $\epsilon = 0$ if and only
if every fold has exactly $q$ vertices (`IsBalanced q π`).

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Methods, section
"Proof of Theorem 1", Step 3 and Eq. (11). -/
theorem satisfiesSizeConstraints_graphDataset_iff {q : ℕ} (hk : 0 < k) (hn : n = k * q)
    (π : Fin n → Fin k) :
    (graphDataset G).SatisfiesSizeConstraints 1 (fun _ => (k : ℝ)⁻¹) 0 π ↔ IsBalanced q π := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hnR : (n : ℝ) = k * q := by exact_mod_cast hn
  have e : (1 - 0) * (k : ℝ)⁻¹ * (k * q) = q := by
    rw [sub_zero, one_mul, ← mul_assoc, inv_mul_cancel₀ hk', one_mul]
  have hsum : ∑ i, ((univ.filter fun x => π x = i).card : ℝ) = k * q := by
    have := (graphDataset G).sum_foldTypeTotal π 0
    rw [typeTotal_graphDataset] at this
    simp only [foldTypeTotal_graphDataset] at this
    have h0 : ∑ i, ((univ.filter fun x => π x = i).card : ℝ) = n := by exact_mod_cast this
    rw [h0]
    exact_mod_cast hn
  have key : (∀ i, (q : ℝ) ≤ (univ.filter fun x => π x = i).card) ↔
      ∀ i, ((univ.filter fun x => π x = i).card : ℝ) = q :=
    Dataset.forall_le_iff_forall_eq hsum
  constructor
  · intro h
    have h' : ∀ i, (q : ℝ) ≤ (univ.filter fun x => π x = i).card := by
      intro i
      have := h i 0 Nat.one_pos
      rw [typeTotal_graphDataset, foldTypeTotal_graphDataset, hnR] at this
      calc (q : ℝ) = (1 - 0) * (k : ℝ)⁻¹ * (k * q) := e.symm
        _ ≤ _ := this
    intro i
    exact_mod_cast key.mp h' i
  · intro h i r hr
    obtain rfl : r = 0 := by omega
    rw [typeTotal_graphDataset, foldTypeTotal_graphDataset, h i, hnR]
    exact e.le

/-- **Optimal splits of a graph's dataset are its minimum $k$-sections** (Step 3 of the proof of
Theorem 1). Let $G$ be a simple graph on `Fin n`, let $k \ge 1$, let $q$ satisfy $n = k q$ and
let $C$ be a number of classes. For the dataset of $G$ with one entity type, $C$ classes, split
fractions $s_i = 1/k$ and tolerances $\epsilon = 0$ and $\delta = 1$, a split $\pi$ of the
vertices into $k$ folds is optimal if and only if every fold of $\pi$ has exactly $q$ vertices
and the cut size of $\pi$ is at most that of every split into $k$ folds of exactly $q$ vertices
each.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Methods, section
"Proof of Theorem 1", Step 3. -/
theorem isOptimalSplit_graphDataset_iff {q : ℕ} (hk : 0 < k) (hn : n = k * q) (C : ℕ)
    (π : Fin n → Fin k) :
    (graphDataset G).IsOptimalSplit 1 C (fun _ => (k : ℝ)⁻¹) 0 1 π ↔
      IsBalanced q π ∧ ∀ π' : Fin n → Fin k, IsBalanced q π' → cutSize G π ≤ cutSize G π' := by
  have hfeas : ∀ π' : Fin n → Fin k,
      (graphDataset G).IsFeasibleSplit 1 C (fun _ => (k : ℝ)⁻¹) 0 1 π' ↔ IsBalanced q π' :=
    fun π' => ⟨fun h => (satisfiesSizeConstraints_graphDataset_iff G hk hn π').mp h.1,
      fun h => ⟨(satisfiesSizeConstraints_graphDataset_iff G hk hn π').mpr h,
        (graphDataset G).satisfiesStratificationConstraints_one 1 C _ π'⟩⟩
  unfold Dataset.IsOptimalSplit
  refine and_congr (hfeas π)
    (forall_congr' fun (π' : Fin n → Fin k) => imp_congr (hfeas π') ?_)
  rw [leakage_graphDataset, leakage_graphDataset, Nat.cast_le]

end Graph

/-! ### The decision problem -/

section Decision

open MetaMathlibExt

/-- **Encoded rational numbers.** A triple $(s, a, b)$ of a sign bit $s$ and natural numbers $a$
and $b$ encodes the rational number $(-1)^s a / b$ (`EncodedRat.val`).

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, section
"The (k, R, C)-DataSAIL problem" (the rational data of an instance). -/
abbrev EncodedRat := Bool × ℕ × ℕ

/-- **Value of an encoded rational number.** The real number $(-1)^s a / b$ of an encoded
rational number $(s, a, b)$, where $(-1)^s = -1$ when $s$ is true; it is $0$ when $b = 0$.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, section
"The (k, R, C)-DataSAIL problem" (the rational data of an instance). -/
noncomputable def EncodedRat.val (q : EncodedRat) : ℝ :=
  (if q.1 then -1 else 1) * ((q.2.1 : ℝ) / q.2.2)

/-- **Encoded (k, R, C)-DataSAIL instances.** An instance is a tuple
$(E, S, f, \epsilon, \delta, B)$ of a list $E$ of triples $(t, \kappa, \sigma)$, one for each
data element, of an entity type $t$, a cardinality $\kappa$ and a list $\sigma$ of classes; a
similarity matrix $S$, given as a list of rows of encoded rationals; a list $f$ of encoded split
fractions; and encoded rationals for the tolerances $\epsilon$ and $\delta$ and for the leakage
threshold $B$.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, section
"The (k, R, C)-DataSAIL problem" and Eqs. (2)–(6). -/
abbrev DataSAILInstance :=
  List (ℕ × ℕ × List ℕ) × List (List EncodedRat) × List EncodedRat × EncodedRat × EncodedRat ×
    EncodedRat

namespace DataSAILInstance

variable (i : DataSAILInstance)

/-- **The dataset of an encoded instance.** For an instance $(E, S, f, \epsilon, \delta, B)$ with
$E = (e_0, \dots, e_{n-1})$, the dataset with $n$ elements in which element $x$ has entity type
$t$, cardinality $\kappa$ and, as classes, the entries of the list $\sigma$, where
$e_x = (t, \kappa, \sigma)$; and $\mathrm{sim}(x, x')$ is the value of entry $x'$ of row $x$ of
$S$, read as $0$ when that entry is missing.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, section
"The (k, R, C)-DataSAIL problem". -/
noncomputable def toDataset : Dataset where
  size := i.1.length
  type x := (i.1.get x).1
  card x := (i.1.get x).2.1
  classes x := (i.1.get x).2.2.toFinset
  sim x y := EncodedRat.val ((i.2.1.getD x []).getD y (false, 0, 1))

/-- **Split fractions of an encoded instance.** For $k$ folds, the fraction $s_j$ of fold $j$ is
the value of entry $j$ of the list $f$ of an instance $(E, S, f, \epsilon, \delta, B)$, read as
$0$ when that entry is missing.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, the split
fractions $s_i$ before Eq. (3). -/
noncomputable def fractions (k : ℕ) (j : Fin k) : ℝ :=
  EncodedRat.val (i.2.2.1.getD j (false, 0, 1))

/-- **Well-formed (k, R, C)-DataSAIL instances.** An instance $(E, S, f, \epsilon, \delta, B)$
with $n$ elements is well-formed for $k$ folds, $R$ entity types and $C$ classes when every
element has entity type less than $R$, cardinality at least $1$ and classes less than $C$; $S$ has
$n$ rows of $n$ entries each; $f$ has $k$ entries; every encoded rational of $S$, $f$, $\epsilon$,
$\delta$ and $B$ has a positive denominator; and the split fractions and tolerances are
admissible (`ValidParameters`).

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, section
"The (k, R, C)-DataSAIL problem". -/
def WellFormed (k R C : ℕ) : Prop :=
  (∀ e ∈ i.1, e.1 < R ∧ 1 ≤ e.2.1 ∧ ∀ c ∈ e.2.2, c < C) ∧
    i.2.1.length = i.1.length ∧
    (∀ row ∈ i.2.1, row.length = i.1.length ∧ ∀ q ∈ row, 0 < q.2.2) ∧
    i.2.2.1.length = k ∧ (∀ q ∈ i.2.2.1, 0 < q.2.2) ∧
    0 < i.2.2.2.1.2.2 ∧ 0 < i.2.2.2.2.1.2.2 ∧ 0 < i.2.2.2.2.2.2.2 ∧
    ValidParameters (i.fractions k) (EncodedRat.val i.2.2.2.1) (EncodedRat.val i.2.2.2.2.1)

/-- **Yes-instances of the (k, R, C)-DataSAIL decision problem.** Some split of the dataset of
an instance $(E, S, f, \epsilon, \delta, B)$ into $k$ folds is feasible for $R$ entity types,
$C$ classes, the split fractions of $f$ and the tolerances $\epsilon$ and $\delta$, and has
leakage at most $B$ (`Dataset.HasFeasibleSplitWithin`).

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eqs. (2)–(6). -/
def Feasible (k R C : ℕ) : Prop :=
  i.toDataset.HasFeasibleSplitWithin R C (i.fractions k) (EncodedRat.val i.2.2.2.1)
    (EncodedRat.val i.2.2.2.2.1) (EncodedRat.val i.2.2.2.2.2)

end DataSAILInstance

open Classical in
/-- **The (k, R, C)-DataSAIL problem as a decision problem.** For $k$ folds, $R$ entity types and
$C$ classes, it accepts a bitstring $x$ exactly when $x$ decodes, under the canonical bitstring
encoding of instances $(E, S, f, \epsilon, \delta, B)$ (`DataSAILInstance`), to a well-formed
instance with a feasible split of leakage at most $B$; it rejects every bitstring that decodes
to no instance.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eqs. (2)–(6). -/
noncomputable def dataSAILDec (k R C : ℕ) : ComplexityTheory.DecisionProblem := fun x =>
  match BitstringEncoding.bitDecode (α := DataSAILInstance) x with
  | some i => decide (i.WellFormed k R C ∧ i.Feasible k R C)
  | none => false

/-- **The decision problem on encoded instances.** For natural numbers $k$, $R$ and $C$ and an
instance $i$, the (k, R, C)-DataSAIL decision problem accepts the canonical encoding of $i$
exactly when $i$ is well-formed (`DataSAILInstance.WellFormed`) and has a feasible split of
leakage at most its threshold (`DataSAILInstance.Feasible`).

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eqs. (2)–(6). -/
theorem dataSAILDec_bitEncode (k R C : ℕ) (i : DataSAILInstance) :
    dataSAILDec k R C (BitstringEncoding.bitEncode i) = true ↔
      i.WellFormed k R C ∧ i.Feasible k R C := by
  simp [dataSAILDec]


/-! ### A map from PARTITION -/

/-- **Cardinalities of the PARTITION gadget.** For a number $k$ of folds and a list $a$ of
natural numbers with sum $S$, the empty list when $S = 0$; otherwise the list of the numbers
$2 a_j$ for the nonzero entries $a_j$ of $a$, in order, followed by $k - 2$ entries equal to
$S$.

Source: PARTITION, problem [SP12] of M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), with the cardinalities $\kappa(x) \in \mathbb{N}_{\ge 1}$ of
R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information leakage
with DataSAIL", Nature Communications 16 (2025), 3337, section
"The (k, R, C)-DataSAIL problem". -/
def partitionGadgetCards (k : ℕ) (a : List ℕ) : List ℕ :=
  if a.sum = 0 then [] else (a.filter (· ≠ 0)).map (2 * ·) ++ List.replicate (k - 2) a.sum

/-- **The (k, R, C)-DataSAIL instance of a PARTITION instance.** For a number $k$ of folds and a
list $a$ of natural numbers, the encoded instance with one element for each entry $\kappa$ of
`partitionGadgetCards k a`, of entity type $0$, cardinality $\kappa$ and no class; an
$n \times n$ similarity matrix with every entry $0$, for the number $n$ of elements; $k$ split
fractions $1/k$; tolerances $\epsilon = \delta = 0$; and leakage threshold $B = 0$.

Source: PARTITION, problem [SP12] of M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), and the (k, R, C)-DataSAIL problem of R. Joeres, D. B. Blumenthal and
O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature
Communications 16 (2025), 3337, Eqs. (2)–(6). -/
def fromPartition (k : ℕ) (a : List ℕ) : DataSAILInstance :=
  ((partitionGadgetCards k a).map fun c => (0, c, []),
    List.replicate (partitionGadgetCards k a).length
      (List.replicate (partitionGadgetCards k a).length (false, 0, 1)),
    List.replicate k (false, 1, k), (false, 0, 1), (false, 0, 1), (false, 0, 1))

private theorem sum_filter_ne_zero (l : List ℕ) : (l.filter (· ≠ 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.filter_cons, List.sum_cons]
    split_ifs with h <;> simp_all

private theorem sum_range_getD (b : List ℕ) : ∑ j ∈ range b.length, b.getD j 0 = b.sum := by
  induction b with
  | nil => simp
  | cons c b ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons, ih]
    omega

private theorem exists_sublist_sum (b : List ℕ) (keep : ℕ → Bool) :
    ∃ s : List ℕ, s.Sublist b ∧
      s.sum = ∑ j ∈ range b.length, if keep j then b.getD j 0 else 0 := by
  induction b generalizing keep with
  | nil => exact ⟨[], List.Sublist.slnil, by simp⟩
  | cons c b ih =>
    obtain ⟨s, hs, he⟩ := ih (fun j => keep (j + 1))
    rw [List.length_cons, Finset.sum_range_succ']
    cases h0 : keep 0
    · refine ⟨s, hs.cons c, ?_⟩
      simp only [List.getD_cons_succ, he]
      simp
    · refine ⟨c :: s, hs.cons_cons c, ?_⟩
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons, he]
      simp only [↓reduceIte]
      omega

private theorem exists_keep_of_sublist {s b : List ℕ} (h : s.Sublist b) :
    ∃ keep : ℕ → Bool, ∑ j ∈ range b.length, (if keep j then b.getD j 0 else 0) = s.sum := by
  induction h with
  | slnil => exact ⟨fun _ => false, by simp⟩
  | cons c _ ih =>
    obtain ⟨keep, hk⟩ := ih
    refine ⟨fun j => if j = 0 then false else keep (j - 1), ?_⟩
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hk]
    simp
  | cons_cons c _ ih =>
    obtain ⟨keep, hk⟩ := ih
    refine ⟨fun j => if j = 0 then true else keep (j - 1), ?_⟩
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, hk, List.sum_cons]
    omega

private theorem gadget_total {k : ℕ} (hk : 2 ≤ k) (a : List ℕ) {n : ℕ} (w : Fin n → ℕ)
    (hn : n = (a.filter (· ≠ 0)).length + (k - 2))
    (hw : ∀ x : Fin n, w x = if (x : ℕ) < (a.filter (· ≠ 0)).length then
      2 * (a.filter (· ≠ 0)).getD x 0 else a.sum) :
    ∑ x, w x = k * a.sum := by
  subst hn
  rw [Fin.sum_univ_add]
  have hL : ∀ j : Fin (a.filter (· ≠ 0)).length,
      w (Fin.castAdd (k - 2) j) = 2 * (a.filter (· ≠ 0)).getD j 0 := by
    intro j
    rw [hw, Fin.val_castAdd, ite_eq_left j.isLt]
  have hR : ∀ j : Fin (k - 2), w (Fin.natAdd (a.filter (· ≠ 0)).length j) = a.sum := by
    intro j
    rw [hw, Fin.val_natAdd, ite_eq_right (by omega)]
  simp only [hL, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun j => (a.filter (· ≠ 0)).getD j 0), sum_range_getD,
    sum_filter_ne_zero]
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

private theorem gadget_iff {k : ℕ} (hk : 2 ≤ k) (a : List ℕ) {n : ℕ} (w : Fin n → ℕ)
    (hn : n = (a.filter (· ≠ 0)).length + (k - 2))
    (hw : ∀ x : Fin n, w x = if (x : ℕ) < (a.filter (· ≠ 0)).length then
      2 * (a.filter (· ≠ 0)).getD x 0 else a.sum) :
    (∃ π : Fin n → Fin k, ∀ i, a.sum ≤ ∑ x ∈ univ.filter (fun x => π x = i), w x) ↔
      MetaMathlibExt.Complexity.NPComplete.Partition.PartitionFeasible a := by
  have htotal := gadget_total hk a w hn hw
  set b := a.filter (· ≠ 0) with hb
  set m := b.length with hm
  have hbS : b.sum = a.sum := sum_filter_ne_zero a
  subst hn
  have hwL : ∀ j : Fin m, w (Fin.castAdd (k - 2) j) = 2 * b.getD j 0 := by
    intro j
    rw [hw, Fin.val_castAdd, ite_eq_left j.isLt]
  have hwR : ∀ j : Fin (k - 2), w (Fin.natAdd m j) = a.sum := by
    intro j
    rw [hw, Fin.val_natAdd, ite_eq_right (by omega)]
  have hfold : ∀ (π : Fin (m + (k - 2)) → Fin k) (i : Fin k),
      ∑ x ∈ univ.filter (fun x => π x = i), w x =
        ∑ j : Fin m, (if π (Fin.castAdd (k - 2) j) = i then 2 * b.getD j 0 else 0) +
          ∑ j : Fin (k - 2), (if π (Fin.natAdd m j) = i then a.sum else 0) := by
    intro π i
    rw [Finset.sum_filter, Fin.sum_univ_add]
    simp only [hwL, hwR]
  constructor
  · rintro ⟨π, hπ⟩
    have htot : ∑ i, ∑ x ∈ univ.filter (fun x => π x = i), w x = ∑ _i : Fin k, a.sum := by
      rw [Finset.sum_fiberwise univ π w, htotal, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have heq : ∀ i, ∑ x ∈ univ.filter (fun x => π x = i), w x = a.sum := fun i =>
      ((Finset.sum_eq_sum_iff_of_le (fun i _ => hπ i)).mp htot.symm i (mem_univ i)).symm
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := univ.image fun j : Fin (k - 2) => π (Fin.natAdd m j)) (t := univ) (by
        calc (univ.image fun j : Fin (k - 2) => π (Fin.natAdd m j)).card
            ≤ (univ : Finset (Fin (k - 2))).card := Finset.card_image_le
          _ < (univ : Finset (Fin k)).card := by simp only [card_univ, Fintype.card_fin]; omega)
    have hcopy : ∀ j : Fin (k - 2), π (Fin.natAdd m j) ≠ i₀ := fun j hj =>
      hi₀ (Finset.mem_image.mpr ⟨j, mem_univ j, hj⟩)
    have h0 := heq i₀
    rw [hfold] at h0
    simp only [hcopy, ↓reduceIte, Finset.sum_const_zero, add_zero] at h0
    let keep : ℕ → Bool := fun j =>
      if h : j < m then decide (π (Fin.castAdd (k - 2) ⟨j, h⟩) = i₀) else false
    have hkeep : ∀ j : Fin m,
        (if π (Fin.castAdd (k - 2) j) = i₀ then 2 * b.getD j 0 else 0) =
          2 * (if keep j then b.getD j 0 else 0) := by
      intro j
      have hkj : keep j = decide (π (Fin.castAdd (k - 2) j) = i₀) := by
        simp only [keep, j.isLt, ↓reduceDIte, Fin.eta]
      rw [hkj]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun j _ => hkeep j, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun j => if keep j then b.getD j 0 else 0) m] at h0
    obtain ⟨s, hs, hsum⟩ := exists_sublist_sum b keep
    refine ⟨s, hs.trans List.filter_sublist, ?_⟩
    rw [hsum, ← hm]
    omega
  · rintro ⟨s, hs, he⟩
    obtain ⟨keep, hkeep⟩ := exists_keep_of_sublist (hs.filter (· ≠ 0))
    rw [sum_filter_ne_zero, ← hb, ← hm] at hkeep
    have hcompl : ∑ j ∈ range m, (if keep j then 0 else b.getD j 0) + s.sum = a.sum := by
      rw [← hkeep, ← Finset.sum_add_distrib, ← hbS, ← sum_range_getD b]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp only [zero_add, add_zero]
    let π : Fin (m + (k - 2)) → Fin k := Fin.addCases
      (fun j => ⟨if keep j then 0 else 1, by split_ifs <;> omega⟩)
      (fun j => ⟨j + 2, by omega⟩)
    refine ⟨π, fun i => le_of_eq ?_⟩
    rw [hfold]
    simp only [π, Fin.addCases_left, Fin.addCases_right, Fin.ext_iff]
    obtain ⟨i, hi⟩ := i
    simp only
    obtain rfl | rfl | hi2 : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
    · have h1 : ∀ j : Fin m, (if (if keep j then 0 else 1) = 0 then 2 * b.getD j 0 else 0) =
          2 * (if keep j then b.getD j 0 else 0) := by
        intro j
        cases keep j <;> simp
      simp only [h1, ← Finset.mul_sum, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        ↓reduceIte, Finset.sum_const_zero, add_zero]
      rw [Fin.sum_univ_eq_sum_range (fun j => if keep j then b.getD j 0 else 0) m, hkeep]
      omega
    · have h1 : ∀ j : Fin m, (if (if keep j then 0 else 1) = 1 then 2 * b.getD j 0 else 0) =
          2 * (if keep j then 0 else b.getD j 0) := by
        intro j
        cases keep j <;> simp
      have h2 : ∀ j : Fin (k - 2), (if (j : ℕ) + 2 = 1 then a.sum else 0) = 0 := by
        intro j
        rw [ite_eq_right (by omega)]
      simp only [h1, h2, ← Finset.mul_sum, Finset.sum_const_zero, add_zero]
      rw [Fin.sum_univ_eq_sum_range (fun j => if keep j then 0 else b.getD j 0) m]
      omega
    · have h1 : ∀ j : Fin m, (if (if keep j then 0 else 1) = i then 2 * b.getD j 0 else 0) =
          0 := by
        intro j
        cases keep j <;> simp <;> omega
      have h2 : ∀ j : Fin (k - 2), (if (j : ℕ) + 2 = i then a.sum else 0) =
          if i - 2 = (j : ℕ) then a.sum else 0 := by
        intro j
        by_cases hj : (j : ℕ) + 2 = i
        · rw [ite_eq_left hj, ite_eq_left (by omega)]
        · rw [ite_eq_right hj, ite_eq_right (by omega)]
      simp only [h1, h2, Finset.sum_const_zero, zero_add]
      rw [Fin.sum_univ_eq_sum_range (fun j => if i - 2 = j then a.sum else 0) (k - 2),
        Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]

private theorem hasFeasibleSplitWithin_iff_of_type_zero (d : Dataset) {k R C : ℕ} (hR : 1 ≤ R)
    (htype : ∀ x, d.type x = 0) (hcls : ∀ x, d.classes x = ∅) (hsim : ∀ x y, d.sim x y = 0)
    (s : Fin k → ℝ) (ε δ : ℝ) :
    d.HasFeasibleSplitWithin R C s ε δ 0 ↔
      ∃ π : Fin d.size → Fin k, ∀ i,
        (1 - ε) * s i * (∑ x, d.card x : ℕ) ≤
          (∑ x ∈ univ.filter (fun x => π x = i), d.card x : ℕ) := by
  have hall : univ.filter (fun x => d.type x = 0) = univ :=
    Finset.filter_true_of_mem fun x _ => htype x
  have htt : d.typeTotal 0 = ∑ x, d.card x := by
    unfold Dataset.typeTotal
    rw [hall]
  have hft : ∀ (π : Fin d.size → Fin k) i,
      d.foldTypeTotal π i 0 = ∑ x ∈ univ.filter (fun x => π x = i), d.card x := by
    intro π i
    unfold Dataset.foldTypeTotal
    rw [hall]
  have htt' : ∀ r, r ≠ 0 → d.typeTotal r = 0 := by
    intro r hr
    unfold Dataset.typeTotal
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [mem_filter, mem_univ, true_and, htype] at hx
    exact absurd hx.symm hr
  have hct : ∀ r c, d.classTotal r c = 0 := by
    intro r c
    unfold Dataset.classTotal
    refine Finset.sum_eq_zero fun x hx => ?_
    simp [hcls] at hx
  have hleak : ∀ π : Fin d.size → Fin k, d.leakage π = 0 := by
    intro π
    unfold Dataset.leakage
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [hsim]
  constructor
  · rintro ⟨π, ⟨hsz, -⟩, -⟩
    refine ⟨π, fun i => ?_⟩
    have := hsz i 0 (by omega)
    rwa [htt, hft] at this
  · rintro ⟨π, hπ⟩
    refine ⟨π, ⟨fun i r hr => ?_, fun i r _ c _ => ?_⟩, (hleak π).le⟩
    · rcases Nat.eq_zero_or_pos r with rfl | hr0
      · rw [htt, hft]
        exact hπ i
      · rw [htt' r hr0.ne']
        simp only [Nat.cast_zero, mul_zero]
        exact Nat.cast_nonneg _
    · rw [hct]
      simp only [Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _

private theorem length_partitionGadgetCards {k : ℕ} {a : List ℕ} (hS : a.sum ≠ 0) :
    (partitionGadgetCards k a).length = (a.filter (· ≠ 0)).length + (k - 2) := by
  simp [partitionGadgetCards, hS]

private theorem getD_partitionGadgetCards {k : ℕ} {a : List ℕ} (hS : a.sum ≠ 0) (j : ℕ)
    (hj : j < (a.filter (· ≠ 0)).length + (k - 2)) :
    (partitionGadgetCards k a).getD j 0 = if j < (a.filter (· ≠ 0)).length then
      2 * (a.filter (· ≠ 0)).getD j 0 else a.sum := by
  unfold partitionGadgetCards
  rw [ite_eq_right hS]
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h),
      List.getElem?_map, List.getD_eq_getElem?_getD]
    cases (a.filter (· ≠ 0))[j]? <;> rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using h)]
    simp only [List.length_map, List.getElem?_replicate]
    rw [ite_eq_left (by omega)]
    rfl

private theorem feasible_fromPartition_iff {k R C : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R) (a : List ℕ) :
    (fromPartition k a).Feasible k R C ↔
      MetaMathlibExt.Complexity.NPComplete.Partition.PartitionFeasible a := by
  have hsize : (fromPartition k a).toDataset.size = (partitionGadgetCards k a).length := by
    simp [DataSAILInstance.toDataset, fromPartition]
  have hcard : ∀ x : Fin (fromPartition k a).toDataset.size,
      (fromPartition k a).toDataset.card x = (partitionGadgetCards k a).getD x 0 := by
    intro x
    have hx : (x : ℕ) < (partitionGadgetCards k a).length := hsize ▸ x.isLt
    rw [List.getD_eq_getElem _ _ hx]
    simp [DataSAILInstance.toDataset, fromPartition]
  have htype : ∀ x, (fromPartition k a).toDataset.type x = 0 := by
    intro x
    simp [DataSAILInstance.toDataset, fromPartition]
  have hcls : ∀ x, (fromPartition k a).toDataset.classes x = ∅ := by
    intro x
    simp [DataSAILInstance.toDataset, fromPartition]
  have hsim : ∀ x y, (fromPartition k a).toDataset.sim x y = 0 := by
    intro x y
    simp only [DataSAILInstance.toDataset, fromPartition, List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
    split_ifs <;> by_cases hy : (y : ℕ) < (partitionGadgetCards k a).length <;>
      simp [hy, EncodedRat.val]
  have hfrac : (fromPartition k a).fractions k = fun _ => (k : ℝ)⁻¹ := by
    funext j
    simp [DataSAILInstance.fractions, fromPartition, EncodedRat.val, List.getD_eq_getElem?_getD,
      j.isLt]
  have hzero : EncodedRat.val (false, 0, 1) = 0 := by simp [EncodedRat.val]
  unfold DataSAILInstance.Feasible
  rw [hfrac]
  change (fromPartition k a).toDataset.HasFeasibleSplitWithin R C (fun _ => (k : ℝ)⁻¹)
      (EncodedRat.val (false, 0, 1)) (EncodedRat.val (false, 0, 1))
      (EncodedRat.val (false, 0, 1)) ↔ _
  rw [hzero, hasFeasibleSplitWithin_iff_of_type_zero _ hR htype hcls hsim]
  by_cases hS : a.sum = 0
  · have h0 : (fromPartition k a).toDataset.size = 0 := by
      rw [hsize]
      simp [partitionGadgetCards, hS]
    have hempty : ∀ s : Finset (Fin (fromPartition k a).toDataset.size), s = ∅ := fun s =>
      Finset.eq_empty_of_forall_notMem fun x _ => absurd x.isLt (by omega)
    constructor
    · intro _
      exact ⟨[], List.nil_sublist _, by simp [hS]⟩
    · intro _
      refine ⟨fun x => absurd x.isLt (by omega), fun i => ?_⟩
      rw [hempty univ]
      simp
  · have hn : (fromPartition k a).toDataset.size = (a.filter (· ≠ 0)).length + (k - 2) := by
      rw [hsize, length_partitionGadgetCards hS]
    have hw : ∀ x : Fin (fromPartition k a).toDataset.size,
        (fromPartition k a).toDataset.card x = if (x : ℕ) < (a.filter (· ≠ 0)).length then
          2 * (a.filter (· ≠ 0)).getD x 0 else a.sum := by
      intro x
      rw [hcard, getD_partitionGadgetCards hS]
      omega
    have htot := gadget_total hk a _ hn hw
    rw [← gadget_iff hk a _ hn hw, htot]
    refine exists_congr fun π => forall_congr' fun i => ?_
    rw [show (1 - 0) * (k : ℝ)⁻¹ * ((k * a.sum : ℕ) : ℝ) = (a.sum : ℝ) by
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [Nat.cast_mul, sub_zero, one_mul, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]]
    exact Nat.cast_le

private theorem wellFormed_fromPartition {k R C : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R) (a : List ℕ) :
    (fromPartition k a).WellFormed k R C := by
  have hpos : ∀ c ∈ partitionGadgetCards k a, 1 ≤ c := by
    intro c hc
    unfold partitionGadgetCards at hc
    split_ifs at hc with hS
    · simp at hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
        have := (List.mem_filter.mp hx).2
        simp only [ne_eq, decide_eq_true_eq] at this
        omega
      · rw [List.eq_of_mem_replicate hc]
        omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hfrac : (fromPartition k a).fractions k = fun _ => (k : ℝ)⁻¹ := by
    funext j
    simp [DataSAILInstance.fractions, fromPartition, EncodedRat.val, List.getD_eq_getElem?_getD,
      j.isLt]
  have hzero : EncodedRat.val (false, 0, 1) = 0 := by simp [EncodedRat.val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [fromPartition, List.mem_map] at he
    obtain ⟨c, hc, rfl⟩ := he
    exact ⟨by omega, hpos c hc, by simp⟩
  · change (List.replicate (partitionGadgetCards k a).length
      (List.replicate (partitionGadgetCards k a).length ((false, 0, 1) : EncodedRat))).length =
      ((partitionGadgetCards k a).map fun c => ((0 : ℕ), c, ([] : List ℕ))).length
    simp
  · intro row hrow
    simp only [fromPartition, List.mem_replicate] at hrow
    obtain ⟨-, rfl⟩ := hrow
    refine ⟨by rw [List.length_replicate]; exact (List.length_map _).symm, fun q hq => ?_⟩
    rw [List.eq_of_mem_replicate hq]
    exact Nat.one_pos
  · simp [fromPartition]
  · intro q hq
    simp only [fromPartition] at hq
    rw [List.eq_of_mem_replicate hq]
    change 0 < k
    omega
  · exact Nat.one_pos
  · exact Nat.one_pos
  · exact Nat.one_pos
  · rw [hfrac]
    simp only [fromPartition, hzero]
    refine ⟨fun _ => ⟨inv_pos.mpr hk0, inv_lt_one_of_one_lt₀ hk1⟩, ?_, le_refl _, zero_lt_one,
      le_refl _, zero_le_one⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hk0.ne']

/-- **Answer-preserving map from PARTITION to the (k, R, C)-DataSAIL problem.** Let $k \ge 2$
and $R \ge 1$ and $C$ be natural numbers and let $a$ be a list of natural numbers with sum $S$.
The encoded instance `fromPartition k a` has, when $S > 0$, one element of entity type $0$,
no class and cardinality $2 a_j$ for each nonzero entry $a_j$ of $a$ and $k - 2$ further such
elements of cardinality $S$, and no element when $S = 0$; all its similarities are $0$, its
split fractions are $1/k$, its tolerances are $\epsilon = \delta = 0$ and its leakage threshold
is $0$. Then the (k, R, C)-DataSAIL decision problem `dataSAILDec k R C` accepts the encoding of
`fromPartition k a` exactly when PARTITION (`partitionDec`) accepts the encoding of $a$, that
is, exactly when some sublist of $a$ has sum $S / 2$.

Source: the (k, R, C)-DataSAIL problem of R. Joeres, D. B. Blumenthal and O. V. Kalinina,
"Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025),
3337, Eqs. (2)–(6), and PARTITION, problem [SP12] of M. R. Garey and D. S. Johnson,
*Computers and Intractability* (1979). -/
theorem dataSAILDec_fromPartition {k R : ℕ} (C : ℕ) (hk : 2 ≤ k) (hR : 1 ≤ R) (a : List ℕ) :
    dataSAILDec k R C (BitstringEncoding.bitEncode (fromPartition k a)) =
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec
        (BitstringEncoding.bitEncode a) := by
  rw [Bool.eq_iff_iff, dataSAILDec_bitEncode,
    MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec_bitEncode,
    ← feasible_fromPartition_iff hk hR a]
  exact and_iff_right (wellFormed_fromPartition hk hR a)

end Decision

end Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting
