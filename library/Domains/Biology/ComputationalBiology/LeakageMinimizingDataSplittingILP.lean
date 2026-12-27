/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting
import MathlibExt.Combinatorics.Graph.WeightedCutEpigraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integer linear program for leakage-minimizing data splitting

Joeres, Blumenthal and Kalinina solve the (k, R, C)-DataSAIL problem of
`Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting` with an integer linear
program in binary variables: $\xi_{x,i}$ says that element $x$ lies in fold $i$, and
$\zeta_{xx'}$, for each pair $x < x'$, says that $x$ and $x'$ lie in different folds. Their
objective, Eq. (12), weights $\zeta_{xx'}$ by $\mathrm{sim}(x, x')$. In the form of the ATLAS
roadmap page *Integer linear program for cluster-level data splitting*, used here (see the
implementation notes), the program minimizes $\sum_{x < x'} w_{xx'} \zeta_{xx'}$ with
$w_{xx'} = \mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x')$ subject to
$\sum_i \xi_{x,i} = 1$ (Eq. (13)), the size and stratification constraints written in $\xi$
(Eqs. (14)–(15)) and $\zeta_{xx'} \ge \xi_{x,i} - \xi_{x',i}$ (Eq. (16)). On clusters of the
elements, the program runs on the clusters, with the page's per-class cluster cardinalities in
the stratification constraints, and its solutions are unpacked to the elements.

## Main declarations

* `ILPVariable`, `ILPConstraint`, `Dataset.SatisfiesILPConstraint`, `Dataset.IsILPFeasible`,
  `Dataset.ilpObjective`, `Dataset.IsILPOptimal`: the integer linear program;
* `card_ilpVariable`, `card_ilpConstraint`: it has $nk + \binom{n}{2}$ variables and
  $n + kR + kRC + \binom{n}{2} k$ constraints for $n$ elements;
* `Dataset.isILPFeasible_iff`: its feasible points are the points $\xi_{x,i} = [\pi(x) = i]$ of
  the feasible splits $\pi$, with binary $\zeta$ equal to $1$ on every pair that $\pi$ separates;
* `Dataset.isILPOptimal_iff`, `Dataset.isILPOptimal_ilpPoint_iff`: for similarities that are
  nonnegative on pairs $x < x'$, its optimal points are the points $\xi_{x,i} = [\pi(x) = i]$ of
  the optimal splits $\pi$, with binary $\zeta$ equal to $1$ on every pair that $\pi$ separates
  and equal to the separation indicator on every pair of positive weight, and its optimal value
  is the least leakage;
* `Dataset.SatisfiesClusterILPConstraint`, `Dataset.IsClusterILPFeasible`,
  `Dataset.IsClusterILPOptimal`: the same program on $K$ clusters of the elements, with the
  cluster cardinalities in the size constraints and the per-class cluster cardinalities on both
  sides of the stratification constraints;
* `Dataset.isClusterILPFeasible_iff`, `Dataset.isClusterILPFeasible_ilpPoint_iff`,
  `Dataset.exists_unpack_of_isClusterILPFeasible`: for clusters inside one entity type, the
  feasible points of the program on clusters are the points
  $\xi_{A,i} = [\pi_{\mathcal C}(A) = i]$ of the splits $\pi_{\mathcal C}$ of the clusters whose
  unpacked splits of the elements are feasible, with binary $\zeta$ equal to $1$ on every pair
  of clusters that $\pi_{\mathcal C}$ separates, and the unpacked split assigns each measured pair
  of elements to the common fold of its two elements or discards it (`measuredPairFold`,
  `measuredPairFold_spec`);
* `Dataset.isClusterILPOptimal_iff`, `Dataset.isClusterILPOptimal_averageLinkage_iff`: for
  clusters inside one entity type and cluster similarities that are nonnegative on pairs of
  clusters $A < A'$, the optimal points of the program on clusters are the points
  $\xi_{A,i} = [\pi_{\mathcal C}(A) = i]$ of the splits $\pi_{\mathcal C}$ of the clusters of least
  cluster leakage among those with feasible unpacking, with binary $\zeta$ equal to $1$ on every
  pair that $\pi_{\mathcal C}$ separates and equal to the separation indicator on every pair of
  positive weight; for the $\kappa$-weighted average linkage of a symmetric similarity that is
  nonnegative on pairs of elements $x < x'$, these splits are those whose unpacked splits have
  least leakage among the feasible unpacked splits;
* `Dataset.isFeasibleSplit_comp_iff`, `Dataset.leakage_comp_eq`,
  `Dataset.leakage_comp_le_and_ge`: for clusters inside one entity type, the unpacked split is
  feasible exactly when the split of the clusters satisfies the size constraints with the
  cluster cardinalities and the stratification constraints with the per-class cluster
  cardinalities; for a symmetric similarity, the leakage of the unpacked split is the cluster
  leakage of the dataset of clusters (`Dataset.clusterDataset`) for the $\kappa$-weighted
  average linkage, and is bounded by it for cluster similarities above or below the members'
  similarities.

## Implementation notes

The source's objective, Eq. (12), weights $\zeta_{xx'}$ by $\mathrm{sim}(x, x')$ alone; the
weight $\mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x')$ used here is the one for which the
objective at the point of a split is its leakage, Eq. (2), and the two agree when every
cardinality is $1$. Each unordered pair of elements is read as the pair $x < x'$ in the order of
`Fin n`, as in the leakage; Eq. (16) is imposed once for each unordered pair and fold.
Entity types, classes and folds are numbered from $0$. The program on clusters is
`Dataset.IsClusterILPFeasible`, whose stratification constraints use the per-class cluster
cardinalities (`Dataset.clusterClassCard`); the dataset of clusters (`Dataset.clusterDataset`)
carries one class set per cluster, the union of its members' class sets, which does not carry
the cardinalities of the classes, and the test module gives an instance where the stratification
constraints of that dataset hold for a split of the clusters whose unpacked split is not
feasible. The proofs use the one-hot rows and edge epigraphs of
`MathlibExt.Combinatorics.Graph.WeightedCutEpigraph`.

## References

* [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information leakage
  with DataSAIL* (Results, section "The (k, R, C)-DataSAIL problem", the two paragraphs after
  Theorem 1)][joeres2025datasail]
* [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information leakage
  with DataSAIL* (Methods, section "An integer linear programming formulation of the
  (r, R, C)-DataSAIL problem", Eqs. (12)–(19))][joeres2025datasail]
* [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information leakage
  with DataSAIL* (Methods, section "Implementation details")][joeres2025datasail]
* The ATLAS roadmap page *Integer linear program for cluster-level data splitting*, for the
  weight $\mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x')$ of the objective and the treatment of
  pairs of weight $0$, the per-class cluster cardinalities and the program on clusters, the
  $\kappa$-weighted average linkage with the identity and the bounds for the leakage of an
  unpacked split, and the rule for measured pairs.
-/

public section

namespace Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting

open Finset

/-- **Variables of the DataSAIL integer linear program.** For $n$ elements and $k$ folds, the
variables are indexed by the pairs $(x, i)$ of an element and a fold, for the variable
$\xi_{x,i}$, and by the pairs $(x, x')$ of elements with $x < x'$, for the variable
$\zeta_{xx'}$.

Source: [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information
leakage with DataSAIL* (Methods, section "An integer linear programming formulation of the
(r, R, C)-DataSAIL problem")][joeres2025datasail]. -/
abbrev ILPVariable (n k : ℕ) : Type :=
  (Fin n × Fin k) ⊕ {p : Fin n × Fin n // p.1 < p.2}

/-- **Constraints of the DataSAIL integer linear program.** For $n$ elements, $k$ folds, $R$
entity types and $C$ classes, the linear constraints are indexed by the elements $x$ (Eq. (13)),
the pairs $(i, r)$ of a fold $i < k$ and an entity type $r < R$ (Eq. (14)), the triples
$(i, r, c)$ of a fold $i < k$, an entity type $r < R$ and a class $c < C$ (Eq. (15)), and the
pairs of a pair $(x, x')$ of elements with $x < x'$ and a fold $i < k$ (Eq. (16)).

Source: [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information
leakage with DataSAIL* (Methods, Eqs. (13)–(16))][joeres2025datasail]. -/
abbrev ILPConstraint (n k R C : ℕ) : Type :=
  Fin n ⊕ (Fin k × Fin R) ⊕ (Fin k × Fin R × Fin C) ⊕ ({p : Fin n × Fin n // p.1 < p.2} × Fin k)

/-- **The point of a split.** For a split $\pi$ of $n$ elements into $k$ folds, the point of
the DataSAIL integer linear program with $\xi_{x,i} = [\pi(x) = i]$ for every element $x$ and
fold $i$, and $\zeta_{xx'} = [\pi(x) \ne \pi(x')]$ for every pair of elements $x < x'$, where
$[\cdot]$ is the Iverson bracket.

Source: [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information
leakage with DataSAIL* (Methods, the encoding of a split by $\xi$ and
Eq. (19))][joeres2025datasail]. -/
def ilpPoint {n k : ℕ} (π : Fin n → Fin k) : ILPVariable n k → ℝ
  | .inl (x, i) => if π x = i then 1 else 0
  | .inr p => if π p.1.1 = π p.1.2 then 0 else 1

-- The coordinates `ξ` of the point of a split.
@[simp] theorem ilpPoint_inl {n k : ℕ} (π : Fin n → Fin k) (x : Fin n) (i : Fin k) :
    ilpPoint π (.inl (x, i)) = if π x = i then 1 else 0 := by
  simp only [ilpPoint]

-- The coordinates `ζ` of the point of a split.
@[simp] theorem ilpPoint_inr {n k : ℕ} (π : Fin n → Fin k)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    ilpPoint π (.inr p) = if π p.1.1 = π p.1.2 then 0 else 1 := by
  simp only [ilpPoint]

namespace Dataset

variable (d : Dataset) {k : ℕ}

/-- **Linear constraints of the DataSAIL integer linear program.** Let $d$ be a dataset with
elements $x$, entity types $t(x)$, cardinalities $\kappa(x)$ and class sets $\sigma(x)$, and let
$k$ be a number of folds, $R$ a number of entity types, $C$ a number of classes,
$s_0, \dots, s_{k-1}$ split fractions and $\epsilon, \delta$ tolerances. A point $v$, with
coordinates $\xi_{x,i}$ and $\zeta_{xx'}$, satisfies the constraint of index

* $x$ when $\sum_i \xi_{x,i} = 1$ (Eq. (13));
* $(i, r)$, for a fold $i$ and an entity type $r < R$, when
  $\sum_{x :\, t(x) = r} \kappa(x)\, \xi_{x,i} \ge (1 - \epsilon)\, s_i\, n_r$, where $n_r$ is the
  total cardinality of the elements of type $r$ (Eq. (14));
* $(i, r, c)$, for a fold $i$, an entity type $r < R$ and a class $c < C$, when
  $\sum_{x :\, t(x) = r,\ c \in \sigma(x)} \kappa(x)\, \xi_{x,i} \ge (1 - \delta)\, s_i\, n_r^c$,
  where $n_r^c$ is the total cardinality of the elements of type $r$ in class $c$ (Eq. (15));
* $((x, x'), i)$, for elements $x < x'$ and a fold $i$, when
  $\zeta_{xx'} \ge \xi_{x,i} - \xi_{x',i}$ (Eq. (16)).

Source: [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information
leakage with DataSAIL* (Methods, Eqs. (13)–(16))][joeres2025datasail]. -/
def SatisfiesILPConstraint (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (v : ILPVariable d.size k → ℝ) :
    ILPConstraint d.size k R C → Prop
  | .inl x => ∑ i, v (.inl (x, i)) = 1
  | .inr (.inl (i, r)) =>
      (1 - ε) * s i * d.typeTotal r ≤
        ∑ x ∈ univ.filter (fun x => d.type x = r), (d.card x : ℝ) * v (.inl (x, i))
  | .inr (.inr (.inl (i, r, c))) =>
      (1 - δ) * s i * d.classTotal r c ≤
        ∑ x ∈ univ.filter (fun x => d.type x = r ∧ (c : ℕ) ∈ d.classes x),
          (d.card x : ℝ) * v (.inl (x, i))
  | .inr (.inr (.inr (p, i))) => v (.inl (p.1.1, i)) - v (.inl (p.1.2, i)) ≤ v (.inr p)

-- The four kinds of constraints of `SatisfiesILPConstraint`.
@[simp] theorem satisfiesILPConstraint_inl (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ)
    (v : ILPVariable d.size k → ℝ) (x : Fin d.size) :
    d.SatisfiesILPConstraint R C s ε δ v (.inl x) ↔ ∑ i, v (.inl (x, i)) = 1 := by
  simp only [SatisfiesILPConstraint]

@[simp] theorem satisfiesILPConstraint_size (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ)
    (v : ILPVariable d.size k → ℝ) (i : Fin k) (r : Fin R) :
    d.SatisfiesILPConstraint R C s ε δ v (.inr (.inl (i, r))) ↔
      (1 - ε) * s i * d.typeTotal r ≤
        ∑ x ∈ univ.filter (fun x => d.type x = r), (d.card x : ℝ) * v (.inl (x, i)) := by
  simp only [SatisfiesILPConstraint]

@[simp] theorem satisfiesILPConstraint_strat (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ)
    (v : ILPVariable d.size k → ℝ) (i : Fin k) (r : Fin R) (c : Fin C) :
    d.SatisfiesILPConstraint R C s ε δ v (.inr (.inr (.inl (i, r, c)))) ↔
      (1 - δ) * s i * d.classTotal r c ≤
        ∑ x ∈ univ.filter (fun x => d.type x = r ∧ (c : ℕ) ∈ d.classes x),
          (d.card x : ℝ) * v (.inl (x, i)) := by
  simp only [SatisfiesILPConstraint]

@[simp] theorem satisfiesILPConstraint_pair (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ)
    (v : ILPVariable d.size k → ℝ) (p : {p : Fin d.size × Fin d.size // p.1 < p.2}) (i : Fin k) :
    d.SatisfiesILPConstraint R C s ε δ v (.inr (.inr (.inr (p, i)))) ↔
      v (.inl (p.1.1, i)) - v (.inl (p.1.2, i)) ≤ v (.inr p) := by
  simp only [SatisfiesILPConstraint]

/-- **Feasible points of the DataSAIL integer linear program.** For a dataset with entity types
$t(x)$, cardinalities $\kappa(x)$ and class sets $\sigma(x)$, $k$ folds, $R$ entity types, $C$
classes, split fractions $s$ and tolerances $\epsilon$ and $\delta$, a point $v$, with
coordinates $\xi_{x,i}$ for the elements $x$ and folds $i$ and $\zeta_{xx'}$ for the pairs of
elements $x < x'$, is feasible when every coordinate is $0$ or $1$ (Eqs. (17)–(18)) and it
satisfies every linear constraint of Eqs. (13)–(16) (`SatisfiesILPConstraint`):
$\sum_i \xi_{x,i} = 1$ for every element $x$; the size constraints
$\sum_{x :\, t(x) = r} \kappa(x)\, \xi_{x,i} \ge (1 - \epsilon)\, s_i\, n_r$ for every fold $i$
and entity type $r < R$, where $n_r$ is the total cardinality of the elements of type $r$; the
stratification constraints
$\sum_{x :\, t(x) = r,\ c \in \sigma(x)} \kappa(x)\, \xi_{x,i} \ge (1 - \delta)\, s_i\, n_r^c$
for every fold $i$, entity type $r < R$ and class $c < C$, where $n_r^c$ is the total
cardinality of the elements of type $r$ in class $c$; and
$\zeta_{xx'} \ge \xi_{x,i} - \xi_{x',i}$ for every pair $x < x'$ and fold $i$.

Source: [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information
leakage with DataSAIL* (Methods, Eqs. (13)–(18))][joeres2025datasail]. -/
def IsILPFeasible (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (v : ILPVariable d.size k → ℝ) : Prop :=
  (∀ j, d.SatisfiesILPConstraint R C s ε δ v j) ∧ ∀ u, v u = 0 ∨ v u = 1

/-- **Objective of the DataSAIL integer linear program.** For a dataset with similarity
$\mathrm{sim}$ and cardinalities $\kappa$, and a point $v$ with coordinates $\zeta_{xx'}$ for the
pairs of elements $x < x'$, the value
$\sum_{x < x'} \mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x')\, \zeta_{xx'}$.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, whose
program has this weight $\mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x')$, for the objective of
[R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information leakage
with DataSAIL* (Methods, Eq. (12))][joeres2025datasail], which is written there with the weight
$\mathrm{sim}(x, x')$. -/
def ilpObjective (v : ILPVariable d.size k → ℝ) : ℝ :=
  ∑ p : {p : Fin d.size × Fin d.size // p.1 < p.2},
    d.sim p.1.1 p.1.2 * d.card p.1.1 * d.card p.1.2 * v (.inr p)

/-- **Optimal points of the DataSAIL integer linear program.** For a dataset with similarity
$\mathrm{sim}$ and cardinalities $\kappa$, $k$ folds, $R$ entity types, $C$ classes, split
fractions $s$ and tolerances $\epsilon$ and $\delta$, a point
$v$, with coordinates $\zeta_{xx'}$ for the pairs of elements $x < x'$, is optimal when it is
feasible (`IsILPFeasible`) and its objective
$\sum_{x < x'} \mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x')\, \zeta_{xx'}$ (`ilpObjective`) is
at most that of every feasible point.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, whose
program has the weight $\mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x')$, for the program of
[R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information leakage
with DataSAIL* (Methods, Eqs. (12)–(18))][joeres2025datasail], whose objective is written there
with the weight $\mathrm{sim}(x, x')$. -/
def IsILPOptimal (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (v : ILPVariable d.size k → ℝ) : Prop :=
  d.IsILPFeasible R C s ε δ v ∧
    ∀ v', d.IsILPFeasible R C s ε δ v' → d.ilpObjective v ≤ d.ilpObjective v'

-- The defining sum of `ilpObjective`.
theorem ilpObjective_def (v : ILPVariable d.size k → ℝ) :
    d.ilpObjective v = ∑ p : {p : Fin d.size × Fin d.size // p.1 < p.2},
      d.sim p.1.1 p.1.2 * d.card p.1.1 * d.card p.1.2 * v (.inr p) := by
  rw [ilpObjective]

-- `IsILPOptimal` unfolded.
theorem isILPOptimal_def (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (v : ILPVariable d.size k → ℝ) :
    d.IsILPOptimal R C s ε δ v ↔ d.IsILPFeasible R C s ε δ v ∧
      ∀ v', d.IsILPFeasible R C s ε δ v' → d.ilpObjective v ≤ d.ilpObjective v' := by
  rw [IsILPOptimal]

end Dataset

/-! ### Size of the program -/

/-- **Number of variables of the DataSAIL integer linear program.** For $n$ elements and $k$
folds, the program has $nk + \binom{n}{2}$ variables, at most $nk + n^2$.

Source: [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information
leakage with DataSAIL* (Results, the paragraph after Theorem 1)][joeres2025datasail]; the exact
count is derived here. -/
theorem card_ilpVariable (n k : ℕ) :
    Fintype.card (ILPVariable n k) = n * k + n.choose 2 ∧
      Fintype.card (ILPVariable n k) ≤ n * k + n ^ 2 := by
  have h : Fintype.card (ILPVariable n k) = n * k + n.choose 2 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  refine ⟨h, ?_⟩
  rw [h]
  have := Nat.choose_le_pow n 2
  omega

/-- **Number of constraints of the DataSAIL integer linear program.** For $n$ elements, $k$
folds, $R$ entity types and $C$ classes, the program has $n + kR + kRC + \binom{n}{2} k$
linear constraints (Eqs. (13)–(16)); for $k \ge 1$ and $C \ge 1$ this is at most
$2\,(kRC + n^2 k)$.

Source: [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information
leakage with DataSAIL* (Results, the paragraph after Theorem 1)][joeres2025datasail]; the exact
count is derived here. -/
theorem card_ilpConstraint (n k R C : ℕ) :
    Fintype.card (ILPConstraint n k R C) = n + k * R + k * R * C + n.choose 2 * k ∧
      (1 ≤ k → 1 ≤ C → Fintype.card (ILPConstraint n k R C) ≤ 2 * (k * R * C + n ^ 2 * k)) := by
  have h : Fintype.card (ILPConstraint n k R C) = n + k * R + k * R * C + n.choose 2 * k := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype,
      Fintype.card_product_filter_lt]
    ring
  refine ⟨h, fun hk hC => ?_⟩
  rw [h]
  have h1 : n.choose 2 * k ≤ n ^ 2 * k := Nat.mul_le_mul_right k (Nat.choose_le_pow n 2)
  have h2 : k * R ≤ k * R * C := Nat.le_mul_of_pos_right _ hC
  have h3 : n ≤ n ^ 2 * k := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · calc n ≤ n ^ 2 := by nlinarith
        _ ≤ n ^ 2 * k := Nat.le_mul_of_pos_right _ hk
  omega

/-! ### Feasible and optimal points -/

private theorem sum_mul_ite_eq {m k : ℕ} (S : Finset (Fin m)) (a : Fin m → ℕ)
    (π : Fin m → Fin k) (i : Fin k) :
    ∑ x ∈ S, (a x : ℝ) * (if π x = i then 1 else 0) =
      ((∑ x ∈ S.filter (fun x => π x = i), a x : ℕ) : ℝ) := by
  rw [Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

private theorem feasible_iff_core {m k : ℕ} (P : (Fin m → Fin k) → Prop)
    (Q : (Fin m → Fin k → ℝ) → Prop)
    (hQ : ∀ π : Fin m → Fin k, Q (fun x i => if π x = i then 1 else 0) ↔ P π)
    (v : ILPVariable m k → ℝ) :
    ((∀ x, ∑ i, v (.inl (x, i)) = 1) ∧ Q (fun x i => v (.inl (x, i))) ∧
        (∀ (p : {p : Fin m × Fin m // p.1 < p.2}) (i : Fin k),
          v (.inl (p.1.1, i)) - v (.inl (p.1.2, i)) ≤ v (.inr p)) ∧
        ∀ u, v u = 0 ∨ v u = 1) ↔
      ∃ π : Fin m → Fin k, P π ∧ (∀ x i, v (.inl (x, i)) = if π x = i then 1 else 0) ∧
        ∀ p, (v (.inr p) = 0 ∨ v (.inr p) = 1) ∧ (π p.1.1 ≠ π p.1.2 → v (.inr p) = 1) := by
  constructor
  · rintro ⟨hsum, hQv, hz, hb⟩
    obtain ⟨π, hπ⟩ := (WeightedMultiwayCut.oneHot_iff (fun x i => v (.inl (x, i)))).mp
      ⟨fun x i => hb _, hsum⟩
    have hξ : ∀ x i, v (.inl (x, i)) = if π x = i then 1 else 0 := fun x i => by
      rw [show v (.inl (x, i)) = WeightedMultiwayCut.row π x i from congrFun (congrFun hπ x) i]
      simp only [WeightedMultiwayCut.row, eq_comm]
    have hrows : (fun x i => v (.inl (x, i))) = fun x i => if π x = i then (1 : ℝ) else 0 :=
      funext fun x => funext fun i => hξ x i
    refine ⟨π, (hQ π).mp (hrows ▸ hQv), hξ, fun p => ⟨hb _, fun hne => ?_⟩⟩
    have hepi : WeightedMultiwayCut.Epigraph (fun q : {p : Fin m × Fin m // p.1 < p.2} => q.1.1)
        (fun q => q.1.2) (WeightedMultiwayCut.row π) (fun q => v (.inr q)) := by
      rw [← hπ]
      exact hz
    have h := (WeightedMultiwayCut.epigraph_row_iff _ _ π _).mp hepi p
    rcases hb (.inr p) with h' | h'
    · norm_num [WeightedMultiwayCut.separation, hne, h'] at h
    · exact h'
  · rintro ⟨π, hP, hξ, hζ⟩
    have hrows : (fun x i => v (.inl (x, i))) = fun x i => if π x = i then (1 : ℝ) else 0 :=
      funext fun x => funext fun i => hξ x i
    refine ⟨fun x => ?_, ?_, fun p i => ?_, fun u => ?_⟩
    · simp [hξ]
    · rw [hrows]
      exact (hQ π).mpr hP
    · rw [hξ, hξ]
      by_cases h : π p.1.1 = π p.1.2
      · rw [h, sub_self]
        rcases (hζ p).1 with h' | h' <;> simp [h']
      · rw [(hζ p).2 h]
        split_ifs <;> norm_num
    · rcases u with ⟨x, i⟩ | p
      · rw [hξ]
        split_ifs <;> simp
      · exact (hζ p).1

private theorem optimal_iff_core {m k : ℕ} (F : (ILPVariable m k → ℝ) → Prop)
    (P : (Fin m → Fin k) → Prop)
    (hF : ∀ v, F v ↔ ∃ π : Fin m → Fin k, P π ∧
      (∀ x i, v (.inl (x, i)) = if π x = i then 1 else 0) ∧
      ∀ p, (v (.inr p) = 0 ∨ v (.inr p) = 1) ∧ (π p.1.1 ≠ π p.1.2 → v (.inr p) = 1))
    (w : {p : Fin m × Fin m // p.1 < p.2} → ℝ) (hw : ∀ p, 0 ≤ w p)
    (L : (Fin m → Fin k) → ℝ)
    (hL : ∀ π, L π = ∑ p, w p * (if π p.1.1 = π p.1.2 then 0 else 1))
    (v : ILPVariable m k → ℝ) :
    (F v ∧ ∀ v', F v' → ∑ p, w p * v (.inr p) ≤ ∑ p, w p * v' (.inr p)) ↔
      ∃ π : Fin m → Fin k, (P π ∧ ∀ π', P π' → L π ≤ L π') ∧
        (∀ x i, v (.inl (x, i)) = if π x = i then 1 else 0) ∧
        (∀ p, (v (.inr p) = 0 ∨ v (.inr p) = 1) ∧ (π p.1.1 ≠ π p.1.2 → v (.inr p) = 1) ∧
          (0 < w p → v (.inr p) = if π p.1.1 = π p.1.2 then 0 else 1)) ∧
        ∑ p, w p * v (.inr p) = L π := by
  have hepi : ∀ (π : Fin m → Fin k) (u : ILPVariable m k → ℝ),
      (∀ p, (u (.inr p) = 0 ∨ u (.inr p) = 1) ∧ (π p.1.1 ≠ π p.1.2 → u (.inr p) = 1)) →
      WeightedMultiwayCut.Epigraph (fun q : {p : Fin m × Fin m // p.1 < p.2} => q.1.1)
        (fun q => q.1.2) (WeightedMultiwayCut.row π) (fun q => u (.inr q)) := by
    intro π u hζ
    refine (WeightedMultiwayCut.epigraph_row_iff _ _ π _).mpr fun p => ?_
    show WeightedMultiwayCut.separation (π p.1.1) (π p.1.2) ≤ u (.inr p)
    unfold WeightedMultiwayCut.separation
    split_ifs with h
    · rcases (hζ p).1 with h' | h' <;> simp [h']
    · rw [(hζ p).2 h]
  have hcost : ∀ (π : Fin m → Fin k) (u : ILPVariable m k → ℝ),
      (∀ p, (u (.inr p) = 0 ∨ u (.inr p) = 1) ∧ (π p.1.1 ≠ π p.1.2 → u (.inr p) = 1)) →
      L π ≤ ∑ p, w p * u (.inr p) := fun π u hζ => by
    rw [hL]
    exact WeightedMultiwayCut.cost_le _ _ hw π (hepi π u hζ)
  have hpoint : ∀ π, P π → F (ilpPoint π) := fun π hP =>
    (hF _).mpr ⟨π, hP, fun x i => rfl, fun p => ⟨by rw [ilpPoint_inr]; split_ifs <;> simp,
      fun h => by simp [h]⟩⟩
  have hval : ∀ π, ∑ p, w p * ilpPoint π (.inr p) = L π := fun π => by
    rw [hL]
    rfl
  constructor
  · rintro ⟨hv, hopt⟩
    obtain ⟨π, hP, hξ, hζ⟩ := (hF v).mp hv
    have hle : L π ≤ ∑ p, w p * v (.inr p) := hcost π v hζ
    have hge : ∀ π', P π' → ∑ p, w p * v (.inr p) ≤ L π' := fun π' hP' =>
      (hopt _ (hpoint π' hP')).trans_eq (hval π')
    have heq : ∑ p, w p * v (.inr p) = L π := le_antisymm (hge π hP) hle
    refine ⟨π, ⟨hP, fun π' hP' => hle.trans (hge π' hP')⟩, hξ,
      fun p => ⟨(hζ p).1, (hζ p).2, fun hp => ?_⟩, heq⟩
    have htight := WeightedMultiwayCut.tight_of_minimizes _ _ hw π (hepi π v hζ)
      (fun y hy => by
        refine heq.le.trans ?_
        rw [hL]
        exact WeightedMultiwayCut.cost_le _ _ hw π hy) p hp
    simpa [WeightedMultiwayCut.separation] using htight
  · rintro ⟨π, ⟨hP, hmin⟩, hξ, hζ, heq⟩
    refine ⟨(hF v).mpr ⟨π, hP, hξ, fun p => ⟨(hζ p).1, (hζ p).2.1⟩⟩, fun v' hv' => ?_⟩
    obtain ⟨π', hP', -, hζ'⟩ := (hF v').mp hv'
    rw [heq]
    exact (hmin π' hP').trans (hcost π' v' hζ')

namespace Dataset

variable (d : Dataset) {k : ℕ}

-- `IsILPFeasible` spelled out constraint by constraint.
theorem isILPFeasible_iff_forall (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ)
    (v : ILPVariable d.size k → ℝ) :
    d.IsILPFeasible R C s ε δ v ↔
      (∀ x, ∑ i, v (.inl (x, i)) = 1) ∧
        ((∀ (i : Fin k) (r : Fin R), (1 - ε) * s i * d.typeTotal r ≤
            ∑ x ∈ univ.filter (fun x => d.type x = r), (d.card x : ℝ) * v (.inl (x, i))) ∧
          ∀ (i : Fin k) (r : Fin R) (c : Fin C), (1 - δ) * s i * d.classTotal r c ≤
            ∑ x ∈ univ.filter (fun x => d.type x = r ∧ (c : ℕ) ∈ d.classes x),
              (d.card x : ℝ) * v (.inl (x, i))) ∧
        (∀ (p : {p : Fin d.size × Fin d.size // p.1 < p.2}) (i : Fin k),
          v (.inl (p.1.1, i)) - v (.inl (p.1.2, i)) ≤ v (.inr p)) ∧
        ∀ u, v u = 0 ∨ v u = 1 := by
  constructor
  · rintro ⟨hc, hb⟩
    exact ⟨fun x => hc (.inl x), ⟨fun i r => hc (.inr (.inl (i, r))),
      fun i r c => hc (.inr (.inr (.inl (i, r, c))))⟩,
      fun p i => hc (.inr (.inr (.inr (p, i)))), hb⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4, hb⟩
    refine ⟨fun j => ?_, hb⟩
    rcases j with x | ⟨i, r⟩ | ⟨i, r, c⟩ | ⟨p, i⟩
    · exact h1 x
    · exact h2 i r
    · exact h3 i r c
    · exact h4 p i

private theorem isFeasibleSplit_iff_rows (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ)
    (π : Fin d.size → Fin k) :
    ((∀ (i : Fin k) (r : Fin R), (1 - ε) * s i * d.typeTotal r ≤
        ∑ x ∈ univ.filter (fun x => d.type x = r), (d.card x : ℝ) * (if π x = i then 1 else 0)) ∧
      ∀ (i : Fin k) (r : Fin R) (c : Fin C), (1 - δ) * s i * d.classTotal r c ≤
        ∑ x ∈ univ.filter (fun x => d.type x = r ∧ (c : ℕ) ∈ d.classes x),
          (d.card x : ℝ) * (if π x = i then 1 else 0)) ↔ d.IsFeasibleSplit R C s ε δ π := by
  simp only [sum_mul_ite_eq]
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨fun i r hr => hs i ⟨r, hr⟩, fun i r hr c hc => ht i ⟨r, hr⟩ ⟨c, hc⟩⟩
  · rintro ⟨hs, ht⟩
    exact ⟨fun i r => hs i r r.isLt, fun i r c => ht i r r.isLt c c.isLt⟩

/-- **Feasible points of the DataSAIL integer linear program are the points of feasible
splits.** For a dataset, $k$ folds, $R$ entity types, $C$ classes, split fractions $s$ and
tolerances $\epsilon$ and $\delta$, a point $v$, with coordinates $\xi_{x,i}$ and
$\zeta_{xx'}$, is feasible for the program of Eqs. (13)–(18) if and only if there is a split
$\pi$ into $k$ folds that satisfies the size and stratification constraints, with
$\xi_{x,i} = [\pi(x) = i]$ for every element $x$ and fold $i$, and with $\zeta_{xx'} \in \{0, 1\}$
and $\zeta_{xx'} = 1$ whenever $\pi(x) \ne \pi(x')$, for every pair of elements $x < x'$.

Source: [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information
leakage with DataSAIL* (Methods, the discussion after Eq. (18))][joeres2025datasail], which
states that Eq. (13) makes $\xi$ encode a split and that Eqs. (14)–(15) are the constraints of
Eqs. (3)–(4) for it; the description of $\zeta$ is derived here. -/
theorem isILPFeasible_iff (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (v : ILPVariable d.size k → ℝ) :
    d.IsILPFeasible R C s ε δ v ↔
      ∃ π : Fin d.size → Fin k, d.IsFeasibleSplit R C s ε δ π ∧
        (∀ x i, v (.inl (x, i)) = if π x = i then 1 else 0) ∧
        ∀ p, (v (.inr p) = 0 ∨ v (.inr p) = 1) ∧ (π p.1.1 ≠ π p.1.2 → v (.inr p) = 1) :=
  (d.isILPFeasible_iff_forall R C s ε δ v).trans
    (feasible_iff_core (d.IsFeasibleSplit R C s ε δ)
      (fun X => (∀ (i : Fin k) (r : Fin R), (1 - ε) * s i * d.typeTotal r ≤
          ∑ x ∈ univ.filter (fun x => d.type x = r), (d.card x : ℝ) * X x i) ∧
        ∀ (i : Fin k) (r : Fin R) (c : Fin C), (1 - δ) * s i * d.classTotal r c ≤
          ∑ x ∈ univ.filter (fun x => d.type x = r ∧ (c : ℕ) ∈ d.classes x),
            (d.card x : ℝ) * X x i)
      (d.isFeasibleSplit_iff_rows R C s ε δ) v)

private theorem leakage_eq_sum (π : Fin d.size → Fin k) :
    d.leakage π = ∑ p : {p : Fin d.size × Fin d.size // p.1 < p.2},
      d.sim p.1.1 p.1.2 * d.card p.1.1 * d.card p.1.2 * (if π p.1.1 = π p.1.2 then 0 else 1) := by
  unfold leakage
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

/-- **The objective at the point of a split is its leakage** (Eq. (19)). For a dataset with
similarity $\mathrm{sim}$ and cardinalities $\kappa$ and a split $\pi$ into $k$ folds, the
objective $\sum_{x < x'} \mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x')\, \zeta_{xx'}$ at the point
with $\xi_{x,i} = [\pi(x) = i]$ and $\zeta_{xx'} = [\pi(x) \ne \pi(x')]$ (`ilpPoint`) is the
leakage $L(\pi)$.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, which
states that the objective with the weight $\mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x')$ equals
the leakage, and [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid
information leakage with DataSAIL* (Methods, Eq. (19) and the sentence after
it)][joeres2025datasail], whose objective, Eq. (12), is written with the weight
$\mathrm{sim}(x, x')$ and agrees with this one when every cardinality is $1$. -/
theorem ilpObjective_ilpPoint (π : Fin d.size → Fin k) :
    d.ilpObjective (ilpPoint π) = d.leakage π := by
  rw [leakage_eq_sum]
  rfl

/-- **The DataSAIL integer linear program is equivalent to the (k, R, C)-DataSAIL problem for
nonnegative similarities.** Let $d$ be a dataset, with elements numbered $0, \dots, n - 1$,
similarity $\mathrm{sim}$ and cardinalities $\kappa$, such that $\mathrm{sim}(x, x') \ge 0$ for all
elements $x < x'$, and fix $k$ folds, $R$ entity types, $C$ classes, split fractions $s$ and
tolerances $\epsilon$ and $\delta$. A point $v$, with coordinates $\xi_{x,i}$ and $\zeta_{xx'}$,
is an optimal point of the program of Eqs. (12)–(18), with objective
$\sum_{x < x'} w_{xx'}\, \zeta_{xx'}$ for $w_{xx'} = \mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x')$,
if and only if there is an optimal split $\pi$ of the (k, R, C)-DataSAIL problem with
$\xi_{x,i} = [\pi(x) = i]$ for every element $x$ and fold $i$, such that for every pair $x < x'$
the value $\zeta_{xx'}$ is $0$ or $1$, equals $1$ when $\pi(x) \ne \pi(x')$, and equals
$[\pi(x) \ne \pi(x')]$ when $w_{xx'} > 0$, and such that the objective at $v$ is the leakage
$L(\pi)$.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, which
states this equivalence for nonnegative similarities and the weight $w_{xx'}$, with
$\zeta_{xx'} = [\pi(x) \ne \pi(x')]$ at an optimum on every pair with $w_{xx'} > 0$, and
[R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information leakage
with DataSAIL* (Methods, Eq. (19) and the argument after it)][joeres2025datasail], which states
that the program is equivalent to the (k, R, C)-DataSAIL problem, with the objective of Eq. (12)
written with the weight $\mathrm{sim}(x, x')$. -/
theorem isILPOptimal_iff (hsim : ∀ x x', x < x' → 0 ≤ d.sim x x') (R C : ℕ) (s : Fin k → ℝ)
    (ε δ : ℝ) (v : ILPVariable d.size k → ℝ) :
    d.IsILPOptimal R C s ε δ v ↔
      ∃ π : Fin d.size → Fin k, d.IsOptimalSplit R C s ε δ π ∧
        (∀ x i, v (.inl (x, i)) = if π x = i then 1 else 0) ∧
        (∀ p, (v (.inr p) = 0 ∨ v (.inr p) = 1) ∧ (π p.1.1 ≠ π p.1.2 → v (.inr p) = 1) ∧
          (0 < d.sim p.1.1 p.1.2 * d.card p.1.1 * d.card p.1.2 →
            v (.inr p) = if π p.1.1 = π p.1.2 then 0 else 1)) ∧
        d.ilpObjective v = d.leakage π := by
  exact optimal_iff_core (d.IsILPFeasible R C s ε δ) (d.IsFeasibleSplit R C s ε δ)
    (d.isILPFeasible_iff R C s ε δ) (fun p => d.sim p.1.1 p.1.2 * d.card p.1.1 * d.card p.1.2)
    (fun p => by have := hsim _ _ p.2; positivity) d.leakage d.leakage_eq_sum v

/-- **A split is optimal exactly when its point is an optimal point.** Let $d$ be a
dataset, with elements numbered $0, \dots, n - 1$, similarity $\mathrm{sim}$ and cardinalities
$\kappa$, such that $\mathrm{sim}(x, x') \ge 0$ for all elements $x < x'$, and fix $k$ folds, $R$
entity types, $C$ classes, split fractions $s$ and tolerances $\epsilon$ and $\delta$. For a
split $\pi$ into $k$ folds, the point with $\xi_{x,i} = [\pi(x) = i]$ and
$\zeta_{xx'} = [\pi(x) \ne \pi(x')]$ for every pair $x < x'$ (`ilpPoint`) is an optimal point of
the DataSAIL integer linear program if and only if $\pi$ is an optimal split; such a point
satisfies Eq. (19) for every pair.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, which
states that setting $\zeta$ to the separation indicator on the pairs of weight $0$ gives an
optimum satisfying Eq. (19) for every pair, and [R. Joeres, D. B. Blumenthal and O. V. Kalinina,
*Data splitting to avoid information leakage with DataSAIL* (Methods, Eq. (19) and the argument
after it)][joeres2025datasail], with the objective of Eq. (12) written there with the weight
$\mathrm{sim}(x, x')$. -/
theorem isILPOptimal_ilpPoint_iff (hsim : ∀ x x', x < x' → 0 ≤ d.sim x x') (R C : ℕ)
    (s : Fin k → ℝ) (ε δ : ℝ) (π : Fin d.size → Fin k) :
    d.IsILPOptimal R C s ε δ (ilpPoint π) ↔ d.IsOptimalSplit R C s ε δ π := by
  rw [d.isILPOptimal_iff hsim]
  constructor
  · rintro ⟨π', hπ', hξ, -⟩
    have : π' = π := by
      funext x
      simpa [ilpPoint] using hξ x (π x)
    exact this ▸ hπ'
  · intro hπ
    refine ⟨π, hπ, fun x i => rfl, fun p => ⟨?_, fun h => by simp [ilpPoint, h],
      fun _ => rfl⟩, d.ilpObjective_ilpPoint π⟩
    simp only [ilpPoint]
    split_ifs <;> simp

end Dataset

/-! ### Measured pairs and clusters -/

/-- **Fold of a measured pair.** For a split $\pi$ of $n$ elements into $k$ folds and a measured
pair $(x, x')$ of elements, such as a drug and a target measured together, the fold $i$ when
$\pi(x) = \pi(x') = i$, and none, meaning that the pair is discarded, when
$\pi(x) \ne \pi(x')$.

Source: [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information
leakage with DataSAIL* (Results, section "The (k, R, C)-DataSAIL problem", the second paragraph
after Theorem 1)][joeres2025datasail], which states this rule for the data points represented by
one feature vector; the ATLAS roadmap page *Integer linear program for cluster-level data
splitting* states it for pairs. -/
def measuredPairFold {n k : ℕ} (π : Fin n → Fin k) (p : Fin n × Fin n) : Option (Fin k) :=
  if π p.1 = π p.2 then some (π p.1) else none

-- The defining case split of `measuredPairFold`.
theorem measuredPairFold_def {n k : ℕ} (π : Fin n → Fin k) (p : Fin n × Fin n) :
    measuredPairFold π p = if π p.1 = π p.2 then some (π p.1) else none := by
  rw [measuredPairFold]

/-- **A measured pair lies in a common fold or is discarded.** For a split $\pi$ of $n$ elements
into $k$ folds and a measured pair $(x, x')$ of elements, the pair is discarded exactly when
$\pi(x) \ne \pi(x')$, and it is assigned to a fold $i$ exactly when $\pi(x) = \pi(x') = i$.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, which
states this rule for measured pairs, and [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data
splitting to avoid information leakage with DataSAIL* (Results, section "The (k, R, C)-DataSAIL
problem", the second paragraph after Theorem 1)][joeres2025datasail], which states it for the
data points represented by one feature vector. -/
theorem measuredPairFold_spec {n k : ℕ} (π : Fin n → Fin k) (p : Fin n × Fin n) :
    (measuredPairFold π p = none ↔ π p.1 ≠ π p.2) ∧
      ∀ i, measuredPairFold π p = some i ↔ π p.1 = i ∧ π p.2 = i := by
  unfold measuredPairFold
  split_ifs with h
  · refine ⟨by simpa using h, fun i => ?_⟩
    simp only [Option.some.injEq]
    exact ⟨fun hi => ⟨hi, h.symm.trans hi⟩, fun hi => hi.1⟩
  · refine ⟨by simpa using h, fun i => ?_⟩
    simp only [false_iff, not_and]
    exact fun h1 h2 => h (h1.trans h2.symm)

namespace Dataset

variable (d : Dataset) {k K : ℕ}


/-- **Cardinality of a cluster.** For a dataset with cardinalities $\kappa$, an assignment
$\gamma$ of its elements to clusters $0, \dots, K - 1$ and a cluster $A$, the sum
$\kappa_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A} \kappa(x)$.

Source: [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information
leakage with DataSAIL* (Methods, section "Implementation details")][joeres2025datasail]. -/
def clusterCard (γ : Fin d.size → Fin K) (A : Fin K) : ℕ :=
  ∑ x ∈ univ.filter (fun x => γ x = A), d.card x

/-- **Cardinality of a class in a cluster.** For a dataset with cardinalities $\kappa$ and class
sets $\sigma$, an assignment $\gamma$ of its elements to clusters $0, \dots, K - 1$, a cluster
$A$ and a class $c$, the sum
$\kappa^c_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A,\ c \in \sigma(x)} \kappa(x)$.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*. -/
def clusterClassCard (γ : Fin d.size → Fin K) (A : Fin K) (c : ℕ) : ℕ :=
  ∑ x ∈ univ.filter (fun x => γ x = A ∧ c ∈ d.classes x), d.card x

/-- **Dataset of clusters.** For a dataset with cardinalities $\kappa(x)$ and class sets
$\sigma(x)$, an assignment $\gamma$ of its elements to clusters $0, \dots, K - 1$, entity types
$t_{\mathcal C}(A)$ and a similarity $\mathrm{sim}_{\mathcal C}$ of the clusters, the dataset
whose elements are the $K$ clusters $A$, with entity type $t_{\mathcal C}(A)$, cardinality
$\kappa_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A} \kappa(x)$, as classes the union of the
class sets $\sigma(x)$ of the elements $x$ with $\gamma(x) = A$, and similarity
$\mathrm{sim}_{\mathcal C}$.

Source: introduced here, for the instance of clusters of [R. Joeres, D. B. Blumenthal and
O. V. Kalinina, *Data splitting to avoid information leakage with DataSAIL* (Methods, section
"Implementation details")][joeres2025datasail], in which each cluster is treated as one data
element with the cardinality $\kappa_{\mathcal C}$ and the types and classes are inherited from the
input.
-/
abbrev clusterDataset (γ : Fin d.size → Fin K) (tC : Fin K → ℕ) (simC : Fin K → Fin K → ℝ) :
    Dataset where
  size := K
  type := tC
  card := d.clusterCard γ
  classes A := (univ.filter fun x => γ x = A).biUnion d.classes
  sim := simC

/-- **Average linkage of clusters.** For a dataset with similarity $\mathrm{sim}$ and
cardinalities $\kappa$, an assignment $\gamma$ of its elements to clusters $0, \dots, K - 1$ and
two clusters $A$ and $A'$, the $\kappa$-weighted average

$$\frac{\sum_{x \in A,\ x' \in A'} \mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x')}
{\kappa_{\mathcal C}(A)\, \kappa_{\mathcal C}(A')}$$

over the elements $x$ with $\gamma(x) = A$ and $x'$ with $\gamma(x') = A'$, where
$\kappa_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A} \kappa(x)$, read as $0$ when the denominator
is $0$.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, whose
Expansion gives this formula for nonzero denominators, and [R. Joeres, D. B. Blumenthal and
O. V. Kalinina, *Data splitting to avoid information leakage with DataSAIL* (Methods, section
"Implementation details")][joeres2025datasail], which names average linkage without giving a
formula. -/
noncomputable def averageLinkage (γ : Fin d.size → Fin K) (A A' : Fin K) : ℝ :=
  (∑ x ∈ univ.filter (fun x => γ x = A), ∑ x' ∈ univ.filter (fun x' => γ x' = A'),
      d.sim x x' * d.card x * d.card x') / (d.clusterCard γ A * d.clusterCard γ A')

private theorem sum_clusterCard (γ : Fin d.size → Fin K) (P : Fin K → Prop) [DecidablePred P] :
    ∑ A ∈ univ.filter P, d.clusterCard γ A = ∑ x ∈ univ.filter (fun x => P (γ x)), d.card x := by
  simp only [clusterCard, Finset.sum_fiberwise_eq_sum_filter]
  simp

private theorem sum_clusterClassCard (γ : Fin d.size → Fin K) (P : Fin K → Prop)
    [DecidablePred P] (c : ℕ) :
    ∑ A ∈ univ.filter P, d.clusterClassCard γ A c =
      ∑ x ∈ univ.filter (fun x => P (γ x) ∧ c ∈ d.classes x), d.card x := by
  have h : ∀ A, univ.filter (fun x => γ x = A ∧ c ∈ d.classes x) =
      (univ.filter fun x => c ∈ d.classes x).filter (fun x => γ x = A) := by
    intro A
    ext x
    simp [and_comm]
  have h' : univ.filter (fun x => P (γ x) ∧ c ∈ d.classes x) =
      (univ.filter fun x => c ∈ d.classes x).filter (fun x => P (γ x)) := by
    ext x
    simp [and_comm]
  simp only [clusterClassCard, h, h', Finset.sum_fiberwise_eq_sum_filter]
  simp

-- The defining sum of `clusterCard`.
theorem clusterCard_def (γ : Fin d.size → Fin K) (A : Fin K) :
    d.clusterCard γ A = ∑ x ∈ univ.filter (fun x => γ x = A), d.card x := by
  rw [clusterCard]

-- The defining sum of `clusterClassCard`.
theorem clusterClassCard_def (γ : Fin d.size → Fin K) (A : Fin K) (c : ℕ) :
    d.clusterClassCard γ A c =
      ∑ x ∈ univ.filter (fun x => γ x = A ∧ c ∈ d.classes x), d.card x := by
  rw [clusterClassCard]

-- The defining quotient of `averageLinkage`.
theorem averageLinkage_def (γ : Fin d.size → Fin K) (A A' : Fin K) :
    d.averageLinkage γ A A' =
      (∑ x ∈ univ.filter (fun x => γ x = A), ∑ x' ∈ univ.filter (fun x' => γ x' = A'),
        d.sim x x' * d.card x * d.card x') / (d.clusterCard γ A * d.clusterCard γ A') := by
  rw [averageLinkage]

private theorem sum_clusterCard_type (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (hγ : ∀ x, d.type x = tC (γ x)) (r : ℕ) :
    ∑ A ∈ univ.filter (fun A => tC A = r), d.clusterCard γ A = d.typeTotal r := by
  rw [sum_clusterCard]
  unfold typeTotal
  simp only [hγ]

private theorem sum_clusterCard_fold (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (hγ : ∀ x, d.type x = tC (γ x)) (πC : Fin K → Fin k) (i : Fin k) (r : ℕ) :
    ∑ A ∈ (univ.filter (fun A => tC A = r)).filter (fun A => πC A = i), d.clusterCard γ A =
      d.foldTypeTotal (πC ∘ γ) i r := by
  rw [filter_filter, sum_clusterCard]
  unfold foldTypeTotal
  rw [filter_filter]
  simp only [hγ, Function.comp_apply]

private theorem sum_clusterClassCard_type (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (hγ : ∀ x, d.type x = tC (γ x)) (r c : ℕ) :
    ∑ A ∈ univ.filter (fun A => tC A = r), d.clusterClassCard γ A c = d.classTotal r c := by
  rw [sum_clusterClassCard]
  unfold classTotal
  simp only [hγ]

private theorem sum_clusterClassCard_fold (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (hγ : ∀ x, d.type x = tC (γ x)) (πC : Fin K → Fin k) (i : Fin k) (r c : ℕ) :
    ∑ A ∈ (univ.filter (fun A => tC A = r)).filter (fun A => πC A = i),
        d.clusterClassCard γ A c = d.foldClassTotal (πC ∘ γ) i r c := by
  rw [filter_filter, sum_clusterClassCard]
  unfold foldClassTotal
  rw [filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_univ, true_and, hγ, Function.comp_apply]
  tauto

/-- **Feasibility of an unpacked split, with per-class cardinalities.** Let $d$ be a dataset
whose elements $x$ have entity types $t(x)$, cardinalities $\kappa(x)$ and class sets
$\sigma(x)$, let $\gamma$ assign the elements to clusters $0, \dots, K - 1$ with
$t(x) = t_{\mathcal C}(\gamma(x))$ for given cluster types $t_{\mathcal C}$, write
$\kappa_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A} \kappa(x)$ and
$\kappa^c_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A,\ c \in \sigma(x)} \kappa(x)$, and let
$\pi_{\mathcal C}$ split the clusters into $k$ folds. Then the unpacked split
$\pi = \pi_{\mathcal C} \circ \gamma$ of the elements is feasible for $R$ entity types, $C$
classes, split fractions $s$ and tolerances $\epsilon$ and $\delta$ if and only if, for every fold
$i$ and entity type $r < R$,

$$\sum_{A :\, t_{\mathcal C}(A) = r,\ \pi_{\mathcal C}(A) = i} \kappa_{\mathcal C}(A) \ge
(1 - \epsilon)\, s_i \sum_{A :\, t_{\mathcal C}(A) = r} \kappa_{\mathcal C}(A),$$

and, for every fold $i$, entity type $r < R$ and class $c < C$,

$$\sum_{A :\, t_{\mathcal C}(A) = r,\ \pi_{\mathcal C}(A) = i} \kappa^c_{\mathcal C}(A) \ge
(1 - \delta)\, s_i \sum_{A :\, t_{\mathcal C}(A) = r} \kappa^c_{\mathcal C}(A).$$

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, which
states that the unpacked split satisfies the size constraints that the split of the clusters
satisfies and, with the per-class cardinalities, the same stratification constraints, and
[R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information leakage
with DataSAIL* (Methods, section "Implementation details")][joeres2025datasail], which states
that a split of the clusters respecting Eqs. (3) and (4) unpacks to a split respecting them; the
converse is derived here. -/
theorem isFeasibleSplit_comp_iff (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (hγ : ∀ x, d.type x = tC (γ x)) (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (πC : Fin K → Fin k) :
    d.IsFeasibleSplit R C s ε δ (πC ∘ γ) ↔
      (∀ i, ∀ r < R, (1 - ε) * s i *
          ((∑ A ∈ univ.filter (fun A => tC A = r), d.clusterCard γ A : ℕ) : ℝ) ≤
        ((∑ A ∈ (univ.filter (fun A => tC A = r)).filter (fun A => πC A = i),
          d.clusterCard γ A : ℕ) : ℝ)) ∧
      ∀ i, ∀ r < R, ∀ c < C, (1 - δ) * s i *
          ((∑ A ∈ univ.filter (fun A => tC A = r), d.clusterClassCard γ A c : ℕ) : ℝ) ≤
        ((∑ A ∈ (univ.filter (fun A => tC A = r)).filter (fun A => πC A = i),
          d.clusterClassCard γ A c : ℕ) : ℝ) := by
  simp only [IsFeasibleSplit, SatisfiesSizeConstraints, SatisfiesStratificationConstraints,
    d.sum_clusterCard_type γ tC hγ, d.sum_clusterCard_fold γ tC hγ,
    d.sum_clusterClassCard_type γ tC hγ, d.sum_clusterClassCard_fold γ tC hγ]

/-- **Linear constraints of the DataSAIL integer linear program on clusters.** Let $d$ be a
dataset whose elements $x$ have entity types $t(x)$, cardinalities $\kappa(x)$ and class sets
$\sigma(x)$, let $\gamma$ assign the elements to clusters $0, \dots, K - 1$, let
$t_{\mathcal C}(A)$ be an entity type for each cluster $A$, and write
$\kappa_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A} \kappa(x)$ and
$\kappa^c_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A,\ c \in \sigma(x)} \kappa(x)$. For $k$ folds,
$R$ entity types, $C$ classes, split fractions $s_0, \dots, s_{k-1}$ and tolerances $\epsilon$ and
$\delta$, a point $v$, with coordinates $\xi_{A,i}$ for the clusters $A$ and folds $i$ and
$\zeta_{AA'}$ for the pairs of clusters $A < A'$, satisfies the constraint of index

* $A$ when $\sum_i \xi_{A,i} = 1$;
* $(i, r)$, for a fold $i$ and an entity type $r < R$, when
  $\sum_{A :\, t_{\mathcal C}(A) = r} \kappa_{\mathcal C}(A)\, \xi_{A,i} \ge
  (1 - \epsilon)\, s_i \sum_{A :\, t_{\mathcal C}(A) = r} \kappa_{\mathcal C}(A)$;
* $(i, r, c)$, for a fold $i$, an entity type $r < R$ and a class $c < C$, when
  $\sum_{A :\, t_{\mathcal C}(A) = r} \kappa^c_{\mathcal C}(A)\, \xi_{A,i} \ge
  (1 - \delta)\, s_i \sum_{A :\, t_{\mathcal C}(A) = r} \kappa^c_{\mathcal C}(A)$;
* $((A, A'), i)$, for clusters $A < A'$ and a fold $i$, when
  $\zeta_{AA'} \ge \xi_{A,i} - \xi_{A',i}$.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, which
uses the per-class cardinalities $\kappa^c_{\mathcal C}$ in place of $\kappa_{\mathcal C}$ in the
stratification constraints of the program of [R. Joeres, D. B. Blumenthal and O. V. Kalinina,
*Data splitting to avoid information leakage with DataSAIL* (Methods, Eqs. (13)–(16) and section
"Implementation details")][joeres2025datasail] on the clusters. -/
def SatisfiesClusterILPConstraint (γ : Fin d.size → Fin K) (tC : Fin K → ℕ) (R C : ℕ)
    (s : Fin k → ℝ) (ε δ : ℝ) (v : ILPVariable K k → ℝ) : ILPConstraint K k R C → Prop
  | .inl A => ∑ i, v (.inl (A, i)) = 1
  | .inr (.inl (i, r)) =>
      (1 - ε) * s i * ((∑ A ∈ univ.filter (fun A => tC A = r), d.clusterCard γ A : ℕ) : ℝ) ≤
        ∑ A ∈ univ.filter (fun A => tC A = r), (d.clusterCard γ A : ℝ) * v (.inl (A, i))
  | .inr (.inr (.inl (i, r, c))) =>
      (1 - δ) * s i *
          ((∑ A ∈ univ.filter (fun A => tC A = r), d.clusterClassCard γ A c : ℕ) : ℝ) ≤
        ∑ A ∈ univ.filter (fun A => tC A = r), (d.clusterClassCard γ A c : ℝ) * v (.inl (A, i))
  | .inr (.inr (.inr (p, i))) => v (.inl (p.1.1, i)) - v (.inl (p.1.2, i)) ≤ v (.inr p)

-- The four kinds of constraints of `SatisfiesClusterILPConstraint`.
@[simp] theorem satisfiesClusterILPConstraint_inl (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (v : ILPVariable K k → ℝ) (A : Fin K) :
    d.SatisfiesClusterILPConstraint γ tC R C s ε δ v (.inl A) ↔ ∑ i, v (.inl (A, i)) = 1 := by
  simp only [SatisfiesClusterILPConstraint]

@[simp] theorem satisfiesClusterILPConstraint_size (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (v : ILPVariable K k → ℝ) (i : Fin k) (r : Fin R) :
    d.SatisfiesClusterILPConstraint γ tC R C s ε δ v (.inr (.inl (i, r))) ↔
      (1 - ε) * s i * ((∑ A ∈ univ.filter (fun A => tC A = r), d.clusterCard γ A : ℕ) : ℝ) ≤
        ∑ A ∈ univ.filter (fun A => tC A = r), (d.clusterCard γ A : ℝ) * v (.inl (A, i)) := by
  simp only [SatisfiesClusterILPConstraint]

@[simp] theorem satisfiesClusterILPConstraint_strat (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (v : ILPVariable K k → ℝ) (i : Fin k) (r : Fin R)
    (c : Fin C) :
    d.SatisfiesClusterILPConstraint γ tC R C s ε δ v (.inr (.inr (.inl (i, r, c)))) ↔
      (1 - δ) * s i *
          ((∑ A ∈ univ.filter (fun A => tC A = r), d.clusterClassCard γ A c : ℕ) : ℝ) ≤
        ∑ A ∈ univ.filter (fun A => tC A = r),
          (d.clusterClassCard γ A c : ℝ) * v (.inl (A, i)) := by
  simp only [SatisfiesClusterILPConstraint]

@[simp] theorem satisfiesClusterILPConstraint_pair (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (v : ILPVariable K k → ℝ)
    (p : {p : Fin K × Fin K // p.1 < p.2}) (i : Fin k) :
    d.SatisfiesClusterILPConstraint γ tC R C s ε δ v (.inr (.inr (.inr (p, i)))) ↔
      v (.inl (p.1.1, i)) - v (.inl (p.1.2, i)) ≤ v (.inr p) := by
  simp only [SatisfiesClusterILPConstraint]

/-- **Feasible points of the DataSAIL integer linear program on clusters.** For a dataset with
cardinalities $\kappa(x)$ and class sets $\sigma(x)$, an assignment $\gamma$ of its elements to
clusters $0, \dots, K - 1$, cluster entity types $t_{\mathcal C}$, $k$ folds, $R$ entity types,
$C$ classes, split fractions $s$ and tolerances $\epsilon$ and $\delta$, write
$\kappa_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A} \kappa(x)$ and
$\kappa^c_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A,\ c \in \sigma(x)} \kappa(x)$. A point $v$,
with coordinates $\xi_{A,i}$ for the clusters $A$ and folds $i$ and $\zeta_{AA'}$ for the pairs
of clusters $A < A'$, is feasible when every coordinate is $0$ or $1$ and it satisfies every
linear constraint of the program on clusters (`SatisfiesClusterILPConstraint`): the row sums
$\sum_i \xi_{A,i} = 1$ for every cluster $A$; the size constraints with the cluster
cardinalities $\kappa_{\mathcal C}$ for every fold $i$ and entity type $r < R$; the
stratification constraints with the per-class cluster cardinalities $\kappa^c_{\mathcal C}$ on
both sides for every fold $i$, entity type $r < R$ and class $c < C$; and
$\zeta_{AA'} \ge \xi_{A,i} - \xi_{A',i}$ for every pair of clusters $A < A'$ and fold $i$.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, with
the program of [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid
information leakage with DataSAIL* (Methods, Eqs. (13)–(18))][joeres2025datasail]. -/
def IsClusterILPFeasible (γ : Fin d.size → Fin K) (tC : Fin K → ℕ) (R C : ℕ) (s : Fin k → ℝ)
    (ε δ : ℝ) (v : ILPVariable K k → ℝ) : Prop :=
  (∀ j, d.SatisfiesClusterILPConstraint γ tC R C s ε δ v j) ∧ ∀ u, v u = 0 ∨ v u = 1

/-- **Optimal points of the DataSAIL integer linear program on clusters.** For a dataset, an
assignment $\gamma$ of its elements to clusters $0, \dots, K - 1$, cluster entity types
$t_{\mathcal C}$, a cluster similarity $\mathrm{sim}_{\mathcal C}$, $k$ folds, $R$ entity types,
$C$ classes, split fractions $s$ and tolerances $\epsilon$ and $\delta$, a point $v$, with
coordinates $\zeta_{AA'}$ for the pairs of clusters $A < A'$, is optimal when it is feasible for
the program on clusters (`IsClusterILPFeasible`) and its objective
$\sum_{A < A'} \mathrm{sim}_{\mathcal C}(A, A')\, \kappa_{\mathcal C}(A)\,
\kappa_{\mathcal C}(A')\, \zeta_{AA'}$, with
$\kappa_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A} \kappa(x)$, is at most that of every feasible
point.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, with
the program of [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid
information leakage with DataSAIL* (Methods, Eqs. (12)–(18))][joeres2025datasail], whose
objective is written there with the weight $\mathrm{sim}(x, x')$. -/
def IsClusterILPOptimal (γ : Fin d.size → Fin K) (tC : Fin K → ℕ) (simC : Fin K → Fin K → ℝ)
    (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (v : ILPVariable K k → ℝ) : Prop :=
  d.IsClusterILPFeasible γ tC R C s ε δ v ∧
    ∀ v', d.IsClusterILPFeasible γ tC R C s ε δ v' →
      (d.clusterDataset γ tC simC).ilpObjective v ≤ (d.clusterDataset γ tC simC).ilpObjective v'

-- `IsClusterILPFeasible` spelled out constraint by constraint.
theorem isClusterILPFeasible_iff_forall (γ : Fin d.size → Fin K) (tC : Fin K → ℕ) (R C : ℕ)
    (s : Fin k → ℝ) (ε δ : ℝ) (v : ILPVariable K k → ℝ) :
    d.IsClusterILPFeasible γ tC R C s ε δ v ↔
      (∀ A, ∑ i, v (.inl (A, i)) = 1) ∧
        ((∀ (i : Fin k) (r : Fin R), (1 - ε) * s i *
            ((∑ A ∈ univ.filter (fun A => tC A = r), d.clusterCard γ A : ℕ) : ℝ) ≤
              ∑ A ∈ univ.filter (fun A => tC A = r), (d.clusterCard γ A : ℝ) * v (.inl (A, i))) ∧
          ∀ (i : Fin k) (r : Fin R) (c : Fin C), (1 - δ) * s i *
            ((∑ A ∈ univ.filter (fun A => tC A = r), d.clusterClassCard γ A c : ℕ) : ℝ) ≤
              ∑ A ∈ univ.filter (fun A => tC A = r),
                (d.clusterClassCard γ A c : ℝ) * v (.inl (A, i))) ∧
        (∀ (p : {p : Fin K × Fin K // p.1 < p.2}) (i : Fin k),
          v (.inl (p.1.1, i)) - v (.inl (p.1.2, i)) ≤ v (.inr p)) ∧
        ∀ u, v u = 0 ∨ v u = 1 := by
  constructor
  · rintro ⟨hc, hb⟩
    exact ⟨fun A => hc (.inl A), ⟨fun i r => hc (.inr (.inl (i, r))),
      fun i r c => hc (.inr (.inr (.inl (i, r, c))))⟩,
      fun p i => hc (.inr (.inr (.inr (p, i)))), hb⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4, hb⟩
    refine ⟨fun j => ?_, hb⟩
    rcases j with A | ⟨i, r⟩ | ⟨i, r, c⟩ | ⟨p, i⟩
    · exact h1 A
    · exact h2 i r
    · exact h3 i r c
    · exact h4 p i

-- The objective of the program on clusters, unfolded.
theorem isClusterILPOptimal_def (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (simC : Fin K → Fin K → ℝ) (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (v : ILPVariable K k → ℝ) :
    d.IsClusterILPOptimal γ tC simC R C s ε δ v ↔
      d.IsClusterILPFeasible γ tC R C s ε δ v ∧
        ∀ v', d.IsClusterILPFeasible γ tC R C s ε δ v' →
          ∑ p : {p : Fin K × Fin K // p.1 < p.2},
              simC p.1.1 p.1.2 * d.clusterCard γ p.1.1 * d.clusterCard γ p.1.2 * v (.inr p) ≤
            ∑ p : {p : Fin K × Fin K // p.1 < p.2},
              simC p.1.1 p.1.2 * d.clusterCard γ p.1.1 * d.clusterCard γ p.1.2 * v' (.inr p) := by
  rw [IsClusterILPOptimal]
  rfl

private theorem isFeasibleSplit_comp_iff_rows (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (hγ : ∀ x, d.type x = tC (γ x)) (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (πC : Fin K → Fin k) :
    ((∀ (i : Fin k) (r : Fin R), (1 - ε) * s i *
        ((∑ A ∈ univ.filter (fun A => tC A = r), d.clusterCard γ A : ℕ) : ℝ) ≤
          ∑ A ∈ univ.filter (fun A => tC A = r),
            (d.clusterCard γ A : ℝ) * (if πC A = i then 1 else 0)) ∧
      ∀ (i : Fin k) (r : Fin R) (c : Fin C), (1 - δ) * s i *
        ((∑ A ∈ univ.filter (fun A => tC A = r), d.clusterClassCard γ A c : ℕ) : ℝ) ≤
          ∑ A ∈ univ.filter (fun A => tC A = r),
            (d.clusterClassCard γ A c : ℝ) * (if πC A = i then 1 else 0)) ↔
      d.IsFeasibleSplit R C s ε δ (πC ∘ γ) := by
  rw [d.isFeasibleSplit_comp_iff γ tC hγ]
  simp only [sum_mul_ite_eq]
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨fun i r hr => hs i ⟨r, hr⟩, fun i r hr c hc => ht i ⟨r, hr⟩ ⟨c, hc⟩⟩
  · rintro ⟨hs, ht⟩
    exact ⟨fun i r => hs i r r.isLt, fun i r c => ht i r r.isLt c c.isLt⟩

/-- **Feasible points of the program on clusters are the points of splits with feasible
unpacking.** Let $d$ be a dataset with entity types $t(x)$, let $\gamma$ assign its elements to
clusters $0, \dots, K - 1$ with $t(x) = t_{\mathcal C}(\gamma(x))$ for given cluster types
$t_{\mathcal C}$, and fix $k$ folds, $R$ entity types, $C$ classes, split fractions $s$ and
tolerances $\epsilon$ and $\delta$. A point $v$, with coordinates $\xi_{A,i}$ and $\zeta_{AA'}$,
is feasible for the DataSAIL integer linear program on clusters (`IsClusterILPFeasible`) if and
only if there is a split $\pi_{\mathcal C}$ of the clusters into $k$ folds whose unpacked split
$\pi_{\mathcal C} \circ \gamma$ of the elements satisfies the size and stratification
constraints, with $\xi_{A,i} = [\pi_{\mathcal C}(A) = i]$ for every cluster $A$ and fold $i$, and
with $\zeta_{AA'} \in \{0, 1\}$ and $\zeta_{AA'} = 1$ whenever
$\pi_{\mathcal C}(A) \ne \pi_{\mathcal C}(A')$, for every pair of clusters $A < A'$.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, which
states that the unpacked split satisfies the constraints that the split of the clusters
satisfies, with the per-class cardinalities; the characterization is derived here. -/
theorem isClusterILPFeasible_iff (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (hγ : ∀ x, d.type x = tC (γ x)) (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ)
    (v : ILPVariable K k → ℝ) :
    d.IsClusterILPFeasible γ tC R C s ε δ v ↔
      ∃ πC : Fin K → Fin k, d.IsFeasibleSplit R C s ε δ (πC ∘ γ) ∧
        (∀ A i, v (.inl (A, i)) = if πC A = i then 1 else 0) ∧
        ∀ p, (v (.inr p) = 0 ∨ v (.inr p) = 1) ∧ (πC p.1.1 ≠ πC p.1.2 → v (.inr p) = 1) :=
  (d.isClusterILPFeasible_iff_forall γ tC R C s ε δ v).trans
    (feasible_iff_core (fun πC => d.IsFeasibleSplit R C s ε δ (πC ∘ γ))
      (fun X => (∀ (i : Fin k) (r : Fin R), (1 - ε) * s i *
          ((∑ A ∈ univ.filter (fun A => tC A = r), d.clusterCard γ A : ℕ) : ℝ) ≤
            ∑ A ∈ univ.filter (fun A => tC A = r), (d.clusterCard γ A : ℝ) * X A i) ∧
        ∀ (i : Fin k) (r : Fin R) (c : Fin C), (1 - δ) * s i *
          ((∑ A ∈ univ.filter (fun A => tC A = r), d.clusterClassCard γ A c : ℕ) : ℝ) ≤
            ∑ A ∈ univ.filter (fun A => tC A = r), (d.clusterClassCard γ A c : ℝ) * X A i)
      (d.isFeasibleSplit_comp_iff_rows γ tC hγ R C s ε δ) v)

/-- **The point of a split of the clusters is feasible exactly when its unpacking is.** Let $d$
be a dataset with entity types $t(x)$, let $\gamma$ assign its elements to clusters
$0, \dots, K - 1$ with $t(x) = t_{\mathcal C}(\gamma(x))$ for given cluster types
$t_{\mathcal C}$, and fix $k$ folds, $R$ entity types, $C$ classes, split fractions $s$ and
tolerances $\epsilon$ and $\delta$. For a split $\pi_{\mathcal C}$ of the clusters into $k$ folds,
the point with $\xi_{A,i} = [\pi_{\mathcal C}(A) = i]$ and
$\zeta_{AA'} = [\pi_{\mathcal C}(A) \ne \pi_{\mathcal C}(A')]$ (`ilpPoint`) is feasible for the
DataSAIL integer linear program on clusters if and only if the unpacked split
$\pi_{\mathcal C} \circ \gamma$ of the elements is feasible.

Source: derived here. -/
theorem isClusterILPFeasible_ilpPoint_iff (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (hγ : ∀ x, d.type x = tC (γ x)) (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ) (πC : Fin K → Fin k) :
    d.IsClusterILPFeasible γ tC R C s ε δ (ilpPoint πC) ↔
      d.IsFeasibleSplit R C s ε δ (πC ∘ γ) := by
  rw [d.isClusterILPFeasible_iff γ tC hγ]
  constructor
  · rintro ⟨πC', h, hξ, -⟩
    have : πC' = πC := by
      funext A
      simpa using hξ A (πC A)
    exact this ▸ h
  · intro h
    refine ⟨πC, h, fun A i => rfl, fun p => ⟨?_, fun hne => by simp [hne]⟩⟩
    rw [ilpPoint_inr]
    split_ifs <;> simp

/-- **Unpacking a feasible point of the program on clusters.** Let $d$ be a dataset with entity
types $t(x)$, let $\gamma$ assign its elements to clusters $0, \dots, K - 1$ with
$t(x) = t_{\mathcal C}(\gamma(x))$ for given cluster types $t_{\mathcal C}$, and fix $k$ folds, $R$
entity types, $C$ classes, split fractions $s$ and tolerances $\epsilon$ and $\delta$. For every
feasible point $v$ of the DataSAIL integer linear program on clusters
(`IsClusterILPFeasible`), with coordinates $\xi_{A,i}$, there is a split $\pi_{\mathcal C}$ of the
clusters into $k$ folds with $\xi_{A,i} = [\pi_{\mathcal C}(A) = i]$ for every cluster $A$ and fold
$i$ such that the unpacked split $\pi = \pi_{\mathcal C} \circ \gamma$ of the elements is feasible
and every measured pair $(x, x')$ of elements is discarded exactly when $\pi(x) \ne \pi(x')$ and
is assigned to a fold $i$ exactly when $\pi(x) = \pi(x') = i$ (`measuredPairFold`).

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, and
[R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information leakage
with DataSAIL* (Results, section "The (k, R, C)-DataSAIL problem", the second paragraph after
Theorem 1)][joeres2025datasail] for the rule for measured pairs. -/
theorem exists_unpack_of_isClusterILPFeasible (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (hγ : ∀ x, d.type x = tC (γ x)) {R C : ℕ} {s : Fin k → ℝ} {ε δ : ℝ}
    {v : ILPVariable K k → ℝ} (hv : d.IsClusterILPFeasible γ tC R C s ε δ v) :
    ∃ πC : Fin K → Fin k, (∀ A i, v (.inl (A, i)) = if πC A = i then 1 else 0) ∧
      d.IsFeasibleSplit R C s ε δ (πC ∘ γ) ∧
      ∀ p : Fin d.size × Fin d.size,
        (measuredPairFold (πC ∘ γ) p = none ↔ πC (γ p.1) ≠ πC (γ p.2)) ∧
        ∀ i, measuredPairFold (πC ∘ γ) p = some i ↔ πC (γ p.1) = i ∧ πC (γ p.2) = i := by
  obtain ⟨πC, hfeas, hξ, -⟩ := (d.isClusterILPFeasible_iff γ tC hγ R C s ε δ v).mp hv
  exact ⟨πC, hξ, hfeas, fun p => measuredPairFold_spec (πC ∘ γ) p⟩

/-- **Optimal points of the program on clusters.** Let $d$ be a dataset with entity types
$t(x)$ and cardinalities $\kappa(x)$, let $\gamma$ assign its elements to clusters
$0, \dots, K - 1$ with $t(x) = t_{\mathcal C}(\gamma(x))$ for given cluster types
$t_{\mathcal C}$, let $\mathrm{sim}_{\mathcal C}$ be a cluster similarity with
$\mathrm{sim}_{\mathcal C}(A, A') \ge 0$ for all clusters $A < A'$, write
$\kappa_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A} \kappa(x)$ and
$w_{AA'} = \mathrm{sim}_{\mathcal C}(A, A')\, \kappa_{\mathcal C}(A)\, \kappa_{\mathcal C}(A')$,
and fix $k$ folds, $R$ entity types, $C$ classes, split fractions $s$ and tolerances $\epsilon$
and $\delta$. A point $v$, with coordinates $\xi_{A,i}$ and $\zeta_{AA'}$, is an optimal point of
the DataSAIL integer linear program on clusters (`IsClusterILPOptimal`) if and only if there is a
split $\pi_{\mathcal C}$ of the clusters into $k$ folds whose unpacked split
$\pi_{\mathcal C} \circ \gamma$ is feasible and whose cluster leakage
$L_{\mathcal C}(\pi_{\mathcal C}) = \sum_{A < A'} [\pi_{\mathcal C}(A) \ne \pi_{\mathcal C}(A')]\,
w_{AA'}$ is at most that of every split of the clusters with feasible unpacking, with
$\xi_{A,i} = [\pi_{\mathcal C}(A) = i]$ for every cluster $A$ and fold $i$, such that for every
pair $A < A'$ the value $\zeta_{AA'}$ is $0$ or $1$, equals $1$ when
$\pi_{\mathcal C}(A) \ne \pi_{\mathcal C}(A')$, and equals
$[\pi_{\mathcal C}(A) \ne \pi_{\mathcal C}(A')]$ when $w_{AA'} > 0$, and such that the objective at
$v$ is $L_{\mathcal C}(\pi_{\mathcal C})$.

Source: derived here, for the program on clusters of the ATLAS roadmap page *Integer linear
program for cluster-level data splitting*. -/
theorem isClusterILPOptimal_iff (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (simC : Fin K → Fin K → ℝ) (hγ : ∀ x, d.type x = tC (γ x))
    (hsimC : ∀ A A', A < A' → 0 ≤ simC A A') (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ)
    (v : ILPVariable K k → ℝ) :
    d.IsClusterILPOptimal γ tC simC R C s ε δ v ↔
      ∃ πC : Fin K → Fin k, (d.IsFeasibleSplit R C s ε δ (πC ∘ γ) ∧
          ∀ πC' : Fin K → Fin k, d.IsFeasibleSplit R C s ε δ (πC' ∘ γ) →
            (d.clusterDataset γ tC simC).leakage πC ≤ (d.clusterDataset γ tC simC).leakage πC') ∧
        (∀ A i, v (.inl (A, i)) = if πC A = i then 1 else 0) ∧
        (∀ p, (v (.inr p) = 0 ∨ v (.inr p) = 1) ∧ (πC p.1.1 ≠ πC p.1.2 → v (.inr p) = 1) ∧
          (0 < simC p.1.1 p.1.2 * d.clusterCard γ p.1.1 * d.clusterCard γ p.1.2 →
            v (.inr p) = if πC p.1.1 = πC p.1.2 then 0 else 1)) ∧
        (d.clusterDataset γ tC simC).ilpObjective v = (d.clusterDataset γ tC simC).leakage πC :=
  optimal_iff_core _ (fun πC => d.IsFeasibleSplit R C s ε δ (πC ∘ γ))
    (d.isClusterILPFeasible_iff γ tC hγ R C s ε δ)
    (fun p => simC p.1.1 p.1.2 * d.clusterCard γ p.1.1 * d.clusterCard γ p.1.2)
    (fun p => by have := hsimC _ _ p.2; positivity)
    (d.clusterDataset γ tC simC).leakage (d.clusterDataset γ tC simC).leakage_eq_sum v

end Dataset

private theorem two_mul_sum_lt {m : ℕ} (f : Fin m → Fin m → ℝ) (hf : ∀ x y, f x y = f y x)
    (hd : ∀ x, f x x = 0) :
    2 * ∑ p ∈ (univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2), f p.1 p.2 =
      ∑ x, ∑ y, f x y := by
  rw [← Finset.sum_product' univ univ f, Finset.univ_product_univ,
    ← Finset.sum_filter_add_sum_filter_not univ (fun p : Fin m × Fin m => p.1 < p.2),
    ← Finset.sum_filter_add_sum_filter_not (univ.filter fun p : Fin m × Fin m => ¬p.1 < p.2)
      (fun p : Fin m × Fin m => p.2 < p.1)]
  have h0 : ∑ p ∈ (univ.filter fun p : Fin m × Fin m => ¬p.1 < p.2).filter
      (fun p => ¬p.2 < p.1), f p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [mem_filter, mem_univ, true_and, not_lt] at hp
    rw [le_antisymm hp.2 hp.1, hd]
  have hswap : ∑ p ∈ (univ.filter fun p : Fin m × Fin m => ¬p.1 < p.2).filter
      (fun p => p.2 < p.1), f p.1 p.2 =
        ∑ p ∈ (univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2), f p.1 p.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and, not_lt, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp.2
    · intro p hp
      simp only [mem_filter, mem_univ, true_and, not_lt, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hp.le, hp⟩
    · intro p _
      exact hf _ _
  rw [h0, add_zero, hswap]
  ring

namespace Dataset

variable (d : Dataset) {k K : ℕ}

private theorem leakage_clusterDataset (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (simC : Fin K → Fin K → ℝ) (πC : Fin K → Fin k) :
    (d.clusterDataset γ tC simC).leakage πC =
      ∑ p ∈ (univ : Finset (Fin K × Fin K)).filter (fun p => p.1 < p.2),
        if πC p.1 = πC p.2 then 0 else simC p.1 p.2 * d.clusterCard γ p.1 * d.clusterCard γ p.2 :=
  rfl

private theorem averageLinkage_mul (γ : Fin d.size → Fin K) (A A' : Fin K) :
    d.averageLinkage γ A A' * d.clusterCard γ A * d.clusterCard γ A' =
      ∑ x ∈ univ.filter (fun x => γ x = A), ∑ x' ∈ univ.filter (fun x' => γ x' = A'),
        d.sim x x' * d.card x * d.card x' := by
  unfold averageLinkage
  by_cases h : (d.clusterCard γ A : ℝ) * d.clusterCard γ A' = 0
  · rcases mul_eq_zero.mp h with h0 | h0
    · have hz : ∀ x ∈ univ.filter (fun x => γ x = A), d.card x = 0 :=
        Finset.sum_eq_zero_iff.mp (by exact_mod_cast h0)
      rw [Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun x' _ => by simp [hz x hx], h0]
      simp
    · have hz : ∀ x' ∈ univ.filter (fun x' => γ x' = A'), d.card x' = 0 :=
        Finset.sum_eq_zero_iff.mp (by exact_mod_cast h0)
      rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' hx' => by simp [hz x' hx'], h0]
      simp
  · rw [mul_assoc, div_mul_cancel₀ _ h]

/-- **Leakage of an unpacked split with the average linkage.** Let $d$ be a dataset with a
symmetric similarity, $\mathrm{sim}(x, x') = \mathrm{sim}(x', x)$, and cardinalities $\kappa$,
let $\gamma$ assign its elements to clusters $0, \dots, K - 1$, let $t_{\mathcal C}$ be types of
the clusters and let $\pi_{\mathcal C}$ split the clusters into $k$ folds. Then the leakage of
the unpacked split $\pi_{\mathcal C} \circ \gamma$ of the elements equals the leakage of
$\pi_{\mathcal C}$ on the dataset of clusters with cardinalities
$\kappa_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A} \kappa(x)$ and the $\kappa$-weighted average
linkage

$$\mathrm{sim}_{\mathcal C}(A, A') = \frac{\sum_{x \in A,\ x' \in A'} \mathrm{sim}(x, x')\,
\kappa(x)\, \kappa(x')}{\kappa_{\mathcal C}(A)\, \kappa_{\mathcal C}(A')},$$

read as $0$ when the denominator is $0$:

$$\sum_{A < A'} [\pi_{\mathcal C}(A) \ne \pi_{\mathcal C}(A')]\, \mathrm{sim}_{\mathcal C}(A, A')\,
\kappa_{\mathcal C}(A)\, \kappa_{\mathcal C}(A') = L(\pi_{\mathcal C} \circ \gamma).$$

The symmetry of the similarity is needed: the leakage reads each pair of elements in the order of
the elements, and the cluster leakage reads it in the order of the clusters.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, whose
Expansion states that the cluster objective equals the leakage of the unpacked split for the
$\kappa$-weighted average linkage. -/
theorem leakage_comp_eq (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (hsymm : ∀ x x', d.sim x x' = d.sim x' x) (πC : Fin K → Fin k) :
    d.leakage (πC ∘ γ) = (d.clusterDataset γ tC (d.averageLinkage γ)).leakage πC := by
  set N : Fin K → Fin K → ℝ := fun A A' =>
    ∑ x ∈ univ.filter (fun x => γ x = A), ∑ x' ∈ univ.filter (fun x' => γ x' = A'),
      d.sim x x' * d.card x * d.card x' with hN
  have hNs : ∀ A A', N A A' = N A' A := by
    intro A A'
    simp only [hN]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hsymm]
    ring
  have hl : 2 * d.leakage (πC ∘ γ) = ∑ x, ∑ x', (if πC (γ x) = πC (γ x') then 0 else
      d.sim x x' * d.card x * d.card x') :=
    two_mul_sum_lt (fun x x' => if πC (γ x) = πC (γ x') then 0 else
      d.sim x x' * d.card x * d.card x')
      (fun x x' => by
        by_cases h : πC (γ x) = πC (γ x')
        · simp [h]
        · simp only [h, Ne.symm h, ↓reduceIte, hsymm x x']
          ring)
      (fun x => by simp)
  have hc : 2 * (d.clusterDataset γ tC (d.averageLinkage γ)).leakage πC =
      ∑ A, ∑ A', (if πC A = πC A' then 0 else N A A') := by
    have hterm : ∀ A A' : Fin K, (if πC A = πC A' then (0 : ℝ) else
        d.averageLinkage γ A A' * d.clusterCard γ A * d.clusterCard γ A') =
          if πC A = πC A' then 0 else N A A' := fun A A' => by
      rw [averageLinkage_mul]
    rw [← Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun A' _ => hterm A A']
    exact two_mul_sum_lt (fun A A' => if πC A = πC A' then 0 else
      d.averageLinkage γ A A' * d.clusterCard γ A * d.clusterCard γ A')
      (fun A A' => by
        rw [hterm, hterm]
        by_cases h : πC A = πC A'
        · simp [h]
        · simp only [h, Ne.symm h, ↓reduceIte, hNs A A'])
      (fun A => by simp)
  have hsplit : ∀ A A', (if πC A = πC A' then (0 : ℝ) else N A A') =
      ∑ x ∈ univ.filter (fun x => γ x = A), ∑ x' ∈ univ.filter (fun x' => γ x' = A'),
        (if πC (γ x) = πC (γ x') then 0 else d.sim x x' * d.card x * d.card x') := by
    intro A A'
    split_ifs with h
    · refine (Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun x' hx' => ?_).symm
      rw [(mem_filter.mp hx).2, (mem_filter.mp hx').2]
      simp [h]
    · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun x' hx' => ?_
      rw [(mem_filter.mp hx).2, (mem_filter.mp hx').2]
      simp [h]
  have hdouble : ∑ A, ∑ A', (if πC A = πC A' then (0 : ℝ) else N A A') =
      ∑ x, ∑ x', (if πC (γ x) = πC (γ x') then 0 else d.sim x x' * d.card x * d.card x') := by
    simp only [hsplit]
    rw [← Finset.sum_fiberwise univ γ]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.sum_fiberwise univ γ _
  linarith [hl, hc, hdouble]

/-- **Bounds on the leakage of an unpacked split.** Let $d$ be a dataset with a symmetric
similarity $\mathrm{sim}$ and cardinalities $\kappa$, let $\gamma$ assign its elements to
clusters $0, \dots, K - 1$, let $t_{\mathcal C}$ be types and $\mathrm{sim}_{\mathcal C}$ a
similarity of the clusters, and let $\pi_{\mathcal C}$ split the clusters into $k$ folds. If
$\mathrm{sim}(x, x') \le \mathrm{sim}_{\mathcal C}(\gamma(x), \gamma(x'))$ whenever
$\gamma(x) \ne \gamma(x')$, as for the largest similarity between the members (single
linkage), then the leakage of the unpacked split $\pi_{\mathcal C} \circ \gamma$ is at most the
leakage of $\pi_{\mathcal C}$ on the dataset of clusters with similarity
$\mathrm{sim}_{\mathcal C}$ and cardinalities
$\kappa_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A} \kappa(x)$; if instead
$\mathrm{sim}_{\mathcal C}(\gamma(x), \gamma(x')) \le \mathrm{sim}(x, x')$ whenever
$\gamma(x) \ne \gamma(x')$, as for the smallest similarity between the members (complete
linkage), it is at least that leakage. The symmetry of the similarity is needed: the leakage
reads each pair of elements in the order of the elements, and the cluster leakage reads it in
the order of the clusters.

Source: the ATLAS roadmap page *Integer linear program for cluster-level data splitting*, whose
Expansion states that with single or complete linkage the cluster objective bounds the leakage
of the unpacked split from above or below; the form for any cluster similarity above or below
the members' similarities is derived here. -/
theorem leakage_comp_le_and_ge (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (simC : Fin K → Fin K → ℝ) (hsymm : ∀ x x', d.sim x x' = d.sim x' x)
    (πC : Fin K → Fin k) :
    ((∀ x x', γ x ≠ γ x' → d.sim x x' ≤ simC (γ x) (γ x')) →
        d.leakage (πC ∘ γ) ≤ (d.clusterDataset γ tC simC).leakage πC) ∧
      ((∀ x x', γ x ≠ γ x' → simC (γ x) (γ x') ≤ d.sim x x') →
        (d.clusterDataset γ tC simC).leakage πC ≤ d.leakage (πC ∘ γ)) := by
  have hmul : ∀ A A' : Fin K, (simC A A' * d.clusterCard γ A * d.clusterCard γ A' : ℝ) =
      ∑ x ∈ univ.filter (fun x => γ x = A), ∑ x' ∈ univ.filter (fun x' => γ x' = A'),
        simC A A' * d.card x * d.card x' := by
    intro A A'
    rw [clusterCard, clusterCard, Nat.cast_sum, Nat.cast_sum, mul_assoc, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    ring
  rw [d.leakage_comp_eq γ tC hsymm πC, leakage_clusterDataset, leakage_clusterDataset]
  constructor
  · intro hle
    refine Finset.sum_le_sum fun p hp => ?_
    have hne : p.1 ≠ p.2 := ne_of_lt (mem_filter.mp hp).2
    split_ifs
    · exact le_rfl
    · rw [averageLinkage_mul, hmul]
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun x' hx' => ?_
      have h := hle x x' (by rw [(mem_filter.mp hx).2, (mem_filter.mp hx').2]; exact hne)
      rw [(mem_filter.mp hx).2, (mem_filter.mp hx').2] at h
      have hc : (0 : ℝ) ≤ d.card x * d.card x' := by positivity
      nlinarith
  · intro hge
    refine Finset.sum_le_sum fun p hp => ?_
    have hne : p.1 ≠ p.2 := ne_of_lt (mem_filter.mp hp).2
    split_ifs
    · exact le_rfl
    · rw [averageLinkage_mul, hmul]
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun x' hx' => ?_
      have h := hge x x' (by rw [(mem_filter.mp hx).2, (mem_filter.mp hx').2]; exact hne)
      rw [(mem_filter.mp hx).2, (mem_filter.mp hx').2] at h
      have hc : (0 : ℝ) ≤ d.card x * d.card x' := by positivity
      nlinarith

/-- **Average linkage between clusters of different types.** Let $d$ be a dataset whose
similarity vanishes between elements of different entity types, let $\gamma$ assign its elements
to clusters $0, \dots, K - 1$ with $t(x) = t_{\mathcal C}(\gamma(x))$ for given cluster types
$t_{\mathcal C}$, and let $A$ and $A'$ be clusters with
$t_{\mathcal C}(A) \ne t_{\mathcal C}(A')$. Then the $\kappa$-weighted average linkage of $A$
and $A'$ is $0$.

Source: derived here. -/
theorem averageLinkage_eq_zero_of_type_ne (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (hγ : ∀ x, d.type x = tC (γ x)) (hsim : ∀ x x', d.type x ≠ d.type x' → d.sim x x' = 0)
    {A A' : Fin K} (h : tC A ≠ tC A') : d.averageLinkage γ A A' = 0 := by
  unfold averageLinkage
  rw [Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun x' hx' => ?_, zero_div]
  rw [hsim x x' (by rw [hγ, hγ, (mem_filter.mp hx).2, (mem_filter.mp hx').2]; exact h)]
  ring

private theorem averageLinkage_nonneg (γ : Fin d.size → Fin K)
    (hsymm : ∀ x x', d.sim x x' = d.sim x' x) (hsim : ∀ x x', x < x' → 0 ≤ d.sim x x')
    {A A' : Fin K} (h : A ≠ A') : 0 ≤ d.averageLinkage γ A A' := by
  unfold averageLinkage
  refine div_nonneg (Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun x' hx' => ?_)
    (by positivity)
  have hne : x ≠ x' := by
    intro hxx
    apply h
    rw [← (mem_filter.mp hx).2, ← (mem_filter.mp hx').2, hxx]
  have hs : 0 ≤ d.sim x x' := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hsim x x' hlt
    · rw [hsymm]
      exact hsim x' x hlt
  positivity

/-- **The program on clusters with the average linkage minimizes the unpacked leakage.** Let $d$
be a dataset with entity types $t(x)$, cardinalities $\kappa(x)$ and a symmetric similarity,
$\mathrm{sim}(x, x') = \mathrm{sim}(x', x)$, with $\mathrm{sim}(x, x') \ge 0$ for all elements
$x < x'$; let $\gamma$ assign its elements to clusters $0, \dots, K - 1$ with
$t(x) = t_{\mathcal C}(\gamma(x))$ for given cluster types $t_{\mathcal C}$; let
$\mathrm{sim}_{\mathcal C}$ be the $\kappa$-weighted average linkage
$\mathrm{sim}_{\mathcal C}(A, A') = \sum_{x \in A,\ x' \in A'} \mathrm{sim}(x, x')\, \kappa(x)\,
\kappa(x') / (\kappa_{\mathcal C}(A)\, \kappa_{\mathcal C}(A'))$, read as $0$ when the
denominator is $0$, where $\kappa_{\mathcal C}(A) = \sum_{x :\, \gamma(x) = A} \kappa(x)$; and fix
$k$ folds, $R$ entity types, $C$ classes, split fractions $s$ and tolerances $\epsilon$ and
$\delta$. A point $v$, with coordinates $\xi_{A,i}$ and $\zeta_{AA'}$, is an optimal point of the
DataSAIL integer linear program on clusters with similarity $\mathrm{sim}_{\mathcal C}$ if and
only if there is a split $\pi_{\mathcal C}$ of the clusters into $k$ folds whose unpacked split
$\pi_{\mathcal C} \circ \gamma$ is feasible and has leakage
$L(\pi_{\mathcal C} \circ \gamma)$ at most that of every feasible split of the elements of the
form $\pi'_{\mathcal C} \circ \gamma$, with $\xi_{A,i} = [\pi_{\mathcal C}(A) = i]$ for every
cluster $A$ and fold $i$, such that for every pair $A < A'$ the value $\zeta_{AA'}$ is $0$ or
$1$, equals $1$ when $\pi_{\mathcal C}(A) \ne \pi_{\mathcal C}(A')$, and equals
$[\pi_{\mathcal C}(A) \ne \pi_{\mathcal C}(A')]$ when
$\mathrm{sim}_{\mathcal C}(A, A')\, \kappa_{\mathcal C}(A)\, \kappa_{\mathcal C}(A') > 0$, and such
that the objective at $v$ is $L(\pi_{\mathcal C} \circ \gamma)$. The symmetry of the similarity
is needed: the leakage reads each pair of elements in the order of the elements, and the cluster
leakage reads it in the order of the clusters.

Source: derived here, for the program on clusters and the $\kappa$-weighted average linkage of
the ATLAS roadmap page *Integer linear program for cluster-level data splitting* and the average
linkage of [R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information
leakage with DataSAIL* (Methods, section "Implementation details")][joeres2025datasail]. -/
theorem isClusterILPOptimal_averageLinkage_iff (γ : Fin d.size → Fin K) (tC : Fin K → ℕ)
    (hγ : ∀ x, d.type x = tC (γ x)) (hsymm : ∀ x x', d.sim x x' = d.sim x' x)
    (hsim : ∀ x x', x < x' → 0 ≤ d.sim x x') (R C : ℕ) (s : Fin k → ℝ) (ε δ : ℝ)
    (v : ILPVariable K k → ℝ) :
    d.IsClusterILPOptimal γ tC (d.averageLinkage γ) R C s ε δ v ↔
      ∃ πC : Fin K → Fin k, (d.IsFeasibleSplit R C s ε δ (πC ∘ γ) ∧
          ∀ πC' : Fin K → Fin k, d.IsFeasibleSplit R C s ε δ (πC' ∘ γ) →
            d.leakage (πC ∘ γ) ≤ d.leakage (πC' ∘ γ)) ∧
        (∀ A i, v (.inl (A, i)) = if πC A = i then 1 else 0) ∧
        (∀ p, (v (.inr p) = 0 ∨ v (.inr p) = 1) ∧ (πC p.1.1 ≠ πC p.1.2 → v (.inr p) = 1) ∧
          (0 < d.averageLinkage γ p.1.1 p.1.2 * d.clusterCard γ p.1.1 * d.clusterCard γ p.1.2 →
            v (.inr p) = if πC p.1.1 = πC p.1.2 then 0 else 1)) ∧
        (d.clusterDataset γ tC (d.averageLinkage γ)).ilpObjective v = d.leakage (πC ∘ γ) := by
  rw [d.isClusterILPOptimal_iff γ tC _ hγ
    (fun A A' h => d.averageLinkage_nonneg γ hsymm hsim (ne_of_lt h)) R C s ε δ v]
  simp only [← d.leakage_comp_eq γ tC hsymm]

end Dataset

end Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting
