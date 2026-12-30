/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.DoCalculus
public import CSLibExt.MachineLearning.GraphicalModels.Identifiability
public import Mathlib.Data.Finset.Update
import Mathlib.Tactic.NormNum

/-!
# Transportability: selection diagrams and the transport formula

Two domains, a source `Π` where experiments were run and a target `Π*` where only observations
are available, share one causal diagram `G`. A **selection diagram** marks with a selection
arrow `S → V_i` every node whose mechanism may differ between the domains. When a set `Z` of
pre-treatment covariates is **S-admissible**, the causal effect of `X` on `Y` in the target is
the source's `z`-specific effect reweighted by the target law of `Z` (Pearl–Bareinboim 2014,
Corollary 1 and eq. (3.1)):
`P*(y | do(x)) = ∑_z P(y | do(x), z) P*(z)`.

The causal model is a Markovian finite causal Bayesian network (`BayesNet α n`, one finite value
type, nodes in a topological order); latent variables are ordinary nodes outside `X`, `Y`, `Z`.
As in `CSLibExt/MachineLearning/GraphicalModels/DoCalculus.lean`, all values are read off one
assignment: `P(y | do(x), z)` is the ratio
`marginal (b.mutilateSet X x).joint ↑(Y ∪ Z) x / marginal (b.mutilateSet X x).joint ↑Z x`.

## Main definitions

* `SelectionDiagram n`: the shared diagram `pa` and the set `sel` of nodes with a selection
  arrow (Pearl–Bareinboim 2014, Definition 4). `SelectionDiagram.toNet` is the diagram as a graph
  on `n + 1` nodes, with one selection node `S` at index `0` pointing into every node of `sel`.
* `SelectionDiagram.SAdmissible D X Y T`: `(Y ⫫ S | X, T)` in `D_{\bar X}` (Pearl–Bareinboim
  2014, Definition 8).
* `SelectionDiagram.PreTreatment D X Z`: no node of `Z` is a descendant of a node of `X` in `G`.
* `DomainPair α D`: source and target networks inducing `D`: shared parents, and equal tables at
  every node outside `sel`. `DomainPair.source`, `DomainPair.target`.
* `DomainPair.selNet M a c`: the **selection network** on `n + 1` nodes, in which node `0` is
  `S` with two values `a` (source) and `c` (target); conditioning on `S = c` gives the target and
  on `S = a` the source (Pearl–Bareinboim 2014, §4.1 and footnote 16).

## Main results

* `DomainPair.condEffect_eq_of_sAdmissible` (Pearl–Bareinboim 2014, Theorem 2): for an
  S-admissible `Z`, `P*(y | do(x), z) = P(y | do(x), z)` wherever both are defined; rule 1 of the
  do-calculus applied twice in the selection network.
* `DomainPair.transport_formula` (Pearl–Bareinboim 2014, Corollary 1 with eq. (3.1)): the
  transport formula, by rule 1 (through `condEffect_eq_of_sAdmissible`) and rule 3 of the
  do-calculus (once per domain).
* `SelectionDiagram.identifiedOn_transport`: the target effect is a function of the source
  interventional law and the target observational law on the class of domain pairs with
  overlap (Pearl–Bareinboim 2014, Definition 5 and the first clause of Corollary 1).

The rules are used as stated in `DoCalculus.lean` (`BayesNet.doCalculus_rule1`,
`BayesNet.doCalculus_rule3`); rule 2 is not needed.

## Hypotheses of the transport formula

Besides S-admissibility of `Z` and pairwise disjointness of `X`, `Y`, `Z`,
`DomainPair.transport_formula` assumes:

* `hpre` (**pre-treatment**): no node of `Z` is a descendant of a node of `X` in `G`. This is a
  hypothesis of the source: Corollary 1 asks for "a set Z of observed pretreatment covariates"
  (Pearl–Bareinboim 2014; also AAAI 2011, Corollary 1). Without it the formula is false, even for
  a `Z` that is S-admissible under both published definitions of S-admissibility.
* `hov` (**overlap**): every value `z` with `P*(z) ≠ 0` has `P(z) ≠ 0`. The source leaves this
  implicit (its formula uses `P(y | do(x), z)` on every stratum that the target weights); it is
  explicit here because division by zero is `0` in Lean, and without it the formula is false.

`CSLibExtTest/MachineLearning/GraphicalModels/TransportabilityTests.lean` has exact
counterexamples for each of the three hypotheses (S-admissibility, pre-treatment, overlap) and a
non-vacuity instance.

## Implementation notes

The selection network `DomainPair.selNet` and the parent sets `SelectionDiagram.augPa` are
adapted from the private intervention-switch network of `DoCalculus.lean` (`switchPa_r3`,
`switchNet_r3`, `switchPrior_r3`), which this file does not modify. Auxiliary lemmas re-proved
here from private lemmas of `DoCalculus.lean` are private and named `tp_aux_*`, with a docstring
naming the lemma they adapt.

## References

* J. Pearl and E. Bareinboim, *External validity: from do-calculus to transportability across
  populations*, Statistical Science 29(4) (2014), 579–595, doi:10.1214/14-STS486
  (arXiv:1503.01603): Definition 4 (selection diagram), Definition 5 (transportability),
  Definition 8 (S-admissibility), Theorem 2, Corollary 1, eq. (3.1). This is the statement
  source.
* J. Pearl and E. Bareinboim, *Transportability of causal and statistical relations: a formal
  approach*, Proceedings of AAAI-11 (2011), 247–254, doi:10.1609/aaai.v25i1.7861: Corollary 1,
  eq. (1), and its proof, eq. (6) (the original statement).
* J. Pearl, *Causal diagrams for empirical research*, Biometrika 82(4) (1995), 669–688,
  Theorem 3; J. Pearl, *Causality*, 2nd ed., Cambridge University Press (2009), Theorem 3.4.1
  (the rules of the do-calculus).
* J. Pearl, *The do-calculus revisited*, UAI 2012, arXiv:1210.4852 (background on the
  do-calculus and selection diagrams only).
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels

open Finset MetaMathlibExt.FiniteWeight
open Function (updateFinset)

variable {α : Type*}

/-! ### Selection diagrams -/

/-- A **selection diagram** (Pearl–Bareinboim 2014, Definition 4) on the nodes `0, …, n - 1`,
listed in a topological order as for `BayesNet`: the causal diagram `pa` shared by the source and
target domains, and the set `sel` of nodes that receive a selection arrow `S → V_i`. The absence
of a selection arrow at a node encodes that its mechanism is the same in both domains. A single
merged selection node pointing into every node of `sel` can only open more trails than one
selection node per node of `sel` (it adds forks through `S` between selected nodes), so
d-separation from the merged `S` implies the corresponding separation with separate selection
nodes; `SAdmissible` below is this merged-node condition, which is sufficient for the transport
formula. -/
structure SelectionDiagram (n : ℕ) where
  /-- The parents of node `k` in the shared causal diagram, among the nodes `0, …, k - 1`. -/
  pa : (k : Fin n) → Finset (Fin k)
  /-- The nodes with a selection arrow, whose mechanism may differ between the domains. -/
  sel : Finset (Fin n)

namespace SelectionDiagram

variable {n : ℕ} (D : SelectionDiagram n)

/-- Parents in the selection diagram as a graph on `n + 1` nodes: node `0` is the selection node
`S`, with no parents; node `j.succ` is node `j`, with the parents of `j` shifted by one and with
`S` as an extra parent when `j ∈ D.sel`. (Adapted from the private definition `switchPa_r3` of
`CSLibExt/MachineLearning/GraphicalModels/DoCalculus.lean`.) -/
def augPa : (k : Fin (n + 1)) → Finset (Fin k) :=
  Fin.cases (motive := fun k : Fin (n + 1) => Finset (Fin k)) ∅
    (fun j => (D.pa j).map (Fin.succEmb j.val) ∪
      (if j ∈ D.sel then {⟨0, by rw [Fin.val_succ]; exact Nat.zero_lt_succ _⟩} else ∅))

/-- A parent of `j`, shifted by one, is a parent of `j.succ` in the augmented diagram. (Adapted
from the private lemma `switchPa_r3_mem_succ` of `DoCalculus.lean`.) -/
theorem succ_mem_augPa (j : Fin n) (i : D.pa j) : Fin.succ i.1 ∈ D.augPa j.succ := by
  simp only [augPa, Fin.cases_succ]
  refine Finset.mem_union_left _ ?_
  have h1 := Finset.mem_map_of_mem (Fin.succEmb j.val) i.2
  rwa [Fin.coe_succEmb] at h1

/-- The selection node `0` is a parent of `j.succ` in the augmented diagram when `j ∈ D.sel`.
(Adapted from the private lemma `switchPa_r3_mem_zero` of `DoCalculus.lean`.) -/
theorem zero_mem_augPa (j : Fin n) (hj : j ∈ D.sel) (h0 : 0 < j.succ.val) :
    (⟨0, h0⟩ : Fin j.succ) ∈ D.augPa j.succ := by
  simp only [augPa, Fin.cases_succ]
  rw [ite_eq_left hj]
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- The selection diagram as a graph on `n + 1` nodes, with the selection node `S` at index `0`
and node `j` of `D` at index `j.succ`. Only its parents enter d-separation; the tables are point
masses on `Unit`. -/
noncomputable def toNet : BayesNet Unit (n + 1) :=
  ⟨D.augPa, fun _ _ => Convexity.StdSimplex.single ()⟩

/-- The shared causal diagram `G` as a graph on `n` nodes (point-mass tables on `Unit`). -/
noncomputable def graph : BayesNet Unit n :=
  ⟨D.pa, fun _ _ => Convexity.StdSimplex.single ()⟩

/-- **S-admissibility** (Pearl–Bareinboim 2014, Definition 8): a set `T` is S-admissible for the
effect of `X` on `Y` when `(Y ⫫ S | X, T)` holds in `D_{\bar X}`, the selection diagram with the
arrows into `X` removed. In `D.toNet` the node `j` of `D` is `j.succ` and `S` is `0`. -/
def SAdmissible (X Y T : Finset (Fin n)) : Prop :=
  (D.toNet.mutilateSet (X.map (Fin.succEmb n)) fun _ => ()).DSeparated
    ((Y.map (Fin.succEmb n) : Finset (Fin (n + 1))) : Set (Fin (n + 1)))
    (({0} : Finset (Fin (n + 1))) : Set (Fin (n + 1)))
    ((X.map (Fin.succEmb n) ∪ T.map (Fin.succEmb n) : Finset (Fin (n + 1))) :
      Set (Fin (n + 1)))

/-- `Z` consists of **pre-treatment covariates** for the treatment `X` (Pearl–Bareinboim 2014,
Corollary 1): no node of `Z` is a descendant of a node of `X` in the causal diagram `G`. -/
def PreTreatment (X Z : Finset (Fin n)) : Prop :=
  ∀ k ∈ X, ∀ z ∈ Z, ¬D.graph.IsDescendant k z

end SelectionDiagram

/-! ### Pairs of domains -/

/-- A pair of causal Bayesian networks, the source domain `Π` (tables `cpt`) and the target
domain `Π*` (tables `cpt'`), that **induces** the selection diagram `D` (Pearl–Bareinboim 2014,
Definition 4, for Markovian networks): both have the parents `D.pa`, and every node without a
selection arrow has the same mechanism, its table, in both domains. -/
structure DomainPair (α : Type*) {n : ℕ} (D : SelectionDiagram n) where
  /-- The tables of the source domain `Π`. -/
  cpt : (k : Fin n) → (D.pa k → α) → Convexity.StdSimplex ℝ α
  /-- The tables of the target domain `Π*`. -/
  cpt' : (k : Fin n) → (D.pa k → α) → Convexity.StdSimplex ℝ α
  /-- A node without a selection arrow has the same table in both domains. -/
  cpt'_eq : ∀ k, k ∉ D.sel → cpt' k = cpt k

namespace DomainPair

variable {n : ℕ} {D : SelectionDiagram n}

/-- The source domain `Π` as a causal Bayesian network. -/
def source (M : DomainPair α D) : BayesNet α n := ⟨D.pa, M.cpt⟩

/-- The target domain `Π*` as a causal Bayesian network. -/
def target (M : DomainPair α D) : BayesNet α n := ⟨D.pa, M.cpt'⟩

end DomainPair

/-- The prior of the selection node: weight `1/2` on `a` and weight `1/2` on `c`. (Adapted from
the private definition `switchPrior_r3` of `DoCalculus.lean`.) -/
noncomputable def selPrior (a c : α) : Convexity.StdSimplex ℝ α :=
  Convexity.StdSimplex.duple a c (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)

namespace DomainPair

variable {n : ℕ} {D : SelectionDiagram n}

/-- The **selection network** of a domain pair on `n + 1` nodes: node `0` is the selection node
`S` with prior `selPrior a c`; node `j.succ` has the target table of `j` when `j ∈ D.sel` and
`S = c`, and the source table of `j` otherwise. For `a ≠ c`, conditioning on `S = c` gives the
target and on `S = a` the source (Pearl–Bareinboim 2014, §4.1 and footnote 16); if `a = c` the
`S = c` branch is selected at every selected node and the network does not encode the source,
so every bridge lemma below assumes `a ≠ c`. Its graph is that of `D.toNet`. (Adapted from the
private definition `switchNet_r3` of `DoCalculus.lean`.) -/
noncomputable def selNet [DecidableEq α] (M : DomainPair α D) (a c : α) :
    BayesNet α (n + 1) where
  pa := D.augPa
  cpt := Fin.cases (motive := fun k : Fin (n + 1) =>
      (D.augPa k → α) → Convexity.StdSimplex ℝ α)
    (fun _ => selPrior a c)
    (fun j u =>
      if hj : j ∈ D.sel then
        if u ⟨⟨0, by rw [Fin.val_succ]; exact Nat.zero_lt_succ _⟩,
            D.zero_mem_augPa j hj _⟩ = c then
          M.cpt' j fun i => u ⟨Fin.succ i.1, D.succ_mem_augPa j i⟩
        else M.cpt j fun i => u ⟨Fin.succ i.1, D.succ_mem_augPa j i⟩
      else M.cpt j fun i => u ⟨Fin.succ i.1, D.succ_mem_augPa j i⟩)

end DomainPair

/-! ### Stage S1: graph lemmas -/

namespace BayesNet

/-- An intervention reads its values only on the intervened set. -/
theorem mutilateSet_congr [Nonempty α] {n : ℕ} (b : BayesNet α n) (W : Finset (Fin n))
    {w w' : Fin n → α} (h : ∀ j ∈ W, w j = w' j) : b.mutilateSet W w = b.mutilateSet W w' := by
  cases b with
  | mk pa cpt =>
    simp only [mutilateSet]
    congr 1
    funext j z
    by_cases hj : j ∈ W
    · simp [hj, h j hj]
    · simp [hj]

/-- d-separation depends only on the parent sets of a network. -/
theorem dSeparated_congr_pa {β : Type*} {m : ℕ} (b : BayesNet α m) (b' : BayesNet β m)
    (h : b.pa = b'.pa) {A B C : Set (Fin m)} : b.DSeparated A B C ↔ b'.DSeparated A B C := by
  obtain ⟨pa, cpt⟩ := b
  obtain ⟨pa', cpt'⟩ := b'
  obtain rfl : pa = pa' := h
  rfl

/-- If no node of `Z` is a descendant of a node of `X`, then `∅` d-separates `Z` from `X` in
`G_{\bar X}` (the graph of `b.mutilateSet X w`): on a path from `z ∈ Z` to `k ∈ X` no arrow enters
`k`, and the path is not directed from `k` to `z`, so it has a collider, blocked by `∅`. This is
the d-separation hypothesis of rule 3 for `P(z | do(x)) = P(z)`. -/
theorem dSeparated_mutilateSet_of_not_isDescendant [Nonempty α] {n : ℕ} (b : BayesNet α n)
    {X Z : Finset (Fin n)} (w : Fin n → α) (h : ∀ k ∈ X, ∀ z ∈ Z, ¬b.IsDescendant k z) :
    (b.mutilateSet X w).DSeparated (Z : Set (Fin n)) (X : Set (Fin n))
      ((∅ : Finset (Fin n)) : Set (Fin n)) := by
  -- Work on one fixed graph for all intervention values.
  obtain ⟨a⟩ := ‹Nonempty α›
  let G := b.mutilateSet X fun _ => a
  refine (G.dSeparated_congr_pa (b.mutilateSet X w) rfl).mp ?_
  have edge : ∀ {i j}, G.Edge i j → b.Edge i j ∧ j ∉ X :=
    fun {_ _} => (b.edge_mutilateSet_iff X (fun _ => a)).mp
  -- Starting at the endpoint in X, each edge of an unblocked path must point away from it.
  have walkBack : ∀ y ∈ X, ∀ (l : List (Fin n)) (x : Fin n), (x :: l).IsChain G.Adj →
      (x :: l).getLast? = some y → ¬G.PathBlocked ∅ (x :: l) →
        b.IsDescendant y x ∧ ∀ x' ∈ l.head?, G.Edge x' x := by
    intro y hy l
    induction l with
    | nil =>
      intro x _ hl _
      obtain rfl : x = y := by simpa using hl
      exact ⟨.refl, by simp⟩
    | cons x' l ih =>
      intro x hc hl hnb
      obtain ⟨hadj, hc'⟩ := List.isChain_cons_cons.1 hc
      obtain ⟨hd, hx'⟩ := ih x' hc' (by simpa using hl) fun ⟨i, hi, hb⟩ =>
        hnb ⟨i + 1, Nat.succ_lt_succ hi, hb⟩
      -- An arrow into x' would enter X at the endpoint or form a collider inside the path.
      have he : G.Edge x' x := hadj.resolve_left fun hf => by
        cases l with
        | nil =>
          obtain rfl : x' = y := by simpa using hl
          exact (edge hf).2 hy
        | cons x'' l => exact hnb ⟨0, by simp, Or.inl ⟨hf, hx' x'' rfl, by simp⟩⟩
      exact ⟨hd.tail (edge he).1, by simpa using he⟩
  rintro x hx y hy p ⟨-, hc, hh, hl⟩
  cases p with
  | nil => simp at hh
  | cons x' l =>
    obtain rfl : x' = x := by simpa using hh
    by_contra hnb
    exact h y hy x' hx (walkBack y hy l x' hc hl (by simpa using hnb)).1

end BayesNet

namespace DomainPair

variable {n : ℕ} {D : SelectionDiagram n}

/-- The source network has the descendant relation of the shared diagram. -/
theorem isDescendant_source (M : DomainPair α D) :
    M.source.IsDescendant = D.graph.IsDescendant := by
  rfl

/-- The target network has the descendant relation of the shared diagram. -/
theorem isDescendant_target (M : DomainPair α D) :
    M.target.IsDescendant = D.graph.IsDescendant := by
  rfl

/-- S-admissibility transfers to the selection network: if `Z` is S-admissible for the effect of
`X` on `Y`, then `(Y ⫫ S | X, Z)` holds in the selection network with the arrows into `X`
removed, for every intervention value. This is the d-separation hypothesis of rule 1 for
`P(y | do(x), z, s) = P(y | do(x), z)`. -/
theorem selNet_dSeparated_of_sAdmissible [DecidableEq α] [Nonempty α] (M : DomainPair α D)
    (a c : α) {X Y Z : Finset (Fin n)} (w : Fin (n + 1) → α) (h : D.SAdmissible X Y Z) :
    ((M.selNet a c).mutilateSet (X.map (Fin.succEmb n)) w).DSeparated
      ((Y.map (Fin.succEmb n) : Finset (Fin (n + 1))) : Set (Fin (n + 1)))
      (({0} : Finset (Fin (n + 1))) : Set (Fin (n + 1)))
      ((X.map (Fin.succEmb n) ∪ Z.map (Fin.succEmb n) : Finset (Fin (n + 1))) :
        Set (Fin (n + 1))) := by
  have hpa : (D.toNet.mutilateSet (X.map (Fin.succEmb n)) fun _ => ()).pa =
      ((M.selNet a c).mutilateSet (X.map (Fin.succEmb n)) w).pa := rfl
  exact (BayesNet.dSeparated_congr_pa _ _ hpa).mp h

end DomainPair

/-! ### Stage S2: the selection-network bridge -/

/-- For `a ≠ c`, the selection prior gives weight `1/2` to `a`. -/
theorem selPrior_weights_left {a c : α} (h : a ≠ c) : (selPrior a c).weights a = 1 / 2 := by
  unfold selPrior
  rw [Convexity.StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne h]
  norm_num

/-- For `a ≠ c`, the selection prior gives weight `1/2` to `c`. -/
theorem selPrior_weights_right {a c : α} (h : a ≠ c) : (selPrior a c).weights c = 1 / 2 := by
  unfold selPrior
  rw [Convexity.StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (Ne.symm h)]
  norm_num

/-- The selection prior gives positive weight to `a`. (Adapted from the private lemma
`switchPrior_r3_weights_left_pos` of `DoCalculus.lean`.) -/
theorem selPrior_weights_left_pos (a c : α) : 0 < (selPrior a c).weights a := by
  unfold selPrior
  rw [Convexity.StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.single_eq_same]
  by_cases h : a = c
  · subst h
    rw [Finsupp.single_eq_same]
    norm_num
  · rw [Finsupp.single_eq_of_ne h]
    norm_num

/-- The selection prior gives positive weight to `c`. (Adapted from the private lemma
`switchPrior_r3_weights_right_pos` of `DoCalculus.lean`.) -/
theorem selPrior_weights_right_pos (a c : α) : 0 < (selPrior a c).weights c := by
  unfold selPrior
  rw [Convexity.StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.single_eq_same]
  by_cases h : c = a
  · subst h
    rw [Finsupp.single_eq_same]
    norm_num
  · rw [Finsupp.single_eq_of_ne h]
    norm_num

namespace DomainPair

variable {n : ℕ} {D : SelectionDiagram n}

/-- The factor of node `0` of the selection network. (Adapted from the private lemma
`switchNet_r3_factor_zero` of `DoCalculus.lean`.) -/
private theorem tp_aux_selNet_factor_zero [DecidableEq α] (M : DomainPair α D)
    (a c : α) (v : Fin (n + 1) → α) :
    ((M.selNet a c).cpt 0 ((M.selNet a c).paVal 0 v)).weights (v 0) =
      (selPrior a c).weights (v 0) := by
  simp only [DomainPair.selNet]
  rw [Fin.cases_zero]

/-- The factor of node `j.succ` of the selection network: the target table of `j` when
`j ∈ D.sel` and `S = c`, the source table otherwise. (Adapted from the private lemma
`switchNet_r3_factor_succ` of `DoCalculus.lean`.) -/
private theorem tp_aux_selNet_factor_succ [DecidableEq α] (M : DomainPair α D)
    (a c : α) (v : Fin (n + 1) → α) (j : Fin n) :
    ((M.selNet a c).cpt j.succ ((M.selNet a c).paVal j.succ v)).weights (v j.succ) =
      if j ∈ D.sel ∧ v 0 = c then
        (M.cpt' j (M.target.paVal j (Fin.tail v))).weights (v j.succ)
      else (M.cpt j (M.source.paVal j (Fin.tail v))).weights (v j.succ) := by
  simp only [DomainPair.selNet, Fin.cases_succ]
  by_cases hj : j ∈ D.sel
  · simp only [hj, dite_true, true_and]
    rw [apply_ite (fun d : Convexity.StdSimplex ℝ α => d.weights (v j.succ))]
    rfl
  · rw [dite_eq_right hj, ite_eq_right (fun h => hj h.1)]
    rfl

/-- **The selection network under an intervention**: with the arrows into `X` removed, the joint
of the selection network at `(g, u)` is the prior weight of `g` times the target joint under
`do(X = v)` when `g = c`, and the source joint otherwise. (Adapted from the private lemma
`switchNet_r3_joint_cons` of `DoCalculus.lean`.) -/
theorem selNet_mutilateSet_joint_cons [DecidableEq α] [Nonempty α] (M : DomainPair α D)
    (a c : α) (X : Finset (Fin n)) (f g : α) (v u : Fin n → α) :
    ((M.selNet a c).mutilateSet (X.map (Fin.succEmb n)) (Fin.cons f v)).joint (Fin.cons g u) =
      (selPrior a c).weights g *
        (if g = c then (M.target.mutilateSet X v).joint u
          else (M.source.mutilateSet X v).joint u) := by
  have hmem : ∀ j : Fin n, j.succ ∈ X.map (Fin.succEmb n) ↔ j ∈ X :=
    fun _ => Finset.mem_map' (Fin.succEmb n)
  rw [BayesNet.joint_mutilateSet, Fin.prod_univ_succ, ite_eq_right (by simp),
    tp_aux_selNet_factor_zero, Fin.cons_zero]
  congr 1
  split_ifs with hgc <;> rw [BayesNet.joint_mutilateSet] <;>
    refine Finset.prod_congr rfl fun j _ => ?_ <;> rw [tp_aux_selNet_factor_succ] <;>
    simp only [hmem, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, hgc, and_true, and_false,
      ite_false]
  · by_cases hjS : j ∈ D.sel
    · rw [ite_eq_left hjS]
      rfl
    · rw [ite_eq_right hjS, ← M.cpt'_eq j hjS]
      rfl
  · rfl

/-- **Marginals of the selection network under an intervention**: the marginal over `S` and the
shifted nodes of `U` at `(g, u)` is the prior weight of `g` times the marginal over `U` of the
target under `do(X = v)` when `g = c`, and of the source otherwise. (Adapted from the private
lemma `switchNet_r3_marginal_cons` of `DoCalculus.lean`.) -/
theorem selNet_mutilateSet_marginal_cons [Fintype α] [DecidableEq α] [Nonempty α]
    (M : DomainPair α D) (a c : α) (X U : Finset (Fin n)) (f g : α) (v u : Fin n → α) :
    marginal ((M.selNet a c).mutilateSet (X.map (Fin.succEmb n)) (Fin.cons f v)).joint
        ((insert 0 (U.map (Fin.succEmb n)) : Finset (Fin (n + 1))) : Set (Fin (n + 1)))
        (Fin.cons g u) =
      (selPrior a c).weights g *
        (if g = c then marginal (M.target.mutilateSet X v).joint ↑U u
          else marginal (M.source.mutilateSet X v).joint ↑U u) := by
  have hmem : ∀ (g' : α) (z : Fin n → α), (∀ i ∈ insert 0 (U.map (Fin.succEmb n)),
      (Fin.cons g' z : Fin (n + 1) → α) i = (Fin.cons g u : Fin (n + 1) → α) i) ↔
        g' = g ∧ ∀ j ∈ U, z j = u j := by simp
  rw [marginal_coe, Finset.sum_filter, ← (Fin.consEquiv fun _ => α).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, hmem, selNet_mutilateSet_joint_cons, ite_and]
  rw [Finset.sum_eq_single g (fun g' _ h => by simp [h]) (by simp)]
  by_cases hgc : g = c <;> simp [hgc, marginal_coe, Finset.sum_filter, Finset.mul_sum]

end DomainPair

/-! ### Stage S3: the do-calculus derivation -/

/-- Summing out `Z`: for `Y` disjoint from `Z`, the marginal over `Y` at `x` is the sum over the
values `z` of `Z` of the marginal over `Y ∪ Z` at the assignment equal to `z` on `Z` and to `x`
elsewhere. -/
theorem marginal_eq_sum_updateFinset [Fintype α] {n : ℕ} (P : (Fin n → α) → ℝ)
    {Y Z : Finset (Fin n)} (hYZ : Disjoint Y Z) (x : Fin n → α) :
    marginal P ↑Y x = ∑ z : Z → α, marginal P ↑(Y ∪ Z) (updateFinset x Z z) := by
  classical
  simp only [marginal_coe]
  rw [← Finset.sum_fiberwise _ fun (x' : Fin n → α) (j : Z) => x' j]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext x'
  have hY : ∀ i ∈ Y, updateFinset x Z z i = x i := fun i hi =>
    dite_eq_right (Finset.disjoint_left.1 hYZ hi)
  have hZ : ((fun j : Z => x' j) = z) ↔ ∀ i ∈ Z, x' i = updateFinset x Z z i := by
    simp +contextual [funext_iff, updateFinset]
  simp +contextual [hZ, hY, or_imp, forall_and]

namespace BayesNet

/-- **Intervening does not change the law of pre-treatment covariates**: if no node of `Z` is a
descendant of a node of `X`, then `P(z | do(x)) = P(z)`. By rule 3 of the do-calculus
(`doCalculus_rule3` with `X := ∅`, `Y := Z`, `Z := X`, `W := ∅`), whose d-separation hypothesis
is `dSeparated_mutilateSet_of_not_isDescendant`. -/
theorem marginal_mutilateSet_of_preTreatment [Fintype α] [Nonempty α] {n : ℕ}
    (b : BayesNet α n) {X Z : Finset (Fin n)} (x : Fin n → α) (hXZ : Disjoint X Z)
    (h : ∀ k ∈ X, ∀ z ∈ Z, ¬b.IsDescendant k z) :
    marginal (b.mutilateSet X x).joint ↑Z x = marginal b.joint ↑Z x := by
  classical
  have h1 : ∀ c : BayesNet α n, marginal c.joint ↑(∅ : Finset (Fin n)) x = 1 := fun c => by
    rw [marginal_coe]
    simpa using c.sum_joint
  have h3 := b.doCalculus_rule3 (X := ∅) (Y := Z) (Z := X) (W := ∅) x
    (by simp) (by simp) (by simp) hXZ.symm (by simp) (by simp) X (by simp)
    (by simpa only [Finset.empty_union] using b.dSeparated_mutilateSet_of_not_isDescendant x h)
    (by rw [h1]; exact one_ne_zero) (by rw [h1]; exact one_ne_zero)
  simpa only [Finset.empty_union, Finset.union_empty, b.joint_mutilateSet_empty x, h1, div_one]
    using h3

end BayesNet

namespace DomainPair

variable {n : ℕ} {D : SelectionDiagram n}

/-- A domain pair over a type with at most one value has equal target and source. -/
private theorem tp_aux_target_eq_source_of_subsingleton [Subsingleton α] (M : DomainPair α D) :
    M.target = M.source :=
  congrArg (BayesNet.mk D.pa) (Subsingleton.elim M.cpt' M.cpt)

/-- A marginal of the intervened selection network over shifted nodes does not depend on the
value of `S` in the intervention and query assignment. (Adapted from the private lemma
`switch_marginal_cons_eq_r3` of `DoCalculus.lean`.) -/
private theorem tp_aux_selNet_rule1_rhs_eq [Fintype α] [DecidableEq α] [Nonempty α]
    (M : DomainPair α D) (a c : α) (X U : Finset (Fin n)) (f g : α) (v : Fin n → α) :
    marginal ((M.selNet a c).mutilateSet (X.map (Fin.succEmb n)) (Fin.cons f v)).joint
        ↑(U.map (Fin.succEmb n)) (Fin.cons f v) =
      marginal ((M.selNet a c).mutilateSet (X.map (Fin.succEmb n)) (Fin.cons g v)).joint
        ↑(U.map (Fin.succEmb n)) (Fin.cons g v) := by
  have hcons : ∀ (i : Fin n), (Fin.cons f v : Fin (n + 1) → α) (Fin.succEmb n i) =
      (Fin.cons g v : Fin (n + 1) → α) (Fin.succEmb n i) := by
    intro i
    simp only [Fin.coe_succEmb, Fin.cons_succ]
  have hnet : (M.selNet a c).mutilateSet (X.map (Fin.succEmb n)) (Fin.cons f v) =
      (M.selNet a c).mutilateSet (X.map (Fin.succEmb n)) (Fin.cons g v) := by
    apply BayesNet.mutilateSet_congr
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact hcons i
  rw [hnet]
  apply marginal_congr_of_eqOn
  intro i hi
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
  exact hcons k

/-- **Rule 1 in the selection network at `S = g`** for a finite, nonempty value type `α` with
decidable equality, distinct values `a` and `c`, and `g ∈ {a, c}`: if `X`, `Y`, `Z` are
pairwise disjoint, `Z` is S-admissible for the effect of `X` on `Y`, and the target and
source `Z`-marginals under `do(X = v)` at `v` are nonzero, then the conditional of the shifted `Y`
given the shifted `Z` in the selection network under `do(X = v)`, read off `Fin.cons g v`, is the
target conditional `P*(y | do(x), z)` when `g = c` and the source conditional `P(y | do(x), z)`
otherwise: rule 1 drops `S = g` from the conditioning set. -/
private theorem tp_aux_selNet_rule1_at [Fintype α] [DecidableEq α] [Nonempty α]
    (M : DomainPair α D) (a c : α) (hac : a ≠ c) {X Y Z : Finset (Fin n)} (v : Fin n → α)
    {g : α} (hg : g = a ∨ g = c) (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (hadm : D.SAdmissible X Y Z)
    (hT : marginal (M.target.mutilateSet X v).joint ↑Z v ≠ 0)
    (hS : marginal (M.source.mutilateSet X v).joint ↑Z v ≠ 0) :
    marginal ((M.selNet a c).mutilateSet (X.map (Fin.succEmb n)) (Fin.cons g v)).joint
          ↑(Y.map (Fin.succEmb n) ∪ Z.map (Fin.succEmb n)) (Fin.cons g v) /
        marginal ((M.selNet a c).mutilateSet (X.map (Fin.succEmb n)) (Fin.cons g v)).joint
          ↑(Z.map (Fin.succEmb n)) (Fin.cons g v) =
      if g = c then
        marginal (M.target.mutilateSet X v).joint ↑(Y ∪ Z) v /
          marginal (M.target.mutilateSet X v).joint ↑Z v
      else
        marginal (M.source.mutilateSet X v).joint ↑(Y ∪ Z) v /
          marginal (M.source.mutilateSet X v).joint ↑Z v := by
  have hw : (selPrior a c).weights g ≠ 0 := by
    rcases hg with rfl | rfl <;> simp [selPrior_weights_left hac, selPrior_weights_right hac]
  have hzw : marginal ((M.selNet a c).mutilateSet (X.map (Fin.succEmb n)) (Fin.cons g v)).joint
      ↑({0} ∪ Z.map (Fin.succEmb n)) (Fin.cons g v) ≠ 0 := by
    rw [← Finset.insert_eq, selNet_mutilateSet_marginal_cons]
    exact mul_ne_zero hw (by split_ifs <;> assumption)
  refine ((M.selNet a c).doCalculus_rule1 (Fin.cons g v)
    ((Finset.disjoint_map _).mpr hXY) (by simp) ((Finset.disjoint_map _).mpr hXZ) (by simp)
    ((Finset.disjoint_map _).mpr hYZ) (by simp)
    (M.selNet_dSeparated_of_sAdmissible a c (Fin.cons g v) hadm) hzw ?_).symm.trans ?_
  · intro h0
    apply hzw
    exact le_antisymm (h0 ▸ marginal_le_of_subset (fun x => Chain.joint_nonneg _ _ x)
      Finset.subset_union_right _) (marginal_nonneg (fun x => Chain.joint_nonneg _ _ x) _ _)
  · have hnum : Y.map (Fin.succEmb n) ∪ {0} ∪ Z.map (Fin.succEmb n) =
        insert 0 ((Y ∪ Z).map (Fin.succEmb n)) := by
      rw [Finset.map_union, Finset.insert_eq]
      ac_rfl
    rw [hnum, ← Finset.insert_eq, selNet_mutilateSet_marginal_cons,
      selNet_mutilateSet_marginal_cons, mul_div_mul_left _ _ hw]
    split_ifs <;> rfl

/-- **z-specific transportability** (Pearl–Bareinboim 2014, Theorem 2): if `Z` is S-admissible
for the effect of `X` on `Y`, then `P*(y | do(x), z) = P(y | do(x), z)` wherever both
conditionals are defined. Proof: rule 1 of the do-calculus (`doCalculus_rule1`) in the selection
network at `S = c` and at `S = a`. -/
theorem condEffect_eq_of_sAdmissible [Fintype α] [Nonempty α] (M : DomainPair α D)
    {X Y Z : Finset (Fin n)} (v : Fin n → α) (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (hadm : D.SAdmissible X Y Z)
    (hT : marginal (M.target.mutilateSet X v).joint ↑Z v ≠ 0)
    (hS : marginal (M.source.mutilateSet X v).joint ↑Z v ≠ 0) :
    marginal (M.target.mutilateSet X v).joint ↑(Y ∪ Z) v /
        marginal (M.target.mutilateSet X v).joint ↑Z v =
      marginal (M.source.mutilateSet X v).joint ↑(Y ∪ Z) v /
        marginal (M.source.mutilateSet X v).joint ↑Z v := by
  classical
  rcases subsingleton_or_nontrivial α with hα | hα
  · rw [tp_aux_target_eq_source_of_subsingleton M]
  obtain ⟨a, c, hac⟩ := exists_pair_ne α
  have hc := tp_aux_selNet_rule1_at M a c hac v (Or.inr rfl) hXY hXZ hYZ hadm hT hS
  have ha := tp_aux_selNet_rule1_at M a c hac v (Or.inl rfl) hXY hXZ hYZ hadm hT hS
  rw [ite_eq_left rfl] at hc
  rw [ite_eq_right hac] at ha
  rw [← hc, ← ha, ← Finset.map_union, tp_aux_selNet_rule1_rhs_eq M a c X (Y ∪ Z) c a v,
    tp_aux_selNet_rule1_rhs_eq M a c X Z c a v]

/-- **The transport formula** (Pearl–Bareinboim 2014, Corollary 1 with eq. (3.1); AAAI 2011,
Corollary 1 with eqs. (1) and (6)): let `D` be a selection diagram, `M` a pair of domains inducing
it, and `X`, `Y`, `Z` pairwise disjoint sets of nodes such that `Z` is S-admissible for the
effect of `X` on `Y` (`hadm`), `Z` consists of pre-treatment covariates (`hpre`), and every value
of `Z` with positive target probability has positive source probability (`hov`). Then
`P*(y | do(x)) = ∑_z P(y | do(x), z) P*(z)`, with `y` and the intervention values read off `x`.
The hypotheses `hpre` and `hov` are the source's (see the module documentation); neither can be
dropped. -/
theorem transport_formula [Fintype α] [Nonempty α] (M : DomainPair α D)
    {X Y Z : Finset (Fin n)} (x : Fin n → α) (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (hadm : D.SAdmissible X Y Z) (hpre : D.PreTreatment X Z)
    (hov : ∀ z : Z → α, marginal M.target.joint ↑Z (updateFinset x Z z) ≠ 0 →
      marginal M.source.joint ↑Z (updateFinset x Z z) ≠ 0) :
    marginal (M.target.mutilateSet X x).joint ↑Y x =
      ∑ z : Z → α,
        marginal (M.source.mutilateSet X x).joint ↑(Y ∪ Z) (updateFinset x Z z) /
            marginal (M.source.mutilateSet X x).joint ↑Z (updateFinset x Z z) *
          marginal M.target.joint ↑Z (updateFinset x Z z) := by
  classical
  rw [marginal_eq_sum_updateFinset _ hYZ x]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hX : ∀ j ∈ X, x j = updateFinset x Z z j := fun j hj =>
    (show updateFinset x Z z j = x j from dite_eq_right (Finset.disjoint_left.1 hXZ hj)).symm
  rw [M.target.mutilateSet_congr X hX, M.source.mutilateSet_congr X hX]
  specialize hov z
  generalize updateFinset x Z z = x' at hov ⊢
  have eT := M.target.marginal_mutilateSet_of_preTreatment x' hXZ hpre
  rw [← eT, ← M.source.marginal_mutilateSet_of_preTreatment x' hXZ hpre] at hov
  rw [← eT]
  by_cases hT : marginal (M.target.mutilateSet X x').joint ↑Z x' = 0
  · rw [hT, mul_zero]
    exact le_antisymm (hT ▸ marginal_le_of_subset (fun t => Chain.joint_nonneg _ _ t)
      Finset.subset_union_right _) (marginal_nonneg (fun t => Chain.joint_nonneg _ _ t) _ _)
  · rw [← M.condEffect_eq_of_sAdmissible x' hXY hXZ hYZ hadm hT (hov hT), div_mul_cancel₀ _ hT]

end DomainPair

namespace SelectionDiagram

variable {n : ℕ} (D : SelectionDiagram n)

/-- **The target effect is transportable** (Pearl–Bareinboim 2014, Definition 5 and the first
clause of Corollary 1): under the hypotheses of `DomainPair.transport_formula` on `D`, the target
effect `P*(y | do(x))` is determined by exactly the quantities the formula consumes: the source
interventional marginals on `Y ∪ Z` and on `Z` at each `z`, and the target observational
`Z`-marginal at each `z` — not by the complete joints, so latent coordinates outside `X`, `Y`
and `Z` are never compared. The class is the domain pairs inducing `D` with overlap. -/
theorem identifiedOn_transport [Fintype α] [Nonempty α] {X Y Z : Finset (Fin n)}
    (x : Fin n → α) (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hadm : D.SAdmissible X Y Z) (hpre : D.PreTreatment X Z) :
    IdentifiedOn
      {M : DomainPair α D | ∀ z : Z → α, marginal M.target.joint ↑Z (updateFinset x Z z) ≠ 0 →
        marginal M.source.joint ↑Z (updateFinset x Z z) ≠ 0}
      (fun M => ((fun z : Z → α => (marginal (M.source.mutilateSet X x).joint ↑(Y ∪ Z)
            (updateFinset x Z z),
          marginal (M.source.mutilateSet X x).joint ↑Z (updateFinset x Z z))),
        fun z : Z → α => marginal M.target.joint ↑Z (updateFinset x Z z)))
      (fun M => marginal (M.target.mutilateSet X x).joint ↑Y x) := by
  refine IdentifiedOn.of_eq_comp
    (F := fun p : ((Z → α) → ℝ × ℝ) × ((Z → α) → ℝ) =>
      ∑ z : Z → α, (p.1 z).1 / (p.1 z).2 * p.2 z) (fun M hM => ?_)
  exact M.transport_formula x hXY hXZ hYZ hadm hpre hM

end SelectionDiagram

end Cslib.MachineLearning.GraphicalModels
