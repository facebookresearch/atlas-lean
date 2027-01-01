/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.PlaceTransitionNet
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
import Mathlib.Tactic.Ring

/-!
# Splitting the disease rate equations of an epidemic Petri net

The compartments of an epidemic model are the places of a Petri net, and its transitions have
mass-action rates. When the transitions are sorted into Kermack–McKendrick modules, the rate
equation of each disease compartment is the difference of a sum over the infection-process
transitions and a sum over the infection-module transitions.

## Main results

* `Domains.Biology.Epidemiology.petriNet_diseaseRate_eq_sub`
-/

public section

namespace Domains.Biology.Epidemiology

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- **Splitting of Petri net disease rate equations.** Let a Petri net have finitely many
compartments $x_p$ and finitely many transitions $z_j$ with real rates $r_j$. Let $m_{pj}$ be the
number of arrows from $x_p$ to $z_j$ and $n_{pj}$ the number of arrows from $z_j$ to $x_p$. The rate
(mass-action) equation of $x_i$ is
$x_i' = \sum_j r_j (n_{ij} - m_{ij}) \prod_p x_p^{m_{pj}}$.

Fix a set $S_I$ of disease compartments and sets $T_S$, $T_{IP}$ of transitions, and let $T_I$ be
the set of all transitions outside $T_S$ and $T_{IP}$ that have an input from $S_I$. Suppose that:

* no arrow joins $S_I$ and $T_S$ in either direction, and no arrow goes from a compartment outside
  $S_I$ to a transition in $T_I$ (condition (G1));
* every transition with an arrow into $S_I$ lies in $T_{IP}$ or $T_I$ (the covering condition).

Then at every real state $x$ the right-hand side of the rate equation of each disease compartment
$x_i \in S_I$ is $\mathcal{F}_i - \mathcal{V}_i$ with

$$\mathcal{F}_i = \sum_{z_j \in T_{IP}} r_j (n_{ij} - m_{ij}) \prod_p x_p^{m_{pj}}, \qquad
\mathcal{V}_i = \sum_{z_j \in T_I} r_j (m_{ij} - n_{ij}) \prod_{x_p \in S_I} x_p^{m_{pj}}.$$

The rates need not be positive, and $T_S$ and $T_{IP}$ need not be disjoint. The covering condition
is not in the source's Lemma 1; it is added here.

Source: C. Segovia, *Petri nets in epidemiology*, Journal of Mathematical Biology 91 (2025) 40,
doi:10.1007/s00285-025-02272-3, Definition 2 (Section 4.1), Lemma 1, Section 4.1, (20). -/
theorem petriNet_diseaseRate_eq_sub {P T : Type*} [Fintype P] [Fintype T]
    (N : Cslib.PlaceTransitionNet P T) (r : T → ℝ) (SI : Finset P) (TS TIP TI : Finset T)
    (hTI : ∀ j, j ∈ TI ↔ j ∉ TS ∧ j ∉ TIP ∧ ∃ p ∈ SI, N.input p j ≠ 0)
    (hG1 : (∀ p ∈ SI, ∀ j ∈ TS, N.input p j = 0 ∧ N.output j p = 0) ∧
      ∀ p ∉ SI, ∀ j ∈ TI, N.input p j = 0)
    (hcover : ∀ j, (∃ p ∈ SI, N.output j p ≠ 0) → j ∈ TIP ∨ j ∈ TI)
    (x : P → ℝ) {i : P} (hi : i ∈ SI) :
    (ReactionNetwork.mk (fun j p => N.input p j) N.output).massActionField r x i =
      ∑ j ∈ TIP, r j * ((N.output j i : ℝ) - N.input i j) * ∏ p, x p ^ N.input p j -
        ∑ j ∈ TI, r j * ((N.input i j : ℝ) - N.output j i) * ∏ p ∈ SI, x p ^ N.input p j := by
  classical
  have hdisj : Disjoint TIP TI :=
    Finset.disjoint_right.mpr fun j hj => ((hTI j).mp hj).2.1
  -- The transitions outside the two modules do not touch `x_i`.
  have hout : ∀ j ∉ TIP ∪ TI, N.input i j = 0 ∧ N.output j i = 0 := by
    intro j hj
    rw [Finset.mem_union, not_or] at hj
    refine ⟨?_, by_contra fun h => (hcover j ⟨i, hi, h⟩).elim hj.1 hj.2⟩
    by_contra h
    exact hj.2 ((hTI j).mpr ⟨fun hS => h (hG1.1 i hi j hS).1, hj.1, i, hi, h⟩)
  rw [ReactionNetwork.massActionField, ← Finset.sum_subset (Finset.subset_univ (TIP ∪ TI))
    fun j _ hj => by simp [hout j hj], Finset.sum_union hdisj, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.prod_subset (Finset.subset_univ SI) fun p _ hp => by simp [hG1.2 p hp j hj]]
    ring

end Domains.Biology.Epidemiology
