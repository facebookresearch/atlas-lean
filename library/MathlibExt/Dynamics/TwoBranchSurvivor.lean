/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Preperiodic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Disjoint
import Mathlib.Tactic.FinCases

/-!
# Two-branch survivors and binary itineraries

For a self-map `F` and two sets `I₀`, `I₁`, `twoBranchSurvivor F I₀ I₁` is the forward survivor:
the points whose forward orbit stays in `I₀ ∪ I₁`. `binaryItinerary F I₀ I₁` sends a point of the
survivor to the sequence of branches its iterates visit, with `0` for `I₀` and `1` for `I₁`. On
the real line, with `F` an interval map and `I₀`, `I₁` disjoint compact intervals, these are the
set `Λ` and the itinerary map `ϕ` of Teschl's Theorem 11.23.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§11.7, Theorem 11.23,
  (11.58)–(11.59), p. 312)][teschl2012ode]
-/

@[expose] public section

namespace MathlibExt.Dynamics.TwoBranchSurvivor

open Function

variable {α : Type*}

/-- **Forward survivor of two branches.** For a self-map $F$ of a type $\alpha$ and two sets
$I_0, I_1 \subseteq \alpha$, the points $x$ whose forward orbit $\{F^j(x) : j \ge 0\}$ lies in
$I_0 \cup I_1$, that is, $x \in I_0 \cup I_1$ and $F^j(x) \in I_0 \cup I_1$ for every $j \ge 1$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§11.7,
Theorem 11.23, (11.58), p. 312)][teschl2012ode], the set $\Lambda$, for a continuously
differentiable interval map and two disjoint compact intervals; here for any self-map and any two
sets. -/
def twoBranchSurvivor (F : α → α) (I₀ I₁ : Set α) : Set α :=
  {x | forwardOrbit F x ⊆ I₀ ∪ I₁}

theorem mem_twoBranchSurvivor_iff {F : α → α} {I₀ I₁ : Set α} {x : α} :
    x ∈ twoBranchSurvivor F I₀ I₁ ↔ ∀ j : ℕ, F^[j] x ∈ I₀ ∪ I₁ := by
  change forwardOrbit F x ⊆ I₀ ∪ I₁ ↔ _
  rw [forwardOrbit_eq_range, Set.range_subset_iff]

theorem iterate_mem_of_mem_twoBranchSurvivor {F : α → α} {I₀ I₁ : Set α} {x : α}
    (hx : x ∈ twoBranchSurvivor F I₀ I₁) (j : ℕ) : F^[j] x ∈ I₀ ∪ I₁ :=
  mem_twoBranchSurvivor_iff.mp hx j

/-- **Binary itinerary on a two-branch survivor.** For a self-map $F$ of a type $\alpha$ and two
sets $I_0, I_1 \subseteq \alpha$, let $K$ be the forward survivor of $I_0$ and $I_1$: the points
$x$ with $F^j(x) \in I_0 \cup I_1$ for every $j \ge 0$. The binary itinerary is the map $h$ from
$K$ to sequences in $\{0, 1\}$ indexed by $j = 0, 1, \ldots$ whose $j$th entry $h(x)_j$ is $0$ if
$F^j(x) \in I_0$ and $1$ otherwise, where $F^0(x) = x$. As $F^j(x) \in I_0 \cup I_1$, the entry is
an $i$ with $F^j(x) \in I_i$; it is the unique one when $I_0$ and $I_1$ are disjoint.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§11.7,
Theorem 11.23, (11.59), p. 312)][teschl2012ode], the itinerary map $\varphi$, for disjoint
compact intervals of a continuously differentiable interval map; here for any self-map and any
two sets. The codomain is the source's space $\Sigma_2 = \{0, 1\}^{\mathbb{N}_0}$ of sequences
indexed from $0$ ([G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§11.5,
(11.27), p. 302)][teschl2012ode]), here the maps from $\{0, 1, 2, \ldots\}$ to $\{0, 1\}$. -/
noncomputable def binaryItinerary (F : α → α) (I₀ I₁ : Set α) (x : twoBranchSurvivor F I₀ I₁) :
    ℕ → Fin 2 := by
  classical
  exact fun j => if F^[j] x ∈ I₀ then 0 else 1

theorem binaryItinerary_eq_zero_iff {F : α → α} {I₀ I₁ : Set α} (x : twoBranchSurvivor F I₀ I₁)
    (j : ℕ) : binaryItinerary F I₀ I₁ x j = 0 ↔ F^[j] x ∈ I₀ := by
  classical
  unfold binaryItinerary
  split_ifs with h <;> simp [h]

theorem binaryItinerary_eq_one_iff {F : α → α} {I₀ I₁ : Set α} (hI : Disjoint I₀ I₁)
    (x : twoBranchSurvivor F I₀ I₁) (j : ℕ) : binaryItinerary F I₀ I₁ x j = 1 ↔ F^[j] x ∈ I₁ := by
  classical
  have hmem := iterate_mem_of_mem_twoBranchSurvivor x.2 j
  unfold binaryItinerary
  split_ifs with h
  · simp only [Fin.zero_eq_one_iff, Nat.succ_ne_self, false_iff]
    exact fun h1 => Set.disjoint_left.mp hI h h1
  · simp only [true_iff]
    exact hmem.resolve_left h

-- For disjoint `I₀` and `I₁`, the `j`th entry of the itinerary is `i` exactly when `F^j(x)` lies
-- in `I_i`.
theorem binaryItinerary_eq_iff {F : α → α} {I₀ I₁ : Set α} (hI : Disjoint I₀ I₁)
    (x : twoBranchSurvivor F I₀ I₁) (j : ℕ) (i : Fin 2) :
    binaryItinerary F I₀ I₁ x j = i ↔ F^[j] x ∈ ![I₀, I₁] i := by
  fin_cases i
  · exact binaryItinerary_eq_zero_iff x j
  · exact binaryItinerary_eq_one_iff hI x j

end MathlibExt.Dynamics.TwoBranchSurvivor
