/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Assortativity of node types and coverage-preserving swaps

* `Domains.Biology.Epidemiology.VaccinationAssortativity.assortativityCoefficient`: the
  assortativity coefficient of a finite directed network whose nodes carry types from a finite set,
  defined when $\sum_i a_i b_i < 1$ for the type distributions $a$ and $b$ at the edge tails and
  heads.
* `Domains.Biology.Epidemiology.VaccinationAssortativity.assortativity_le_one_eq_one_iff_eq_zero`:
  it is at most $1$, it equals $1$ exactly when every edge joins nodes of the same type, and it is
  $0$ when the types are mixed at random given the marginals.
* `Domains.Biology.Epidemiology.VaccinationAssortativity.swap_step_card_eq_and_lt`: a step of the
  swap procedure, which accepts a swap of two nodes' statuses only when the coefficient is defined
  after it and strictly larger, keeps the number of nodes with each status, and an accepted step
  strictly increases the coefficient.
* `Domains.Biology.Epidemiology.VaccinationAssortativity.card_status_swap`: swapping the statuses of
  two nodes keeps the number of nodes with each status.
-/

public section

namespace Domains.Biology.Epidemiology.VaccinationAssortativity

open Finset

variable {V T : Type*} [Fintype T] [DecidableEq T]

/-- **Assortativity coefficient of a typed directed network.** Let $E$ be a finite set of directed
edges $(u, v)$ of a network, each going from its tail $u$ to its head $v$, whose nodes carry types
$\tau(u)$ from a finite set $T$ (for example vaccinated or unvaccinated). For types $i, j \in T$ let
$e_{ij}$ be the fraction of the edges that go from a node of type $i$ to a node of type $j$, so that
$\sum_{i,j} e_{ij} = 1$, and let $a_i = \sum_j e_{ij}$ and $b_j = \sum_i e_{ij}$ be the type
distributions at the tails and at the heads of the edges. If $\sum_i a_i b_i < 1$, the
assortativity coefficient of the network is

$$r = \frac{\sum_i e_{ii} - \sum_i a_i b_i}{1 - \sum_i a_i b_i}.$$

The condition $\sum_i a_i b_i < 1$ is taken here with its denominators cleared, as
$\sum_i A_i B_i < m^2$, where $m$ is the number of edges and $A_i$ and $B_i$ are the numbers of
edges whose tail, respectively head, has type $i$; it forces $m \ge 1$, so the fractions are
defined.

Source: as defined on the repository page [Assortativity of vaccination status and
coverage-preserving swaps](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/clustered-vaccination-on-contact-networks/assortativity-of-vaccination-status-and-coverage-preserving-swaps.md),
which credits [M. Salathé and S. Khandelwal, *Assessing vaccination sentiments with online social
media: implications for infectious disease dynamics and control* (Results (assortativity of
opinions) and Methods (disease simulations and redistribution of vaccination
statuses))][salathe2011assessing] (not read; unverified) and [M. E. J. Newman, *Mixing patterns in
networks*][newman2003mixing] (not read; unverified). -/
@[nolint unusedArguments]
noncomputable def assortativityCoefficient (E : Finset (V × V)) (τ : V → T)
    (_h : ∑ i, #{p ∈ E | τ p.1 = i} * #{p ∈ E | τ p.2 = i} < #E ^ 2) : ℝ :=
  ((∑ i, (#{p ∈ E | τ p.1 = i ∧ τ p.2 = i} : ℝ) / #E) -
      ∑ i, ((#{p ∈ E | τ p.1 = i} : ℝ) / #E) * ((#{p ∈ E | τ p.2 = i} : ℝ) / #E)) /
    (1 - ∑ i, ((#{p ∈ E | τ p.1 = i} : ℝ) / #E) * ((#{p ∈ E | τ p.2 = i} : ℝ) / #E))

theorem assortativityCoefficient_eq (E : Finset (V × V)) (τ : V → T)
    (h : ∑ i, #{p ∈ E | τ p.1 = i} * #{p ∈ E | τ p.2 = i} < #E ^ 2) :
    assortativityCoefficient E τ h =
      ((∑ i, (#{p ∈ E | τ p.1 = i ∧ τ p.2 = i} : ℝ) / #E) -
          ∑ i, ((#{p ∈ E | τ p.1 = i} : ℝ) / #E) * ((#{p ∈ E | τ p.2 = i} : ℝ) / #E)) /
        (1 - ∑ i, ((#{p ∈ E | τ p.1 = i} : ℝ) / #E) * ((#{p ∈ E | τ p.2 = i} : ℝ) / #E)) := by
  unfold assortativityCoefficient
  rfl

/-- **Range of the assortativity coefficient.** Let $E$ be a finite set of directed edges between
nodes carrying types $\tau(u)$ from a finite set. For types $i, j$ let $e_{ij}$ be the fraction of
the edges that go from a node of type $i$ to a node of type $j$, let $a_i = \sum_j e_{ij}$ and
$b_j = \sum_i e_{ij}$, and suppose that $\sum_i a_i b_i < 1$, so that the assortativity coefficient

$$r = \frac{\sum_i e_{ii} - \sum_i a_i b_i}{1 - \sum_i a_i b_i}$$

is defined. Then $r \le 1$; $r = 1$ exactly when every edge joins two nodes of the same type; and
$r = 0$ whenever $e_{ij} = a_i b_j$ for all types $i, j$, that is, when the types are mixed at
random given the marginals.

As in the definition, $\sum_i a_i b_i < 1$ is written $\sum_i A_i B_i < m^2$ and $e_{ij} = a_i b_j$
is written $C_{ij} m = A_i B_j$, where $m$ is the number of edges, $C_{ij}$ the number of edges from
type $i$ to type $j$, and $A_i$ and $B_j$ the numbers of edges whose tail has type $i$, respectively
whose head has type $j$.

Source: as stated on the repository page [Assortativity of vaccination status and
coverage-preserving swaps](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/clustered-vaccination-on-contact-networks/assortativity-of-vaccination-status-and-coverage-preserving-swaps.md),
which credits [M. Salathé and S. Khandelwal, *Assessing vaccination sentiments with online social
media: implications for infectious disease dynamics and control* (Results (assortativity of
opinions) and Methods (disease simulations and redistribution of vaccination
statuses))][salathe2011assessing] (not read; unverified) and [M. E. J. Newman, *Mixing patterns in
networks*][newman2003mixing] (not read; unverified). -/
theorem assortativity_le_one_eq_one_iff_eq_zero (E : Finset (V × V))
    (τ : V → T) (h : ∑ i, #{p ∈ E | τ p.1 = i} * #{p ∈ E | τ p.2 = i} < #E ^ 2) :
    assortativityCoefficient E τ h ≤ 1 ∧
      (assortativityCoefficient E τ h = 1 ↔ ∀ p ∈ E, τ p.1 = τ p.2) ∧
      ((∀ i j, #{p ∈ E | τ p.1 = i ∧ τ p.2 = j} * #E =
          #{p ∈ E | τ p.1 = i} * #{p ∈ E | τ p.2 = j}) →
        assortativityCoefficient E τ h = 0) := by
  have hm : 0 < #E := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [Finset.card_eq_zero] at h0
    subst h0
    simp at h
  have hmR : (0 : ℝ) < #E := by exact_mod_cast hm
  -- The diagonal counts add up to the number of edges joining nodes of the same type.
  have hdiag : ∑ i, #{p ∈ E | τ p.1 = i ∧ τ p.2 = i} = #{p ∈ E | τ p.1 = τ p.2} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => τ p.1) (t := univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun p _ => ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans h2.symm, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1.symm.trans h2⟩
  set D : ℝ := ∑ i, (#{p ∈ E | τ p.1 = i ∧ τ p.2 = i} : ℝ) / #E with hD
  set S : ℝ := ∑ i, ((#{p ∈ E | τ p.1 = i} : ℝ) / #E) * ((#{p ∈ E | τ p.2 = i} : ℝ) / #E)
    with hS
  have hDeq : D = (#{p ∈ E | τ p.1 = τ p.2} : ℝ) / #E := by
    rw [hD, ← Finset.sum_div, ← hdiag, Nat.cast_sum]
  have hS1 : S < 1 := by
    have hSeq : S = (∑ i, (#{p ∈ E | τ p.1 = i} * #{p ∈ E | τ p.2 = i} : ℕ) : ℝ) /
        (#E : ℝ) ^ 2 := by
      rw [hS, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      field_simp
    rw [hSeq, div_lt_one (by positivity)]
    exact_mod_cast h
  have hpos : 0 < 1 - S := by linarith
  have hr : assortativityCoefficient E τ h = (D - S) / (1 - S) := assortativityCoefficient_eq E τ h
  have hD1 : D ≤ 1 := by
    rw [hDeq, div_le_one hmR]
    exact_mod_cast Finset.card_filter_le _ _
  refine ⟨?_, ?_, fun hmix => ?_⟩
  · rw [hr, div_le_one hpos]
    linarith
  · rw [hr, div_eq_one_iff_eq hpos.ne', ← Finset.card_filter_eq_iff]
    constructor
    · intro hDS
      have hD' : D = 1 := by linarith
      rw [hDeq, div_eq_one_iff_eq hmR.ne'] at hD'
      exact_mod_cast hD'
    · intro hc
      have hD' : D = 1 := by
        rw [hDeq, div_eq_one_iff_eq hmR.ne']
        exact_mod_cast hc
      linarith
  · have hDS : D = S := by
      rw [hD, hS]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (#{p ∈ E | τ p.1 = i ∧ τ p.2 = i} : ℝ) * #E =
          #{p ∈ E | τ p.1 = i} * #{p ∈ E | τ p.2 = i} := by
        exact_mod_cast hmix i i
      field_simp
      linarith [hi]
    rw [hr, hDS, sub_self, zero_div]

omit [Fintype T] in
/-- **Swapping two nodes' statuses preserves coverage.** Let $V$ be a finite set of nodes, each
with a status $\tau(w)$ (for example vaccinated or unvaccinated), let $u, v \in V$, and let $\tau'$
be the statuses after swapping those of $u$ and $v$: $\tau'(u) = \tau(v)$, $\tau'(v) = \tau(u)$ and
$\tau'(w) = \tau(w)$ for every other node $w$. Then for every status $i$, as many nodes have status
$i$ under $\tau'$ as under $\tau$. In particular a swap of the statuses of a vaccinated and an
unvaccinated node keeps the number of vaccinated nodes, as does a rejected swap, which changes no
status; if $u = v$, nothing changes.

This is `Finset.card_equiv` applied to the transposition of $u$ and $v$.

Source: Derived here from the repository page [Assortativity of vaccination status and
coverage-preserving swaps](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/clustered-vaccination-on-contact-networks/assortativity-of-vaccination-status-and-coverage-preserving-swaps.md),
which credits [M. Salathé and S. Khandelwal, *Assessing vaccination sentiments with online social
media: implications for infectious disease dynamics and control* (Results (assortativity of
opinions) and Methods (disease simulations and redistribution of vaccination
statuses))][salathe2011assessing] (not read; unverified). -/
theorem card_status_swap [Fintype V] [DecidableEq V] (τ : V → T) (u v : V) (i : T) :
    #{w | τ (Equiv.swap u v w) = i} = #{w | τ w = i} :=
  Finset.card_equiv (Equiv.swap u v) fun w => by simp

open Classical in
/-- **Coverage-preserving swap steps.** Let $E$ be a finite set of directed edges between the nodes
of a finite set $V$, each node $w$ carrying a status $\tau(w)$ from a finite set (for example
vaccinated or unvaccinated). For an assignment of statuses, let $e_{ij}$ be the fraction of the
edges that go from a node of status $i$ to a node of status $j$, and $a_i = \sum_j e_{ij}$ and
$b_j = \sum_i e_{ij}$; suppose that $\sum_i a_i b_i < 1$ for $\tau$, so that its assortativity
coefficient

$$r(\tau) = \frac{\sum_i e_{ii} - \sum_i a_i b_i}{1 - \sum_i a_i b_i}$$

is defined. Let $u, v \in V$ (in the procedure, a vaccinated and an
unvaccinated node; the statement holds for any two nodes), and let $\tau'$ be the statuses after
swapping those of $u$ and $v$: $\tau'(u) = \tau(v)$, $\tau'(v) = \tau(u)$ and $\tau'(w) = \tau(w)$
for every other node $w$. One step of the procedure gives $\tau_1 = \tau'$ (the swap is accepted)
when $\sum_i a_i b_i < 1$ also holds for $\tau'$ and $r(\tau') > r(\tau)$, and gives
$\tau_1 = \tau$ (the swap is rejected) otherwise. Then, for every status $i$, as many nodes have
status $i$ under $\tau_1$ as under $\tau$, so the coverage is preserved exactly;
$\sum_i a_i b_i < 1$ holds for $\tau_1$; and if the swap is accepted, then $r(\tau_1) > r(\tau)$.

A swap after which $\sum_i a_i b_i = 1$, so that the coefficient is undefined, is treated here as
rejected.

Source: Derived here from the repository page [Assortativity of vaccination status and
coverage-preserving swaps](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/clustered-vaccination-on-contact-networks/assortativity-of-vaccination-status-and-coverage-preserving-swaps.md),
which credits [M. Salathé and S. Khandelwal, *Assessing vaccination sentiments with online social
media: implications for infectious disease dynamics and control* (Results (assortativity of
opinions) and Methods (disease simulations and redistribution of vaccination
statuses))][salathe2011assessing] (not read; unverified). -/
theorem swap_step_card_eq_and_lt [Fintype V] [DecidableEq V] (E : Finset (V × V)) (τ : V → T)
    (h : ∑ i, #{p ∈ E | τ p.1 = i} * #{p ∈ E | τ p.2 = i} < #E ^ 2) (u v : V) (τ₁ : V → T)
    (hstep : τ₁ = if ∃ h' : ∑ i, #{p ∈ E | (τ ∘ Equiv.swap u v) p.1 = i} *
        #{p ∈ E | (τ ∘ Equiv.swap u v) p.2 = i} < #E ^ 2,
        assortativityCoefficient E τ h < assortativityCoefficient E (τ ∘ Equiv.swap u v) h'
      then τ ∘ Equiv.swap u v else τ) :
    (∀ i, #{w | τ₁ w = i} = #{w | τ w = i}) ∧
      ∃ h₁ : ∑ i, #{p ∈ E | τ₁ p.1 = i} * #{p ∈ E | τ₁ p.2 = i} < #E ^ 2,
        (∃ h' : ∑ i, #{p ∈ E | (τ ∘ Equiv.swap u v) p.1 = i} *
            #{p ∈ E | (τ ∘ Equiv.swap u v) p.2 = i} < #E ^ 2,
          assortativityCoefficient E τ h < assortativityCoefficient E (τ ∘ Equiv.swap u v) h') →
        assortativityCoefficient E τ h < assortativityCoefficient E τ₁ h₁ := by
  split_ifs at hstep with hacc
  · subst hstep
    obtain ⟨h', hlt⟩ := hacc
    exact ⟨card_status_swap τ u v, h', fun _ => hlt⟩
  · subst hstep
    exact ⟨fun _ => rfl, h, fun hacc' => absurd hacc' hacc⟩

end Domains.Biology.Epidemiology.VaccinationAssortativity
