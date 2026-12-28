/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Ecology.EvolutionaryRegimes

import Domains.Biology.Ecology.LGraphSuppressor
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the evolutionary regimes of the birth-death Moran process on graphs

On the graph with a single vertex the fixation gap vanishes for every fitness $r > 0$ other than
$1$ and is $1$ at $r = 1$; the graph is not an amplifier at $r = 2$ and has no unique transition
from suppression to amplification. Two paths on three vertices are isomorphic; the complete graph
on three vertices forms one isomorphism class; the clique neighbours of the two extra vertices of
$\ell_7^{2,2}$ are $\{c_0, c_1\}$ and $\{c_2, c_3\}$; $\Phi_0(2) = 4/7$ for a population of size
$3$; and $\ell_6$ is a suppressor of selection for every fitness value $r > 1$.
-/

open Finset Domains.Biology.Ecology.EvolutionaryRegimes
open WantedExt.Biology.Ecology.IsothermalTheoremWanted (moranFixation)

namespace DomainsTest.Biology.Ecology.EvolutionaryRegimes

/-- On the graph with a single vertex the fixation gap vanishes for every fitness $r > 0$ other
than $1$. -/
private lemma fixationGap_point {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    fixationGap (⊥ : SimpleGraph (Fin 1)) r = 0 := by
  have huniv : ({0} : Finset (Fin 1)) = univ := by decide
  have hfix : Domains.Biology.Ecology.BirthDeathMoran.fixationProb (⊥ : SimpleGraph (Fin 1))
      (fun _ => r) (fun _ => 1) = 1 := by
    rw [Domains.Biology.Ecology.BirthDeathMoran.fixationProb, Fin.sum_univ_one, Fintype.card_fin,
      Nat.cast_one, div_one, huniv,
      Domains.Biology.Ecology.BirthDeathMoran.fixationProbFrom_univ (fun _ => hr)
        (fun _ => one_pos)]
  have hinv : 1 - r⁻¹ ≠ 0 := by
    intro h
    apply hr1
    have : r⁻¹ = 1 := by linarith
    simpa using this
  rw [fixationGap, hfix, Fintype.card_fin, moranFixation, pow_one, div_self hinv, sub_self]

/-- At the fitness value $1$ the fixation gap of the graph with a single vertex is $1$. -/
example : fixationGap (⊥ : SimpleGraph (Fin 1)) 1 = 1 := by
  -- The mutant fixes, and `moranFixation 1 1` is `0 / 0 = 0`.
  have huniv : ({0} : Finset (Fin 1)) = univ := by decide
  have hfix : Domains.Biology.Ecology.BirthDeathMoran.fixationProb (⊥ : SimpleGraph (Fin 1))
      (fun _ => (1 : ℝ)) (fun _ => 1) = 1 := by
    rw [Domains.Biology.Ecology.BirthDeathMoran.fixationProb, Fin.sum_univ_one, Fintype.card_fin,
      Nat.cast_one, div_one, huniv,
      Domains.Biology.Ecology.BirthDeathMoran.fixationProbFrom_univ (fun _ => one_pos)
        (fun _ => one_pos)]
  rw [fixationGap, hfix, Fintype.card_fin, moranFixation]
  norm_num

/-- The graph with a single vertex is not an amplifier at the fitness value $2$. -/
example : ¬IsAmplifierOn (⊥ : SimpleGraph (Fin 1)) {2} := fun h => by
  have := h 2 rfl
  rw [fixationGap_point (by norm_num) (by norm_num)] at this
  exact lt_irrefl 0 this

/-- The graph with a single vertex has no unique transition from suppression to amplification. -/
example (rc : ℝ) : ¬HasUniqueSuppressorAmplifierTransitionAt (⊥ : SimpleGraph (Fin 1)) rc :=
    fun ⟨hrc, _, hamp⟩ => by
  have := hamp (rc + 1) (by simp)
  rw [fixationGap_point (by linarith) (by linarith)] at this
  exact lt_irrefl 0 this

/-- The path $0 - 1 - 2$. -/
private def path₁ : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

/-- The path $1 - 0 - 2$. -/
private def path₂ : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j => (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2)

private instance instDecidableRelAdjPath₁ : DecidableRel path₁.Adj := fun i j => by
  unfold path₁; infer_instance

private instance instDecidableRelAdjPath₂ : DecidableRel path₂.Adj := fun i j => by
  unfold path₂; infer_instance

/-- Exchanging the vertices $0$ and $1$ maps the first path onto the second. -/
example : graphIsoSetoid 3 path₁ path₂ :=
  ⟨⟨Equiv.swap 0 1, by decide⟩⟩

/-- The complete graph on three vertices forms one isomorphism class. -/
example : connectedClassCount 3 (fun G => G = ⊤) = 1 := by
  have h : {G : SimpleGraph (Fin 3) | G.Connected ∧ G = ⊤} = {⊤} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ SimpleGraph.connected_top, h⟩⟩
  rw [connectedClassCount, h, Set.image_singleton, Set.ncard_singleton]

/-- In $\ell_7^{2,2}$, the clique neighbours of the extra vertex $u_0$ are exactly $c_0$ and $c_1$,
those of the extra vertex $u_1$ are exactly $c_2$ and $c_3$, the extra vertices $u_0$ and $u_1$
are adjacent, and the clique vertices $c_0$ and $c_4$ are adjacent. -/
example : (∀ i : Fin 5, (lGraphNM 7 2 2).Adj (.inr 0) (.inl i) ↔ (i : ℕ) < 2) ∧
    (∀ i : Fin 5, (lGraphNM 7 2 2).Adj (.inr 1) (.inl i) ↔ 2 ≤ (i : ℕ) ∧ (i : ℕ) < 4) ∧
    (lGraphNM 7 2 2).Adj (.inr 0) (.inr 1) ∧ (lGraphNM 7 2 2).Adj (.inl 0) (.inl 4) := by
  decide

/-- $\Phi_0(2) = 4/7$ for a population of size $3$. -/
example : moranFixation 2 3 = 4 / 7 := by
  rw [moranFixation_eq_div_geom_sum (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ]

/-- The ℓ-graph $\ell_6$ is a suppressor of selection for every fitness value $r > 1$. -/
example : IsSuppressorOn (Domains.Biology.Ecology.LGraphSuppressor.lGraph 2) (Set.Ioi 1) := by
  intro r hr
  have h := (Domains.Biology.Ecology.LGraphSuppressor.lGraph_suppressor (n := 2) (Or.inl rfl)
    (zero_lt_one.trans hr)).1 hr
  have hcard : Fintype.card (Fin 2 × Fin 2 ⊕ Fin 2) = 2 * 2 + 2 := by simp
  rw [fixationGap, hcard]
  linarith

end DomainsTest.Biology.Ecology.EvolutionaryRegimes
