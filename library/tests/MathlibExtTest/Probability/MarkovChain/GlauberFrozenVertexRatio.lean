/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Probability.MarkovChain.GlauberFrozenVertexRatio

/-! # Tests for freezing one vertex of a frozen-boundary coloring -/

open SimpleGraph

private def edgeStart : Fin 2 → Fin 3 := ![1, 0]

private def baseline : (⊤ : SimpleGraph (Fin 2)).Coloring (Fin 3) :=
  Coloring.mk edgeStart (by decide)

private theorem degree_le_one (w : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree w ≤ 1 := by
  fin_cases w <;> decide

-- With both vertices of the edge free, the state space is its six proper colorings.
private theorem states_univ (e : (Fin 2 → Fin 3) ≃ Fin 9) :
    ((⊤ : SimpleGraph (Fin 2)).glauberFrozenBoundary Finset.univ Finset.univ_nonempty e).2
      baseline = ↑(Finset.univ.filter fun x : Fin 2 → Fin 3 => x 0 ≠ x 1) := by
  ext x
  rw [mem_glauberFrozenBoundary_iff]
  simp [Fin.forall_fin_two, ne_comm]

private theorem ncard_states_univ (e : (Fin 2 → Fin 3) ≃ Fin 9) :
    (((⊤ : SimpleGraph (Fin 2)).glauberFrozenBoundary Finset.univ Finset.univ_nonempty e).2
      baseline).ncard = 6 := by
  rw [states_univ, Set.ncard_coe_finset]
  decide

-- Freezing vertex 0 at its baseline color 1 leaves the two colorings (1, 0) and (1, 2).
private theorem ncard_states_erase :
    {x : Fin 2 → Fin 3 | (∀ ⦃a c⦄, (⊤ : SimpleGraph (Fin 2)).Adj a c → x a ≠ x c) ∧
      ∀ w ∉ (Finset.univ : Finset (Fin 2)).erase 0, x w = baseline w}.ncard = 2 := by
  have hb : baseline 0 = 1 := by decide
  have : {x : Fin 2 → Fin 3 | (∀ ⦃a c⦄, (⊤ : SimpleGraph (Fin 2)).Adj a c → x a ≠ x c) ∧
      ∀ w ∉ (Finset.univ : Finset (Fin 2)).erase 0, x w = baseline w} =
      ↑(Finset.univ.filter fun x : Fin 2 → Fin 3 => x 0 ≠ x 1 ∧ x 0 = 1) := by
    ext x
    simp [Fin.forall_fin_two, ne_comm, hb]
  rw [this, Set.ncard_coe_finset]
  decide

-- On the edge (Δ = 1) with three colors, a uniform proper coloring gives vertex 0 the color 1
-- with probability 2/6, and the lower bound of the theorem is (1/3)(1 - 1/2) = 1/6.
example (e : (Fin 2 → Fin 3) ≃ Fin 9) :
    let X := ((⊤ : SimpleGraph (Fin 2)).glauberFrozenBoundary Finset.univ
      Finset.univ_nonempty e).2 baseline
    (∀ hX : (Set.toFinite X).toFinset.Nonempty,
      (PMF.uniformFinset (Set.toFinite X).toFinset hX).toOuterMeasure {x | x 0 = baseline 0} =
        2 / 6) ∧
    (1 : ℝ) / 3 * (1 - 1 / 2) ^ 1 ≤ 2 / 6 := by
  intro X
  have h := glauberFrozenBoundary_freezeVertex_ratio ⊤ degree_le_one baseline
    (Finset.mem_univ 0) e
  obtain ⟨h1, h2, -⟩ := h
  rw [ncard_states_univ, ncard_states_erase] at h1 h2
  refine ⟨fun hX => by simpa using h1 hX, ?_⟩
  have h2 := h2 (by norm_num)
  norm_num at h2 ⊢

-- When `U = {v}`, the set `U ∖ {v}` is empty and only the baseline itself survives: the ratio is
-- `1/|X_{{v}}|`, here `1/2`, and the theorem still applies.
example (e : (Fin 2 → Fin 3) ≃ Fin 9) :
    {x : Fin 2 → Fin 3 | (∀ ⦃a c⦄, (⊤ : SimpleGraph (Fin 2)).Adj a c → x a ≠ x c) ∧
      ∀ w ∉ ({0} : Finset (Fin 2)).erase 0, x w = baseline w}.ncard = 1 ∧
    (1 : ℝ) / 6 ≤ ({x : Fin 2 → Fin 3 | (∀ ⦃a c⦄, (⊤ : SimpleGraph (Fin 2)).Adj a c → x a ≠ x c) ∧
      ∀ w ∉ ({0} : Finset (Fin 2)).erase 0, x w = baseline w}.ncard : ℝ) /
      (((⊤ : SimpleGraph (Fin 2)).glauberFrozenBoundary {0} (Finset.singleton_nonempty 0) e).2
        baseline).ncard := by
  have hY : {x : Fin 2 → Fin 3 | (∀ ⦃a c⦄, (⊤ : SimpleGraph (Fin 2)).Adj a c → x a ≠ x c) ∧
      ∀ w ∉ ({0} : Finset (Fin 2)).erase 0, x w = baseline w} = {⇑baseline} := by
    ext x
    simp only [Finset.erase_singleton, Finset.notMem_empty, not_false_eq_true, forall_const,
      Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h⟩
      exact funext h
    · rintro rfl
      exact ⟨fun _ _ h => baseline.valid h, fun _ => rfl⟩
  refine ⟨by rw [hY, Set.ncard_singleton], ?_⟩
  have h := (glauberFrozenBoundary_freezeVertex_ratio ⊤ degree_le_one baseline
    (Finset.mem_singleton_self 0) e).2.1 (by norm_num)
  refine le_trans (le_of_eq ?_) h
  norm_num

-- Items 2 and 3 chain: with `q + 1 > 2Δ` colors, freezing one more vertex keeps at least a
-- fraction `1/(e (q + 1))` of the colorings.
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {q M Δ : ℕ} (hΔ : ∀ w, G.degree w ≤ Δ) (hq : 2 * Δ < q + 1) (b : G.Coloring (Fin (q + 1)))
    {U : Finset V} {v : V} (hv : v ∈ U) (e : (V → Fin (q + 1)) ≃ Fin (M + 1)) :
    1 / (Real.exp 1 * ((q : ℝ) + 1)) ≤
      ({x : V → Fin (q + 1) | (∀ ⦃a c⦄, G.Adj a c → x a ≠ x c) ∧
        ∀ w ∉ U.erase v, x w = b w}.ncard : ℝ) /
        ((G.glauberFrozenBoundary U (Finset.nonempty_of_ne_empty (Finset.ne_empty_of_mem hv))
          e).2 b).ncard := by
  obtain ⟨-, h2, h3⟩ := glauberFrozenBoundary_freezeVertex_ratio G hΔ b hv e
  exact (h3 hq).trans (h2 (by omega))
