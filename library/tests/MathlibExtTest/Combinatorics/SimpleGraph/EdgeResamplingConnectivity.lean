/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.EdgeResamplingConnectivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-! # Three-vertex connectivity, each edge independently refreshed with probability 1/2 -/

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Combinatorics.EdgeResamplingConnectivity
open MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices
namespace MathlibExtTest.EdgeResamplingConnectivity

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev Ω := Pair 3 → Bool × Bool × Bool
private abbrev μ := law 3 half half
private def g (s : Bool) (w : Ω) := pairGraph (snapshot s w)
private instance (s : Bool) (w : Ω) : DecidableRel (g s w).Adj := fun i j ↦
  if h : i = j then isFalse (fun ⟨ne, _⟩ ↦ ne h) else
    if b : snapshot s w ⟨{i, j}, card_pair h⟩ = true then isTrue ⟨h, b⟩
    else isFalse (fun ⟨_, on⟩ ↦ b on)
private def ready (s : Bool) (w : Ω) :=
  ((g s w).Adj 0 1 ∧ (g s w).Adj 0 2) ∨ ((g s w).Adj 0 1 ∧ (g s w).Adj 1 2) ∨
    ((g s w).Adj 0 2 ∧ (g s w).Adj 1 2)
private instance (s : Bool) (w : Ω) : Decidable (ready s w) := by unfold ready; infer_instance
private lemma ready_iff (s : Bool) (w : Ω) : ready s w ↔ (g s w).Connected := by
  let G := g s w
  constructor
  · intro h; apply G.connected_iff_exists_forall_reachable.mpr; refine ⟨0, ?_⟩
    intro v; fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · rcases h with ⟨a, _⟩ | ⟨a, _⟩ | ⟨b, c⟩
      · exact a.reachable
      · exact a.reachable
      · exact b.reachable.trans c.reachable.symm
    · rcases h with ⟨_, b⟩ | ⟨a, c⟩ | ⟨b, _⟩
      · exact b.reachable
      · exact a.reachable.trans c.reachable
      · exact b.reachable
  · intro h
    have choices (i : Fin 3) : G.Adj i 0 ∨ G.Adj i 1 ∨ G.Adj i 2 := by
      obtain ⟨v, hv⟩ := h.preconnected.exists_adj_of_nontrivial i
      fin_cases v <;> tauto
    have a := choices 0; have b := choices 1; have c := choices 2
    change (G.Adj 0 1 ∧ G.Adj 0 2) ∨ (G.Adj 0 1 ∧ G.Adj 1 2) ∨ (G.Adj 0 2 ∧ G.Adj 1 2)
    simp only [SimpleGraph.irrefl, false_or, or_false] at a b c
    rw [G.adj_comm 1 0] at b; rw [G.adj_comm 2 0, G.adj_comm 2 1] at c; tauto
private def yes (w : Ω) := ready false w ∧ ready true w
private def diff (w : Ω) := ¬ (ready false w ↔ ready true w)
private instance (w : Ω) : Decidable (yes w) := by unfold yes; infer_instance
private instance (w : Ω) : Decidable (diff w) := by unfold diff; infer_instance
private def count (P : Ω → Prop) [DecidablePred P] := (univ.filter P).card

-- There are three fair refresh flags, three original bits and three fresh bits.
private lemma counts : Fintype.card Ω = 512 ∧ count yes = 180 ∧ count diff = 152 ∧
    (∑ w : Ω, (isolatedLabels true w).card) = 216 := by decide +kernel

private lemma atom (w : Ω) : μ.real {w} = 1 / 512 := by
  let c := bernoulliMeasure true false half
  have coin (b : Bool) : c.real {b} = 1 / 2 := by
    rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]; cases b <;> norm_num [half]
  have triple (z : Bool × Bool × Bool) : (c.prod (c.prod c)).real {z} = 1 / 8 := by
    obtain ⟨a, b, d⟩ := z
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod, ← Set.singleton_prod_singleton,
      measureReal_prod_prod, coin, coin, coin]; norm_num
  change (Measure.pi (fun _ : Pair 3 ↦ c.prod (c.prod c))).real {w} = _
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  change (∏ i, (c.prod (c.prod c)).real {w i}) = _
  simp only [triple, prod_const, card_univ, Fintype.card_finset_len, Fintype.card_fin]
  norm_num [Nat.choose]
private lemma event (P : Ω → Prop) [DecidablePred P] : μ.real {w | P w} = count P / (512 : ℝ) := by
  rw [show {w | P w} = (↑(univ.filter P) : Set Ω) by ext; simp]
  rw [← sum_measureReal_singleton]; simp [atom, count, div_eq_mul_inv]

example : connectedPair 3 half half = 45 / 128 ∧ disagreement 3 half half = 19 / 64 ∧
    (∫ w, ((isolatedLabels true w).card : ℝ) ∂μ) = 27 / 64 := by
  unfold connectedPair disagreement
  change μ.real {w | (g false w).Connected ∧ (g true w).Connected} = _ ∧
    μ.real {w | ¬ ((g false w).Connected ↔ (g true w).Connected)} = _ ∧ _
  simp_rw [← ready_iff]
  change μ.real {w | yes w} = _ ∧ μ.real {w | diff w} = _ ∧ _
  rw [event yes, event diff, counts.2.1, counts.2.2.1, integral_fintype Integrable.of_finite]
  simp only [atom, smul_eq_mul, ← mul_sum, ← Nat.cast_sum, counts.2.2.2]; norm_num

-- The union and the intersection of the two isolate sets give different zero-count events.
example : μ.real {w | (isolatedLabels false w).card = 0} = 45 / 128 ∧
    μ.real {w | (isolatedLabels true w).card = 0} = 175 / 256 := by
  have a : count (fun w ↦ (isolatedLabels false w).card = 0) = 180 := by decide +kernel
  have b : count (fun w ↦ (isolatedLabels true w).card = 0) = 350 := by decide +kernel
  rw [event, event, a, b]; norm_num

-- At the two ends of the noise scale, disagreement vanishes for no resampling,
-- whereas full resampling gives the square of the one-graph connectivity limit.
example (c : ℝ) : ∃ p : ℕ → I,
    Tendsto (fun n ↦ disagreement n (p n) 0) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ connectedPair n (p n) 1) atTop (𝓝 (Real.exp (-Real.exp (-c)) ^ 2)) := by
  obtain ⟨p, hp⟩ := exists_prob_eventually_eq c
  have a := finite_window p (fun _ ↦ 0) c 0 hp (by simp)
  have b := fast_window p (fun _ ↦ 1) c hp (by
    simpa [Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact ⟨p, by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using a.2, b.1⟩

end MathlibExtTest.EdgeResamplingConnectivity
