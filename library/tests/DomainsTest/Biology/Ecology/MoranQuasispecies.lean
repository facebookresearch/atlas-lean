/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MoranQuasispecies
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the convergence of the Moran model to Eigen's quasispecies equation

* A concrete instance: with a single genotype, the chain that keeps all `m` individuals of that
  genotype is a Moran chain on the one-point probability space, the constant `1` solves Eigen's
  system, and `tendsto_moran_quasispecies` applies to this family.
* Without mutation (`Q` the identity) Eigen's field is the replicator field
  `xᵢ (fᵢ - ∑ₖ fₖ xₖ)`, and for two genotypes of fitnesses `1` and `2` (with `λ = 2`) the theorem
  gives convergence of the Moran chains to the replicator dynamics.
* With two genotypes and uniform mutation (`Qᵢⱼ = 1/2`), the theorem gives, for every
  tolerance `ε > 0`, a population size beyond which the deviation probability is below `ε`.
-/

namespace DomainsTest.Biology.Ecology.MoranQuasispecies

open MeasureTheory Filter Topology
open WantedExt.Biology.MoranQuasispeciesWanted

/-! ### A concrete single-genotype chain -/

/-- With one genotype, all `m` individuals keep that genotype forever. -/
private def constChain : ℕ → ℕ → Unit → (Fin 1 → ℕ) := fun m _ _ _ => m

private lemma constChain_isMoranChain (m : ℕ) :
    IsMoranChain 1 (fun _ => 1) (fun _ _ => 1) m 1 (constChain m) (Measure.dirac ()) := by
  refine ⟨fun n ω => by simp [constChain], fun n => measurable_const, ?_, ?_⟩
  · intro n past z i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro n past z
    rw [Set.inter_eq_right.2 fun ω (h : ω ∈ moranPastEvent 1 (constChain m) n past z) =>
      Or.inl h.2]

/-- The single-genotype family satisfies every hypothesis, so its rescaled chains converge to
the constant solution `1`. -/
theorem constChain_tendsto (δ T : ℝ) (hδ : 0 < δ) (hT : 0 < T) :
    Tendsto (fun m => (Measure.dirac ()).real
      (moranExceedEvent 1 (constChain m) (fun _ _ => 1) m 1 δ T)) atTop (𝓝 0) := by
  refine tendsto_moran_quasispecies (fun _ => 1) (fun _ _ => 1) (fun _ => zero_le_one)
    (fun _ _ => zero_le_one) (fun i => by simp) 1 (fun _ => le_rfl) one_pos (Measure.dirac ())
    constChain (fun m _ => constChain_isMoranChain m) (fun _ => 1)
    ⟨fun _ => zero_le_one, by simp⟩ ?_ (fun _ _ => 1) ⟨rfl, fun t _ i => ?_⟩ δ hδ T hT
  · intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hzero : ∀ ω, scaledCount 1 m (constChain m 0 ω) - (fun _ => (1 : ℝ)) = 0 := by
      intro ω
      funext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      simp [scaledCount, constChain, this]
    have hset : {ω : Unit | ε < ‖scaledCount 1 m (constChain m 0 ω) - fun _ => (1 : ℝ)‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => by
        have h : ε < ‖scaledCount 1 m (constChain m 0 ω) - fun _ => (1 : ℝ)‖ := hω
        rw [hzero ω, norm_zero] at h
        linarith
    rw [hset, measureReal_empty]
  · simpa [eigenField] using hasDerivAt_const t (1 : ℝ)

/-! ### No mutation: the replicator dynamics -/

/-- With `Q` the identity, Eigen's field is the replicator field. -/
example {N : ℕ} (f : Fin N → ℝ) (x : Fin N → ℝ) (i : Fin N) :
    eigenField N f (fun k j => if k = j then 1 else 0) x i =
      x i * (f i - ∑ k, f k * x k) := by
  simp only [eigenField, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Two genotypes with fitnesses `1` and `2`, no mutation and `λ = 2`: the Moran chains converge
to the replicator dynamics. -/
theorem replicator_two_types {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ → ℕ → Ω → (Fin 2 → ℕ))
    (hchain : ∀ m : ℕ, 0 < m → IsMoranChain 2 (fun i => ((i : ℕ) : ℝ) + 1)
      (fun i j => if i = j then 1 else 0) m 2 (Z m) P)
    (x0 : Fin 2 → ℝ) (hx0 : (∀ i, 0 ≤ x0 i) ∧ ∑ i, x0 i = 1)
    (hinit : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m => P.real {ω | ε < ‖scaledCount 2 m (Z m 0 ω) - x0‖}) atTop (𝓝 0))
    (x : ℝ → Fin 2 → ℝ)
    (hxsol : IsEigenSolution 2 (fun i => ((i : ℕ) : ℝ) + 1)
      (fun i j => if i = j then 1 else 0) x0 x)
    (δ : ℝ) (hδ : 0 < δ) (T : ℝ) (hT : 0 < T) :
    Tendsto (fun m => P.real (moranExceedEvent 2 (Z m) x m 2 δ T)) atTop (𝓝 0) :=
  tendsto_moran_quasispecies _ _ (fun _ => by positivity)
    (fun i j => by split_ifs <;> norm_num) (fun i => by simp) 2
    (fun i => by fin_cases i <;> norm_num) two_pos P Z hchain x0 hx0 hinit x hxsol δ hδ T hT

/-! ### Uniform mutation: an explicit population-size threshold -/

/-- Two genotypes with fitnesses `1` and `2`, uniform mutation `Qᵢⱼ = 1/2` and `λ = 3`: for every
tolerance `ε > 0` there is a population size beyond which the probability of a deviation larger
than `δ` on `[0, T]` is below `ε`. -/
theorem uniform_mutation_eventually {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ → ℕ → Ω → (Fin 2 → ℕ))
    (hchain : ∀ m : ℕ, 0 < m → IsMoranChain 2 (fun i => ((i : ℕ) : ℝ) + 1)
      (fun _ _ => 1 / 2) m 3 (Z m) P)
    (x0 : Fin 2 → ℝ) (hx0 : (∀ i, 0 ≤ x0 i) ∧ ∑ i, x0 i = 1)
    (hinit : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m => P.real {ω | ε < ‖scaledCount 2 m (Z m 0 ω) - x0‖}) atTop (𝓝 0))
    (x : ℝ → Fin 2 → ℝ)
    (hxsol : IsEigenSolution 2 (fun i => ((i : ℕ) : ℝ) + 1) (fun _ _ => 1 / 2) x0 x)
    (δ : ℝ) (hδ : 0 < δ) (T : ℝ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, P.real (moranExceedEvent 2 (Z m) x m 3 δ T) < ε := by
  have h := tendsto_moran_quasispecies (fun i : Fin 2 => ((i : ℕ) : ℝ) + 1) (fun _ _ => 1 / 2)
    (fun _ => by positivity) (fun _ _ => by norm_num) (fun _ => by norm_num) 3
    (fun i => by fin_cases i <;> norm_num) (by norm_num) P Z hchain x0 hx0 hinit x hxsol
    δ hδ T hT
  exact eventually_atTop.1 ((tendsto_order.1 h).2 ε hε)

end DomainsTest.Biology.Ecology.MoranQuasispecies
