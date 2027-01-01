/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SequenceCenterPosteriorDensity
public import MathlibExt.Probability.FiniteMarkovChainConvergence

/-!
# The finite chain of cluster counts

A lazy walk proposes a neighboring count. Its Barker correction is reversible with respect to
the count posterior. After `N` steps all entries are positive, so the finite-chain convergence
theorem applies. The common mass of the slice mixtures controls their total variation distance.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.SequenceCenterGaussianMixtureWanted.Sampler

open MeasureTheory Matrix Filter Set
open scoped ENNReal Topology

variable {N : ℕ}

/-- For `i, j : Fin N`, assign `1/4` to a one-step change of count in either direction,
and zero to every other pair. -/
def edge (i j : Fin N) : ℝ := if j.val = i.val + 1 ∨ i.val = j.val + 1 then 1 / 4 else 0

/-- On `Fin N`, propose each available neighbor with probability `1/4` and otherwise stay. -/
def walk (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
  edge i j + if i = j then 1 - ∑ k, edge i k else 0

/-- For `i, j : Fin N` and real weights `π`, the Barker ratio `π j / (π i + π j)`.
The sampler uses strictly positive weights, including when `i = j`. -/
def accept (π : Fin N → ℝ) (i j : Fin N) : ℝ := π j / (π i + π j)

/-- Multiply the entries of `walk N` by the Barker ratios for `π : Fin N → ℝ` and return
the remaining row mass to the diagonal. This gives a stochastic matrix for positive `π`. -/
def transition (π : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
  walk N i j * accept π i j + if j = i then 1 - ∑ k, walk N i k * accept π i k else 0

lemma walk_pos (i j : Fin N) :
    0 < walk N i j ↔ j.val = i.val ∨ j.val = i.val + 1 ∨ i.val = j.val + 1 := by
  have bound : ∑ k, edge i k ≤ 1 / 2 := by
    let a := Finset.univ.filter (fun k : Fin N => k.val = i.val + 1)
    let b := Finset.univ.filter (fun k : Fin N => i.val = k.val + 1)
    have ha : a.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
      Fin.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hb : b.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
      Fin.ext (Nat.add_right_cancel
        ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2))
    have h : (a ∪ b).card ≤ 2 := (Finset.card_union_le a b).trans (by omega)
    have he : Finset.univ.filter (fun k : Fin N => k.val = i.val + 1 ∨ i.val = k.val + 1) =
        a ∪ b := by ext; simp [a, b]
    unfold edge
    rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul]
    linarith [show (((a ∪ b).card : ℕ) : ℝ) ≤ 2 by exact_mod_cast h]
  by_cases h : i = j
  · subst j
    simp only [walk, Matrix.of_apply, ite_true, true_or, iff_true]
    have h0 : 0 ≤ edge i i := by unfold edge; split <;> norm_num
    linarith
  · have hn : j.val ≠ i.val := fun e => h (Fin.ext e.symm)
    by_cases he : j.val = i.val + 1 ∨ i.val = j.val + 1 <;> simp [walk, h, hn, edge, he]

lemma walk_stochastic (N : ℕ) : walk N ∈ rowStochastic ℝ (Fin N) := by
  refine mem_rowStochastic_iff_sum.mpr ⟨fun i j => ?_, fun i => ?_⟩
  · by_cases h : j.val = i.val ∨ j.val = i.val + 1 ∨ i.val = j.val + 1
    · exact ((walk_pos i j).mpr h).le
    · have he : i ≠ j := by rintro rfl; simp at h
      simp [walk, edge, he, not_or.mp h |>.2]
  · simp [walk, Finset.sum_add_distrib]

variable {π : Fin N → ℝ}

lemma accept_bounds (hp : ∀ i, 0 < π i) (i j : Fin N) :
    0 < accept π i j ∧ accept π i j ≤ 1 := by
  have hi := hp i
  have hj := hp j
  exact ⟨div_pos hj (add_pos hi hj), (div_le_one (add_pos hi hj)).mpr (by linarith)⟩

lemma accepted_le (hp : ∀ i, 0 < π i) (i : Fin N) :
    ∑ j, walk N i j * accept π i j ≤ 1 := by
  calc ∑ j, walk N i j * accept π i j ≤ ∑ j, walk N i j := by
        exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right
          (nonneg_of_mem_rowStochastic (walk_stochastic N)) (accept_bounds hp i j).2
    _ = 1 := sum_row_of_mem_rowStochastic (walk_stochastic N) i

lemma stochastic (hp : ∀ i, 0 < π i) : transition π ∈ rowStochastic ℝ (Fin N) := by
  refine mem_rowStochastic_iff_sum.mpr ⟨fun i j => ?_, fun i => ?_⟩
  · apply add_nonneg (mul_nonneg (nonneg_of_mem_rowStochastic (walk_stochastic N))
      (accept_bounds hp i j).1.le)
    split
    · exact sub_nonneg.mpr (accepted_le hp i)
    · exact le_rfl
  · simp [transition, Finset.sum_add_distrib]

lemma moves (hp : ∀ i, 0 < π i) (i j : Fin N) :
    0 < transition π i j ↔ j.val = i.val ∨ j.val = i.val + 1 ∨ i.val = j.val + 1 := by
  by_cases he : j = i
  · subst j
    refine iff_of_true (add_pos_of_pos_of_nonneg (mul_pos
      ((walk_pos i i).mpr (.inl rfl)) (accept_bounds hp i i).1) ?_) (.inl rfl)
    simpa using sub_nonneg.mpr (accepted_le hp i)
  simp only [transition, Matrix.of_apply, ite_eq_right he, add_zero,
    mul_pos_iff_of_pos_right (accept_bounds hp i j).1, walk_pos]

lemma balance (π : Fin N → ℝ) (i j : Fin N) :
    π i * transition π i j = π j * transition π j i := by
  by_cases he : i = j
  · subst j; rfl
  have hw : walk N i j = walk N j i := by simp [walk, he, Ne.symm he, edge, or_comm]
  simp only [transition, Matrix.of_apply, ite_eq_right he, ite_eq_right (Ne.symm he), add_zero,
    hw, accept, div_eq_mul_inv, add_comm (π i) (π j)]
  ac_rfl

lemma stationary (hp : ∀ i, 0 < π i) : π ᵥ* transition π = π := by
  funext j
  rw [vecMul, dotProduct]
  simp_rw [balance π _ j]
  rw [← Finset.mul_sum, sum_row_of_mem_rowStochastic (stochastic hp), mul_one]

lemma primitive (hN : 0 < N) (hp : ∀ i, 0 < π i) : (transition π).IsPrimitive := by
  have hP := stochastic hp
  refine ⟨fun _ _ => nonneg_of_mem_rowStochastic hP, N, hN, ?_⟩
  suffices ∀ (k : ℕ) (i j : Fin N), i.val ≤ j.val + k → j.val ≤ i.val + k →
      0 < (transition π ^ k) i j from fun i j => this N i j (by omega) (by omega)
  intro k
  induction k with
  | zero =>
    intro i j hij hji
    have he : i = j := Fin.ext (by omega)
    simp [he]
  | succ k ih =>
    intro i j hij hji
    obtain ⟨m, hm, h1, h2⟩ : ∃ m : Fin N, 0 < transition π i m ∧ m.val ≤ j.val + k ∧
        j.val ≤ m.val + k := by
      simp_rw [moves hp]
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact ⟨⟨i.val + 1, by omega⟩, by simp; omega⟩
      · exact ⟨i, by simp; omega⟩
      · exact ⟨⟨i.val - 1, by omega⟩, by simp; omega⟩
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos' (fun z _ => mul_nonneg (nonneg_of_mem_rowStochastic hP)
      (nonneg_of_mem_rowStochastic (pow_mem hP k)))
      ⟨m, Finset.mem_univ _, mul_pos hm (ih m j h1 h2)⟩

lemma mix_tendsto (hN : 0 < N) (hp : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (ρ : Fin N → Measure (SamplerState N)) (hm : ∀ i, IsProbabilityMeasure (ρ i)) (i : Fin N) :
    Tendsto (fun n : ℕ => etvDist (mix (fun j => (transition π ^ n) i j) ρ) (mix π ρ))
      atTop (𝓝 0) := by
  let p := fun n : ℕ => (transition π ^ n) i
  let common := fun n j => min (p n j) (π j)
  have hp' : ∀ i, 0 ≤ π i := fun i => (hp i).le
  have hμ := mix_prob hp' hs hm
  have hlim : Tendsto (fun n => ∑ j, common n j) atTop (𝓝 1) := by
    rw [← hs]
    refine tendsto_finsetSum _ fun j _ => ?_
    have h := MathlibExt.Probability.FiniteMarkovChainConvergence.tendsto_pow_apply
      (stochastic hp) (primitive hN hp) hp' hs (stationary hp) i j
    simpa [common, p] using h.min (tendsto_const_nhds (x := π j))
  have hmass : Tendsto (fun n => 1 - ENNReal.ofReal (∑ j, common n j)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto _).comp
        (ENNReal.tendsto_ofReal hlim)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => (1 - ENNReal.ofReal (∑ j, common n j)) +
      (1 - ENNReal.ofReal (∑ j, common n j))) atTop (𝓝 0) by simpa using hmass.add hmass)
    (fun _ => zero_le) ?_
  intro n
  have hs' := pow_mem (stochastic hp) n
  have hp0 : ∀ j, 0 ≤ p n j := fun j => nonneg_of_mem_rowStochastic hs'
  have hν : IsProbabilityMeasure (mix (p n) ρ) :=
    mix_prob hp0 (sum_row_of_mem_rowStochastic hs' i) hm
  have hle {q : Fin N → ℝ} (h : ∀ j, common n j ≤ q j) : mix (common n) ρ ≤ mix q ρ := by
    refine Measure.le_iff.mpr fun A _ => ?_
    rw [mix_apply, mix_apply]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (h j)) zero_le
  have hl : mix (common n) ρ ≤ mix (p n) ρ := hle fun _ => min_le_left _ _
  have hr : mix (common n) ρ ≤ mix π ρ := hle fun _ => min_le_right _ _
  have hf : IsFiniteMeasure (mix (common n) ρ) := isFiniteMeasure_of_le _ hr
  have he : mix (common n) ρ univ = ENNReal.ofReal (∑ j, common n j) := by
    rw [mix_apply, ENNReal.ofReal_sum_of_nonneg (fun j _ => le_min (hp0 j) (hp' j))]
    simp only [measure_univ, mul_one, common]
  apply (etvDist_triangle (mix (p n) ρ) (mix (common n) ρ) (mix π ρ)).trans
  rw [etvDist_of_ge hl, etvDist_of_le hr, he, measure_univ, measure_univ]

end WantedExt.Biology.SequenceCenterGaussianMixtureWanted.Sampler
