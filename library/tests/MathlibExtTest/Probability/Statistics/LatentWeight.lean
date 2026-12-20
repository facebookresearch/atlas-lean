/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.Probability.Statistics.LatentWeight
import Mathlib.Tactic.NormNum

/-! # Tests for latent weights and the exchangeable weight

The two-outcome example: `P = Q = (1, 0)` and `𝒬 = {Q}`, where the weight is `min {1 / 1} = 1`
and no `0 / 0` arises. Then binary words of length `2`, whose orbits under the swap of the two
coordinates are `{00}`, `{11}` and `{01, 10}`: the point mass at `01` has exchangeable weight `0`,
the uniform distribution on `{01, 10}` is exchangeable, with weight `1`, and their even mixture
has weight `1/2`. -/

namespace MathlibExtTest.Probability.Statistics.LatentWeight

open Convexity MathlibExt.Probability.Statistics.LatentWeight

/-! ### Two outcomes -/

/-- The point mass `(1, 0)` at the first of two outcomes. -/
noncomputable abbrev δ₀ : StdSimplex ℝ (Fin 2) := StdSimplex.single 0

/-- The latent weight of `{(1, 0)}` in `(1, 0)` is `1`, from the definition. -/
example : latentWeight {δ₀} δ₀ = 1 :=
  le_antisymm latentWeight_le_one
    (le_latentWeight ⟨zero_le_one, le_rfl⟩ (Set.mem_singleton _) fun ω => by rw [one_mul])

/-- The inner minimum of the two-outcome example runs over the support `{0}` and is
`P 0 / Q 0 = 1 / 1 = 1`. -/
example : ⨅ ω : {ω // 0 < δ₀.weights ω}, δ₀.weights ω / δ₀.weights ω = 1 := by
  have : Nonempty {ω // 0 < δ₀.weights ω} := ⟨⟨0, by simp⟩⟩
  refine le_antisymm (ciInf_le (Set.finite_range _).bddBelow (⟨0, by simp⟩ : {ω // _}) |>.trans
    (by simp)) (le_ciInf fun ω => ?_)
  rw [div_self ω.2.ne']

/-- With `P ω / Q ω = ⊤` where `Q ω = 0`, the minimum over both outcomes is the same `1`: the
second outcome, where `P = Q = 0`, contributes `⊤`, not `0 / 0`. -/
example : (⨅ ω, if 0 < δ₀.weights ω then ((δ₀.weights ω / δ₀.weights ω : ℝ) : EReal) else ⊤) =
    1 := by
  rw [iInf_ite_eq_coe]
  have : Nonempty {ω // 0 < δ₀.weights ω} := ⟨⟨0, by simp⟩⟩
  have h : ⨅ ω : {ω // 0 < δ₀.weights ω}, δ₀.weights ω / δ₀.weights ω = 1 :=
    le_antisymm (ciInf_le (Set.finite_range _).bddBelow (⟨0, by simp⟩ : {ω // _}) |>.trans
      (by simp)) (le_ciInf fun ω => by rw [div_self ω.2.ne'])
  rw [h]
  rfl

/-- The class of all distributions is closed and nonempty, so every distribution has weight `1`
in it. -/
example (P : StdSimplex ℝ (Fin 2)) : latentWeight Set.univ P = 1 :=
  ((latentWeight_of_isClosed ⟨δ₀, Set.mem_univ _⟩ isClosed_univ P).1).2 (Set.mem_univ P)

/-- The empty class has weight `0`, by the convention `sSup ∅ = 0`. -/
example (P : StdSimplex ℝ (Fin 2)) : latentWeight ∅ P = 0 := by
  simp [latentWeight]

/-- The contamination form: `(1, 0)` is `1 • (1, 0) + 0 • R` for any `R`. -/
example : latentWeight {δ₀} δ₀ = sSup {t : ℝ | t ∈ Set.Icc 0 1 ∧ ∃ Q ∈ ({δ₀} : Set _),
    ∃ R : StdSimplex ℝ (Fin 2), ∀ ω, δ₀.weights ω = t * Q.weights ω + (1 - t) * R.weights ω} :=
  latentWeight_eq_sSup_mixture _ _

/-! ### Binary words of length two -/

/-- The word `01`. -/
abbrev w01 : Fin 2 → Bool := ![false, true]

/-- The word `10`. -/
abbrev w10 : Fin 2 → Bool := ![true, false]

/-- The orbit of `01` under the swap of the coordinates is `{01, 10}`. -/
example : coordOrbit w01 = {w01, w10} := by decide

/-- The orbit of `00` is `{00}`. -/
example : coordOrbit (![false, false] : Fin 2 → Bool) = {![false, false]} := by decide

/-- There are three orbits: `{00}`, `{11}` and `{01, 10}`. -/
example : (Finset.univ.image (coordOrbit (ι := Fin 2) (𝒳 := Bool))).card = 3 := by decide

/-- The point mass at `01`. -/
noncomputable abbrev δ01 : StdSimplex ℝ (Fin 2 → Bool) := StdSimplex.single w01

/-- The point mass at `01` is not exchangeable: the swap moves its mass to `10`. -/
example : δ01 ∉ exchangeableDistributions (Fin 2) Bool := by
  intro h
  have h1 := h (Equiv.swap 0 1) w01
  have hsw : w01 ∘ (Equiv.swap (0 : Fin 2) 1) = w10 := by decide
  rw [hsw] at h1
  simp at h1

/-- The point mass at `01` has exchangeable weight `0`: every orbit contains a word of mass `0`. -/
theorem latentWeight_δ01 : latentWeight (exchangeableDistributions (Fin 2) Bool) δ01 = 0 := by
  rw [(latentWeight_exchangeableDistributions δ01).1]
  refine Finset.sum_eq_zero fun x _ => ?_
  have : Nonempty (coordOrbit x) := (coordOrbit_nonempty x).to_subtype
  refine le_antisymm ?_ (le_ciInf fun y => δ01.weights_nonneg y)
  by_cases hx : x = w01
  · subst hx
    have hmem : w10 ∈ coordOrbit w01 := by decide
    refine (ciInf_le (Set.finite_range fun y : coordOrbit w01 => δ01.weights y).bddBelow
      ⟨w10, hmem⟩).trans_eq ?_
    simp
  · refine (ciInf_le (Set.finite_range fun y : coordOrbit x => δ01.weights y).bddBelow
      ⟨x, self_mem_coordOrbit x⟩).trans_eq ?_
    simp [Ne.symm hx]

/-- Swapping the two coordinates maps `{01, 10}` onto itself, and so does the identity. -/
theorem mem_pair_comp_iff (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → Bool) :
    (x ∘ σ = w01 ∨ x ∘ σ = w10) ↔ (x = w01 ∨ x = w10) := by
  revert σ x
  decide

/-- The uniform distribution on `{01, 10}`. -/
noncomputable def uPair : StdSimplex ℝ (Fin 2 → Bool) :=
  StdSimplex.ofWeights (fun x => if x = w01 ∨ x = w10 then 1 / 2 else 0)
    (fun x => by split_ifs <;> norm_num)
    (by
      rw [← Finset.sum_filter, Finset.sum_const]
      have : (Finset.univ.filter fun x : Fin 2 → Bool => x = w01 ∨ x = w10).card = 2 := by
        decide
      rw [this]
      norm_num)

/-- The uniform distribution on `{01, 10}` is exchangeable. -/
theorem uPair_mem : uPair ∈ exchangeableDistributions (Fin 2) Bool := by
  intro σ x
  simp only [uPair, StdSimplex.ofWeights_weights, mem_pair_comp_iff]

/-- An exchangeable distribution has exchangeable weight `1` (the class is closed). -/
example : latentWeight (exchangeableDistributions (Fin 2) Bool) uPair = 1 :=
  ((latentWeight_of_isClosed ⟨uPair, uPair_mem⟩ isClosed_exchangeableDistributions uPair).1).2
    uPair_mem

/-- The even mixture of `uPair` and the point mass at `01`. -/
noncomputable def mix : StdSimplex ℝ (Fin 2 → Bool) :=
  StdSimplex.ofWeights (fun x => 1 / 2 * uPair.weights x + (1 - 1 / 2) * δ01.weights x)
    (fun x => by have := uPair.weights_nonneg x; have := δ01.weights_nonneg x; positivity)
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, uPair.total_of_fintype,
      δ01.total_of_fintype]; norm_num)

/-- The even mixture of an exchangeable distribution and a distribution of exchangeable weight `0`
has exchangeable weight `1/2`. -/
example : latentWeight (exchangeableDistributions (Fin 2) Bool) mix = 1 / 2 :=
  latentWeight_exchangeable_of_mixture (by norm_num) uPair_mem latentWeight_δ01
    fun x => StdSimplex.ofWeights_weights _ _ _ x

/-- The weight of the point mass at `01` is at most that of its first coordinate. -/
example : latentWeight (exchangeableDistributions (Fin 2) Bool) δ01 ≤
    latentWeight (exchangeableDistributions ({0} : Finset (Fin 2)) Bool)
      (δ01.map fun x (i : ({0} : Finset (Fin 2))) => x i) :=
  (latentWeight_exchangeable_le_marginal δ01 {0}).1

/-- Lumping both letters into one cannot decrease the weight. -/
example : latentWeight (exchangeableDistributions (Fin 2) Bool) δ01 ≤
    latentWeight (exchangeableDistributions (Fin 2) Unit) (δ01.map fun x => (fun _ => ()) ∘ x) :=
  latentWeight_exchangeable_le_map_comp _ δ01

end MathlibExtTest.Probability.Statistics.LatentWeight
