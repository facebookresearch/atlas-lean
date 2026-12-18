/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FairProportionShapley
import Mathlib.Tactic

/-!
# Tests for the fair proportion index and the Shapley value on cluster systems

* **One species.** On `X = {a}` with the cluster system `{X}`, the fair proportion index and the
  Shapley value of `PD_ω` pay `ω(X)` to `a`, and `𝕻𝔻({X})` has dimension `1`. No split of `X`
  exists, so the only split system is empty.
* **The cluster `X`.** On three species with the cluster system `{X}`, every species gets
  `ω(X) / 3`, as the Shapley value of `ω(X) g_X` pays.
* **Negative weights.** On three species with the clusters `{0, 1}` and `{2}` of weights `-2` and
  `3`, the fair proportion index is `(-1, -1, 3)`, and it sums to `1 = -2 + 3`.
* **The split example.** For the split `{a}|{b, c}` of weight `1`, the index transported by `τ₁`
  sums to `1`, the weight of the split, and the Shapley value of `PD_λ` is `(2/3, 1/6, 1/6)`.
-/

open MathlibExt.GameTheory.ShapleyValue
open Domains.Biology.Phylogenetics.FairProportionShapley

namespace DomainsTest.Biology.Phylogenetics.FairProportionShapley

/-! ### One species -/

/-- With one species and the cluster system `{X}`, the fair proportion index pays `ω(X)`. -/
example (ω : Finset (Fin 1) → ℝ) :
    fairProportion {Finset.univ} ω 0 = ω Finset.univ := by
  rw [fairProportion_apply]
  simp [Finset.filter_singleton]

/-- With one species, the Shapley value of `PD_ω` is the fair proportion index, `ω(X)`. -/
example (ω : Finset (Fin 1) → ℝ) :
    shapleyFormula (pdGame {Finset.univ} ω) 0 = ω Finset.univ := by
  rw [← (fairProportion_eq_shapleyFormula _ ω).2, ← (fairProportion_eq_shapleyFormula _ ω).1,
    fairProportion_apply]
  simp [Finset.filter_singleton]

/-- With one species and the cluster system `{X}`, `𝕻𝔻({X})` has dimension `1`. -/
example : Module.finrank ℝ (pdGames ({Finset.univ} : Finset (Finset (Fin 1)))) = 1 := by
  rw [finrank_pdGames (by simp), Finset.card_singleton]

/-- With one species there is no split, so every split system is empty. -/
example (𝒮 : Finset (Sym2 (Finset (Fin 1)))) (h𝒮 : IsSplitSystem 𝒮) : 𝒮 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun S hS => ?_
  obtain ⟨A, hA, hAc, -⟩ := h𝒮 S hS
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hAc
  have hab : a = b := Subsingleton.elim a b
  exact (Finset.mem_compl.1 hb) (hab ▸ ha)

/-! ### The cluster `X` -/

/-- On three species with the cluster system `{X}`, every species gets `ω(X) / 3`. -/
example (ω : Finset (Fin 3) → ℝ) (x : Fin 3) :
    fairProportion {Finset.univ} ω x = ω Finset.univ / 3 := by
  rw [fairProportion_apply]
  simp only [Finset.filter_singleton, Finset.mem_univ, ↓reduceIte, Finset.sum_singleton,
    Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The Shapley value of `a g_X` on three species pays `a / 3` to every species. -/
example (a : ℝ) (x : Fin 3) :
    shapleyFormula (a • intersectionGame (Finset.univ : Finset (Fin 3))) x = a / 3 := by
  simp only [map_smul, Pi.smul_apply, shapleyFormula_intersectionGame Finset.univ_nonempty,
    Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-! ### Negative weights -/

-- The weights `-2` on `{0, 1}` and `3` on `{2}`.
private def negWeights : Finset (Fin 3) → ℝ := fun C =>
  if C = {0, 1} then -2 else if C = {2} then 3 else 0

private theorem ne_pair : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide

/-- With the weights `-2` on `{0, 1}` and `3` on `{2}`, the fair proportion index is
`(-1, -1, 3)`. -/
example : fairProportion {{0, 1}, {2}} negWeights = ![-1, -1, 3] := by
  funext x
  rw [fairProportion_apply]
  fin_cases x <;> simp [negWeights, ne_pair, Finset.filter_insert, Finset.filter_singleton]

/-- The index is complete: it sums to `1 = -2 + 3`. -/
example : ∑ x, fairProportion {{0, 1}, {2}} negWeights x = 1 := by
  rw [sum_fairProportion (by decide), Finset.sum_pair ne_pair.symm]
  simp [negWeights, ne_pair]
  norm_num

/-! ### The split example -/

/-- For the split `{a}|{b, c}` of weight `1`, the index transported by `τ₁` sums to `1`. -/
example : ∑ x, transportedFairProportion ({s({0}, {0}ᶜ)} : Finset (Sym2 (Finset (Fin 3))))
    splitEqualShare (fun _ => 1) x = (1 : ℝ) := by
  have h𝒮 : IsSplitSystem ({s({0}, {0}ᶜ)} : Finset (Sym2 (Finset (Fin 3)))) := by
    intro S hS
    rw [Finset.mem_singleton] at hS
    exact ⟨{0}, Finset.singleton_nonempty 0, ⟨1, by decide⟩, hS⟩
  rw [(transportedFairProportion_splitEqualShare h𝒮 _).1, Finset.sum_singleton]

/-- For the split `{a}|{b, c}` of weight `1`, the Shapley value of `PD_λ` is
`(2/3, 1/6, 1/6)`. -/
example : shapleyFormula (splitPDGame ({s({0}, {0}ᶜ)} : Finset (Sym2 (Finset (Fin 3))))
    (fun _ => 1)) = (![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ) := by
  have h𝒮 : IsSplitSystem ({s({0}, {0}ᶜ)} : Finset (Sym2 (Finset (Fin 3)))) := by
    intro S hS
    rw [Finset.mem_singleton] at hS
    exact ⟨{0}, Finset.singleton_nonempty 0, ⟨1, by decide⟩, hS⟩
  rw [← (transportedFairProportion_splitProportionalShare h𝒮 _).1]
  exact transportedFairProportion_fin_three.2

/-! ### The characterization on `𝕻𝔻(𝒞)` -/

/-- On the cluster system `{{0}, {0, 1}}` of two species, Shapley's formula is additive, Pareto
efficient and group proportional on `𝕻𝔻(𝒞)`. -/
example : IsAdditiveValue (fun g : pdGames ({{0}, {0, 1}} : Finset (Finset (Fin 2))) =>
      shapleyFormula (g : CoopGame (Fin 2))) ∧
    IsParetoEfficient (fun g : pdGames ({{0}, {0, 1}} : Finset (Finset (Fin 2))) =>
      shapleyFormula (g : CoopGame (Fin 2))) ∧
    IsGroupProportional (fun g : pdGames ({{0}, {0, 1}} : Finset (Finset (Fin 2))) =>
      shapleyFormula (g : CoopGame (Fin 2))) :=
  (isAdditiveValue_and_isParetoEfficient_and_isGroupProportional_iff _ _).2 rfl

/-- The zero index on `𝕻𝔻({{0}})` is not Shapley's formula, which pays `1` to species `0` in
`PD_ω` for `ω ≡ 1`; so it is not additive, Pareto efficient and group proportional together. -/
example : ¬ (IsAdditiveValue (fun _ : pdGames ({{0}} : Finset (Finset (Fin 2))) =>
      (0 : Fin 2 → ℝ)) ∧
    IsParetoEfficient (fun _ : pdGames ({{0}} : Finset (Finset (Fin 2))) => (0 : Fin 2 → ℝ)) ∧
    IsGroupProportional (fun _ : pdGames ({{0}} : Finset (Finset (Fin 2))) =>
      (0 : Fin 2 → ℝ))) := by
  rw [isAdditiveValue_and_isParetoEfficient_and_isGroupProportional_iff]
  intro h
  have h0 := congrFun (congrFun h ⟨pdGame {{0}} (fun _ => 1), ⟨fun _ => 1, rfl⟩⟩) 0
  rw [← (fairProportion_eq_shapleyFormula _ _).2, ← (fairProportion_eq_shapleyFormula _ _).1,
    fairProportion_apply] at h0
  simp [Finset.filter_singleton] at h0

end DomainsTest.Biology.Phylogenetics.FairProportionShapley
