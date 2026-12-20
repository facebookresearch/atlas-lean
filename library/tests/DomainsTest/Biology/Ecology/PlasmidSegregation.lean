/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PlasmidSegregation
import Mathlib.Tactic

/-!
# Tests for the plasmid loss threshold and evolutionarily stable segregation

* **Two plasmid classes.** With `ẑ = 2`, `b = 2`, `β ≡ 1` and the strategy `p ≡ 1/2`, the boundary
  value of `[0, 1/2]`, the kernel has `k(1; 2) = 1` and `k(2; 2) = 1/2`, the plasmid-bearing block
  is `A = !![-1, 1; 1, -1/2]`, it is irreducible, and its spectral bound is
  `λ₁ = (√17 - 3)/4`, with the positive eigenvector `(1, 1 + λ₁)`.
* **Sending every plasmid to one daughter fails irreducibility.** For the same parameters and
  `p ≡ 0`, maximally unequal segregation, `A` is reducible and `λ₁ = 0`.
* **The source's division rate fails irreducibility.** With `β(z) = 1 - z/ẑ`, the source's
  example, `β(ẑ) = 0`, and `A` is reducible for every strategy.
* **One plasmid class.** With `ẑ = 1`, `A` is the irreducible `1 × 1` zero matrix for every
  strategy, so `λ₁ = 0` and every strategy in `[0, 1/2]` is evolutionarily stable.
* **The long-run growth rate.** In the environment without the antibiotic until `t = 5` and with
  it afterwards, the average net rate of plasmid-free cells tends to `β(0, true) - μ(0, true)`.
-/

open scoped Matrix
open MetaMathlibExt.Matrix
open Domains.Biology.Ecology.PlasmidSegregation
open Filter Topology

namespace DomainsTest.Biology.Ecology.PlasmidSegregation

/-! ### Two plasmid classes -/

-- `ẑ = 2`, `b = 2`, `β ≡ 1`, `β(0, α) = 1` and `μ(0, α) = 0`.
private abbrev twoClass : PlasmidLoadParams := ⟨2, 2, fun _ => 1, fun _ => 1, fun _ => 0⟩

/-- At `q = 1/2`, `k(1; 2) = 1`, `k(2; 2) = 1/2` and `k(0; 2) = 1/2`, and the binomial
probabilities of `z₀ = 2` sum to `1`. -/
example : segregationKernel (1 / 2) 1 2 = 1 ∧ segregationKernel (1 / 2) 2 2 = 1 / 2 ∧
    segregationKernel (1 / 2) 0 2 = 1 / 2 ∧
    segregationProb (1 / 2) 0 2 + segregationProb (1 / 2) 1 2 +
      segregationProb (1 / 2) 2 2 = 1 := by
  norm_num [segregationKernel, segregationProb]

private theorem twoClass_plasmidBlock :
    twoClass.plasmidBlock (fun _ => 1 / 2) = !![-1, 1; 1, -1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [PlasmidLoadParams.plasmidBlock, PlasmidLoadParams.copyRate, segregationKernel,
      segregationProb]

/-- The block of `p ≡ 1/2` is irreducible. -/
private theorem twoClass_irreducible :
    IsSupportIrreducible (twoClass.plasmidBlock (fun _ => 1 / 2)) :=
  twoClass.isSupportIrreducible_plasmidBlock (by norm_num) (fun _ _ _ => by norm_num)
    (fun _ _ => ⟨by norm_num, le_rfl⟩)

/-- The spectral bound of `p ≡ 1/2` is `(√17 - 3)/4`. -/
example : twoClass.plasmidGrowthBound (fun _ => 1 / 2) = (√17 - 3) / 4 := by
  set l : ℝ := (√17 - 3) / 4 with hl
  have h17 : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h3 : (3 : ℝ) < √17 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlpos : 0 < l := by rw [hl]; linarith
  have hsq : l ^ 2 = 1 / 2 - 3 / 2 * l := by rw [hl]; nlinarith
  refine twoClass.plasmidGrowthBound_eq_of_mulVec_eq_smul (v := ![1, 1 + l]) (by norm_num)
    (fun _ _ _ => by norm_num) (fun _ => ⟨by norm_num, by norm_num⟩) twoClass_irreducible
    (fun i => by
      fin_cases i
      · norm_num
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith) ?_
  rw [twoClass_plasmidBlock]
  funext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [hsq]

/-- For `p ≡ 0` the block is reducible and `λ₁ = 0`. -/
example : ¬ IsSupportIrreducible (twoClass.plasmidBlock 0) ∧ twoClass.plasmidGrowthBound 0 = 0 :=
  ⟨(twoClass.plasmidBlock_zero_reducible (by norm_num) le_rfl).1,
    (twoClass.plasmidBlock_zero_reducible (by norm_num) le_rfl).2.1.csSup_eq⟩

/-! ### The source's division rate -/

-- `ẑ = 2`, `b = 1` and `β(z) = 1 - z/2`.
private noncomputable abbrev decreasingDivision : PlasmidLoadParams :=
  ⟨2, 1, fun z => 1 - z / 2, fun _ => 1, fun _ => 0⟩

/-- With `β(z) = 1 - z/ẑ`, `β(ẑ) = 0`, and the block is reducible for every strategy. -/
example (p : Fin decreasingDivision.maxCopies → ℝ) :
    ¬ IsSupportIrreducible (decreasingDivision.plasmidBlock p) :=
  decreasingDivision.plasmidBlock_reducible_of_divisionRate_eq_zero le_rfl (by norm_num) p

/-! ### One plasmid class -/

-- `ẑ = 1`, `b = 3`, `β ≡ 2`, `β(0, α) = 1` and `μ(0, α) = 0`.
private abbrev oneClass : PlasmidLoadParams := ⟨1, 3, fun _ => 2, fun _ => 1, fun _ => 0⟩

private theorem oneClass_plasmidBlock (p : Fin oneClass.maxCopies → ℝ) :
    oneClass.plasmidBlock p = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [PlasmidLoadParams.plasmidBlock, PlasmidLoadParams.copyRate, segregationKernel,
    segregationProb]

/-- With one plasmid class the block is the irreducible zero matrix, and every strategy in
`[0, 1/2]` is evolutionarily stable. -/
example (p : Fin oneClass.maxCopies → ℝ)
    (hp : p ∈ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) (1 / 2))) :
    IsSupportIrreducible (oneClass.plasmidBlock p) ∧ oneClass.IsSegregationESS p := by
  refine ⟨IsSupportIrreducible.of_subsingleton _, hp, fun q _ => ?_⟩
  simp only [PlasmidLoadParams.plasmidGrowthBound, oneClass_plasmidBlock]
  exact le_rfl

/-! ### The long-run growth rate -/

-- `β(0, ·) = (1, 0)` and `μ(0, ·) = (0, 3)`, without and with the antibiotic.
private abbrev switchAt5 : PlasmidLoadParams :=
  ⟨1, 0, fun _ => 1, fun a => if a then 0 else 1, fun a => if a then 3 else 0⟩

/-- Without the antibiotic until `t = 5` and with it afterwards,
`λ̂₀ = β(0, true) - μ(0, true) = -3`. -/
example : Tendsto (fun t => (∫ s in (0 : ℝ)..t,
      switchAt5.freeNetRate (if 5 ≤ s then true else false)) / t) atTop (𝓝 (-3)) := by
  have h := switchAt5.tendsto_freeNetRate_average_of_eventually_const
    (α := fun s => if 5 ≤ s then true else false) (T := 5) (a := true)
    (Measurable.ite measurableSet_Ici measurable_const measurable_const)
    (fun t ht => ite_eq_left ht)
  have hval : switchAt5.freeNetRate true = -3 := by norm_num [PlasmidLoadParams.freeNetRate]
  rw [hval] at h
  exact h

end DomainsTest.Biology.Ecology.PlasmidSegregation
