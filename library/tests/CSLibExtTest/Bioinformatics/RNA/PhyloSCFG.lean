/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.PhyloSCFG
public import CSLibExtTest.Bioinformatics.Phylogenetics.BranchLengthTree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Phylo-SCFG and fold potential score tests

* On two positions the secondary structures are the empty one and the pair `(0, 1)`.
* The cherry with leaves `false` and `true` on branches of length `0`, where a column whose
  leaves agree on `a` has likelihood `π a` (`BranchLengthTree.columnLik_cherry_zero`). With two
  states, uniform single-nucleotide root distribution `1/2`, di-nucleotide root distribution
  `2/5` on the two mismatched (pairing) states and `1/10` on the two matched ones, fRNA prior
  `1/2` on each of the two structures and background prior `1`:
  * for the columns `false`, `true`, `marginalProb` is `1/2 · 1/4 + 1/2 · 2/5 = 13/40` for the
    fRNA model and `1/4` for the background, the score is `log (13/10) > 0` (also through the
    pair ratio), its value per column `log (13/10) / 2`, and the pair `(0, 1)` is the predicted
    structure;
  * for the columns `false`, `false`, the score is `log (7/10) < 0` and the predicted structure
    is empty.
* Composition: with the di-nucleotide root distribution `q ⊗ q`, `q true = 4/5`, and the columns
  `true`, `true`, the score is `log (89/50) > 0` for the uniform single-nucleotide root
  distribution, from composition alone, and `0` for its averaged marginal
  `averagedMarginalRoot (q ⊗ q) = q`, as EvoFold takes it.
* The averaged marginal rate matrix: for two sites evolving independently under `unitRate`, with
  `π₂ = q ⊗ q`, it is `unitRate`; for the left site under `unitRate` with distribution `q` and the
  right one under `rate₂₃` with distribution `r`, it is `(unitRate + rate₂₃) / 2`; for `π₂`
  concentrated on `(false, false)`, its row `true`, where both marginals vanish, is `0`, and its
  row `false` is that of `unitRate`.
* Non-vacuity of the positivity hypotheses: with rate matrices with unit jump rates and branches
  of length `1`, all column likelihoods are positive, so the score is the log-likelihood ratio.
-/

namespace Cslib.Bioinformatics.RNA.PhyloSCFG

open Finset ProbabilityTheory Cslib.Bioinformatics.RNA.Nussinov
open Cslib.Bioinformatics.Phylogenetics BranchLengthTree

/-- The secondary structures on two positions: the empty one and the pair `(0, 1)`. -/
theorem structures_two :
    PartitionFunction.structures (fun _ _ : Unit => True) 0 (List.replicate 2 ()) =
      {∅, {(0, 1)}} := by
  ext σ
  rw [PartitionFunction.mem_structures, mem_insert, mem_singleton]
  constructor
  · intro h
    have hsub : σ ⊆ {(0, 1)} := by
      intro p hp
      have hl := h.loop p hp
      obtain ⟨a, b, ha, hb, -⟩ := h.compl p hp
      have h₁ := (List.getElem?_eq_some_iff.mp ha).choose
      have h₂ := (List.getElem?_eq_some_iff.mp hb).choose
      simp only [List.length_replicate] at h₁ h₂
      rw [mem_singleton]
      exact Prod.ext (show p.1 = 0 by omega) (show p.2 = 1 by omega)
    exact subset_singleton_iff.1 hsub
  · rintro (rfl | rfl) <;> constructor <;> simp

/-- Uniform single-nucleotide root distribution. -/
noncomputable def π₁ : Bool → ℝ := fun _ => 1 / 2

/-- Di-nucleotide root distribution favoring the mismatched (pairing) states. -/
noncomputable def π₂ : Bool × Bool → ℝ := fun p => if p.1 = p.2 then 1 / 10 else 2 / 5

/-- fRNA structure prior: `1/2` on the empty structure and on `{(0, 1)}`. -/
noncomputable def prior₀ : Finset (ℕ × ℕ) → ℝ :=
  fun σ => if σ = ∅ then 1 / 2 else if σ = {(0, 1)} then 1 / 2 else 0

/-- Two columns, `false` then `true`, each the same at both leaves. -/
def xPair : ℕ → Bool → Bool := fun i _ => decide (i = 1)

/-- Two columns, both `false` at both leaves. -/
def xSame : ℕ → Bool → Bool := fun _ _ => false

/-- Two columns, both `true` at both leaves. -/
def xTrue : ℕ → Bool → Bool := fun _ _ => true

private theorem xPair_zero : xPair 0 = fun _ => false := rfl

private theorem xPair_one : xPair 1 = fun _ => true := rfl

private theorem xSame_apply (i : ℕ) : xSame i = fun _ => false := rfl

private theorem xTrue_apply (i : ℕ) : xTrue i = fun _ => true := rfl

private theorem jointProb_xPair_empty :
    jointProb (cherry 0) 0 π₁ 0 π₂ prior₀ 2 xPair ∅ = 1 / 8 := by
  simp [jointProb, prior₀, xPair_zero, xPair_one, columnLik_cherry_zero, π₁, prod_range_succ]
  norm_num

private theorem jointProb_xPair_pair :
    jointProb (cherry 0) 0 π₁ 0 π₂ prior₀ 2 xPair {(0, 1)} = 1 / 5 := by
  rw [jointProb, prod_filter]
  simp [prior₀, xPair, columnLik_cherry_zero, π₂, prod_range_succ]
  norm_num

private theorem jointProb_xSame_empty :
    jointProb (cherry 0) 0 π₁ 0 π₂ prior₀ 2 xSame ∅ = 1 / 8 := by
  simp [jointProb, prior₀, xSame_apply, columnLik_cherry_zero, π₁]
  norm_num

private theorem jointProb_xSame_pair :
    jointProb (cherry 0) 0 π₁ 0 π₂ prior₀ 2 xSame {(0, 1)} = 1 / 20 := by
  rw [jointProb, prod_filter]
  simp [prior₀, xSame, columnLik_cherry_zero, π₂, prod_range_succ]
  norm_num

private theorem sum_structures_two (f : Finset (ℕ × ℕ) → ℝ) :
    ∑ σ ∈ PartitionFunction.structures (fun _ _ : Unit => True) 0 (List.replicate 2 ()), f σ =
      f ∅ + f {(0, 1)} := by
  rw [structures_two, sum_insert (by simp), sum_singleton]

private theorem background_two (x : ℕ → Bool → Bool) (a b : Bool) (h₀ : x 0 = fun _ => a)
    (h₁ : x 1 = fun _ => b) :
    marginalProb (cherry 0) 0 π₁ 0 π₂ (fun σ => if σ = ∅ then 1 else 0) 2 x = 1 / 4 := by
  rw [marginalProb_background]
  simp [prod_range_succ, h₀, h₁, columnLik_cherry_zero, π₁]
  norm_num

/-- The score of the columns `false`, `true` is `log (13/10)`. -/
theorem foldPotentialScore_xPair :
    foldPotentialScore (cherry 0) 0 π₁ 0 π₂ prior₀ 1 2 xPair = Real.log (13 / 10) := by
  rw [foldPotentialScore, marginalProb_eq_sum_structures, sum_structures_two,
    jointProb_xPair_empty, jointProb_xPair_pair,
    background_two xPair false true (by funext; simp [xPair]) (by funext; simp [xPair])]
  norm_num

example : 0 < foldPotentialScore (cherry 0) 0 π₁ 0 π₂ prior₀ 1 2 xPair := by
  rw [foldPotentialScore_xPair]
  exact Real.log_pos (by norm_num)

/-- Per column, over the two columns, the score is `log (13/10) / 2`. -/
example : normalizedFoldPotentialScore (cherry 0) 0 π₁ 0 π₂ prior₀ 1 2 xPair =
    Real.log (13 / 10) / 2 := by
  rw [normalizedFoldPotentialScore, foldPotentialScore_xPair]
  norm_num

/-- The same value through the pair ratio `(2/5) / (1/2 · 1/2) = 8/5`:
`log (1/2 + 1/2 · 8/5) = log (13/10)`. -/
example : foldPotentialScore (cherry 0) 0 π₁ 0 π₂ prior₀ 1 2 xPair = Real.log (13 / 10) := by
  rw [foldPotentialScore_eq_log_sum_pairRatio (fun i hi => by
      interval_cases i <;> simp [xPair_zero, xPair_one, columnLik_cherry_zero, π₁]),
    sum_structures_two]
  simp [prior₀, xPair, xPair_zero, xPair_one, columnLik_cherry_zero, π₁, π₂]
  norm_num

/-- For the columns `false`, `true` the pair `(0, 1)` is the predicted structure. -/
example : IsPredictedStructure (cherry 0) 0 π₁ 0 π₂ prior₀ 2 xPair {(0, 1)} := by
  refine ⟨(PartitionFunction.mem_structures _ _ _ _).1 (by rw [structures_two]; simp),
    fun τ hτ => ?_⟩
  have h := (PartitionFunction.mem_structures _ _ _ _).2 hτ
  rw [structures_two, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · rw [jointProb_xPair_empty, jointProb_xPair_pair]
    norm_num
  · exact le_rfl

/-- The score of the columns `false`, `false` is `log (7/10)`. -/
theorem foldPotentialScore_xSame :
    foldPotentialScore (cherry 0) 0 π₁ 0 π₂ prior₀ 1 2 xSame = Real.log (7 / 10) := by
  rw [foldPotentialScore, marginalProb_eq_sum_structures, sum_structures_two,
    jointProb_xSame_empty, jointProb_xSame_pair,
    background_two xSame false false (by funext; simp [xSame]) (by funext; simp [xSame])]
  norm_num

example : foldPotentialScore (cherry 0) 0 π₁ 0 π₂ prior₀ 1 2 xSame < 0 := by
  rw [foldPotentialScore_xSame]
  exact Real.log_neg (by norm_num) (by norm_num)

/-- For the columns `false`, `false` the predicted structure is empty. -/
example : IsPredictedStructure (cherry 0) 0 π₁ 0 π₂ prior₀ 2 xSame ∅ := by
  refine ⟨isStructure_empty 2, fun τ hτ => ?_⟩
  have h := (PartitionFunction.mem_structures _ _ _ _).2 hτ
  rw [structures_two, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · exact le_rfl
  · rw [jointProb_xSame_empty, jointProb_xSame_pair]
    norm_num

/-! ### Composition -/

/-- A nucleotide distribution biased towards `true`. -/
noncomputable def q : Bool → ℝ := fun b => if b then 4 / 5 else 1 / 5

/-- The product di-nucleotide distribution `q ⊗ q`, with no pairing preference. -/
noncomputable def qq : Bool × Bool → ℝ := fun p => q p.1 * q p.2

/-- The averaged marginal of `q ⊗ q` is `q`. -/
theorem averagedMarginalRoot_qq : averagedMarginalRoot qq = q := by
  funext a
  cases a <;> norm_num [averagedMarginalRoot, qq, q]

/-- With the uniform single-nucleotide root distribution, the columns `true`, `true` score
`log (89/50)` against `q ⊗ q`, from composition alone. -/
theorem foldPotentialScore_xTrue_uniform :
    foldPotentialScore (cherry 0) 0 π₁ 0 qq prior₀ 1 2 xTrue = Real.log (89 / 50) := by
  rw [foldPotentialScore, marginalProb_eq_sum_structures, sum_structures_two,
    marginalProb_background]
  rw [jointProb, jointProb, prod_filter, prod_filter]
  simp [prior₀, xTrue_apply, columnLik_cherry_zero, π₁, qq, q, prod_range_succ]
  norm_num

example : 0 < foldPotentialScore (cherry 0) 0 π₁ 0 qq prior₀ 1 2 xTrue := by
  rw [foldPotentialScore_xTrue_uniform]
  exact Real.log_pos (by norm_num)

/-- With EvoFold's averaged marginal `π₁ = averagedMarginalRoot (q ⊗ q) = q`, the columns
`true`, `true` score `0`. -/
example :
    foldPotentialScore (cherry 0) 0 (averagedMarginalRoot qq) 0 qq prior₀ 1 2 xTrue = 0 := by
  rw [averagedMarginalRoot_qq, foldPotentialScore, marginalProb_eq_sum_structures,
    sum_structures_two, marginalProb_background]
  rw [jointProb, jointProb, prod_filter, prod_filter]
  simp [prior₀, xTrue_apply, columnLik_cherry_zero, qq, q, prod_range_succ]
  norm_num

/-! ### EvoFold's averaged marginal rate matrix -/

/-- Two sites evolving independently, the left one under the rate matrix `Q` and the right one
under `R`: the rate from `(a, c)` to `(b, d)` is `Q a b` if `c = d`, plus `R c d` if `a = b`. -/
noncomputable def indepRate (Q R : Matrix Bool Bool ℝ) :
    Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  fun x y => Q x.1 y.1 * (if x.2 = y.2 then 1 else 0) + (if x.1 = y.1 then 1 else 0) * R x.2 y.2

/-- For two sites evolving independently under `unitRate`, with the product distribution `q ⊗ q`,
the averaged marginal rate matrix is the rate matrix of one site. -/
example : averagedMarginalRate (indepRate unitRate unitRate) qq = unitRate := by
  funext a b
  cases a <;> cases b <;> norm_num [averagedMarginalRate, indepRate, unitRate, qq, q]

/-- A second two-state rate matrix, with rate `2` from `false` and `3` from `true`. -/
def rate₂₃ : Matrix Bool Bool ℝ :=
  fun a b => if a = b then (if a then -3 else -2) else (if a then 3 else 2)

/-- A second nucleotide distribution, biased towards `false`. -/
noncomputable def r : Bool → ℝ := fun b => if b then 1 / 4 else 3 / 4

/-- The product distribution `q ⊗ r`, different on the two sites. -/
noncomputable def qr : Bool × Bool → ℝ := fun p => q p.1 * r p.2

/-- For the left site evolving under `unitRate` with distribution `q` and the right one under
`rate₂₃` with distribution `r`, the averaged marginal rate matrix is the average
`(unitRate + rate₂₃) / 2` of the two sites' rate matrices: the left marginal rate is `unitRate`,
weighted by `r`, and the right one `rate₂₃`, weighted by `q`. -/
example : averagedMarginalRate (indepRate unitRate rate₂₃) qr =
    fun a b => (unitRate a b + rate₂₃ a b) / 2 := by
  funext a b
  cases a <;> cases b <;> norm_num [averagedMarginalRate, indepRate, unitRate, rate₂₃, qr, q, r]

/-- A di-nucleotide distribution concentrated on `(false, false)`, so both marginals of `true`
vanish. -/
noncomputable def δff : Bool × Bool → ℝ := fun p => if p = (false, false) then 1 else 0

/-- Where both marginals vanish, the row of the averaged marginal rate matrix is `0`
(by `x / 0 = 0`). -/
example (b : Bool) : averagedMarginalRate (indepRate unitRate unitRate) δff true b = 0 := by
  cases b <;> simp [averagedMarginalRate, δff]

/-- The other row is that of one site under `unitRate`. -/
example (b : Bool) :
    averagedMarginalRate (indepRate unitRate unitRate) δff false b = unitRate false b := by
  cases b <;> norm_num [averagedMarginalRate, indepRate, unitRate, δff]

/-! ### Non-vacuity of the positivity hypotheses -/

/-- A rate matrix on the four di-nucleotide states with unit jump rates. -/
def unitRate₂ : Matrix (Bool × Bool) (Bool × Bool) ℝ := fun a b => if a = b then -3 else 1

theorem isRateMatrix_unitRate₂ : IsRateMatrix unitRate₂ :=
  ⟨fun i j h => by simp [unitRate₂, h], fun i => by
    obtain ⟨a, b⟩ := i
    cases a <;> cases b <;> norm_num [unitRate₂, Fintype.sum_prod_type]⟩

theorem columnLik_unitRate_pos (c : Bool → Bool) : 0 < columnLik (cherry 1) unitRate π₁ c :=
  columnLik_pos isRateMatrix_unitRate (fun i j h => by simp [unitRate, h]) lengthsPos_cherry
    (fun _ => by norm_num [π₁]) c

theorem columnLik_unitRate₂_pos (c : Bool → Bool × Bool) :
    0 < columnLik (cherry 1) unitRate₂ π₂ c :=
  columnLik_pos isRateMatrix_unitRate₂ (fun i j h => by simp [unitRate₂, h]) lengthsPos_cherry
    (fun p => by unfold π₂; split_ifs <;> norm_num) c

theorem prior₀_nonneg (σ : Finset (ℕ × ℕ)) : 0 ≤ prior₀ σ := by
  unfold prior₀
  split_ifs <;> norm_num

/-- With positive rates and branch lengths, the score of any alignment is the log-likelihood
ratio. -/
example (L : ℕ) (x : ℕ → Bool → Bool) :
    foldPotentialScore (cherry 1) unitRate π₁ unitRate₂ π₂ prior₀ 1 L x =
      Real.log (marginalProb (cherry 1) unitRate π₁ unitRate₂ π₂ prior₀ L x) -
        Real.log (marginalProb (cherry 1) unitRate π₁ unitRate₂ π₂
          (fun σ => if σ = ∅ then 1 else 0) L x) :=
  foldPotentialScore_eq_log_sub_log
    (marginalProb_pos prior₀_nonneg (by norm_num [prior₀]) columnLik_unitRate_pos
      fun c => (columnLik_unitRate₂_pos c).le).ne'
    (marginalProb_pos (fun σ => by split_ifs <;> norm_num) (by norm_num)
      columnLik_unitRate_pos fun c => (columnLik_unitRate₂_pos c).le).ne'

end Cslib.Bioinformatics.RNA.PhyloSCFG
