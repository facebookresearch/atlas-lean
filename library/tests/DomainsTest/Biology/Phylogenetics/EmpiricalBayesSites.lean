/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.EmpiricalBayesSiteIdentification
import Mathlib.Tactic.NormNum

/-!
# Tests for empirical Bayes identification of positively selected sites

On a tree with one leaf every site likelihood is the frequency of the leaf's codon, whatever the
ratio `ω`, so the data carry no information about the classes:

* the NEB posterior class probabilities are the class proportions, and under M2a the NEB
  posterior probability of `ω > 1` is the proportion `1 - p₀ - p₁` of the positively selected
  class; under M1a it is `0`, as M1a has no such class (`nebSelectedProb_eq_zero`);
* every parameter vector of M2a is a maximum-likelihood estimate with the codon frequencies held
  (`IsSiteModelMLE` is satisfiable), and with estimated codon frequencies the joint fits include
  data whose codon frequencies differ from those held;
* on a grid of two parameter vectors of M2a with equal prior weights the BEB weights are `1/2`
  each, and the BEB posterior probability of `ω > 1` and posterior mean of `ω` are the averages of
  the NEB values;
* the likelihood ratio test of M1a against M2a, each model fitted over its parameters, the
  branch lengths and `κ`, rejects at no level below `1`, so no site is identified, although its
  BEB posterior probability of `ω > 1` exceeds the cutoff `1/4`; against a null model whose
  proportions sum to `1/2`, M2a is preferred at the level `9/10` and the site is identified;
* the BEB posterior standard deviation of `ω` on the grid is `√(1171/1600)`;
* for one site, the BEB posterior probability of `ω > 1` computed from the joint weights of
  `empiricalBayes_siteIdentification` is `3/8` as well, and the joint test of `SiteModelJointLRT`
  does not reject M1a in favour of M2a either.
-/

namespace DomainsTest.Biology.Phylogenetics.EmpiricalBayesSites

open Finset
open Domains.Biology.Phylogenetics.EmpiricalBayesSites
open Domains.Biology.Phylogenetics.SiteModelLRT
open MathlibExt.Probability.Statistics.NestedMixtureLRT (mixtureLik mixtureLogLik
  chiSquareLRTRejects_two_iff)
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)

-- Two codon states, `AAA` and `AAG` (both lysine), of frequency `1/2`, on a tree with one leaf.
private noncomputable def leafData : CodonModelData Unit (Fin 2) ℕ :=
  ⟨.leaf (), fun _ => 1 / 2, ![![0, 0, 0], ![0, 0, 2]], fun _ => 0, 1⟩

-- On a tree with one leaf the codon site likelihood is the frequency of the leaf's codon.
private theorem siteLik_leaf (D : CodonModelData Unit (Fin 2) ℕ) (hD : D.tree = .leaf ())
    (ω : ℝ) (x : Unit → Fin 2) : D.siteLik ω x = D.freq (x ()) := by
  rw [CodonModelData.siteLik_eq_sum_prune, hD]
  simp [BranchLengthTree.toTree, Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning.prune,
    Pi.single_apply]

-- So the site likelihood of a site model is the sum of its proportions times that frequency.
private theorem siteModel_siteLik_leaf (M : SiteModel) (D : CodonModelData Unit (Fin 2) ℕ)
    (hD : D.tree = .leaf ()) (θ : Fin M.dim → ℝ) (x : Unit → Fin 2) :
    M.siteLik D θ x = (∑ k, M.prop θ k) * D.freq (x ()) := by
  simp only [SiteModel.siteLik, mixtureLik, siteLik_leaf D hD, sum_mul]

-- Under M2a the proportions sum to `1` for every parameter vector, so every site likelihood is
-- `1/2`.
private theorem m2a_siteLik (θ : Fin 4 → ℝ) (x : Unit → Fin 2) :
    m2a.siteLik leafData θ x = 1 / 2 := by
  rw [siteModel_siteLik_leaf m2a leafData rfl]
  simp [Fin.sum_univ_three, leafData]

private theorem m1a_siteLik (θ : Fin 2 → ℝ) (x : Unit → Fin 2) :
    m1a.siteLik leafData θ x = 1 / 2 := by
  rw [siteModel_siteLik_leaf m1a leafData rfl]
  simp [Fin.sum_univ_two, leafData]

-- The NEB posterior class probabilities of M2a on the tree with one leaf are its proportions.
private theorem nebPosterior_m2a (θ : Fin 4 → ℝ) (x : Unit → Fin 2) (k : Fin 3) :
    nebPosterior m2a leafData θ x k = m2a.prop θ k := by
  rw [nebPosterior, m2a_siteLik, siteLik_leaf leafData rfl]
  simp [leafData]

-- Under M2a, with `ω₀ ≤ 1` and `ω₂ > 1`, the NEB posterior probability of `ω > 1` is the
-- proportion `1 - p₀ - p₁` of the positively selected class.
private theorem nebSelectedProb_m2a {θ : Fin 4 → ℝ} (h2 : θ 2 ≤ 1) (h3 : 1 < θ 3)
    (x : Unit → Fin 2) : nebSelectedProb m2a leafData θ x = 1 - θ 0 - θ 1 := by
  have hf : (univ.filter fun k : Fin 3 => 1 < m2a.omega θ k) = {2} := by
    ext k
    fin_cases k <;> simp [not_lt.2 h2, h3]
  rw [nebSelectedProb, hf, sum_singleton, nebPosterior_m2a]
  rfl

private theorem leafData_admissible : leafData.IsAdmissible :=
  ⟨trivial, fun _ => by norm_num [leafData], by simp [leafData], by norm_num [leafData]⟩

-- The tree of a joint fit for `leafData` is the tree with one leaf.
private theorem tree_eq_leaf {D' : CodonModelData Unit (Fin 2) ℕ}
    (hshape : treeShape D'.tree = treeShape leafData.tree) : D'.tree = .leaf () := by
  cases ht : D'.tree with
  | leaf l => rfl
  | node a l b r =>
    rw [ht] at hshape
    simp [leafData, treeShape] at hshape

-- A site model whose proportions sum to `s` on its parameter set has log-likelihood
-- `n log (s / 2)` at every joint fit for `leafData`.
private theorem logLik_of_isJointFit {M : SiteModel} {s : ℝ}
    (hM : ∀ θ ∈ M.space, ∑ k, M.prop θ k = s) {n : ℕ} {X : Fin n → Unit → Fin 2}
    {D' : CodonModelData Unit (Fin 2) ℕ} {θ' : Fin M.dim → ℝ}
    (hfit : IsJointFit M leafData false X D' θ') :
    M.logLik D' θ' X = ∑ _h : Fin n, Real.log (s * (1 / 2)) := by
  obtain ⟨-, hshape, hfreq, -, -, hθ', -⟩ := hfit
  simp only [SiteModel.logLik, mixtureLogLik]
  refine sum_congr rfl fun h _ => ?_
  change Real.log (M.siteLik D' θ' (X h)) = _
  rw [siteModel_siteLik_leaf M D' (tree_eq_leaf hshape), hM θ' hθ', hfreq rfl]
  rfl

private theorem isJointFit_leafData {M : SiteModel} {s : ℝ} (hs : 0 < s)
    (hM : ∀ θ ∈ M.space, ∑ k, M.prop θ k = s) {n : ℕ} (X : Fin n → Unit → Fin 2)
    {θ : Fin M.dim → ℝ} (hθ : θ ∈ M.space) (b : Bool) : IsJointFit M leafData b X leafData θ :=
  ⟨leafData_admissible, rfl, fun _ => rfl, rfl, rfl, hθ, fun h => by
    rw [siteModel_siteLik_leaf M leafData rfl, hM θ hθ]
    exact mul_pos hs (by norm_num [leafData])⟩

-- Such a model's maximized log-likelihood over its joint fits is `n log (s / 2)`.
private theorem jointMaxLogLik_leaf {M : SiteModel} {s : ℝ} (hs : 0 < s)
    (hM : ∀ θ ∈ M.space, ∑ k, M.prop θ k = s) (hne : M.space.Nonempty) {n : ℕ}
    (X : Fin n → Unit → Fin 2) :
    jointMaxLogLik M leafData false X = ∑ _h : Fin n, Real.log (s * (1 / 2)) := by
  obtain ⟨θ₀, hθ₀⟩ := hne
  have hset : {ℓ | ∃ (D' : CodonModelData Unit (Fin 2) ℕ) (θ' : Fin M.dim → ℝ),
      IsJointFit M leafData false X D' θ' ∧ M.logLik D' θ' X = ℓ} =
      {∑ _h : Fin n, Real.log (s * (1 / 2))} := by
    ext ℓ
    constructor
    · rintro ⟨D', θ', hfit, rfl⟩
      exact Set.mem_singleton_iff.2 (logLik_of_isJointFit hM hfit)
    · intro hℓ
      rw [Set.mem_singleton_iff] at hℓ
      subst hℓ
      exact ⟨leafData, θ₀, isJointFit_leafData hs hM X hθ₀ false,
        logLik_of_isJointFit hM (isJointFit_leafData hs hM X hθ₀ false)⟩
  rw [jointMaxLogLik, hset, csSup_singleton]

private theorem hM1 : ∀ θ ∈ m1a.space, ∑ k, m1a.prop θ k = 1 := fun θ _ => by
  simp [Fin.sum_univ_two]

private theorem hM2 : ∀ θ ∈ m2a.space, ∑ k, m2a.prop θ k = 1 := fun θ _ => by
  simp [Fin.sum_univ_three]

-- A parameter vector of M2a: `p₀ = 1/5`, `p₁ = 3/10`, `ω₀ = 1/2`, `ω₂ = 2`.
private noncomputable def θ₁ : Fin 4 → ℝ := ![1 / 5, 3 / 10, 1 / 2, 2]

-- Another: `p₀ = 1/2`, `p₁ = 1/4`, `ω₀ = 1/2`, `ω₂ = 3`.
private noncomputable def θ₂ : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 2, 3]

/-! ### Naive empirical Bayes -/

-- The NEB posterior probability of `ω > 1` at `θ₁` is `1/2`.
example (x : Unit → Fin 2) : nebSelectedProb m2a leafData θ₁ x = 1 / 2 := by
  rw [nebSelectedProb_m2a (by norm_num [θ₁]) (by norm_num [θ₁])]
  norm_num [θ₁]

-- Under M1a, which has no positively selected class, it is `0`.
example (x : Unit → Fin 2) : nebSelectedProb m1a leafData ![1 / 2, 1 / 2] x = 0 := by
  have hθ : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ m1a.space := by norm_num [m1a]
  exact nebSelectedProb_eq_zero isAdmissible_m1a hθ (not_hasPositiveSelection_m1a hθ) _ _

-- Every parameter vector of M2a is a maximum-likelihood estimate on the tree with one leaf.
example {n : ℕ} (X : Fin n → Unit → Fin 2) : IsSiteModelMLE m2a leafData false X θ₁ := by
  have hθ₁ : θ₁ ∈ m2a.space := by norm_num [θ₁, m2a]
  refine ⟨isJointFit_leafData one_pos hM2 X hθ₁ false, fun D' θ' hfit => ?_⟩
  exact ((logLik_of_isJointFit hM2 hfit).trans
    (logLik_of_isJointFit hM2 (isJointFit_leafData one_pos hM2 X hθ₁ false)).symm).le

-- `leafData` with the codon frequencies `(1, 0)`.
private noncomputable def leafData₁ : CodonModelData Unit (Fin 2) ℕ :=
  ⟨.leaf (), ![1, 0], ![![0, 0, 0], ![0, 0, 2]], fun _ => 0, 1⟩

-- With estimated codon frequencies, `leafData₁` and `θ₁` are a joint fit for an alignment of the
-- codon `AAA`; with the codon frequencies of `leafData` held, they are not.
example (X : Fin 1 → Unit → Fin 2) (hX : ∀ h, X h () = 0) :
    IsJointFit m2a leafData true X leafData₁ θ₁ ∧
      ¬IsJointFit m2a leafData false X leafData₁ θ₁ := by
  have hθ₁ : θ₁ ∈ m2a.space := by norm_num [θ₁, m2a]
  refine ⟨⟨⟨trivial, fun c => by fin_cases c <;> simp [leafData₁], by simp [leafData₁],
    by norm_num [leafData₁]⟩, rfl, fun h => absurd h (by decide), rfl, rfl, hθ₁, fun h => ?_⟩,
    fun hfit => ?_⟩
  · rw [siteModel_siteLik_leaf m2a leafData₁ rfl, hX h]
    simp [Fin.sum_univ_three, leafData₁]
  · have h0 := congrFun (hfit.2.2.1 rfl) 0
    norm_num [leafData₁, leafData] at h0

/-! ### Bayes empirical Bayes -/

-- The grid `θ₁, θ₂` with equal prior weights.
private noncomputable def grid : Fin 2 → Fin 4 → ℝ := ![θ₁, θ₂]

private theorem bebWeight_grid {n : ℕ} (X : Fin n → Unit → Fin 2) (g : Fin 2) :
    bebWeight m2a leafData grid (fun _ => 1 / 2) X g = 1 / 2 := by
  have hL : ∀ θ, alignLik m2a leafData θ X = (1 / 2) ^ n := fun θ => by
    simp [alignLik, m2a_siteLik]
  simp only [bebWeight, hL, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  norm_num

-- The BEB posterior probability of `ω > 1` averages the NEB values `1/2` and `1/4`.
private theorem bebSelectedProb_grid {n : ℕ} (X : Fin n → Unit → Fin 2) (h : Fin n) :
    bebSelectedProb m2a leafData grid (fun _ => 1 / 2) X h = 3 / 8 := by
  simp only [bebSelectedProb, bebWeight_grid, Fin.sum_univ_two]
  rw [show grid 0 = θ₁ from rfl, show grid 1 = θ₂ from rfl,
    nebSelectedProb_m2a (by norm_num [θ₁]) (by norm_num [θ₁]),
    nebSelectedProb_m2a (by norm_num [θ₂]) (by norm_num [θ₂])]
  norm_num [θ₁, θ₂]

-- The BEB posterior mean of `ω` averages the NEB means `7/5` and `5/4`.
private theorem bebMeanOmega_grid {n : ℕ} (X : Fin n → Unit → Fin 2) (h : Fin n) :
    bebMeanOmega m2a leafData grid (fun _ => 1 / 2) X h = 53 / 40 := by
  simp only [bebMeanOmega, bebWeight_grid, Fin.sum_univ_two, nebPosterior_m2a,
    Fin.sum_univ_three]
  simp [grid, θ₁, θ₂]
  norm_num

-- The BEB posterior standard deviation of `ω` is the square root of its posterior variance
-- `1171/1600` about the mean `53/40`.
example {n : ℕ} (X : Fin n → Unit → Fin 2) (h : Fin n) :
    bebSDOmega m2a leafData grid (fun _ => 1 / 2) X h = Real.sqrt (1171 / 1600) := by
  rw [bebSDOmega, bebMeanOmega_grid X h]
  congr 1
  simp only [bebWeight_grid, Fin.sum_univ_two, nebPosterior_m2a, Fin.sum_univ_three]
  simp [grid, θ₁, θ₂]
  norm_num

-- The BEB posterior class probabilities of a site sum to `1`.
example {n : ℕ} (X : Fin n → Unit → Fin 2) (h : Fin n) :
    ∑ k, bebPosterior m2a leafData grid (fun _ => 1 / 2) X h k = 1 := by
  refine sum_bebPosterior _ _ _ _ X ?_ h
  simp [alignLik, m2a_siteLik]

/-! ### Identification after the likelihood ratio test -/

-- On the tree with one leaf the joint fits of M1a and M2a all have the log-likelihood
-- `n log (1/2)`, so the test of M1a against M2a rejects at no level below `1`, and no site is
-- identified, though the BEB posterior probability `3/8` of `ω > 1` exceeds the cutoff `1/4`.
private theorem not_isIdentifiedSite {n : ℕ} (X : Fin n → Unit → Fin 2) (h : Fin n) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ¬IsIdentifiedSite m1a m2a leafData false grid (fun _ => 1 / 2) X a (1 / 4) h := by
  rintro ⟨hrej, -⟩
  have h0 := jointMaxLogLik_leaf (M := m1a) one_pos hM1 ⟨![1 / 2, 1 / 2], by norm_num [m1a]⟩ X
  have h1 := jointMaxLogLik_leaf (M := m2a) one_pos hM2 ⟨θ₁, by norm_num [θ₁, m2a]⟩ X
  rw [JointLRTRejects, show m2a.dim - m1a.dim = 2 from rfl, chiSquareLRTRejects_two_iff ha, h0,
    h1, sub_self, Real.exp_zero] at hrej
  exact absurd ha.2 (not_lt.2 hrej.le)

-- A null model with one class of proportion `1/2` and two unused parameters; its proportions sum
-- to `1/2`, so on the tree with one leaf it fits every alignment worse than M2a.
private noncomputable abbrev halfModel : SiteModel where
  dim := 2
  K := 1
  space := Set.univ
  prop := fun _ _ => 1 / 2
  omega := fun _ _ => 1

-- With one site, the test of `halfModel` against M2a has statistic `2 log 2` and rejects at the
-- level `9/10`, and the site, with BEB posterior probability `3/8` of `ω > 1`, is identified at
-- the cutoff `1/4`.
example (X : Fin 1 → Unit → Fin 2) :
    IsIdentifiedSite halfModel m2a leafData false grid (fun _ => 1 / 2) X (9 / 10) (1 / 4) 0 := by
  refine ⟨?_, by rw [bebSelectedProb_grid]; norm_num⟩
  have h0 := jointMaxLogLik_leaf (M := halfModel) (s := 1 / 2) (by norm_num)
    (fun θ _ => by simp) ⟨0, trivial⟩ X
  have h1 := jointMaxLogLik_leaf (M := m2a) one_pos hM2 ⟨θ₁, by norm_num [θ₁, m2a]⟩ X
  rw [JointLRTRejects, show m2a.dim - halfModel.dim = 2 from rfl,
    chiSquareLRTRejects_two_iff ⟨by norm_num, by norm_num⟩, h0, h1, Fin.sum_univ_one,
    Fin.sum_univ_one, ← Real.log_div (by norm_num) (by norm_num), Real.exp_log (by norm_num)]
  norm_num

/-! ### The values as posterior quantities -/

private theorem grid_mem (g : Fin 2) : grid g ∈ m2a.space := by
  fin_cases g <;> norm_num [grid, θ₁, θ₂, m2a]

-- For one site the joint weights of the grid point and the class give the BEB posterior probability
-- `3/8` of `ω > 1` without the NEB values.
example (X : Fin 1 → Unit → Fin 2) :
    bebSelectedProb m2a leafData grid (fun _ => 1 / 2) X 0 = 3 / 8 := by
  have hZ : 0 < ∑ g : Fin 2, (1 / 2 : ℝ) * alignLik m2a leafData (grid g) X := by
    simp [alignLik, m2a_siteLik]
  obtain ⟨-, -, -, h⟩ := ((empiricalBayes_siteIdentification isAdmissible_m2a leafData_admissible
    false X).2 grid (fun _ => 1 / 2)).1 grid_mem (fun _ => by norm_num) hZ
  rw [(h 0).2.1]
  have hsum (f : (Fin 1 → Fin 3) → ℝ) : ∑ z, f z = ∑ k, f fun _ => k :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun z =>
      congrArg f (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  simp only [sum_filter, hsum, Fin.sum_univ_two, Fin.sum_univ_three, Fin.prod_univ_one,
    siteLik_leaf leafData rfl]
  simp [grid, θ₁, θ₂, leafData]
  norm_num

-- The joint test of `SiteModelJointLRT` does not reject M1a either: otherwise the site with BEB
-- posterior probability `3/8` would be identified at the cutoff `1/4`.
example (X : Fin 1 → Unit → Fin 2) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ¬WantedExt.Biology.SiteModelLRTWanted.jointLRTRejects m1a m2a leafData false X a := fun h =>
  not_isIdentifiedSite X 0 ha <| (((empiricalBayes_siteIdentification isAdmissible_m2a
    leafData_admissible false X).2 grid (fun _ => 1 / 2)).2 m1a a (1 / 4) 0).mpr
      ⟨h, by rw [bebSelectedProb_grid]; norm_num⟩

end DomainsTest.Biology.Phylogenetics.EmpiricalBayesSites
