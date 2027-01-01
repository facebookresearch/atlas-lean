/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.EmpiricalBayesSites
public import Domains.Biology.Phylogenetics.SiteModelJointLRT

/-!
# Empirical Bayes identification of sites as Bayesian inference

`Domains.Biology.Phylogenetics.EmpiricalBayesSites` defines the naive (NEB) and the Bayes empirical
Bayes (BEB) values of a codon site by formulas. Here they are shown to be the posterior quantities
they are named for.

## Main results

* `empiricalBayes_siteIdentification`: at maximum-likelihood estimates the NEB values are the
  posterior class probabilities of Bayes' theorem; the BEB values are the posterior class
  probabilities, the posterior probability of `ω > 1` and the posterior mean and standard deviation
  of `ω` given the whole alignment, when a prior on a finite grid of parameters is combined with
  independent site classes; and a site is identified only if the likelihood ratio test rejects the
  null model.

## References

* S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
  Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041,
  https://doi.org/10.1093/molbev/msad041, section "Detection of Adaptive Molecular Evolution Under
  Models of Codon Substitution", and Protocol, "Site Models With Heterogeneous ω Across Sites".
-/

public section

open Finset
open MathlibExt.Biology.Phylogenetics.CodonModel Cslib.Bioinformatics.Phylogenetics
open Domains.Biology.Phylogenetics.SiteModelLRT
open WantedExt.Biology.SiteModelLRTWanted (topology jointSpace jointLRTRejects)

namespace Domains.Biology.Phylogenetics.EmpiricalBayesSites

variable {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

-- The weight of the grid point `g`, the site classes `z` and the alignment `X` together.
private noncomputable abbrev jointWeight (M : SiteModel) (D : CodonModelData Lf ι α) {G : Type*}
    (pt : G → Fin M.dim → ℝ) (prior : G → ℝ) {n : ℕ} (X : Fin n → Lf → ι) (g : G)
    (z : Fin n → Fin M.K) : ℝ :=
  prior g * ∏ h, M.prop (pt g) (z h) * D.siteLik (M.omega (pt g) (z h)) (X h)

/-! ### The joint weights -/

-- Summing out the classes of all sites leaves one factor for each site.
private theorem sum_prod_mul {n K : ℕ} (F : Fin n → Fin K → ℝ) (φ : Fin K → ℝ) (h : Fin n) :
    ∑ z : Fin n → Fin K, (∏ i, F i (z i)) * φ (z h) =
      (∑ k, F h k * φ k) * ∏ i ∈ univ.erase h, ∑ k, F i k := by
  have h1 (z : Fin n → Fin K) : (∏ i, F i (z i)) * φ (z h) =
      ∏ i, F i (z i) * if i = h then φ (z i) else 1 := by
    rw [prod_mul_distrib, prod_ite_eq' univ h fun i => φ (z i), ite_eq_left (mem_univ h)]
  simp_rw [h1]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
    fun i k => F i k * if i = h then φ k else 1, ← mul_prod_erase univ _ (mem_univ h)]
  simp only [ite_true]
  congr 1
  refine prod_congr rfl fun i hi => sum_congr rfl fun k _ => ?_
  rw [ite_eq_right (ne_of_mem_erase hi), mul_one]

section Grid

variable {M : SiteModel} {D : CodonModelData Lf ι α} {G : Type*} {pt : G → Fin M.dim → ℝ}
  {prior : G → ℝ} {n : ℕ} {X : Fin n → Lf → ι}

private theorem term_nonneg' (hM : M.IsAdmissible) (hD : D.IsAdmissible)
    (hpt : ∀ g, pt g ∈ M.space) (g : G) (h : Fin n) (k : Fin M.K) :
    0 ≤ M.prop (pt g) k * D.siteLik (M.omega (pt g) k) (X h) :=
  mul_nonneg ((hM _ (hpt g)).1 k) (D.siteLik_mem_Icc hD ((hM _ (hpt g)).2.2 k) _).1

-- Summing out the classes gives the prior weight times the likelihood of the alignment.
private theorem sum_jointWeight (g : G) :
    ∑ z, jointWeight M D pt prior X g z = prior g * alignLik M D (pt g) X := by
  simp only [jointWeight, ← mul_sum, alignLik, siteLik_eq_sum]
  rw [prod_univ_sum, Fintype.piFinset_univ]

-- With a function of the class of the site `h`, it gives the average over its NEB posterior.
private theorem sum_jointWeight_mul (hM : M.IsAdmissible) (hD : D.IsAdmissible)
    (hpt : ∀ g, pt g ∈ M.space) (g : G) (h : Fin n) (φ : Fin M.K → ℝ) :
    ∑ z, jointWeight M D pt prior X g z * φ (z h) =
      prior g * alignLik M D (pt g) X * ∑ k, nebPosterior M D (pt g) (X h) k * φ k := by
  simp only [jointWeight, mul_assoc, ← mul_sum]
  congr 1
  rw [sum_prod_mul (fun i k => M.prop (pt g) k * D.siteLik (M.omega (pt g) k) (X i)) φ h, alignLik,
    ← mul_prod_erase univ _ (mem_univ h)]
  simp only [siteLik_eq_sum]
  rw [mul_right_comm]
  congr 1
  simp only [nebPosterior, siteLik_eq_sum, div_mul_eq_mul_div, ← sum_div]
  by_cases h0 : ∑ k, M.prop (pt g) k * D.siteLik (M.omega (pt g) k) (X h) = 0
  · rw [h0, zero_mul]
    refine sum_eq_zero fun k _ => ?_
    rw [(sum_eq_zero_iff_of_nonneg fun k _ => term_nonneg' hM hD hpt g h k).mp h0 k (mem_univ k),
      zero_mul]
  · rw [mul_div_cancel₀ _ h0]

-- A BEB average is the average under the joint weights.
private theorem sum_bebWeight_mul [Fintype G] (hM : M.IsAdmissible) (hD : D.IsAdmissible)
    (hpt : ∀ g, pt g ∈ M.space) (h : Fin n) (φ : G → Fin M.K → ℝ) :
    ∑ g, bebWeight M D pt prior X g * ∑ k, nebPosterior M D (pt g) (X h) k * φ g k =
      (∑ g, ∑ z, jointWeight M D pt prior X g z * φ g (z h)) /
        ∑ g, ∑ z, jointWeight M D pt prior X g z := by
  simp only [sum_jointWeight, sum_jointWeight_mul hM hD hpt, bebWeight, div_mul_eq_mul_div,
    ← sum_div]

end Grid

/-! ### The likelihood ratio test -/

private theorem treeShape_eq_topology (t : BranchLengthTree Lf) : treeShape t = topology t := by
  induction t with
  | leaf l => rfl
  | node a l b r hl hr => rw [treeShape, topology, hl, hr]

private theorem jointLRTRejects_iff (M₀ M₁ : SiteModel) (D : CodonModelData Lf ι α)
    (estimateFreq : Bool) {n : ℕ} (X : Fin n → Lf → ι) (a : ℝ) :
    JointLRTRejects M₀ M₁ D estimateFreq X a ↔ jointLRTRejects M₀ M₁ D estimateFreq X a := by
  have h (M : SiteModel) : jointMaxLogLik M D estimateFreq X =
      WantedExt.Biology.SiteModelLRTWanted.jointMaxLogLik M D estimateFreq X := by
    refine congrArg sSup (Set.ext fun ℓ => ⟨?_, ?_⟩)
    · rintro ⟨D', θ, ⟨h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
      rw [treeShape_eq_topology, treeShape_eq_topology] at h2
      exact ⟨(θ, D'), ⟨h6, ⟨h1, h2, h4, h5, h3⟩, h7⟩, rfl⟩
    · rintro ⟨⟨θ, D'⟩, ⟨h6, ⟨h1, h2, h4, h5, h3⟩, h7⟩, rfl⟩
      rw [← treeShape_eq_topology, ← treeShape_eq_topology] at h2
      exact ⟨D', θ, ⟨h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
  rw [JointLRTRejects, jointLRTRejects, h, h]

/-- **Empirical Bayes identification of positively selected sites.** Let `M` be an admissible site
model with class proportions `p_k(θ)` and ratios `ω_k(θ)`, `D` admissible codon model data and `X`
an alignment of `n` codon sites `x_h`. Write `f(x | ω)` for the likelihood of a site under the ratio
`ω`.

* **Naive empirical Bayes.** Let `D` and `θ` be a maximum-likelihood estimate (`IsSiteModelMLE`).
  The posterior probability `nebPosterior` that site `h` is from class `k` is
  `p_k f(x_h | ω_k) / ∑ j, p_j f(x_h | ω_j)`. These values are nonnegative and sum to `1` over `k`.
  The posterior probability `nebSelectedProb` of positive selection is their sum over the classes
  with `ω_k > 1`.
* **Bayes empirical Bayes.** Put prior weights `π_g ≥ 0` on a finite grid of parameters `θ_g` of `M`
  that give the alignment a positive weighted likelihood. Given `θ_g`, the sites have independent
  classes, so the grid point `g`, the classes `z_1, …, z_n` and the alignment together have the
  weight `W g z = π_g ∏ h, p_{z_h}(θ_g) f(x_h | ω_{z_h}(θ_g))`. These weights are nonnegative with a
  positive sum `Z`, and `W / Z` is the posterior law of `(g, z)` given the whole alignment. Under
  this law `bebWeight` is the probability of `g`, `bebPosterior` the probability that `z_h = k`,
  `bebSelectedProb` the probability that the ratio of site `h` exceeds `1`, and `bebMeanOmega` and
  `bebSDOmega` are the mean and the standard deviation of that ratio.
* **Identification after the test.** Site `h` is identified (`IsIdentifiedSite`) at the level `a`
  and the cutoff `c` exactly if the likelihood ratio test (`jointLRTRejects`) at level `a` rejects
  the null model `M₀` in favour of `M` and `bebSelectedProb` exceeds `c`.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", and Protocol, "Site Models With
Heterogeneous ω Across Sites", https://doi.org/10.1093/molbev/msad041. -/
theorem empiricalBayes_siteIdentification {M : SiteModel} (hM : M.IsAdmissible)
    {D : CodonModelData Lf ι α} (hD : D.IsAdmissible) (estimateFreq : Bool) {n : ℕ}
    (X : Fin n → Lf → ι) :
    (∀ θ, IsSiteModelMLE M D estimateFreq X θ → ∀ h,
      (∀ k, 0 ≤ nebPosterior M D θ (X h) k ∧ nebPosterior M D θ (X h) k =
        M.prop θ k * D.siteLik (M.omega θ k) (X h) /
          ∑ j, M.prop θ j * D.siteLik (M.omega θ j) (X h)) ∧
      ∑ k, nebPosterior M D θ (X h) k = 1 ∧
      nebSelectedProb M D θ (X h) = ∑ k with 1 < M.omega θ k, nebPosterior M D θ (X h) k) ∧
    ∀ {G : Type*} [Fintype G] (pt : G → Fin M.dim → ℝ) (prior : G → ℝ),
      ((∀ g, pt g ∈ M.space) →
        (∀ g, 0 ≤ prior g) → 0 < ∑ g, prior g * alignLik M D (pt g) X →
        let W : G → (Fin n → Fin M.K) → ℝ := fun g z =>
          prior g * ∏ h, M.prop (pt g) (z h) * D.siteLik (M.omega (pt g) (z h)) (X h)
        let Z := ∑ g, ∑ z, W g z
        (∀ g z, 0 ≤ W g z) ∧ 0 < Z ∧
        (∀ g, bebWeight M D pt prior X g = (∑ z, W g z) / Z) ∧
        ∀ h,
          (∀ k, bebPosterior M D pt prior X h k = (∑ g, ∑ z with z h = k, W g z) / Z) ∧
          bebSelectedProb M D pt prior X h =
            (∑ g, ∑ z with 1 < M.omega (pt g) (z h), W g z) / Z ∧
          bebMeanOmega M D pt prior X h = (∑ g, ∑ z, W g z * M.omega (pt g) (z h)) / Z ∧
          bebSDOmega M D pt prior X h = √((∑ g, ∑ z, W g z *
            (M.omega (pt g) (z h) - bebMeanOmega M D pt prior X h) ^ 2) / Z)) ∧
      ∀ (M₀ : SiteModel) (a c : ℝ) (h : Fin n),
        IsIdentifiedSite M₀ M D estimateFreq pt prior X a c h ↔
          jointLRTRejects M₀ M D estimateFreq X a ∧ c < bebSelectedProb M D pt prior X h := by
  refine ⟨fun θ hθ h => ⟨fun k => ⟨(nebPosterior_mem_Icc hM hD hθ.1.2.2.2.2.2.1 (X h) k).1, rfl⟩,
    sum_nebPosterior M D θ (X h) (hθ.1.2.2.2.2.2.2 h).ne', rfl⟩, ?_⟩
  intro G _ pt prior
  refine ⟨?_, fun M₀ a c h => by rw [IsIdentifiedSite, jointLRTRejects_iff]⟩
  intro hpt hprior hZ W Z
  have hZ' : Z = ∑ g, prior g * alignLik M D (pt g) X := sum_congr rfl fun g _ => sum_jointWeight g
  refine ⟨fun g z => mul_nonneg (hprior g) (prod_nonneg fun h _ => term_nonneg' hM hD hpt g h _),
    hZ' ▸ hZ, fun g => ?_, fun h => ⟨fun k => ?_, ?_, ?_, ?_⟩⟩
  · rw [hZ', bebWeight]
    exact congrArg (· / _) (sum_jointWeight g).symm
  · have h1 := sum_bebWeight_mul (prior := prior) (X := X) hM hD hpt h
      fun _ j => if j = k then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, ← sum_filter] at h1
    exact h1
  · have h1 := sum_bebWeight_mul (prior := prior) (X := X) hM hD hpt h
      fun g j => if 1 < M.omega (pt g) j then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at h1
    exact h1
  · exact sum_bebWeight_mul hM hD hpt h fun g => M.omega (pt g)
  · rw [bebSDOmega, sum_bebWeight_mul hM hD hpt h
      fun g k => (M.omega (pt g) k - bebMeanOmega M D pt prior X h) ^ 2]

end Domains.Biology.Phylogenetics.EmpiricalBayesSites
