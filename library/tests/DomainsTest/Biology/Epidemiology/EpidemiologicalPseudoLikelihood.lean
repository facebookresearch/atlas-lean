/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EpidemiologicalPseudoLikelihood
import Mathlib.Tactic.NormNum

/-!
# Two-case outbreak consequences of the pseudo-likelihood factorization

For an outbreak with an index case and one child two generations below it, mutation and
sampling probabilities `1/2` and unit delays at zero, the factorization gives the child's
epidemiological factor `1/4`, its geometric sampling probability `1/4`, the index case
factors `1`, the full pseudo-likelihood `1/16` and a posterior that is a probability
measure with a parameter-free proportionality constant. For a two-atom prior on `Bool`
with mutation and sampling probabilities `1/2` versus `1/4` and a two-point
generation-time distribution, the likelihood takes the two positive values `1/64` and
`9/1024`, the generation density at zero is `1/4` and the posterior is a probability
measure with explicit constant `(ENNReal.ofReal (25/2048))⁻¹`.

## Main results

* `DomainsTest.Biology.EpidemiologicalPseudoLikelihood.child_factor_values`: the child's
  epidemiological factor and geometric sampling probability.
* `DomainsTest.Biology.EpidemiologicalPseudoLikelihood.root_and_likelihood_values`: the
  index case factors and the full pseudo-likelihood.
* `DomainsTest.Biology.EpidemiologicalPseudoLikelihood.posterior_is_probability`: the
  posterior is a probability measure with constant density ratio.
* `DomainsTest.Biology.EpidemiologicalPseudoLikelihood.posterior_two_atom`: the two-atom
  posterior is a probability measure with explicit constant.

Source: T. Jombart, A. Cori, X. Didelot, S. Cauchemez, C. Fraser and N. Ferguson,
*Bayesian reconstruction of disease outbreaks by combining epidemiologic and genomic data*,
PLoS Computational Biology 10 (2014), e1003457, Methods, "Posterior distribution and full
likelihood", "Genetic pseudo-likelihood" and "Epidemiological pseudo-likelihood", equations
(3)–(7), https://doi.org/10.1371/journal.pcbi.1003457.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.EpidemiologicalPseudoLikelihoodWanted
open Domains.Biology.Epidemiology.GeneticPseudoLikelihood
open scoped ENNReal

namespace DomainsTest.Biology.EpidemiologicalPseudoLikelihood

private noncomputable def delta : ℤ → ℝ := fun d => if d = 0 then 1 else 0

private def αtest : ℕ → Bool → Option Bool
  | _, true => some false
  | _, false => none

private def κtest : ℕ → Bool → ℕ+
  | _, true => 2
  | _, false => 1

private def seqtest : Bool → Option (Unit → Option Bool)
  | true => some (fun _ => some true)
  | false => some (fun _ => some false)

private def ttest : Bool → ℤ
  | _ => 0

private def infectiontest : ℕ → Bool → ℤ
  | _, _ => 0

private theorem half_mem_Icc : ((1/2 : ℝ)) ∈ unitInterval :=
  Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩

private noncomputable def μtest : ℕ → unitInterval := fun _ => ⟨1/2, half_mem_Icc⟩

private noncomputable def πtest : ℕ → unitInterval := fun _ => ⟨1/2, half_mem_Icc⟩

private def roottest : ℕ → Bool := fun _ => false

private noncomputable def priortest : Measure ℕ := Measure.dirac 0

private instance : IsProbabilityMeasure priortest :=
  inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))

private theorem test_hroot : ∀ θ b, αtest θ b = none ↔ b = roottest θ := by
  intro θ b
  cases b <;> simp [αtest, roottest]

private theorem test_htree : ∀ θ, WellFounded (fun j i => αtest θ i = some j) := by
  intro θ
  refine Subrelation.wf (r := fun j i : Bool => j.toNat < i.toNat) ?_ ?_
  · intro a b h
    cases a <;> cases b <;> simp_all [αtest]
  · exact (measure Bool.toNat).wf

private theorem test_hπ : ∀ θ, πtest θ ≠ 0 := by
  intro θ hcon
  have hv : ((1/2 : ℝ) = 0) := congrArg Subtype.val hcon
  norm_num at hv

private theorem delta_nonneg : ∀ d, 0 ≤ delta d := by
  intro d
  by_cases h : d = 0 <;> simp [delta, h]

private theorem delta_neg : ∀ d < 0, delta d = 0 := by
  intro d hd
  have hne : d ≠ 0 := ne_of_lt hd
  simp [delta, hne]

private theorem test_hf : Summable delta ∧ (∀ d, 0 ≤ delta d) ∧
    (∑' d : ℤ, delta d) = 1 ∧ ∀ d < 0, delta d = 0 :=
  ⟨(hasSum_ite_eq (0:ℤ) (1:ℝ)).summable, delta_nonneg,
    (hasSum_ite_eq (0:ℤ) (1:ℝ)).tsum_eq, delta_neg⟩

private theorem genDensity_delta_two : generationDensity delta 1 0 = 1 := by
  have h1 : (1 : ℕ) = 0 + 1 := rfl
  rw [h1]
  simp only [generationDensity]
  have hcongr : (fun e : ℤ => delta e * delta (0 - e)) =
      fun e => if e = 0 then (1:ℝ) else 0 := by
    funext e
    by_cases he : e = 0
    · simp [he, delta]
    · simp [he, delta]
  rw [hcongr]
  exact (hasSum_ite_eq (0:ℤ) (1:ℝ)).tsum_eq

private theorem seqAncestor_child (θ : ℕ) :
    sequencedAncestor (αtest θ) (κtest θ) seqtest (Fintype.card Bool) true =
      some (false, 2) := by
  cases hc : Fintype.card Bool with
  | zero =>
    have h2 : Fintype.card Bool = 2 := by decide
    omega
  | succ n =>
    simp [sequencedAncestor, show αtest θ true = some false from rfl, seqtest,
      show κtest θ true = 2 from rfl]

private theorem seqAncestor_root (θ : ℕ) :
    sequencedAncestor (αtest θ) (κtest θ) seqtest (Fintype.card Bool) false = none := by
  cases hc : Fintype.card Bool with
  | zero => rfl
  | succ n =>
    simp [sequencedAncestor, show αtest θ false = none from rfl]

private theorem hgen_false (θ : ℕ) :
    geneticPseudoLikelihood (αtest θ) (κtest θ) seqtest (↑(μtest θ)) false = none := by
  have hseq := seqAncestor_root θ
  cases hsi : seqtest false with
  | none => simp only [geneticPseudoLikelihood, hsi, Option.bind_none]
  | some s =>
    simp only [geneticPseudoLikelihood, hsi, hseq, Option.bind_some, Option.bind_none]

private theorem hgen_true_value (θ : ℕ) :
    geneticPseudoLikelihood (αtest θ) (κtest θ) seqtest (↑(μtest θ)) true =
      some (1/4 : ℝ) := by
  have hseq := seqAncestor_child θ
  have hdiff : differences (fun _ : Unit => some true) (fun _ => some false) = 1 := by
    decide
  have hcomp : comparableSites (fun _ : Unit => some true) (fun _ => some false) = 1 := by
    decide
  have hμv : ((μtest θ : ℝ)) = 1/2 := rfl
  have hgen := geneticPseudoLikelihood_eq_some (μ := (↑(μtest θ)))
    (show seqtest true = some (fun _ => some true) from rfl)
    hseq
    (show seqtest false = some (fun _ => some false) from rfl)
  rw [hgen, hdiff, hcomp, hμv]
  congr 1
  norm_num

private theorem child_factor_values (θ : ℕ) :
    epidemiologicalFactor (αtest θ) (κtest θ) ttest (infectiontest θ) delta delta
      (↑(πtest θ)) true = 1/4 ∧
    (geometricMeasure (πtest θ)).real {1} = 1/4 := by
  obtain ⟨hfac, hgeom, -, -, -⟩ :=
    epidemiological_pseudoLikelihood αtest κtest seqtest ttest infectiontest μtest πtest
      roottest delta delta priortest test_hroot test_htree test_hπ test_hf test_hf
  have hκ : ((κtest θ true : ℕ) - 1) = 1 := rfl
  have hπv : ((πtest θ : ℝ)) = 1/2 := rfl
  have hdelay : ttest true - infectiontest θ true = 0 := by simp [ttest, infectiontest]
  have hgap : infectiontest θ true - infectiontest θ false = 0 := by simp [infectiontest]
  have hd0 : delta 0 = 1 := by simp [delta]
  refine ⟨?_, ?_⟩
  · have h1 := hfac θ true false rfl
    rw [hdelay, hκ, hgap, hπv, genDensity_delta_two, hd0] at h1
    rw [hπv, h1]
    norm_num
  · have h2 := hgeom θ true
    rw [hκ, hπv] at h2
    rw [← h2]
    norm_num

private theorem root_and_likelihood_values (θ : ℕ) :
    (epidemiologicalFactor (αtest θ) (κtest θ) ttest (infectiontest θ) delta delta
      (↑(πtest θ)) false = 1 ∧
    caseFactor (αtest θ) (κtest θ) seqtest ttest (infectiontest θ) delta delta
      (↑(μtest θ)) (↑(πtest θ)) false = 1) ∧
    fullPseudoLikelihood (αtest θ) (κtest θ) seqtest ttest (infectiontest θ) delta delta
      (↑(μtest θ)) (↑(πtest θ)) = 1/16 := by
  obtain ⟨-, -, hrootC, hfull, -⟩ :=
    epidemiological_pseudoLikelihood αtest κtest seqtest ttest infectiontest μtest πtest
      roottest delta delta priortest test_hroot test_htree test_hπ test_hf test_hf
  have hro : roottest θ = false := rfl
  have hd0' : delta (ttest false - infectiontest θ false) = 1 := by
    simp [delta, ttest, infectiontest]
  obtain ⟨hr1, hr2⟩ := hrootC θ
  rw [hro] at hr1
  rw [hro] at hr2
  rw [hd0'] at hr1
  rw [hd0'] at hr2
  have hL := hfull θ
  simp only [Fintype.prod_bool] at hL
  have hchild := (child_factor_values θ).1
  rw [hgen_false θ, hgen_true_value θ, hr1, hchild] at hL
  simp only [Option.getD_some, Option.getD_none] at hL
  norm_num at hL
  exact ⟨⟨hr1, hr2⟩, hL⟩

private theorem posterior_is_probability :
    IsProbabilityMeasure
      (jointPosterior priortest fun θ => fullPseudoLikelihood (αtest θ) (κtest θ) seqtest
        ttest (infectiontest θ) delta delta (↑(μtest θ)) (↑(πtest θ))) ∧
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      jointPosterior priortest (fun θ => fullPseudoLikelihood (αtest θ) (κtest θ) seqtest
        ttest (infectiontest θ) delta delta (↑(μtest θ)) (↑(πtest θ))) =
        priortest.withDensity fun θ => C * ENNReal.ofReal (fullPseudoLikelihood (αtest θ)
          (κtest θ) seqtest ttest (infectiontest θ) delta delta (↑(μtest θ))
          (↑(πtest θ))) := by
  obtain ⟨-, -, -, -, hpost⟩ :=
    epidemiological_pseudoLikelihood αtest κtest seqtest ttest infectiontest μtest πtest
      roottest delta delta priortest test_hroot test_htree test_hπ test_hf test_hf
  have hLval := (root_and_likelihood_values 0).2
  have hLm : Measurable fun θ => fullPseudoLikelihood (αtest θ) (κtest θ) seqtest ttest
      (infectiontest θ) delta delta (↑(μtest θ)) (↑(πtest θ)) := by
    have hLeq : (fun θ => fullPseudoLikelihood (αtest θ) (κtest θ) seqtest ttest
        (infectiontest θ) delta delta (↑(μtest θ)) (↑(πtest θ))) =
        fun _ => fullPseudoLikelihood (αtest 0) (κtest 0) seqtest ttest (infectiontest 0)
          delta delta (↑(μtest 0)) (↑(πtest 0)) := by
      funext θ
      rfl
    rw [hLeq]
    exact measurable_const
  have hev : (∫⁻ θ, ENNReal.ofReal (fullPseudoLikelihood (αtest θ) (κtest θ) seqtest ttest
      (infectiontest θ) delta delta (↑(μtest θ)) (↑(πtest θ))) ∂priortest) =
      ENNReal.ofReal (1/16) := by
    simp only [priortest, lintegral_dirac]
    rw [hLval]
  have hne : (∫⁻ θ, ENNReal.ofReal (fullPseudoLikelihood (αtest θ) (κtest θ) seqtest ttest
      (infectiontest θ) delta delta (↑(μtest θ)) (↑(πtest θ))) ∂priortest) ≠ 0 := by
    rw [hev]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))
  have hfin : (∫⁻ θ, ENNReal.ofReal (fullPseudoLikelihood (αtest θ) (κtest θ) seqtest ttest
      (infectiontest θ) delta delta (↑(μtest θ)) (↑(πtest θ))) ∂priortest) ≠ ∞ := by
    rw [hev]
    exact ENNReal.ofReal_ne_top
  exact hpost hLm hne hfin

private noncomputable def w2 : ℤ → ℝ := fun d => if d = 0 then 1/2 else if d = 1 then 1/2 else 0

private theorem w2_nonneg : ∀ d, 0 ≤ w2 d := by
  intro d
  by_cases h0 : d = 0
  · simp [h0, w2]
  · by_cases h1 : d = 1
    · simp [h1, w2]
    · simp [h0, h1, w2]

private theorem w2_neg : ∀ d < 0, w2 d = 0 := by
  intro d hd
  have hne0 : d ≠ 0 := ne_of_lt hd
  have hne1 : d ≠ 1 := ne_of_lt (lt_trans hd zero_lt_one)
  simp [w2, hne0, hne1]

private theorem w2_hasSum : HasSum w2 1 := by
  have h0 := hasSum_ite_eq (0:ℤ) (1/2:ℝ)
  have h1 := hasSum_ite_eq (1:ℤ) (1/2:ℝ)
  have hadd := h0.add h1
  have hfun : (fun d : ℤ => (if d = 0 then (1/2:ℝ) else 0) + (if d = 1 then (1/2:ℝ) else 0)) = w2 := by
    funext d
    by_cases h0' : d = 0
    · simp [h0', w2]
    · by_cases h1' : d = 1
      · simp [h1', w2]
      · simp [h0', h1', w2]
  rw [hfun] at hadd
  norm_num at hadd
  exact hadd

private theorem test_hw2 : Summable w2 ∧ (∀ d, 0 ≤ w2 d) ∧
    (∑' d : ℤ, w2 d) = 1 ∧ ∀ d < 0, w2 d = 0 :=
  ⟨w2_hasSum.summable, w2_nonneg, w2_hasSum.tsum_eq, w2_neg⟩

private theorem genDensity_w2_1_0 : generationDensity w2 1 0 = 1/4 := by
  have h1 : (1 : ℕ) = 0 + 1 := rfl
  rw [h1]
  simp only [generationDensity]
  have hcongr : (fun e : ℤ => w2 e * w2 (0 - e)) =
      fun e => if e = 0 then (1/4:ℝ) else 0 := by
    funext e
    by_cases he0 : e = 0
    · subst he0
      norm_num [w2]
    · by_cases he1 : e = 1
      · subst he1
        norm_num [w2]
      · simp [he0, he1, w2]
  rw [hcongr]
  exact (hasSum_ite_eq (0:ℤ) (1/4:ℝ)).tsum_eq

private theorem quarter_mem_Icc : ((1/4 : ℝ)) ∈ unitInterval :=
  Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩

private def α2test : Bool → Bool → Option Bool
  | _, true => some false
  | _, false => none

private def κ2test : Bool → Bool → ℕ+
  | _, true => 2
  | _, false => 1

private def infection2test : Bool → Bool → ℤ
  | _, _ => 0

private noncomputable def μ2test : Bool → unitInterval
  | false => ⟨1/2, half_mem_Icc⟩
  | true => ⟨1/4, quarter_mem_Icc⟩

private noncomputable def π2test : Bool → unitInterval
  | false => ⟨1/2, half_mem_Icc⟩
  | true => ⟨1/4, quarter_mem_Icc⟩

private def root2test : Bool → Bool := fun _ => false

private theorem test_hroot2 : ∀ θ b, α2test θ b = none ↔ b = root2test θ := by
  intro θ b
  cases b <;> simp [α2test, root2test]

private theorem test_htree2 : ∀ θ, WellFounded (fun j i => α2test θ i = some j) := by
  intro θ
  refine Subrelation.wf (r := fun j i : Bool => j.toNat < i.toNat) ?_ ?_
  · intro a b h
    cases a <;> cases b <;> simp_all [α2test]
  · exact (measure Bool.toNat).wf

private theorem test_hπ2 : ∀ θ, π2test θ ≠ 0 := by
  intro θ hcon
  cases θ
  · have hv : ((1/2 : ℝ) = 0) := congrArg Subtype.val hcon
    norm_num at hv
  · have hv : ((1/4 : ℝ) = 0) := congrArg Subtype.val hcon
    norm_num at hv

private noncomputable def p_half : unitInterval := ⟨1/2, half_mem_Icc⟩

private noncomputable def prior2 : Measure Bool :=
  (unitInterval.toNNReal p_half) • Measure.dirac false +
  (unitInterval.toNNReal (unitInterval.symm p_half)) • Measure.dirac true

private instance : IsProbabilityMeasure prior2 :=
  inferInstanceAs (IsProbabilityMeasure ((unitInterval.toNNReal p_half) • Measure.dirac false +
    (unitInterval.toNNReal (unitInterval.symm p_half)) • Measure.dirac true))

private theorem seqAncestor_child2 (θ : Bool) :
    sequencedAncestor (α2test θ) (κ2test θ) seqtest (Fintype.card Bool) true =
      some (false, 2) := by
  cases hc : Fintype.card Bool with
  | zero =>
    have h2 : Fintype.card Bool = 2 := by decide
    omega
  | succ n =>
    simp [sequencedAncestor, show α2test θ true = some false from rfl, seqtest,
      show κ2test θ true = 2 from rfl]

private theorem seqAncestor_root2 (θ : Bool) :
    sequencedAncestor (α2test θ) (κ2test θ) seqtest (Fintype.card Bool) false = none := by
  cases hc : Fintype.card Bool with
  | zero => rfl
  | succ n =>
    simp [sequencedAncestor, show α2test θ false = none from rfl]

private theorem hgen_false2 (θ : Bool) :
    geneticPseudoLikelihood (α2test θ) (κ2test θ) seqtest (↑(μ2test θ)) false = none := by
  have hseq := seqAncestor_root2 θ
  cases hsi : seqtest false with
  | none => simp only [geneticPseudoLikelihood, hsi, Option.bind_none]
  | some s =>
    simp only [geneticPseudoLikelihood, hsi, hseq, Option.bind_some, Option.bind_none]

private theorem hgen_true_false :
    geneticPseudoLikelihood (α2test false) (κ2test false) seqtest (↑(μ2test false)) true =
      some (1/4 : ℝ) := by
  have hseq := seqAncestor_child2 false
  have hdiff : differences (fun _ : Unit => some true) (fun _ => some false) = 1 := by
    decide
  have hcomp : comparableSites (fun _ : Unit => some true) (fun _ => some false) = 1 := by
    decide
  have hμv : ((μ2test false : ℝ)) = 1/2 := rfl
  have hgen := geneticPseudoLikelihood_eq_some (μ := (↑(μ2test false)))
    (show seqtest true = some (fun _ => some true) from rfl)
    hseq
    (show seqtest false = some (fun _ => some false) from rfl)
  rw [hgen, hdiff, hcomp, hμv]
  congr 1
  norm_num

private theorem hgen_true_true :
    geneticPseudoLikelihood (α2test true) (κ2test true) seqtest (↑(μ2test true)) true =
      some (3/16 : ℝ) := by
  have hseq := seqAncestor_child2 true
  have hdiff : differences (fun _ : Unit => some true) (fun _ => some false) = 1 := by
    decide
  have hcomp : comparableSites (fun _ : Unit => some true) (fun _ => some false) = 1 := by
    decide
  have hμv : ((μ2test true : ℝ)) = 1/4 := rfl
  have hgen := geneticPseudoLikelihood_eq_some (μ := (↑(μ2test true)))
    (show seqtest true = some (fun _ => some true) from rfl)
    hseq
    (show seqtest false = some (fun _ => some false) from rfl)
  rw [hgen, hdiff, hcomp, hμv]
  congr 1
  norm_num

private theorem child_values2_false :
    epidemiologicalFactor (α2test false) (κ2test false) ttest (infection2test false) delta w2
      (↑(π2test false)) true = 1/16 ∧
    (geometricMeasure (π2test false)).real {1} = 1/4 := by
  obtain ⟨hfac, hgeom, -, -, -⟩ :=
    epidemiological_pseudoLikelihood α2test κ2test seqtest ttest infection2test μ2test π2test
      root2test delta w2 prior2 test_hroot2 test_htree2 test_hπ2 test_hf test_hw2
  have hκ : ((κ2test false true : ℕ) - 1) = 1 := rfl
  have hπv : ((π2test false : ℝ)) = 1/2 := rfl
  have hdelay : ttest true - infection2test false true = 0 := by simp [ttest, infection2test]
  have hgap : infection2test false true - infection2test false false = 0 := by simp [infection2test]
  have hd0 : delta 0 = 1 := by simp [delta]
  refine ⟨?_, ?_⟩
  · have h1 := hfac false true false rfl
    rw [hdelay, hκ, hgap, hπv, genDensity_w2_1_0, hd0] at h1
    rw [hπv, h1]
    norm_num
  · have h2 := hgeom false true
    rw [hκ, hπv] at h2
    rw [← h2]
    norm_num

private theorem child_values2_true :
    epidemiologicalFactor (α2test true) (κ2test true) ttest (infection2test true) delta w2
      (↑(π2test true)) true = 3/64 ∧
    (geometricMeasure (π2test true)).real {1} = 3/16 := by
  obtain ⟨hfac, hgeom, -, -, -⟩ :=
    epidemiological_pseudoLikelihood α2test κ2test seqtest ttest infection2test μ2test π2test
      root2test delta w2 prior2 test_hroot2 test_htree2 test_hπ2 test_hf test_hw2
  have hκ : ((κ2test true true : ℕ) - 1) = 1 := rfl
  have hπv : ((π2test true : ℝ)) = 1/4 := rfl
  have hdelay : ttest true - infection2test true true = 0 := by simp [ttest, infection2test]
  have hgap : infection2test true true - infection2test true false = 0 := by simp [infection2test]
  have hd0 : delta 0 = 1 := by simp [delta]
  refine ⟨?_, ?_⟩
  · have h1 := hfac true true false rfl
    rw [hdelay, hκ, hgap, hπv, genDensity_w2_1_0, hd0] at h1
    rw [hπv, h1]
    norm_num
  · have h2 := hgeom true true
    rw [hκ, hπv] at h2
    rw [← h2]
    norm_num

private theorem root_and_L2_false :
    (epidemiologicalFactor (α2test false) (κ2test false) ttest (infection2test false) delta w2
      (↑(π2test false)) false = 1 ∧
    caseFactor (α2test false) (κ2test false) seqtest ttest (infection2test false) delta w2
      (↑(μ2test false)) (↑(π2test false)) false = 1) ∧
    fullPseudoLikelihood (α2test false) (κ2test false) seqtest ttest (infection2test false)
      delta w2 (↑(μ2test false)) (↑(π2test false)) = 1/64 := by
  obtain ⟨-, -, hrootC, hfull, -⟩ :=
    epidemiological_pseudoLikelihood α2test κ2test seqtest ttest infection2test μ2test π2test
      root2test delta w2 prior2 test_hroot2 test_htree2 test_hπ2 test_hf test_hw2
  have hro : root2test false = false := rfl
  have hd0' : delta (ttest false - infection2test false false) = 1 := by
    simp [delta, ttest, infection2test]
  obtain ⟨hr1, hr2⟩ := hrootC false
  rw [hro] at hr1
  rw [hro] at hr2
  rw [hd0'] at hr1
  rw [hd0'] at hr2
  have hL := hfull false
  simp only [Fintype.prod_bool] at hL
  have hchild := (child_values2_false).1
  rw [hgen_false2 false, hgen_true_false, hr1, hchild] at hL
  simp only [Option.getD_some, Option.getD_none] at hL
  norm_num at hL
  exact ⟨⟨hr1, hr2⟩, hL⟩

private theorem root_and_L2_true :
    (epidemiologicalFactor (α2test true) (κ2test true) ttest (infection2test true) delta w2
      (↑(π2test true)) false = 1 ∧
    caseFactor (α2test true) (κ2test true) seqtest ttest (infection2test true) delta w2
      (↑(μ2test true)) (↑(π2test true)) false = 1) ∧
    fullPseudoLikelihood (α2test true) (κ2test true) seqtest ttest (infection2test true)
      delta w2 (↑(μ2test true)) (↑(π2test true)) = 9/1024 := by
  obtain ⟨-, -, hrootC, hfull, -⟩ :=
    epidemiological_pseudoLikelihood α2test κ2test seqtest ttest infection2test μ2test π2test
      root2test delta w2 prior2 test_hroot2 test_htree2 test_hπ2 test_hf test_hw2
  have hro : root2test true = false := rfl
  have hd0' : delta (ttest false - infection2test true false) = 1 := by
    simp [delta, ttest, infection2test]
  obtain ⟨hr1, hr2⟩ := hrootC true
  rw [hro] at hr1
  rw [hro] at hr2
  rw [hd0'] at hr1
  rw [hd0'] at hr2
  have hL := hfull true
  simp only [Fintype.prod_bool] at hL
  have hchild := (child_values2_true).1
  rw [hgen_false2 true, hgen_true_true, hr1, hchild] at hL
  simp only [Option.getD_some, Option.getD_none] at hL
  norm_num at hL
  exact ⟨⟨hr1, hr2⟩, hL⟩

private noncomputable def L2 : Bool → ℝ := fun θ => fullPseudoLikelihood (α2test θ) (κ2test θ)
  seqtest ttest (infection2test θ) delta w2 (↑(μ2test θ)) (↑(π2test θ))

private theorem L2_false : L2 false = 1/64 := by
  simp only [L2]
  exact (root_and_L2_false).2

private theorem L2_true : L2 true = 9/1024 := by
  simp only [L2]
  exact (root_and_L2_true).2

private theorem L2_measurable : Measurable L2 := measurable_of_countable L2

private theorem symm_half_eq : unitInterval.symm p_half = p_half := by
  apply Subtype.ext
  simp [p_half, unitInterval.symm]
  norm_num

private theorem evidence2_eq : (∫⁻ θ, ENNReal.ofReal (L2 θ) ∂prior2) =
    ENNReal.ofReal (25/2048) := by
  have ha : ((unitInterval.toNNReal p_half : NNReal) : ℝ) = 1/2 := rfl
  have hb : ((unitInterval.toNNReal (unitInterval.symm p_half) : NNReal) : ℝ) = 1/2 := by
    rw [symm_half_eq]
    rfl
  simp only [prior2, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  rw [L2_false, L2_true]
  rw [ENNReal.smul_def, ENNReal.smul_def]
  rw [smul_eq_mul, smul_eq_mul]
  rw [ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq]
  rw [ha, hb]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  congr 1
  norm_num

private theorem posterior_two_atom :
    IsProbabilityMeasure (jointPosterior prior2 L2) ∧
    0 < (ENNReal.ofReal (25/2048))⁻¹ ∧ (ENNReal.ofReal (25/2048))⁻¹ < ∞ ∧
    jointPosterior prior2 L2 =
      prior2.withDensity (fun θ => (ENNReal.ofReal (25/2048))⁻¹ * ENNReal.ofReal (L2 θ)) := by
  obtain ⟨-, -, -, -, hpost⟩ :=
    epidemiological_pseudoLikelihood α2test κ2test seqtest ttest infection2test μ2test π2test
      root2test delta w2 prior2 test_hroot2 test_htree2 test_hπ2 test_hf test_hw2
  have hev := evidence2_eq
  have hne : (∫⁻ θ, ENNReal.ofReal (L2 θ) ∂prior2) ≠ 0 := by
    rw [hev]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))
  have hfin : (∫⁻ θ, ENNReal.ofReal (L2 θ) ∂prior2) ≠ ∞ := by
    rw [hev]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hprob, -, -, -⟩ := hpost L2_measurable hne hfin
  have hpos : 0 < ENNReal.ofReal (25/2048) := ENNReal.ofReal_pos.mpr (by norm_num)
  have hCpos : 0 < (ENNReal.ofReal (25/2048))⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  have hCfin : (ENNReal.ofReal (25/2048))⁻¹ < ∞ := ENNReal.inv_lt_top.mpr hpos
  refine ⟨hprob, hCpos, hCfin, ?_⟩
  unfold jointPosterior
  rw [hev]

end DomainsTest.Biology.EpidemiologicalPseudoLikelihood
