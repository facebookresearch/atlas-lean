/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MultiHostMultiPathogen
public import MathlibExt.Probability.BranchingProcess.MultitypeGaltonWatson
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import MathlibExt.LinearAlgebra.Matrix.MetzlerWeakPerron
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The branching approximation of the multi-host, multi-pathogen model

`Domains.Biology.Epidemiology.MultiHostMultiPathogen.offspringLaw` gives the offspring laws of the
branching approximation of the multi-host, multi-pathogen transmission model near its disease-free
equilibrium, a multitype Galton–Watson process
(`MathlibExt.Probability.MultitypeGaltonWatson`) whose types are the latent and infectious hosts of
each species and pathogen.

## Main results

* `extinction_probabilities_of_branching_approximation`: the offspring generating functions are
  the explicit latent and infectious ones; the extinction probabilities `z` form their minimal
  fixed point in `[0, 1]`; from an initial population the extinction probability is the product
  of the extinction probabilities of its individuals; `z` splits by pathogen; every coordinate of
  `z` is positive; a pathogen with reproduction number `< 1` has `z = 1` on its types; a pathogen
  with reproduction number `> 1` and an irreducible transmission matrix has `z < 1` on all its
  types, so an initial population containing it has a positive outbreak probability; and `z = 1`
  when the basic reproduction number is `< 1`.
-/

-- Main's `MathlibExt.Probability.MultitypeBinarySplitting` gives extinction criteria for offspring
-- laws with zero or two children; a latent host here has zero or one child, so those criteria do
-- not apply and the fixed-point comparisons are done for these generating functions directly.

public section

namespace Domains.Biology.Epidemiology.MultiHostMultiPathogen

open MeasureTheory Matrix
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0 isHurwitz_sub_iff_R0_lt_one
  exists_re_pos_iff_one_lt_R0)
open MathlibExt.Probability.MultitypeGaltonWatson (genFun extinctionProb offspringSum
  extinctionProb_mem_Icc genFun_extinctionProb extinctionProb_le_of_genFun_le genFun_mem_Icc
  integral_prod_pow_offspringSum law_real_zero tendsto_law_real_zero monotone_iterate_genFun_zero
  iterate_genFun_mem_Icc)

variable {P V : ℕ} (p : Parameters P V)

/-- **Offspring laws of the branching approximation of the multi-host, multi-pathogen model.**
For the rates of the multi-host, multi-pathogen transmission model and the susceptible numbers
$S_q^0 = b_q / d_q$ of the disease-free equilibrium, the types are the latent and infectious
hosts of each species and pathogen, labelled by the stage ($0$ for latent, $1$ for infectious),
the species and the pathogen. A latent host of species $p$ with pathogen $v$ has one infectious
child of its own species and pathogen with probability $\varepsilon_{pv} / (\varepsilon_{pv} + d_p)$
and no child with probability $d_p / (\varepsilon_{pv} + d_p)$. An infectious host of species $p$
with pathogen $v$, with total event rate
$\Lambda_{pv} = \sum_q \beta_{qpv} S_q^0 + \gamma_{pv} + d_p$, has with probability
$\beta_{qpv} S_q^0 / \Lambda_{pv}$ two children, a latent host of species $q$ with pathogen $v$
and an infectious host of its own type, for each species $q$, and no child with probability
$(\gamma_{pv} + d_p) / \Lambda_{pv}$. This is the offspring law of each type, as a measure on
the vectors of numbers of children of each type. Writing the branching approximation as this
multitype Galton–Watson process, one generation per event, is introduced here.

Source: as defined on the repository page
[Outbreak probability for multiple pathogens across host species](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/epidemics-on-random-graphs/stochastic-and-network-epidemics/multi-host-multi-pathogen-transmission/outbreak-probability-for-multiple-pathogens-across-host-species.md),
which credits C. Djuikem and J. Arino, *Transmission of Multiple Pathogens Across Species*,
Bulletin of Mathematical Biology 87 (2025), 87, with locators from its [preprint version,
arXiv:2405.20264 (2024) (multi-species model, Lemma 1, Theorems 2–4)][djuikem2024transmission]
(not read; unverified). -/
noncomputable def offspringLaw (i : (Fin 2 × Fin P) × Fin V) :
    Measure ((Fin 2 × Fin P) × Fin V → ℕ) :=
  ![ENNReal.ofReal (p.ε i.1.2 i.2 / (p.ε i.1.2 i.2 + p.d i.1.2)) •
        Measure.dirac (Pi.single ((1, i.1.2), i.2) 1) +
      ENNReal.ofReal (p.d i.1.2 / (p.ε i.1.2 i.2 + p.d i.1.2)) • Measure.dirac 0,
    ∑ q, ENNReal.ofReal (p.β q i.1.2 i.2 * (p.b q / p.d q) /
          (∑ q', p.β q' i.1.2 i.2 * (p.b q' / p.d q') + p.γ i.1.2 i.2 + p.d i.1.2)) •
        Measure.dirac (Pi.single ((0, q), i.2) 1 + Pi.single ((1, i.1.2), i.2) 1) +
      ENNReal.ofReal ((p.γ i.1.2 i.2 + p.d i.1.2) /
          (∑ q', p.β q' i.1.2 i.2 * (p.b q' / p.d q') + p.γ i.1.2 i.2 + p.d i.1.2)) •
        Measure.dirac 0] i.1.1

theorem offspringLaw_latent (r : Fin P) (v : Fin V) :
    offspringLaw p ((0, r), v) =
      ENNReal.ofReal (p.ε r v / (p.ε r v + p.d r)) • Measure.dirac (Pi.single ((1, r), v) 1) +
        ENNReal.ofReal (p.d r / (p.ε r v + p.d r)) • Measure.dirac 0 := by
  rw [offspringLaw]; rfl

theorem offspringLaw_infectious (r : Fin P) (v : Fin V) :
    offspringLaw p ((1, r), v) =
      ∑ q, ENNReal.ofReal (p.β q r v * (p.b q / p.d q) /
            (∑ q', p.β q' r v * (p.b q' / p.d q') + p.γ r v + p.d r)) •
          Measure.dirac (Pi.single ((0, q), v) 1 + Pi.single ((1, r), v) 1) +
        ENNReal.ofReal ((p.γ r v + p.d r) /
            (∑ q', p.β q' r v * (p.b q' / p.d q') + p.γ r v + p.d r)) • Measure.dirac 0 := by
  rw [offspringLaw]; rfl

-- The total event rate of an infectious host is positive.
private theorem eventRate_pos (r : Fin P) (v : Fin V) :
    0 < ∑ q', p.β q' r v * (p.b q' / p.d q') + p.γ r v + p.d r := by
  have h : 0 ≤ ∑ q', p.β q' r v * (p.b q' / p.d q') := Finset.sum_nonneg fun q _ =>
    mul_nonneg (p.β_nonneg _ _ _) (div_pos (p.b_pos _) (p.d_pos _)).le
  have := p.γ_nonneg r v
  have := p.d_pos r
  linarith

instance isProbabilityMeasure_offspringLaw (i : (Fin 2 × Fin P) × Fin V) :
    IsProbabilityMeasure (offspringLaw p i) := by
  obtain ⟨⟨s, r⟩, v⟩ := i
  constructor
  fin_cases s
  · have hε := p.ε_pos r v
    have hd := p.d_pos r
    rw [Fin.zero_eta, offspringLaw_latent]
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div,
      div_self (by positivity), ENNReal.ofReal_one]
  · have hΛ := eventRate_pos p r v
    rw [Fin.mk_one, offspringLaw_infectious]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => div_nonneg (mul_nonneg (p.β_nonneg _ _ _)
      (div_pos (p.b_pos _) (p.d_pos _)).le) hΛ.le,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun q _ => div_nonneg (mul_nonneg
        (p.β_nonneg _ _ _) (div_pos (p.b_pos _) (p.d_pos _)).le) hΛ.le)
        (div_nonneg (add_nonneg (p.γ_nonneg r v) (p.d_pos r).le) hΛ.le),
      ← Finset.sum_div, ← add_div, add_assoc, div_self (by rw [← add_assoc]; exact hΛ.ne'),
      ENNReal.ofReal_one]

theorem genFun_offspringLaw_latent (s : (Fin 2 × Fin P) × Fin V → ℝ) (r : Fin P) (v : Fin V) :
    genFun (offspringLaw p) s ((0, r), v) =
      (p.ε r v * s ((1, r), v) + p.d r) / (p.ε r v + p.d r) := by
  have hε := p.ε_pos r v
  have hd := p.d_pos r
  have hi : ∀ (c : ENNReal) (a : (Fin 2 × Fin P) × Fin V → ℕ), c ≠ ⊤ →
      Integrable (fun x : (Fin 2 × Fin P) × Fin V → ℕ => ∏ l, s l ^ x l) (c • Measure.dirac a) :=
    fun c a hc => (integrable_dirac eNorm_lt_top).smul_measure hc
  -- one infectious child of its own type
  have h1 : ∏ l, s l ^ (Pi.single ((1, r), v) 1 : (Fin 2 × Fin P) × Fin V → ℕ) l =
      s ((1, r), v) := by
    rw [Finset.prod_eq_single ((1, r), v) (fun l _ hl => by rw [Pi.single_eq_of_ne hl, pow_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, pow_one]
  rw [genFun, offspringLaw_latent, integral_add_measure (hi _ _ ENNReal.ofReal_ne_top)
    (hi _ _ ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, h1, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, smul_eq_mul, mul_one]
  field_simp

theorem genFun_offspringLaw_infectious (s : (Fin 2 × Fin P) × Fin V → ℝ) (r : Fin P)
    (v : Fin V) :
    genFun (offspringLaw p) s ((1, r), v) =
      ((∑ q, p.β q r v * (p.b q / p.d q) * s ((0, q), v)) * s ((1, r), v) + p.γ r v + p.d r) /
        (∑ q, p.β q r v * (p.b q / p.d q) + p.γ r v + p.d r) := by
  have hΛ := eventRate_pos p r v
  have hi : ∀ (c : ENNReal) (a : (Fin 2 × Fin P) × Fin V → ℕ), c ≠ ⊤ →
      Integrable (fun x : (Fin 2 × Fin P) × Fin V → ℕ => ∏ l, s l ^ x l) (c • Measure.dirac a) :=
    fun c a hc => (integrable_dirac eNorm_lt_top).smul_measure hc
  -- a latent child of species `q` and an infectious child of its own type
  have h2 : ∀ q, ∏ l, s l ^ ((Pi.single ((0, q), v) 1 + Pi.single ((1, r), v) 1 :
      (Fin 2 × Fin P) × Fin V → ℕ) l) = s ((0, q), v) * s ((1, r), v) := fun q => by
    simp_rw [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single ((0, q), v) (fun l _ hl => by rw [Pi.single_eq_of_ne hl, pow_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, pow_one,
      Finset.prod_eq_single ((1, r), v) (fun l _ hl => by rw [Pi.single_eq_of_ne hl, pow_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, pow_one]
  rw [genFun, offspringLaw_infectious, integral_add_measure
    (integrable_finsetSum_measure.2 fun q _ => hi _ _ ENNReal.ofReal_ne_top)
    (hi _ _ ENNReal.ofReal_ne_top), integral_finsetSum_measure fun q _ =>
      hi _ _ ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, integral_dirac, h2, Pi.zero_apply,
    pow_zero, Finset.prod_const_one, smul_eq_mul, mul_one]
  rw [ENNReal.toReal_ofReal (div_nonneg (add_nonneg (p.γ_nonneg r v) (p.d_pos r).le) hΛ.le)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (p.β_nonneg _ _ _)
    (div_pos (p.b_pos _) (p.d_pos _)).le) hΛ.le)]
  rw [eq_div_iff hΛ.ne', add_mul, Finset.sum_mul, div_mul_cancel₀ _ hΛ.ne', Finset.sum_mul,
    ← add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun q _ => by
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hΛ.ne']; ring

/-! ### The extinction probabilities -/

-- The generating functions of the types of pathogen `v` read only the coordinates of pathogen
-- `v`.
private theorem genFun_congr {s s' : (Fin 2 × Fin P) × Fin V → ℝ} {v : Fin V}
    (h : ∀ j, s (j, v) = s' (j, v)) (i : Fin 2 × Fin P) :
    genFun (offspringLaw p) s (i, v) = genFun (offspringLaw p) s' (i, v) := by
  obtain ⟨t, r⟩ := i
  fin_cases t
  · simp only [Fin.zero_eta, genFun_offspringLaw_latent, h]
  · simp only [Fin.mk_one, genFun_offspringLaw_infectious, h]

private theorem genFun_one (i : (Fin 2 × Fin P) × Fin V) : genFun (offspringLaw p) 1 i = 1 := by
  obtain ⟨⟨t, r⟩, v⟩ := i
  fin_cases t
  · have := p.ε_pos r v
    have := p.d_pos r
    rw [Fin.zero_eta, genFun_offspringLaw_latent]
    simp only [Pi.one_apply, mul_one]
    exact div_self (by positivity)
  · rw [Fin.mk_one, genFun_offspringLaw_infectious]
    simp only [Pi.one_apply, mul_one]
    exact div_self (eventRate_pos p r v).ne'

theorem isLeast_extinctionProb_pathogen (v : Fin V) :
    IsLeast {s : Fin 2 × Fin P → ℝ | s ∈ Set.Icc 0 1 ∧
      (fun i => genFun (offspringLaw p) (fun j => if j.2 = v then s j.1 else 1) (i, v)) = s}
      (fun i => extinctionProb (offspringLaw p) (i, v)) := by
  have hz := extinctionProb_mem_Icc (offspringLaw p)
  have hfix := genFun_extinctionProb (offspringLaw p)
  refine ⟨⟨⟨fun i => hz.1 (i, v), fun i => hz.2 (i, v)⟩, funext fun i => ?_⟩, fun s hs => ?_⟩
  · rw [genFun_congr p (s' := extinctionProb (offspringLaw p)) (fun j => by simp) i]
    exact congrFun hfix (i, v)
  · obtain ⟨⟨hs0, hs1⟩, hsfix⟩ := hs
    have hSI : (fun j : (Fin 2 × Fin P) × Fin V => if j.2 = v then s j.1 else 1) ∈
        Set.Icc 0 1 := by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · by_cases h : j.2 = v
        · simp only [h, ↓reduceIte]; exact hs0 _
        · simp only [h, ↓reduceIte]; exact zero_le_one
      · by_cases h : j.2 = v
        · simp only [h, ↓reduceIte]; exact hs1 _
        · simp only [h, ↓reduceIte]; exact le_rfl
    have hle : genFun (offspringLaw p) (fun j => if j.2 = v then s j.1 else 1) ≤
        fun j => if j.2 = v then s j.1 else 1 := by
      rintro ⟨i, w⟩
      by_cases hw : w = v
      · subst hw
        simp only [↓reduceIte]
        exact (congrFun hsfix i).le
      · rw [genFun_congr p (s' := 1) (fun j => by simp [hw]) i, genFun_one]
        simp [hw]
    intro i
    simpa using extinctionProb_le_of_genFun_le (offspringLaw p) hSI hle (i, v)

theorem extinctionProb_pos (i : (Fin 2 × Fin P) × Fin V) :
    0 < extinctionProb (offspringLaw p) i := by
  have hz := extinctionProb_mem_Icc (offspringLaw p)
  have hfix := genFun_extinctionProb (offspringLaw p)
  obtain ⟨⟨t, r⟩, v⟩ := i
  fin_cases t
  · have h := congrFun hfix ((0, r), v)
    rw [genFun_offspringLaw_latent] at h
    rw [Fin.zero_eta, ← h]
    have hε := p.ε_pos r v
    have hd := p.d_pos r
    exact div_pos (by nlinarith [mul_nonneg hε.le (hz.1 ((1, r), v))]) (by linarith)
  · have h := congrFun hfix ((1, r), v)
    rw [genFun_offspringLaw_infectious] at h
    rw [Fin.mk_one, ← h]
    have hΛ := eventRate_pos p r v
    have := p.d_pos r
    have := p.γ_nonneg r v
    have hS : 0 ≤ (∑ q, p.β q r v * (p.b q / p.d q) * extinctionProb (offspringLaw p) ((0, q), v)) *
        extinctionProb (offspringLaw p) ((1, r), v) :=
      mul_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (mul_nonneg (p.β_nonneg _ _ _)
        (div_pos (p.b_pos _) (p.d_pos _)).le) (hz.1 _)) (hz.1 _)
    exact div_pos (by linarith) hΛ

-- The fixed-point equations of the extinction probabilities `z`, written for `1 - z`.
private theorem one_sub_extinctionProb_latent (r : Fin P) (v : Fin V) :
    (p.ε r v + p.d r) * (1 - extinctionProb (offspringLaw p) ((0, r), v)) =
      p.ε r v * (1 - extinctionProb (offspringLaw p) ((1, r), v)) := by
  have h := congrFun (genFun_extinctionProb (offspringLaw p)) ((0, r), v)
  rw [genFun_offspringLaw_latent, div_eq_iff (by linarith [p.ε_pos r v, p.d_pos r])] at h
  linarith

private theorem one_sub_extinctionProb_infectious (r : Fin P) (v : Fin V) :
    (p.γ r v + p.d r) * (1 - extinctionProb (offspringLaw p) ((1, r), v)) =
      (∑ q, p.β q r v * (p.b q / p.d q) * (1 - extinctionProb (offspringLaw p) ((0, q), v))) *
        extinctionProb (offspringLaw p) ((1, r), v) := by
  have h := congrFun (genFun_extinctionProb (offspringLaw p)) ((1, r), v)
  rw [genFun_offspringLaw_infectious, div_eq_iff (eventRate_pos p r v).ne'] at h
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  linear_combination h

-- The pairing of `1 - z` with the columns of `V_v - F_v`.
private theorem vecMul_transitions_sub_newInfections (u : Fin 2 × Fin P → ℝ) (v : Fin V)
    (r : Fin P) :
    (u ᵥ* (transitions p v - newInfections p v)) (0, r) =
        (p.ε r v + p.d r) * u (0, r) - p.ε r v * u (1, r) ∧
      (u ᵥ* (transitions p v - newInfections p v)) (1, r) =
        (p.γ r v + p.d r) * u (1, r) - ∑ q, p.β q r v * (p.b q / p.d q) * u (0, q) := by
  constructor <;>
  · simp only [vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.sub_apply,
      transitions_apply, newInfections_apply]
    simp [Finset.sum_ite_eq', mul_comm]
    ring

theorem extinctionProb_eq_one_of_pathogenR0_lt_one {v : Fin V} (hR : pathogenR0 p v < 1)
    (i : Fin 2 × Fin P) : extinctionProb (offspringLaw p) (i, v) = 1 := by
  have hz := extinctionProb_mem_Icc (offspringLaw p)
  have hz1 : ∀ j, extinctionProb (offspringLaw p) j ≤ 1 := fun j => by simpa using hz.2 j
  set A := transitions p v - newInfections p v with hA
  have hV := transitions_isNonsingularMMatrix p v
  have hM : A.IsNonsingularMMatrix := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · rw [hA, Matrix.sub_apply]
      linarith [hV.1 i j hij, newInfections_nonneg p v i j]
    · rw [hA, neg_sub]
      exact (isHurwitz_sub_iff_R0_lt_one (newInfections_nonneg p v) hV).2
        (by rwa [pathogenR0_eq] at hR)
  set x := A⁻¹ *ᵥ fun _ => (1 : ℝ) with hx
  have hx0 : ∀ j, 0 ≤ x j := fun j => by
    simp only [hx, mulVec, dotProduct, mul_one]
    exact Finset.sum_nonneg fun k _ => hM.inv_nonneg j k
  have hAx : A *ᵥ x = fun _ => 1 := by
    rw [hx, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hM.isUnit),
      one_mulVec]
  set u : Fin 2 × Fin P → ℝ := fun j => 1 - extinctionProb (offspringLaw p) (j, v) with hu
  have hu0 : ∀ j, 0 ≤ u j := fun j => sub_nonneg.2 (hz1 (j, v))
  have huA : ∀ j, (u ᵥ* A) j ≤ 0 := by
    rintro ⟨t, r⟩
    obtain ⟨h0, h1⟩ := vecMul_transitions_sub_newInfections p u v r
    fin_cases t
    · rw [Fin.zero_eta, hA, h0, hu]
      linarith [one_sub_extinctionProb_latent p r v]
    · rw [Fin.mk_one, hA, h1, hu]
      dsimp only
      have hI := one_sub_extinctionProb_infectious p r v
      have hS : 0 ≤ ∑ q, p.β q r v * (p.b q / p.d q) *
          (1 - extinctionProb (offspringLaw p) ((0, q), v)) :=
        Finset.sum_nonneg fun q _ => mul_nonneg (mul_nonneg (p.β_nonneg _ _ _)
          (div_pos (p.b_pos _) (p.d_pos _)).le) (sub_nonneg.2 (hz1 _))
      linarith [mul_nonneg hS (sub_nonneg.2 (hz1 ((1, r), v)))]
  have hsum : ∑ j, u j ≤ 0 := by
    have h := dotProduct_mulVec u A x
    rw [hAx] at h
    calc ∑ j, u j = u ⬝ᵥ fun _ => (1 : ℝ) := by simp [dotProduct]
      _ = (u ᵥ* A) ⬝ᵥ x := h
      _ ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (huA j) (hx0 j)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hu0 j).1
    (le_antisymm hsum (Finset.sum_nonneg fun j _ => hu0 j)) i (Finset.mem_univ i)
  rw [hu] at this
  linarith

-- For an irreducible transmission matrix of pathogen `v`, if one type of pathogen `v` dies out
-- almost surely then all do: certain extinction spreads from a species to the species it can
-- infect, backwards along the paths of the transmission matrix.
private theorem extinctionProb_eq_one_of_irreducible {v : Fin V}
    (hirr : (Matrix.of fun q r => p.β q r v).IsIrreducible) {j₀ : Fin 2 × Fin P}
    (h₀ : extinctionProb (offspringLaw p) (j₀, v) = 1) (j : Fin 2 × Fin P) :
    extinctionProb (offspringLaw p) (j, v) = 1 := by
  have hz := extinctionProb_mem_Icc (offspringLaw p)
  have hLI : ∀ r, extinctionProb (offspringLaw p) ((0, r), v) = 1 ↔
      extinctionProb (offspringLaw p) ((1, r), v) = 1 := by
    intro r
    have h := one_sub_extinctionProb_latent p r v
    have hε := p.ε_pos r v
    have hd := p.d_pos r
    constructor <;> intro h1
    · rw [h1, sub_self, mul_zero] at h
      have := (mul_eq_zero.1 h.symm).resolve_left hε.ne'
      linarith
    · rw [h1, sub_self, mul_zero] at h
      have := (mul_eq_zero.1 h).resolve_left (by linarith)
      linarith
  have hspread : ∀ q r, 0 < p.β q r v → extinctionProb (offspringLaw p) ((1, r), v) = 1 →
      extinctionProb (offspringLaw p) ((1, q), v) = 1 := by
    intro q r hqr h1
    have hI := one_sub_extinctionProb_infectious p r v
    rw [h1, sub_self, mul_zero, mul_one] at hI
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ => mul_nonneg (mul_nonneg
      (p.β_nonneg q' r v) (div_pos (p.b_pos q') (p.d_pos q')).le)
      (sub_nonneg.2 (by simpa using hz.2 ((0, q'), v)))).1 hI.symm q (Finset.mem_univ q)
    have h0 := (mul_eq_zero.1 hterm).resolve_left
      (mul_pos hqr (div_pos (p.b_pos q) (p.d_pos q))).ne'
    exact (hLI q).1 (by linarith)
  let _ : Quiver (Fin P) := toQuiver (Matrix.of fun q r => p.β q r v)
  have hpath : ∀ a b (π : Quiver.Path a b), extinctionProb (offspringLaw p) ((1, b), v) = 1 →
      extinctionProb (offspringLaw p) ((1, a), v) = 1 := by
    intro a b π
    induction π with
    | nil => exact id
    | cons π e ih => exact fun hc => ih (hspread _ _ (by simpa using e.down) hc)
  have hb : extinctionProb (offspringLaw p) ((1, j₀.2), v) = 1 := by
    obtain ⟨t, r⟩ := j₀
    fin_cases t
    · exact (hLI r).1 h₀
    · exact h₀
  obtain ⟨t, a⟩ := j
  obtain ⟨π, -⟩ := hirr.connected a j₀.2
  have ha := hpath a j₀.2 π hb
  fin_cases t
  · exact (hLI a).2 ha
  · exact ha

-- A supercritical pathogen has a type that survives with positive probability: with `w ≥ 0` a
-- left eigenvector of the Metzler matrix `F_v - V_v` for its spectral bound `r > 0`, the vector
-- `1 - t w` (on the types of pathogen `v`, `1` elsewhere) lies above its image under the
-- generating function for small `t > 0`. Main's `isLeast_extinctionProb` comparison then puts the
-- extinction probabilities below it.
private theorem exists_extinctionProb_lt_one {v : Fin V} (hR : 1 < pathogenR0 p v) :
    ∃ j, extinctionProb (offspringLaw p) (j, v) < 1 := by
  set W := newInfections p v - transitions p v with hW
  have hV := transitions_isNonsingularMMatrix p v
  obtain ⟨μ, hμ, hμre⟩ := (exists_re_pos_iff_one_lt_R0 (newInfections_nonneg p v) hV).2
    (by rwa [pathogenR0_eq] at hR)
  have hne : Nonempty (Fin 2 × Fin P) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [spectrum.of_subsingleton] at hμ
    exact hμ
  have hWt : ∀ i j, i ≠ j → 0 ≤ Wᵀ i j := fun i j hij => by
    rw [transpose_apply, hW, Matrix.sub_apply]
    linarith [newInfections_nonneg p v j i, hV.1 j i (Ne.symm hij)]
  obtain ⟨r, w, hw0, hw1, hWw, hbound⟩ :=
    MetaMathlibExt.Matrix.exists_nonneg_eigenvector_of_metzler hWt
  have hr : 0 < r := by
    refine hμre.trans_le (hbound μ ?_)
    rw [transpose_map, mem_spectrum_iff_isRoot_charpoly, charpoly_transpose,
      ← mem_spectrum_iff_isRoot_charpoly]
    exact hμ
  have hwle : ∀ j, w j ≤ 1 := fun j => hw1 ▸ Finset.single_le_sum (fun i _ => hw0 i)
    (Finset.mem_univ j)
  -- the left eigenvector equations, entry by entry
  have hvec : w ᵥ* (transitions p v - newInfections p v) = -(r • w) := by
    rw [← neg_sub, vecMul_neg, ← hW, ← hWw, ← vecMul_transpose, transpose_transpose]
  have hA : ∀ r', p.ε r' v * w (1, r') = (p.ε r' v + p.d r' + r) * w (0, r') := by
    intro r'
    have h := congrFun hvec (0, r')
    rw [(vecMul_transitions_sub_newInfections p w v r').1] at h
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h
    linarith
  have hB : ∀ r', ∑ q, p.β q r' v * (p.b q / p.d q) * w (0, q) =
      (p.γ r' v + p.d r' + r) * w (1, r') := by
    intro r'
    have h := congrFun hvec (1, r')
    rw [(vecMul_transitions_sub_newInfections p w v r').2] at h
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h
    linarith
  -- a small step `t`
  set C := ∑ r', (p.γ r' v + p.d r') + 1 with hC
  have hCle : ∀ r', p.γ r' v + p.d r' ≤ C := fun r' => by
    have := Finset.single_le_sum (f := fun r' => p.γ r' v + p.d r')
      (fun r'' _ => add_nonneg (p.γ_nonneg r'' v) (p.d_pos r'').le) (Finset.mem_univ r')
    linarith
  have hCpos : 0 < C := by
    have : 0 ≤ ∑ r', (p.γ r' v + p.d r') :=
      Finset.sum_nonneg fun r' _ => add_nonneg (p.γ_nonneg r' v) (p.d_pos r').le
    linarith
  set t := r / (r + C) with ht
  have ht0 : 0 < t := div_pos hr (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have htr : ∀ r', t * (p.γ r' v + p.d r' + r) ≤ r := fun r' => by
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [hCle r']
  set s : (Fin 2 × Fin P) × Fin V → ℝ := fun j => if j.2 = v then 1 - t * w j.1 else 1 with hs
  have hsI : s ∈ Set.Icc 0 1 := by
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> by_cases h : j.2 = v <;>
      simp only [hs, h, ↓reduceIte, Pi.zero_apply, Pi.one_apply]
    · nlinarith [hwle j.1, hw0 j.1]
    · exact zero_le_one
    · nlinarith [hw0 j.1]
    · exact le_rfl
  have hle : genFun (offspringLaw p) s ≤ s := by
    rintro ⟨⟨k, r'⟩, w'⟩
    by_cases hw' : w' = v
    · subst hw'
      fin_cases k
      · have hε := p.ε_pos r' w'
        have hd := p.d_pos r'
        rw [Fin.zero_eta, genFun_offspringLaw_latent]
        simp only [hs, ↓reduceIte]
        rw [div_le_iff₀ (by linarith)]
        nlinarith [hA r', mul_nonneg hr.le (hw0 (0, r')), ht0]
      · have hΛ := eventRate_pos p r' w'
        rw [Fin.mk_one, genFun_offspringLaw_infectious]
        simp only [hs, ↓reduceIte]
        rw [div_le_iff₀ hΛ]
        have hsum : ∑ q, p.β q r' w' * (p.b q / p.d q) * (1 - t * w (0, q)) =
            ∑ q, p.β q r' w' * (p.b q / p.d q) -
              t * ∑ q, p.β q r' w' * (p.b q / p.d q) * w (0, q) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun q _ => by ring
        rw [hsum, hB r']
        have hfac : 0 ≤ r - t * w (1, r') * (p.γ r' w' + p.d r' + r) := by
          nlinarith [htr r', hwle (1, r'), hw0 (1, r'), p.γ_nonneg r' w', p.d_pos r']
        nlinarith [mul_nonneg (mul_nonneg ht0.le (hw0 (1, r'))) hfac]
    · rw [genFun_congr p (s' := 1) (fun j => by simp [hs, hw']) (k, r'), genFun_one]
      simp [hs, hw']
  have hzs := extinctionProb_le_of_genFun_le (offspringLaw p) hsI hle
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra h
    push Not at h
    have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  refine ⟨j, (hzs (j, v)).trans_lt ?_⟩
  simp only [hs, ↓reduceIte]
  nlinarith

theorem extinctionProb_lt_one_of_one_lt_pathogenR0 {v : Fin V} (hR : 1 < pathogenR0 p v)
    (hirr : (Matrix.of fun q r => p.β q r v).IsIrreducible) (j : Fin 2 × Fin P) :
    extinctionProb (offspringLaw p) (j, v) < 1 := by
  obtain ⟨j₁, hj₁⟩ := exists_extinctionProb_lt_one p hR
  refine lt_of_le_of_ne (by simpa using (extinctionProb_mem_Icc (offspringLaw p)).2 (j, v))
    fun h => ?_
  exact hj₁.ne (extinctionProb_eq_one_of_irreducible p hirr h j₁)

/-! ### Several initial individuals -/

-- From an initial generation `n`, the process dies out by generation `k` with probability
-- `∏ⱼ ((f^[k] 0) j) ^ n j`: its generation laws are the iterates of `μ ↦ μ.bind (offspringSum ν)`
-- from `δ_n`, and the generating function of a bind is the integral of the generating functions
-- of `offspringSum ν`, which main computes (`integral_prod_pow_offspringSum`). Main's extinction
-- probabilities are for one initial individual, so the product over several is derived here.
private theorem iSup_iterate_bind_real_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure (ι → ℕ)) [∀ j, IsProbabilityMeasure (ν j)] (n : ι → ℕ) :
    ⨆ k, ((fun μ => μ.bind (offspringSum ν))^[k] (Measure.dirac n)).real {0} =
      ∏ j, extinctionProb ν j ^ n j := by
  set Φ := fun μ : Measure (ι → ℕ) => μ.bind (offspringSum ν) with hΦ
  have hprob : ∀ k, IsProbabilityMeasure (Φ^[k] (Measure.dirac n)) := by
    intro k
    induction k with
    | zero => exact Measure.dirac.isProbabilityMeasure
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
        (ae_of_all _ fun z => inferInstance)
  -- bounded functions integrate against a bind by integrating the kernel first
  have hbind : ∀ (m : Measure (ι → ℕ)) [IsProbabilityMeasure m] (g : (ι → ℕ) → ℝ),
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      ∫ x, g x ∂(m.bind (offspringSum ν)) = ∫ a, ∫ x, g x ∂(offspringSum ν a) ∂m := by
    intro m _ g hg
    have hint : ∀ μ : Measure (ι → ℕ), IsProbabilityMeasure μ → ∀ h : (ι → ℕ) → ℝ,
        (∀ x, 0 ≤ h x ∧ h x ≤ 1) → Integrable h μ := fun μ _ h hh =>
      Integrable.of_bound (measurable_of_countable h).aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hh x).1]; exact (hh x).2)
    have hin : ∀ a, 0 ≤ ∫ x, g x ∂(offspringSum ν a) ∧ ∫ x, g x ∂(offspringSum ν a) ≤ 1 :=
      fun a => ⟨integral_nonneg fun x => (hg x).1, by
        calc ∫ x, g x ∂(offspringSum ν a) ≤ ∫ _, (1 : ℝ) ∂(offspringSum ν a) :=
              integral_mono (hint _ inferInstance g hg) (integrable_const 1) fun x => (hg x).2
          _ = 1 := by simp⟩
    have hbp : IsProbabilityMeasure (m.bind (offspringSum ν)) :=
      isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
        (ae_of_all _ fun z => inferInstance)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (hg x).1)
        (measurable_of_countable g).aestronglyMeasurable,
      Measure.lintegral_bind (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun a => (hin a).1)
        (measurable_of_countable _).aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun a =>
      (ofReal_integral_eq_lintegral_ofReal (hint _ inferInstance g hg)
        (ae_of_all _ fun x => (hg x).1)).symm
  -- the generating function of generation `k`
  have hgen : ∀ k (s : ι → ℝ), s ∈ Set.Icc 0 1 →
      ∫ x, ∏ l, s l ^ x l ∂(Φ^[k] (Measure.dirac n)) = ∏ j, ((genFun ν)^[k] s j) ^ n j := by
    intro k
    induction k with
    | zero =>
      intro s _
      simp only [Function.iterate_zero, id_eq]
      exact integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable
    | succ k ih =>
      intro s hs
      have hps : ∀ x : ι → ℕ, 0 ≤ ∏ l, s l ^ x l ∧ ∏ l, s l ^ x l ≤ 1 := fun x =>
        ⟨Finset.prod_nonneg fun l _ => pow_nonneg (hs.1 l) _,
          Finset.prod_le_one₀ (fun l _ => pow_nonneg (hs.1 l) _)
            fun l _ => pow_le_one₀ (hs.1 l) (hs.2 l)⟩
      have := hprob k
      rw [Function.iterate_succ_apply', hΦ, hbind _ _ hps, Function.iterate_succ_apply]
      simp_rw [integral_prod_pow_offspringSum]
      exact ih _ (genFun_mem_Icc ν hs)
  -- dying out by generation `k`
  have hzero : ∀ k, (Φ^[k] (Measure.dirac n)).real {0} = ∏ j, ((genFun ν)^[k] 0 j) ^ n j := by
    intro k
    rw [← hgen k 0 ⟨le_rfl, zero_le_one⟩]
    have hind : (fun x : ι → ℕ => ∏ l, (0 : ι → ℝ) l ^ x l) =
        ({0} : Set (ι → ℕ)).indicator 1 := by
      funext x
      by_cases hx : x = 0
      · rw [hx, Set.indicator_of_mem (Set.mem_singleton 0)]
        simp
      · rw [Set.indicator_of_notMem (by simpa using hx)]
        obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [zero_pow hl])
    rw [hind, integral_indicator_one (measurableSet_singleton 0)]
  have htend : ∀ j, Filter.Tendsto (fun k => (genFun ν)^[k] 0 j) Filter.atTop
      (nhds (extinctionProb ν j)) := fun j => by
    simpa only [law_real_zero] using tendsto_law_real_zero ν j
  have hmem : ∀ k, (genFun ν)^[k] 0 ∈ Set.Icc 0 1 := fun k =>
    iterate_genFun_mem_Icc ν k ⟨le_rfl, zero_le_one⟩
  have hmono : Monotone fun k => ∏ j, ((genFun ν)^[k] 0 j) ^ n j := fun a b hab =>
    Finset.prod_le_prod₀ (fun j _ => pow_nonneg ((hmem a).1 j) _)
      fun j _ => pow_le_pow_left₀ ((hmem a).1 j) (monotone_iterate_genFun_zero ν hab j) _
  have hbdd : BddAbove (Set.range fun k => ∏ j, ((genFun ν)^[k] 0 j) ^ n j) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact Finset.prod_le_one₀ (fun j _ => pow_nonneg ((hmem k).1 j) _)
      fun j _ => pow_le_one₀ ((hmem k).1 j) ((hmem k).2 j)
  simp_rw [hzero]
  exact tendsto_nhds_unique (tendsto_atTop_ciSup hmono hbdd)
    (tendsto_finsetProd _ fun j _ => (htend j).pow _)

/-! ### The main theorem -/

/-- **Extinction probabilities in the branching approximation of the multi-pathogen model.**
For the rates of the multi-host, multi-pathogen transmission model, take the branching
approximation whose types are the latent and infectious hosts of each species $p$ and pathogen
$v$, with offspring generating functions $f^\ell_{pv}$ and $f^i_{pv}$, and let $\mathbf z$ be its
vector of extinction probabilities from one individual of each type. Let $\mathcal R_{0v}$ be the
reproduction number of pathogen $v$ and $\mathcal R_0$ the basic reproduction number. Then:

* $f^\ell_{pv}(\mathbf u) = (\varepsilon_{pv} u^i_{pv} + d_p) / (\varepsilon_{pv} + d_p)$ and
  $f^i_{pv}(\mathbf u) = \bigl((\sum_q \beta_{qpv} S_q^0 u^\ell_{qv}) u^i_{pv} + \gamma_{pv} +
  d_p\bigr) / \Lambda_{pv}$, with $S_q^0 = b_q / d_q$ and
  $\Lambda_{pv} = \sum_q \beta_{qpv} S_q^0 + \gamma_{pv} + d_p$;
* $\mathbf z$ is the minimal fixed point of the generating functions in $[0, 1]^{2PV}$;
* starting from $\ell_{pv0}$ latent and $i_{pv0}$ infectious individuals of each type, the
  extinction probability is $\prod_{p}\prod_{v} \bigl((\varepsilon_{pv} z^i_{pv} + d_p) /
  (\varepsilon_{pv} + d_p)\bigr)^{\ell_{pv0}} (z^i_{pv})^{i_{pv0}}$;
* $\mathbf z$ splits by pathogen: for each pathogen $v$, the coordinates $\mathbf z_{\cdot v}$ form
  the minimal fixed point in $[0, 1]^{2P}$ of the generating functions of pathogen $v$, evaluated
  with all other coordinates equal to $1$;
* every coordinate of $\mathbf z$ is positive (derived here);
* if $\mathcal R_{0v} < 1$, then $\mathbf z_{\cdot v} = \mathbf 1$;
* if $\mathcal R_{0v} > 1$ and the transmission matrix $(\beta_{pqv})_{p,q}$ is irreducible, then
  every coordinate of $\mathbf z_{\cdot v}$ is less than $1$;
* if $\mathcal R_0 < 1$, then $\mathbf z = \mathbf 1$;
* if $\mathcal R_{0v} > 1$ and $(\beta_{pqv})_{p,q}$ is irreducible, then from any initial
  population with an individual of pathogen $v$ the extinction probability is less than $1$, so
  the outbreak probability is positive.

The extinction probability from an initial population is the limit of the probabilities that the
process started from it has died out by generation $k$. Reading the irreducibility of the
transmission matrix as its nonnegative entries having a strongly connected graph of positive
entries, reading the splitting by pathogen as the minimal-fixed-point statement above, and
reading the page's positive outbreak probability under the irreducibility hypothesis of the
preceding claim, is introduced here.

Source: as stated on the repository page
[Outbreak probability for multiple pathogens across host species](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/epidemics-on-random-graphs/stochastic-and-network-epidemics/multi-host-multi-pathogen-transmission/outbreak-probability-for-multiple-pathogens-across-host-species.md),
which credits C. Djuikem and J. Arino, *Transmission of Multiple Pathogens Across Species*,
Bulletin of Mathematical Biology 87 (2025), 87, with locators from its [preprint version,
arXiv:2405.20264 (2024) (multi-species model, Lemma 1, Theorems 2–4)][djuikem2024transmission]
(not read; unverified). -/
theorem extinction_probabilities_of_branching_approximation :
    (∀ (s : (Fin 2 × Fin P) × Fin V → ℝ) r v, genFun (offspringLaw p) s ((0, r), v) =
      (p.ε r v * s ((1, r), v) + p.d r) / (p.ε r v + p.d r)) ∧
    (∀ (s : (Fin 2 × Fin P) × Fin V → ℝ) r v, genFun (offspringLaw p) s ((1, r), v) =
      ((∑ q, p.β q r v * (p.b q / p.d q) * s ((0, q), v)) * s ((1, r), v) + p.γ r v + p.d r) /
        (∑ q, p.β q r v * (p.b q / p.d q) + p.γ r v + p.d r)) ∧
    IsLeast {s | s ∈ Set.Icc 0 1 ∧ genFun (offspringLaw p) s = s}
      (extinctionProb (offspringLaw p)) ∧
    (∀ n : (Fin 2 × Fin P) × Fin V → ℕ,
      ⨆ k, ((fun μ => μ.bind (offspringSum (offspringLaw p)))^[k] (Measure.dirac n)).real {0} =
        ∏ r, ∏ v, ((p.ε r v * extinctionProb (offspringLaw p) ((1, r), v) + p.d r) /
          (p.ε r v + p.d r)) ^ n ((0, r), v) *
            extinctionProb (offspringLaw p) ((1, r), v) ^ n ((1, r), v)) ∧
    (∀ v, IsLeast {s : Fin 2 × Fin P → ℝ | s ∈ Set.Icc 0 1 ∧
      (fun i => genFun (offspringLaw p) (fun j => if j.2 = v then s j.1 else 1) (i, v)) = s}
      (fun i => extinctionProb (offspringLaw p) (i, v))) ∧
    (∀ i, 0 < extinctionProb (offspringLaw p) i) ∧
    (∀ v, pathogenR0 p v < 1 → ∀ i, extinctionProb (offspringLaw p) (i, v) = 1) ∧
    (∀ v, 1 < pathogenR0 p v → (Matrix.of fun q r => p.β q r v).IsIrreducible →
      ∀ i, extinctionProb (offspringLaw p) (i, v) < 1) ∧
    (R0 (blockDiagonal (newInfections p)) (blockDiagonal (transitions p)) < 1 →
      extinctionProb (offspringLaw p) = 1) ∧
    (∀ v, 1 < pathogenR0 p v → (Matrix.of fun q r => p.β q r v).IsIrreducible →
      ∀ n : (Fin 2 × Fin P) × Fin V → ℕ, (∃ i, 0 < n (i, v)) →
        ⨆ k, ((fun μ => μ.bind (offspringSum (offspringLaw p)))^[k]
          (Measure.dirac n)).real {0} < 1) := by
  have hz := extinctionProb_mem_Icc (offspringLaw p)
  have hz1 : ∀ j, extinctionProb (offspringLaw p) j ≤ 1 := fun j => by simpa using hz.2 j
  have hz0 : ∀ j, 0 ≤ extinctionProb (offspringLaw p) j := fun j => by simpa using hz.1 j
  have hprod := iSup_iterate_bind_real_zero (offspringLaw p)
  refine ⟨genFun_offspringLaw_latent p, genFun_offspringLaw_infectious p,
    MathlibExt.Probability.MultitypeGaltonWatson.isLeast_extinctionProb (offspringLaw p),
    fun n => ?_, isLeast_extinctionProb_pathogen p, extinctionProb_pos p,
    fun v hR => extinctionProb_eq_one_of_pathogenR0_lt_one p hR,
    fun v hR hirr => extinctionProb_lt_one_of_one_lt_pathogenR0 p hR hirr, fun hR => ?_,
    fun v hR hirr n hn => ?_⟩
  · rw [hprod, Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_two,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have h := congrFun (genFun_extinctionProb (offspringLaw p)) ((0, r), v)
    rw [genFun_offspringLaw_latent] at h
    rw [← h]
  · funext ⟨i, v⟩
    refine extinctionProb_eq_one_of_pathogenR0_lt_one p (lt_of_le_of_lt ?_ hR) i
    rw [R0_blockDiagonal_eq_iSup]
    exact le_ciSup (Set.finite_range _).bddAbove v
  · obtain ⟨i₀, hi₀⟩ := hn
    rw [hprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (i₀, v))]
    calc extinctionProb (offspringLaw p) (i₀, v) ^ n (i₀, v) *
          ∏ j ∈ Finset.univ.erase (i₀, v), extinctionProb (offspringLaw p) j ^ n j
        ≤ extinctionProb (offspringLaw p) (i₀, v) ^ n (i₀, v) * 1 :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun j _ => pow_nonneg (hz0 j) _)
            fun j _ => pow_le_one₀ (hz0 j) (hz1 j)) (pow_nonneg (hz0 _) _)
      _ < 1 := by
          rw [mul_one]
          exact pow_lt_one₀ (hz0 _) (extinctionProb_lt_one_of_one_lt_pathogenR0 p hR hirr i₀)
            hi₀.ne'

end Domains.Biology.Epidemiology.MultiHostMultiPathogen
