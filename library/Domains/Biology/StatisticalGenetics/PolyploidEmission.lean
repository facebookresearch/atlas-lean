/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith

/-! # Dosage and read-count likelihoods for polyploid genotypes

The dosage error acts on a likelihood vector before observations are combined across
markers. The product over markers is conditional on a whole hidden path; summing over
that path precedes the product over independent offspring.
-/

@[expose] public section

namespace WantedExt.Biology.PolyploidEmissionWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- Correct calls have weight `1 - ε`; each of the other `K` dosages has weight `ε / K`. -/
noncomputable def dosageError (K : ℕ) (ε : ℝ) (d y : Fin (K + 1)) : ℝ :=
  if y = d then 1 - ε else ε / K

/-- Probability that a read shows allele 1 when the allele-2 dosage is `d'` out of `K` copies
and each read shows the other allele with probability `δ`:
`(1 - d' / K) * (1 - δ) + d' / K * δ`. -/
noncomputable def readProbability (K : ℕ) (δ : ℝ) (d' : Fin (K + 1)) : ℝ :=
  (1 - (d'.val : ℝ) / K) * (1 - δ) + (d'.val : ℝ) / K * δ

/-- Likelihood of `r₁` allele-1 reads and `r₂` allele-2 reads given the total depth `r₁ + r₂`:
the binomial mass `(r₁ + r₂).choose r₁ * q ^ r₁ * (1 - q) ^ r₂` with
`q = readProbability K δ d'`. -/
noncomputable def readLikelihood (K : ℕ) (δ : ℝ) (r₁ r₂ : ℕ)
    (d' : Fin (K + 1)) : ℝ :=
  ((r₁ + r₂).choose r₁ : ℝ) * readProbability K δ d' ^ r₁ *
    (1 - readProbability K δ d') ^ r₂

/-- Count allele-2 copies, preserving multiplicities of homolog origins. -/
def alleleDosage (K : ℕ) (a : Fin K → Bool) : Fin (K + 1) :=
  ⟨∑ i, if a i then 1 else 0, by
    have h : (∑ i : Fin K, if a i then 1 else 0) ≤ K := by
      calc
        _ ≤ ∑ _i : Fin K, 1 := Finset.sum_le_sum (fun i _ => by split <;> simp)
        _ = K := by simp
    omega⟩

/-- Evaluate a likelihood at the dosage determined by phased genotypes and hidden origins. -/
def inheritedLikelihood {Genotype Hidden : Type*} (K : ℕ)
    (E : Fin (K + 1) → (Fin (K + 1) → ℝ) → ℝ)
    (alleles : Genotype → Hidden → Fin K → Bool) (G : Genotype) (s : Hidden)
    (L : Fin (K + 1) → ℝ) : ℝ :=
  E (alleleDosage K (alleles G s)) L

/-- The dosage kernel, its action on likelihoods, the fixed-depth binomial model and the
joint laws conditional on parental genotypes, before and after marginalising hidden paths. -/
def EmissionConditions (K : ℕ) (ε δ : ℝ)
    (E : Fin (K + 1) → (Fin (K + 1) → ℝ) → ℝ) : Prop :=
  (∀ d : Fin (K + 1),
    (∀ y : Fin (K + 1),
      dosageError K ε d y =
        (1 - ε) * (if y = d then 1 else 0) +
          ε / K * (if y ≠ d then 1 else 0)) ∧
    (∀ y : Fin (K + 1), 0 ≤ dosageError K ε d y) ∧
    (∑ y, dosageError K ε d y = 1) ∧
    (∑ y, if y ≠ d then dosageError K ε d y else 0) = ε ∧
    (∃ p : PMF (Fin (K + 1)), ∀ y, (p y).toReal = dosageError K ε d y) ∧
    (∀ L : Fin (K + 1) → ℝ,
      E d L = ∑ d', L d' * dosageError K ε d d') ∧
    (∀ r₁ r₂ : ℕ,
      E d (readLikelihood K δ r₁ r₂) =
        ∑ d' : Fin (K + 1),
          ((r₁ + r₂).choose r₁ : ℝ) * readProbability K δ d' ^ r₁ *
            (1 - readProbability K δ d') ^ r₂ * dosageError K ε d d') ∧
    (∀ L : Fin (K + 1) → ℝ,
      E d L = (1 - ε) * L d + ε / K * ((∑ d', L d') - L d)) ∧
    (∀ L : Fin (K + 1) → ℝ, (∀ d', L d' ∈ Set.Icc 0 1) →
      E d L ∈ Set.Icc 0 1) ∧
    (∀ y : Fin (K + 1),
      (∑ d' : Fin (K + 1), if y = d' then (1 : ℝ) else 0) = 1 ∧
      E d (fun d' => if y = d' then 1 else 0) = dosageError K ε d y) ∧
    E d (fun _ => 1) = 1) ∧
  (∀ d' : Fin (K + 1), ∃ q : unitInterval,
    (q : ℝ) = readProbability K δ d' ∧
    ∀ r₁ r₂ : ℕ,
      (binomial (r₁ + r₂) q).real {r₁} = readLikelihood K δ r₁ r₂ d') ∧
  (∀ (Genotype Hidden : Type*) (alleles : Genotype → Hidden → Fin K → Bool)
      (G : Genotype) (s : Hidden) (L : Fin (K + 1) → ℝ),
    inheritedLikelihood K E alleles G s L =
      (1 - ε) * L (alleleDosage K (alleles G s)) +
        ε / K * ((∑ d', L d') - L (alleleDosage K (alleles G s)))) ∧
  (∀ (Genotype Hidden Obs : Type*) [Fintype Hidden] [Fintype Obs]
      [MeasurableSpace Hidden] [MeasurableSingletonClass Hidden]
      [MeasurableSpace Obs] [MeasurableSingletonClass Obs]
      (N T : ℕ) (alleles : Genotype → Fin N → Fin T → Hidden → Fin K → Bool)
      (G : Genotype) (p : Genotype → Fin N → PMF Hidden)
      (L : Fin N → Fin T → Fin (K + 1) → PMF Obs),
    ∃ R : (Fin N → Hidden) → PMF (Fin N → Fin T → Obs),
      (∀ (s : Fin N → Hidden) (y : Fin N → Fin T → Obs),
        (R s y).toReal =
          ∏ i, ∏ t, inheritedLikelihood K E (fun G s => alleles G i t s) G (s i)
            (fun d' => (L i t d' (y i t)).toReal)) ∧
      (∀ s, iIndepFun (fun j : Fin N × Fin T => fun y => y j.1 j.2)
        (R s).toMeasure) ∧
      ∃ P : PMF ((Fin N → Hidden) × (Fin N → Fin T → Obs)),
      (∀ (s : Fin N → Hidden) (y : Fin N → Fin T → Obs),
        (P (s, y)).toReal =
          (∏ i, (p G i (s i)).toReal) * (R s y).toReal) ∧
      iIndepFun (fun i : Fin N => fun x => x.2 i) P.toMeasure ∧
      (∀ y : Fin N → Fin T → Obs,
        (∑ s : Fin N → Hidden, (P (s, y)).toReal) =
          ∏ i : Fin N, ∑ s : Hidden,
            (p G i s).toReal *
              ∏ t, inheritedLikelihood K E (fun G s => alleles G i t s) G s
                (fun d' => (L i t d' (y i t)).toReal)))

/-- Given independent hidden paths with laws `p i` and marker laws `Q i s t` given path `s`,
there is a conditional law with independent offspring-marker observations and a joint law
of paths and observations. In the latter the offspring sequences are independent, and their
likelihood is a product of per-offspring sums over paths. -/
theorem jointObservationLaw {Hidden Obs : Type*} [Fintype Hidden] [Finite Obs]
    [MeasurableSpace Hidden] [MeasurableSpace Obs] [MeasurableSingletonClass Obs] {N T : ℕ}
    (p : Fin N → PMF Hidden) (Q : Fin N → Hidden → Fin T → PMF Obs) :
    ∃ R : (Fin N → Hidden) → PMF (Fin N → Fin T → Obs),
      (∀ s y, (R s y).toReal = ∏ i, ∏ t, (Q i (s i) t (y i t)).toReal) ∧
      (∀ s, iIndepFun (fun j : Fin N × Fin T => fun y => y j.1 j.2) (R s).toMeasure) ∧
      ∃ P : PMF ((Fin N → Hidden) × (Fin N → Fin T → Obs)),
        (∀ s y, (P (s, y)).toReal = (∏ i, (p i (s i)).toReal) * (R s y).toReal) ∧
        iIndepFun (fun i : Fin N => fun x => x.2 i) P.toMeasure ∧
        ∀ y, (∑ s : Fin N → Hidden, (P (s, y)).toReal) =
          ∏ i, ∑ s, (p i s).toReal * ∏ t, (Q i s t (y i t)).toReal := by
  classical
  let _ := Fintype.ofFinite Obs
  let B := fun i s => (Measure.pi fun t => (Q i s t).toMeasure).toPMF
  let R := fun s : Fin N → Hidden => (Measure.pi fun i => (B i (s i)).toMeasure).toPMF
  have hB (i) (s) (y) : B i s y = ∏ t, Q i s t (y t) := by
    simp only [B, Measure.toPMF_apply, Measure.pi_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hR (s) (y) : R s y = ∏ i, B i (s i) (y i) := by
    simp only [R, Measure.toPMF_apply, Measure.pi_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  refine ⟨R, fun s y => ?_, fun s => ?_, ?_⟩
  · simp only [hR, hB, ENNReal.toReal_prod]
  · simp only [R, B, Measure.toPMF_toMeasure]
    simpa only [Measure.infinitePi_eq_pi, id_eq] using
      (iIndepFun_uncurry_infinitePi' (X := fun _ _ => id)
        (fun i t => (Q i (s i) t).toMeasure) (fun _ _ => measurable_id))
  let P : PMF ((Fin N → Hidden) × (Fin N → Fin T → Obs)) := PMF.ofFintype
    (fun x => (∏ i, p i (x.1 i)) * R x.1 x.2) (by
      rw [Fintype.sum_prod_type]
      have htotal (s) : ∑ y, R s y = 1 := (tsum_fintype _).symm.trans (R s).tsum_coe
      simp only [← Finset.mul_sum, htotal, mul_one]
      rw [← Fintype.prod_sum (fun i s => p i s)]
      exact Finset.prod_eq_one fun i _ => (tsum_fintype _).symm.trans (p i).tsum_coe)
  have hP (s) (y) : P (s, y) = (∏ i, p i (s i)) * R s y := rfl
  refine ⟨P, fun s y => ?_, ?_, fun y => ?_⟩
  · rw [hP, ENNReal.toReal_mul, ENNReal.toReal_prod]
  · -- Marginalising the paths gives a product of mixtures of marker sequences.
    let μ := fun i => ((p i).bind (B i)).toMeasure
    have hmap : P.toMeasure.map Prod.snd = Measure.pi μ := by
      apply Measure.ext_of_singleton
      intro y
      rw [PMF.toMeasure_map _ _ measurable_snd,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply,
        tsum_fintype, Fintype.sum_prod_type, Measure.pi_singleton]
      simp only [Fintype.sum_ite_eq, μ, PMF.toMeasure_apply_singleton _ _
        (measurableSet_singleton _), PMF.bind_apply, tsum_fintype, Fintype.prod_sum,
        hP, hR, Finset.prod_mul_distrib]
    rw [iIndepFun_iff_map_fun_eq_pi_map (by fun_prop)]
    change P.toMeasure.map Prod.snd = _
    rw [hmap]
    congr 1
    funext i
    change μ i = P.toMeasure.map (Function.eval i ∘ Prod.snd)
    rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, hmap,
      (measurePreserving_eval μ i).map_eq]
  · simp only [Fintype.prod_sum, Finset.prod_mul_distrib, hP, hR, hB,
      ENNReal.toReal_mul, ENNReal.toReal_prod]

/-- Dosage and read-count likelihoods for polyploid genotypes: an emission function with
uniform dosage errors, fixed-depth binomial reads, and marginalization of general observation
likelihoods. Its defining conditions include the likelihood-vector formula, called-dosage
recovery, missing-data likelihood one, and conditional independence of offspring given phased
parental genotypes. Positive ploidy excludes division by zero; both error probabilities lie
in `[0,1]`. Likelihood vectors need not sum to one over dosages. The read model conditions on
total depth and specifies no distribution for depth itself.

Hidden parental-origin states and phased genotypes determine true allele-2 dosage by
`alleleDosage`. In the joint-law condition, `N` counts offspring, `T` counts markers, and
`Hidden` records a complete path: its law retains correlations between markers. `R` is the
observation law conditional on these paths and fixed phased genotypes `G`; `P` integrates the
paths and makes offspring observation sequences independent for each fixed `G`.
For tetraploids, take `K = 4`, `T = n + 1`, `Hidden = Meiosis n × Meiosis n`, and
`alleles G i t = tetraploidAlleles n t (fun a => G a t)` for marker-indexed phased genotypes.
Use the prerequisite's `independentGametes p q` for complete parental-origin paths as the
hidden law, also with `p = q` under selfing. Finite hidden and observation spaces with
measurable singletons make the discrete conditional laws precise; fixed-depth reads fit
this formulation. Taking `T = 1` gives the fixed-marker offspring law.

Source: C. Zheng, R. R. Amadeu, P. R. Muñoz and J. B. Endelman,
"Haplotype reconstruction in connected tetraploid F1 populations", Genetics 219 (2021),
iyab106, PolyOrigin genotype model, equations (1)–(5),
https://doi.org/10.1093/genetics/iyab106, PMCID PMC8633103. -/
public noncomputable def dosage_and_read_count_likelihoods (K : ℕ) (hK : 0 < K) (ε δ : ℝ)
    (hε : ε ∈ Set.Icc 0 1) (hδ : δ ∈ Set.Icc 0 1) :
    { E : Fin (K + 1) → (Fin (K + 1) → ℝ) → ℝ // EmissionConditions K ε δ E } := by
  let E := fun (d : Fin (K + 1)) (L : Fin (K + 1) → ℝ) =>
    ∑ y, L y * dosageError K ε d y
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hnonneg (d y : Fin (K + 1)) : 0 ≤ dosageError K ε d y := by
    unfold dosageError
    split
    · exact sub_nonneg.mpr hε.2
    · exact div_nonneg hε.1 hK'.le
  have formula (d : Fin (K + 1)) (L : Fin (K + 1) → ℝ) :
      E d L = (1 - ε) * L d + ε / K * ((∑ y, L y) - L d) := by
    unfold E
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d),
      ← Finset.sum_erase_eq_sub (Finset.mem_univ d), Finset.mul_sum]
    congr 1
    · simp [dosageError, mul_comm]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [dosageError, ite_eq_right (Finset.mem_erase.mp hy).1, mul_comm]
  have hmissing (d : Fin (K + 1)) : E d (fun _ => 1) = 1 := by
    rw [formula]
    simp [div_mul_cancel₀ ε hK'.ne']
  have hsum (d : Fin (K + 1)) : ∑ y, dosageError K ε d y = 1 := by
    simpa [E] using hmissing d
  let D (d : Fin (K + 1)) := PMF.ofFintype (fun y => ENNReal.ofReal (dosageError K ε d y))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hnonneg d y), hsum, ENNReal.ofReal_one])
  have hD (d y : Fin (K + 1)) : (D d y).toReal = dosageError K ε d y :=
    ENNReal.toReal_ofReal (hnonneg d y)
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro d
    refine ⟨?_, hnonneg d, hsum d, ?_, ⟨D d, hD d⟩, fun _ => rfl, fun _ _ => rfl,
      formula d, ?_, ?_, hmissing d⟩
    · intro y
      by_cases hy : y = d <;> simp [dosageError, hy]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), ite_eq_right (not_not.mpr rfl), zero_add]
      calc
        _ = ∑ y ∈ Finset.univ.erase d, dosageError K ε d y :=
          Finset.sum_congr rfl fun y hy => ite_eq_left (Finset.mem_erase.mp hy).1
        _ = ε := by rw [Finset.sum_erase_eq_sub (Finset.mem_univ d), hsum]; simp [dosageError]
    · intro L hL
      refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg (hL y).1 (hnonneg d y), ?_⟩
      exact (Finset.sum_le_sum fun y _ =>
        mul_le_of_le_one_left (hnonneg d y) (hL y).2).trans_eq (hsum d)
    · intro y
      simp [E, ite_mul]
  · intro d
    have hd : (d.val : ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ d.isLt
    have hx := div_nonneg (Nat.cast_nonneg (α := ℝ) d.val) hK'.le
    have hy := sub_nonneg.mpr ((div_le_one hK').mpr hd)
    have hq : readProbability K δ d ∈ Set.Icc 0 1 := by
      unfold readProbability
      refine ⟨add_nonneg (mul_nonneg hy (sub_nonneg.mpr hδ.2)) (mul_nonneg hx hδ.1), ?_⟩
      linarith [mul_nonneg hy hδ.1, mul_nonneg hx (sub_nonneg.mpr hδ.2)]
    refine ⟨⟨_, hq⟩, rfl, fun r₁ r₂ => ?_⟩
    rw [binomial_real_singleton, Nat.add_sub_cancel_left]
    rfl
  · intro Genotype Hidden alleles G s L
    exact formula _ L
  · intro Genotype Hidden Obs _ _ _ _ _ _ N T alleles G p L
    let d := fun i t s => alleleDosage K (alleles G i t s)
    let Q := fun i s t => (D (d i t s)).bind (L i t)
    have hQ (i : Fin N) (s : Hidden) (t : Fin T) (y : Obs) :
        (Q i s t y).toReal = inheritedLikelihood K E (fun G s => alleles G i t s) G s
          (fun d' => (L i t d' y).toReal) := by
      unfold Q
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.toReal_mul, hD, mul_comm]
    simpa only [hQ] using jointObservationLaw (p G) Q

end WantedExt.Biology.PolyploidEmissionWanted
