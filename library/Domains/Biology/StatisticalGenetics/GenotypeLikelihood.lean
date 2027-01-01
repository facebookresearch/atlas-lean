/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Data.Fintype.Fin

/-!
# Genotype likelihood of biallelic sequencing reads

Ordered reference and alternative reads, the per-sample read law with uniform
chromosome draws and independent Bernoulli errors, its closed-form likelihood
with reference and alternative products, the joint law over independent samples,
and the per-sample and joint likelihood identities for positive ploidy, valid
reference dosage and ordered coverage.

Source: H. Li, "A statistical framework for SNP calling, mutation discovery, association
mapping and population genetical parameter estimation from sequencing data", Bioinformatics
27 (2011), 2987–2993, Section 2.2, Equation (2), and Section 2.1 (independence),
https://doi.org/10.1093/bioinformatics/btr509.
-/

@[expose] public section

namespace WantedExt.Biology.GenotypeLikelihoodWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- The first `l` of `k` reads report reference (`true`), and the rest alternative (`false`).
Read index `j : Fin k` corresponds to base `j.val + 1` in the source. -/
def orderedReads (k l : ℕ) : Fin k → Bool :=
  fun j => decide (j.val < l)

/-- Observed-read law conditional on a fixed reference dosage `g` among `m` copies.
Copies numbered below `g` carry reference. Each read `j` independently draws a uniform copy
and an independent error flag that is `true` with probability `ε j`; a true flag flips the
sampled allele. -/
noncomputable def readLaw (m g k : ℕ) (ε : Fin k → unitInterval) :
    Measure (Fin k → Bool) :=
  Measure.map
    (fun x : Fin k → Fin m × Bool =>
      fun j => Bool.xor (decide ((x j).1.val < g)) (x j).2)
    (Measure.pi fun j : Fin k =>
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).prod
        (bernoulliMeasure true false (ε j)))

/-- The likelihood of `k` ordered reads of which the first `l` report reference: `1 / m ^ k`
times the product, over reads `j` with `j.val < l`, of `(m - g) ε j + g (1 - ε j)` and the
product, over reads `j` with `l ≤ j.val`, of `(m - g) (1 - ε j) + g ε j`, computed in `ℝ`. -/
noncomputable def likelihoodFormula (m g k l : ℕ) (ε : Fin k → unitInterval) : ℝ :=
  1 / (m : ℝ) ^ k *
    (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < l),
      (((m : ℝ) - g) * (ε j : ℝ) + g * (1 - (ε j : ℝ)))) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin k => l ≤ j.val),
      (((m : ℝ) - g) * (1 - (ε j : ℝ)) + g * (ε j : ℝ)))

/-- Joint read law of `n` independent samples: the product measure over samples `i` of
`readLaw (m i) (g i) (k i) (ε i)`, each sample conditional on its own fixed ploidy, reference
dosage, read depth and error rates. -/
noncomputable def jointReadLaw (n : ℕ) (m g k : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval) :
    Measure ((i : Fin n) → Fin (k i) → Bool) :=
  Measure.pi fun i => readLaw (m i) (g i) (k i) (ε i)
open scoped ENNReal in
private lemma uniform_finite (m : ℕ) (hm : 1 ≤ m) :
    IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))) := by
  unfold Measure.uniformOfFinset
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by
    simp [Finset.card_univ, Fintype.card_fin]
  have hm0 : m ≠ 0 := by omega
  have hne : ((Finset.univ : Finset (Fin m)).card : ℝ≥0∞)⁻¹ ≠ ∞ := by
    rw [hcard, ENNReal.inv_ne_top]
    simpa using hm0
  have hfin : ∀ a : Fin m, IsFiniteMeasure ((((Finset.univ : Finset (Fin m)).card : ℝ≥0∞)⁻¹) •
    Measure.dirac a) := fun a => Measure.smul_finite _ hne
  infer_instance
private lemma card_filter_lt (m g : ℕ) (hg : g ≤ m) :
    (Finset.univ.filter (fun c : Fin m => c.val < g)).card = g := by
  have h : (Finset.univ.filter (fun c : Fin m => c.val < g)).card = min m g :=
    Fin.card_filter_val_lt
  simpa [min_eq_right hg] using h
private lemma card_filter_not_lt (m g : ℕ) (hg : g ≤ m) :
    (Finset.univ.filter (fun c : Fin m => ¬ c.val < g)).card = m - g := by
  have h1 := card_filter_lt m g hg
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun c :
    Fin m => c.val < g)
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by
    simp [Finset.card_univ, Fintype.card_fin]
  omega
open scoped ENNReal in
private lemma perRead_true (m g : ℕ) (hm : 1 ≤ m) (hg : g ≤ m) (p : unitInterval) :
    (((Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).prod (bernoulliMeasure true false
      p)).map (fun x : Fin m × Bool => Bool.xor (decide (x.1.val < g)) x.2)).real {true} =
    (((m : ℝ) - g) * (p : ℝ) + g * (1 - (p : ℝ))) / m := by
  have hU : IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))) :=
    uniform_finite m hm
  have hmeas : Measurable (fun x : Fin m × Bool => Bool.xor (decide (x.1.val < g)) x.2) :=
    Measurable.of_discrete
  have hs : MeasurableSet ({true} : Set Bool) := MeasurableSet.of_discrete
  have hmap := map_measureReal_apply (μ := (Measure.uniformOfFinset (Finset.univ : Finset (Fin
    m))).prod (bernoulliMeasure true false p)) hmeas hs
  rw [hmap]
  have hpre : ((Finset.univ.filter (fun x : Fin m × Bool => Bool.xor (decide (x.1.val < g)) x.2 =
    true) : Finset (Fin m × Bool)) : Set (Fin m × Bool)) = (fun x : Fin m × Bool => Bool.xor (decide
    (x.1.val < g)) x.2) ⁻¹' {true} := by
    ext x
    simp
  rw [← hpre, ← sum_measureReal_singleton]
  have hterm : ∀ x : Fin m × Bool, ((Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).prod
    (bernoulliMeasure true false p)).real {x} = (m : ℝ)⁻¹ * (if x.2 then (p : ℝ) else 1 - (p : ℝ))
    := by
    intro x
    obtain ⟨c, e⟩ := x
    have hsing : ({(c, e)} : Set (Fin m × Bool)) = ({c} : Set (Fin m)) ×ˢ ({e} : Set Bool) :=
      Set.singleton_prod_singleton.symm
    rw [hsing, measureReal_prod_prod]
    have hU1 : (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).real {c} = (m : ℝ)⁻¹ := by
      have hmem : c ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ c
      have h1 : Measure.uniformOfFinset (Finset.univ : Finset (Fin m)) {c} = ((Finset.univ : Finset
        (Fin m)).card : ℝ≥0∞)⁻¹ :=
        Measure.uniformOfFinset_apply_singleton_of_mem hmem
      have hcard : (Finset.univ : Finset (Fin m)).card = m := by
        simp [Finset.card_univ, Fintype.card_fin]
      simp [Measure.real, h1, hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hB : (bernoulliMeasure true false p).real {e} = (if e then (p : ℝ) else 1 - (p : ℝ)) := by
      cases e <;> simp
    rw [hU1, hB]
  simp_rw [hterm, ← Finset.mul_sum]
  have hinner : ∀ c : Fin m, (∑ e ∈ (Finset.univ : Finset Bool), (if Bool.xor (decide (c.val < g)) e
    = true then (if e then (p : ℝ) else 1 - (p : ℝ)) else 0)) = (if c.val < g then 1 - (p : ℝ) else
    (p : ℝ)) := by
    intro c
    by_cases hc : c.val < g <;> simp [hc]
  have houter : (∑ c ∈ (Finset.univ : Finset (Fin m)), (if c.val < g then 1 - (p : ℝ) else (p : ℝ)))
    = (g : ℝ) * (1 - (p : ℝ)) + ((m : ℝ) - g) * (p : ℝ) := by
    have hsplit := Finset.sum_ite (s := (Finset.univ : Finset (Fin m))) (p := fun c : Fin m => c.val
      < g) (fun _ => (1 - (p : ℝ))) (fun _ => (p : ℝ))
    rw [hsplit]
    have h1 : (∑ c ∈ (Finset.univ : Finset (Fin m)) with c.val < g, (1 - (p : ℝ))) = (g : ℝ) * (1 -
      (p : ℝ)) := by
      have hcard := card_filter_lt m g hg
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have h2 : (∑ c ∈ (Finset.univ : Finset (Fin m)) with ¬c.val < g, (p : ℝ)) = ((m : ℝ) - g) * (p :
      ℝ) := by
      have hcard := card_filter_not_lt m g hg
      have hcast : ((m - g : ℕ) : ℝ) = (m : ℝ) - g := Nat.cast_sub hg
      rw [Finset.sum_const, hcard, nsmul_eq_mul, hcast]
    rw [h1, h2]
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin m × Bool => Bool.xor (decide (x.1.val < g)) x.2
    = true), (if x.2 then (p : ℝ) else 1 - (p : ℝ))) = (g : ℝ) * (1 - (p : ℝ)) + ((m : ℝ) - g) * (p
    : ℝ) := by
    rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    simp_rw [hinner]
    exact houter
  rw [hsum]
  ring
open scoped ENNReal in
private lemma perRead_false (m g : ℕ) (hm : 1 ≤ m) (hg : g ≤ m) (p : unitInterval) :
    (((Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).prod (bernoulliMeasure true false
      p)).map (fun x : Fin m × Bool => Bool.xor (decide (x.1.val < g)) x.2)).real {false} =
    (((m : ℝ) - g) * (1 - (p : ℝ)) + g * (p : ℝ)) / m := by
  have hU : IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))) :=
    uniform_finite m hm
  have hmeas : Measurable (fun x : Fin m × Bool => Bool.xor (decide (x.1.val < g)) x.2) :=
    Measurable.of_discrete
  have hs : MeasurableSet ({false} : Set Bool) := MeasurableSet.of_discrete
  have hmap := map_measureReal_apply (μ := (Measure.uniformOfFinset (Finset.univ : Finset (Fin
    m))).prod (bernoulliMeasure true false p)) hmeas hs
  rw [hmap]
  have hpre : ((Finset.univ.filter (fun x : Fin m × Bool => Bool.xor (decide (x.1.val < g)) x.2 =
    false) : Finset (Fin m × Bool)) : Set (Fin m × Bool)) = (fun x : Fin m × Bool => Bool.xor
    (decide (x.1.val < g)) x.2) ⁻¹' {false} := by
    ext x
    simp
  rw [← hpre, ← sum_measureReal_singleton]
  have hterm : ∀ x : Fin m × Bool, ((Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).prod
    (bernoulliMeasure true false p)).real {x} = (m : ℝ)⁻¹ * (if x.2 then (p : ℝ) else 1 - (p : ℝ))
    := by
    intro x
    obtain ⟨c, e⟩ := x
    have hsing : ({(c, e)} : Set (Fin m × Bool)) = ({c} : Set (Fin m)) ×ˢ ({e} : Set Bool) :=
      Set.singleton_prod_singleton.symm
    rw [hsing, measureReal_prod_prod]
    have hU1 : (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).real {c} = (m : ℝ)⁻¹ := by
      have hmem : c ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ c
      have h1 : Measure.uniformOfFinset (Finset.univ : Finset (Fin m)) {c} = ((Finset.univ : Finset
        (Fin m)).card : ℝ≥0∞)⁻¹ :=
        Measure.uniformOfFinset_apply_singleton_of_mem hmem
      have hcard : (Finset.univ : Finset (Fin m)).card = m := by
        simp [Finset.card_univ, Fintype.card_fin]
      simp [Measure.real, h1, hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hB : (bernoulliMeasure true false p).real {e} = (if e then (p : ℝ) else 1 - (p : ℝ)) := by
      cases e <;> simp
    rw [hU1, hB]
  simp_rw [hterm, ← Finset.mul_sum]
  have hinner : ∀ c : Fin m, (∑ e ∈ (Finset.univ : Finset Bool), (if Bool.xor (decide (c.val < g)) e
    = false then (if e then (p : ℝ) else 1 - (p : ℝ)) else 0)) = (if c.val < g then (p : ℝ) else 1 -
    (p : ℝ)) := by
    intro c
    by_cases hc : c.val < g <;> simp [hc]
  have houter : (∑ c ∈ (Finset.univ : Finset (Fin m)), (if c.val < g then (p : ℝ) else 1 - (p : ℝ)))
    = (g : ℝ) * (p : ℝ) + ((m : ℝ) - g) * (1 - (p : ℝ)) := by
    have hsplit := Finset.sum_ite (s := (Finset.univ : Finset (Fin m))) (p := fun c : Fin m => c.val
      < g) (fun _ => (p : ℝ)) (fun _ => (1 - (p : ℝ)))
    rw [hsplit]
    have h1 : (∑ c ∈ (Finset.univ : Finset (Fin m)) with c.val < g, (p : ℝ)) = (g : ℝ) * (p : ℝ) :=
      by
      have hcard := card_filter_lt m g hg
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have h2 : (∑ c ∈ (Finset.univ : Finset (Fin m)) with ¬c.val < g, (1 - (p : ℝ))) = ((m : ℝ) - g)
      * (1 - (p : ℝ)) := by
      have hcard := card_filter_not_lt m g hg
      have hcast : ((m - g : ℕ) : ℝ) = (m : ℝ) - g := Nat.cast_sub hg
      rw [Finset.sum_const, hcard, nsmul_eq_mul, hcast]
    rw [h1, h2]
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin m × Bool => Bool.xor (decide (x.1.val < g)) x.2
    = false), (if x.2 then (p : ℝ) else 1 - (p : ℝ))) = (g : ℝ) * (p : ℝ) + ((m : ℝ) - g) * (1 - (p
    : ℝ)) := by
    rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    simp_rw [hinner]
    exact houter
  rw [hsum]
  ring
private lemma perRead_ordered (m g k l : ℕ) (ε : Fin k → unitInterval) (hm : 1 ≤ m) (hg : g ≤ m) (j
  : Fin k) :
    (((Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).prod
      (bernoulliMeasure true false (ε j))).map
      (fun x : Fin m × Bool => Bool.xor (decide (x.1.val < g)) x.2)).real
      {orderedReads k l j} =
    ((if j.val < l then ((m : ℝ) - g) * ((ε j : ℝ)) + g * (1 - (ε j : ℝ)) else ((m : ℝ) - g) * (1 -
      (ε j : ℝ)) + g * (ε j : ℝ))) / m := by
  by_cases hj : j.val < l
  · have hord : orderedReads k l j = true := by simp [orderedReads, hj]
    rw [hord]
    have hif : (if j.val < l then ((m : ℝ) - g) * ((ε j : ℝ)) + g * (1 - (ε j : ℝ)) else ((m : ℝ) -
      g) * (1 - (ε j : ℝ)) + g * (ε j : ℝ)) = ((m : ℝ) - g) * ((ε j : ℝ)) + g * (1 - (ε j : ℝ)) :=
      by simp [hj]
    rw [hif]
    exact perRead_true m g hm hg (ε j)
  · have hord : orderedReads k l j = false := by simp [orderedReads, hj]
    rw [hord]
    have hif : (if j.val < l then ((m : ℝ) - g) * ((ε j : ℝ)) + g * (1 - (ε j : ℝ)) else ((m : ℝ) -
      g) * (1 - (ε j : ℝ)) + g * (ε j : ℝ)) = ((m : ℝ) - g) * (1 - (ε j : ℝ)) + g * (ε j : ℝ) := by
      simp [hj]
    rw [hif]
    exact perRead_false m g hm hg (ε j)
private lemma prod_alg (m g k l : ℕ) (ε : Fin k → unitInterval) :
    (∏ j : Fin k, ((if j.val < l then ((m : ℝ) - g) * ((ε j : ℝ)) + g * (1 - (ε j : ℝ)) else ((m :
      ℝ) - g) * (1 - (ε j : ℝ)) + g * (ε j : ℝ))) / m) =
    1 / (m : ℝ) ^ k * (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < l), (((m : ℝ) - g) * ((ε j
      : ℝ)) + g * (1 - (ε j : ℝ)))) * (∏ j ∈ Finset.univ.filter (fun j : Fin k => l ≤ j.val), (((m :
      ℝ) - g) * (1 - (ε j : ℝ)) + g * (ε j : ℝ))) := by
  have hdiv : (∏ j : Fin k, ((if j.val < l then ((m : ℝ) - g) * ((ε j : ℝ)) + g * (1 - (ε j : ℝ))
    else ((m : ℝ) - g) * (1 - (ε j : ℝ)) + g * (ε j : ℝ))) / m) =
      (∏ j : Fin k, (if j.val < l then ((m : ℝ) - g) * ((ε j : ℝ)) + g * (1 - (ε j : ℝ)) else ((m :
        ℝ) - g) * (1 - (ε j : ℝ)) + g * (ε j : ℝ))) / (∏ _ : Fin k, (m : ℝ)) := by
    rw [Finset.prod_div_distrib]
  have hconst : (∏ _ : Fin k, (m : ℝ)) = (m : ℝ) ^ k := by
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hdiv, hconst]
  have hfilter : Finset.univ.filter (fun j : Fin k => ¬ j.val < l) = Finset.univ.filter (fun j : Fin
    k => l ≤ j.val) := by
    simp [not_lt]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin k)) (fun j : Fin
    k => j.val < l) (fun j : Fin k => (if j.val < l then ((m : ℝ) - g) * ((ε j : ℝ)) + g * (1 - (ε j
    : ℝ)) else ((m : ℝ) - g) * (1 - (ε j : ℝ)) + g * (ε j : ℝ)))
  rw [← hsplit]
  have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < l), (if j.val < l then ((m : ℝ) - g)
    * ((ε j : ℝ)) + g * (1 - (ε j : ℝ)) else ((m : ℝ) - g) * (1 - (ε j : ℝ)) + g * (ε j : ℝ))) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < l), (((m : ℝ) - g) * ((ε j : ℝ)) + g * (1
        - (ε j : ℝ)))) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj2 : j.val < l := (Finset.mem_filter.mp hj).2
    simp [hj2]
  have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬j.val < l), (if j.val < l then ((m : ℝ) -
    g) * ((ε j : ℝ)) + g * (1 - (ε j : ℝ)) else ((m : ℝ) - g) * (1 - (ε j : ℝ)) + g * (ε j : ℝ))) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬j.val < l), (((m : ℝ) - g) * (1 - (ε j : ℝ)) + g
        * (ε j : ℝ))) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj2 : ¬j.val < l := (Finset.mem_filter.mp hj).2
    simp [hj2]
  rw [h1, h2, hfilter]
  ring
private lemma perSample (m g k l : ℕ) (ε : Fin k → unitInterval) (hm : 1 ≤ m) (hg : g ≤ m) :
    (readLaw m g k ε).real {orderedReads k l} = likelihoodFormula m g k l ε := by
  have hU : IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))) :=
    uniform_finite m hm
  have hf : ∀ j : Fin k, AEMeasurable (fun y : Fin m × Bool => Bool.xor (decide (y.1.val < g)) y.2)
    ((Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).prod (bernoulliMeasure true false (ε
    j))) := fun j => Measurable.of_discrete.aemeasurable
  have h_read_eq : readLaw m g k ε = Measure.pi (fun j : Fin k => (((Measure.uniformOfFinset
    (Finset.univ : Finset (Fin m))).prod (bernoulliMeasure true false (ε j))).map (fun y : Fin m ×
    Bool => Bool.xor (decide (y.1.val < g)) y.2))) := by
    unfold readLaw
    exact Measure.pi_map_pi hf
  rw [h_read_eq]
  have hpi : (Measure.pi (fun j : Fin k => (((Measure.uniformOfFinset (Finset.univ : Finset (Fin
    m))).prod (bernoulliMeasure true false (ε j))).map (fun y : Fin m × Bool => Bool.xor (decide
    (y.1.val < g)) y.2)))) {orderedReads k l} =
      ∏ j, (((Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).prod (bernoulliMeasure true
        false (ε j))).map (fun y : Fin m × Bool => Bool.xor (decide (y.1.val < g)) y.2))
        {orderedReads k l j} :=
    Measure.pi_singleton _ _
  have hreal : (Measure.pi (fun j : Fin k => (((Measure.uniformOfFinset (Finset.univ : Finset (Fin
    m))).prod (bernoulliMeasure true false (ε j))).map (fun y : Fin m × Bool => Bool.xor (decide
    (y.1.val < g)) y.2)))).real {orderedReads k l} =
      ∏ j, (((Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).prod (bernoulliMeasure true
        false (ε j))).map (fun y : Fin m × Bool => Bool.xor (decide (y.1.val < g)) y.2)).real
        {orderedReads k l j} := by
    simp [Measure.real, hpi, ENNReal.toReal_prod]
  rw [hreal]
  have hper : ∀ j : Fin k, (((Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).prod
    (bernoulliMeasure true false (ε j))).map (fun y : Fin m × Bool => Bool.xor (decide (y.1.val <
    g)) y.2)).real {orderedReads k l j} =
      ((if j.val < l then ((m : ℝ) - g) * ((ε j : ℝ)) + g * (1 - (ε j : ℝ)) else ((m : ℝ) - g) * (1
        - (ε j : ℝ)) + g * (ε j : ℝ))) / m :=
    fun j => perRead_ordered m g k l ε hm hg j
  simp_rw [hper]
  unfold likelihoodFormula
  exact prod_alg m g k l ε
private lemma readLaw_finite (m g k : ℕ) (ε : Fin k → unitInterval) (hm : 1 ≤ m) :
    IsFiniteMeasure (readLaw m g k ε) := by
  unfold readLaw
  have hU : IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))) :=
    uniform_finite m hm
  infer_instance
private lemma joint_eq (n : ℕ) (m g k l : Fin n → ℕ) (ε : (i : Fin n) → Fin (k i) → unitInterval)
  (hm : ∀ i, 1 ≤ m i) :
    (jointReadLaw n m g k ε).real {fun i => orderedReads (k i) (l i)} =
    ∏ i, (readLaw (m i) (g i) (k i) (ε i)).real {orderedReads (k i) (l i)} := by
  have hfin : ∀ i, IsFiniteMeasure (readLaw (m i) (g i) (k i) (ε i)) := fun i => readLaw_finite _ _
    _ _ (hm i)
  have hpi : (jointReadLaw n m g k ε) {fun i => orderedReads (k i) (l i)} =
      ∏ i, (readLaw (m i) (g i) (k i) (ε i)) {orderedReads (k i) (l i)} := by
    unfold jointReadLaw
    exact Measure.pi_singleton _ _
  simp [Measure.real, hpi, ENNReal.toReal_prod]
/-- For each sample with positive ploidy, valid reference dosage and ordered biallelic reads,
the conditional read-vector likelihood is `likelihoodFormula`: `m⁻ᵏ` times the product of
`(m-g)εⱼ + g(1-εⱼ)` for reference reads and `(m-g)(1-εⱼ) + gεⱼ` for alternative reads.
The joint likelihood of finitely many independent samples is the product of their likelihoods.
The `unitInterval` error rates allow both endpoints, read coverage may be zero, and no
`l i ≤ k i` bound is needed (`orderedReads (k i) (l i)` uses `j.val < l i`, so all `k i` reads
are reference whenever `k i ≤ l i`).
The product laws specify independent chromosome draws as well as independent errors,
with errors independent of the chromosome draws, conditional on the fixed genotypes.

Source: H. Li, "A statistical framework for SNP calling, mutation discovery, association
mapping and population genetical parameter estimation from sequencing data", Bioinformatics
27 (2011), 2987–2993, Section 2.2, Equation (2), and Section 2.1 (independence),
https://doi.org/10.1093/bioinformatics/btr509. -/
public theorem genotype_likelihood (n : ℕ) (m g k l : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval)
    (hm : ∀ i, 1 ≤ m i) (hg : ∀ i, g i ≤ m i) :
    (∀ i, (readLaw (m i) (g i) (k i) (ε i)).real {orderedReads (k i) (l i)} =
      likelihoodFormula (m i) (g i) (k i) (l i) (ε i)) ∧
    (jointReadLaw n m g k ε).real {fun i => orderedReads (k i) (l i)} =
      ∏ i, (readLaw (m i) (g i) (k i) (ε i)).real {orderedReads (k i) (l i)} := by
  constructor
  · intro i
    exact perSample (m i) (g i) (k i) (l i) (ε i) (hm i) (hg i)
  · exact joint_eq n m g k l ε hm

end WantedExt.Biology.GenotypeLikelihoodWanted
