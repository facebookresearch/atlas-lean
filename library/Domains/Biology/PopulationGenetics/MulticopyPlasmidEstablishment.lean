/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Data.Finset.Powerset
public import Domains.Biology.PopulationGenetics.MulticopyPlasmidGenerations

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Establishment under random plasmid segregation

`establishment_random_segregation` gives the daughter probabilities, the mutant branching
and cell-clock laws, the least extinction solution, and the one- and two-copy establishment
formulas of Santer and Uecker (Equation 1, Equations 4–5 and Appendix A).

## References

* M. Santer and H. Uecker, "Evolutionary Rescue and Drug Resistance on Multicopy Plasmids",
  Genetics 215 (2020), 847–868, https://doi.org/10.1534/genetics.119.303012.
-/

@[expose] public section

namespace WantedExt.Biology.MulticopyPlasmidEstablishmentWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

/-- For `i ≤ n` and `k ≤ n`, the marginal hypergeometric probability of count `k` for one
daughter. -/
noncomputable def segregationProb (n i k : ℕ) : ℝ :=
  ((2 * i).choose k : ℝ) * ((2 * n - 2 * i).choose (n - k) : ℝ) /
    ((2 * n).choose n : ℝ)

/-- One representative per unordered daughter pair: the smaller mutant count `k ≤ i`. -/
def pairRepresentatives (n i : ℕ) : Finset ℕ :=
  (Finset.range (i + 1)).filter fun k => 2 * i - k ≤ n

/-- The probability of the unordered daughter pair represented by `k ≤ i`. -/
noncomputable def pairProb (n i k : ℕ) : ℝ :=
  if k = i then segregationProb n i k else 2 * segregationProb n i k

/-- The waiting time and mutant offspring of one cell. Positive-rate lifetimes are
exponential and independent of the event outcome; a zero-rate cell has infinite lifetime. -/
noncomputable def cellEventLaw (n : ℕ) (birth death : ℕ → ℝ) (i : ℕ) :
    Measure (ℝ≥0∞ × Population) :=
  if birth i + death i = 0 then Measure.dirac (⊤, [i])
  else (Measure.map ENNReal.ofReal (expMeasure (birth i + death i))).prod
    (offspringLaw n birth death i)

/-- Eventual extinction from a type-`i` founder: the supremum of empty-generation probabilities. -/
noncomputable def extinctionProb (n : ℕ) (birth death : ℕ → ℝ) (i : ℕ) : ℝ :=
  (⨆ g : ℕ, generationLaw n birth death g [i] {[]}).toReal

/-- Extend a vector on types `0,…,n` by `1` outside that range. Only supported daughter
counts are used in the extinction equations. -/
def extendVector (n : ℕ) (q : Fin (n + 1) → ℝ) (i : ℕ) : ℝ :=
  if h : i ≤ n then q ⟨i, Nat.lt_succ_of_le h⟩ else 1

/-- The unit-cube solutions of the extinction equations, with one summand per unordered
pair and the extinct wild-type boundary value `q₀ = 1`. -/
def extinctionSolutions (n : ℕ) (birth death : ℕ → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {q | q 0 = 1 ∧ (∀ i, q i ∈ Icc 0 1) ∧
    ∀ i : Fin (n + 1), 0 < i.val →
      (birth i.val + death i.val) * q i = death i.val + birth i.val *
        ∑ k ∈ pairRepresentatives n i.val,
          pairProb n i.val k * extendVector n q k * extendVector n q (2 * i.val - k)}

private lemma card_filter_partition {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] {k m : ℕ} (hk : k ≤ m) :
    ((s.powersetCard m).filter fun t => (t.filter P).card = k).card =
      (s.filter P).card.choose k * (s.filter fun a => ¬P a).card.choose (m - k) := by
  classical
  rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  refine Finset.card_bij (fun t _ => (t.filter P, t.filter fun a => ¬P a)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨⟨hsub, hcard⟩, hleft⟩ := Finset.mem_filter.mp ht |>.imp_left
      Finset.mem_powersetCard.mp
    have hsum := Finset.card_filter_add_card_filter_not (s := t) P
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset_filter _ hsub, hleft⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset_filter _ hsub, by dsimp; omega⟩⟩
  · intro t _ u _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simpa only [Finset.filter_union_filter_not_eq] using congrArg₂ (· ∪ ·) h₁ h₂
  · rintro ⟨u, v⟩ huv
    obtain ⟨⟨hu, huc⟩, ⟨hv, hvc⟩⟩ :=
      (Finset.mem_product.mp huv).imp Finset.mem_powersetCard.mp Finset.mem_powersetCard.mp
    have hdis : Disjoint u v := Finset.disjoint_left.mpr fun a hau hav =>
      (Finset.mem_filter.mp (hv hav)).2 (Finset.mem_filter.mp (hu hau)).2
    have hleft : (u ∪ v).filter P = u := by
      ext a
      have hpu : a ∈ u → P a := fun ha => (Finset.mem_filter.mp (hu ha)).2
      have hpv : a ∈ v → ¬P a := fun ha => (Finset.mem_filter.mp (hv ha)).2
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    have hright : (u ∪ v).filter (fun a => ¬P a) = v := by
      ext a
      have hpu : a ∈ u → P a := fun ha => (Finset.mem_filter.mp (hu ha)).2
      have hpv : a ∈ v → ¬P a := fun ha => (Finset.mem_filter.mp (hv ha)).2
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    refine ⟨u ∪ v, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩,
      Prod.ext hleft hright⟩
    · exact Finset.union_subset (hu.trans (Finset.filter_subset _ _))
        (hv.trans (Finset.filter_subset _ _))
    · rw [Finset.card_union_of_disjoint hdis, huc, hvc]
      omega
    · rw [hleft, huc]

private lemma card_mutants {n i : ℕ} (hi : i ≤ n) :
    ((Finset.univ : Finset (Fin (2 * n))).filter fun a => a.val < 2 * i).card = 2 * i := by
  let e : Fin (2 * i) ↪ Fin (2 * n) := Fin.castLEEmb (by omega)
  have he : (Finset.univ : Finset (Fin (2 * n))).filter (fun a => a.val < 2 * i) =
      Finset.univ.map e := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro ha
      exact ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
    · rintro ⟨b, rfl⟩
      exact b.isLt
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma daughterTypes_sum {n i : ℕ} (hi : i ≤ n) (s : Finset (Fin (2 * n))) :
    (daughterTypes n i s).1 + (daughterTypes n i s).2 = 2 * i := by
  have he : (Finset.univ.filter fun a : Fin (2 * n) => a.val < 2 * i) \
      (s.filter fun a => a.val < 2 * i) =
      (Finset.univ \ s).filter fun a => a.val < 2 * i := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  unfold daughterTypes
  dsimp
  rw [← he, Nat.add_comm, Finset.card_sdiff_add_card_eq_card, card_mutants hi]
  exact Finset.filter_subset_filter _ (Finset.subset_univ _)

private lemma daughterTypes_bounds {n i : ℕ} {s : Finset (Fin (2 * n))} (hs : s.card = n) :
    (daughterTypes n i s).1 ≤ n ∧ (daughterTypes n i s).2 ≤ n := by
  have hc : (Finset.univ \ s).card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hs]
    omega
  exact ⟨(Finset.card_filter_le _ _).trans_eq hs, (Finset.card_filter_le _ _).trans_eq hc⟩

private lemma daughter_probability (n i : ℕ) : IsProbabilityMeasure (daughterLaw n i) := by
  classical
  have h : (Finset.univ.powersetCard n : Finset (Finset (Fin (2 * n)))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  refine ⟨?_⟩
  rw [daughterLaw, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by exact_mod_cast (Finset.card_pos.mpr h).ne')
    (ENNReal.natCast_ne_top _)

private lemma daughter_ae {n i : ℕ} (hi : i ≤ n) :
    ∀ᵐ p ∂daughterLaw n i, p.1 ≤ n ∧ p.2 ≤ n ∧ p.1 + p.2 = 2 * i := by
  classical
  rw [ae_iff, daughterLaw, Measure.map_apply (measurable_of_countable _)
    (MeasurableSet.of_discrete), Measure.uniformOfFinset_apply]
  have he : (Finset.univ.powersetCard n).filter
      (fun s => ¬((daughterTypes n i s).1 ≤ n ∧ (daughterTypes n i s).2 ≤ n ∧
        (daughterTypes n i s).1 + (daughterTypes n i s).2 = 2 * i)) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun s hs => ?_
    obtain ⟨hm, hbad⟩ := Finset.mem_filter.mp hs
    have hb := daughterTypes_bounds (i := i) (Finset.mem_powersetCard.mp hm).2
    exact hbad ⟨hb.1, hb.2, daughterTypes_sum hi s⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [he]
  simp

private lemma daughter_singleton {n i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    (daughterLaw n i {(k, 2 * i - k)}).toReal = segregationProb n i k := by
  classical
  rw [daughterLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.uniformOfFinset_apply]
  have he : (Finset.univ.powersetCard n).filter
      (fun s => s ∈ daughterTypes n i ⁻¹' {(k, 2 * i - k)}) =
      (Finset.univ.powersetCard n).filter fun s => (s.filter fun a => a.val < 2 * i).card = k := by
    ext s
    simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff]
    refine and_congr_right fun _ => ?_
    change daughterTypes n i s = _ ↔ (daughterTypes n i s).1 = k
    exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (by
      have := daughterTypes_sum hi s
      omega)⟩
  rw [he, card_filter_partition _ _ hk, card_mutants hi, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  have hw : ((Finset.univ : Finset (Fin (2 * n))).filter fun a => ¬a.val < 2 * i).card =
      2 * n - 2 * i := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * n)))) (fun a => a.val < 2 * i)
    rw [card_mutants hi, Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [hw, segregationProb, ENNReal.toReal_div]
  simp

private lemma mem_pairRepresentatives {n i k : ℕ} :
    k ∈ pairRepresentatives n i ↔ k ≤ i ∧ 2 * i - k ≤ n := by
  simp [pairRepresentatives]

private def daughterPair (i k : ℕ) : Set (ℕ × ℕ) :=
  {p | p = (k, 2 * i - k) ∨ p = (2 * i - k, k)}

private lemma daughter_pair {n i k : ℕ} (hi : i ≤ n) (hk : k ∈ pairRepresentatives n i) :
    (daughterLaw n i (daughterPair i k)).toReal = pairProb n i k := by
  have ⟨hki, hj⟩ := mem_pairRepresentatives.mp hk
  have hkn := hki.trans hi
  by_cases he : k = i
  · subst k
    have hs : 2 * i - i = i := by omega
    simpa [daughterPair, pairProb, hs] using daughter_singleton hi (k := i) hi
  · let j := 2 * i - k
    have hkj : k ≠ j := by dsimp [j]; omega
    have hjk : 2 * i - j = k := by dsimp [j]; omega
    have hsym : segregationProb n i j = segregationProb n i k := by
      unfold segregationProb
      rw [Nat.choose_symm_of_eq_add (a := j) (b := k) (by dsimp [j]; omega)]
      rw [Nat.choose_symm_of_eq_add (a := n - j) (b := n - k) (by dsimp [j] at *; omega)]
    have hd : Disjoint ({(k, j)} : Set (ℕ × ℕ)) {(j, k)} := by
      simp [hkj]
    have := daughter_probability n i
    change (daughterLaw n i ({(k, j)} ∪ {(j, k)})).toReal = pairProb n i k
    have hswap : (daughterLaw n i {(j, k)}).toReal = segregationProb n i j := by
      simpa only [hjk] using daughter_singleton hi (k := j) hj
    rw [measure_union hd (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      daughter_singleton hi hkn, hswap, hsym]
    simp only [pairProb, ite_eq_right he, two_mul]

private def Bounded (n : ℕ) (p : Population) : Prop := ∀ i ∈ p, i ≤ n

private def Mutants (n : ℕ) (p : Population) : Prop := ∀ i ∈ p, 0 < i ∧ i ≤ n

private def prune (p : Population) : Population := p.filter fun i => 0 < i

private lemma mutants_prune {n : ℕ} {p : Population} (hp : Bounded n p) :
    Mutants n (prune p) := by
  intro i hi
  have h := List.mem_filter.mp hi
  exact ⟨of_decide_eq_true h.2, hp i h.1⟩

private lemma prune_eq {n : ℕ} {p : Population} (h : Mutants n p) : prune p = p := by
  exact List.filter_eq_self.mpr fun i hi => decide_eq_true (h i hi).1

private lemma mutants_append {n : ℕ} {a b : Population} (ha : Mutants n a) (hb : Mutants n b) :
    Mutants n (a ++ b) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (ha i) (hb i)

private lemma all_ae_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [Countable α] {μ : Measure α} {f : α → β} : AEMeasurable f μ :=
  (measurable_of_countable f).aemeasurable

private lemma prob_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [Countable α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → β) : IsProbabilityMeasure (Measure.map f μ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable f).aemeasurable).mpr inferInstance

private lemma division_nonempty {n i : ℕ} (hi : i ≤ n) (hpos : 0 < i) :
    ∀ᵐ p ∂daughterLaw n i, prune [p.1, p.2] ≠ [] := by
  filter_upwards [daughter_ae hi] with p hp
  rcases p with ⟨a, b⟩
  change a ≤ n ∧ b ≤ n ∧ a + b = 2 * i at hp
  by_cases ha : 0 < a
  · simp [prune, ha]
  · have hb : 0 < b := by omega
    simp [prune, ha, hb]

private lemma offspring_probability {n i : ℕ} {b d : ℕ → ℝ} (hb : 0 ≤ b i) (hd : 0 ≤ d i) :
    IsProbabilityMeasure (offspringLaw n b d i) := by
  have := daughter_probability n i
  by_cases hi : i = 0
  · rw [offspringLaw, ite_eq_left hi]
    infer_instance
  by_cases hz : b i + d i = 0
  · rw [offspringLaw, ite_eq_right hi, ite_eq_left hz]
    infer_instance
  have hpos : 0 < b i + d i := lt_of_le_of_ne (add_nonneg hb hd) (Ne.symm hz)
  have := prob_map (daughterLaw n i) (fun p : ℕ × ℕ => prune [p.1, p.2])
  refine ⟨?_⟩
  rw [offspringLaw, ite_eq_right hi, ite_eq_right hz, add_apply, smul_apply, smul_apply]
  change ENNReal.ofReal (d i / (b i + d i)) * Measure.dirac ([] : Population) univ +
    ENNReal.ofReal (b i / (b i + d i)) *
      (Measure.map (fun p : ℕ × ℕ => prune [p.1, p.2]) (daughterLaw n i)) univ = 1
  rw [measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add
    (div_nonneg hd hpos.le) (div_nonneg hb hpos.le), ← add_div, add_comm (d i),
    div_self hz, ENNReal.ofReal_one]

private lemma offspring_ae {n i : ℕ} {b d : ℕ → ℝ} (hi : i ≤ n) :
    ∀ᵐ p ∂offspringLaw n b d i, Mutants n p := by
  have hm : Mutants n [] := by simp [Mutants]
  by_cases h0 : i = 0
  · rw [offspringLaw, ite_eq_left h0, ae_dirac_eq]
    exact hm
  by_cases hz : b i + d i = 0
  · rw [offspringLaw, ite_eq_right h0, ite_eq_left hz, ae_dirac_eq]
    simp [Mutants, hi, Nat.pos_of_ne_zero h0]
  rw [offspringLaw, ite_eq_right h0, ite_eq_right hz]
  refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
  · refine Filter.Eventually.filter_mono Measure.smul_absolutelyContinuous.ae_le ?_
    simpa only [ae_dirac_eq, Filter.eventually_pure] using hm
  · refine Filter.Eventually.filter_mono Measure.smul_absolutelyContinuous.ae_le ?_
    change ∀ᵐ p ∂Measure.map (fun p : ℕ × ℕ => prune [p.1, p.2]) (daughterLaw n i),
      Mutants n p
    rw [ae_map_iff all_ae_measurable (MeasurableSet.of_discrete)]
    filter_upwards [daughter_ae hi] with p hp
    exact mutants_prune (by simp [Bounded, hp.1, hp.2.1])

private lemma offspring_empty {n i : ℕ} {b d : ℕ → ℝ} (hi : i ≤ n)
    (hpos : 0 < i) (hz : b i + d i ≠ 0) :
    offspringLaw n b d i {[]} = ENNReal.ofReal (d i / (b i + d i)) := by
  have hzero : (Measure.map (fun p : ℕ × ℕ => prune [p.1, p.2]) (daughterLaw n i))
      {[]} = 0 := by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    simpa only [Set.preimage_singleton, not_ne_iff] using ae_iff.mp (division_nonempty hi hpos)
  rw [offspringLaw, ite_eq_right hpos.ne', ite_eq_right hz, add_apply, smul_apply,
    smul_apply]
  change ENNReal.ofReal (d i / (b i + d i)) * Measure.dirac ([] : Population) {[]} +
    ENNReal.ofReal (b i / (b i + d i)) *
      (Measure.map (fun p : ℕ × ℕ => prune [p.1, p.2]) (daughterLaw n i)) {[]} = _
  simp [hzero]

private lemma event_law {n i : ℕ} {b d : ℕ → ℝ} (hi : i ≤ n) (hpos : 0 < i)
    (hb : 0 ≤ b i) (hd : 0 ≤ d i) :
    IsProbabilityMeasure (cellEventLaw n b d i) ∧
      (∀ t : ℝ, 0 ≤ t →
        cellEventLaw n b d i (Ioi (ENNReal.ofReal t) ×ˢ univ) =
          ENNReal.ofReal (Real.exp (-(b i + d i) * t))) ∧
      (b i + d i) * (cellEventLaw n b d i (univ ×ˢ {[]})).toReal = d i ∧
      (b i + d i) *
        (cellEventLaw n b d i (univ ×ˢ {cells | cells ≠ []})).toReal = b i := by
  by_cases hz : b i + d i = 0
  · rw [cellEventLaw, ite_eq_left hz, hz]
    refine ⟨inferInstance, fun t _ => ?_, by linarith, by linarith⟩
    simp [Measure.dirac_apply' _ (measurableSet_Ioi.prod MeasurableSet.univ)]
  have hr : 0 < b i + d i := lt_of_le_of_ne (add_nonneg hb hd) (Ne.symm hz)
  have := isProbabilityMeasure_expMeasure hr
  have hm : Measurable ENNReal.ofReal := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff
    (μ := expMeasure (b i + d i)) hm.aemeasurable).mpr inferInstance
  have := offspring_probability (n := n) hb hd
  rw [cellEventLaw, ite_eq_right hz]
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro t ht
    rw [Measure.prod_prod, measure_univ, mul_one, Measure.map_apply hm measurableSet_Ioi]
    have he : ENNReal.ofReal ⁻¹' Ioi (ENNReal.ofReal t) = Ioi t := by
      ext x
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht
    rw [he, ← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
      ← ofReal_cdf, cdf_expMeasure_eq hr]
    simp only [ite_eq_left ht]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
    · rw [sub_sub_cancel, neg_mul]
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  · rw [Measure.prod_prod, measure_univ, one_mul, offspring_empty hi hpos hz,
      ENNReal.toReal_ofReal (div_nonneg hd hr.le)]
    field_simp
  · change _ * (((Measure.map ENNReal.ofReal (expMeasure (b i + d i))).prod
      (offspringLaw n b d i)) (univ ×ˢ ({[]} : Set Population)ᶜ)).toReal = _
    rw [Measure.prod_prod, measure_univ, one_mul, measure_compl (measurableSet_singleton _)
      (measure_ne_top _ _), measure_univ, ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,
      ENNReal.toReal_one, offspring_empty hi hpos hz, ENNReal.toReal_ofReal (div_nonneg hd hr.le)]
    field_simp
    ring

private noncomputable def appendLaw (μ ν : Measure Population) : Measure Population :=
  μ.bind fun a => ν.map fun b => a ++ b

private lemma appendLaw_eq_prod (μ ν : Measure Population) [SFinite ν] :
    appendLaw μ ν = Measure.map (fun p : Population × Population => p.1 ++ p.2)
      (μ.prod ν) := by
  rw [Measure.prod_eq_of_sfinite, Measure.map_bind all_ae_measurable all_ae_measurable]
  unfold appendLaw
  congr 1
  funext a
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

private lemma appendLaw_assoc (μ ν ξ : Measure Population) :
    appendLaw (appendLaw μ ν) ξ = appendLaw μ (appendLaw ν ξ) := by
  simp only [appendLaw, Measure.bind_bind all_ae_measurable all_ae_measurable,
    Measure.bind_map all_ae_measurable all_ae_measurable,
    Measure.map_bind all_ae_measurable all_ae_measurable,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Function.comp_def, List.append_assoc]

private lemma appendLaw_dirac_left (ν : Measure Population) :
    appendLaw (Measure.dirac []) ν = ν := by
  rw [appendLaw, Measure.dirac_bind (measurable_of_countable _)]
  simp

private lemma appendLaw_dirac_right (μ : Measure Population) :
    appendLaw μ (Measure.dirac []) = μ := by
  simp only [appendLaw, Measure.map_dirac' (measurable_of_countable _), List.append_nil,
    Measure.bind_dirac]

private lemma appendLaw_dirac (a b : Population) :
    appendLaw (Measure.dirac a) (Measure.dirac b) = Measure.dirac (a ++ b) := by
  rw [appendLaw, Measure.dirac_bind (measurable_of_countable _),
    Measure.map_dirac' (measurable_of_countable _)]

private lemma bind_ae {μ : Measure Population} {K : Population → Measure Population}
    {P : Population → Prop} (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂K a, P b) :
    ∀ᵐ b ∂μ.bind K, P b := by
  rw [ae_iff, Measure.bind_apply MeasurableSet.of_discrete all_ae_measurable]
  calc
    _ = ∫⁻ _ : Population, (0 : ℝ≥0∞) ∂μ :=
      lintegral_congr_ae (h.mono fun _ ha => ae_iff.mp ha)
    _ = 0 := lintegral_zero

private lemma bind_appendLaw {μ ν : Measure Population} [SFinite ν]
    {K : Population → Measure Population}
    (hK : ∀ a b, K (a ++ b) = appendLaw (K a) (K b))
    (hfin : ∀ᵐ a ∂μ, SFinite (K a)) :
    (appendLaw μ ν).bind K = appendLaw (μ.bind K) (ν.bind K) := by
  simp only [appendLaw, Measure.bind_bind all_ae_measurable all_ae_measurable,
    Measure.bind_map all_ae_measurable all_ae_measurable,
    Measure.map_bind all_ae_measurable all_ae_measurable, hK]
  apply Measure.bind_congr_right
  filter_upwards [hfin] with a ha
  exact Measure.bind_comm (measurable_of_countable _)

private lemma appendLaw_probability {μ ν : Measure Population}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsProbabilityMeasure (appendLaw μ ν) := by
  rw [appendLaw_eq_prod]
  exact prob_map _ _

private lemma appendLaw_ae {n : ℕ} {μ ν : Measure Population}
    (hμ : ∀ᵐ p ∂μ, Mutants n p) (hν : ∀ᵐ p ∂ν, Mutants n p) :
    ∀ᵐ p ∂appendLaw μ ν, Mutants n p := by
  apply bind_ae
  filter_upwards [hμ] with a ha
  rw [ae_map_iff all_ae_measurable MeasurableSet.of_discrete]
  exact hν.mono fun _ hb => mutants_append ha hb

private lemma next_cons (n : ℕ) (b d : ℕ → ℝ) (i : ℕ) (p : Population) :
    nextGenerationLaw n b d (i :: p) = appendLaw (offspringLaw n b d i)
      (nextGenerationLaw n b d p) := rfl

private lemma next_append (n : ℕ) (b d : ℕ → ℝ) (a c : Population) :
    nextGenerationLaw n b d (a ++ c) =
      appendLaw (nextGenerationLaw n b d a) (nextGenerationLaw n b d c) := by
  induction a with
  | nil => exact (appendLaw_dirac_left _).symm
  | cons i a ih => rw [List.cons_append, next_cons, ih, next_cons, appendLaw_assoc]

private lemma next_single (n : ℕ) (b d : ℕ → ℝ) (i : ℕ) :
    nextGenerationLaw n b d [i] = offspringLaw n b d i :=
  appendLaw_dirac_right _

variable {n : ℕ} {b d : ℕ → ℝ}

private lemma next_ok (hb : ∀ i ≤ n, 0 ≤ b i) (hd : ∀ i ≤ n, 0 ≤ d i)
    (p : Population) (hp : Bounded n p) :
    IsProbabilityMeasure (nextGenerationLaw n b d p) ∧
      ∀ᵐ a ∂nextGenerationLaw n b d p, Mutants n a := by
  induction p with
  | nil =>
    change IsProbabilityMeasure (Measure.dirac ([] : Population)) ∧
      ∀ᵐ a ∂Measure.dirac ([] : Population), Mutants n a
    exact ⟨inferInstance, (by simp [ae_dirac_eq, Mutants])⟩
  | cons i p ih =>
    have hi := hp i List.mem_cons_self
    obtain ⟨hprob, hae⟩ := ih fun j hj => hp j (List.mem_cons_of_mem i hj)
    have := offspring_probability (n := n) (hb i hi) (hd i hi)
    rw [next_cons]
    exact ⟨appendLaw_probability, appendLaw_ae (offspring_ae hi) hae⟩

private lemma generation_zero (p : Population) :
    generationLaw n b d 0 p = Measure.dirac (prune p) := rfl

private lemma generation_succ (g : ℕ) (p : Population) :
    generationLaw n b d (g + 1) p = (generationLaw n b d g p).bind (nextGenerationLaw n b d) :=
  rfl

private lemma generation_ok (hb : ∀ i ≤ n, 0 ≤ b i) (hd : ∀ i ≤ n, 0 ≤ d i)
    (g : ℕ) (p : Population) (hp : Bounded n p) :
    IsProbabilityMeasure (generationLaw n b d g p) ∧
      ∀ᵐ a ∂generationLaw n b d g p, Mutants n a := by
  induction g with
  | zero =>
    rw [generation_zero]
    exact ⟨inferInstance, by
      simpa only [ae_dirac_eq, Filter.eventually_pure] using mutants_prune hp⟩
  | succ g ih =>
    obtain ⟨hprob, hae⟩ := ih
    rw [generation_succ]
    have h := hae.mono fun a ha => next_ok hb hd a fun i hi => (ha i hi).2
    exact ⟨isProbabilityMeasure_bind all_ae_measurable (h.mono fun _ ha => ha.1),
      bind_ae (h.mono fun _ ha => ha.2)⟩

private lemma generation_append (hb : ∀ i ≤ n, 0 ≤ b i) (hd : ∀ i ≤ n, 0 ≤ d i)
    (g : ℕ) (a c : Population) (ha : Bounded n a) (hc : Bounded n c) :
    generationLaw n b d g (a ++ c) =
      appendLaw (generationLaw n b d g a) (generationLaw n b d g c) := by
  induction g with
  | zero => simp only [generation_zero, appendLaw_dirac, prune, List.filter_append]
  | succ g ih =>
    have h := (generation_ok hb hd g a ha).2
    have := (generation_ok hb hd g c hc).1
    rw [generation_succ, ih, bind_appendLaw (next_append n b d) (h.mono fun p hp => by
      have := (next_ok hb hd p fun i hi => (hp i hi).2).1
      infer_instance)]
    rfl

private lemma generation_nil (g : ℕ) :
    generationLaw n b d g [] = Measure.dirac [] := by
  induction g with
  | zero => rfl
  | succ g ih => rw [generation_succ, ih, Measure.dirac_bind (measurable_of_countable _)]
                 rfl

private lemma generation_prune (g : ℕ) (p : Population) (hp : Bounded n p) :
    generationLaw n b d g (prune p) = generationLaw n b d g p := by
  induction g with
  | zero => rw [generation_zero, generation_zero, prune_eq (mutants_prune hp)]
  | succ g ih => rw [generation_succ, generation_succ, ih]

private lemma generation_first (hb : ∀ i ≤ n, 0 ≤ b i) (hd : ∀ i ≤ n, 0 ≤ d i)
    (g : ℕ) (p : Population) (hp : Bounded n p) :
    generationLaw n b d (g + 1) p =
      (nextGenerationLaw n b d (prune p)).bind (generationLaw n b d g) := by
  induction g with
  | zero =>
    rw [generation_succ, generation_zero, Measure.dirac_bind (measurable_of_countable _)]
    calc
      _ = (nextGenerationLaw n b d (prune p)).bind Measure.dirac := Measure.bind_dirac.symm
      _ = _ := by
        apply Measure.bind_congr_right
        have h := (next_ok hb hd (prune p) fun i hi => (mutants_prune hp i hi).2).2
        filter_upwards [h] with a ha
        rw [generation_zero, prune_eq ha]
  | succ g ih =>
    rw [generation_succ, ih, Measure.bind_bind all_ae_measurable all_ae_measurable]
    rfl

private lemma generation_first_single (hb : ∀ i ≤ n, 0 ≤ b i) (hd : ∀ i ≤ n, 0 ≤ d i)
    (g i : ℕ) (hi : i ≤ n) (hpos : 0 < i) :
    generationLaw n b d (g + 1) [i] = (offspringLaw n b d i).bind (generationLaw n b d g) := by
  rw [generation_first hb hd g [i] (by simp [Bounded, hi])]
  have h : prune [i] = [i] := by simp [prune, hpos]
  rw [h, next_single]

private lemma pairIndex_spec {n i : ℕ} {p : ℕ × ℕ}
    (hp : p.1 ≤ n ∧ p.2 ≤ n ∧ p.1 + p.2 = 2 * i) :
    min p.1 p.2 ∈ pairRepresentatives n i ∧ p ∈ daughterPair i (min p.1 p.2) := by
  rcases p with ⟨a, c⟩
  change a ≤ n ∧ c ≤ n ∧ a + c = 2 * i at hp
  by_cases h : a ≤ c
  · simp only [min_eq_left h, mem_pairRepresentatives, daughterPair,
      Set.mem_ofPred_eq, Prod.mk.injEq, true_and]
    exact ⟨⟨by omega, by omega⟩, Or.inl (by omega)⟩
  · simp only [min_eq_right (by omega : c ≤ a), mem_pairRepresentatives,
      daughterPair, Set.mem_ofPred_eq, Prod.mk.injEq, and_true]
    exact ⟨⟨by omega, by omega⟩, Or.inr (by omega)⟩

private lemma pairIndex_of_mem {n i k : ℕ} {p : ℕ × ℕ}
    (hk : k ∈ pairRepresentatives n i) (hp : p ∈ daughterPair i k) :
    min p.1 p.2 = k := by
  have h := (mem_pairRepresentatives.mp hk).1
  rcases hp with rfl | rfl
  · exact min_eq_left (by omega)
  · exact min_eq_right (by omega)

private lemma daughter_integral {i : ℕ} (hi : i ≤ n) (f : ℕ → ℝ≥0∞) :
    (∫⁻ p, f p.1 * f p.2 ∂daughterLaw n i) =
      ∑ k ∈ pairRepresentatives n i, (daughterLaw n i (daughterPair i k)) *
        f k * f (2 * i - k) := by
  let m (p : ℕ × ℕ) := min p.1 p.2
  let ν := Measure.map m (daughterLaw n i)
  let F (k : ℕ) := f k * f (2 * i - k)
  have hae : ∀ᵐ p ∂daughterLaw n i, m p ∈ pairRepresentatives n i :=
    (daughter_ae hi).mono fun _ hp => (pairIndex_spec hp).1
  have hmass (k : ℕ) (hk : k ∈ pairRepresentatives n i) :
      ν {k} = daughterLaw n i (daughterPair i k) := by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    apply measure_congr
    filter_upwards [daughter_ae hi] with p hp
    change (m p = k) ↔ p ∈ daughterPair i k
    exact ⟨fun h => h ▸ (pairIndex_spec hp).2, fun h => pairIndex_of_mem hk h⟩
  calc
    _ = ∫⁻ p, F (m p) ∂daughterLaw n i := by
      apply lintegral_congr_ae
      filter_upwards [daughter_ae hi] with p hp
      have he := (pairIndex_spec hp).2
      rcases he with he | he
      · conv_lhs => rw [he]
      · conv_lhs => rw [he]
        exact mul_comm _ _
    _ = ∫⁻ k, F k ∂ν := (lintegral_map (measurable_of_countable _) (measurable_of_countable _)).symm
    _ = ∑ k ∈ pairRepresentatives n i, F k * ν {k} := by
      rw [lintegral_countable', tsum_eq_sum]
      intro k hk
      have hz : ν {k} = 0 := by
        rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
          measure_eq_zero_iff_ae_notMem]
        exact hae.mono fun p hp h => hk ((Set.mem_singleton_iff.mp h) ▸ hp)
      rw [hz, mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hmass k hk]
      simp only [F, mul_comm (f k * _), mul_assoc]

private noncomputable def emptyAt (n : ℕ) (b d : ℕ → ℝ) (g i : ℕ) : ℝ :=
  (generationLaw n b d g [i] {[]}).toReal

variable (hb : ∀ i ≤ n, 0 ≤ b i) (hd : ∀ i ≤ n, 0 ≤ d i)
include hb hd

private lemma gen_single_prob (g i : ℕ) (hi : i ≤ n) :
    IsProbabilityMeasure (generationLaw n b d g [i]) :=
  (generation_ok hb hd g [i] (by simp [Bounded, hi])).1

private lemma emptyAt_bounds (g i : ℕ) (hi : i ≤ n) : emptyAt n b d g i ∈ Icc 0 1 := by
  have := gen_single_prob hb hd g i hi
  exact ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩

omit hb hd in
private lemma emptyAt_initial {i : ℕ} (hi : 0 < i) : emptyAt n b d 0 i = 0 := by
  have h : prune [i] = [i] := by simp [prune, hi]
  rw [emptyAt, generation_zero, h]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma empty_pair (g a c : ℕ) (ha : a ≤ n) (hc : c ≤ n) :
    generationLaw n b d g (prune [a, c]) {[]} =
      generationLaw n b d g [a] {[]} * generationLaw n b d g [c] {[]} := by
  rw [generation_prune g _ (by simp [Bounded, ha, hc])]
  change generationLaw n b d g ([a] ++ [c]) {[]} = _
  have := gen_single_prob hb hd g c hc
  rw [generation_append hb hd g [a] [c] (by simp [Bounded, ha]) (by simp [Bounded, hc]),
    appendLaw_eq_prod, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : (fun p : Population × Population => p.1 ++ p.2) ⁻¹' {[]} =
      ({[]} : Set Population) ×ˢ ({[]} : Set Population) := by
    ext p
    rcases p with ⟨p, q⟩
    simp [List.append_eq_nil_iff]
  rw [he, Measure.prod_prod]

private lemma emptyAt_step {i : ℕ} (hi : i ≤ n) (hpos : 0 < i) (g : ℕ) :
    (b i + d i) * emptyAt n b d (g + 1) i =
      d i + b i * ∑ k ∈ pairRepresentatives n i,
        pairProb n i k * emptyAt n b d g k * emptyAt n b d g (2 * i - k) := by
  by_cases hz : b i + d i = 0
  · have hB := hb i hi
    have hD := hd i hi
    rw [hz, show b i = 0 by linarith, show d i = 0 by linarith]
    simp
  have hr : 0 < b i + d i := lt_of_le_of_ne (add_nonneg (hb i hi) (hd i hi)) (Ne.symm hz)
  have hB := div_nonneg (hb i hi) hr.le
  have hD := div_nonneg (hd i hi) hr.le
  let f (k : ℕ) := generationLaw n b d g [k] {[]}
  have hcalc :
      (∫⁻ p, generationLaw n b d g p {[]} ∂offspringLaw n b d i) =
        ENNReal.ofReal (d i / (b i + d i)) + ENNReal.ofReal (b i / (b i + d i)) *
          ∑ k ∈ pairRepresentatives n i, daughterLaw n i (daughterPair i k) *
            f k * f (2 * i - k) := by
    rw [offspringLaw, ite_eq_right hpos.ne', ite_eq_right hz, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, generation_nil]
    simp only [Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul, mul_one]
    congr 2
    rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _),
      ← daughter_integral hi f]
    apply lintegral_congr_ae
    filter_upwards [daughter_ae hi] with p hp
    exact empty_pair hb hd g p.1 p.2 hp.1 hp.2.1
  rw [emptyAt, generation_first_single hb hd g i hi hpos,
    Measure.bind_apply (measurableSet_singleton _) all_ae_measurable, hcalc]
  have hterm (k : ℕ) (hk : k ∈ pairRepresentatives n i) :
      daughterLaw n i (daughterPair i k) * f k * f (2 * i - k) ≠ ∞ := by
    have h := mem_pairRepresentatives.mp hk
    have := daughter_probability n i
    have := gen_single_prob hb hd g k (h.1.trans hi)
    have := gen_single_prob hb hd g (2 * i - k) h.2
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (measure_ne_top _ _)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr hterm)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal hD,
    ENNReal.toReal_sum hterm]
  simp only [ENNReal.toReal_mul]
  have he : ∑ k ∈ pairRepresentatives n i, (daughterLaw n i (daughterPair i k)).toReal *
      (f k).toReal * (f (2 * i - k)).toReal =
      ∑ k ∈ pairRepresentatives n i, pairProb n i k * emptyAt n b d g k *
        emptyAt n b d g (2 * i - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [daughter_pair hi hk]
    rfl
  rw [he]
  field_simp

private lemma emptyAt_stalled {i : ℕ} (hi : i ≤ n) (hpos : 0 < i)
    (hz : b i + d i = 0) (g : ℕ) : emptyAt n b d (g + 1) i = emptyAt n b d g i := by
  simp only [emptyAt, generation_first_single hb hd g i hi hpos, offspringLaw,
    ite_eq_right hpos.ne', ite_eq_left hz, Measure.dirac_bind (measurable_of_countable _)]

omit hb hd in
private lemma empty_mass_mono (i : ℕ) : Monotone fun g => generationLaw n b d g [i] {[]} := by
  apply monotone_nat_of_le_succ
  intro g
  rw [generation_succ, Measure.bind_apply (measurableSet_singleton _) all_ae_measurable,
    ← lintegral_indicator_fun_one (measurableSet_singleton ([] : Population))]
  apply lintegral_mono
  intro p
  by_cases hp : p = []
  · subst p
    simp [nextGenerationLaw]
  · simp [Set.indicator_of_notMem, hp]

private lemma tendsto_emptyAt {i : ℕ} (hi : i ≤ n) :
    Tendsto (fun g => emptyAt n b d g i) atTop (𝓝 (extinctionProb n b d i)) := by
  have hfin (g : ℕ) : generationLaw n b d g [i] {[]} ≠ ∞ := by
    have := gen_single_prob hb hd g i hi
    exact measure_ne_top _ _
  rw [extinctionProb, ENNReal.toReal_iSup hfin]
  apply tendsto_atTop_ciSup
  · intro a c h
    exact ENNReal.toReal_mono (hfin c) (empty_mass_mono i h)
  · exact ⟨1, by rintro _ ⟨g, rfl⟩; exact (emptyAt_bounds hb hd g i hi).2⟩

private lemma extinction_bounds {i : ℕ} (hi : i ≤ n) :
    extinctionProb n b d i ∈ Icc 0 1 :=
  ⟨ENNReal.toReal_nonneg, le_of_tendsto' (tendsto_emptyAt hb hd hi)
    fun g => (emptyAt_bounds hb hd g i hi).2⟩

omit hb hd in
private lemma extinction_zero_type : extinctionProb n b d 0 = 1 := by
  have h (g : ℕ) : generationLaw n b d g [0] = Measure.dirac [] := by
    have hp : Bounded n [0] := by simp [Bounded]
    rw [← generation_prune g [0] hp]
    exact generation_nil g
  simp [extinctionProb, h]

private lemma extinction_step {i : ℕ} (hi : i ≤ n) (hpos : 0 < i) :
    (b i + d i) * extinctionProb n b d i =
      d i + b i * ∑ k ∈ pairRepresentatives n i,
        pairProb n i k * extinctionProb n b d k * extinctionProb n b d (2 * i - k) := by
  have hl := ((tendsto_emptyAt hb hd hi).comp (tendsto_add_atTop_nat 1)).const_mul (b i + d i)
  have hr := ((tendsto_finsetSum (pairRepresentatives n i) (fun k hk =>
    (((tendsto_emptyAt hb hd ((mem_pairRepresentatives.mp hk).1.trans hi)).const_mul
      (pairProb n i k)).mul (tendsto_emptyAt hb hd (mem_pairRepresentatives.mp hk).2)))).const_mul
      (b i)).const_add (d i)
  exact tendsto_nhds_unique hl (hr.congr fun g => (emptyAt_step hb hd hi hpos g).symm)

omit hb hd in
private lemma extend_at {q : Fin (n + 1) → ℝ} {i : ℕ} (hi : i ≤ n) :
    extendVector n q i = q ⟨i, Nat.lt_succ_of_le hi⟩ := by
  simp only [extendVector, dite_eq_left hi]

omit hb hd in
private lemma pairProb_nonneg (n i k : ℕ) : 0 ≤ pairProb n i k := by
  unfold pairProb segregationProb
  split <;> positivity

private lemma extinction_least :
    IsLeast (extinctionSolutions n b d) (fun i : Fin (n + 1) => extinctionProb n b d i.val) := by
  refine ⟨⟨extinction_zero_type, fun i => extinction_bounds hb hd (Nat.le_of_lt_succ i.isLt),
    ?_⟩, ?_⟩
  · intro i hip
    have hi := Nat.le_of_lt_succ i.isLt
    rw [extinction_step hb hd hi hip]
    congr 2
    apply Finset.sum_congr rfl
    intro k hk
    have h := mem_pairRepresentatives.mp hk
    rw [extend_at (h.1.trans hi), extend_at h.2]
  · intro q hq i
    obtain ⟨hq0, hq01, hqe⟩ := hq
    have hbound (g : ℕ) (j : Fin (n + 1)) : emptyAt n b d g j.val ≤ q j := by
      induction g generalizing j with
      | zero =>
        by_cases hj : j.val = 0
        · have he : j = 0 := Fin.ext hj
          rw [he, hq0]
          exact (emptyAt_bounds hb hd 0 0 (Nat.zero_le n)).2
        · rw [emptyAt_initial (Nat.pos_of_ne_zero hj)]
          exact (hq01 j).1
      | succ g ih =>
        have hj := Nat.le_of_lt_succ j.isLt
        by_cases h0 : j.val = 0
        · have he : j = 0 := Fin.ext h0
          rw [he, hq0]
          exact (emptyAt_bounds hb hd (g + 1) 0 (Nat.zero_le n)).2
        have hp := Nat.pos_of_ne_zero h0
        by_cases hz : b j.val + d j.val = 0
        · rw [emptyAt_stalled hb hd hj hp hz]
          exact ih j
        have hr : 0 < b j.val + d j.val :=
          lt_of_le_of_ne (add_nonneg (hb _ hj) (hd _ hj)) (Ne.symm hz)
        apply le_of_mul_le_mul_left _ hr
        rw [emptyAt_step hb hd hj hp, hqe j hp]
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (hb _ hj)
        apply Finset.sum_le_sum
        intro k hk
        have ⟨h₁, h₂⟩ := mem_pairRepresentatives.mp hk
        rw [extend_at (h₁.trans hj), extend_at h₂]
        have hP := pairProb_nonneg n j.val k
        refine mul_le_mul (mul_le_mul_of_nonneg_left (ih ⟨k, Nat.lt_succ_of_le (h₁.trans hj)⟩)
          hP) (ih ⟨2 * j.val - k, Nat.lt_succ_of_le h₂⟩) (emptyAt_bounds hb hd g _ h₂).1
          (mul_nonneg hP (hq01 _).1)
    exact le_of_tendsto' (tendsto_emptyAt hb hd (Nat.le_of_lt_succ i.isLt)) fun g => hbound g i

private lemma establishment_eq (hn : 1 ≤ n) :
    establishmentProb n b d = 1 - extinctionProb n b d 1 := by
  have h (g : ℕ) : generationLaw n b d g [1] {cells | cells ≠ []} =
      1 - generationLaw n b d g [1] {[]} := by
    have := gen_single_prob hb hd g 1 hn
    exact (measure_compl (measurableSet_singleton ([] : Population)) (measure_ne_top _ _)).trans
      (by rw [measure_univ])
  unfold establishmentProb extinctionProb
  simp only [h]
  rw [← ENNReal.sub_iSup ENNReal.one_ne_top, ENNReal.toReal_sub_of_le, ENNReal.toReal_one]
  · exact iSup_le fun g => by
      have := gen_single_prob hb hd g 1 hn
      exact prob_le_one
  · exact ENNReal.one_ne_top

omit hb hd in
private lemma homozygous_pairs : pairRepresentatives n n = {n} := by
  ext k
  rw [mem_pairRepresentatives, Finset.mem_singleton]
  omega

omit hb hd in
private lemma homozygous_pairProb : pairProb n n n = 1 := by
  have h : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  simpa [pairProb, segregationProb] using
    (div_self (show ((2 * n).choose n : ℝ) ≠ 0 by exact_mod_cast h.ne') :
      ((2 * n).choose n : ℝ) / ((2 * n).choose n : ℝ) = 1)

private lemma homozygous_extinction (hn : 0 < n) (hcrit : d n < b n) :
    extinctionProb n b d n = d n / b n := by
  have hB : 0 < b n := (hd n le_rfl).trans_lt hcrit
  let r := d n / b n
  have hr0 : 0 ≤ r := div_nonneg (hd n le_rfl) hB.le
  have hr1 : r < 1 := (div_lt_one hB).mpr hcrit
  have hr : b n * r = d n := by
    dsimp [r]
    field_simp
  have hfixed : (b n + d n) * r = d n + b n * (r * r) := by
    linear_combination (1 - r) * hr
  have hbound (g : ℕ) : emptyAt n b d g n ≤ r := by
    induction g with
    | zero => rw [emptyAt_initial hn]; exact hr0
    | succ g ih =>
      have hp : 0 < b n + d n := add_pos_of_pos_of_nonneg hB (hd n le_rfl)
      apply le_of_mul_le_mul_left _ hp
      rw [emptyAt_step hb hd le_rfl hn, hfixed, homozygous_pairs, Finset.sum_singleton,
        homozygous_pairProb, one_mul]
      have hsub : 2 * n - n = n := by omega
      rw [hsub]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_le_mul ih ih (emptyAt_bounds hb hd g n le_rfl).1 hr0) hB.le) _
  have hq := le_of_tendsto' (tendsto_emptyAt hb hd (i := n) le_rfl) hbound
  have he := extinction_step hb hd (i := n) le_rfl hn
  have hsub : 2 * n - n = n := by omega
  rw [homozygous_pairs, Finset.sum_singleton, homozygous_pairProb, one_mul, hsub] at he
  have hfactor : (extinctionProb n b d n - 1) * (b n * extinctionProb n b d n - d n) = 0 := by
    linear_combination -he
  have hz := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr (hq.trans_lt hr1).ne)
  apply (eq_div_iff hB.ne').mpr
  linarith only [hz, show extinctionProb n b d n * b n = b n * extinctionProb n b d n
    by ring]

omit hb hd in
private lemma heterozygous_pairs : pairRepresentatives 2 1 = {0, 1} := by decide

omit hb hd in
private lemma heterozygous_pairProb_zero : pairProb 2 1 0 = 1 / 3 := by
  norm_num [pairProb, segregationProb, Nat.choose]

omit hb hd in
private lemma heterozygous_pairProb_one : pairProb 2 1 1 = 2 / 3 := by
  norm_num [pairProb, segregationProb, Nat.choose]

omit hb hd in
private lemma quadratic_smaller_root {q r s : ℝ} (hq : q ≤ 1) (hs : s < 1)
    (he : 2 * q ^ 2 - 3 * (1 + r) * q + 3 * r + s = 0) :
    1 - q = 1 / 4 - 3 / 4 * r + 1 / 4 * Real.sqrt (9 - 6 * r + 9 * r ^ 2 - 8 * s) := by
  have hsq : (4 * q - 3 * (1 + r)) ^ 2 = 9 - 6 * r + 9 * r ^ 2 - 8 * s := by
    linear_combination 8 * he
  have hneg : 4 * q - 3 * (1 + r) < 0 := by
    by_contra! h
    have hle : (4 * q - 3 * (1 + r)) ^ 2 ≤ (4 - 3 * (1 + r)) ^ 2 :=
      pow_le_pow_left₀ h (by linarith) 2
    nlinarith only [hle, hsq, hs]
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
  ring

omit hb hd in
private lemma establishment_two {birth death : ℕ → ℝ}
    (hbirth : ∀ i ≤ 2, 0 ≤ birth i) (hdeath : ∀ i ≤ 2, 0 ≤ death i)
    (hB : 0 < birth 1) (hB₂ : 0 < birth 2) (hcrit : death 2 / birth 2 < 1) :
    establishmentProb 2 birth death =
      1 / 4 - 3 / 4 * (death 1 / birth 1) +
        1 / 4 * Real.sqrt (9 - 6 * (death 1 / birth 1) + 9 * (death 1 / birth 1) ^ 2 -
          8 * (death 2 / birth 2)) := by
  have h₂ := homozygous_extinction hbirth hdeath (by decide) ((div_lt_one hB₂).mp hcrit)
  have he := extinction_step hbirth hdeath (i := 1) (by decide) (by decide)
  rw [heterozygous_pairs, Finset.sum_insert (by decide), Finset.sum_singleton,
    heterozygous_pairProb_zero, heterozygous_pairProb_one, extinction_zero_type] at he
  norm_num at he
  rw [h₂] at he
  rw [establishment_eq hbirth hdeath (by decide)]
  apply quadratic_smaller_root (extinction_bounds hbirth hdeath (by decide)).2 hcrit
  generalize death 2 / birth 2 = s at he ⊢
  field_simp
  linear_combination -3 * he
omit hb hd in
/-- **Establishment under random plasmid segregation.** With `n ≥ 1`, nonnegative cell
rates, no new mutation or plasmid transmission, and subcritical wild type, uniform segregation
has the hypergeometric marginal and the stated unordered-pair probabilities. Rare mutant
families have independent multitype branching laws on types `1,…,n`, exponential clocks at
positive total rate and infinite waiting times at zero total rate, and division/death rates
`birth i`/`death i`. Their extinction vector is the componentwise least
unit-cube solution of the backward equations with `q₀ = 1`. Establishment from one mutant
copy is `1 - q₁`, with the one-copy supercritical and two-copy square-root formulas below.
The positive division rates in the two-copy refinement make the source's ratios `r` and `r₂`
well-defined; no positivity assumption is imposed on division rates in the general model.
Wild-type branches are pruned from the mutant genealogy because they cannot produce mutants.
The single-type limits use the imported linear birth–death extinction probability.

Source: M. Santer and H. Uecker, "Evolutionary Rescue and Drug Resistance on Multicopy
Plasmids", Genetics 215 (2020), 847–868, Equation 1, Equations 4–5 and Appendix A,
https://doi.org/10.1534/genetics.119.303012. -/
public theorem establishment_random_segregation (n : ℕ) (birth death : ℕ → ℝ)
    (hn : 1 ≤ n) (hbirth : ∀ i ≤ n, 0 ≤ birth i) (hdeath : ∀ i ≤ n, 0 ≤ death i)
    (hwild : birth 0 < death 0) :
    (∀ i ≤ n, ∀ k ≤ n,
      (daughterLaw n i {(k, 2 * i - k)}).toReal = segregationProb n i k) ∧
    (∀ i ≤ n, ∀ k ∈ pairRepresentatives n i,
      (daughterLaw n i {p | p = (k, 2 * i - k) ∨ p = (2 * i - k, k)}).toReal =
        pairProb n i k) ∧
    (∀ i, 0 < i → i ≤ n →
      IsProbabilityMeasure (cellEventLaw n birth death i) ∧
      (∀ t : ℝ, 0 ≤ t →
        cellEventLaw n birth death i (Ioi (ENNReal.ofReal t) ×ˢ univ) =
          ENNReal.ofReal (Real.exp (-(birth i + death i) * t))) ∧
      (birth i + death i) * (cellEventLaw n birth death i (univ ×ˢ {[]})).toReal = death i ∧
      (birth i + death i) *
        (cellEventLaw n birth death i (univ ×ˢ {cells | cells ≠ []})).toReal = birth i) ∧
    (∀ g : ℕ, ∀ founders : Population, (∀ i ∈ founders, i ≤ n) →
      IsProbabilityMeasure (generationLaw n birth death g founders) ∧
      generationLaw n birth death g founders {cells | ∀ i ∈ cells, 0 < i ∧ i ≤ n} = 1) ∧
    (∀ g : ℕ, ∀ left right : Population,
      (∀ i ∈ left, i ≤ n) → (∀ i ∈ right, i ≤ n) →
      generationLaw n birth death g (left ++ right) =
        Measure.map (fun p : Population × Population => p.1 ++ p.2)
          ((generationLaw n birth death g left).prod (generationLaw n birth death g right))) ∧
    Tendsto (MathlibExt.Probability.LinearBirthDeath.extinctionProb (birth 0) (death 0))
      atTop (𝓝 1) ∧
    IsLeast (extinctionSolutions n birth death)
      (fun i : Fin (n + 1) => extinctionProb n birth death i.val) ∧
    establishmentProb n birth death = 1 - extinctionProb n birth death 1 ∧
    (n = 1 → death 1 < birth 1 →
      Tendsto (MathlibExt.Probability.LinearBirthDeath.extinctionProb (birth 1) (death 1))
        atTop (𝓝 (extinctionProb n birth death 1)) ∧
      establishmentProb n birth death = 1 - death 1 / birth 1) ∧
    (n = 2 → 0 < birth 1 → 0 < birth 2 → death 2 / birth 2 < 1 →
      establishmentProb n birth death =
        1 / 4 - 3 / 4 * (death 1 / birth 1) +
          1 / 4 * Real.sqrt (9 - 6 * (death 1 / birth 1) + 9 * (death 1 / birth 1) ^ 2 -
            8 * (death 2 / birth 2)))
    := by
  refine ⟨fun i hi k hk => daughter_singleton hi hk, fun i hi k hk => daughter_pair hi hk,
    fun i hip hi => event_law hi hip (hbirth i hi) (hdeath i hi), ?_, ?_, ?_,
    extinction_least hbirth hdeath, establishment_eq hbirth hdeath hn, ?_, ?_⟩
  · intro g founders hf
    obtain ⟨hprob, hae⟩ := generation_ok hbirth hdeath g founders hf
    exact ⟨hprob, (ae_iff_prob_eq_one (measurable_of_countable _)).mp hae⟩
  · intro g left right hl hr
    have := (generation_ok hbirth hdeath g right hr).1
    exact (generation_append hbirth hdeath g left right hl hr).trans (appendLaw_eq_prod _ _)
  · exact MathlibExt.Probability.LinearBirthDeath.tendsto_extinctionProb_of_le
      ((hbirth 0 (Nat.zero_le n)).trans_lt hwild) hwild.le
  · rintro rfl hcrit
    have hq := homozygous_extinction hbirth hdeath (by decide) hcrit
    rw [hq, establishment_eq hbirth hdeath (by decide), hq]
    exact ⟨MathlibExt.Probability.LinearBirthDeath.tendsto_extinctionProb_of_lt
      (hdeath 1 le_rfl) hcrit, rfl⟩
  · rintro rfl hB hB₂ hcrit
    exact establishment_two hbirth hdeath hB hB₂ hcrit

end WantedExt.Biology.MulticopyPlasmidEstablishmentWanted
