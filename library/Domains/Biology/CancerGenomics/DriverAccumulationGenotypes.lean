/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
import MathlibExt.Probability.Distributions.BinomialEventCount
import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram

/-!
# Binary genotypes of the driver-accumulation Wright–Fisher model

Beerenwinkel et al. represent each cell of the driver-accumulation Wright–Fisher model by its
binary genotype, a string of `d` bits recording which driver genes are mutated, and track only
the `k + 1` error classes, the numbers of cells with `j` mutated drivers for `j < k` and with at
least `k`. This module gives the genotype-level model and proves that the reduction is exact
for a nonempty population (`n > 0`) while every genotype has fewer than `k` mutated drivers:
the class counts of independently sampled offspring have the multinomial law `nextGenLaw` of
the error-class model.

* `histogram`, `driverCount`, `errorClass`, `genotypeClassCounts`: class counts of genotypes.
* `genotypeOffspringLaw`: the law of one offspring for a nonempty population (`n > 0`).
* `genotypeClassCounts_offspring`: for `n > 0`, the class counts of `m` independent offspring
  have the law `nextGenLaw P m` of the class counts of the parents.

The declarations keep the names of the wanted module
`WantedExt.Biology.DriverAccumulationWrightFisherWanted`, where they were stated.

## References

* N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
  B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*,
  PLoS Comput. Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process” (pp. 2244–2245).
  <https://doi.org/10.1371/journal.pcbi.0030225>
-/

@[expose] public section

namespace WantedExt.Biology.DriverAccumulationWrightFisherWanted

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
open scoped ENNReal BigOperators

/-- The class counts of independently sampled offspring: for a class `a r ∈ {0, …, k}` of each
of `m` offspring, the vector whose `j`-th entry is the number of offspring of class `j`. -/
def histogram (k m : ℕ) (a : Fin m → Fin (k + 1)) : Fin (k + 1) → ℕ :=
  fun j => (univ.filter fun r => a r = j).card

/-- The number of mutated driver genes of a binary genotype `g : Fin d → Bool`: the number of
genes `a` with `g a = true`. -/
def driverCount (d : ℕ) (g : Fin d → Bool) : ℕ :=
  (univ.filter fun a => g a = true).card

/-- The error class of a binary genotype: its number of mutated drivers when that is below `k`,
and `k` otherwise, that is, `min k (driverCount d g)`. -/
def errorClass (d k : ℕ) (g : Fin d → Bool) : Fin (k + 1) :=
  ⟨min k (driverCount d g), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- The `k + 1` class counts of a population of `n` binary genotypes `z a`: the histogram of
their error classes. -/
def genotypeClassCounts (d k n : ℕ) (z : Fin n → Fin d → Bool) : Fin (k + 1) → ℕ :=
  histogram k n (fun a => errorClass d k (z a))

/-- For a nonempty population (`n > 0`) of binary genotypes `z a`, the law of one offspring under
the parameters `P`: a parent `a` is chosen with probability `(1 + s)^{c_a} / ∑_b (1 + s)^{c_b}`, where `c_a` is
the number of mutated drivers of `z a`, and each of its genes is then mutated independently with
probability `u`, with no back mutation (the child's gene is `z a gene || η gene` for independent
Bernoulli(`u`) draws `η gene`). -/
noncomputable def genotypeOffspringLaw (P : Params) (n : ℕ) (z : Fin n → Fin P.d → Bool) :
    Measure (Fin P.d → Bool) :=
  ∑ a : Fin n, ENNReal.ofReal
    ((1 + P.s) ^ driverCount P.d (z a) / ∑ b : Fin n, (1 + P.s) ^ driverCount P.d (z b)) •
      Measure.map (fun η : Fin P.d → Bool => fun gene => z a gene || η gene)
        (Measure.pi fun _ : Fin P.d =>
          bernoulliMeasure true false (⟨P.u, P.u_pos.le, P.u_lt_one.le⟩ : unitInterval))

section Proofs

variable (P : Params)

-- The law of the mutation pattern of one cell division: independent Bernoulli(`u`) genes.
private noncomputable abbrev mutationLaw : Measure (Fin P.d → Bool) :=
  Measure.pi fun _ : Fin P.d =>
    bernoulliMeasure true false (⟨P.u, P.u_pos.le, P.u_lt_one.le⟩ : unitInterval)

private instance : IsProbabilityMeasure (mutationLaw P) := by
  unfold mutationLaw
  infer_instance

-- The mutated drivers of a child are those of its parent and the newly mutated ones.
private theorem driverCount_or {d : ℕ} (g η : Fin d → Bool) :
    driverCount d (fun a => g a || η a) =
      driverCount d g + (univ.filter fun a => g a = false ∧ η a = true).card := by
  unfold driverCount
  rw [← card_union_of_disjoint (disjoint_filter.2 fun a _ h1 h2 => by simp_all)]
  congr 1
  ext a
  simp only [mem_union, mem_filter, mem_univ, true_and, Bool.or_eq_true]
  cases g a <;> cases η a <;> simp

-- Each gene is mutated with probability `u`.
private theorem mutationLaw_real_eval (g : Fin P.d) :
    (mutationLaw P).real {η | η g = true} = P.u := by
  have h := (measurePreserving_eval (fun _ : Fin P.d =>
    bernoulliMeasure true false (⟨P.u, P.u_pos.le, P.u_lt_one.le⟩ : unitInterval))
    g).measure_preimage (s := ({true} : Set Bool)) (measurableSet_singleton true).nullMeasurableSet
  rw [measureReal_def,
    show {η : Fin P.d → Bool | η g = true} = Function.eval g ⁻¹' ({true} : Set Bool) from rfl,
    mutationLaw, h, bernoulliMeasure_apply _ (measurableSet_singleton true)]
  simp

-- The number of new mutations of a child of `g` has the binomial law `Bin(d - c, u)`, where `c` is
-- the number of mutated drivers of `g`.
private theorem hasLaw_newMutations (g : Fin P.d → Bool) :
    HasLaw (fun η : Fin P.d → Bool => (univ.filter fun a => g a = false ∧ η a = true).card)
      (binomial (P.d - driverCount P.d g) ⟨P.u, P.u_pos.le, P.u_lt_one.le⟩) (mutationLaw P) := by
  have hcard : Fintype.card {a // g a = false} = P.d - driverCount P.d g := by
    rw [Fintype.card_subtype, driverCount]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin P.d)))
      (p := fun a => g a = true)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at this
    omega
  let e : Fin (P.d - driverCount P.d g) ≃ {a // g a = false} :=
    (Fintype.equivFinOfCardEq hcard).symm
  let E : Fin (P.d - driverCount P.d g) → Set (Fin P.d → Bool) :=
    fun i => {η | η (e i).val = true}
  have hE : ∀ i, MeasurableSet (E i) := fun i => (Set.to_countable _).measurableSet
  have hind : iIndepSet E (mutationLaw P) := by
    have hpi := iIndepFun_pi (μ := fun _ : Fin P.d =>
      bernoulliMeasure true false (⟨P.u, P.u_pos.le, P.u_lt_one.le⟩ : unitInterval))
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
    have hpre := hpi.precomp (g := fun i => (e i).val)
      (Subtype.val_injective.comp e.injective)
    rw [iIndepSet_iff_meas_biInter hE]
    intro s
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hpre) s
      (sets := fun _ => {true}) fun _ _ => measurableSet_singleton true
  have h := iIndepSet.hasLaw_ncard_binomial (q := ⟨P.u, P.u_pos.le, P.u_lt_one.le⟩) hE hind
    fun i => mutationLaw_real_eval P (e i).val
  refine HasLaw.congr h (Filter.Eventually.of_forall fun η => ?_)
  change _ = {i | η ∈ E i}.ncard
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  symm
  refine card_bij (fun i _ => (e i).val) (fun i hi => ?_) (fun i _ j _ hij => ?_) fun a ha => ?_
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨(e i).property, hi⟩
  · exact e.injective (Subtype.ext hij)
  · simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact ⟨e.symm ⟨a, ha.1⟩, by simpa [E] using ha.2, by simp⟩

-- A genotype with fewer than `k` mutated drivers lies in the class of its number of drivers.
private theorem errorClass_val_of_lt {d k : ℕ} {g : Fin d → Bool} (h : driverCount d g < k) :
    (errorClass d k g : ℕ) = driverCount d g :=
  min_eq_right h.le

-- A child of a genotype `g` with fewer than `k` mutated drivers lies in class `j` with probability
-- `childClassProb (errorClass g) j`.
private theorem mutationLaw_errorClass_or (g : Fin P.d → Bool) (hg : driverCount P.d g < P.k)
    (j : Fin (P.k + 1)) :
    mutationLaw P {η | errorClass P.d P.k (fun a => g a || η a) = j} =
      ENNReal.ofReal (childClassProb P (errorClass P.d P.k g) j) := by
  have hX := hasLaw_newMutations P g
  have hset : {η : Fin P.d → Bool | errorClass P.d P.k (fun a => g a || η a) = j} =
      (fun η : Fin P.d → Bool => (univ.filter fun a => g a = false ∧ η a = true).card) ⁻¹'
        {r | min ((errorClass P.d P.k g : ℕ) + r) P.k = j} := by
    ext η
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq, errorClass_val_of_lt hg,
      Fin.ext_iff]
    change min P.k (driverCount P.d fun a => g a || η a) = (j : ℕ) ↔ _
    rw [driverCount_or, min_comm]
  rw [hset, ← Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete),
    hX.map_eq, childClassProb_eq_binomial, errorClass_val_of_lt hg, ofReal_measureReal]

-- The relative fitness of a class times its frequency, for the frequencies of class counts `N`.
private theorem relFitness_freq_mul_freq {N : Fin (P.k + 1) → ℕ} (hN : ∑ i, N i ≠ 0)
    (i : Fin (P.k + 1)) :
    relFitness P (freq N) i * freq N i =
      N i * (1 + P.s) ^ (i : ℕ) / ∑ l, N l * (1 + P.s) ^ (l : ℕ) := by
  have hS : (0 : ℝ) < ∑ i, (N i : ℝ) := by
    have : (0 : ℝ) < ((∑ i, N i : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    simpa using this
  have hpos : (0 : ℝ) < 1 + P.s := by linarith [P.s_nonneg]
  have hM : meanAbsoluteFitness P (freq N) =
      (∑ l, N l * (1 + P.s) ^ (l : ℕ)) / ∑ i, (N i : ℝ) := by
    simp only [meanAbsoluteFitness, freq, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hD : (0 : ℝ) < ∑ l, N l * (1 + P.s) ^ (l : ℕ) := by
    obtain ⟨l, hl⟩ : ∃ l, N l ≠ 0 := by
      by_contra h
      push Not at h
      exact hN (Finset.sum_eq_zero fun l _ => h l)
    exact Finset.sum_pos' (fun l _ => mul_nonneg (Nat.cast_nonneg _) (pow_pos hpos _).le)
      ⟨l, mem_univ _, mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hl) (pow_pos hpos _)⟩
  rw [relFitness, hM, freq]
  field_simp

-- The total weight `∑_b (1 + s)^{c_b}` of a nonempty population is positive.
private theorem sum_pow_driverCount_pos {n : ℕ} (hn : 0 < n) (z : Fin n → Fin P.d → Bool) :
    0 < ∑ b : Fin n, (1 + P.s) ^ driverCount P.d (z b) :=
  Finset.sum_pos (fun _ _ => pow_pos (by linarith [P.s_nonneg]) _) ⟨⟨0, hn⟩, mem_univ _⟩

private theorem genotypeOffspringLaw_apply {n : ℕ} (z : Fin n → Fin P.d → Bool)
    (S : Set (Fin P.d → Bool)) :
    genotypeOffspringLaw P n z S = ∑ a : Fin n, ENNReal.ofReal
      ((1 + P.s) ^ driverCount P.d (z a) / ∑ b : Fin n, (1 + P.s) ^ driverCount P.d (z b)) *
        mutationLaw P ((fun η : Fin P.d → Bool => fun gene => z a gene || η gene) ⁻¹' S) := by
  rw [genotypeOffspringLaw]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.map_apply (measurable_of_countable _) (Set.to_countable S).measurableSet]

private theorem isProbabilityMeasure_genotypeOffspringLaw {n : ℕ} (hn : 0 < n)
    (z : Fin n → Fin P.d → Bool) : IsProbabilityMeasure (genotypeOffspringLaw P n z) := by
  constructor
  have hD := sum_pow_driverCount_pos P hn z
  rw [genotypeOffspringLaw_apply]
  simp only [Set.preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ =>
      div_nonneg (pow_nonneg (by linarith [P.s_nonneg]) _) hD.le,
    ← Finset.sum_div, div_self hD.ne', ENNReal.ofReal_one]

-- A sum over the population of a function of the error class, regrouped by class.
private theorem sum_comp_errorClass {d k n : ℕ} (z : Fin n → Fin d → Bool)
    (F : Fin (k + 1) → ℝ) :
    ∑ a, F (errorClass d k (z a)) = ∑ i, (genotypeClassCounts d k n z i : ℝ) * F i := by
  rw [← Finset.sum_fiberwise univ (fun a => errorClass d k (z a))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2], sum_const, nsmul_eq_mul]
  rfl

-- A population of `n` genotypes has `n` class counts in total.
private theorem sum_genotypeClassCounts {d k n : ℕ} (z : Fin n → Fin d → Bool) :
    ∑ i, genotypeClassCounts d k n z i = n := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := univ)
    (f := fun a => errorClass d k (z a)) fun _ _ => mem_univ _
  rw [card_univ, Fintype.card_fin] at h
  exact h.symm

-- The class law of one offspring: the class probabilities `θ_j` at the class frequencies of the
-- parents.
private theorem genotypeOffspringLaw_real_errorClass {n : ℕ} (hn : 0 < n)
    (z : Fin n → Fin P.d → Bool) (hz : ∀ a, driverCount P.d (z a) < P.k) (j : Fin (P.k + 1)) :
    (genotypeOffspringLaw P n z).real (errorClass P.d P.k ⁻¹' {j}) =
      classProb P (freq (genotypeClassCounts P.d P.k n z)) j := by
  have hD := sum_pow_driverCount_pos P hn z
  have hw : ∀ a, 0 ≤ (1 + P.s) ^ driverCount P.d (z a) /
      ∑ b : Fin n, (1 + P.s) ^ driverCount P.d (z b) :=
    fun a => div_nonneg (pow_nonneg (by linarith [P.s_nonneg]) _) hD.le
  have hsum : ∑ i, genotypeClassCounts P.d P.k n z i ≠ 0 := by
    rw [sum_genotypeClassCounts]
    exact hn.ne'
  rw [measureReal_def, genotypeOffspringLaw_apply]
  simp only [Set.preimage_preimage]
  change (∑ a, _ *
    mutationLaw P {η | errorClass P.d P.k (fun gene => z a gene || η gene) = j}).toReal = _
  simp_rw [mutationLaw_errorClass_or P _ (hz _), ← ENNReal.ofReal_mul (hw _)]
  have hnn : ∀ a ∈ (univ : Finset (Fin n)), 0 ≤ (1 + P.s) ^ driverCount P.d (z a) /
      (∑ b : Fin n, (1 + P.s) ^ driverCount P.d (z b)) *
        childClassProb P (errorClass P.d P.k (z a)) j :=
    fun a _ => mul_nonneg (hw a) (childClassProb_nonneg P _ _)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
  have hc : ∀ a, driverCount P.d (z a) = (errorClass P.d P.k (z a) : ℕ) :=
    fun a => (errorClass_val_of_lt (hz a)).symm
  have hD' : ∑ b : Fin n, (1 + P.s) ^ (errorClass P.d P.k (z b) : ℕ) =
      ∑ l, (genotypeClassCounts P.d P.k n z l : ℝ) * (1 + P.s) ^ (l : ℕ) :=
    sum_comp_errorClass z fun l => (1 + P.s) ^ (l : ℕ)
  simp_rw [hc]
  rw [sum_comp_errorClass z fun i => (1 + P.s) ^ (i : ℕ) /
      (∑ b : Fin n, (1 + P.s) ^ (errorClass P.d P.k (z b) : ℕ)) * childClassProb P i j, classProb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [relFitness_freq_mul_freq P hsum, hD']
  ring

/-- **Class counts of independent offspring of binary genotypes.** Let `n > 0` binary genotypes
`z a` each have fewer than `k` mutated drivers, and let `m` be a natural number. Then the class
counts of `m` independent offspring, each drawn from `genotypeOffspringLaw P n z`, have the law
`nextGenLaw P m` of the class counts of `z`, the next generation of `m` cells of the error-class
model.

Proof: a parent of class `i` is chosen with total probability `w_i x_i`, and the number of new
mutations of its child, among its `d - i` unmutated genes, has the binomial law `Bin(d - i, u)`
(`iIndepSet.hasLaw_ncard_binomial`), so one offspring lies in class `j` with probability
`θ_j = classProb (freq (genotypeClassCounts z)) j` (`childClassProb_eq_binomial`); the class
counts of `m` independent offspring are then multinomial (`iIndepFun.hasLaw_fin_histogram`).

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS
Computational Biology 3(11) (2007), e225, Methods, "Wright-Fisher process", pp. 2244–2245,
https://doi.org/10.1371/journal.pcbi.0030225, which represents each cell by its binary genotype
and states that it suffices to trace the `k + 1` error classes, updated by the multinomial law
with the class probabilities `θ_j`; the proof is derived here. -/
theorem map_genotypeClassCounts_pi (P : Params) (n m : ℕ) (z : Fin n → Fin P.d → Bool)
    (hn : 0 < n) (hz : ∀ a, driverCount P.d (z a) < P.k) :
    Measure.map (genotypeClassCounts P.d P.k m)
        (Measure.pi fun _ : Fin m => genotypeOffspringLaw P n z) =
      (nextGenLaw P m (genotypeClassCounts P.d P.k n z)).toMeasure := by
  have := isProbabilityMeasure_genotypeOffspringLaw P hn z
  let ν := (genotypeOffspringLaw P n z).map (errorClass P.d P.k)
  have : IsProbabilityMeasure ν := inferInstance
  have hX : ∀ i : Fin m, HasLaw (fun ω : Fin m → Fin P.d → Bool => errorClass P.d P.k (ω i)) ν
      (Measure.pi fun _ => genotypeOffspringLaw P n z) := fun i =>
    ⟨(measurable_of_countable _).aemeasurable, by
      rw [show (fun ω : Fin m → Fin P.d → Bool => errorClass P.d P.k (ω i)) =
          errorClass P.d P.k ∘ Function.eval i from rfl,
        ← Measure.map_map (measurable_of_countable _) (measurable_of_countable (Function.eval i)),
        (measurePreserving_eval _ i).map_eq]⟩
  have hind : iIndepFun (fun (i : Fin m) (ω : Fin m → Fin P.d → Bool) => errorClass P.d P.k (ω i))
      (Measure.pi fun _ => genotypeOffspringLaw P n z) :=
    iIndepFun_pi (X := fun _ => errorClass P.d P.k) fun _ =>
      (measurable_of_countable _).aemeasurable
  have h := (iIndepFun.hasLaw_fin_histogram hX hind).map_eq
  have hsum : ∑ i, genotypeClassCounts P.d P.k n z i ≠ 0 := by
    rw [sum_genotypeClassCounts]
    exact hn.ne'
  have hp : (fun c => ν.real {c}) = classProb P (freq (genotypeClassCounts P.d P.k n z)) := by
    funext c
    rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton c)]
    exact genotypeOffspringLaw_real_errorClass P hn z hz c
  refine h.trans ?_
  simp only [nextGenLaw, hsum, ↓reduceDIte]
  congr 2

/-- **Reduction of the binary-genotype model to error classes.** Let `n > 0` binary genotypes
`z a` each have fewer than `k` mutated drivers. Then the class counts of `m > 0` independent
offspring, each drawn from `genotypeOffspringLaw P n z`, have the law of the next generation of
`m` cells of the error-class model, `nextGenLaw P m` of the class counts of `z`.

The hypothesis `m > 0` is kept from the statement formalized here; the conclusion holds without
it (`map_genotypeClassCounts_pi`).

Proof: `map_genotypeClassCounts_pi`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS
Computational Biology 3(11) (2007), e225, Methods, "Wright-Fisher process", pp. 2244–2245,
https://doi.org/10.1371/journal.pcbi.0030225, which represents each cell by its binary genotype
and states that it suffices to trace the `k + 1` error classes, updated by the multinomial law
with the class probabilities `θ_j`; the proof is derived here. -/
theorem genotypeClassCounts_offspring (P : Params) (n m : ℕ)
    (z : Fin n → Fin P.d → Bool) (hn : 0 < n) (hm : 0 < m)
    (hz : ∀ a, driverCount P.d (z a) < P.k) :
    Measure.map (genotypeClassCounts P.d P.k m)
        (Measure.pi fun _ : Fin m => genotypeOffspringLaw P n z) =
      (nextGenLaw P m (genotypeClassCounts P.d P.k n z)).toMeasure := by
  clear hm
  exact map_genotypeClassCounts_pi P n m z hn hz

end Proofs

end WantedExt.Biology.DriverAccumulationWrightFisherWanted
