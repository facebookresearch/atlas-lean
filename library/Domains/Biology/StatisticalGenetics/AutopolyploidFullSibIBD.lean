/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Genotype classes and IBD relationship matrix of an autopolyploid full-sib family

At one locus, two parents of ploidy `m` carry `2 * m` distinctly labelled homologous copies: copy
`a : Fin m` of the first parent is `Sum.inl a`, and copy `b : Fin m` of the second is `Sum.inr b`.
Random bivalent pairing without double reduction is modelled as follows: each parent transmits a
gamete made of `m / 2` of its `m` copies, every such set with equal probability, independently of
the other parent, and the genotype of an offspring is the set of copies it receives
(`genotypeLaw`). Two copies are identical by descent (IBD) exactly when they carry the same
label.

For even `m ≥ 2`, `genotypeClasses_and_ibdRelationshipMatrix` proves:

1. each parent transmits each of its `m.choose (m / 2)` gametes with probability
   `1 / m.choose (m / 2)`, and the genotype law is uniform on the `p = m.choose (m / 2) ^ 2`
   genotype classes (`genotypeClasses`), with `p = 36`, `400` and `4900` for `m = 4`, `6`
   and `8`;
2. the matrix `Π` with `Π j j' = |j ∩ j'| / m` (`sharedCopyMatrix`) has unit diagonal and
   entries in `{0, 1 / m, …, 1}`, and is positive semidefinite, as `1 / m` times the Gram matrix
   of the indicators of the copies in the genotype classes;
3. for a real matrix `Z` indexed by individuals and genotype classes, the IBD relationship
   matrix `G = Z * Π * Zᵀ` (`ibdRelationshipMatrix`) has entries
   `G i i' = ∑ j, ∑ j', Z i j * Z i' j' * Π j j'` and is positive semidefinite; if every row of
   `Z` is a probability vector, the entries of `G` lie in `[0, 1]`, and `G i i = 1` exactly when
   row `Z i` gives one genotype class probability `1`; and if the genotypes of individuals `i`
   and `i'` are independent random variables with laws the rows `Z i` and `Z i'`, then `G i i'`
   is the expected fraction of the `m` copies of `i` that are IBD with copies of `i'`.

The formula for `G i i'` multiplies the genotype probabilities of `i` and `i'`, so it is the
expected shared fraction of two independent genotypes. At `i = i'` it averages over two
independent draws from row `Z i`, which is not the fraction of the copies of `i` that are IBD
with copies of `i` itself: that fraction is `1`, while for a probability vector `Z i`,
`G i i < 1` unless `Z i` gives one genotype class probability `1`.

## Main definitions

* `genotypeLaw`: the law of the genotype of an offspring of the cross.
* `genotypeClasses`: the `m.choose (m / 2) ^ 2` genotypes the cross can produce.
* `sharedCopyMatrix`: the matrix `Π` of the fractions of copies two genotype classes share.
* `ibdRelationshipMatrix`: the IBD relationship matrix `G = Z * Π * Zᵀ`.

## Main results

* `genotypeClasses_and_ibdRelationshipMatrix`: the three items above.

## References

* G. da Silva Pereira, D. C. Gemenet, M. Mollinari, B. A. Olukolu, J. C. Wood, F. Diaz,
  V. Mosquera, W. J. Gruneberg, A. Khan, C. R. Buell, G. C. Yencho and Z.-B. Zeng,
  *Multiple QTL mapping in autopolyploids: a random-effect model approach with application in a
  hexaploid sweetpotato full-sib population*, Genetics **215** (2020), 579–595,
  doi:10.1534/genetics.120.303080. Section "QTL mapping analyses" counts the gametes and the
  genotypes of the cross; its subsection "REMIM model and hypothesis testing" defines `Π` and
  `G = Z * Π * Zᵀ`, gives the formula for the entries of `G` and says that they range from `0`
  to `1`.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Domains.Biology.StatisticalGenetics.AutopolyploidFullSibIBD

variable {m : ℕ}

/-! ### Gametes, genotype classes and the genotype law -/

-- A parent of ploidy `m` has gametes: sets of `m / 2` of its `m` copies exist.
theorem powersetCard_half_nonempty (m : ℕ) :
    ((univ : Finset (Fin m)).powersetCard (m / 2)).Nonempty :=
  powersetCard_nonempty.2 (by simpa using Nat.div_le_self m 2)

/-- **Genotype law of an autopolyploid full-sib family.** Two parents of ploidy `m` carry `2 * m`
distinctly labelled copies of a locus, `Sum.inl a` for copy `a : Fin m` of the first parent and
`Sum.inr b` for copy `b` of the second. Each parent transmits a gamete chosen uniformly among the
sets of `m / 2` of its `m` copies, independently of the other parent, and `genotypeLaw m` is the
law of the offspring genotype `s.disjSum t`, the set of the copies in the two gametes `s`
and `t`. -/
noncomputable def genotypeLaw (m : ℕ) : PMF (Finset (Fin m ⊕ Fin m)) :=
  (PMF.uniformFinset (univ.powersetCard (m / 2)) (powersetCard_half_nonempty m)).bind fun s ↦
    (PMF.uniformFinset (univ.powersetCard (m / 2)) (powersetCard_half_nonempty m)).map fun t ↦
      s.disjSum t

/-- **Genotype classes of an autopolyploid full-sib family.** For ploidy `m`, the sets
`s.disjSum t` of labelled copies in which `s` is a set of `m / 2` of the first parent's `m`
copies and `t` a set of `m / 2` of the second parent's `m` copies. -/
def genotypeClasses (m : ℕ) : Finset (Finset (Fin m ⊕ Fin m)) :=
  (univ.powersetCard (m / 2) ×ˢ univ.powersetCard (m / 2)).image fun st ↦ st.1.disjSum st.2

theorem mem_genotypeClasses {G : Finset (Fin m ⊕ Fin m)} :
    G ∈ genotypeClasses m ↔
      ∃ s t : Finset (Fin m), s.card = m / 2 ∧ t.card = m / 2 ∧ s.disjSum t = G := by
  simp only [genotypeClasses, mem_image, mem_product, mem_powersetCard, subset_univ, true_and,
    Prod.exists, and_assoc]

theorem disjSum_mem_genotypeClasses {s t : Finset (Fin m)} (hs : s.card = m / 2)
    (ht : t.card = m / 2) : s.disjSum t ∈ genotypeClasses m :=
  mem_genotypeClasses.2 ⟨s, t, hs, ht, rfl⟩

theorem card_genotypeClasses (m : ℕ) : (genotypeClasses m).card = m.choose (m / 2) ^ 2 := by
  have hinj : Function.Injective fun st : Finset (Fin m) × Finset (Fin m) ↦ st.1.disjSum st.2 :=
    fun st st' h ↦ Prod.ext (disjSum_inj.1 h).1 (disjSum_inj.1 h).2
  rw [genotypeClasses, card_image_of_injective _ hinj, card_product, card_powersetCard, card_univ,
    Fintype.card_fin, sq]

theorem card_genotypeClasses_four_six_eight :
    (genotypeClasses 4).card = 36 ∧ (genotypeClasses 6).card = 400 ∧
      (genotypeClasses 8).card = 4900 := by
  simp only [card_genotypeClasses]
  decide

-- Distinct labels make the union of the two gametes determine them, so each of the
-- `m.choose (m / 2) ^ 2` genotype classes arises from exactly one pair of gametes.
theorem genotypeLaw_apply (G : Finset (Fin m ⊕ Fin m)) :
    genotypeLaw m G =
      if G ∈ genotypeClasses m then ((m.choose (m / 2) ^ 2 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  simp only [genotypeLaw, PMF.bind_apply, PMF.map_apply, PMF.uniformFinset_apply, tsum_fintype,
    card_powersetCard, card_univ, Fintype.card_fin, mem_powersetCard, subset_univ, true_and]
  split_ifs with hG
  · obtain ⟨s₀, t₀, hs₀, ht₀, rfl⟩ := mem_genotypeClasses.1 hG
    simp only [disjSum_inj, ite_and, sum_ite_irrel, sum_ite_eq, mem_univ, ↓reduceIte,
      sum_const_zero, mul_ite, ite_mul, zero_mul, mul_zero, Nat.cast_pow, hs₀, ht₀]
    rw [ENNReal.inv_pow, sq]
  · refine sum_eq_zero fun s _ ↦ ?_
    by_cases hs : s.card = m / 2
    · rw [sum_eq_zero fun t _ ↦ ?_, mul_zero]
      by_cases ht : t.card = m / 2
      · have h : G ≠ s.disjSum t := fun h ↦ hG (mem_genotypeClasses.2 ⟨s, t, hs, ht, h.symm⟩)
        simp [h]
      · simp [ht]
    · simp [hs]

-- The copies an offspring receives from the first parent form a uniform gamete.
theorem genotypeLaw_map_toLeft :
    (genotypeLaw m).map Finset.toLeft =
      PMF.uniformFinset (univ.powersetCard (m / 2)) (powersetCard_half_nonempty m) := by
  rw [genotypeLaw, PMF.map_bind]
  simp_rw [PMF.map_comp, Function.comp_def, toLeft_disjSum]
  have h (a : Finset (Fin m)) (p : PMF (Finset (Fin m))) : p.map (fun _ ↦ a) = PMF.pure a :=
    PMF.map_const p a
  simp_rw [h]
  exact PMF.bind_pure _

-- The copies an offspring receives from the second parent form a uniform gamete.
theorem genotypeLaw_map_toRight :
    (genotypeLaw m).map Finset.toRight =
      PMF.uniformFinset (univ.powersetCard (m / 2)) (powersetCard_half_nonempty m) := by
  rw [genotypeLaw, PMF.map_bind]
  simp_rw [PMF.map_comp, Function.comp_def, toRight_disjSum]
  have h (p : PMF (Finset (Fin m))) : p.map (fun t ↦ t) = p := PMF.map_id p
  simp_rw [h]
  exact PMF.bind_const _ _

theorem uniformFinset_powersetCard_half_apply (s : Finset (Fin m)) :
    PMF.uniformFinset (univ.powersetCard (m / 2)) (powersetCard_half_nonempty m) s =
      if s.card = m / 2 then ((m.choose (m / 2) : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  simp [PMF.uniformFinset_apply, mem_powersetCard, card_powersetCard]

theorem card_of_mem_genotypeClasses (hm : Even m) {G : Finset (Fin m ⊕ Fin m)}
    (hG : G ∈ genotypeClasses m) : G.card = m := by
  obtain ⟨s, t, hs, ht, rfl⟩ := mem_genotypeClasses.1 hG
  rw [card_disjSum, hs, ht]
  obtain ⟨r, rfl⟩ := hm
  omega

theorem card_le_of_mem_genotypeClasses {G : Finset (Fin m ⊕ Fin m)}
    (hG : G ∈ genotypeClasses m) : G.card ≤ m := by
  obtain ⟨s, t, hs, ht, rfl⟩ := mem_genotypeClasses.1 hG
  rw [card_disjSum, hs, ht]
  omega

/-! ### The shared-copy matrix `Π` -/

/-- **Shared-copy matrix of an autopolyploid full-sib family.** For ploidy `m`, the matrix `Π`
indexed by the genotype classes with `Π j j' = |j ∩ j'| / m`: the number of labelled copies that
the genotypes `j` and `j'` share, divided by `m` (da Silva Pereira et al. 2020, "REMIM model and
hypothesis testing"). -/
noncomputable def sharedCopyMatrix (m : ℕ) : Matrix (genotypeClasses m) (genotypeClasses m) ℝ :=
  of fun j j' ↦ ((j.1 ∩ j'.1).card : ℝ) / m

theorem sharedCopyMatrix_apply (j j' : genotypeClasses m) :
    sharedCopyMatrix m j j' = ((j.1 ∩ j'.1).card : ℝ) / m :=
  rfl

private theorem dotProduct_indicator (A B : Finset (Fin m ⊕ Fin m)) :
    ((fun c ↦ if c ∈ A then (1 : ℝ) else 0) ⬝ᵥ fun c ↦ if c ∈ B then 1 else 0) =
      (A ∩ B).card := by
  rw [inter_comm]
  simp [dotProduct]

theorem sharedCopyMatrix_eq_dotProduct (j j' : genotypeClasses m) :
    sharedCopyMatrix m j j' =
      ((fun c ↦ if c ∈ j.1 then (1 : ℝ) else 0) ⬝ᵥ fun c ↦ if c ∈ j'.1 then 1 else 0) / m := by
  rw [dotProduct_indicator, sharedCopyMatrix_apply]

theorem posSemidef_sharedCopyMatrix (m : ℕ) : (sharedCopyMatrix m).PosSemidef := by
  let B : Matrix (genotypeClasses m) (Fin m ⊕ Fin m) ℝ := of fun j c ↦ if c ∈ j.1 then 1 else 0
  have h : sharedCopyMatrix m = (m : ℝ)⁻¹ • (B * Bᴴ) := by
    ext j j'
    rw [sharedCopyMatrix_eq_dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      div_eq_inv_mul]
    simp [B, dotProduct]
  rw [h]
  exact (posSemidef_self_mul_conjTranspose B).smul (by positivity)

theorem sharedCopyMatrix_self (hm : Even m) (hm0 : m ≠ 0) (j : genotypeClasses m) :
    sharedCopyMatrix m j j = 1 := by
  rw [sharedCopyMatrix_apply, inter_self, card_of_mem_genotypeClasses hm j.2]
  exact div_self (Nat.cast_ne_zero.2 hm0)

theorem exists_sharedCopyMatrix_eq (j j' : genotypeClasses m) :
    ∃ k : ℕ, k ≤ m ∧ sharedCopyMatrix m j j' = k / m :=
  ⟨(j.1 ∩ j'.1).card, (card_le_card inter_subset_left).trans (card_le_of_mem_genotypeClasses j.2),
    rfl⟩

theorem sharedCopyMatrix_nonneg (j j' : genotypeClasses m) : 0 ≤ sharedCopyMatrix m j j' := by
  rw [sharedCopyMatrix_apply]
  positivity

theorem sharedCopyMatrix_le_one (j j' : genotypeClasses m) : sharedCopyMatrix m j j' ≤ 1 := by
  obtain ⟨k, hk, h⟩ := exists_sharedCopyMatrix_eq j j'
  rw [h]
  exact div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _)

-- Two distinct genotype classes share fewer than `m` copies.
theorem sharedCopyMatrix_lt_one (hm : Even m) (hm0 : m ≠ 0) {j j' : genotypeClasses m}
    (h : j ≠ j') : sharedCopyMatrix m j j' < 1 := by
  have hj := card_of_mem_genotypeClasses hm j.2
  have hj' := card_of_mem_genotypeClasses hm j'.2
  have hlt : (j.1 ∩ j'.1).card < m := by
    by_contra hge
    have h₁ : j.1 ∩ j'.1 = j.1 :=
      eq_of_subset_of_card_le inter_subset_left (by rw [hj]; omega)
    have h₂ : j.1 = j'.1 :=
      eq_of_subset_of_card_le (inter_eq_left.1 h₁) (by rw [hj, hj'])
    exact h (Subtype.ext h₂)
  rw [sharedCopyMatrix_apply, div_lt_one (by positivity)]
  exact_mod_cast hlt

/-! ### The IBD relationship matrix `G = Z * Π * Zᵀ` -/

/-- **IBD relationship matrix of an autopolyploid full-sib family** (da Silva Pereira et al.
2020, "REMIM model and hypothesis testing"). For a real matrix `Z` indexed by individuals and by
the genotype classes for ploidy `m`, the matrix `G = Z * Π * Zᵀ`, with `Π` the shared-copy matrix.
In the application `Z i j` is the probability, given the genetic map, that individual `i` has
genotype `j` at a putative QTL. -/
noncomputable def ibdRelationshipMatrix {ι : Type*} (Z : Matrix ι (genotypeClasses m) ℝ) :
    Matrix ι ι ℝ :=
  Z * sharedCopyMatrix m * Zᵀ

theorem ibdRelationshipMatrix_apply {ι : Type*} (Z : Matrix ι (genotypeClasses m) ℝ) (i i' : ι) :
    ibdRelationshipMatrix Z i i' = ∑ j, ∑ j', Z i j * Z i' j' * sharedCopyMatrix m j j' := by
  simp_rw [ibdRelationshipMatrix, Matrix.mul_apply, transpose_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun j' _ ↦ by ring

theorem posSemidef_ibdRelationshipMatrix {ι : Type*} (Z : Matrix ι (genotypeClasses m) ℝ) :
    (ibdRelationshipMatrix Z).PosSemidef := by
  simpa [ibdRelationshipMatrix, conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_sharedCopyMatrix m).mul_mul_conjTranspose_same Z

theorem ibdRelationshipMatrix_mem_Icc {ι : Type*} {Z : Matrix ι (genotypeClasses m) ℝ} {i i' : ι}
    (hi0 : ∀ j, 0 ≤ Z i j) (hi1 : ∑ j, Z i j = 1) (hi'0 : ∀ j, 0 ≤ Z i' j)
    (hi'1 : ∑ j, Z i' j = 1) : ibdRelationshipMatrix Z i i' ∈ Set.Icc 0 1 := by
  rw [ibdRelationshipMatrix_apply]
  constructor
  · exact sum_nonneg fun j _ ↦ sum_nonneg fun j' _ ↦
      mul_nonneg (mul_nonneg (hi0 _) (hi'0 _)) (sharedCopyMatrix_nonneg _ _)
  · calc ∑ j, ∑ j', Z i j * Z i' j' * sharedCopyMatrix m j j'
        ≤ ∑ j, ∑ j', Z i j * Z i' j' :=
          sum_le_sum fun j _ ↦ sum_le_sum fun j' _ ↦
            mul_le_of_le_one_right (mul_nonneg (hi0 _) (hi'0 _)) (sharedCopyMatrix_le_one _ _)
      _ = 1 := by rw [← sum_mul_sum, hi1, hi'1, one_mul]

-- A diagonal entry of `G` is `1` exactly when the row of `Z` is a point mass.
theorem ibdRelationshipMatrix_self_eq_one_iff (hm : Even m) (hm0 : m ≠ 0) {ι : Type*}
    {Z : Matrix ι (genotypeClasses m) ℝ} {i : ι} (hi0 : ∀ j, 0 ≤ Z i j) (hi1 : ∑ j, Z i j = 1) :
    ibdRelationshipMatrix Z i i = 1 ↔ ∃ j, Z i j = 1 := by
  constructor
  · intro h
    have hnn (j j' : genotypeClasses m) : 0 ≤ Z i j * Z i j' * (1 - sharedCopyMatrix m j j') :=
      mul_nonneg (mul_nonneg (hi0 _) (hi0 _)) (sub_nonneg.2 (sharedCopyMatrix_le_one _ _))
    have hsum : ∑ j, ∑ j', Z i j * Z i j' * (1 - sharedCopyMatrix m j j') = 0 := by
      have h1 : ∑ j, ∑ j', Z i j * Z i j' = 1 := by rw [← sum_mul_sum, hi1, one_mul]
      simp only [mul_sub, mul_one, sum_sub_distrib, h1, ← ibdRelationshipMatrix_apply, h,
        sub_self]
    have hterm (j j' : genotypeClasses m) :
        Z i j * Z i j' * (1 - sharedCopyMatrix m j j') = 0 := by
      have h1 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sum_nonneg fun j' _ ↦ hnn j j').1 hsum j
        (mem_univ _)
      exact (sum_eq_zero_iff_of_nonneg fun j' _ ↦ hnn j j').1 h1 j' (mem_univ _)
    obtain ⟨j₀, -, hj₀⟩ : ∃ j ∈ univ, 0 < Z i j := by
      by_contra hcon
      simp only [mem_univ, true_and, not_exists, not_lt] at hcon
      have : ∑ j, Z i j ≤ 0 := sum_nonpos fun j _ ↦ hcon j
      linarith [hi1]
    have hzero (j : genotypeClasses m) (hj : j ≠ j₀) : Z i j = 0 := by
      have hpos : 0 < 1 - sharedCopyMatrix m j₀ j :=
        sub_pos.2 (sharedCopyMatrix_lt_one hm hm0 (Ne.symm hj))
      rcases mul_eq_zero.1 (hterm j₀ j) with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · linarith
        · exact h''
      · linarith
    refine ⟨j₀, ?_⟩
    rw [← hi1, sum_eq_single j₀ (fun j _ hj ↦ hzero j hj) (by simp)]
  · rintro ⟨j₀, hj₀⟩
    have hzero (j : genotypeClasses m) (hj : j ≠ j₀) : Z i j = 0 := by
      have h1 := hi1
      rw [← add_sum_erase _ _ (mem_univ j₀), hj₀] at h1
      have h0 : ∑ x ∈ univ.erase j₀, Z i x = 0 := by linarith
      exact (sum_eq_zero_iff_of_nonneg fun x _ ↦ hi0 x).1 h0 j (mem_erase.2 ⟨hj, mem_univ _⟩)
    rw [ibdRelationshipMatrix_apply, sum_eq_single j₀ (fun j _ hj ↦ by simp [hzero j hj])
      (by simp), sum_eq_single j₀ (fun j _ hj ↦ by simp [hzero j hj]) (by simp), hj₀,
      sharedCopyMatrix_self hm hm0]
    ring

-- For independent random genotypes with laws the rows `Z i` and `Z i'`, the expected fraction
-- of shared copies is `G i i'`.
theorem integral_card_inter_div_eq_ibdRelationshipMatrix {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Z : Matrix ι (genotypeClasses m) ℝ) {i i' : ι}
    {J J' : Ω → genotypeClasses m} (hJ : Measurable J) (hJ' : Measurable J')
    (hind : IndepFun J J' μ) (hlaw : ∀ j, μ.real (J ⁻¹' {j}) = Z i j)
    (hlaw' : ∀ j, μ.real (J' ⁻¹' {j}) = Z i' j) :
    ∫ ω, (((J ω : Finset (Fin m ⊕ Fin m)) ∩ J' ω).card : ℝ) / m ∂μ =
      ibdRelationshipMatrix Z i i' := by
  classical
  have hmeas (j j' : genotypeClasses m) : MeasurableSet (J ⁻¹' {j} ∩ J' ⁻¹' {j'}) :=
    (hJ (measurableSet_singleton j)).inter (hJ' (measurableSet_singleton j'))
  have hpt (ω : Ω) : (((J ω : Finset (Fin m ⊕ Fin m)) ∩ J' ω).card : ℝ) / m =
      ∑ j, ∑ j', sharedCopyMatrix m j j' * (J ⁻¹' {j} ∩ J' ⁻¹' {j'}).indicator 1 ω := by
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Pi.one_apply, mul_ite, mul_one, mul_zero, ite_and]
    simp [sharedCopyMatrix_apply]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun j' _ ↦
    ((integrable_const 1).indicator (hmeas j j')).const_mul _]
  rw [ibdRelationshipMatrix_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun j' _ ↦ ((integrable_const 1).indicator (hmeas j j')).const_mul _]
  refine sum_congr rfl fun j' _ ↦ ?_
  rw [integral_const_mul, integral_indicator_one (hmeas j j'), measureReal_def,
    hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton j)
      (measurableSet_singleton j'), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    hlaw, hlaw']
  ring

/-! ### The statement -/

/-- **Genotype classes and IBD relationship matrix of an autopolyploid full-sib family.** Let
`m ≥ 2` be even, and let two parents of ploidy `m` with distinctly labelled copies each transmit
a set of `m / 2` of their `m` copies, chosen uniformly and independently, so that the genotype of
an offspring, the set of copies it receives, has law `genotypeLaw m`. Then:

1. a parent has `m.choose (m / 2)` gametes (sets of `m / 2` of its copies); under
   `genotypeLaw m`, the set `G.toLeft` of copies that an offspring receives from the first
   parent, and the set `G.toRight` it receives from the second, equal each gamete with
   probability `1 / m.choose (m / 2)` and every other set with probability `0`; there are
   `p = m.choose (m / 2) ^ 2` genotype classes, `genotypeLaw m` gives each of them probability
   `1 / p` and every other set of copies probability `0`, and `p = 36`, `400` and `4900` for
   `m = 4`, `6` and `8`;
2. the shared-copy matrix `Π = sharedCopyMatrix m`, with `Π j j' = |j ∩ j'| / m`, has
   `Π j j = 1`, every entry `Π j j'` equals `k / m` for a natural number `k ≤ m`, `Π` is positive
   semidefinite, and `Π j j' = (1_j ⬝ᵥ 1_j') / m` for the `0`–`1` indicators `1_j` of the copies
   in the genotype classes `j`;
3. for every real matrix `Z` indexed by individuals `i` and genotype classes `j`, the IBD
   relationship matrix `G = Z * Π * Zᵀ` (`ibdRelationshipMatrix Z`) has
   `G i i' = ∑ j, ∑ j', Z i j * Z i' j' * Π j j'` and is positive semidefinite; if the entries
   of `Z` are nonnegative and every row of `Z` sums to `1`, then every entry of `G` lies in
   `[0, 1]`, and `G i i = 1` exactly when `Z i j = 1` for some `j`; and for random genotypes `J`
   of `i` and `J'` of `i'` on a probability space, measurable and independent, with
   `P(J = j) = Z i j` and `P(J' = j) = Z i' j` for every `j`, the expected fraction
   `|J ∩ J'| / m` of the `m` copies of `i` that are IBD with copies of `i'` is `G i i'`.

The last clause needs `J` and `J'` independent, as the product `Z i j * Z i' j'` in the formula
for `G` presumes. At `i = i'` it is about two independent draws from row `Z i`, not about the
genotype of `i` paired with itself: every copy of `i` is IBD with a copy of `i`, a fraction `1`,
while for a row `Z i` of nonnegative entries summing to `1`, `G i i = 1` only when some
`Z i j = 1`.

da Silva Pereira et al. (2020), section "QTL mapping analyses" and its subsection "REMIM model and
hypothesis testing", count the gametes and the genotype classes, define `Π` and `G`, and give the
formula for the entries of `G` and their range `[0, 1]`. -/
theorem genotypeClasses_and_ibdRelationshipMatrix (hm : Even m) (hm2 : 2 ≤ m) :
    ((univ.powersetCard (m / 2) : Finset (Finset (Fin m))).card = m.choose (m / 2) ∧
      (∀ s, (genotypeLaw m).map Finset.toLeft s =
        if s.card = m / 2 then ((m.choose (m / 2) : ℕ) : ℝ≥0∞)⁻¹ else 0) ∧
      (∀ t, (genotypeLaw m).map Finset.toRight t =
        if t.card = m / 2 then ((m.choose (m / 2) : ℕ) : ℝ≥0∞)⁻¹ else 0) ∧
      (genotypeClasses m).card = m.choose (m / 2) ^ 2 ∧
      (∀ G, genotypeLaw m G =
        if G ∈ genotypeClasses m then ((m.choose (m / 2) ^ 2 : ℕ) : ℝ≥0∞)⁻¹ else 0) ∧
      (genotypeClasses 4).card = 36 ∧ (genotypeClasses 6).card = 400 ∧
      (genotypeClasses 8).card = 4900) ∧
    ((∀ j, sharedCopyMatrix m j j = 1) ∧
      (∀ j j', ∃ k : ℕ, k ≤ m ∧ sharedCopyMatrix m j j' = k / m) ∧
      (sharedCopyMatrix m).PosSemidef ∧
      ∀ j j', sharedCopyMatrix m j j' =
        ((fun c ↦ if c ∈ (j : Finset (Fin m ⊕ Fin m)) then (1 : ℝ) else 0) ⬝ᵥ
          fun c ↦ if c ∈ (j' : Finset (Fin m ⊕ Fin m)) then 1 else 0) / m) ∧
    ∀ {ι : Type*} (Z : Matrix ι (genotypeClasses m) ℝ),
      (∀ i i', ibdRelationshipMatrix Z i i' =
        ∑ j, ∑ j', Z i j * Z i' j' * sharedCopyMatrix m j j') ∧
      (ibdRelationshipMatrix Z).PosSemidef ∧
      ((∀ i j, 0 ≤ Z i j) → (∀ i, ∑ j, Z i j = 1) →
        (∀ i i', ibdRelationshipMatrix Z i i' ∈ Set.Icc 0 1) ∧
        ∀ i, ibdRelationshipMatrix Z i i = 1 ↔ ∃ j, Z i j = 1) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (i i' : ι)
        (J J' : Ω → genotypeClasses m), Measurable J → Measurable J' → IndepFun J J' μ →
        (∀ j, μ.real (J ⁻¹' {j}) = Z i j) → (∀ j, μ.real (J' ⁻¹' {j}) = Z i' j) →
        ∫ ω, (((J ω : Finset (Fin m ⊕ Fin m)) ∩ J' ω).card : ℝ) / m ∂μ =
          ibdRelationshipMatrix Z i i' := by
  have hm0 : m ≠ 0 := by omega
  refine ⟨⟨by simp [card_powersetCard], fun s ↦ ?_, fun t ↦ ?_, card_genotypeClasses m,
    genotypeLaw_apply, card_genotypeClasses_four_six_eight⟩,
    ⟨sharedCopyMatrix_self hm hm0, exists_sharedCopyMatrix_eq, posSemidef_sharedCopyMatrix m,
      sharedCopyMatrix_eq_dotProduct⟩,
    fun Z ↦ ⟨ibdRelationshipMatrix_apply Z, posSemidef_ibdRelationshipMatrix Z,
      fun hZ0 hZ1 ↦ ⟨fun i i' ↦ ibdRelationshipMatrix_mem_Icc (hZ0 i) (hZ1 i) (hZ0 i') (hZ1 i'),
        fun i ↦ ibdRelationshipMatrix_self_eq_one_iff hm hm0 (hZ0 i) (hZ1 i)⟩,
      fun μ _ i i' J J' hJ hJ' hind hlaw hlaw' ↦
        integral_card_inter_div_eq_ibdRelationshipMatrix Z hJ hJ' hind hlaw hlaw'⟩⟩
  · rw [genotypeLaw_map_toLeft, uniformFinset_powersetCard_half_apply]
  · rw [genotypeLaw_map_toRight, uniformFinset_powersetCard_half_apply]

end Domains.Biology.StatisticalGenetics.AutopolyploidFullSibIBD
