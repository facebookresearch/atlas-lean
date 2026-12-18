/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage
public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Haldane inheritance and digital twin randomization

`WantedExt.Biology.HaldaneDigitalTwin.Sites`,
`WantedExt.Biology.HaldaneDigitalTwin.Haplotypes` and
`WantedExt.Biology.HaldaneDigitalTwin.Parents` describe the alleles and parents.
`WantedExt.Biology.HaldaneDigitalTwin.haldaneMass` defines the hidden-origin law;
`WantedExt.Biology.HaldaneDigitalTwin.outside` and
`WantedExt.Biology.HaldaneDigitalTwin.conditionalMass` describe retained alleles and replacements.
`WantedExt.Biology.HaldaneDigitalTwin.digitalTwinPValue` counts upper-tail ties.

## Main results

`WantedExt.Biology.HaldaneDigitalTwin.isValidPValue_haldaneDigitalTwin` states finite-sample
validity under the conditional inheritance, local null and independent replacement laws.

## References

S. Bates, M. Sesia, C. Sabatti, E. Candès, "Causal inference in genetic trio studies",
Proceedings of the National Academy of Sciences 117(39) (2020) 24117–24126, Eqs. 1–4,
Algorithm 1, Proposition 1, Theorem 1, and Methods ("The Haldane HMM"),
https://doi.org/10.1073/pnas.2007743117, PMCID PMC7533659.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Linkage
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped BigOperators NNReal ProbabilityTheory

namespace WantedExt.Biology.HaldaneDigitalTwin

/-- Sites, ordered separately on each chromosome. -/
abbrev Sites (c : ℕ) (p : Fin c → ℕ) := Σ chr : Fin c, Fin (p chr)

/-- Phased offspring alleles; the Boolean index selects maternal or paternal inheritance. -/
abbrev Haplotypes (n c : ℕ) (p : Fin c → ℕ) := Fin n → Bool → Sites c p → Bool

/-- The two maternal and two paternal parental haplotypes for each offspring. -/
abbrev Parents (n c : ℕ) (p : Fin c → ℕ) := Fin n → Bool → Bool → Sites c p → Bool

/-- Haldane's hidden-origin law, summed over origins, with independent mutation emissions.
The initial factor on each chromosome is `1 / 2`; a transition stays with probability
`1 - haldane d`. The products include both parental sides and all offspring. -/
noncomputable def haldaneMass (n c : ℕ) (p : Fin c → ℕ)
    (d : Sites c p → ℝ≥0) (ε : ℝ) (a : Parents n c p) (x : Haplotypes n c p) : ℝ := by
  classical
  exact ∑ u : Haplotypes n c p, ∏ i, ∏ side, ∏ j : Sites c p,
    (if j.2.val = 0 then (1 / 2 : ℝ)
      else if u i side j = u i side
        ⟨j.1, ⟨j.2.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2.isLt⟩⟩
      then 1 - haldane (d j) else haldane (d j)) *
    (if x i side j = a i side (u i side j) j then 1 - ε else ε)

/-- A canonical encoding of the retained alleles outside a group. -/
def outside (n c : ℕ) (p : Fin c → ℕ) (g : Finset (Sites c p))
    (x : Haplotypes n c p) : Haplotypes n c p :=
  fun i side j => if j ∈ g then false else x i side j

/-- The Haldane conditional mass given the retained alleles and parents.
It vanishes on incompatible alleles and on conditioning fibers of zero model mass. -/
noncomputable def conditionalMass (n c : ℕ) (p : Fin c → ℕ)
    (d : Sites c p → ℝ≥0) (ε : ℝ) (g : Finset (Sites c p))
    (a : Parents n c p) (b x : Haplotypes n c p) : ℝ := by
  classical
  exact if outside n c p g x = b then
    haldaneMass n c p d ε a x /
      (∑ z : Haplotypes n c p,
        if outside n c p g z = b then haldaneMass n c p d ε a z else 0)
    else 0

/-- The upper-tail Monte Carlo p-value, counting ties and the observed score. -/
noncomputable def digitalTwinPValue (K : ℕ) (observed : ℝ) (twins : Fin K → ℝ) : ℝ := by
  classical
  exact (1 + ((Finset.univ.filter fun k => observed ≤ twins k).card : ℝ)) /
    ((K : ℝ) + 1)

private lemma measure_finite_fibers {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ : Measure Ω) (F : Ω → I) (hF : Measurable F) (B : Set Ω) (hB : MeasurableSet B) :
    μ B = ∑ i, μ (F ⁻¹' {i} ∩ B) := by
  classical
  have hd : Pairwise (Function.onFun Disjoint fun i => F ⁻¹' {i} ∩ B) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij (hi.1.symm.trans hj.1)
  have hm : ∀ i, MeasurableSet (F ⁻¹' {i} ∩ B) :=
    fun i => (hF (measurableSet_singleton i)).inter hB
  calc μ B = μ (⋃ i, F ⁻¹' {i} ∩ B) := by congr 1; ext ω; simp
    _ = ∑ i, μ (F ⁻¹' {i} ∩ B) := by rw [measure_iUnion hd hm, tsum_fintype]

private lemma haldaneMass_nonneg (n c : ℕ) (p : Fin c → ℕ)
    (d : Sites c p → ℝ≥0) (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (a : Parents n c p) (x : Haplotypes n c p) : 0 ≤ haldaneMass n c p d ε a x := by
  classical
  unfold haldaneMass
  apply Finset.sum_nonneg
  intro u _
  apply Finset.prod_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro side _
  apply Finset.prod_nonneg
  intro j _
  apply mul_nonneg
  · have hn := haldane_nonneg (d j).coe_nonneg
    have hh := haldane_lt_half (d j)
    split_ifs <;> linarith
  · split_ifs <;> linarith [hε.1, hε.2]

private lemma conditional_atom {Ω P H : Type*} [MeasurableSpace Ω]
    [Fintype H] [DecidableEq H] [MeasurableSpace P] [MeasurableSingletonClass P]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → P) (X : Ω → H)
    (hA : Measurable A) (hX : Measurable X) (f : H → H) (hf : Measurable f)
    (w : P → H → ℝ) (hw : ∀ a x, 0 ≤ w a x)
    (hh : ∀ a x, μ {ω | A ω = a ∧ X ω = x} = μ {ω | A ω = a} * ENNReal.ofReal (w a x))
    (a : P) (b x : H) (hC : μ {ω | A ω = a ∧ f (X ω) = b} ≠ 0) :
    (μ[|{ω | A ω = a ∧ f (X ω) = b}]) {ω | X ω = x} =
      ENNReal.ofReal (if f x = b then
        w a x / (∑ z : H, if f z = b then w a z else 0) else 0) := by
  classical
  let C := {ω | A ω = a ∧ f (X ω) = b}
  let S := ∑ z : H, if f z = b then w a z else 0
  have hm : MeasurableSet C :=
    (hA (measurableSet_singleton a)).inter ((hf.comp hX) (measurableSet_singleton b))
  have hxmass (z : H) : μ (C ∩ {ω | X ω = z}) =
      μ {ω | A ω = a} * ENNReal.ofReal (if f z = b then w a z else 0) := by
    by_cases hz : f z = b
    · rw [ite_eq_left hz, ← hh a z]
      congr 1
      ext ω
      simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨ha, _⟩, hx⟩; exact ⟨ha, hx⟩
      · rintro ⟨ha, hx⟩; exact ⟨⟨ha, hx ▸ hz⟩, hx⟩
    · rw [ite_eq_right hz, ENNReal.ofReal_zero, mul_zero]
      have hempty : C ∩ {ω | X ω = z} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro ω ⟨⟨_, hfb⟩, hx⟩
        exact hz (hx ▸ hfb)
      rw [hempty, measure_empty]
  have hc : μ C = μ {ω | A ω = a} * ENNReal.ofReal S := by
    rw [measure_finite_fibers μ X hX C hm]
    simp_rw [Set.inter_comm (X ⁻¹' {_}) C]
    change (∑ z, μ (C ∩ {ω | X ω = z})) = _
    simp_rw [hxmass]
    rw [← Finset.mul_sum]
    congr 1
    exact (ENNReal.ofReal_sum_of_nonneg fun z _ => by split_ifs <;> simp [hw]).symm
  have hp : μ {ω | A ω = a} ≠ 0 := by
    intro hz
    exact hC (by change μ C = 0; rw [hc, hz, zero_mul])
  have hS : ENNReal.ofReal S ≠ 0 := by
    intro hz
    exact hC (by change μ C = 0; rw [hc, hz, mul_zero])
  have hSpos : 0 < S := ENNReal.ofReal_ne_zero_iff.mp hS
  change (μ[|C]) {ω | X ω = x} = _
  rw [cond_apply hm, hxmass, hc,
    ENNReal.mul_inv (Or.inl hp) (Or.inl (measure_ne_top μ _))]
  have halg : (μ {ω | A ω = a})⁻¹ * (ENNReal.ofReal S)⁻¹ *
      (μ {ω | A ω = a} * ENNReal.ofReal (if f x = b then w a x else 0)) =
      ENNReal.ofReal (if f x = b then w a x else 0) / ENNReal.ofReal S := by
    rw [div_eq_mul_inv]
    calc _ = ((μ {ω | A ω = a})⁻¹ * μ {ω | A ω = a}) *
        (ENNReal.ofReal (if f x = b then w a x else 0) * (ENNReal.ofReal S)⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hp (measure_ne_top μ _), one_mul]
  rw [halg]
  split_ifs
  · change ENNReal.ofReal (w a x) / ENNReal.ofReal S = ENNReal.ofReal (w a x / S)
    exact (ENNReal.ofReal_div_of_pos hSpos).symm
  · simp

private lemma count_small_ranks (m : ℕ) (s : Fin m → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (((Finset.univ.filter fun i =>
      (numBelow (fun j => -s j) (-s i) : ℝ) ≤ m * t).card : ℕ) : ℝ) ≤ m * t := by
  classical
  let good := Finset.univ.filter fun i => (numBelow (fun j => -s j) (-s i) : ℝ) ≤ m * t
  by_cases hg : good.Nonempty
  · obtain ⟨i, hi, hmin⟩ := good.exists_min_image s hg
    have hsub : good ⊆ Finset.univ.filter (fun j => -s j ≤ -s i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_le_neg_iff]
      exact hmin j hj
    have hc : (good.card : ℝ) ≤ (numBelow (fun j => -s j) (-s i) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hc.trans (Finset.mem_filter.mp hi).2
  · have hempty : good = ∅ := Finset.not_nonempty_iff_eq_empty.mp hg
    change (good.card : ℝ) ≤ m * t
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma numBelow_perm (m : ℕ) (s : Fin m → ℝ) (t : ℝ) (e : Equiv.Perm (Fin m)) :
    numBelow (fun j => s (e j)) t = numBelow s t := by
  classical
  simp only [numBelow, Finset.card_filter]
  exact Equiv.sum_comp e (fun j => if s j ≤ t then (1 : ℕ) else 0)

/-- If every coordinate `y ↦ x y j` is measurable, then the set of `y` where the number of
indices `j` with `-x y j ≤ -x y i` is at most `c` is measurable. -/
private lemma measurableSet_rank_le {Y : Type*} [MeasurableSpace Y] {m : ℕ}
    (x : Y → Fin m → ℝ) (hx : ∀ j, Measurable fun y => x y j) (i : Fin m) (c : ℝ) :
    MeasurableSet {y | (numBelow (fun j => -x y j) (-x y i) : ℝ) ≤ c} := by
  have hn := measurable_numBelow_comp (fun y j => -x y j) (fun j => (hx j).neg) (hx i).neg
  exact measurableSet_le ((measurable_of_countable fun k : ℕ => (k : ℝ)).comp hn)
    measurable_const

private lemma rank_valid_of_equal_measures {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) (i₀ : Fin m)
    (s : Ω → Fin m → ℝ) (hs : ∀ i, Measurable fun ω => s ω i)
    (heq : ∀ i t, μ {ω | (numBelow (fun j => -s ω j) (-s ω i) : ℝ) ≤ m * t} =
      μ {ω | (numBelow (fun j => -s ω j) (-s ω i₀) : ℝ) ≤ m * t}) :
    IsValidPValue μ (fun ω => (numBelow (fun j => -s ω j) (-s ω i₀) : ℝ) / m) := by
  classical
  intro t ht
  let E (i : Fin m) := {ω | (numBelow (fun j => -s ω j) (-s ω i) : ℝ) ≤ m * t}
  have hE (i : Fin m) : MeasurableSet (E i) := measurableSet_rank_le s hs i (m * t)
  have hpoint (ω : Ω) :
      (∑ i, (E i).indicator (fun _ => (1 : ENNReal)) ω) ≤ (m : ENNReal) * ENNReal.ofReal t := by
    have hc := ENNReal.ofReal_le_ofReal (count_small_ranks m (s ω) t ht.1)
    simpa only [E, Set.indicator, Set.mem_ofPred_eq, Finset.sum_boole,
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg m)] using hc
  have hsum : (m : ENNReal) * μ (E i₀) ≤ (m : ENNReal) * ENNReal.ofReal t := by
    calc (m : ENNReal) * μ (E i₀) = ∑ i : Fin m, μ (E i) := by simp [E, heq, nsmul_eq_mul]
      _ = ∫⁻ ω, ∑ i, (E i).indicator (fun _ => (1 : ENNReal)) ω ∂μ := by
        rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hE i))]
        simp only [lintegral_indicator_const (hE _), one_mul]
      _ ≤ ∫⁻ _ : Ω, (m : ENNReal) * ENNReal.ofReal t ∂μ := lintegral_mono hpoint
      _ = (m : ENNReal) * ENNReal.ofReal t := by simp
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i₀.isLt)
  have hb := (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hm)
    (by exact_mod_cast (ENNReal.natCast_ne_top m))).mp hsum
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  simpa only [div_le_iff₀ hmpos, E, mul_comm t (m : ℝ)] using hb

private lemma rank_valid_of_symmetric_fibers {Ω H Φ : Type*} [MeasurableSpace Ω]
    [Finite H] [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace Φ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) (i₀ : Fin m)
    (F : Ω → Fin m → H) (Y : Ω → Φ) (hF : Measurable F) (hY : Measurable Y)
    (T : H → Φ → ℝ) (hT : Measurable (Function.uncurry T))
    (hsym : ∀ (e : Equiv.Perm (Fin m)) (w : Fin m → H) (B : Set Φ), MeasurableSet B →
      μ {ω | F ω = w ∧ Y ω ∈ B} = μ {ω | F ω = w ∘ e ∧ Y ω ∈ B}) :
    IsValidPValue μ (fun ω =>
      (numBelow (fun j => -T (F ω j) (Y ω)) (-T (F ω i₀) (Y ω)) : ℝ) / m) := by
  classical
  let := Fintype.ofFinite H
  have hs (j : Fin m) : Measurable fun ω => T (F ω j) (Y ω) :=
    hT.comp (((measurable_pi_apply j).comp hF).prodMk hY)
  apply rank_valid_of_equal_measures μ m i₀ (fun ω j => T (F ω j) (Y ω)) hs
  intro i t
  let B (j : Fin m) (w : Fin m → H) :=
    {y | (numBelow (fun k => -T (w k) y) (-T (w j) y) : ℝ) ≤ m * t}
  have hB (j : Fin m) (w : Fin m → H) : MeasurableSet (B j w) := by
    have hTw (k : Fin m) : Measurable fun y => T (w k) y :=
      hT.comp (measurable_const.prodMk measurable_id)
    exact measurableSet_rank_le (fun y k => T (w k) y) hTw j (m * t)
  have hdecomp (j : Fin m) :
      μ {ω | (numBelow (fun k => -T (F ω k) (Y ω)) (-T (F ω j) (Y ω)) : ℝ) ≤ m * t} =
        ∑ w, μ {ω | F ω = w ∧ Y ω ∈ B j w} := by
    rw [measure_finite_fibers μ F hF _
      (measurableSet_rank_le (fun ω k => T (F ω k) (Y ω)) hs j (m * t))]
    apply Finset.sum_congr rfl
    intro w _
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hw, h⟩ <;> exact ⟨hw, by simpa [B, hw] using h⟩
  let e := Equiv.swap i₀ i
  let ew : (Fin m → H) ≃ (Fin m → H) :=
    { toFun := fun w => w ∘ e
      invFun := fun w => w ∘ e.symm
      left_inv := by intro w; ext j; simp
      right_inv := by intro w; ext j; simp }
  have hperm (w : Fin m → H) : B i w = B i₀ (ew w) := by
    ext y
    change ((numBelow (fun k => -T (w k) y) (-T (w i) y) : ℝ) ≤ m * t) ↔
      ((numBelow (fun k => -T (w (e k)) y) (-T (w (e i₀)) y) : ℝ) ≤ m * t)
    rw [numBelow_perm m (fun k => -T (w k) y) (-T (w (e i₀)) y) e]
    simp [e]
  rw [hdecomp i, hdecomp i₀]
  calc (∑ w, μ {ω | F ω = w ∧ Y ω ∈ B i w}) =
      ∑ w, μ {ω | F ω = ew w ∧ Y ω ∈ B i₀ (ew w)} := by
        apply Finset.sum_congr rfl
        intro w _
        rw [hsym e w (B i w) (hB i w), hperm w]
        rfl
    _ = ∑ w, μ {ω | F ω = w ∧ Y ω ∈ B i₀ w} :=
      Equiv.sum_comp ew (fun w => μ {ω | F ω = w ∧ Y ω ∈ B i₀ w})

private lemma digitalTwinPValue_eq_rank (K : ℕ) (observed : ℝ) (twins : Fin K → ℝ) :
    digitalTwinPValue K observed twins =
      (numBelow (fun j : Fin (K + 1) => -(Fin.cons (α := fun _ => ℝ) observed twins j))
        (-observed) : ℝ) / ((K : ℝ) + 1) := by
  classical
  simp only [digitalTwinPValue, numBelow, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, neg_le_neg_iff, le_refl, ite_true, Nat.cast_add, Nat.cast_one]

/-- Under the local null, the Haldane digital twin test is valid in finite samples for
any measurable statistic. `μ` is the joint experiment, including all replacement randomness.
`h_haldane` specifies the conditional inheritance law; its hidden-path factorization gives
fair initial origins, the Markov transitions, independent mutation emissions, and independent
maternal and paternal inheritance conditional on the parents. `h_twins` specifies independent
conditional draws from that same law, independent of the observed alleles and phenotype.

On each finite fiber of `(X_{-g}, A)`, `h_null` is the local conditional-independence null:
the full `X` and `X_g` carry the same information there. An arbitrary site group includes any
block of a partition. The measurable phenotype space and ambient probability space are
unrestricted. Nonnegative map distances and `ε ∈ [0, 1]` express the probability parameters.
The parents `A`, the alleles `X`, the phenotype `Y` and each twin `twins k` are measurable.

The transmission disequilibrium test is the instance with `Φ = Fin n → ℝ`, `g` the whole
chromosome containing `j`, and `T x y = transmissionScore n c p j x y`. Its p-value is the
same finite-`K` digital twin output; exactness refers to finite-sample calibration.

Source: S. Bates, M. Sesia, C. Sabatti and E. Candès, “Causal inference in genetic trio
studies”, PNAS 117(39) (2020), 24117–24126, Eqs. 1–4, Algorithm 1, Proposition 1,
Theorem 1 and Methods (“The Haldane HMM”), https://doi.org/10.1073/pnas.2007743117. -/
public theorem isValidPValue_haldaneDigitalTwin
    (n c K : ℕ) (p : Fin c → ℕ) (d : Sites c p → ℝ≥0)
    (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1) (g : Finset (Sites c p))
    {Ω Φ : Type*} [MeasurableSpace Ω] [MeasurableSpace Φ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Parents n c p) (X : Ω → Haplotypes n c p) (Y : Ω → Φ)
    (twins : Fin K → Ω → Haplotypes n c p)
    (hA : Measurable A) (hX : Measurable X) (hY : Measurable Y)
    (h_measurable_twins : ∀ k, Measurable (twins k))
    (h_haldane : ∀ (a : Parents n c p) (x : Haplotypes n c p),
      μ {ω | A ω = a ∧ X ω = x} =
        μ {ω | A ω = a} * ENNReal.ofReal (haldaneMass n c p d ε a x))
    (h_null : ∀ (a : Parents n c p) (b : Haplotypes n c p),
      IndepFun X Y (μ[|{ω | A ω = a ∧ outside n c p g (X ω) = b}]))
    (h_twins : ∀ (a : Parents n c p) (b x : Haplotypes n c p)
      (z : Fin K → Haplotypes n c p) (B : Set Φ), MeasurableSet B →
      μ {ω | A ω = a ∧ outside n c p g (X ω) = b ∧ X ω = x ∧ Y ω ∈ B ∧
        (fun k => twins k ω) = z} =
      μ {ω | A ω = a ∧ outside n c p g (X ω) = b ∧ X ω = x ∧ Y ω ∈ B} *
        ∏ k, ENNReal.ofReal (conditionalMass n c p d ε g a b (z k)))
    (T : Haplotypes n c p → Φ → ℝ) (hT : Measurable (Function.uncurry T)) :
    IsValidPValue μ (fun ω => digitalTwinPValue K (T (X ω) (Y ω))
      (fun k => T (twins k ω) (Y ω)))
    := by
  classical
  let H := Haplotypes n c p
  let f := outside n c p g
  have hf : Measurable f := measurable_of_countable f
  have hbase (a : Parents n c p) (b x : H) (B : Set Φ) (hB : MeasurableSet B) :
      μ {ω | A ω = a ∧ f (X ω) = b ∧ X ω = x ∧ Y ω ∈ B} =
        μ {ω | A ω = a ∧ f (X ω) = b ∧ Y ω ∈ B} *
          ENNReal.ofReal (conditionalMass n c p d ε g a b x) := by
    let C := {ω | A ω = a ∧ f (X ω) = b}
    have hm : MeasurableSet C :=
      (hA (measurableSet_singleton a)).inter ((hf.comp hX) (measurableSet_singleton b))
    by_cases hC : μ C = 0
    · have h₁ : μ {ω | A ω = a ∧ f (X ω) = b ∧ X ω = x ∧ Y ω ∈ B} = 0 :=
        measure_mono_null (t := C) (fun ω hω => ⟨hω.1, hω.2.1⟩) hC
      have h₂ : μ {ω | A ω = a ∧ f (X ω) = b ∧ Y ω ∈ B} = 0 :=
        measure_mono_null (t := C) (fun ω hω => ⟨hω.1, hω.2.1⟩) hC
      rw [h₁, h₂, zero_mul]
    · have hxlaw : (μ[|C]) {ω | X ω = x} =
          ENNReal.ofReal (conditionalMass n c p d ε g a b x) := by
        simpa only [conditionalMass, f, C] using
          conditional_atom μ A X hA hX f hf (haldaneMass n c p d ε)
            (haldaneMass_nonneg n c p d ε hε) h_haldane a b x hC
      have hind : (μ[|C]) {ω | X ω = x ∧ Y ω ∈ B} =
          (μ[|C]) {ω | X ω = x} * (μ[|C]) {ω | Y ω ∈ B} :=
        (h_null a b).measure_inter_preimage_eq_mul {x} B (measurableSet_singleton x) hB
      calc μ {ω | A ω = a ∧ f (X ω) = b ∧ X ω = x ∧ Y ω ∈ B} =
            (μ[|C]) {ω | X ω = x ∧ Y ω ∈ B} * μ C := by
              rw [cond_mul_eq_inter hm]
              congr 1
              ext ω
              simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
        _ = ((μ[|C]) {ω | Y ω ∈ B} * μ C) *
            ENNReal.ofReal (conditionalMass n c p d ε g a b x) := by
              rw [hind, hxlaw]
              ac_rfl
        _ = _ := by
          have hset : C ∩ {ω | Y ω ∈ B} =
              {ω | A ω = a ∧ f (X ω) = b ∧ Y ω ∈ B} := by
            ext ω
            simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
          rw [cond_mul_eq_inter hm, hset]
  let F : Ω → Fin (K + 1) → H := fun ω => Fin.cons (X ω) (fun k => twins k ω)
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [F] using hX
    · simpa [F] using h_measurable_twins k
  have hjoint (a : Parents n c p) (b : H) (w : Fin (K + 1) → H)
      (B : Set Φ) (hB : MeasurableSet B) :
      μ {ω | A ω = a ∧ f (X ω) = b ∧ F ω = w ∧ Y ω ∈ B} =
        μ {ω | A ω = a ∧ f (X ω) = b ∧ Y ω ∈ B} *
          ∏ j, ENNReal.ofReal (conditionalMass n c p d ε g a b (w j)) := by
    have hset : {ω | A ω = a ∧ f (X ω) = b ∧ F ω = w ∧ Y ω ∈ B} =
        {ω | A ω = a ∧ f (X ω) = b ∧ X ω = w 0 ∧ Y ω ∈ B ∧
          (fun k => twins k ω) = Fin.tail w} := by
      ext ω
      rw [← Fin.cons_self_tail w]
      simp only [F, Fin.cons_inj, Set.mem_ofPred_eq]
      tauto
    rw [hset, h_twins a b (w 0) (Fin.tail w) B hB, hbase a b (w 0) B hB,
      Fin.prod_univ_succ, mul_assoc]
    rfl
  let L : Ω → Parents n c p × H := fun ω => (A ω, f (X ω))
  have hL : Measurable L := hA.prodMk (hf.comp hX)
  have hsym (e : Equiv.Perm (Fin (K + 1))) (w : Fin (K + 1) → H)
      (B : Set Φ) (hB : MeasurableSet B) :
      μ {ω | F ω = w ∧ Y ω ∈ B} = μ {ω | F ω = w ∘ e ∧ Y ω ∈ B} := by
    have hm (v : Fin (K + 1) → H) : MeasurableSet {ω | F ω = v ∧ Y ω ∈ B} :=
      (hF (measurableSet_singleton v)).inter (hY hB)
    rw [measure_finite_fibers μ L hL _ (hm w),
      measure_finite_fibers μ L hL _ (hm (w ∘ e))]
    apply Finset.sum_congr rfl
    intro ab _
    have hset (v : Fin (K + 1) → H) : L ⁻¹' {ab} ∩ {ω | F ω = v ∧ Y ω ∈ B} =
        {ω | A ω = ab.1 ∧ f (X ω) = ab.2 ∧ F ω = v ∧ Y ω ∈ B} := by
      ext ω
      simp only [L, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Prod.ext_iff, Set.mem_ofPred_eq, and_assoc]
    rw [hset, hset, hjoint ab.1 ab.2 w B hB, hjoint ab.1 ab.2 (w ∘ e) B hB]
    congr 1
    exact (Equiv.prod_comp e (fun j =>
      ENNReal.ofReal (conditionalMass n c p d ε g ab.1 ab.2 (w j)))).symm
  have hv := rank_valid_of_symmetric_fibers μ (K + 1) 0 F Y hF hY T hT hsym
  have heq (ω : Ω) : (fun j => T (F ω j) (Y ω)) =
      Fin.cons (T (X ω) (Y ω)) (fun k => T (twins k ω) (Y ω)) := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [F]
  have heqfun : (fun ω => digitalTwinPValue K (T (X ω) (Y ω))
      (fun k => T (twins k ω) (Y ω))) =
      (fun ω => (numBelow (fun j => -T (F ω j) (Y ω)) (-T (F ω 0) (Y ω)) : ℝ) /
        ((K + 1 : ℕ) : ℝ)) := by
    funext ω
    rw [digitalTwinPValue_eq_rank, ← heq ω]
    simp only [F, Fin.cons_zero, Nat.cast_add, Nat.cast_one]
  rw [heqfun]
  exact hv

end WantedExt.Biology.HaldaneDigitalTwin
