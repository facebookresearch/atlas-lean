/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.CardEmbedding
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repeat probabilities for finite i.i.d. samples

The law of `k` independent samples from a finite PMF is a PMF on functions from `Fin k`.
Distinct outcomes are the injective functions; a repeat is the complementary event. The uniform
case counts embeddings and gives the exact distinctness probability, including the empty sample
and the case of more draws than available values. Pairwise transfers to the uniform weights can
only increase the distinctness probability.
-/

public section

open scoped BigOperators ENNReal

namespace PMF

section

variable {α : Type*} [Fintype α]

/-- The distribution of `k` independent draws from the probability mass function `p`. -/
noncomputable def iidTuple (p : PMF α) (k : ℕ) : PMF (Fin k → α) :=
  ofFintype (fun x => ∏ i, p (x i)) (by
    have hp : ∑ a, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    rw [← Fintype.sum_pow, hp, one_pow])

/-- The mass of a specified tuple is the product of its coordinate masses. -/
@[simp] theorem iidTuple_apply (p : PMF α) (k : ℕ) (x : Fin k → α) :
    p.iidTuple k x = ∏ i, p (x i) := by rw [iidTuple, ofFintype_apply]

/-- The probability that all `k` independent draws from `p` differ. -/
noncomputable def iidDistinctProbability (p : PMF α) (k : ℕ) : ℝ≥0∞ :=
  (p.iidTuple k).toOuterMeasure {x | Function.Injective x}

/-- The probability of equal values at two distinct positions among the `k` draws from `p`. -/
noncomputable def iidRepeatProbability (p : PMF α) (k : ℕ) : ℝ≥0∞ :=
  (p.iidTuple k).toOuterMeasure {x | ¬ Function.Injective x}

open scoped Classical in
/-- Distinctness probability sums the products of masses over injective tuples. -/
theorem iidDistinctProbability_eq_sum (p : PMF α) (k : ℕ) :
    p.iidDistinctProbability k =
      ∑ x ∈ Finset.univ.filter (fun x : Fin k → α => Function.Injective x), ∏ i, p (x i) := by
  classical
  rw [iidDistinctProbability, toOuterMeasure_apply_fintype, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Function.Injective x <;> simp [Set.indicator, hx]

/-- Distinct and repeated outcomes partition the probability of all tuples. -/
theorem iidDistinctProbability_add_iidRepeatProbability (p : PMF α) (k : ℕ) :
    p.iidDistinctProbability k + p.iidRepeatProbability k = 1 := by
  classical
  simp only [iidDistinctProbability, iidRepeatProbability, toOuterMeasure_apply_fintype,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ x, p.iidTuple k x := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : Function.Injective x <;> simp [Set.indicator, hx]
    _ = 1 := by simpa only [tsum_fintype] using (p.iidTuple k).tsum_coe

/-- The probability of a repeat is one minus the probability of all distinct draws. -/
theorem iidRepeatProbability_eq_one_sub (p : PMF α) (k : ℕ) :
    p.iidRepeatProbability k = 1 - p.iidDistinctProbability k :=
  ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top
    ((add_comm _ _).trans (p.iidDistinctProbability_add_iidRepeatProbability k))

/-- Independent uniform draws from a nonempty finite type are uniform on the tuple type. -/
theorem iidTuple_uniformFintype (α : Type*) [Fintype α] [Nonempty α] (k : ℕ) :
    (uniformFintype α).iidTuple k = uniformFintype (Fin k → α) := by
  ext x
  simp only [iidTuple_apply, uniformFintype_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_pi_const, Nat.cast_pow, ENNReal.inv_pow]

/-- For uniform draws, the distinctness probability is the falling factorial divided by `n^k`,
where `n` is the number of values that can be drawn. -/
theorem iidDistinctProbability_uniformFintype (α : Type*) [Fintype α] [Nonempty α] (k : ℕ) :
    (uniformFintype α).iidDistinctProbability k =
      ((Fintype.card α).descFactorial k : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ^ k := by
  classical
  have hc : Fintype.card {x : Fin k → α // Function.Injective x} =
      (Fintype.card α).descFactorial k := by
    rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin]
  rw [iidDistinctProbability, iidTuple_uniformFintype, toOuterMeasure_uniformFintype_apply]
  change (Fintype.card {x : Fin k → α // Function.Injective x} : ℝ≥0∞) /
    (Fintype.card (Fin k → α) : ℝ≥0∞) = _
  rw [hc, Fintype.card_pi_const, Nat.cast_pow]

end

section

variable {α : Type*}

open Finset in
/-- The degree-`k` elementary symmetric sum of the weights on `s`. -/
private noncomputable def symmetricWeightSum (s : Finset α) (k : ℕ) (w : α → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i

private theorem symmetricWeightSum_zero (s : Finset α) (w : α → ℝ) :
    symmetricWeightSum s 0 w = 1 := by simp [symmetricWeightSum]

open Finset in
private theorem symmetricWeightSum_insert [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∉ s) (k : ℕ) (w : α → ℝ) :
    symmetricWeightSum (insert a s) (k + 1) w =
      symmetricWeightSum s (k + 1) w + w a * symmetricWeightSum s k w := by
  have hn (t : Finset α) (ht : t ∈ s.powersetCard k) : a ∉ t :=
    fun hat => ha ((mem_powersetCard.mp ht).1 hat)
  have hd : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
    refine disjoint_left.mpr fun t ht hu => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp hu
    exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))
  have hi : Set.InjOn (insert a) ↑(s.powersetCard k) :=
    insert_erase_invOn.2.injOn.mono fun t ht => hn t ht
  rw [symmetricWeightSum, powersetCard_succ_insert ha, sum_union hd, sum_image hi,
    symmetricWeightSum, symmetricWeightSum, mul_sum]
  congr 1
  exact sum_congr rfl fun t ht => prod_insert (hn t ht)

open Finset in
/-- Redistributing two weights while preserving their sum and increasing their product cannot
lower an elementary symmetric sum. The other weights are unchanged and nonnegative. -/
private theorem symmetricWeightSum_le_of_transfer [DecidableEq α] {s : Finset α} {a b : α}
    (ha : a ∉ insert b s) (hb : b ∉ s) (k : ℕ) {w v : α → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, v i = w i)
    (hs : w a + w b = v a + v b) (hp : w a * w b ≤ v a * v b) :
    symmetricWeightSum (insert a (insert b s)) k w ≤
      symmetricWeightSum (insert a (insert b s)) k v := by
  have he (j : ℕ) : symmetricWeightSum s j v = symmetricWeightSum s j w := by
    exact sum_congr rfl fun t ht => prod_congr rfl fun i hi => hv i ((mem_powersetCard.mp ht).1 hi)
  have hnonneg (j : ℕ) : 0 ≤ symmetricWeightSum s j w := by
    exact sum_nonneg fun t ht => prod_nonneg fun i hi => hw i ((mem_powersetCard.mp ht).1 hi)
  match k with
  | 0 => simp only [symmetricWeightSum_zero, le_refl]
  | 1 =>
    simp only [symmetricWeightSum_insert ha, symmetricWeightSum_insert hb, he,
      symmetricWeightSum_zero, mul_one]
    linarith only [hs]
  | j + 2 =>
    simp only [symmetricWeightSum_insert ha, symmetricWeightSum_insert hb, he]
    calc
      _ = symmetricWeightSum s (j + 2) w + (w a + w b) * symmetricWeightSum s (j + 1) w +
          (w a * w b) * symmetricWeightSum s j w := by ring
      _ ≤ symmetricWeightSum s (j + 2) w + (v a + v b) * symmetricWeightSum s (j + 1) w +
          (v a * v b) * symmetricWeightSum s j w := by
        rw [hs]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hp (hnonneg j)) _
      _ = _ := by ring

variable [Fintype α] in
open Finset in
/-- Moving a below-average and an above-average weight towards the overall mean preserves
normalization and increases their product. At least one of the two reaches the mean, so induction
on the number of weights different from the mean proves the bound. -/
private theorem symmetricWeightSum_le_uniform [Nonempty α] (k : ℕ) (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    symmetricWeightSum univ k w ≤
      symmetricWeightSum univ k (fun _ : α => (Fintype.card α : ℝ)⁻¹) := by
  classical
  let c := (Fintype.card α : ℝ)⁻¹
  have hcpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hcsum : ∑ _i : α, c = 1 := by
    simp [c, nsmul_eq_mul, hcpos.ne']
  generalize hn : (univ.filter fun i => w i ≠ c).card = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hconst : ∀ i, w i = c
    · rw [show w = fun _ => c from funext hconst]
    push Not at hconst
    obtain ⟨i, hi⟩ := hconst
    have hzero : ∑ i, (w i - c) = 0 := by rw [sum_sub_distrib, hs, hcsum, sub_self]
    have hex : ∃ i ∈ (univ : Finset α), w i - c ≠ 0 :=
      ⟨i, mem_univ i, sub_ne_zero.mpr hi⟩
    obtain ⟨a, _, ha⟩ := exists_neg_of_sum_zero_of_exists_nonzero _ hzero hex
    obtain ⟨b, _, hb⟩ := exists_pos_of_sum_zero_of_exists_nonzero _ hzero hex
    have ha' : w a < c := sub_neg.mp ha
    have hb' : c < w b := sub_pos.mp hb
    have hab : a ≠ b := fun h => (ha'.trans hb').ne (congrArg w h)
    let ε := min (c - w a) (w b - c)
    have hε : 0 ≤ ε := le_min (sub_nonneg.mpr ha'.le) (sub_nonneg.mpr hb'.le)
    have hεa : ε ≤ c - w a := min_le_left _ _
    have hεb : ε ≤ w b - c := min_le_right _ _
    let v := Function.update (Function.update w a (w a + ε)) b (w b - ε)
    have hva : v a = w a + ε := by simp [v, hab]
    have hvb : v b = w b - ε := by simp [v]
    have hve (i : α) (hia : i ≠ a) (hib : i ≠ b) : v i = w i := by simp [v, hia, hib]
    have hc : 0 ≤ c := inv_nonneg.mpr hcpos.le
    have hv (i : α) : 0 ≤ v i := by
      by_cases hia : i = a
      · rw [hia, hva]; linarith only [hw a, hε]
      by_cases hib : i = b
      · rw [hib, hvb]; linarith only [hεb, hc]
      rw [hve i hia hib]
      exact hw i
    have hpair : w a + w b = v a + v b := by rw [hva, hvb]; ring
    have hprod : w a * w b ≤ v a * v b := by
      rw [hva, hvb]
      nlinarith only [mul_nonneg hε (show 0 ≤ w b - w a - ε by linarith only [ha', hεb])]
    let s := ((univ : Finset α).erase a).erase b
    have hbin : b ∈ (univ : Finset α).erase a := by simp [hab.symm]
    have hbas : b ∉ s := notMem_erase _ _
    have hSb : insert b s = univ.erase a := insert_erase hbin
    have hS : insert a (insert b s) = univ := by rw [hSb, insert_erase (mem_univ a)]
    have hane : a ∉ insert b s := by rw [hSb]; exact notMem_erase _ _
    have hrest (i : α) (hi : i ∈ s) : v i = w i :=
      hve i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
    have hsum : ∑ i, v i = 1 := by
      rw [← hs, ← hS, sum_insert hane, sum_insert hbas, sum_insert hane, sum_insert hbas,
        sum_congr rfl hrest, ← add_assoc, ← add_assoc, hpair]
    have hgain := symmetricWeightSum_le_of_transfer hane hbas k (fun i _ => hw i) hrest hpair hprod
    rw [hS] at hgain
    have hsub : (univ.filter fun i => v i ≠ c) ⊆ (univ.filter fun i => w i ≠ c) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_cases hia : i = a
      · exact hia ▸ ha'.ne
      by_cases hib : i = b
      · exact hib ▸ hb'.ne'
      simpa only [hve i hia hib] using hi
    have hfixed : v a = c ∨ v b = c := by
      rcases le_total (c - w a) (w b - c) with h | h
      · left; rw [hva, show ε = c - w a from min_eq_left h]; ring
      · right; rw [hvb, show ε = w b - c from min_eq_right h]; ring
    have hne : (univ.filter fun i => v i ≠ c) ≠ (univ.filter fun i => w i ≠ c) := by
      intro heq
      rcases hfixed with h | h
      · have hm : a ∈ univ.filter (fun i => w i ≠ c) := by simp [ha'.ne]
        rw [← heq] at hm
        exact (mem_filter.mp hm).2 h
      · have hm : b ∈ univ.filter (fun i => w i ≠ c) := by simp [hb'.ne']
        rw [← heq] at hm
        exact (mem_filter.mp hm).2 h
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    rw [hn] at hlt
    exact hgain.trans (ih _ hlt v hv hsum rfl)

open Finset in
/-- The injective tuples with image `t` are exactly the orderings of `t`. -/
private noncomputable def injectiveTupleFiberEquiv [DecidableEq α] (k : ℕ) (t : Finset α) :
    {x : Fin k → α // Function.Injective x ∧ univ.image x = t} ≃ (Fin k ≃ ↥t) where
  toFun x := Equiv.ofBijective (fun i => ⟨x.val i,
    (congrArg (fun u => x.val i ∈ u) x.prop.2).mp (mem_image_of_mem _ (mem_univ i))⟩)
    ⟨fun _ _ he => x.prop.1 (congrArg Subtype.val he), fun a => by
      have ha : a.val ∈ univ.image x.val := x.prop.2.symm ▸ a.prop
      obtain ⟨i, _, hi⟩ := mem_image.mp ha
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun e := ⟨fun i => e i, Subtype.val_injective.comp e.injective, by
    ext a
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).prop,
      fun ha => ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)⟩⟩⟩
  left_inv _ := rfl
  right_inv e := Equiv.ext fun i => Subtype.ext (show (e i : α) = e i from rfl)

variable [Fintype α] in
open Finset in
/-- **Distinct draws grouped by their image.** For $k$ independent draws from a common law on a
finite set, the probability of no repeat is $k!$ times the sum over $k$-element subsets of the
product of their atom masses.

Source: elementary finite-tuple count; cf. the squarefree sums in Frieze and Karoński,
[§21.2, Thm. 21.8, p. 487](https://www.math.cmu.edu/~af1p/Book.pdf#page=497). -/
theorem toReal_iidDistinctProbability (p : PMF α) (k : ℕ) :
    (p.iidDistinctProbability k).toReal =
      (k.factorial : ℝ) * ∑ t ∈ (univ : Finset α).powersetCard k, ∏ i ∈ t, (p i).toReal := by
  change _ = (k.factorial : ℝ) * symmetricWeightSum univ k (fun i => (p i).toReal)
  classical
  rw [iidDistinctProbability_eq_sum,
    ENNReal.toReal_sum (fun x _ => ENNReal.prod_ne_top fun i _ => p.apply_ne_top (x i))]
  simp_rw [ENNReal.toReal_prod]
  rw [← sum_fiberwise_of_maps_to (t := univ.powersetCard k) (g := fun x => univ.image x)
    (fun x hx => mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_image_of_injective _ (mem_filter.mp hx).2, card_univ, Fintype.card_fin]⟩)]
  rw [symmetricWeightSum, mul_sum]
  apply sum_congr rfl
  intro t ht
  have hcard : t.card = k := (mem_powersetCard.mp ht).2
  have htup (x : Fin k → α) (hx : x ∈ (univ.filter fun x => Function.Injective x).filter
      (fun x => univ.image x = t)) : ∏ i, (p (x i)).toReal = ∏ a ∈ t, (p a).toReal := by
    obtain ⟨hxinj, hxt⟩ := mem_filter.mp hx
    rw [← hxt, prod_image (mem_filter.mp hxinj).2.injOn]
  rw [sum_congr rfl htup, sum_const, nsmul_eq_mul]
  congr 2
  let e := injectiveTupleFiberEquiv k t
  let et : ↥t ≃ Fin k := Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans hcard)
  have hcount := Fintype.card_congr (e.trans (Equiv.equivCongr (Equiv.refl (Fin k)) et))
  rw [Fintype.card_perm, Fintype.card_fin] at hcount
  let f := (univ.filter fun x : Fin k → α => Function.Injective x).filter
    (fun x => univ.image x = t)
  have ef : {x : Fin k → α // Function.Injective x ∧ univ.image x = t} ≃ ↥f :=
    Equiv.subtypeEquivRight fun _ => by simp [f]
  have hf := (Fintype.card_congr ef).trans (Fintype.card_coe f)
  exact_mod_cast hf.symm.trans hcount

end

/-- For `k` independent draws from a law on a nonempty finite alphabet of size `n`, the probability
of all draws being distinct is at most `n.descFactorial k / n^k`. The empty sample is distinct, and
the bound is zero for `k > n`. The uniform law attains the bound and minimizes the probability
of a repeat.

See Boneh and Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (January 2023),
§B.1, proof of Corollary B.2, for the two-coordinate transfer argument. -/
theorem iidRepeatProbability_uniform_minimizes (α : Type*) [Fintype α] [Nonempty α]
    (p : PMF α) (k : ℕ) :
    p.iidDistinctProbability k ≤
        ((Fintype.card α).descFactorial k : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ^ k ∧
      (uniformFintype α).iidDistinctProbability k =
        ((Fintype.card α).descFactorial k : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ^ k ∧
      (uniformFintype α).iidRepeatProbability k ≤ p.iidRepeatProbability k := by
  have hfinite (q : PMF α) : q.iidDistinctProbability k ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    rw [← q.iidDistinctProbability_add_iidRepeatProbability k]
    exact le_self_add
  have hle : p.iidDistinctProbability k ≤ (uniformFintype α).iidDistinctProbability k := by
    apply (ENNReal.toReal_le_toReal (hfinite p) (hfinite (uniformFintype α))).mp
    rw [toReal_iidDistinctProbability, toReal_iidDistinctProbability]
    simp only [uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    refine mul_le_mul_of_nonneg_left
      (symmetricWeightSum_le_uniform k _ (fun _ => ENNReal.toReal_nonneg) ?_) (Nat.cast_nonneg _)
    rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)]
    have hp : ∑ a, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    rw [hp, ENNReal.toReal_one]
  have hcount := iidDistinctProbability_uniformFintype α k
  refine ⟨hle.trans_eq hcount, hcount, ?_⟩
  rw [iidRepeatProbability_eq_one_sub, iidRepeatProbability_eq_one_sub]
  exact tsub_le_tsub_left hle 1

end PMF
