/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDRight
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Probability.Distributions.Gamma

/-!
# Discounted merger histories on a subsample

For positive population size `N` and threshold `w`, two pairs sharing one label both have
spanning hits with probability at most `24/(Nw)²`. For a four-label subsample, the joint
probability of tracking its root and observing both hits is at most `288/(Nw)³`.
For disjoint pairs and nonnegative arguments `z` and `v`, the joint Laplace transform of
the pair times restricted to the two-cherry event is `1/((3+z)*(3+v))`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

namespace Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD.Spanning

variable {n : ℕ}

private def factor (c : ℕ → RankedHistory n → ℝ) (j : ℕ) (h : RankedHistory n) : ℝ :=
  rateAfter n j / (rateAfter n j + c j h)

private def weight (c : ℕ → RankedHistory n → ℝ) (t : ℕ) (h : RankedHistory n) : ℝ :=
  ∏ j ∈ range t, factor c j h

-- Integrating an epoch first leaves rate/(rate+cost). States may include all earlier mergers.
private theorem discounted_history_bound (c H : ℕ → RankedHistory n → ℝ)
    (hc : ∀ j, DependsBefore (c j) j) (h0 : ∀ j h, 0 ≤ c j h)
    (hstep : ∀ j (hj : j < n - 1) h,
      ∑ x : LineagePair (n - j), H (j + 1) (Function.update h ⟨j, hj⟩ x) ≤
        (rateAfter n j + c j h) * H j h) :
    ∑ h, weight c (n - 1) h * H (n - 1) h ≤ ∑ h, H 0 h := by
  have aux (t) (ht : t ≤ n - 1) : ∑ h, weight c t h * H t h ≤ ∑ h, H 0 h := by
    induction t with
    | zero => simp [weight]
    | succ j ih =>
      have hj : j < n - 1 := by omega
      let q := rateAfter n j
      have hq : 0 < q := rateAfter_pos hj
      have hw (h : RankedHistory n) : 0 ≤ weight c j h := by
        apply Finset.prod_nonneg
        intro k hk
        have hk' : k < n - 1 := (mem_range.mp hk).trans hj
        exact div_nonneg (rateAfter_pos hk').le (add_nonneg (rateAfter_pos hk').le (h0 k h))
      refine le_trans ((mul_le_mul_iff_left₀ hq).mp ?_) (ih hj.le)
      rw [show (∑ h, weight c (j + 1) h * H (j + 1) h) * q = _ from
        sum_mul_card_eq_sum_update (fun h => weight c (j + 1) h * H (j + 1) h)
          ⟨j, hj⟩, Finset.sum_mul]
      apply sum_le_sum
      intro h _
      have hwupdate (x : LineagePair (n - j)) :
          weight c (j + 1) (Function.update h ⟨j, hj⟩ x) = weight c j h * factor c j h := by
        rw [weight, prod_range_succ]
        congr 1
        · refine prod_congr rfl fun k hk => ?_
          simp only [factor, hc k h ⟨j, hj⟩ x (mem_range.mp hk).le]
        · simp only [factor, hc j h ⟨j, hj⟩ x le_rfl]
      simp_rw [hwupdate, ← Finset.mul_sum]
      have hd := add_pos_of_pos_of_nonneg hq (h0 j h)
      calc _ ≤ (weight c j h * factor c j h) * ((q + c j h) * H j h) :=
             mul_le_mul_of_nonneg_left (hstep j hj h) (mul_nonneg (hw h) (div_nonneg hq.le hd.le))
           _ = _ := by change (weight c j h * (q / (q + c j h))) * _ = _; field_simp
  exact aux _ le_rfl

private def loc (t : ℕ) (h : RankedHistory n) : Fin n → ℕ :=
  if ht : t ≤ n - 1 then (blocksAfter_spec h ht).2.choose else fun _ => 0

private theorem loc_spec {t : ℕ} (ht : t ≤ n - 1) (h : RankedHistory n) :
    IsBlockPartition (blocksAfter h t) (loc t h) := by
  simpa [loc, ht] using (blocksAfter_spec h ht).2.choose_spec

private theorem pos_unique {bs : List (Finset (Fin n))} {p q : Fin n → ℕ}
    (hp : IsBlockPartition bs p) (hq : IsBlockPartition bs q) : p = q := by
  funext a
  exact ((hq a).2 _ (hp a).1).mp (((hp a).2 _ (hp a).1).mpr rfl)

private theorem loc_update {t : ℕ} (h : RankedHistory n) (j : Fin (n - 1))
    (x : LineagePair (n - j)) (ht : t ≤ j) : loc t (Function.update h j x) = loc t h := by
  apply pos_unique (bs := blocksAfter h t) _ (loc_spec (by omega) h)
  have eqbs : blocksAfter (Function.update h j x) t = blocksAfter h t :=
    blocksAfter_congr fun i hi => Function.update_of_ne (fun hij => by subst j; omega) _ _
  exact eqbs ▸ loc_spec (by omega) (Function.update h j x)

private theorem loc_succ {t : ℕ} (ht : t < n - 1) (h : RankedHistory n) (x : LineagePair (n - t)) :
    loc (t + 1) (Function.update h ⟨t, ht⟩ x) = mergeIdx (pairLo x) (pairHi x) ∘ loc t h := by
  let h' := Function.update h ⟨t, ht⟩ x
  apply pos_unique (loc_spec (show t + 1 ≤ n - 1 by omega) h')
  have he : h' ⟨t, ht⟩ = x := Function.update_self ..
  rw [blocksAfter_succ h' ht, he, ← loc_update h ⟨t, ht⟩ x le_rfl]
  exact isBlockPartition_mergeBlocks (loc_spec ht.le h') (pairLo_lt_pairHi x).1
    (by rw [(blocksAfter_spec h' ht.le).1]; exact (pairLo_lt_pairHi x).2)

private theorem merged_card {x y : ℕ} (hxy : x < y) (B : Finset ℕ) :
    (B.image (mergeIdx x y)).card = if x ∈ B ∧ y ∈ B then B.card - 1 else B.card := by
  split
  · rename_i h
    have him : B.image (mergeIdx x y) = (B.erase y).image (mergeIdx x y) := by
      apply le_antisymm _ (image_subset_image (erase_subset _ _))
      intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      by_cases hy : a = y
      · subst a
        exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hxy.ne, h.1⟩, by simp [mergeIdx, hxy.ne, hxy.not_gt]⟩
      · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hy, ha⟩, rfl⟩
    rw [him, card_image_of_injOn, card_erase_of_mem h.2]
    intro a ha b hb hab
    have h1 := (mem_erase.mp ha).1
    have h2 := (mem_erase.mp hb).1
    rcases (mergeIdx_eq_iff hxy).mp hab with h | ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
  · rename_i h
    apply card_image_of_injOn
    intro a ha b hb hab
    rcases (mergeIdx_eq_iff hxy).mp hab with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · exact (h ⟨ha, hb⟩).elim
    · exact (h ⟨hb, ha⟩).elim

private theorem active_pairs {k : ℕ} (B : Finset ℕ) (hB : ∀ y ∈ B, y < k) :
    #{p : LineagePair k | pairLo p ∈ B ∧ pairHi p ∈ B} = B.card.choose 2 := by
  rw [← card_powersetCard]
  refine card_bij (fun (p : LineagePair k) _ => p.val.map Fin.valEmbedding) ?_ ?_ ?_
  · intro p hp
    obtain ⟨u, v, huv, _, _, hmap, hlo, hhi⟩ := pairLo_pairHi_spec p
    have hp' := (mem_filter.mp hp).2
    rw [hlo, hhi] at hp'
    rw [mem_powersetCard, hmap, insert_subset_iff, singleton_subset_iff, card_pair huv]
    rcases le_total u v with h | h
    · simp_all only [min_eq_left h, max_eq_right h, and_true]
    · simp_all only [min_eq_right h, max_eq_left h, and_true, and_comm]
  · intro p hp p' hp' he
    exact Subtype.ext (map_injective Fin.valEmbedding he)
  · intro s hs
    obtain ⟨hsub, hs2⟩ := mem_powersetCard.mp hs
    obtain ⟨u, v, huv, hev⟩ := card_eq_two.mp hs2
    obtain ⟨uB, vB⟩ : u ∈ B ∧ v ∈ B := by simpa [hev, insert_subset_iff] using hsub
    let a : Fin k := ⟨u, hB _ uB⟩
    let b : Fin k := ⟨v, hB _ vB⟩
    let p : LineagePair k := ⟨{a, b}, card_pair (fun he => huv (congrArg Fin.val he))⟩
    have hm : p.val.map Fin.valEmbedding = {u, v} := by simp [p, a, b]
    refine ⟨p, mem_filter.mpr ⟨mem_univ _, ?_⟩, hm.trans hev.symm⟩
    obtain ⟨hlo, hhi⟩ := pairLo_pairHi_of_map p hm
    rcases le_total u v with h | h
    · simp_all only [min_eq_left h, max_eq_right h, and_true]
    · simp_all only [min_eq_right h, max_eq_left h, and_true]

private def active (S : Finset (Fin n)) (t : ℕ) (h : RankedHistory n) := S.image (loc t h)

private theorem count_step {t : ℕ} (ht : t < n - 1) (h : RankedHistory n) (S : Finset (Fin n))
    (F : ℕ → ℝ) :
    let d := (active S t h).card
    ∑ p : LineagePair (n - t), F (active S (t + 1) (Function.update h ⟨t, ht⟩ p)).card =
      (d.choose 2 : ℝ) * F (d - 1) + (rateAfter n t - (d.choose 2 : ℝ)) * F d := by
  let B := active S t h
  have he (p : LineagePair (n - t)) : active S (t + 1) (Function.update h ⟨t, ht⟩ p) =
      B.image (mergeIdx (pairLo p) (pairHi p)) := by
    rw [active, loc_succ ht, ← Finset.image_image]; rfl
  have hc := active_pairs B (k := n - t) (by
    intro y hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hy
    rw [← (blocksAfter_spec h ht.le).1]; exact (loc_spec ht.le h a).1)
  simp_rw [he, merged_card (pairLo_lt_pairHi _).1, apply_ite F, Finset.sum_ite]
  simp only [sum_const, nsmul_eq_mul, hc]
  congr 2
  have hn := Finset.card_filter_add_card_filter_not (s := (univ : Finset (LineagePair (n - t))))
    (fun p => pairLo p ∈ B ∧ pairHi p ∈ B)
  rw [hc, card_univ, card_lineagePair] at hn
  dsimp [rateAfter]
  apply eq_sub_of_add_eq'
  exact_mod_cast hn

private theorem expected_discount_on (c : ℕ → RankedHistory n → ℝ) (h0 : ∀ j h, 0 ≤ c j h)
    (P : RankedHistory n → Prop) [DecidablePred P] :
    (∫ g, if P g.2 then Real.exp (-(∑ k : Icc 2 n, c (n - k) g.2 * g.1 k))
      else 0 ∂kingmanGenealogyMeasure n) =
      ∫ h, if P h then weight c (n - 1) h else 0 ∂randomJoining n := by
  have hm (k : Icc 2 n) : Measurable fun g : (Icc 2 n → ℝ) × RankedHistory n => c (n - k) g.2 :=
    (measurable_of_countable (c (n - k))).comp measurable_snd
  have hi : Integrable (fun g : (Icc 2 n → ℝ) × RankedHistory n =>
      Real.exp (-(∑ k : Icc 2 n, c (n - k) g.2 * g.1 k))) (kingmanGenealogyMeasure n) := by
    have mm := Finset.measurable_sum univ (fun (k : Icc 2 n) _ =>
      (hm k).mul ((measurable_pi_apply k).comp measurable_fst))
    apply Integrable.of_bound mm.neg.exp.aestronglyMeasurable 1
    filter_upwards [ae_nonneg_kingmanGenealogyMeasure (n := n)] with g hg
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    change - (∑ k : Icc 2 n, c (n - k) g.2 * g.1 k) ≤ 0
    exact neg_nonpos.mpr (sum_nonneg fun k _ => mul_nonneg (h0 _ _) (hg k))
  have hmeas : MeasurableSet {g : (Icc 2 n → ℝ) × RankedHistory n | P g.2} :=
    measurable_snd (MeasurableSet.of_discrete (s := {h | P h}))
  have hi' : Integrable (fun g : (Icc 2 n → ℝ) × RankedHistory n => if P g.2 then
      Real.exp (-(∑ k : Icc 2 n, c (n - k) g.2 * g.1 k)) else 0) (kingmanGenealogyMeasure n) := by
    refine (hi.indicator hmeas).congr (ae_of_all _ fun g => ?_)
    by_cases hg : P g.2 <;> simp [hg]
  rw [kingmanGenealogyMeasure, integral_prod_symm _ hi']
  apply integral_congr_ae (ae_of_all _ fun h => ?_)
  by_cases hp : P h
  swap
  · simp [hp]
  simp only [hp, ite_true]
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
  change (∫ t, ∏ k : Icc 2 n, (fun (k : Icc 2 n) (x : ℝ) => Real.exp (-(c (n - k) h * x))) k (t k)
    ∂piMeasure n) = _
  rw [piMeasure, integral_fintype_prod_eq_prod (fun (k : Icc 2 n) (x : ℝ) =>
    Real.exp (-(c (n - k) h * x)))]
  have he (k : Icc 2 n) : (∫ x, Real.exp (-(c (n - k) h * x)) ∂expMeasure (k.val.choose 2)) =
      factor c (n - k) h := by
    rw [factor, rateAfter_sub (mem_Icc.mp k.2).2]
    simpa [expMeasure] using integral_pow_mul_exp_neg_mul_gammaMeasure (a := 1)
      (b := (k.val.choose 2)) (c := c (n - k) h) one_pos (KingmanTimes.choose_two_pos k.2)
      (add_pos_of_pos_of_nonneg (KingmanTimes.choose_two_pos k.2) (h0 _ _)) 0
  simp_rw [he]
  rw [prod_coe_sort (Icc 2 n) (fun k => factor c (n - k) h), weight]
  refine prod_nbij' (fun k => n - k) (fun t => n - t) ?_ ?_ ?_ ?_ (by intros; rfl)
  all_goals intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega

private theorem expected_discount (c : ℕ → RankedHistory n → ℝ) (h0 : ∀ j h, 0 ≤ c j h) :
    (∫ g, Real.exp (-(∑ k : Icc 2 n, c (n - k) g.2 * g.1 k)) ∂kingmanGenealogyMeasure n) =
      ∫ h, weight c (n - 1) h ∂randomJoining n := by
  simpa using expected_discount_on c h0 (fun _ => True)

private def Hroot (L : ℝ) (d : ℕ) : ℝ :=
  ∏ k ∈ Icc 2 d, ((k.choose 2 : ℕ) : ℝ) / (((k.choose 2 : ℕ) : ℝ) + L)

private theorem root_rec (L : ℝ) (hL : 0 < L) (q : ℝ) (d : ℕ) :
    (d.choose 2 : ℝ) * Hroot L (d - 1) + (q - (d.choose 2 : ℝ)) * Hroot L d =
      (q + (if 1 < d then L else 0)) * Hroot L d := by
  split
  · rename_i hd
    have drec : Hroot L d = Hroot L (d - 1) * ((d.choose 2 : ℝ) / ((d.choose 2 : ℝ) + L)) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      simp only [Hroot, Nat.succ_sub_one, prod_Icc_succ_top (by omega : 2 ≤ j + 1)]
    rw [drec]
    field_simp
    ring
  · rename_i hd
    rw [Nat.choose_eq_zero_of_lt (by omega : d < 2)]
    simp

private theorem active_zero (S : Finset (Fin n)) (h : RankedHistory n) :
    (active S 0 h).card = S.card := by
  have hi : loc 0 h = Fin.val := by
    apply pos_unique (loc_spec (Nat.zero_le _) h)
    intro a
    simp [blocksAfter, Fin.ext_iff, eq_comm]
  rw [active, hi, card_image_of_injective S Fin.val_injective]

private theorem active_end (S : Finset (Fin n)) (h : RankedHistory n) :
    (active S (n - 1) h).card ≤ 1 := by
  have hlen := (blocksAfter_spec h (t := n - 1) le_rfl).1
  apply (Finset.card_le_card (t := {0}) _).trans_eq (card_singleton 0)
  intro j hj
  obtain ⟨a, _, rfl⟩ := mem_image.mp hj
  have ha := (loc_spec (t := n - 1) le_rfl h a).1
  rw [hlen] at ha
  exact mem_singleton.mpr (by omega)

-- Root time of an arbitrary subset, inside the n-sample product genealogy.
private def subsetTime (S : Finset (Fin n)) (g : (Icc 2 n → ℝ) × RankedHistory n) : ℝ :=
  ∑ k : Icc 2 n, if 1 < (active S (n - k) g.2).card then g.1 k else 0

private theorem subset_time_laplace_le (S : Finset (Fin n)) {L : ℝ} (hL : 0 < L) :
    (∫ g, Real.exp (-(L * subsetTime S g)) ∂kingmanGenealogyMeasure n) ≤
      ∏ k ∈ Icc 2 S.card, (k.choose 2 : ℝ) / ((k.choose 2 : ℝ) + L) := by
  classical
  let c (j : ℕ) (h : RankedHistory n) := if 1 < (active S j h).card then L else 0
  let H (j : ℕ) (h : RankedHistory n) := Hroot L (active S j h).card
  have h0 j h : 0 ≤ c j h := by dsimp only [c]; split <;> positivity
  have hcost (g : (Icc 2 n → ℝ) × RankedHistory n) : L * subsetTime S g =
      ∑ k : Icc 2 n, c (n - k) g.2 * g.1 k := by
    simp only [subsetTime, Finset.mul_sum, c, mul_ite, ite_mul, mul_zero, zero_mul]
  have hc (j : ℕ) : DependsBefore (c j) j := by
    intro h i x hji
    simp only [c, active, loc_update h i x hji]
    congr 1
  have hs (j : ℕ) (hj : j < n - 1) (h : RankedHistory n) :
      ∑ p : LineagePair (n - j), H (j + 1) (Function.update h ⟨j, hj⟩ p) =
        (rateAfter n j + c j h) * H j h := (count_step hj h S (Hroot L)).trans (root_rec L hL _ _)
  have hbound := discounted_history_bound c H hc h0 (fun j hj h => (hs j hj h).le)
  have finalH (h : RankedHistory n) : H (n - 1) h = 1 := by
    have hh := active_end S h
    dsimp [H, Hroot]
    rw [Icc_eq_empty_of_lt (by omega), prod_empty]
  simp_rw [finalH, mul_one,
    show ∀ h, H 0 h = Hroot L S.card from fun h => by simp [H, active_zero]] at hbound
  simp_rw [hcost, expected_discount c h0, integral_fintype Integrable.of_finite]
  have mass (h : RankedHistory n) : (randomJoining n).real {h} =
      (Fintype.card (RankedHistory n) : ℝ)⁻¹ := by
    rw [measureReal_def, randomJoining_singleton_eq_inv, ← card_rankedHistory, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  simp only [mass, smul_eq_mul, ← Finset.mul_sum]
  have hp : 0 < (Fintype.card (RankedHistory n) : ℝ) := by exact_mod_cast Fintype.card_pos
  calc _ ≤ _ := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hp.le)
       _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
         inv_mul_cancel₀ hp.ne', one_mul]; rfl


/-- Exchange left and right clock coordinates without changing the branch. -/
private def switchSides (n : ℕ) : ClockIndex n ≃ ClockIndex n where
  toFun j := (!j.1, j.2)
  invFun j := (!j.1, j.2)
  left_inv := by rintro ⟨b, j⟩; cases b <;> rfl
  right_inv := by rintro ⟨b, j⟩; cases b <;> rfl

/-- A side length as a function of just the marks on a fixed genealogy. -/
public abbrev sideReach (g : Genealogy n) (s : LineagePair n) (N : ℝ) (side : Bool) :=
  fun u => reach N s side (g, u)

/-- The mark section of a side length is measurable. -/
public theorem measurable_side (g : Genealogy n) (s : LineagePair n) (N : ℝ) (side : Bool) :
    Measurable (sideReach g s N side) := (measurable_reach ..).comp measurable_prodMk_left

/-- The conditional tail of either side is exponential in its total path exposure. -/
public theorem side_tail (g : Genealogy n) (s : LineagePair n) {N : ℝ} (hN : 0 < N)
    (hg : ∀ k, 0 ≤ g.1 k) (side : Bool) {x : ℝ} (hx : 0 ≤ x) :
    (clockLaw n).real ((sideReach g s N side) ⁻¹' Set.Ici (ENNReal.ofReal x)) =
      Real.exp (-(2 * N * x * pairCoalTime g.2 s.val g.1)) := by
  let prob := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  have hr : (clockLaw n).real ((sideReach g s N true) ⁻¹' Set.Ici (ENNReal.ofReal x)) = _ :=
    show _ = Real.exp (-(2 * N * x * pairCoalTime g.2 s.val g.1)) from by
      have he : (sideReach g s N true) ⁻¹' Set.Ici (ENNReal.ofReal x) =
          {u | hit .right N x s (g, u) = 1} := by
        ext u; change (ENNReal.ofReal x ≤ reach N s true (g, u)) ↔ _
        by_cases h : ENNReal.ofReal x ≤ reach N s true (g, u) <;> simp [hit, Extent.detects, h]
      rw [he, prob_right_given_tree s hN hpos g hg, mul_assoc 2 N x]
  cases side
  · let swap := MeasurableEquiv.piCongrLeft (fun _ : ClockIndex n => ℝ) (switchSides n)
    have hswap : MeasurePreserving swap (clockLaw n) (clockLaw n) :=
      measurePreserving_piCongrLeft (fun _ => expMeasure 1) (switchSides n)
    change (clockLaw n).real (swap ⁻¹' ((sideReach g s N true) ⁻¹' Set.Ici (ENNReal.ofReal x))) = _
    rw [measureReal_def,
      hswap.measure_preimage ((measurable_side ..) measurableSet_Ici).nullMeasurableSet]
    exact hr
  · exact hr

private theorem span_section_bound (g : Genealogy n) (hg : ∀ k, 0 ≤ g.1 k) (s : LineagePair n)
    {N w : ℝ} (hN : 0 < N) (hw : 0 < w) :
    (clockLaw n).real {u | hit .spanning N w s (g, u) = 1} ≤
      2 * Real.exp (-(N * w * pairCoalTime g.2 s.val g.1)) := by
  let unitProb := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  let A (side : Bool) := sideReach g s N side ⁻¹' Set.Ici (ENNReal.ofReal (w / 2))
  have hm (side) : (clockLaw n).real (A side) =
      Real.exp (-(N * w * pairCoalTime g.2 s.val g.1)) := by
    have e := side_tail g s hN hg side (show 0 ≤ w / 2 by positivity)
    rwa [show 2 * N * (w / 2) = N * w by ring] at e
  have hsub : {u | hit .spanning N w s (g, u) = 1} ⊆ A false ∪ A true := by
    intro u hu
    by_contra hmiss
    have hl : reach N s false (g, u) < ENNReal.ofReal (w / 2) :=
      lt_of_not_ge (fun hh => hmiss (Or.inl hh))
    have hr : reach N s true (g, u) < ENNReal.ofReal (w / 2) :=
      lt_of_not_ge (fun hh => hmiss (Or.inr hh))
    have h := ENNReal.add_lt_add hl hr
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h
    simp [hit, Extent.detects, h.not_ge] at hu
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq (by rw [hm, hm]; ring))

/-- At least one monitored pair remains apart in each epoch before the subsample root. -/
public def tracksRoot (S : Finset (Fin n)) (s t : LineagePair n) (h : RankedHistory n) : Prop :=
  ∀ k : Icc 2 n, 1 < (active S (n - k) h).card →
    PairApart h s.val (n - k) ∨ PairApart h t.val (n - k)

private theorem time_le_add (S : Finset (Fin n)) (s t : LineagePair n) (g : Genealogy n)
    (hg : ∀ k, 0 ≤ g.1 k) (ht : tracksRoot S s t g.2) :
    subsetTime S g ≤ pairCoalTime g.2 s.val g.1 + pairCoalTime g.2 t.val g.1 := by
  rw [subsetTime, pairCoalTime, pairCoalTime, ← Finset.sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  by_cases hr : 1 < (active S (n - k) g.2).card
  · rcases ht k hr with ha | hb
    · simp only [hr, ha, ite_true]; split <;> linarith [hg k]
    · simp only [hr, hb, ite_true]; split <;> linarith [hg k]
  · simp only [hr, ite_false]; split <;> split <;> linarith [hg k]

-- Joint hit contribution on histories in which one monitored pair survives to the projected root.
private theorem joint_hits_to_root (S : Finset (Fin n)) (s t : LineagePair n) {N w : ℝ}
    (hN : 0 < N) (hw : 0 < w) :
    (law n).real {ω | tracksRoot S s t ω.1.2 ∧ hit .spanning N w s ω = 1 ∧
      hit .spanning N w t ω = 1} ≤
      2 * ∏ k ∈ Icc 2 S.card, (k.choose 2 : ℝ) / ((k.choose 2 : ℝ) + N * w / 2) := by
  classical
  let unitProb := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  let A := {ω : Outcome n | tracksRoot S s t ω.1.2 ∧ hit .spanning N w s ω = 1 ∧
    hit .spanning N w t ω = 1}
  have hA : MeasurableSet A := ((measurable_snd.comp measurable_fst) (MeasurableSet.of_discrete
    (s := {h | tracksRoot S s t h}))).inter (((measurable_hit ..) (measurableSet_singleton 1)).inter
      ((measurable_hit ..) (measurableSet_singleton 1)))
  let L := N * w / 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hI : Integrable (fun g : Genealogy n => Real.exp (-(L * subsetTime S g)))
    (kingmanGenealogyMeasure n) := by
    have hm : Measurable (subsetTime S) := by
      apply Finset.measurable_sum
      intro k _
      exact Measurable.ite (measurable_snd (MeasurableSet.of_discrete
        (s := {h | 1 < (active S (n - k) h).card})))
          ((measurable_pi_apply k).comp measurable_fst) measurable_const
    apply Integrable.of_bound ((measurable_const.mul hm).neg.exp.aestronglyMeasurable) 1
    filter_upwards [ae_nonneg_kingmanGenealogyMeasure (n := n)] with g hg
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    apply neg_nonpos.mpr
    apply mul_nonneg hL.le
    change 0 ≤ ∑ k : Icc 2 n, if 1 < (active S (n - k) g.2).card then g.1 k else 0
    exact sum_nonneg fun k _ => ite_nonneg (hg k) le_rfl
  change (law n).real A ≤ _
  rw [law, measureReal_def, Measure.prod_apply hA, ← integral_toReal
    (measurable_measure_prodMk_left hA).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  calc
    _ ≤ ∫ g, 2 * Real.exp (-(L * subsetTime S g)) ∂kingmanGenealogyMeasure n := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
        (hI.const_mul 2) ?_
      filter_upwards [ae_nonneg_kingmanGenealogyMeasure (n := n)] with g hg
      change (clockLaw n).real (Prod.mk g ⁻¹' A) ≤ _
      by_cases h : tracksRoot S s t g.2
      · have e := time_le_add S s t g hg h
        have branch (j : LineagePair n)
          (hsub : Prod.mk g ⁻¹' A ⊆ {u | hit .spanning N w j (g, u) = 1})
            (hv : subsetTime S g ≤ 2 * pairCoalTime g.2 j.val g.1) :
            (clockLaw n).real (Prod.mk g ⁻¹' A) ≤ 2 * Real.exp (-(L * subsetTime S g)) := by
          refine (measureReal_mono hsub).trans ((span_section_bound g hg j hN hw).trans ?_)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          change - (N * w * pairCoalTime g.2 j.val g.1) ≤ -(N * w / 2 * subsetTime S g)
          nlinarith [mul_nonneg (mul_nonneg hN.le hw.le) (sub_nonneg.mpr hv)]
        rcases le_total (pairCoalTime g.2 s.val g.1) (pairCoalTime g.2 t.val g.1) with ht | hs
        · exact branch t (fun _ hu => hu.2.2) (by linarith)
        · exact branch s (fun _ hu => hu.2.1) (by linarith)
      · have he : Prod.mk g ⁻¹' A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu => h hu.1
        rw [he, measureReal_empty]; positivity
    _ ≤ _ := by rw [integral_const_mul]; gcongr; exact subset_time_laplace_le S hL

/-- Two spanning hits with a shared endpoint have joint probability at most `24/(Nw)²`. -/
public theorem shared_joint_bound {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {N w : ℝ} (hN : 0 < N) (hw : 0 < w) :
    let s : LineagePair n := ⟨{a, b}, card_pair hab⟩
    let t : LineagePair n := ⟨{a, c}, card_pair hac⟩
    (law n).real {ω | hit .spanning N w s ω = 1 ∧ hit .spanning N w t ω = 1}
      ≤ 24 / (N * w) ^ 2 := by
  let s : LineagePair n := ⟨{a, b}, card_pair hab⟩
  let t : LineagePair n := ⟨{a, c}, card_pair hac⟩
  let S : Finset (Fin n) := {a, b, c}
  have hroot (h : RankedHistory n) : tracksRoot S s t h := by
    intro k hk
    by_contra! hn
    have hP := loc_spec (show n - k ≤ n - 1 by have h2 := (mem_Icc.mp k.2).1; omega) h
    have heq : loc (n - k) h a = loc (n - k) h b := not_ne_iff.mp (hn.1 ∘ (pairApart_iff hP).mpr)
    have heq' : loc (n - k) h a = loc (n - k) h c := not_ne_iff.mp (hn.2 ∘ (pairApart_iff hP).mpr)
    simp [active, S, heq.symm, heq'.symm] at hk
  have h := joint_hits_to_root S s t hN hw
  simp only [hroot, true_and] at h
  have hcard : S.card = 3 := by simp [S, hab, hac, hbc]
  rw [hcard, show Icc 2 3 = ({2, 3} : Finset ℕ) by decide] at h
  norm_num [Nat.choose_two_right] at h
  apply h.trans
  have hx := mul_pos hN hw
  field_simp
  nlinarith [sq_nonneg (N * w)]

/-- For a four-label subsample, the joint probability that `tracksRoot` holds and both
monitored pairs have spanning hits is at most `288/(Nw)³`. -/
public theorem noncherry_joint_bound (S : Finset (Fin n)) (hS : S.card = 4) (s t : LineagePair n)
    {N w : ℝ} (hN : 0 < N) (hw : 0 < w) :
    (law n).real {ω | tracksRoot S s t ω.1.2 ∧ hit .spanning N w s ω = 1 ∧
      hit .spanning N w t ω = 1} ≤ 288 / (N * w) ^ 3 := by
  have h := joint_hits_to_root S s t hN hw
  rw [hS, show Icc 2 4 = ({2, 3, 4} : Finset ℕ) by decide] at h
  norm_num [Nat.choose_two_right] at h
  apply h.trans
  have hx := mul_pos hN hw
  field_simp
  nlinarith [sq_nonneg (N * w)]

private theorem active_step {t : ℕ} (ht : t < n - 1) (h : RankedHistory n) (S : Finset (Fin n)) :
    active S (t + 1) h =
      (active S t h).image (mergeIdx (pairLo (h ⟨t, ht⟩)) (pairHi (h ⟨t, ht⟩))) := by
  simpa using (show active S (t + 1) (Function.update h ⟨t, ht⟩ (h ⟨t, ht⟩)) = _ by
    rw [active, loc_succ ht, ← Finset.image_image]; rfl)

private theorem active_succ_card_le {t : ℕ} (ht : t < n - 1) (h : RankedHistory n)
    (S : Finset (Fin n)) :
    (active S (t + 1) h).card ≤ (active S t h).card := by rw [active_step ht]; exact card_image_le

private theorem active_card_anti (S : Finset (Fin n)) (h : RankedHistory n) {u t : ℕ}
    (hut : u ≤ t) (ht : t ≤ n - 1) : (active S t h).card ≤ (active S u h).card := by
  induction t, hut using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact (active_succ_card_le (by omega) h S).trans (ih (by omega))

private def sep (s t : LineagePair n) (j : ℕ) (h : RankedHistory n) :=
  Disjoint (active s.val j h) (active t.val j h)

private theorem sep_before {s t : LineagePair n} {u j : ℕ} {h : RankedHistory n}
    (hu : u ≤ j) (hj : j ≤ n - 1) (hh : sep s t j h) : sep s t u h := by
  induction j, hu using Nat.le_induction with
  | base => exact hh
  | succ k _ ih =>
    apply ih (by omega)
    unfold sep at hh ⊢
    rw [active_step (by omega : k < n - 1), active_step (S := t.val) (by omega : k < n - 1)] at hh
    exact disjoint_left.mpr fun v hs ht => disjoint_left.mp hh
      (mem_image_of_mem _ hs) (mem_image_of_mem _ ht)

/-- By step `j` both pairs have coalesced separately, before their two ancestral blocks merge. -/
public def cherriesFirst (s t : LineagePair n) (j : ℕ) (h : RankedHistory n) : Prop :=
  ∃ k ≤ j, sep s t k h ∧ (active s.val k h).card = 1 ∧ (active t.val k h).card = 1

private theorem active_pair_options (s : LineagePair n) (j : ℕ) (h : RankedHistory n) :
    (active s.val j h).card = 1 ∨ (active s.val j h).card = 2 := by
  have hu : (active s.val j h).card ≤ 2 := (card_image_le).trans_eq s.property
  have hn : 0 < (active s.val j h).card :=
    card_pos.mpr ((card_pos.mp (s.property.symm ▸ Nat.zero_lt_two)).image _)
  omega

private theorem active_pair_indicator {t : ℕ} (ht : t ≤ n - 1)
    {s : LineagePair n} {h : RankedHistory n} :
    PairApart h s.val t ↔ (active s.val t h).card = 2 := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp s.property
  rw [he, pairApart_iff (loc_spec ht h), active, image_insert, image_singleton]
  by_cases hp : loc t h a = loc t h b <;> simp [hp]

private theorem success_at {s t : LineagePair n} {j : ℕ} (hj : j ≤ n - 1) {h : RankedHistory n}
    (hs : cherriesFirst s t j h) : (active s.val j h).card = 1 ∧ (active t.val j h).card = 1 := by
  obtain ⟨k, hk, -, ha, hb⟩ := hs
  have h₁ := active_card_anti s.val h hk hj
  have h₂ := active_card_anti t.val h hk hj
  have e₁ := active_pair_options s j h
  have e₂ := active_pair_options t j h
  omega

private theorem success_succ {s t : LineagePair n} {j : ℕ} {h : RankedHistory n} :
    cherriesFirst s t (j + 1) h ↔ cherriesFirst s t j h ∨
    sep s t (j + 1) h ∧ (active s.val (j + 1) h).card = 1 ∧ (active t.val (j + 1) h).card = 1 := by
  constructor
  · rintro ⟨k, hk, hh⟩
    rcases Nat.lt_or_eq_of_le hk with hl | rfl
    · exact Or.inl ⟨k, by omega, hh⟩
    · exact Or.inr hh
  · rintro (⟨k, hk, hh⟩ | hj)
    · exact ⟨k, by omega, hh⟩
    · exact ⟨j + 1, le_rfl, hj⟩

private def pairWeight (z w : ℝ) (i j : ℕ) : ℝ :=
  (if i = 2 then (3 + z)⁻¹ else 1) * (if j = 2 then (3 + w)⁻¹ else 1)

private abbrev inside {k : ℕ} (p : LineagePair k) (B : Finset ℕ) : Prop :=
    pairLo p ∈ B ∧ pairHi p ∈ B

private theorem step_image_value {k : ℕ} (U V : Finset ℕ) (hd : Disjoint U V)
    (p : LineagePair k) (F : ℕ → ℕ → ℝ) :
    let f := mergeIdx (pairLo p) (pairHi p)
    (if Disjoint (U.image f) (V.image f) then F (U.image f).card (V.image f).card else 0) =
      (if inside p (U ∪ V) then 0 else F U.card V.card) +
      (if inside p U then F (U.card - 1) V.card else 0) +
      (if inside p V then F U.card (V.card - 1) else 0) := by
  classical
  dsimp only
  let f := mergeIdx (pairLo p) (pairHi p)
  have hdis : Disjoint (U.image f) (V.image f) ↔
      ((U ∪ V).image f).card = (U.image f).card + (V.image f).card := by
    rw [image_union, card_union_eq_card_add_card]
  change (if Disjoint (U.image f) (V.image f) then F (U.image f).card (V.image f).card else 0) = _
  simp only [hdis, show ∀ B : Finset ℕ, (B.image f).card =
    (if inside p B then B.card - 1 else B.card) from fun B => merged_card (pairLo_lt_pairHi p).1 B,
    card_union_of_disjoint hd]
  by_cases hU : inside p U
  · have hV : ¬ inside p V := fun hv => disjoint_left.mp hd hU.1 hv.1
    have hUV : inside p (U ∪ V) := ⟨mem_union_left _ hU.1, mem_union_left _ hU.2⟩
    have hp : 0 < U.card := card_pos.mpr ⟨_, hU.1⟩
    simp [ite_eq_left hU, hV, ite_eq_left hUV,
      show U.card + V.card - 1 = U.card - 1 + V.card by omega]
  · by_cases hV : inside p V
    · have hUV : inside p (U ∪ V) := ⟨mem_union_right _ hV.1, mem_union_right _ hV.2⟩
      have hp : 0 < V.card := card_pos.mpr ⟨_, hV.1⟩
      simp [hU, ite_eq_left hV, ite_eq_left hUV,
        show U.card + V.card - 1 = U.card + (V.card - 1) by omega]
    · by_cases hUV : inside p (U ∪ V)
      · have hp : 0 < (U ∪ V).card := card_pos.mpr ⟨_, hUV.1⟩
        rw [card_union_of_disjoint hd] at hp
        simp [hU, hV, hUV, show U.card + V.card - 1 ≠ U.card + V.card by omega]
      · simp [hU, hV, hUV]

private theorem sum_step_images {k : ℕ} (U V : Finset ℕ) (hd : Disjoint U V)
    (hU : ∀ i ∈ U, i < k) (hV : ∀ i ∈ V, i < k) (F : ℕ → ℕ → ℝ) :
    (∑ p : LineagePair k, let f := mergeIdx (pairLo p) (pairHi p)
      if Disjoint (U.image f) (V.image f) then F (U.image f).card (V.image f).card else 0) =
      ((k.choose 2 : ℝ) - ((U.card + V.card).choose 2 : ℝ)) * F U.card V.card +
      (U.card.choose 2 : ℝ) * F (U.card - 1) V.card
        + (V.card.choose 2 : ℝ) * F U.card (V.card - 1) := by
  classical
  have htot y (hy : y ∈ U ∪ V) : y < k := (mem_union.mp hy).elim (hU y) (hV y)
  have hc (B : Finset ℕ) (hB : ∀ i ∈ B, i < k) :
    #{p : LineagePair k | inside p B} = B.card.choose 2 :=
    active_pairs B hB
  have hn := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (LineagePair k))) (inside · (U ∪ V))
  rw [hc _ htot, card_union_of_disjoint hd, card_univ, card_lineagePair] at hn
  have hneg : (#{p : LineagePair k | ¬ inside p (U ∪ V)} : ℝ) =
      (k.choose 2 : ℝ) - ((U.card + V.card).choose 2 : ℝ) := by
        apply eq_sub_of_add_eq'; exact_mod_cast hn
  simp_rw [step_image_value U V hd, Finset.sum_add_distrib, Finset.sum_ite]
  simp only [sum_const, nsmul_eq_mul, mul_zero, zero_add, add_zero, hc _ hU, hc _ hV, hneg]

open scoped Classical in
private def cherryWeight (s t : LineagePair n) (z w : ℝ) (j : ℕ) (h : RankedHistory n) : ℝ :=
  if cherriesFirst s t j h then 1 else if sep s t j h then
    pairWeight z w (active s.val j h).card (active t.val j h).card else 0

private def pairCost (s t : LineagePair n) (z w : ℝ) (j : ℕ) (h : RankedHistory n) : ℝ :=
  (if (active s.val j h).card = 2 then z else 0) + (if (active t.val j h).card = 2 then w else 0)

private theorem active_update {u j : ℕ} (hu : u ≤ j) (hj : j < n - 1) (h : RankedHistory n)
    (p : LineagePair (n - j)) (S : Finset (Fin n)) :
      active S u (Function.update h ⟨j, hj⟩ p) = active S u h := by
  simp only [active, loc_update h ⟨j, hj⟩ p hu]

private theorem success_update {j : ℕ} (hj : j < n - 1) {h : RankedHistory n}
    (p : LineagePair (n - j))
    {s t : LineagePair n} : cherriesFirst s t j (Function.update h ⟨j, hj⟩ p)
      ↔ cherriesFirst s t j h := by
  unfold cherriesFirst sep
  constructor <;> rintro ⟨k, hk, hp⟩ <;> exact ⟨k, hk, by simpa only [active_update hk hj] using hp⟩

private theorem cherry_step {j : ℕ} (hj : j < n - 1) (h : RankedHistory n) (s t : LineagePair n)
    {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    ∑ p : LineagePair (n - j), cherryWeight s t z w (j + 1) (Function.update h ⟨j, hj⟩ p) =
      (rateAfter n j + pairCost s t z w j h) * cherryWeight s t z w j h := by
  classical
  by_cases won : cherriesFirst s t j h
  · have hs p : cherriesFirst s t (j + 1) (Function.update h ⟨j, hj⟩ p) :=
      success_succ.mpr (Or.inl ((success_update hj p).mpr won))
    obtain ⟨h1, h2⟩ := success_at hj.le won
    simp [cherryWeight, hs, won, pairCost, h1, h2, rateAfter]
  have hnot p : ¬cherriesFirst s t j (Function.update h ⟨j, hj⟩ p) :=
    fun hh => won ((success_update ..).mp hh)
  have hred p : cherryWeight s t z w (j + 1) (Function.update h ⟨j, hj⟩ p) =
      (if sep s t (j + 1) (Function.update h ⟨j, hj⟩ p) then pairWeight z w
        (active s.val (j + 1) (Function.update h ⟨j, hj⟩ p)).card
        (active t.val (j + 1) (Function.update h ⟨j, hj⟩ p)).card else 0) := by
    by_cases hw' : cherriesFirst s t (j + 1) (Function.update h ⟨j, hj⟩ p)
    · have hhh := (success_succ.mp hw').resolve_left (hnot p)
      simp [cherryWeight, hw', hhh.1, hhh.2.1, hhh.2.2, pairWeight]
    · simp [cherryWeight, hw']
  simp_rw [hred]
  by_cases hs : sep s t j h
  · let U := active s.val j h
    let V := active t.val j h
    have hB (S : Finset (Fin n)) y (hy : y ∈ active S j h) : y < n - j := by
      obtain ⟨a, _, rfl⟩ := mem_image.mp hy
      rw [← (blocksAfter_spec h hj.le).1]; exact (loc_spec hj.le h a).1
    have hits (p : LineagePair (n - j)) (S : Finset (Fin n)) :
        active S (j + 1) (Function.update h ⟨j, hj⟩ p) =
          (active S j h).image (mergeIdx (pairLo p) (pairHi p)) := by
      rw [active, loc_succ hj, ← Finset.image_image]; rfl
    simp only [sep, hits]
    rw [sum_step_images U V hs (hB _) (hB _) (pairWeight z w)]
    simp only [cherryWeight, ite_eq_right won, ite_eq_left hs, pairCost]
    change _ = (rateAfter n j + ((if U.card = 2 then z else 0) + (if V.card = 2 then w else 0)))
      * pairWeight z w U.card V.card
    have hu : U.card = 1 ∨ U.card = 2 := active_pair_options s j h
    have hv : V.card = 1 ∨ V.card = 2 := active_pair_options t j h
    have hn : ¬ (U.card = 1 ∧ V.card = 1) := fun H => won ⟨j, le_rfl, hs, H⟩
    change _ = (((n - j).choose 2 : ℝ) + _) * _
    rcases hu with ha | ha <;> rcases hv with hb | hb
    · exact (hn ⟨ha, hb⟩).elim
    all_goals norm_num [ha, hb, pairWeight, Nat.choose_two_right]; field_simp; ring
  · have hs' p : ¬ sep s t (j + 1) (Function.update h ⟨j, hj⟩ p) := by
      intro hsep
      have he := sep_before (Nat.le_succ j) (show j + 1 ≤ n - 1 by omega) hsep
      exact hs (by simpa only [sep, active_update le_rfl hj] using he)
    simp [hs', cherryWeight, won, hs]

open scoped Classical in
/-- Joint Laplace transform of two disjoint pair times on histories where both pairs form cherries.
At zero arguments this gives the probability `1/9` of these histories. -/
public theorem cherry_transform (s t : LineagePair n) (hd : Disjoint s.val t.val) {z w : ℝ}
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    (∫ g, if cherriesFirst s t (n - 1) g.2 then Real.exp (-(z * pairCoalTime g.2 s.val g.1 +
      w * pairCoalTime g.2 t.val g.1)) else 0 ∂kingmanGenealogyMeasure n)
        = (3 + z)⁻¹ * (3 + w)⁻¹ := by
  classical
  let c := pairCost s t z w
  let H := cherryWeight s t z w
  have hc (j) : DependsBefore (c j) j := by
    intro h i x hji
    simp only [c, pairCost, active, loc_update h i x hji]
    congr 1
  have h0 j h : 0 ≤ c j h := add_nonneg (ite_nonneg hz le_rfl) (ite_nonneg hw le_rfl)
  have step := fun j hj h => cherry_step (j := j) hj h s t hz hw
  have Hlow := discounted_history_bound c H hc h0 fun j hj h => (step j hj h).le
  have Hhigh := discounted_history_bound c (fun j h => -H j h) hc h0 (fun j hj h => by
    simp only [Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff]; exact (step j hj h).ge)
  simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at Hhigh
  have hequal := Hlow.antisymm Hhigh
  have hlast (h : RankedHistory n) : H (n - 1) h =
    if cherriesFirst s t (n - 1) h then 1 else 0 := by
    by_cases hwin : cherriesFirst s t (n - 1) h
    · simp [H, cherryWeight, hwin]
    have hs := active_end s.val h
    have ht := active_end t.val h
    have hu := active_pair_options s (n - 1) h
    have hv := active_pair_options t (n - 1) h
    have hsep : ¬sep s t (n - 1) h := fun hsep => hwin ⟨n - 1, le_rfl, hsep, by omega, by omega⟩
    simp [H, cherryWeight, hwin, hsep]
  have hstart (h : RankedHistory n) : H 0 h = (3 + z)⁻¹ * (3 + w)⁻¹ := by
    have hnot : ¬cherriesFirst s t 0 h := by
      intro H
      have bad := (success_at (Nat.zero_le _) H).1
      simp [active_zero, s.property] at bad
    have hsep : sep s t 0 h := by
      unfold sep
      rw [← card_union_eq_card_add_card]
      change ((s.val.image _ ∪ t.val.image _).card) = _
      rw [← image_union]
      change (active (s.val ∪ t.val) 0 h).card = (active s.val 0 h).card + (active t.val 0 h).card
      simpa only [active_zero] using card_union_of_disjoint hd
    simp [H, cherryWeight, hnot, hsep, pairWeight, active_zero, s.property, t.property]
  have he (g : Genealogy n) : z * pairCoalTime g.2 s.val g.1 + w * pairCoalTime g.2 t.val g.1 =
      ∑ k : Icc 2 n, c (n - k) g.2 * g.1 k := by
    rw [pairCoalTime, pairCoalTime, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro k _
    have hle : n - k ≤ n - 1 := by have h2 := (mem_Icc.mp k.2).1; omega
    simp only [active_pair_indicator hle]
    dsimp [c, pairCost]
    split_ifs <;> ring
  simp_rw [he, expected_discount_on c h0]
  rw [integral_fintype Integrable.of_finite]
  have mass (h : RankedHistory n) : (randomJoining n).real {h} =
    (Fintype.card (RankedHistory n) : ℝ)⁻¹ := by
    rw [measureReal_def, randomJoining_singleton_eq_inv, ← card_rankedHistory,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [mass, smul_eq_mul, ← Finset.mul_sum]
  have indicator (h) : (if cherriesFirst s t (n - 1) h then weight c (n - 1) h else 0)
    = weight c (n - 1) h * H (n - 1) h := by
    rw [hlast]; split <;> simp
  have hp : 0 < (Fintype.card (RankedHistory n) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp_rw [indicator, hequal, hstart, sum_const, card_univ, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

private theorem path_loc {h : RankedHistory n} {k : Icc 2 n} {r : Fin k} {s : LineagePair n}
    (hs : (⟨k, r⟩ : KingmanBranch n) ∈ pairPath h s.val) :
    r.val ∈ active s.val (n - k) h ∧ PairApart h s.val (n - k) := by
  have hs' := (mem_filter.mp hs).2
  change (s.val ∩ branchBlock h ⟨k, r⟩).card = 1 at hs'
  obtain ⟨x, hx⟩ := card_pos.mp (hs' ▸ Nat.zero_lt_one)
  have hk := mem_Icc.mp k.2
  have hnk : n - k ≤ n - 1 := by omega
  have hlen := (blocksAfter_spec h (t := n - k) hnk).1
  rw [Nat.sub_sub_self hk.2] at hlen
  have hr : r.val < (blocksAfter h (n - k)).length := hlen.symm ▸ r.2
  obtain ⟨hxS, hxB⟩ := mem_inter.mp hx
  change x ∈ (blocksAfter h (n - k)).getD r.val ∅ at hxB
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some] at hxB
  constructor
  · exact mem_image.mpr ⟨x, hxS, (((loc_spec hnk h x).2 _ hr).mp hxB).symm⟩
  · obtain ⟨a, b, hab, he⟩ := card_eq_two.mp s.property
    rw [he] at hs' ⊢
    have hcount := card_pairPath_epoch h hab k
    have hp : 0 < #{j : Fin k | (({a, b} : Finset (Fin n)) ∩ branchBlock h ⟨k, j⟩).card = 1} :=
      card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hs'⟩⟩
    by_contra hno
    rw [ite_eq_right hno] at hcount
    exact hp.ne' hcount

/-- Separate cherries use disjoint branch sets in the original tree. -/
public theorem disjoint_of_success {h : RankedHistory n} {s t : LineagePair n}
    (hs : cherriesFirst s t (n - 1) h) : Disjoint (pairPath h s.val) (pairPath h t.val) := by
  obtain ⟨j, hj, sepAt, doneS, _⟩ := hs
  apply disjoint_left.mpr
  rintro ⟨k, r⟩ h₁ h₂
  obtain ⟨hl, ha⟩ := path_loc h₁
  have hnk : n - k ≤ n - 1 := by have h2 := (mem_Icc.mp k.2).1; omega
  rcases le_total (n - k) j with hbefore | hafter
  · exact disjoint_left.mp (sep_before hbefore hj sepAt) hl (path_loc h₂).1
  · have hanti := active_card_anti s.val h hafter hnk
    have hcard := (active_pair_indicator hnk).mp ha
    omega

/-- Either some monitored pair reaches the subsample root, or both pairs first
coalesce separately. -/
public theorem tracksRoot_or_cherriesFirst (s t : LineagePair n) (h : RankedHistory n) :
    tracksRoot (s.val ∪ t.val) s t h ∨ cherriesFirst s t (n - 1) h := by
  classical
  by_cases ht : tracksRoot (s.val ∪ t.val) s t h
  · exact Or.inl ht
  right
  unfold tracksRoot at ht
  push Not at ht
  obtain ⟨k, hc, hs, ht⟩ := ht
  have hj : n - k ≤ n - 1 := by have hk := (mem_Icc.mp k.2).1; omega
  have hu : (active s.val (n - k) h).card = 1 :=
    (active_pair_options ..).resolve_right (hs ∘ (active_pair_indicator hj (h := h) (s := s)).mpr)
  have hv : (active t.val (n - k) h).card = 1 :=
    (active_pair_options ..).resolve_right (ht ∘ (active_pair_indicator hj (h := h) (s := t)).mpr)
  refine ⟨n - k, hj, ?_, hu, hv⟩
  unfold sep
  rw [← card_union_eq_card_add_card, hu, hv]
  have he : active (s.val ∪ t.val) (n - k) h =
    active s.val (n - k) h ∪ active t.val (n - k) h := image_union ..
  rw [he] at hc
  have hle := card_union_le (active s.val (n - k) h) (active t.val (n - k) h)
  omega

end Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD.Spanning
