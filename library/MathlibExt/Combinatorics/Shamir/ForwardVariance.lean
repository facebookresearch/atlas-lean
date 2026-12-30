/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import MathlibExt.Combinatorics.Shamir.Matchings
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Concentration of matching counts after deleting edges -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Forecasting the number of matchings surviving independent deletions -/

section
open Finset Real

-- Uniform averaging is used on the non-heavy deletion pool and on words of independent trials.
private noncomputable def uniformAvg {A : Type*} [Fintype A]
    (h : A → ℝ) := (∑ x, h x) / Fintype.card A

-- Deleting x leaves exactly these members of the family of candidate matchings.
private def unhit {A B : Type*} (hit : A → B → Prop) [∀ x, DecidablePred (hit x)] (F : Finset B)
    (x : A) :=
  F.filter (fun f => ¬ hit x f)

-- Actual count after a word of independent deletions.
private def survivorCount {A B : Type*} (hit : A → B → Prop) [∀ x, DecidablePred (hit x)]
    (F : Finset B) {t : ℕ} (w : Fin t → A) := (F.filter (fun f => ∀ i, ¬ hit (w i) f)).card

-- The forecast is the sum of the individual survival probabilities, not an assumed mean.
private noncomputable def survivalForecast {A B : Type*} [Fintype A] (hit : A → B → Prop)
    [∀ x, DecidablePred (hit x)] (F : Finset B) (t : ℕ) :=
  ∑ f ∈ F, (uniformAvg (fun x => if hit x f then 0 else 1)) ^ t

private lemma uniformAvg_const {A : Type*} [Fintype A] [Nonempty A] (a : ℝ) :
    uniformAvg (fun _ : A => a) = a := by simp [uniformAvg, Fintype.card_ne_zero]

private lemma uniformAvg_succ {A : Type*} [Fintype A] {t : ℕ} (h : (Fin (t + 1) → A) → ℝ) :
    uniformAvg h = uniformAvg (fun x : A =>
      uniformAvg (fun w : Fin t → A => h (Fin.cons x w))) := by
  unfold uniformAvg
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => A)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fintype.card_fun, Fintype.card_fin, pow_succ, ← sum_div,
    div_div, Nat.cast_mul]

private lemma survivorCount_cons {A B : Type*} (hit : A → B → Prop) [∀ x, DecidablePred (hit x)]
    (F : Finset B) {t : ℕ} (x : A) (w : Fin t → A) :
    survivorCount hit F (Fin.cons x w) = survivorCount hit (unhit hit F x) w := by
  unfold survivorCount unhit
  congr 1
  ext f
  simp [Fin.forall_fin_succ, and_assoc]

private lemma survivalForecast_succ {A B : Type*} [Fintype A] (hit : A → B → Prop)
    [∀ x, DecidablePred (hit x)] (F : Finset B) (t : ℕ) :
    survivalForecast hit F (t + 1) =
      uniformAvg (fun x => survivalForecast hit (unhit hit F x) t) := by
  let q := fun f => uniformAvg (fun x => if hit x f then 0 else 1)
  change (∑ f ∈ F, (q f) ^ (t + 1)) = _
  conv_rhs => unfold uniformAvg survivalForecast unhit
  simp only [sum_filter, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [pow_succ]
  change q f ^ t * ((∑ x, if hit x f then 0 else 1) / _) = _
  simp only [sum_div, mul_sum, ite_not]
  apply sum_congr rfl
  intro x _
  by_cases hx : hit x f <;> simp [hx, q, div_eq_mul_inv]

-- Exact mean under independent deletions, for a family of not necessarily equisized sets.
private lemma survivor_mean {A B : Type*} [Fintype A] (hit : A → B → Prop)
    [∀ x, DecidablePred (hit x)] (F : Finset B) (t : ℕ) :
    uniformAvg (fun w : Fin t → A => (survivorCount hit F w : ℝ)) = survivalForecast hit F t := by
  induction t generalizing F with
  | zero => simp [uniformAvg, survivorCount, survivalForecast]
  | succ t ih => rw [uniformAvg_succ, survivalForecast_succ]; simp only [survivorCount_cons, ih]

-- One revelation can only lose members containing the exposed deletion, even after averaging
-- over every possible continuation. Earlier deletions cannot increase this loss.
private lemma forecast_loss {A B : Type*} [Fintype A] [Nonempty A] (hit : A → B → Prop)
    [∀ x, DecidablePred (hit x)] (F : Finset B) (t : ℕ) (x : A) :
    0 ≤ survivalForecast hit F t - survivalForecast hit (unhit hit F x) t ∧
      survivalForecast hit F t - survivalForecast hit (unhit hit F x) t ≤
        (F.filter (hit x)).card := by
  let q := fun f => uniformAvg (fun a => if hit a f then 0 else 1)
  have hq f : 0 ≤ q f ∧ q f ≤ 1 := by
    have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    constructor
    · exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) hA.le
    · change (∑ a : A, if hit a f then (0 : ℝ) else 1) / Fintype.card A ≤ 1
      rw [div_le_one hA]
      calc
        _ ≤ ∑ _a : A, (1 : ℝ) := sum_le_sum fun a _ => by split <;> norm_num
        _ = _ := by simp
  have he : survivalForecast hit F t - survivalForecast hit (unhit hit F x) t =
      ∑ f ∈ F.filter (hit x), (q f) ^ t := by
    change (∑ f ∈ F, q f ^ t) - (∑ f ∈ F.filter (fun f => ¬hit x f), q f ^ t) = _
    have h := sum_filter_add_sum_filter_not F (hit x) (fun f => q f ^ t)
    linarith
  rw [he]
  refine ⟨sum_nonneg fun f _ => pow_nonneg (hq f).1 _, ?_⟩
  calc
    _ ≤ ∑ _f ∈ F.filter (hit x), (1 : ℝ) :=
      sum_le_sum fun f _ => pow_le_one₀ (hq f).1 (hq f).2
    _ = _ := by simp

end

/-! ## Controlling deletion fluctuations by the mean squared edge load -/

section
open Finset

private lemma avg_le {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    uniformAvg f ≤ uniformAvg g := div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x)
      (Nat.cast_nonneg _)

private lemma avg_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    uniformAvg (fun x => f x + g x) = uniformAvg f + uniformAvg g := by
  simp only [uniformAvg, sum_add_distrib, add_div]

private lemma mean_square_shift {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (c : ℝ) :
    uniformAvg (fun x => (f x - c) ^ 2) =
      uniformAvg (fun x => (f x - uniformAvg f) ^ 2) + (uniformAvg f - c) ^ 2 := by
  let m := uniformAvg f
  have he (x : A) : (f x - c) ^ 2 = (f x - m) ^ 2 + (2 * (m - c) * f x + (c ^ 2 - m ^ 2)) := by
    ring
  simp only [he, avg_add, uniformAvg_const]
  have hs : uniformAvg (fun x => 2 * (m - c) * f x) = 2 * (m - c) * m := by
    simp only [uniformAvg, m, ← mul_sum, mul_div_assoc]
  rw [hs]
  change _ + (2 * (m - c) * m + _) = _ + (m - c) ^ 2
  ring

/- **Variance from the mean squared deletion load.** In each of $t$ independent uniform draws
from a finite nonempty pool, remove each candidate hit by the draw. For each pool object $x$ let
$L_x$ count the candidates it hits in the initial finite family. The variance of the final number
of surviving candidates is at most $t$ times the uniform mean of $L_x^2$. The center is the sum
of the individual survival probabilities. This estimate requires no maximum-load cutoff.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (104)–(106))][kahn2023shamir];
the squared-load alternative to truncation is derived here. -/
private lemma survivor_variance {A B : Type*} [Fintype A] [Nonempty A] (hit : A → B → Prop)
    [∀ x, DecidablePred (hit x)] (F : Finset B) (t : ℕ) :
    uniformAvg (fun w : Fin t → A => ((survivorCount hit F w : ℝ) - survivalForecast hit F t) ^ 2) ≤
      t * uniformAvg (fun x => (((F.filter (hit x)).card : ℝ) ^ 2)) := by
  classical
  induction t generalizing F with
  | zero => simp [uniformAvg, survivorCount, survivalForecast]
  | succ t ih =>
    let G := unhit hit F
    let C := survivalForecast hit F (t + 1)
    let h := fun x => survivalForecast hit (G x) t
    let B₂ := uniformAvg (fun x => (((F.filter (hit x)).card : ℝ) ^ 2))
    have hmean : uniformAvg h = C := (survivalForecast_succ hit F t).symm
    have hshift := mean_square_shift h (survivalForecast hit F t)
    rw [hmean] at hshift
    have hsingle : uniformAvg (fun x => (h x - C) ^ 2) ≤ B₂ := by
      apply le_trans _ (avg_le (f := fun x => (h x - survivalForecast hit F t) ^ 2) ?_)
      · linarith only [hshift, sq_nonneg (C - survivalForecast hit F t)]
      · intro x
        have hh := forecast_loss hit F t x
        change (survivalForecast hit (unhit hit F x) t - survivalForecast hit F t) ^ 2 ≤ _
        rw [← neg_sub, neg_sq]
        exact pow_le_pow_left₀ hh.1 hh.2 2
    have hinner (x : A) : uniformAvg (fun w : Fin t → A =>
        ((survivorCount hit (G x) w : ℝ) - C) ^ 2) ≤ t * B₂ + (h x - C) ^ 2 := by
      rw [mean_square_shift, survivor_mean]
      apply add_le_add _ le_rfl
      apply (ih (G x)).trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply avg_le
      intro y
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ F)))
    rw [uniformAvg_succ]
    simp only [survivorCount_cons]
    apply (avg_le hinner).trans
    rw [avg_add, uniformAvg_const, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add le_rfl hsingle

open Classical in
/- **Two-sided tail from squared deletion loads.** For a finite candidate family, a nonempty
finite uniform draw pool, $t$ independent draws and $z>0$, the probability that the survivor
count differs from its exact forecast by at least $z$ is at most $t\mathbb{E}_x[L_x^2]/z^2$.
Here $L_x$ is the number of original candidates hit by the object $x$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (104)–(106))][kahn2023shamir];
this second-moment bound is derived here. -/
private lemma squared_load_tail {A B : Type*} [Fintype A] [Nonempty A] (hit : A → B → Prop)
    [∀ x, DecidablePred (hit x)] (F : Finset B) (t : ℕ) {z : ℝ} (hz : 0 < z) :
    ((univ.filter (fun w : Fin t → A => z ≤ |(survivorCount hit F w : ℝ) -
      survivalForecast hit F t|)).card : ℝ) / Fintype.card (Fin t → A) ≤
      t * uniformAvg (fun x => ((F.filter (hit x)).card : ℝ) ^ 2) / z ^ 2 := by
  classical
  let D := fun w : Fin t → A => (survivorCount hit F w : ℝ) - survivalForecast hit F t
  let E := univ.filter (fun w => z ≤ |D w|)
  have hh (w : Fin t → A) : (if z ≤ |D w| then z ^ 2 else 0) ≤ D w ^ 2 := by
    split_ifs with h
    · simpa only [sq_abs] using pow_le_pow_left₀ hz.le h 2
    · exact sq_nonneg _
  have hsum := sum_le_sum (s := univ) (fun w _ => hh w)
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hsum
  have hu := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin t → A)))
  have hvar := survivor_variance hit F t
  change (E.card : ℝ) / _ ≤ _
  rw [le_div_iff₀ (sq_pos_of_pos hz), div_mul_eq_mul_div]
  exact hu.trans hvar

end

/-! ## Passing from independent draws to a uniform subset -/

section
open Finset

private lemma range_fiber_card {A : Type*} [Fintype A] [DecidableEq A] {t : ℕ} (S : Finset A)
    (hc : S.card = t) :
    (univ.filter (fun w : Fin t → A => univ.image w = S)).card = t.factorial := by
  classical
  let X := {w : Fin t → A // univ.image w = S}
  let restrict (w : X) (i : Fin t) : ↥S :=
    ⟨w.val i, w.prop.subset (mem_image_of_mem _ (mem_univ i))⟩
  have inj (w : X) : Function.Injective (restrict w) := by
    have h : (univ.image w.val).card = (univ : Finset (Fin t)).card := by simp [w.prop, hc]
    intro i j he
    exact (card_image_iff.mp h) (mem_univ i) (mem_univ j) (congrArg Subtype.val he)
  let toE (w : X) : Fin t ≃ ↥S := Equiv.ofBijective (restrict w)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj w, by simp [hc]⟩)
  have image_eq (e : Fin t ≃ ↥S) : univ.image (fun i => (e i).val) = S := by
    ext a
    exact ⟨fun ha => by obtain ⟨i, _, rfl⟩ := mem_image.mp ha; exact (e i).prop,
      fun ha => ⟨e.symm ⟨a, ha⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)⟩
        |> mem_image.mpr⟩
  let e : X ≃ (Fin t ≃ ↥S) :=
    { toFun := toE
      invFun := fun e => ⟨fun i => (e i).val, image_eq e⟩
      left_inv := fun _ => rfl
      right_inv := fun e => Equiv.ext fun _ => Subtype.ext rfl }
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr e).trans (by rw [Fintype.card_equiv (Fintype.equivOfCardEq
    (by simp [hc])), Fintype.card_fin])

-- Every t-element range has exactly t! word preimages; this simultaneously enforces distinctness.
private lemma range_event_count {A : Type*} [Fintype A] [DecidableEq A] {t : ℕ}
    (B : Finset (Finset A))
    (hB : ∀ S ∈ B, S.card = t) :
    (univ.filter (fun w : Fin t → A => univ.image w ∈ B)).card = B.card * t.factorial := by
  rw [← sum_card_fiberwise_eq_card_filter univ B (fun w : Fin t → A => univ.image w)]
  rw [sum_congr rfl (fun S hS => range_fiber_card S (hB S hS))]
  simp

private lemma distinct_count_lower {m t : ℕ} (ht : t ≤ m) (hm : 0 < m) :
    (1 - (t : ℝ) ^ 2 / m) * (m : ℝ) ^ t ≤ m.descFactorial t := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  induction t with
  | zero => simp
  | succ t ih =>
    have htm := Nat.le_of_succ_le ht
    have h := mul_le_mul_of_nonneg_left (ih htm)
      (show 0 ≤ (m : ℝ) - t by exact sub_nonneg.mpr (by exact_mod_cast htm))
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub htm, Nat.cast_succ, pow_succ (m : ℝ) t]
    apply le_trans _ h
    apply le_of_sub_nonneg
    have he : ((m : ℝ) - t) * ((1 - (t : ℝ) ^ 2 / m) * (m : ℝ) ^ t) -
        (1 - ((t : ℝ) + 1) ^ 2 / m) * ((m : ℝ) ^ t * m) =
          (m : ℝ) ^ t * (t + 1 + (t : ℝ) ^ 3 / m) := by field_simp; ring
    rw [he]; positivity

-- Any event for a uniform subset transfers from a word event on distinct draws. The factor
-- two applies whenever the elementary birthday bound gives distinctness probability ≥ 1/2.
open Classical in
private lemma subset_failure_le_iid {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A] {t : ℕ}
    (ht : t ≤ Fintype.card A)
    (hrare : 2 * t ^ 2 ≤ Fintype.card A) (P : Finset A → Prop) (Q : (Fin t → A) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (himp : ∀ w, (univ.image w).card = t → P (univ.image w) → Q w) :
    ((((univ : Finset A).powersetCard t).filter P).card : ℝ) /
      (univ.powersetCard t : Finset (Finset A)).card ≤
      2 * ((univ.filter Q).card : ℝ) / Fintype.card (Fin t → A) := by
  classical
  let L := (univ : Finset A).powersetCard t
  let B := L.filter P
  let m := Fintype.card A
  have he := range_event_count B (fun S h => (mem_powersetCard.mp (mem_filter.mp h).1).2)
  have hsub : univ.filter (fun w : Fin t → A => univ.image w ∈ B) ⊆ univ.filter Q := by
    intro w hw
    obtain ⟨hL, hp⟩ := mem_filter.mp (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _, himp w (mem_powersetCard.mp hL).2 hp⟩
  have hb : B.card * t.factorial ≤ (univ.filter Q).card := he ▸ card_le_card hsub
  have hm : 0 < m := Fintype.card_pos
  have hnum := distinct_count_lower ht hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (t : ℝ) ^ 2 / m := by
    have h : 2 * (t : ℝ) ^ 2 ≤ m := by exact_mod_cast hrare
    field_simp; linarith
  have hC : L.card = m.choose t := by simp [L, m]
  have hD := (mul_le_mul_of_nonneg_right hhalf (pow_nonneg hm'.le t)).trans hnum
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← hC] at hD
  have hL₀ : 0 < (L.card : ℝ) := by rw [hC]; exact_mod_cast Nat.choose_pos ht
  have hp₀ : 0 < (m : ℝ) ^ t := pow_pos hm' t
  change (B.card : ℝ) / L.card ≤ _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_le_div_iff₀ hL₀ hp₀]
  have hb' : (B.card : ℝ) * t.factorial ≤ (univ.filter Q).card := by exact_mod_cast hb
  nlinarith only [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) B.card),
    mul_le_mul_of_nonneg_right hb' hL₀.le]

end

/-! ## Fixed-size deletion concentration without a heavy-edge conditioning event -/

section
open Finset

private lemma pool_compare {α : Type*} [DecidableEq α] (U : Finset α) (hu : U.Nonempty)
    {t : ℕ} (ht : t ≤ U.card) (ht₂ : 2 * t ^ 2 ≤ U.card) (P : Finset α → Prop) [DecidablePred P] :
    (((U.powersetCard t).filter P).card : ℝ) / (U.powersetCard t).card ≤
      2 * ((univ.filter (fun w : Fin t → ↥U => P (univ.image (fun i => (w i).val)))).card : ℝ) /
        Fintype.card (Fin t → ↥U) := by
  classical
  let inhabitedPool : Nonempty (↥U) := hu.to_subtype
  let emb := Function.Embedding.subtype (fun x => x ∈ U)
  let S := (univ : Finset (↥U)).powersetCard t
  have hh (w : Fin t → ↥U) : (univ.image w).map emb = univ.image (fun i => (w i).val) := by
    rw [map_eq_image, image_image]; rfl
  have hb := subset_failure_le_iid (A := ↥U) (by simpa only [Fintype.card_coe] using ht)
    (by simpa only [Fintype.card_coe] using ht₂) (fun T => P (T.map emb))
    (fun w => P (univ.image (fun i => (w i).val))) (fun w _ h => hh w ▸ h)
  have hU : (univ : Finset (↥U)).map emb = U := by rw [univ_eq_attach]; exact attach_map_val
  have he : U.powersetCard t = S.map (mapEmbedding emb).toEmbedding :=
    (congrArg (fun A : Finset α => A.powersetCard t) hU.symm).trans (powersetCard_map emb t univ)
  rw [he, filter_map, card_map, card_map]
  apply le_trans _ hb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro T hT
  simpa only [mem_filter, Function.comp_apply, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    S] using hT

private lemma constant_forecast {α : Type*} [DecidableEq α] (U : Finset α) (hu : U.Nonempty)
    (F : Finset (Finset α)) {k : ℕ} (hf : ∀ M ∈ F, M ⊆ U ∧ M.card = k) (t : ℕ) :
    survivalForecast (fun x : ↥U => fun M : Finset α => x.val ∈ M) F t =
      F.card * (1 - k / (U.card : ℝ)) ^ t := by
  have hpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hu)
  have hq (M : Finset α) (hm : M ∈ F) : uniformAvg (fun x : ↥U => if x.val ∈ M then 0 else 1) =
      1 - k / (U.card : ℝ) := by
    have he (x : α) : (if x ∈ M then (0 : ℝ) else 1) = if x ∉ M then 1 else 0 := by
      by_cases hx : x ∈ M <;> simp [hx]
    have hs := U.sum_subtype (p := fun x : α => x ∈ U) (F := inferInstanceAs (Fintype ↥U))
      (fun _ => Iff.rfl) (fun x => if x ∉ M then (1 : ℝ) else 0)
    rw [uniformAvg, Fintype.card_coe]
    simp only [he, ← hs, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hd : U.filter (fun x => x ∉ M) = U \ M := by ext x; simp
    rw [hd, card_sdiff_of_subset (hf M hm).1, Nat.cast_sub (card_le_card (hf M hm).1),
      (hf M hm).2, sub_div, div_self hpos.ne']
  unfold survivalForecast
  rw [sum_congr rfl (fun M hM => congrArg (· ^ t) (hq M hM)), sum_const, nsmul_eq_mul]

/- **Survival tail for a uniform deletion set.** Let $U$ be a nonempty finite pool and let
$F$ consist of $k$-element subsets of $U$. Delete a uniform $t$-subset $T$, where $t\leq|U|$
and $2t^2\leq|U|$. Put $L_x=|\{M\in F:x\in M\}|$ and $q=(1-k/|U|)^t$. For $z>0$, the
probability that the number of candidates disjoint from $T$ differs from $q|F|$ by at least $z$
is at most $2t\sum_{x\in U}L_x^2/(|U|z^2)$. The center is the exact independent-draw mean,
not the mean conditional on distinctness.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (96)–(106))][kahn2023shamir];
the finite second-moment estimate is derived here. -/
private lemma uniform_deletion_tail {α : Type*} [DecidableEq α] (U : Finset α) (hu : U.Nonempty)
    (F : Finset (Finset α)) {k : ℕ} (hf : ∀ M ∈ F, M ⊆ U ∧ M.card = k)
    {t : ℕ} (ht : t ≤ U.card) (ht₂ : 2 * t ^ 2 ≤ U.card) {z : ℝ} (hz : 0 < z) :
    let μ := F.card * (1 - k / (U.card : ℝ)) ^ t
    (((U.powersetCard t).filter (fun T => z ≤ |((F.filter (Disjoint · T)).card : ℝ) - μ|)).card :
      ℝ) / (U.powersetCard t).card ≤ 2 * t * (∑ x ∈ U, ((F.filter (x ∈ ·)).card : ℝ) ^ 2) /
        (U.card * z ^ 2) := by
  classical
  let inhabitedPool : Nonempty (↥U) := hu.to_subtype
  let hit := fun x : ↥U => fun M : Finset α => x.val ∈ M
  let μ := F.card * (1 - k / (U.card : ℝ)) ^ t
  let P := fun T : Finset α => z ≤ |((F.filter (Disjoint · T)).card : ℝ) - μ|
  have hcnt (w : Fin t → ↥U) : F.filter (Disjoint · (univ.image (fun i => (w i).val))) =
      F.filter (fun M => ∀ i, ¬hit (w i) M) := by
    apply filter_congr
    intro M _
    simp only [disjoint_left, mem_image, mem_univ, true_and, hit]
    grind
  have he := constant_forecast U hu F hf t
  change survivalForecast hit F t = μ at he
  have h := squared_load_tail hit F t hz
  rw [he] at h
  have hprob := pool_compare U hu ht ht₂ P
  simp only [P, hcnt] at hprob
  apply hprob.trans
  rw [mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
  have hs := U.sum_subtype (p := fun x : α => x ∈ U) (F := inferInstanceAs (Fintype ↥U))
      (fun _ => Iff.rfl) (fun x => ((F.filter (x ∈ ·)).card : ℝ) ^ 2)
  simp only [uniformAvg, Fintype.card_coe, hit, ← hs, div_eq_mul_inv, mul_inv_rev]
  ring

end

/-! ## Deleting from the full edge pool of a residual matching problem -/

section
open Finset Real

private lemma squared_load_sum {α : Type*} (G : Finset α) (w : α → ℝ)
    {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (hw : ∀ e ∈ G, 0 ≤ w e ∧ w e ≤ L)
    (hs : ∑ e ∈ G, w e = k * L) :
    ∑ e ∈ G, w e ^ 2 ≤ (k * L ^ 2) * (k / G.card +
      ∑ e ∈ G, |w e / (k * L) - (G.card : ℝ)⁻¹|) := by
  let u := fun e => w e / (k * L)
  let r := (G.card : ℝ)⁻¹
  have hpoint (e : α) (he : e ∈ G) : w e ^ 2 ≤ w e * (k * L * r) +
      k * L ^ 2 * |u e - r| := by
    have h₁ : w e * (u e - r) ≤ L * |u e - r| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (hw e he).1).trans
        (mul_le_mul_of_nonneg_right (hw e he).2 (abs_nonneg _))
    have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_pos hk hL).le
    have hcancel : k * L * u e = w e := by dsimp only [u]; field_simp
    nlinarith only [h₂, congrArg (w e * ·) hcancel]
  have h := sum_le_sum hpoint
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, hs] at h
  dsimp only [u, r] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- **Deletion concentration for a fixed residual matching weight.** Let $G=H-Z$ be a
nonempty triple system on $3k$ surviving vertices, with $k>0$ and $L>0$ perfect matchings.
Choose a nonempty pool $U$ containing every edge of $G$; it need not contain all of $H$.
Delete a uniform $t$-subset $T$ of $U$, with $t\leq |U|$ and $2t^2\leq |U|$. Write
$q=(1-k/|U|)^t$ and let $g$ be the sum over $e\in G$ of the absolute differences between
$\Phi(G-e)/(kL)$ and $1/|G|$. For $u>0$, the probability that the new residual weight differs
from $qL$ by at least $uL$ is at most $2(tk/|U|)(k/|G|+g)/u^2$. All matchings and weights are
actual counts. No heavy edge is excluded from the sample.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Section 9, (88)–(89), (96)–(106))][kahn2023shamir]; the squared-load tail is derived here. -/
lemma forward_weight_tail {α : Type*} [DecidableEq α] (V Z : Finset α) (H U : Finset (Finset α))
    {k t : ℕ} (hk : 0 < k) (hV : (V \ Z).card = 3 * k)
    (hG : survivingEdges H Z ⊆ (V \ Z).powersetCard 3) (hpool : survivingEdges H Z ⊆ U)
    (hL : (matchings (V \ Z) (survivingEdges H Z)).Nonempty) (hU : U.Nonempty)
    (ht : t ≤ U.card) (ht₂ : 2 * t ^ 2 ≤ U.card) {u : ℝ} (hu : 0 < u) :
    let W := V \ Z
    let G := survivingEdges H Z
    let L := (matchWeight V H Z : ℝ)
    let g := ∑ e ∈ G, |(matchWeight W G e : ℝ) / (k * L) - (G.card : ℝ)⁻¹|
    let q := (1 - k / (U.card : ℝ)) ^ t
    (((U.powersetCard t).filter (fun T => u * L ≤ |(matchWeight V (H \ T) Z : ℝ) - L * q|)).card :
      ℝ) / (U.powersetCard t).card ≤
        2 * (t * k / (U.card : ℝ)) * (k / (G.card : ℝ) + g) / u ^ 2 := by
  classical
  let W := V \ Z
  let G := survivingEdges H Z
  let F := matchings W G
  let L := (F.card : ℝ)
  let w := fun e : Finset α => (((F.filter (e ∈ ·)).card : ℕ) : ℝ)
  let g := ∑ e ∈ G, |(matchWeight W G e : ℝ) / (k * L) - (G.card : ℝ)⁻¹|
  have hL₀ : 0 < L := Nat.cast_pos.mpr (card_pos.mpr hL)
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hU₀ : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hU)
  have htr (e : Finset α) (he : e ∈ G) := mem_powersetCard.mp (hG he)
  have hweight (e : Finset α) (he : e ∈ G) : w e = matchWeight W G e := by
    apply Nat.cast_inj.mpr
    have hne : e.Nonempty := card_pos.mp (by rw [(htr e he).2]; decide)
    exact (matchWeight_eq_containing he (htr e he).1 hne).symm
  have hs : (∑ e ∈ G, w e) = (k : ℝ) * L := by
    rw [sum_congr rfl hweight, ← Nat.cast_sum, sum_matchWeight W G hV
      (fun e he => ⟨(htr e he).2, (htr e he).1⟩), Nat.cast_mul, mul_comm]
  have hcost := squared_load_sum G w hk₀ hL₀ (fun e _ => ⟨Nat.cast_nonneg _,
    Nat.cast_le.mpr (card_filter_le ..)⟩) hs
  have hg : (∑ e ∈ G, |w e / (k * L) - (G.card : ℝ)⁻¹|) = g :=
    sum_congr rfl fun e he => by rw [hweight e he]
  rw [hg] at hcost
  have hz (e : Finset α) (he : e ∉ G) : w e = 0 := by
    have hnil : F.filter (e ∈ ·) = ∅ := filter_eq_empty_iff.mpr fun M hM heM =>
      he ((mem_matchings.mp hM).1 heM)
    simp only [w, hnil, card_empty, Nat.cast_zero]
  have hsum : (∑ e ∈ U, w e ^ 2) = ∑ e ∈ G, w e ^ 2 :=
    (sum_subset hpool (fun e _ he => by rw [hz e he]; norm_num)).symm
  have hf (M : Finset (Finset α)) (hM : M ∈ F) : M ⊆ U ∧ M.card = k :=
    ⟨(mem_matchings.mp hM).1.trans hpool, size_of_triple_matching hV (fun e he => (htr e he).2) hM⟩
  have htail := uniform_deletion_tail U hU F hf ht ht₂ (mul_pos hu hL₀)
  have hdel (T : Finset (Finset α)) : matchWeight V (H \ T) Z = (F.filter (Disjoint · T)).card :=
    congrArg Finset.card (family_after_deletions V Z H T)
  simp only [hdel]
  apply htail.trans
  change 2 * t * (∑ e ∈ U, w e ^ 2) / (U.card * (u * L) ^ 2) ≤
    2 * (t * k / (U.card : ℝ)) * (k / (G.card : ℝ) + g) / u ^ 2
  rw [hsum]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcost
    (by positivity : 0 ≤ 2 * (t : ℝ))) (by positivity))
  apply le_of_eq
  field_simp

end

end MathlibExt.Combinatorics.Shamir
