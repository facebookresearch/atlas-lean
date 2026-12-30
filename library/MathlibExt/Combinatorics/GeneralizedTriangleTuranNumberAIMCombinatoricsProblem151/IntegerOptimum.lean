/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151.Stability

/-!
# Comparing integer blow-ups

Moving one unit from a largest part to a smallest one compares two marginal counts at the
same smaller vector. Incidences through one and two points bound these counts. At rounded
sizes, all terms of degree below five in the deviations depend only on the number of larger
parts. The remaining term counts blocks on those parts; use the complementary expansion when
there are at least seven. A separate average-marginal estimate controls the increment needed
for the vertex deletion argument.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted

namespace FiveTriangle

open Finset

variable {n : ℕ} {D : Finset (Finset (Fin 11))}

private def marginal (D : Finset (Finset (Fin 11))) (x : Fin 11 → ℕ) (i : Fin 11) : ℕ :=
  ∑ B ∈ D, if i ∈ B then ∏ j ∈ B.erase i, x j else 0

private lemma count_succ (D : Finset (Finset (Fin 11))) (x : Fin 11 → ℕ) (i : Fin 11) :
    count D (Function.update x i (x i + 1)) = count D x + marginal D x i := by
  unfold count marginal
  rw [← sum_add_distrib]
  refine sum_congr rfl fun B hb => ?_
  by_cases hi : i ∈ B
  · rw [ite_eq_left hi, prod_update_of_mem hi, sdiff_singleton_eq_erase, add_mul, one_mul,
      mul_prod_erase _ _ hi]
  · rw [ite_eq_right hi, prod_update_of_notMem hi, add_zero]

private lemma product_bracket {a b : ℕ} (hab : a ≤ b) (x : Fin 11 → ℕ)
    (hx : ∀ i, a ≤ x i ∧ x i ≤ b) (T : Finset (Fin 11)) (ht : T.card = 4) :
    a ^ 4 + (∑ i ∈ T, (x i - a)) * a ^ 3 ≤ ∏ i ∈ T, x i ∧
    (∏ i ∈ T, x i) ≤ a ^ 4 + (∑ i ∈ T, (x i - a)) * b ^ 3 := by
  have h := prod_add_ordered T (fun _ => a) (fun i => x i - a)
  simp only [Nat.add_sub_of_le (hx _).1, prod_const, ht] at h
  have bounds (i : Fin 11) (hi : i ∈ T) :
      let S := T.filter (· < i)
      let U := T.filter (i < ·)
      a ^ 3 ≤ (∏ j ∈ S, x j) * a ^ U.card ∧
        (∏ j ∈ S, x j) * a ^ U.card ≤ b ^ 3 := by
    intro S U
    have hc : S.card + U.card = 3 := by
      have he : S ∪ U = T.erase i := by
        ext j
        simp only [S, U, mem_union, mem_filter, mem_erase]
        grind
      have hd : Disjoint S U := by
        exact disjoint_left.mpr fun j hj hj' => (mem_filter.mp hj).2.not_gt (mem_filter.mp hj').2
      rw [← card_union_of_disjoint hd, he, card_erase_of_mem hi, ht]
    rw [← hc, pow_add, pow_add]
    constructor
    · apply Nat.mul_le_mul_right
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun j _ => (hx j).1
    · refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left hab _)
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun j _ => (hx j).2
  rw [h, sum_mul, sum_mul]
  constructor
  · apply Nat.add_le_add_left
    refine sum_le_sum fun i hi => ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (bounds i hi).1
  · apply Nat.add_le_add_left
    refine sum_le_sum fun i hi => ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (bounds i hi).2

private lemma marginal_bracket (hd : IsSteinerSystem 4 5 11 D) {a b : ℕ} (hab : a ≤ b)
    (x : Fin 11 → ℕ) (hx : ∀ i, a ≤ x i ∧ x i ≤ b) (i : Fin 11) :
    let u := ∑ j ∈ univ.erase i, (x j - a)
    30 * a ^ 4 + 12 * u * a ^ 3 ≤ marginal D x i ∧
      marginal D x i ≤ 30 * a ^ 4 + 12 * u * b ^ 3 := by
  intro u
  let S := D.filter (i ∈ ·)
  have hs : S.card = 30 := by
    have e := incidence hd {i} (by simp)
    norm_num [Nat.choose] at e
    unfold S
    omega
  have hp (j : Fin 11) (hj : j ∈ univ.erase i) :
      (S.filter (fun B => j ∈ B.erase i)).card = 12 := by
    have hji := (mem_erase.mp hj).1
    have e := incidence hd {i, j} (by simp [hji.symm])
    norm_num [hji.symm, Nat.choose] at e
    have he : S.filter (fun B => j ∈ B.erase i) = D.filter ({i, j} ⊆ ·) := by
      ext B
      simp [S, hji, insert_subset_iff, and_assoc]
    rw [he]
    omega
  have hsum : (∑ B ∈ S, ∑ j ∈ B.erase i, (x j - a)) = 12 * u := by
    calc
      _ = ∑ B ∈ S, ∑ j ∈ univ.erase i, if j ∈ B.erase i then x j - a else 0 := by
        refine sum_congr rfl fun B hb => ?_
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr]
        exact erase_subset_erase i (subset_univ B)
      _ = _ := by
        rw [sum_comm]
        unfold u
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [← sum_filter, sum_const, hp j hj, smul_eq_mul]
  have hbr (B) (hb : B ∈ S) := product_bracket hab x hx (B.erase i)
    (by rw [card_erase_of_mem (mem_filter.mp hb).2, hd.1 B (mem_filter.mp hb).1])
  have hlow := sum_le_sum (s := S) fun B hb => (hbr B hb).1
  have hupp := sum_le_sum (s := S) fun B hb => (hbr B hb).2
  rw [sum_add_distrib, sum_const, hs, smul_eq_mul, ← sum_mul, hsum] at hlow hupp
  unfold marginal
  rw [← sum_filter]
  exact ⟨hlow, hupp⟩

private lemma numerical_move (a d s : ℕ) (ha : 1000 * d ≤ a) (hs : s ≤ 22 * d) :
    s * (a + 2 * d) ^ 3 ≤ (s + d) * a ^ 3 := by
  suffices e : 22 * d * (6 * a ^ 2 * d + 12 * a * d ^ 2 + 8 * d ^ 3) ≤ d * a ^ 3 by
    have hl := (Nat.mul_le_mul_right (6 * a ^ 2 * d + 12 * a * d ^ 2 + 8 * d ^ 3) hs).trans e
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha
  rw [hk]
  ring_nf
  omega

private lemma move (hd : IsSteinerSystem 4 5 11 D) (x : Fin 11 → ℕ) (i j : Fin 11)
    (hmin : ∀ k, x j ≤ x k) (hmax : ∀ k, x k ≤ x j + 2 * (x i - x j))
    (hclose : 1000 * (x i - x j) ≤ x j) : marginal D x i ≤ marginal D x j := by
  let a := x j
  let d := x i - x j
  let u := fun k => ∑ t ∈ univ.erase k, (x t - a)
  have he : u j = u i + d := by
    have h1 := sum_erase_add univ (fun t => x t - a) (mem_univ i)
    have h2 := sum_erase_add univ (fun t => x t - a) (mem_univ j)
    rw [show x j - a = 0 by exact Nat.sub_self _, add_zero] at h2
    exact h2.trans h1.symm
  have hu : u i ≤ 22 * d := by
    have hsum := sum_le_card_nsmul (univ.erase i) (fun t => x t - a) (2 * d)
      (fun t _ => by have := hmax t; unfold a d; omega)
    refine hsum.trans ?_
    rw [smul_eq_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by simp)
  have hbr := marginal_bracket hd (show a ≤ a + 2 * d by omega) x (fun k => ⟨hmin k, hmax k⟩)
  apply (hbr i).2.trans
  apply le_trans _ (hbr j).1
  have hq := numerical_move a d (u i) hclose hu
  rw [← he] at hq
  change 30 * a ^ 4 + 12 * u i * (a + 2 * d) ^ 3 ≤ 30 * a ^ 4 + 12 * u j * a ^ 3
  rw [mul_assoc, mul_assoc 12]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _

private def extra (D : Finset (Finset (Fin 11))) (S : Finset (Fin 11)) := (D.filter (· ⊆ S)).card

private noncomputable def common (a z : ℝ) (r : ℕ) :=
  ∑ k ∈ range 5, (r.choose k : ℝ) * (((11 - k).choose (4 - k) : ℝ) / (5 - k).choose (4 - k)) *
    z ^ k * a ^ (5 - k)

private lemma expand (hd : IsSteinerSystem 4 5 11 D) (S : Finset (Fin 11)) (a z : ℝ) :
    weight D (fun i => (if i ∈ S then z else 0) + a) =
      common a z S.card + extra D S * z ^ 5 := by
  let f := fun (B T : Finset (Fin 11)) => if T ⊆ B then z ^ T.card * a ^ (5 - T.card) else 0
  have hB (B : Finset (Fin 11)) (hb : B ∈ D) :
      (∏ i ∈ B, ((if i ∈ S then z else 0) + a)) = ∑ T ∈ S.powerset, f B T := by
    rw [prod_add (fun i => if i ∈ S then z else 0) (fun _ => a)]
    have e : S.powerset.filter (· ⊆ B) = B.powerset.filter (· ⊆ S) := by
      ext T
      simp [and_comm]
    unfold f
    rw [← sum_filter, e, sum_filter]
    refine sum_congr rfl fun T ht => ?_
    rw [prod_ite_zero, prod_const, prod_const, card_sdiff_of_subset (mem_powerset.mp ht),
      hd.1 B hb, ite_mul, zero_mul]
    simp only [subset_iff]
    split <;> simp_all only
  have hk (k : ℕ) (hk : k < 5) (T : Finset (Fin 11)) (ht : T ∈ S.powersetCard k) :
      (∑ B ∈ D, f B T) =
      (((11 - k).choose (4 - k) : ℝ) / (5 - k).choose (4 - k)) * z ^ k * a ^ (5 - k) := by
    have ht' := (mem_powersetCard.mp ht).2
    have he := incidence hd T (by omega)
    rw [ht'] at he
    have hpos : 0 < (5 - k).choose (4 - k) := Nat.choose_pos (by omega)
    have hcast : ((D.filter (T ⊆ ·)).card : ℝ) =
        ((11 - k).choose (4 - k) : ℝ) / (5 - k).choose (4 - k) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast he
    unfold f
    rw [← sum_filter, sum_const, nsmul_eq_mul, hcast, ht', mul_assoc]
  have h5 : (∑ T ∈ S.powersetCard 5, ∑ B ∈ D, f B T) = extra D S * z ^ 5 := by
    rw [sum_comm]
    calc
      _ = ∑ B ∈ D, if B ⊆ S then z ^ 5 else 0 := by
        refine sum_congr rfl fun B hb => ?_
        have hsingle : ∀ T ∈ S.powersetCard 5, T ≠ B → f B T = 0 := by
          intro T ht hn
          have hn' : ¬ T ⊆ B := fun hsub => hn (eq_of_subset_of_card_le hsub
            (by rw [(mem_powersetCard.mp ht).2, hd.1 B hb]))
          simp [f, hn']
        by_cases hbs : B ⊆ S
        · rw [sum_eq_single_of_mem B (mem_powersetCard.mpr ⟨hbs, hd.1 B hb⟩) hsingle]
          simp [f, hd.1 B hb, hbs]
        · rw [ite_eq_right hbs]
          exact sum_eq_zero fun T ht =>
            hsingle T ht (by rintro rfl; exact hbs (mem_powersetCard.mp ht).1)
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  unfold weight
  rw [sum_congr rfl hB, sum_comm, sum_powerset]
  have trunc : (∑ k ∈ range (S.card + 1), ∑ T ∈ S.powersetCard k, ∑ B ∈ D, f B T) =
      ∑ k ∈ range (5 + 1), ∑ T ∈ S.powersetCard k, ∑ B ∈ D, f B T := by
    by_cases hs : S.card ≤ 5
    · apply sum_subset (range_mono (by omega))
      intro k _ hn
      rw [powersetCard_eq_empty.mpr (by simp at hn; omega), sum_empty]
    · symm
      apply sum_subset (range_mono (by omega))
      intro k _ hn
      simp only [mem_range] at hn
      refine sum_eq_zero fun T ht => sum_eq_zero fun B hb => ?_
      have hn' : ¬ T ⊆ B := by
        intro hsub
        have := card_le_card hsub
        rw [(mem_powersetCard.mp ht).2, hd.1 B hb] at this
        omega
      simp [f, hn']
  rw [trunc, sum_range_succ, h5]
  congr 1
  unfold common
  refine sum_congr rfl fun k hkr => ?_
  rw [sum_congr rfl (hk k (mem_range.mp hkr)), sum_const, nsmul_eq_mul, card_powersetCard]
  ring

private lemma extra_small (hd : IsSteinerSystem 4 5 11 D) {S : Finset (Fin 11)} (hs : S.card ≤ 6) :
    extra D S ≤ 1 := by
  refine card_le_one.mpr ?_
  intro B hb C hc
  obtain ⟨hb, hb'⟩ := mem_filter.mp hb
  obtain ⟨hc, hc'⟩ := mem_filter.mp hc
  have hu := (card_le_card (union_subset hb' hc')).trans hs
  have h := card_union_add_card_inter B C
  rw [hd.1 B hb, hd.1 C hc] at h
  obtain ⟨T, ht, ht'⟩ := exists_subset_card_eq (s := B ∩ C) (show 4 ≤ (B ∩ C).card by omega)
  exact (hd.2 T ht').unique ⟨hb, ht.trans inter_subset_left⟩ ⟨hc, ht.trans inter_subset_right⟩

private lemma extra_empty (hd : IsSteinerSystem 4 5 11 D) {S : Finset (Fin 11)} (hs : S.card < 5) :
    extra D S = 0 := by
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro B hb
  obtain ⟨hb, hb'⟩ := mem_filter.mp hb
  exact (hd.1 B hb).not_lt ((card_le_card hb').trans_lt hs)

private def parts (a : ℕ) (S : Finset (Fin 11)) : Fin 11 → ℕ :=
  fun i => (if i ∈ S then 1 else 0) + a

private lemma rounded_formula (hd : IsSteinerSystem 4 5 11 D) (S : Finset (Fin 11)) (a : ℕ) :
    (count D (parts a S) : ℝ) = common a 1 S.card + extra D S := by
  simpa [parts, count, weight, apply_ite Nat.cast] using expand hd S a 1

private lemma rounded_compare {E : Finset (Finset (Fin 11))}
    (hd : IsSteinerSystem 4 5 11 D) (he : IsSteinerSystem 4 5 11 E)
    (S : Finset (Fin 11)) (a : ℕ) :
    ∃ T : Finset (Fin 11), T.card = S.card ∧ count E (parts a S) ≤ count D (parts a T) := by
  by_cases hs : S.card ≤ 6
  · obtain ⟨T, ht, hle⟩ : ∃ T : Finset (Fin 11), T.card = S.card ∧ extra E S ≤ extra D T := by
      by_cases h5 : S.card < 5
      · exact ⟨S, rfl, by rw [extra_empty he h5]; omega⟩
      obtain ⟨B, hb⟩ := card_pos.mp (show 0 < D.card by rw [card_design hd]; decide)
      obtain ⟨T, hbt, _, ht⟩ := exists_subsuperset_card_eq (subset_univ B)
        (show B.card ≤ S.card by rw [hd.1 B hb]; omega) (by simp; omega)
      exact ⟨T, ht, (extra_small he hs).trans (card_pos.mpr ⟨B, mem_filter.mpr ⟨hb, hbt⟩⟩)⟩
    refine ⟨T, ht, ?_⟩
    rw [← Nat.cast_le (α := ℝ), rounded_formula he, rounded_formula hd, ht]
    gcongr
  · have hh : Sᶜ.card < 5 := by rw [card_compl, Fintype.card_fin]; omega
    have hcast (F : Finset (Finset (Fin 11))) (hf : IsSteinerSystem 4 5 11 F) :
        (count F (parts a S) : ℝ) = common (a + 1) (-1) Sᶜ.card := by
      have h := expand hf Sᶜ (a + 1) (-1)
      rw [extra_empty hf hh, Nat.cast_zero, zero_mul, add_zero] at h
      rw [← h, count, Nat.cast_sum]
      refine sum_congr rfl fun B _ => ?_
      rw [Nat.cast_prod]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [parts, hi]
      ring
    exact ⟨S, rfl, by rw [← Nat.cast_le (α := ℝ), hcast E he, hcast D hd]⟩

private lemma gain_sum (x : Fin 11 → ℕ) (i : Fin 11) (f : ℕ → ℕ) :
    (∑ j, f (Function.update x i (x i + 1) j)) + f (x i) = (∑ j, f (x j)) + f (x i + 1) := by
  have he (j : Fin 11) (hj : j ∈ univ.erase i) :
      f (Function.update x i (x i + 1) j) = f (x j) := by
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [← sum_erase_add _ (fun j => f (Function.update x i (x i + 1) j)) (mem_univ i),
    sum_congr rfl he, Function.update_self, ← sum_erase_add _ (fun j => f (x j)) (mem_univ i)]
  omega

private lemma balance_sizes (hd : IsSteinerSystem 4 5 11 D)
    {E : Finset (Finset (Fin 11))} (he : IsSteinerSystem 4 5 11 E) (x : Fin 11 → ℕ)
    (hx : ∑ i, x i = n) (hclose : ∀ i j, 1000 * (x i - x j) ≤ x j) :
    count E x ≤ maxBlowUpSize D 5 n := by
  suffices h : ∀ k : ℕ, ∀ y : Fin 11 → ℕ, (∑ i, y i ^ 2) = k → (∑ i, y i) = n →
      (∀ i j, 1000 * (y i - y j) ≤ y j) → count E y ≤ maxBlowUpSize D 5 n from
    h _ x rfl hx hclose
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hk hy hc
    obtain ⟨i, _, hi⟩ := exists_max_image univ y univ_nonempty
    obtain ⟨j, _, hj⟩ := exists_min_image univ y univ_nonempty
    have hmin (t : Fin 11) := hj t (mem_univ t)
    have hmax (t : Fin 11) := hi t (mem_univ t)
    by_cases hgap : y j + 2 ≤ y i
    · have hne : j ≠ i := by rintro rfl; omega
      let z := Function.update y i (y i - 1)
      let w := Function.update z j (z j + 1)
      have hzi : z i = y i - 1 := Function.update_self ..
      have hzj : z j = y j := Function.update_of_ne hne ..
      have hyl : Function.update z i (z i + 1) = y := by
        rw [hzi, Nat.sub_add_cancel (by omega)]
        simp [z]
      have hz (t : Fin 11) : y j ≤ z t ∧ z t ≤ y i := by
        by_cases ht : t = i
        · rw [ht, hzi]
          omega
        · rw [show z t = y t from Function.update_of_ne ht ..]
          exact ⟨hmin _, hmax _⟩
      have hw (t : Fin 11) : y j ≤ w t ∧ w t ≤ y i := by
        by_cases ht : t = j
        · rw [ht, show w j = z j + 1 from Function.update_self .., hzj]
          omega
        · rw [show w t = z t from Function.update_of_ne ht ..]
          exact hz t
      have hclose' := hc i j
      have hmove := move he z i j (by rw [hzj]; exact fun t => (hz t).1)
        (fun t => by have := (hz t).2; omega) (by omega)
      have hle : count E y ≤ count E w := by
        calc
          _ = count E z + marginal E z i := by rw [← count_succ, hyl]
          _ ≤ count E z + marginal E z j := by omega
          _ = count E w := (count_succ E z j).symm
      apply hle.trans
      refine ih (∑ t, w t ^ 2) ?hk w rfl ?hsum ?hclose
      case hsum =>
        have e := gain_sum z i id
        rw [hyl] at e
        have f := gain_sum z j id
        change (∑ t, w t) + z j = (∑ t, z t) + (z j + 1) at f
        simp only [id] at e
        omega
      case hclose =>
        intro a b
        have := (hw a).2
        have := (hw b).1
        omega
      case hk =>
        have e := gain_sum z i (· ^ 2)
        rw [hyl] at e
        have f := gain_sum z j (· ^ 2)
        change (∑ t, w t ^ 2) + z j ^ 2 = (∑ t, z t ^ 2) + (z j + 1) ^ 2 at f
        have hij : z j < z i := by omega
        nlinarith
    · let S := univ.filter fun t => y t ≠ y j
      have heq : y = parts (y j) S := by
        funext t
        have := hmin t
        have := hmax t
        simp only [parts, S, mem_filter, mem_univ, true_and]
        split <;> omega
      obtain ⟨T, ht, hle⟩ := rounded_compare hd he S (y j)
      apply le_trans (b := count E (parts (y j) S)) (congrArg (count E) heq).le
      apply hle.trans
      apply count_le_max hd.1
      have hsum (U : Finset (Fin 11)) : (∑ t, parts (y j) U t) = U.card + 11 * y j := by
        simp [parts, sum_add_distrib]
      rw [hsum, ht, ← hsum, ← heq, hy]

lemma balance (hd : IsSteinerSystem 4 5 11 D)
    {E : Finset (Finset (Fin 11))} (he : IsSteinerSystem 4 5 11 E) (φ : Fin n → Fin 11)
    (hp : ∀ i, |((univ.filter fun j => φ j = i).card : ℝ) - n / 11| ≤ (n / 11 : ℝ) / 10 ^ 27) :
    (blowUp E 5 φ).card ≤ maxBlowUpSize D 5 n := by
  rw [card_blowUp he.1]
  apply balance_sizes hd he _ (sum_sizes φ)
  intro i j
  by_cases h : sizes φ i ≤ sizes φ j
  · simp [Nat.sub_eq_zero_of_le h]
  have hi := (abs_le.mp (hp i)).2
  have hj := (abs_le.mp (hp j)).1
  have h' : (1000 : ℝ) * ((sizes φ i : ℝ) - sizes φ j) ≤ sizes φ j := by
    unfold sizes
    linarith [show (0 : ℝ) ≤ n by positivity]
  have h'' : (1000 : ℝ) * ((sizes φ i - sizes φ j : ℕ) : ℝ) ≤ sizes φ j := by
    rwa [Nat.cast_sub (le_of_not_ge h)]
  exact_mod_cast h''

private lemma sum_marginal (hd : SetFamily.IsUniform D 5) (x : Fin 11 → ℕ) :
    ∑ i, x i * marginal D x i = 5 * count D x := by
  unfold marginal count
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun B hb => ?_
  calc
    _ = ∑ i ∈ B, ∏ j ∈ B, x j := by
      rw [show (∑ _i ∈ B, ∏ j ∈ B, x j) = ∑ _i ∈ univ.filter (· ∈ B), ∏ j ∈ B, x j by
        simp, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ B
      · rw [ite_eq_left hi, ite_eq_left hi, mul_prod_erase _ _ hi]
      · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]
    _ = _ := by rw [sum_const, hd B hb, smul_eq_mul]

private lemma step_count (hd : IsSteinerSystem 4 5 11 D) (n : ℕ) :
    n * maxBlowUpSize D 5 n + 5 * maxBlowUpSize D 5 n ≤ n * maxBlowUpSize D 5 (n + 1) := by
  obtain ⟨φ, _, heq⟩ := exists_mem_eq_sup (univ : Finset (Fin n → Fin 11)) univ_nonempty
    (fun φ => (blowUp D 5 φ).card)
  let x := sizes φ
  have hx : ∑ i, x i = n := sum_sizes φ
  have hg : maxBlowUpSize D 5 n = count D x := heq.trans (card_blowUp hd.1 φ)
  have hg' (i : Fin 11) : count D x + marginal D x i ≤ maxBlowUpSize D 5 (n + 1) := by
    rw [← count_succ]
    apply count_le_max hd.1
    rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
    have h := sum_erase_add univ x (mem_univ i)
    omega
  rw [hg, ← sum_marginal hd.1 x]
  calc
    _ = ∑ i, x i * (count D x + marginal D x i) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hx]
    _ ≤ ∑ i, x i * maxBlowUpSize D 5 (n + 1) := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hg' i)
    _ = _ := by rw [← sum_mul, hx]

set_option exponentiation.threshold 400 in
private lemma growth {n g g' a : ℝ} (hn : 0 < n) (ha : 0 ≤ a)
    (hlarge : 1800 * 10 ^ 400 ≤ n + 1) (hround : n + 1 ≤ 11 * a + 12)
    (hl : 66 * a ^ 5 ≤ g) (hs : n * g + 5 * g ≤ n * g') :
    g + (30 - 1 / 10 ^ 400) * ((n + 1) / 11) ^ 4 ≤ g' := by
  let u := (n + 1) / 11
  have hu : 0 < u := by unfold u; positivity
  have hq : 1800 * 10 ^ 400 / 11 ≤ u := by unfold u; linarith
  have hh := one_add_mul_sub_le_pow (show -1 ≤ a / u by linarith [div_nonneg ha hu.le]) 5
  rw [div_pow, le_div_iff₀ (by positivity)] at hh
  norm_num at hh
  field_simp at hh
  have hmul : 30 * 5 * (u - a) ≤ u / 10 ^ 400 := by
    have hau : u - a ≤ 12 / 11 := by unfold u; linarith
    rw [le_div_iff₀ (by positivity)]
    linarith only [hq, mul_le_mul_of_nonneg_right hau (show (0 : ℝ) ≤ 10 ^ 400 by positivity)]
  have he : (30 - 1 / 10 ^ 400) * u ^ 5 ≤ 30 * a ^ 5 := by
    rw [div_eq_mul_inv] at hmul ⊢
    linarith only [hh, mul_le_mul_of_nonneg_right hmul (show 0 ≤ u ^ 4 by positivity)]
  apply le_of_mul_le_mul_left _ hn
  have hn' : n ≤ 11 * u := by unfold u; linarith
  have hpos : 0 ≤ (30 - 1 / 10 ^ 400) * u ^ 4 := by
    apply mul_nonneg (by norm_num) (by positivity)
  change n * (g + (30 - 1 / 10 ^ 400) * u ^ 4) ≤ n * g'
  linarith [mul_le_mul_of_nonneg_right hn' hpos]

set_option exponentiation.threshold 2101 in
private lemma increment (hd : IsSteinerSystem 4 5 11 D) (hn : 10 ^ 2101 ≤ n) :
    (maxBlowUpSize D 5 n : ℝ) + (30 - 1 / 10 ^ 400) * ((n + 1) / 11 : ℝ) ^ 4 ≤
      maxBlowUpSize D 5 (n + 1) := by
  apply growth (a := ((n / 11 : ℕ) : ℝ))
  · exact_mod_cast (show 0 < n from lt_of_lt_of_le (by positivity) hn)
  · positivity
  · have hl : (1800 : ℕ) * 10 ^ 400 ≤ n + 1 := by
      apply le_trans _ (hn.trans (Nat.le_succ n))
      norm_num
    exact_mod_cast hl
  · exact_mod_cast (show n + 1 ≤ 11 * (n / 11) + 12 by omega)
  · exact_mod_cast rounded_lower hd n
  · exact_mod_cast step_count hd n

private lemma delete_vertex {G : Finset (Finset (Fin (n + 1)))}
    (hu : SetFamily.IsUniform G 5) (hf : ¬ ContainsGeneralizedTriangle 5 G)
    (v : Fin (n + 1)) :
    ∃ H : Finset (Finset (Fin n)), SetFamily.IsUniform H 5 ∧ ¬ ContainsGeneralizedTriangle 5 H ∧
      H.card + (G.filter (v ∈ ·)).card = G.card := by
  classical
  let f := v.succAboveEmb
  let A := G.filter (v ∉ ·)
  let g := fun B : Finset (Fin (n + 1)) => B.preimage f f.injective.injOn
  have hg (B) (hb : B ∈ A) : (g B).map f = B := by
    rw [map_eq_image, show g B = B.preimage f f.injective.injOn from rfl, image_preimage]
    refine filter_true_of_mem fun i hi => ?_
    exact Fin.exists_succAbove_eq (show i ≠ v from fun e => (mem_filter.mp hb).2 (e ▸ hi))
  let H := A.image g
  have hm (B) (hb : B ∈ H) : B.map f ∈ G := by
    obtain ⟨U, hu, rfl⟩ := mem_image.mp hb
    rw [hg U hu]
    exact (mem_filter.mp hu).1
  refine ⟨H, fun B hb => ?_, ?_, ?_⟩
  · simpa using hu _ (hm B hb)
  · rintro ⟨B, hb, C, hc, E, he, hbc, hsub, hdis⟩
    refine hf ⟨_, hm B hb, _, hm C hc, _, hm E he, ?_, ?_, ?_⟩
    · rwa [← map_inter, card_map]
    · rw [Finset.symmDiff_def, ← Finset.map_sdiff, ← Finset.map_sdiff, ← map_union]
      exact map_subset_map.mpr hsub
    · rwa [← map_inter, disjoint_map]
  · have hinj : Set.InjOn g ↑A := by
      intro B hb C hc heq
      exact (hg _ hb).symm.trans ((congrArg (map f) heq).trans (hg _ hc))
    rw [show H = A.image g from rfl, card_image_of_injOn hinj, add_comm]
    exact card_filter_add_card_filter_not (v ∈ ·)

private lemma descent (g : ℕ → ℕ) (N : ℕ)
    (step : ∀ m ≥ N, ∀ G : Finset (Finset (Fin (m + 1))), SetFamily.IsUniform G 5 →
      ¬ ContainsGeneralizedTriangle 5 G → g (m + 1) < G.card →
      ∃ H : Finset (Finset (Fin m)), SetFamily.IsUniform H 5 ∧ ¬ ContainsGeneralizedTriangle 5 H ∧
        G.card + g m < H.card + g (m + 1)) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, generalizedTriangleTuranNumber 5 m ≤ g m := by
  let M := Fintype.card (Finset (Fin N))
  have aux (m : ℕ) (hm : N ≤ m) (G : Finset (Finset (Fin m))) (hu : SetFamily.IsUniform G 5)
      (hf : ¬ ContainsGeneralizedTriangle 5 G) (he : g m < G.card) :
      G.card + m ≤ g m + N + M := by
    induction m, hm using Nat.le_induction with
    | base =>
      have hcard : G.card ≤ M := card_le_univ G
      omega
    | succ m hm ih =>
      obtain ⟨H, hu', hf', hl⟩ := step m hm G hu hf he
      have := ih H hu' hf' (by omega)
      omega
  refine ⟨N + M, fun m hm => csSup_le ?_ ?_⟩
  · exact ⟨0, ∅, by simp [SetFamily.IsUniform], by simp [ContainsGeneralizedTriangle], rfl⟩
  · rintro _ ⟨G, hu, hf, rfl⟩
    by_contra! he
    have := aux m (by omega) G hu hf he
    omega

lemma eventual_upper (hd : IsSteinerSystem 4 5 11 D)
    (h : ∀ m ≥ 10 ^ 2101, ∀ G : Finset (Finset (Fin m)), SetFamily.IsUniform G 5 →
      ¬ ContainsGeneralizedTriangle 5 G → High G → G.card ≤ maxBlowUpSize D 5 m) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, generalizedTriangleTuranNumber 5 m ≤ maxBlowUpSize D 5 m := by
  apply descent (maxBlowUpSize D 5) (10 ^ 2101)
  intro m hm G hu hf he
  have hlow : ¬ High G := fun hh => he.not_ge (h _ (hm.trans (Nat.le_succ m)) G hu hf hh)
  unfold High at hlow
  push Not at hlow
  obtain ⟨v, hv⟩ := hlow
  obtain ⟨H, hu', hf', hcard⟩ := delete_vertex hu hf v
  refine ⟨H, hu', hf', ?_⟩
  push_cast at hv
  have hinc := increment hd hm
  have hlt : (maxBlowUpSize D 5 m : ℝ) + (G.filter (v ∈ ·)).card <
      maxBlowUpSize D 5 (m + 1) := (add_lt_add_right hv _).trans_le hinc
  have hnat : maxBlowUpSize D 5 m + (G.filter (v ∈ ·)).card < maxBlowUpSize D 5 (m + 1) :=
    by exact_mod_cast hlt
  omega

end FiveTriangle

end MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted
