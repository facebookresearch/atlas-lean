/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import MathlibExt.Combinatorics.BinomialPowerBounds

/-!
# Sampling tuples of labels

To detect small deficits in one coordinate, sample a fixed number of completions
for each label there. Count the failed tests by the number of missing labels,
not by the size of the ground set on which the labels will be used.
-/

noncomputable section

namespace MathlibExt.Combinatorics.ErdosLovaszCoverFamily

open Finset

private theorem union_fraction {α Ω : Type*} [Fintype Ω] [DecidableEq Ω] (s : Finset α)
    (f : α → Finset Ω) (b : α → ℝ)
    (h : ∀ a ∈ s, ((f a).card : ℝ) / Fintype.card Ω ≤ b a) :
    ((s.biUnion f).card : ℝ) / Fintype.card Ω ≤ ∑ a ∈ s, b a := by
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_sum, div_eq_mul_inv, sum_mul]
  exact sum_le_sum fun a ha ↦ by simpa only [div_eq_mul_inv] using h a ha

private def cylinder {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω]
    (s : Finset α) (B : Finset Ω) :=
  Fintype.piFinset fun i ↦ if i ∈ s then B else univ

private theorem cylinder_fraction {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω] [Nonempty Ω]
    (s : Finset α) (B : Finset Ω) :
    ((cylinder s B).card : ℝ) / Fintype.card (α → Ω) =
      ((B.card : ℝ) / Fintype.card Ω) ^ s.card := by
  have h : (univ.filter fun i ↦ i ∉ s) = sᶜ := by ext; simp
  have he : (Fintype.card Ω : ℝ) ^ Fintype.card α =
      (Fintype.card Ω : ℝ) ^ (Fintype.card α - s.card) * Fintype.card Ω ^ s.card := by
    rw [← pow_add, Nat.sub_add_cancel s.card_le_univ]
  rw [cylinder, Fintype.card_piFinset, Fintype.card_fun]
  simp only [apply_ite card, card_univ, prod_ite, prod_const, filter_mem_eq_inter, univ_inter,
    h, card_compl, Nat.cast_mul, Nat.cast_pow, he, div_pow]
  field_simp

-- The 25d powers in the two binomial bounds are absorbed by the 64d trials.
private theorem deficit_bound {P d n m : ℕ} (hd : 1 ≤ d) (hsmall : 10000 * d ≤ P)
    (hn : n ≤ 3 * P) (hm : m ≤ 36 * P) :
    (n.choose d : ℝ) * m.choose (24 * d) * (48 * (d / (P : ℝ))) ^ (d * 64) ≤
      (1 / 4 : ℝ) ^ d := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let x := (d : ℝ) / P
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 / 10000 := by
    rw [show x = (d : ℝ) / P from rfl, div_le_div_iff₀ hP (by norm_num)]
    rw [one_mul, mul_comm]
    exact_mod_cast hsmall
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have c₁ : (n.choose d : ℝ) ≤ (9 / x) ^ d := by
    refine (Nat.cast_le.mpr (Nat.choose_le_choose d hn)).trans
      ((Nat.choose_le_exp_mul_div_pow hd (by omega)).trans ?_)
    apply pow_le_pow_left₀ (by positivity)
    unfold x
    push_cast
    field_simp
    nlinarith
  have c₂ : (m.choose (24 * d) : ℝ) ≤ (9 / x) ^ (24 * d) := by
    refine (Nat.cast_le.mpr (Nat.choose_le_choose _ hm)).trans
      ((Nat.choose_le_exp_mul_div_pow (by omega) (by omega)).trans ?_)
    apply pow_le_pow_left₀ (by positivity)
    unfold x
    push_cast
    field_simp
    nlinarith
  calc
    _ ≤ (9 / x) ^ d * (9 / x) ^ (24 * d) * (48 * x) ^ (d * 64) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul c₁ c₂ (by positivity) (by positivity))
        (by positivity)
    _ = ((9 / x) ^ 25 * (48 * x) ^ 64) ^ d := by
      rw [mul_pow _ _ d, ← pow_mul, ← pow_mul, ← pow_add, show d + 24 * d = 25 * d by omega,
        Nat.mul_comm d 64]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ = (9 ^ 25 * 48 ^ 64) * x ^ 39 := by field_simp
        _ ≤ (9 ^ 25 * 48 ^ 64) * (1 / 10000 : ℝ) ^ 39 := by gcongr
        _ ≤ _ := by norm_num

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] {P : ℕ}

private def forbidden (Y : Finset (Sigma A)) : Finset (∀ i, A i) :=
  Y.biUnion fun a ↦ {t : ∀ i, A i | t a.1 = a.2}

private theorem forbidden_fraction (hP : 0 < P) (lo : ∀ i, P ≤ 2 * Fintype.card (A i))
    {d : ℕ} {Y : Finset (Sigma A)} (hY : Y.card = 24 * d) :
    ((forbidden Y).card : ℝ) / Fintype.card (∀ i, A i) ≤ 48 * (d / (P : ℝ)) := by
  have : ∀ i, Nonempty (A i) := fun i ↦ Fintype.card_pos_iff.mp (by have := lo i; omega)
  unfold forbidden
  refine (union_fraction _ _ (fun _ ↦ 2 / (P : ℝ)) ?_).trans ?_
  · intro a _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hcard := Fintype.card_filter_piFinset_eq_of_mem (fun i ↦ (univ : Finset (A i)))
      a.1 (mem_univ a.2)
    simp only [Fintype.piFinset_univ, card_univ] at hcard
    rw [hcard, Fintype.card_pi, ← prod_erase_mul _ _ (mem_univ a.1)]
    exact_mod_cast (show (∏ i ∈ univ.erase a.1, Fintype.card (A i)) * P ≤
        2 * ((∏ i ∈ univ.erase a.1, Fintype.card (A i)) * Fintype.card (A a.1)) from
      (Nat.mul_le_mul_left _ (lo a.1)).trans_eq (by ring))
  · rw [sum_const, nsmul_eq_mul, hY]
    push_cast
    exact le_of_eq (by ring)

-- Allow all twelve coordinates in the forbidden set, so the universe has at most 36P
-- labels. After a successful draw, overwriting coordinate j leaves the other eleven intact.
private def failures (j : ι) (A : ι → Type*) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (d : ℕ) :=
  ((univ : Finset (A j)).powersetCard d).biUnion fun D ↦
    ((univ : Finset (Sigma A)).powersetCard (24 * d)).biUnion fun Y ↦
      cylinder (D ×ˢ (univ : Finset (Fin 64))) (forbidden Y)

private theorem failures_fraction (hι : Fintype.card ι = 12)
    (lo : ∀ i, P ≤ 2 * Fintype.card (A i)) (hi : ∀ i, Fintype.card (A i) ≤ 3 * P)
    (j : ι) {d : ℕ} (hd : 1 ≤ d) (hsmall : 10000 * d ≤ P) :
    ((failures j A d).card : ℝ) / Fintype.card (A j × Fin 64 → ∀ i, A i) ≤
      (1 / 4 : ℝ) ^ d := by
  have : ∀ i, Nonempty (A i) := fun i ↦ Fintype.card_pos_iff.mp (by have := lo i; omega)
  have hm : Fintype.card (Sigma A) ≤ 36 * P := by
    rw [Fintype.card_sigma]
    refine (sum_le_sum fun i _ ↦ hi i).trans ?_
    rw [sum_const, card_univ, hι, smul_eq_mul]
    omega
  let b := (48 * (d / (P : ℝ))) ^ (d * 64)
  unfold failures
  refine (union_fraction _ _ (fun _ ↦ (Fintype.card (Sigma A)).choose (24 * d) * b) ?_).trans ?_
  · intro D hD
    refine (union_fraction _ _ (fun _ ↦ b) ?_).trans ?_
    · intro Y hY
      rw [cylinder_fraction, card_product, (mem_powersetCard.mp hD).2, card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (by positivity) (forbidden_fraction (by omega) lo
        (mem_powersetCard.mp hY).2) _
    · simp [card_powersetCard]
  · rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, ← mul_assoc]
    exact deficit_bound hd hsmall (hi j) hm

omit [DecidableEq ι] [∀ i, DecidableEq (A i)] in
private theorem exact_sample (hι : Fintype.card ι = 12) (hP : 0 < P)
    (lo : ∀ i, P ≤ 2 * Fintype.card (A i)) (hi : ∀ i, Fintype.card (A i) ≤ 3 * P)
    (j : ι) :
    ∃ T : A j × Fin 64 → ∀ i, A i, (∀ z, T z j = z.1) ∧
      ∀ d : ℕ, 1 ≤ d → 10000 * d ≤ P → ∀ D : Finset (A j), D.card = d →
        ∀ Y : Finset (Sigma A), Y.card ≤ 24 * d →
          ∃ z, z.1 ∈ D ∧ ∀ i, i ≠ j → (⟨i, T z i⟩ : Sigma A) ∉ Y := by
  classical
  have : ∀ i, Nonempty (A i) := fun i ↦ Fintype.card_pos_iff.mp (by have := lo i; omega)
  let k := Ico 1 (P / 10000 + 1)
  have bad := union_fraction k (failures j A) (fun d ↦ (1 / 4 : ℝ) ^ d) (by
    intro d hd
    obtain ⟨h, h'⟩ := mem_Ico.mp hd
    exact failures_fraction hι lo hi j h (by omega))
  have hlt := bad.trans_lt ((geom_sum_Ico_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)).trans_lt (by norm_num : (1 / 4 : ℝ) ^ 1 / (1 - 1 / 4) < 1))
  rw [div_lt_iff₀ (by positivity), one_mul] at hlt
  have hn := Nat.cast_lt.mp hlt
  rw [← card_univ] at hn
  obtain ⟨T, _, hT⟩ := exists_mem_notMem_of_card_lt_card hn
  refine ⟨fun z ↦ Function.update (T z) j z.1, fun z ↦ Function.update_self _ _ _, ?_⟩
  intro d hd hsmall D hD Y hY
  have hcard : 24 * d ≤ Fintype.card (Sigma A) := by
    apply le_trans _ (Fintype.card_le_of_injective (Sigma.mk j : A j → Sigma A)
      (by intro a b h; simpa using h))
    have := lo j
    omega
  obtain ⟨W, hYW, hW⟩ := exists_superset_card_eq hY hcard
  by_contra! h
  apply hT
  refine mem_biUnion.mpr ⟨d, mem_Ico.mpr ⟨hd, by omega⟩, mem_biUnion.mpr
    ⟨D, mem_powersetCard.mpr ⟨subset_univ _, hD⟩, mem_biUnion.mpr
      ⟨W, mem_powersetCard.mpr ⟨subset_univ _, hW⟩, Fintype.mem_piFinset.mpr ?_⟩⟩⟩
  intro z
  split_ifs with hz
  · obtain ⟨i, hij, hiY⟩ := h z (mem_product.mp hz).1
    rw [Function.update_of_ne hij] at hiY
    exact mem_biUnion.mpr ⟨_, hYW hiY, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  · exact mem_univ _

omit [DecidableEq ι] [∀ i, DecidableEq (A i)] in
private theorem bulk_sample (hι : Fintype.card ι = 12) (hP : 0 < P)
    (lo : ∀ i, P ≤ 2 * Fintype.card (A i)) (hi : ∀ i, Fintype.card (A i) ≤ 3 * P)
    {K : ℕ} (hK : (2 : ℝ) ^ 36 * (1 - (1 / 30000) ^ 12) ^ K < 1) :
    ∃ F : Finset (∀ i, A i), F.card ≤ K * P ∧
      ∀ B : ∀ i, Finset (A i), (∀ i, P ≤ 10000 * (B i).card) → ∃ t ∈ F, ∀ i, t i ∈ B i := by
  classical
  have : ∀ i, Nonempty (A i) := fun i ↦ Fintype.card_pos_iff.mp (by have := lo i; omega)
  let boxes := univ.filter fun B : ∀ i, Finset (A i) ↦ ∀ i, P ≤ 10000 * (B i).card
  let q := (1 : ℝ) - (1 / 30000) ^ 12
  have hq : 0 ≤ q := by unfold q; norm_num
  have count : boxes.card ≤ 2 ^ (36 * P) := by
    refine boxes.card_le_univ.trans ?_
    rw [Fintype.card_pi]
    simp only [Fintype.card_finset, prod_pow_eq_pow_sum]
    apply Nat.pow_le_pow_right (by decide)
    refine (sum_le_sum fun i _ ↦ hi i).trans ?_
    rw [sum_const, card_univ, hι, smul_eq_mul]
    omega
  let miss := fun B : ∀ i, Finset (A i) ↦
    cylinder (univ : Finset (Fin (K * P))) (Fintype.piFinset B)ᶜ
  have bad := union_fraction boxes miss (fun _ ↦ q ^ (K * P)) (by
    intro B hB
    have side := (mem_filter.mp hB).2
    have frac : (1 / 30000 : ℝ) ^ 12 ≤
        ((Fintype.piFinset B).card : ℝ) / Fintype.card (∀ i, A i) := by
      rw [Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
        ← prod_div_distrib, ← hι, ← card_univ, ← prod_const]
      refine prod_le_prod₀ (fun _ _ ↦ by norm_num) ?_
      intro i _
      rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
      exact_mod_cast (show Fintype.card (A i) ≤ (B i).card * 30000 from by
        have := side i
        have := hi i
        omega)
    unfold miss
    rw [cylinder_fraction, card_univ, Fintype.card_fin]
    apply pow_le_pow_left₀ (by positivity)
    rw [card_compl, Nat.cast_sub (card_le_univ _), sub_div, div_self (by positivity)]
    exact sub_le_sub_left frac _)
  have hlt : ((boxes.biUnion miss).card : ℝ) /
      Fintype.card (Fin (K * P) → ∀ i, A i) < 1 := by
    refine bad.trans_lt ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)).trans_lt ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul, pow_mul q, ← mul_pow]
    exact pow_lt_one₀ (by positivity) hK hP.ne'
  rw [div_lt_iff₀ (by positivity), one_mul] at hlt
  have hn := Nat.cast_lt.mp hlt
  rw [← card_univ] at hn
  obtain ⟨T, _, hT⟩ := exists_mem_notMem_of_card_lt_card hn
  refine ⟨univ.image T, card_image_le.trans (by simp), fun B hB ↦ ?_⟩
  by_contra! h
  apply hT
  refine mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hB⟩, Fintype.mem_piFinset.mpr ?_⟩
  intro z
  rw [ite_eq_left (mem_univ _)]
  obtain ⟨i, hi⟩ := h (T z) (mem_image_of_mem _ (mem_univ _))
  exact mem_compl.mpr fun hz ↦ hi (Fintype.mem_piFinset.mp hz i)

/-- A fixed linear number of tuples suffices for any twelve finite alphabets of sizes
between `P/2` and `3P`, for positive `P`. These tuples hit every box with at least `P/10000`
labels per side. They also hit every box with at least `d` labels on one side, for an integer
`1 ≤ d ≤ P/10000`, if the other sides together exclude at most `24d` labels. -/
public theorem sample_boxes :
    ∃ C : ℕ, ∀ {P : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Type)
      [∀ i, Fintype (A i)], Fintype.card ι = 12 → 0 < P →
      (∀ i, P ≤ 2 * Fintype.card (A i)) → (∀ i, Fintype.card (A i) ≤ 3 * P) →
      ∃ F : Finset (∀ i, A i), F.card ≤ C * P ∧ ∀ B : ∀ i, Finset (A i),
        ((∀ i, P ≤ 10000 * (B i).card) ∨
          ∃ j d, 1 ≤ d ∧ 10000 * d ≤ P ∧ d ≤ (B j).card ∧
            (∑ i ∈ univ.erase j, (Fintype.card (A i) - (B i).card)) ≤ 24 * d) →
          ∃ t ∈ F, ∀ i, t i ∈ B i := by
  classical
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2 ^ 36)
    (by norm_num : (1 : ℝ) - (1 / 30000) ^ 12 < 1)
  rw [lt_div_iff₀' (by norm_num)] at hK
  refine ⟨K + 12 * 3 * 64, ?_⟩
  intro P ι _ _ A _ hι hP lo hi
  obtain ⟨G, hG, bulk⟩ := bulk_sample hι hP lo hi hK
  choose T hT hit using exact_sample hι hP lo hi
  let H := fun j ↦ univ.image (T j)
  refine ⟨G ∪ univ.biUnion H, ?_, fun B h ↦ ?_⟩
  · have hH : ∀ j ∈ univ, (H j).card ≤ 3 * P * 64 := by
      intro j _
      refine card_image_le.trans ?_
      rw [card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (hi j)
    refine (card_union_le _ _).trans ((Nat.add_le_add hG
      (card_biUnion_le_card_mul _ _ _ hH)).trans ?_)
    rw [card_univ, hι, add_mul]
    omega
  rcases h with h | ⟨j, d, hd, hs, hB, hY⟩
  · obtain ⟨t, ht, htB⟩ := bulk B h
    exact ⟨t, mem_union_left _ ht, htB⟩
  obtain ⟨D, hD, hcard⟩ := exists_subset_card_eq hB
  let Y := (univ.erase j).sigma fun i ↦ (B i)ᶜ
  have hsize : Y.card ≤ 24 * d := by simpa [Y, card_sigma, card_compl] using hY
  obtain ⟨z, hz, hgood⟩ := hit j d hd hs D hcard Y hsize
  refine ⟨T j z, mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, mem_image_of_mem _
    (mem_univ z)⟩), fun i ↦ ?_⟩
  by_cases hij : i = j
  · subst i
    rw [hT]
    exact hD hz
  · by_contra hbad
    exact hgood i hij (mem_sigma.mpr ⟨mem_erase.mpr ⟨hij, mem_univ _⟩, mem_compl.mpr hbad⟩)

end MathlibExt.Combinatorics.ErdosLovaszCoverFamily
