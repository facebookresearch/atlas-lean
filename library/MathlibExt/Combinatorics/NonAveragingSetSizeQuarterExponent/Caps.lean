/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.Balance
public import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.Induction

/-!
# Finding a cap with small determinants

Round normals on a fine grid and discard the union of all exceptional sets. On what remains,
group the points on a coarser grid by the sum of position and normal, omitting one coordinate.
Within a group, horizontal differences have order `h` and normal differences of position have
order `h²`. Replacing a row by a normal projection yields the extra factor in the determinant.
-/

noncomputable section

namespace NonAveraging

open Finset Matrix

variable {d : ℕ} {B C : Finset ℕ} {h K M m : ℝ}
  {x u : ℕ → Fin (d + 1) → ℝ} {j : ℕ → Fin (d + 1)}

private def bin (K h a : ℝ) : ℕ := ⌊(a + K) / h⌋₊

private def rounded (K h a : ℝ) : ℝ := (bin K h a : ℝ) * h - K

private lemma round_error {a : ℝ} (ha : |a| ≤ K) (hh : 0 < h) :
    rounded K h a ≤ a ∧ a ≤ rounded K h a + h := by
  have hp : 0 ≤ a + K := by linarith [(abs_le.mp ha).1]
  have h₁ := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hp hh.le))
  have h₂ := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((a + K) / h))
  unfold rounded bin
  constructor <;> linarith

private abbrev Key (d : ℕ) := Fin (d + 1) × ℝ × (Fin d → ℕ)

private def label (K h : ℝ) (j : ℕ → Fin (d + 1)) (u : ℕ → Fin (d + 1) → ℝ) (a : ℕ) : Key d :=
  (j a, u a (j a), fun i ↦ bin K h (u a ((j a).succAbove i)))

private lemma label_card (hd : d ≤ 3) (hh : 0 < h) (hh' : h ≤ 1) (hk : 0 ≤ K)
    (hu : ∀ a ∈ B, ∀ i, |u a i| ≤ K) (hj : ∀ a ∈ B, |u a (j a)| = 1) :
    ((B.image (label K h j u)).card : ℝ) ≤ 8 * ((2 * K + 1) / h) ^ d := by
  let n := ⌊2 * K / h⌋₊ + 1
  let S : Finset (Key d) := univ ×ˢ ({1, -1} : Finset ℝ) ×ˢ
    Fintype.piFinset (fun _ : Fin d ↦ range n)
  have hsub : B.image (label K h j u) ⊆ S := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    refine mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨?_, Fintype.mem_piFinset.mpr ?_⟩⟩
    · have he : |u a (j a)| = |(1 : ℝ)| := by rw [hj a ha, abs_one]
      simpa only [label, mem_insert, mem_singleton] using abs_eq_abs.mp he
    · intro i
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.floor_mono <| div_le_div_of_nonneg_right
        (by linarith [(abs_le.mp (hu a ha ((j a).succAbove i))).2]) hh.le)
  have hs : S.card = (d + 1) * (2 * n ^ d) := by
    simp [S, card_product, Fintype.card_piFinset, card_pair (by norm_num : (1 : ℝ) ≠ -1)]
  have hn : (n : ℝ) ≤ (2 * K + 1) / h := by
    unfold n
    rw [Nat.cast_add, Nat.cast_one, add_div]
    exact add_le_add (Nat.floor_le (by positivity)) ((le_div_iff₀ hh).mpr (by linarith))
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [hs]
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul (by linarith [show (d : ℝ) ≤ 3 by exact_mod_cast hd])
    (pow_le_pow_left₀ (by positivity) hn d) (by positivity) (by norm_num)

private lemma label_eq {a b : ℕ} (he : label K h j u a = label K h j u b) :
    j a = j b ∧ u a (j a) = u b (j a) ∧ (rounded K h ∘ u a) = (rounded K h ∘ u b) := by
  simp only [label, Prod.mk.injEq] at he
  obtain ⟨hj, hv, hb⟩ := he
  rw [← hj] at hv hb
  refine ⟨hj, hv, ?_⟩
  funext i
  refine Fin.succAboveCases (j a) ?_ (fun l ↦ ?_) i
  · simp [hv]
  · simp only [Function.comp_apply, rounded, congrFun hb l]

private lemma dot_error {u : Fin (d + 1) → ℝ} (hd : d ≤ 3) (hh : 0 < h)
    (hu : ∀ i, |u i| ≤ 1)
    {v : Fin (d + 1) → ℝ} (hv : ∀ i, |v i| ≤ 4) :
    |u ⬝ᵥ v - (rounded 1 h ∘ u) ⬝ᵥ v| ≤ 16 * h := by
  rw [← sub_dotProduct]
  unfold dotProduct
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (d + 1), h * 4 := by
      refine sum_le_sum fun i _ ↦ ?_
      obtain ⟨h₁, h₂⟩ := round_error (hu i) hh
      rw [abs_mul, Pi.sub_apply, Function.comp_apply]
      exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (hv i) (abs_nonneg _) hh.le
    _ ≤ _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      nlinarith [show (d : ℝ) ≤ 3 by exact_mod_cast hd]

private lemma bad_cell (hd : d ≤ 3) (hh : 0 < h)
    (hx : ∀ a ∈ B, ∀ i, |x a i| ≤ 2) (hu : ∀ a ∈ B, ∀ i, |u a i| ≤ 1)
    (hm : ∀ a ∈ B, ∑ b ∈ B, max 0 (u a ⬝ᵥ (x b - x a)) ≤ M)
    (k : Key d) (hk : k ∈ B.image (label 1 (h ^ 2) j u)) :
    ∃ E : Finset ℕ, (E.card : ℝ) * h ^ 2 ≤ M ∧
      ∀ a ∈ B, label 1 (h ^ 2) j u a = k → ∀ b ∈ B \ E, u a ⬝ᵥ (x b - x a) ≤ 40 * h ^ 2 := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
  let F := label 1 (h ^ 2) j u
  let S := B.filter fun b ↦ F b = F a
  let v := rounded 1 (h ^ 2) ∘ u a
  obtain ⟨p, hp, hmin⟩ := exists_min_image S (fun b ↦ v ⬝ᵥ x b) ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  let E := B.filter fun b ↦ 20 * h ^ 2 < v ⬝ᵥ (x b - x p)
  have he {b c} (hb : b ∈ S) (hc : c ∈ B) :
      |u b ⬝ᵥ (x c - x b) - v ⬝ᵥ (x c - x b)| ≤ 16 * h ^ 2 := by
    obtain ⟨hb, hf⟩ := mem_filter.mp hb
    unfold v
    rw [← (label_eq hf).2.2]
    apply dot_error hd (by positivity) (hu b hb)
    exact fun i ↦ (abs_sub (x c i) (x b i)).trans (by linarith [hx c hc i, hx b hb i])
  refine ⟨E, ?_, ?_⟩
  · have h₁ : ∑ _b ∈ E, h ^ 2 ≤ ∑ b ∈ E, max 0 (u p ⬝ᵥ (x b - x p)) := by
      refine sum_le_sum fun b hb ↦ le_max_of_le_right ?_
      obtain ⟨hb, ht⟩ := mem_filter.mp hb
      nlinarith [(abs_le.mp (he hp hb)).1]
    rw [sum_const, nsmul_eq_mul] at h₁
    exact h₁.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦
      le_max_left _ _)).trans (hm p (mem_filter.mp hp).1))
  · intro b hb hf c hc
    have hb' : b ∈ S := mem_filter.mpr ⟨hb, hf⟩
    obtain ⟨hc, hn⟩ := mem_sdiff.mp hc
    have hn' : v ⬝ᵥ (x c - x p) ≤ 20 * h ^ 2 := le_of_not_gt fun h ↦ hn (mem_filter.mpr ⟨hc, h⟩)
    have hu' := (abs_le.mp (he hb' hc)).2
    rw [dotProduct_sub] at hn'
    rw [dotProduct_sub v] at hu'
    nlinarith [hmin b hb']

private lemma survivors (hd : d ≤ 3) (hh : 0 < h) (hh' : h ≤ 1) (hm' : 0 < m)
    (hx : ∀ a ∈ B, ∀ i, |x a i| ≤ 2) (hu : ∀ a ∈ B, ∀ i, |u a i| ≤ 1)
    (hj : ∀ a ∈ B, |u a (j a)| = 1) (hm : ∀ a ∈ B, ∑ b ∈ B, max 0 (u a ⬝ᵥ (x b - x a)) ≤ M)
    (hn : 9 / 10 * m ≤ B.card) (hb : 864 * M ≤ m * h ^ 8) :
    ∃ C ⊆ B, m / 2 ≤ (C.card : ℝ) ∧ ∀ a ∈ C, ∀ b ∈ C, u a ⬝ᵥ (x b - x a) ≤ 40 * h ^ 2 := by
  let P := B.image (label 1 (h ^ 2) j u)
  choose! E hE he using bad_cell (j := j) hd hh hx hu hm
  let D := P.biUnion E
  have hn' : 0 < B.card := by
    exact_mod_cast (show (0 : ℝ) < B.card by linarith)
  obtain ⟨b, hb'⟩ := card_pos.mp hn'
  have hM : 0 ≤ M := (sum_nonneg fun _ _ ↦ le_max_left _ _).trans (hm b hb')
  have h2 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh'
  have hP : (P.card : ℝ) ≤ 8 * (3 / h ^ 2) ^ 3 := by
    refine (label_card hd (by positivity) h2 (by norm_num) hu hj).trans ?_
    rw [show (2 : ℝ) * 1 + 1 = 3 by norm_num]
    have hbase : 1 ≤ 3 / h ^ 2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hd) (by norm_num)
  have hd' : (D.card : ℝ) ≤ m / 4 := by
    have hs : (D.card : ℝ) * h ^ 2 ≤ 8 * (3 / h ^ 2) ^ 3 * M := by
      calc
        _ ≤ (∑ k ∈ P, ((E k).card : ℝ)) * h ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (card_biUnion_le (s := P) (t := E))
        _ ≤ ∑ _k ∈ P, M := by rw [sum_mul]; exact sum_le_sum hE
        _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hP hM
    apply le_of_mul_le_mul_right _ (show 0 < h ^ 2 by positivity)
    refine hs.trans ?_
    field_simp
    linarith
  refine ⟨B \ D, sdiff_subset, ?_, ?_⟩
  · have hh' : (B.card : ℝ) ≤ ((B \ D).card : ℝ) + D.card := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := B) (t := D))
    linarith
  · intro a ha b hb
    obtain ⟨ha, -⟩ := mem_sdiff.mp ha
    obtain ⟨hb, hnot⟩ := mem_sdiff.mp hb
    have hk : label 1 (h ^ 2) j u a ∈ P := mem_image_of_mem _ ha
    exact he _ hk a ha rfl b (mem_sdiff.mpr ⟨hb, fun h ↦ hnot (mem_biUnion.mpr ⟨_, hk, h⟩)⟩)

private lemma pair_estimate (hd : d ≤ 3) (hh : 0 < h) (a w : Fin d → ℝ) (f g : ℝ)
    (hf : f ≤ 40 * h ^ 2) (hg : g ≤ 40 * h ^ 2) (he : f + g = -(a ⬝ᵥ w))
    (ha : ∀ i, |a i + w i| ≤ h) : (∀ i, |a i| ≤ 13 * h) ∧ |f| ≤ 130 * h ^ 2 := by
  have hs : ∑ i, (a i ^ 2 + w i ^ 2) + 2 * (a ⬝ᵥ w) ≤ 3 * h ^ 2 := by
    calc
      _ = ∑ i, (a i + w i) ^ 2 := by
        rw [dotProduct, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ _i : Fin d, h ^ 2 := sum_le_sum fun i _ ↦ by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
      _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)
  have hp (i) (_ : i ∈ (univ : Finset (Fin d))) : 0 ≤ a i ^ 2 + w i ^ 2 := by positivity
  constructor
  · intro i
    have hi := single_le_sum hp (mem_univ i)
    nlinarith only [hh, hi, sq_nonneg (w i), hf, hg, he, hs, sq_abs (a i), abs_nonneg (a i)]
  · exact abs_le.mpr ⟨by nlinarith [sum_nonneg hp], by nlinarith⟩

private def joint (j : ℕ → Fin (d + 1)) (x u : ℕ → Fin (d + 1) → ℝ) (a : ℕ)
    (i : Fin (d + 1)) : ℝ := if i = j a then u a i else x a i + u a i

private lemma pair (hd : d ≤ 3) (hh : 0 < h) {a b : ℕ}
    (hx : ∀ c ∈ B, ∀ i, |x c i| ≤ 2) (hu : ∀ c ∈ B, ∀ i, |u c i| ≤ 1)
    (hs : ∀ c ∈ B, ∀ e ∈ B, u c ⬝ᵥ (x e - x c) ≤ 40 * h ^ 2)
    (ha : a ∈ B) (hb : b ∈ B)
    (he : label 3 h j (joint j x u) a = label 3 h j (joint j x u) b) :
    (∀ i, |(x b - x a) ((j a).succAbove i)| ≤ 13 * h) ∧
      |u a ⬝ᵥ (x b - x a)| ≤ 130 * h ^ 2 := by
  obtain ⟨hj, hv, hr⟩ := label_eq he
  have hv' : u a (j a) = u b (j a) := by simpa [joint, ← hj] using hv
  let v := x b - x a
  let w := u b - u a
  refine pair_estimate hd hh (v ∘ (j a).succAbove) (w ∘ (j a).succAbove) _ _
    (hs a ha b hb) (hs b hb a ha) ?_ ?_
  · have hw : w (j a) = 0 := sub_eq_zero.mpr hv'.symm
    rw [show x a - x b = -(x b - x a) by abel, dotProduct_neg, ← sub_eq_add_neg,
      ← sub_dotProduct, show u a - u b = -w by unfold w; abel, neg_dotProduct,
      dotProduct_comm w]
    unfold dotProduct
    rw [Fin.sum_univ_succAbove _ (j a), hw, mul_zero, zero_add]
    rfl
  · intro l
    let i := (j a).succAbove l
    have hi : i ≠ j a := Fin.succAbove_ne _ _
    have h₁ : |x a i + u a i| ≤ 3 := (abs_add_le _ _).trans (by linarith [hx a ha i, hu a ha i])
    have h₂ : |x b i + u b i| ≤ 3 := (abs_add_le _ _).trans (by linarith [hx b hb i, hu b hb i])
    have hr' : rounded 3 h (x a i + u a i) = rounded 3 h (x b i + u b i) := by
      simpa [joint, ← hj, hi] using congrFun hr i
    obtain ⟨ha', ha''⟩ := round_error h₁ hh
    obtain ⟨hb', hb''⟩ := round_error h₂ hh
    change |(x b i - x a i) + (u b i - u a i)| ≤ h
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma large_cell (hd : d ≤ 3) (hh : 0 < h) (hh' : h ≤ 1) (hm : 0 < m)
    (hx : ∀ a ∈ B, ∀ i, |x a i| ≤ 2) (hu : ∀ a ∈ B, ∀ i, |u a i| ≤ 1)
    (hj : ∀ a ∈ B, |u a (j a)| = 1) (hn : m / 2 ≤ (B.card : ℝ)) :
    ∃ C ⊆ B, (1 / (16 * 7 ^ 3)) * m * h ^ d ≤ C.card ∧ ∀ a ∈ C, ∀ b ∈ C,
      label 3 h j (joint j x u) a = label 3 h j (joint j x u) b := by
  let F := label 3 h j (joint j x u)
  let P := B.image F
  have hp : (P.card : ℝ) ≤ 8 * (7 / h) ^ d := by
    have h₁ (a) (ha : a ∈ B) (i) : |joint j x u a i| ≤ 3 := by
      unfold joint
      split
      · linarith [hu a ha i]
      · exact (abs_add_le _ _).trans (by linarith [hx a ha i, hu a ha i])
    have h₂ (a) (ha : a ∈ B) : |joint j x u a (j a)| = 1 := by simp [joint, hj a ha]
    convert label_card hd hh hh' (by norm_num) h₁ h₂ using 2
    norm_num
  have hb : B.Nonempty := card_pos.mp (by exact_mod_cast (show (0 : ℝ) < B.card by linarith))
  let S (k : Key d) := B.filter fun b ↦ F b = k
  obtain ⟨k, -, hk⟩ := exists_max_image P (fun k ↦ (S k).card) (hb.image F)
  refine ⟨S k, filter_subset _ _, ?_, fun a ha b hb ↦
    (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm⟩
  have hs : ∑ l ∈ P, (S l).card = B.card := by
    rw [show (∑ l ∈ P, (S l).card) = _ from sum_card_fiberwise_eq_card_filter B P F]
    rw [filter_true_of_mem (fun b hb ↦ mem_image_of_mem F hb)]
  have hl : (B.card : ℝ) ≤ (P.card : ℝ) * (S k).card := by
    exact_mod_cast hs.symm.trans_le ((sum_le_sum hk).trans_eq (by simp))
  have h7 : (7 : ℝ) ^ d ≤ 7 ^ 3 := pow_le_pow_right₀ (by norm_num) hd
  have ht := (hn.trans hl).trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
  rw [div_pow] at ht
  field_simp at ht
  nlinarith [mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg (α := ℝ) (S k).card)]

private lemma translate_det {n : ℕ} (x : ℕ → Fin n → ℝ) (t : Fin (n + 1) → ℕ) :
    |(frame x t).det| =
      |(of fun i (k : Fin n) ↦ (x (t k.castSucc) - x (t (Fin.last n))) i).det| := by
  let V := frame x t
  let p := Fin.last n
  let W (S : Finset (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    of fun i k ↦ if k ∈ S then V i k - V i p else V i k
  have hd (S : Finset (Fin (n + 1))) (hp : p ∉ S) : (W S).det = V.det := by
    induction S using Finset.induction_on with
    | empty =>
      have he : W ∅ = V := by ext; simp [W]
      rw [he]
    | @insert k S hk ih =>
      have hn : k ≠ p := by rintro rfl; exact hp (mem_insert_self _ _)
      have hp' : p ∉ S := fun h ↦ hp (mem_insert_of_mem h)
      have he : W (insert k S) = (W S).updateCol k (fun i ↦ W S i k + (-1 : ℝ) • W S i p) := by
        ext i j
        rw [Matrix.updateCol_apply]
        by_cases hj : j = k
        · subst j
          simp [W, hk, hp', sub_eq_add_neg]
        · simp [W, hj]
      rw [he, Matrix.det_updateCol_add_smul_self _ hn, ih hp']
  let S := univ.erase p
  change |V.det| = _
  rw [← hd S (notMem_erase _ _), Matrix.det_succ_row _ p, Finset.sum_eq_single p]
  · have he : (W S).submatrix p.succAbove p.succAbove =
        of (fun i (k : Fin n) ↦ (x (t k.castSucc) - x (t p)) i) := by
      ext i k
      simp [W, V, S, p, frame, hom]
    rw [he, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hp : W S p p = 1 := by simp [W, V, S, p, frame, hom]
    rw [hp, abs_one, one_mul]
  · intro k _ hk
    have he : W S p k = 0 := by
      have hk' : k ∈ S := mem_erase.mpr ⟨hk, mem_univ _⟩
      rw [show W S p k = V p k - V p p by simp [W, hk']]
      simp [V, p, frame, hom]
    rw [he, mul_zero, zero_mul]
  · simp

private lemma shear (hd : d ≤ 3) (hh : 0 < h) (W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (p : Fin (d + 1)) (hp : |v p| = 1)
    (hw : ∀ k i, |W (p.succAbove i) k| ≤ 13 * h)
    (hv : ∀ k, |v ⬝ᵥ (fun i ↦ W i k)| ≤ 130 * h ^ 2) :
    |W.det| ≤ 24 * 13 ^ 3 * 130 * h ^ (d + 2) := by
  let U := W.updateRow p (∑ i, v i • W i)
  have he : |Uᵀ.det| = |W.det| := by
    unfold U
    rw [det_transpose, det_updateRow_sum, smul_eq_mul, abs_mul, hp, one_mul]
  have hv' (k) : |U p k| ≤ 130 * h ^ 2 := by
    have hu : U p k = v ⬝ᵥ (fun i ↦ W i k) := by
      unfold U
      rw [Matrix.updateRow_self]
      exact Finset.sum_apply k univ (fun i l ↦ v i * W i l)
    rw [hu]
    exact hv k
  have hw' (k i) : |U (p.succAbove i) k| ≤ 13 * h := by
    unfold U
    rw [Matrix.updateRow_ne (p.succAbove_ne i)]
    exact hw k i
  rw [← he, det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin (d + 1)), (130 * h ^ 2) * (13 * h) ^ d := by
      refine sum_le_sum fun σ _ ↦ ?_
      rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod, Fin.prod_univ_succAbove _ p]
      simp only [transpose_apply]
      refine mul_le_mul (hv' _) ?_ (prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      simpa using (prod_le_prod₀ (s := univ) (f := fun i ↦ |U (p.succAbove i) (σ (p.succAbove i))|)
        (g := fun _ ↦ 13 * h) (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hw' _ i))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, Fintype.card_fin, mul_pow]
      have hn : ((d + 1).factorial : ℝ) ≤ 24 := by
        exact_mod_cast (Nat.factorial_le (show d + 1 ≤ 4 by omega))
      calc
        _ ≤ (24 : ℝ) * (130 * h ^ 2 * (13 ^ 3 * h ^ d)) := by
          gcongr
          norm_num
        _ = _ := by rw [pow_add]; ring

private lemma cap (hd : d ≤ 3) (hh : 0 < h) (hh' : h ≤ 1) (hm : 0 < m)
    (hx : ∀ a ∈ B, ∀ i, |x a i| ≤ 2) (hn : 9 / 10 * m ≤ B.card) (hs : Supported B x M)
    (hb : 864 * M ≤ m * h ^ 8) :
    ∃ C ⊆ B, (1 / (16 * 7 ^ 3)) * m * h ^ d ≤ C.card ∧
      ∀ t, (∀ i, t i ∈ C) → |(frame x t).det| ≤ 24 * 13 ^ 3 * 130 * h ^ (d + 2) := by
  classical
  unfold Supported at hs
  choose! u hu hj hs using hs
  choose! j hj using hj
  obtain ⟨S, hS, hn', hsup⟩ := survivors hd hh hh' hm hx hu hj hs hn hb
  have hx' := fun a (ha : a ∈ S) ↦ hx a (hS ha)
  have hu' := fun a (ha : a ∈ S) ↦ hu a (hS ha)
  obtain ⟨C, hC, hc, he⟩ := large_cell hd hh hh' hm hx' hu' (fun a ha ↦ hj a (hS ha)) hn'
  refine ⟨C, hC.trans hS, hc, ?_⟩
  intro t ht
  let a := t (Fin.last (d + 1))
  have ha : a ∈ C := ht _
  have hp (k : Fin (d + 1)) := pair hd hh hx' hu' hsup (hC ha) (hC (ht k.castSucc))
    (he a ha _ (ht k.castSucc))
  rw [translate_det]
  exact shear hd hh _ (u a) (j a) (hj a (hS (hC ha))) (fun k ↦ (hp k).1) (fun k ↦ (hp k).2)

/-- In dimensions one through four, assume the points lie in the box of radius two, there
are at least `9m/10` points for positive `m`, and the supporting projection budget `M` satisfies
`864 M ≤ m h⁸` for `h = mesh δ m` in `(0,1]`. A subset of size at least `capSize δ d m`
then has every absolute homogeneous determinant at most `capFactor δ d m`. -/
public theorem find_cap {x : ℕ → Fin d → ℝ} {δ : ℝ} (hd : 1 ≤ d) (hd' : d ≤ 4)
    (hh : 0 < mesh δ m) (hh' : mesh δ m ≤ 1) (hm : 0 < m)
    (hx : ∀ a ∈ B, ∀ i, |x a i| ≤ 2) (hn : 9 / 10 * m ≤ B.card) (hs : Supported B x M)
    (hb : 864 * M ≤ m * mesh δ m ^ 8) :
    ∃ C ⊆ B, capSize δ d m ≤ C.card ∧
      ∀ t, (∀ i, t i ∈ C) → |(frame x t).det| ≤ capFactor δ d m := by
  cases d with
  | zero => omega
  | succ d => exact cap (by omega) hh hh' hm hx hn hs hb

end NonAveraging
