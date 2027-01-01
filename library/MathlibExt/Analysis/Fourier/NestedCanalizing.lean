/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sensitivity of nested canalizing functions

For a Boolean rule given in layer form, `BooleanCube.nestedCanalizing_activities` gives the
weights of both output classes, the flip probability of each input and the total influence.
It also gives the strict order of layer activities and bounds on the total influence.

## References

* [Y. Li, J. O. Adeyeye, D. Murrugarra, B. Aguilar and R. Laubenbacher,
  *Boolean nested canalizing functions: a comprehensive analysis*
  (Theorems 4.2, 5.1 and 5.2, Corollary 5.1) (not read; unverified)][li2013nested].
-/

namespace BooleanCube

open Finset

variable {n r : ℕ}

/-- **Layer form of a Boolean rule.** Assign each of $n$ bits a natural number $d_i$ and
an exceptional value $a_i$. For $j=0,\ldots,r-1$, let $M_j$ be the conjunction of
$x_i\ne a_i$ over the bits with $d_i=j$. Set $f_r=0$ and $f_j=M_j\land\neg f_{j+1}$.
The rule returns $f_0$, before any final output flip. An empty conjunction is true;
labels outside the indicated range have no effect. The nested canalizing case uses all
bits, nonempty layers and at least two bits in the last layer.

Source: [Y. Li, J. O. Adeyeye, D. Murrugarra, B. Aguilar and R. Laubenbacher,
*Boolean nested canalizing functions: a comprehensive analysis*
(Theorem 4.2) (not read; unverified)][li2013nested]. -/
public def nestedCanalizing (r : ℕ) (layer : Fin n → ℕ) (a x : BoolCube n) : Bool :=
  (List.range' 0 r).foldr (fun j y => (decide (∀ i, layer i = j → x i ≠ a i)) && !y) false

namespace NestedCanalizing

variable (layer : Fin n → ℕ) (a : BoolCube n)

private def layerCard (j : ℕ) := #{i | layer i = j}

private noncomputable def boxSize (l : ℕ) : ℝ :=
  2 ^ (n - ∑ j ∈ range l, layerCard layer j)

private noncomputable def alternatingCount (r l : ℕ) : ℝ :=
  ∑ j ∈ Ico l r, (-1 : ℝ) ^ (j - l) * boxSize layer (j + 1)

private lemma sum_layerCard (l : ℕ) :
    ∑ j ∈ range l, layerCard layer j = #{i | layer i < l} := by
  have hm : (↑(univ.filter fun i => layer i < l) : Set (Fin n)).MapsTo layer ↑(range l) :=
    fun i hi => mem_range.mpr (show layer i < l by simpa using hi)
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun j hj => congrArg card ?_
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ mem_range.mp hj, h⟩, And.right⟩

private lemma through_count (l : ℕ) :
    (∑ x : BoolCube n, if ∀ i, layer i < l → x i ≠ a i then (1 : ℝ) else 0) =
      boxSize layer l := by
  let sides (i : Fin n) : Finset Bool := if layer i < l then {!a i} else univ
  have hbox : (univ.filter fun x : BoolCube n => ∀ i, layer i < l → x i ≠ a i) =
      Fintype.piFinset sides := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    apply forall_congr'
    intro i
    by_cases h : layer i < l
    · simp only [sides, h, ↓reduceIte, mem_singleton, true_implies]
      cases x i <;> cases a i <;> decide
    · simp [sides, h]
  have hc (i : Fin n) : (sides i).card = if layer i < l then 1 else 2 := by
    by_cases h : layer i < l <;> simp [sides, h]
  have hn := card_filter_add_card_filter_not (s := univ) (fun i => layer i < l)
  rw [card_univ, Fintype.card_fin] at hn
  have hsub : n - #{i | layer i < l} = #{i | ¬layer i < l} := by omega
  rw [← sum_filter, sum_const, nsmul_one, hbox, Fintype.card_piFinset, boxSize,
    sum_layerCard, hsub]
  simp_rw [hc]
  rw [prod_ite, prod_const_one, one_mul, prod_const, Nat.cast_pow, Nat.cast_ofNat]

private lemma alt_step {l : ℕ} (hl : l < r) :
    alternatingCount layer r l = boxSize layer (l + 1) - alternatingCount layer r (l + 1) := by
  unfold alternatingCount
  rw [sum_eq_sum_Ico_succ_bot hl, Nat.sub_self, pow_zero, one_mul, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have := (mem_Ico.mp hj).1
  rw [show j - l = j - (l + 1) + 1 by omega, pow_succ]
  ring

-- Evaluate a suffix only on the subcube on which every earlier literal passes.
private noncomputable def tailIndicator (r l : ℕ) (x : BoolCube n) : ℝ :=
  if (∀ i, layer i < l → x i ≠ a i) ∧
      (List.range' l (r - l)).foldr (fun j y => (decide (∀ i, layer i = j → x i ≠ a i)) && !y)
        false = true then 1 else 0

private lemma tail_zero (x : BoolCube n) :
    tailIndicator layer a r 0 x = if nestedCanalizing r layer a x then 1 else 0 := by
  simp only [tailIndicator, Nat.sub_zero, Nat.not_lt_zero, false_implies, implies_true,
    true_and, nestedCanalizing]
  rfl

private lemma tail_step {l : ℕ} (hl : l < r) (x : BoolCube n) :
    tailIndicator layer a r l x =
      (if ∀ i, layer i < l + 1 → x i ≠ a i then 1 else 0) - tailIndicator layer a r (l + 1) x := by
  have hp : (∀ i, layer i < l + 1 → x i ≠ a i) ↔
      (∀ i, layer i < l → x i ≠ a i) ∧ (∀ i, layer i = l → x i ≠ a i) := by
    constructor
    · exact fun h => ⟨fun i hi => h i (by omega), fun i hi => h i (by omega)⟩
    · rintro ⟨h, g⟩ i hi
      exact (lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (h i) (g i)
  unfold tailIndicator
  rw [show r - l = r - (l + 1) + 1 by omega, List.range'_succ, List.foldr_cons]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hp, ← and_assoc]
  split_ifs <;> simp_all

private lemma sum_tailIndicator {l : ℕ} (hl : l ≤ r) :
    ∑ x, tailIndicator layer a r l x = alternatingCount layer r l := by
  induction hl using Nat.decreasingInduction with
  | self => simp [tailIndicator, alternatingCount]
  | of_succ l hl ih =>
    simp_rw [tail_step layer a hl]
    rw [sum_sub_distrib, through_count, ih, alt_step layer hl]

-- A flip cancels out of all common outer prefixes. At its own layer at most one
-- endpoint of the edge contributes to the indicator.
private lemma diff_at_layer (i : Fin n) (hi : layer i < r) (x : BoolCube n)
    {l : ℕ} (hl : l ≤ layer i) :
    |tailIndicator layer a r l x - tailIndicator layer a r l (flipCoord x i)| =
      tailIndicator layer a r (layer i) x + tailIndicator layer a r (layer i) (flipCoord x i) := by
  induction hl using Nat.decreasingInduction with
  | self =>
    have hzero (y : BoolCube n) (hy : y i = a i) : tailIndicator layer a r (layer i) y = 0 := by
      have hp : ¬∀ j, layer j < layer i + 1 → y j ≠ a j :=
        fun h => h i (Nat.lt_succ_self _) hy
      rw [tail_step layer a hi, ite_eq_right hp, tailIndicator, ite_eq_right (fun h => hp h.1),
        sub_zero]
    have hnonneg (y : BoolCube n) : 0 ≤ tailIndicator layer a r (layer i) y := by
      unfold tailIndicator
      split <;> simp
    by_cases h : x i = a i
    · rw [hzero x h, zero_sub, abs_neg, abs_of_nonneg (hnonneg _), zero_add]
    · have hf : flipCoord x i i = a i := by
        rw [flipCoord_apply_self]
        revert h
        cases x i <;> cases a i <;> decide
      rw [hzero _ hf, sub_zero, abs_of_nonneg (hnonneg _), add_zero]
  | of_succ l hl ih =>
    have he : (∀ j, layer j < l + 1 → flipCoord x i j ≠ a j) ↔
        (∀ j, layer j < l + 1 → x j ≠ a j) := by
      refine forall_congr' fun j => imp_congr_right fun hj => ?_
      rw [flipCoord_apply_of_ne x (show j ≠ i by rintro rfl; omega)]
    rw [tail_step layer a (hl.trans hi), tail_step layer a (hl.trans hi), if_congr he rfl rfl,
      sub_sub_sub_cancel_left, abs_sub_comm, ih]

private lemma flip_count (b : Bool) (hn : 2 ≤ n) (i : Fin n) (hi : layer i < r) :
    boolInfluence (fun x => cubeVal (nestedCanalizing r layer a x ^^ b)) i =
      alternatingCount layer r (layer i) / 2 ^ (n - 1) := by
  rw [boolInfluence_eq_expect_ite_ne
    (fun x => by cases nestedCanalizing r layer a x ^^ b <;> simp), expect_eq_sum_div_two_pow]
  have hd (x : BoolCube n) :
      (if cubeVal (nestedCanalizing r layer a (flipCoord x i) ^^ b) ≠
          cubeVal (nestedCanalizing r layer a x ^^ b) then (1 : ℝ) else 0) =
        tailIndicator layer a r (layer i) x +
          tailIndicator layer a r (layer i) (flipCoord x i) := by
    rw [← diff_at_layer layer a i hi x (Nat.zero_le _), tail_zero, tail_zero]
    cases nestedCanalizing r layer a x <;> cases nestedCanalizing r layer a (flipCoord x i) <;>
      cases b <;> norm_num
  simp_rw [hd]
  rw [sum_add_distrib, sum_comp_flipCoord, sum_tailIndicator layer a hi.le, ← two_mul]
  have hpow : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hpow, mul_comm _ (2 : ℝ), mul_div_mul_left _ _ (by norm_num)]

private lemma total_formula (r : ℕ) (hr : ∀ i, layer i < r) (g : ℕ → ℝ) :
    (∑ i, g (layer i)) = ∑ j ∈ range r, layerCard layer j * g j := by
  rw [← sum_fiberwise_of_maps_to' (s := univ) (t := range r) (g := layer)
    (fun i _ => mem_range.mpr (hr i)) g]
  simp [layerCard]

private lemma box_step (l : ℕ) :
    boxSize layer l = 2 ^ layerCard layer l * boxSize layer (l + 1) := by
  have h : ∑ i ∈ range (l + 1), layerCard layer i ≤ n := by
    rw [sum_layerCard]
    simpa using card_filter_le (s := univ) (fun i => layer i < l + 1)
  rw [sum_range_succ] at h
  unfold boxSize
  rw [← pow_add, sum_range_succ]
  congr 1
  omega

private lemma box_terminal (hr : ∀ i, layer i < r) : boxSize layer r = 1 := by
  simp [boxSize, sum_layerCard, hr]

private lemma power_margin {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) + 2 ≤ 2 ^ k ∧ (3 ≤ k → (k : ℝ) + 2 < 2 ^ k) := by
  have he : 2 * k ≤ 2 ^ k := by
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ]
      have : m < 2 ^ m := Nat.lt_two_pow_self
      omega
  have he' : 2 * (k : ℝ) ≤ 2 ^ k := by exact_mod_cast he
  constructor
  · have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · intro h
    have : (3 : ℝ) ≤ k := by exact_mod_cast h
    linarith

-- The final layer saves at least one more input than the geometric bound;
-- every non-final layer has a positive correction from the next layer.
private lemma alt_bounds (hr : ∀ i, layer i < r) (hr' : 0 < r)
    (hk : ∀ j < r, 0 < layerCard layer j) (hlast : 2 ≤ layerCard layer (r - 1))
    {l : ℕ} (hl : l ≤ r - 1) :
    1 ≤ alternatingCount layer r l ∧ 2 * alternatingCount layer r l < boxSize layer l := by
  induction hl using Nat.decreasingInduction with
  | self =>
    rw [alt_step layer (show r - 1 < r by omega), box_step layer (r - 1),
      Nat.sub_add_cancel hr', box_terminal layer hr]
    have hp := (power_margin hlast).1
    have : (2 : ℝ) ≤ layerCard layer (r - 1) := by exact_mod_cast hlast
    simp only [alternatingCount, Ico_self, sum_empty, sub_zero, mul_one]
    constructor <;> linarith
  | of_succ l hl ih =>
    have hn := hk l (by omega)
    have hp : (2 : ℝ) ≤ 2 ^ layerCard layer l := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    have hb : 0 < boxSize layer (l + 1) := by unfold boxSize; positivity
    rw [alt_step layer (show l < r by omega), box_step layer l]
    constructor <;> linarith [mul_le_mul_of_nonneg_right hp hb.le]

private lemma weighted_bound (hr : ∀ i, layer i < r) (hr' : 0 < r)
    (hk : ∀ j < r, 0 < layerCard layer j) (hlast : 2 ≤ layerCard layer (r - 1))
    {l : ℕ} (hl : l ≤ r - 1) :
    let s := ∑ j ∈ Ico l r, layerCard layer j * alternatingCount layer r j
    s ≤ boxSize layer l - 2 ∧ (l + 1 < r ∨ 3 ≤ layerCard layer l → s < boxSize layer l - 2) := by
  dsimp only
  induction hl using Nat.decreasingInduction with
  | self =>
    have h : r - 1 < r := by omega
    rw [sum_eq_sum_Ico_succ_bot h, alt_step layer h, box_step layer (r - 1),
      Nat.sub_add_cancel hr', box_terminal layer hr]
    simp only [alternatingCount, Ico_self, sum_empty, sub_zero, mul_one, add_zero,
      lt_self_iff_false, false_or]
    exact ⟨by linarith [(power_margin hlast).1], fun h => by linarith [(power_margin hlast).2 h]⟩
  | of_succ l hl ih =>
    have h : l < r := by omega
    have hn : (0 : ℝ) < layerCard layer l := by exact_mod_cast hk l h
    have hp : (layerCard layer l : ℝ) + 1 ≤ 2 ^ layerCard layer l := by
      have he : layerCard layer l + 1 ≤ 2 ^ layerCard layer l := Nat.lt_two_pow_self
      exact_mod_cast he
    have hb : 0 < boxSize layer (l + 1) := by unfold boxSize; positivity
    have ha := (alt_bounds layer hr hr' hk hlast (show l + 1 ≤ r - 1 by omega)).1
    rw [sum_eq_sum_Ico_succ_bot h, alt_step layer h, box_step layer l]
    suffices hlt : (layerCard layer l : ℝ) *
          (boxSize layer (l + 1) - alternatingCount layer r (l + 1)) +
        (∑ j ∈ Ico (l + 1) r, layerCard layer j * alternatingCount layer r j) <
          2 ^ layerCard layer l * boxSize layer (l + 1) - 2 from ⟨hlt.le, fun _ => hlt⟩
    linarith only [ih.1, mul_le_mul_of_nonneg_right hp hb.le,
      mul_pos hn (lt_of_lt_of_le zero_lt_one ha)]

private lemma weight_formula (r : ℕ) :
    (#{x | nestedCanalizing r layer a x = true} : ℝ) = alternatingCount layer r 0 ∧
    (#{x | nestedCanalizing r layer a x = false} : ℝ) =
      ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * boxSize layer j := by
  have hw := sum_tailIndicator layer a (Nat.zero_le r)
  simp_rw [tail_zero] at hw
  rw [← sum_filter, sum_const, nsmul_one] at hw
  refine ⟨hw, ?_⟩
  have h := card_filter_add_card_filter_not (s := univ) (fun x => nestedCanalizing r layer a x)
  simp only [Bool.not_eq_true, card_univ, card_boolCube] at h
  have he : (#{x | nestedCanalizing r layer a x = true} : ℝ) +
      (#{x | nestedCanalizing r layer a x = false} : ℝ) = 2 ^ n := by exact_mod_cast h
  rw [hw, alternatingCount, ← range_eq_Ico] at he
  rw [sum_range_succ']
  have h0 : boxSize layer 0 = 2 ^ n := by simp [boxSize]
  simp only [Nat.sub_zero, pow_succ, pow_zero, one_mul, h0, mul_neg_one, neg_mul,
    sum_neg_distrib] at he ⊢
  linarith

private lemma activity_bounds (hn : 2 ≤ n) (hr : ∀ i, layer i < r)
    (hk : ∀ j < r, 0 < layerCard layer j) (hlast : 2 ≤ layerCard layer (r - 1)) :
    let A := fun l => alternatingCount layer r l / 2 ^ (n - 1)
    let s := ∑ j ∈ range r, layerCard layer j * A j
    s < 2 ∧ (3 ≤ n → StrictAntiOn A (Set.Iio r) ∧
      n / (2 : ℝ) ^ (n - 1) ≤ s ∧ s < 2 - 1 / 2 ^ (n - 2)) := by
  have hr' : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (hr ⟨0, by omega⟩)
  have ha := fun {l} => alt_bounds layer hr hr' hk hlast (l := l)
  have hw := weighted_bound layer hr hr' hk hlast (Nat.zero_le _)
  rw [← range_eq_Ico, show boxSize layer 0 = 2 ^ n by simp [boxSize]] at hw
  have hsum : ∑ j ∈ range r, layerCard layer j = n := by simp [sum_layerCard, hr]
  have hp : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  dsimp only
  simp_rw [← mul_div_assoc, ← sum_div]
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    linarith [hw.1]
  intro hn'
  refine ⟨?_, ?_, ?_⟩
  · apply strictAntiOn_of_succ_lt Set.ordConnected_Iio
    intro j _ _ hj
    change j + 1 < r at hj
    apply div_lt_div_of_pos_right _ (by positivity)
    change alternatingCount layer r (j + 1) < alternatingCount layer r j
    rw [alt_step layer (show j < r by omega)]
    linarith [(ha (show j + 1 ≤ r - 1 by omega)).2]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      (n : ℝ) = ∑ j ∈ range r, (layerCard layer j : ℝ) := by exact_mod_cast hsum.symm
      _ ≤ _ := sum_le_sum fun j hj => le_mul_of_one_le_right (by positivity)
        (ha (Nat.le_sub_one_of_lt (mem_range.mp hj))).1
  · have hcase : 0 + 1 < r ∨ 3 ≤ layerCard layer 0 := by
      by_cases h : 1 < r
      · exact Or.inl h
      · have : r = 1 := by omega
        simp [this] at hsum
        exact Or.inr (hsum.symm ▸ hn')
    rw [div_lt_iff₀ (by positivity)]
    refine (hw.2 hcase).trans_eq ?_
    have hp' : (2 : ℝ) ^ (n - 1) = 2 ^ (n - 2) * 2 := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    rw [hp, hp']
    field_simp

end NestedCanalizing

open NestedCanalizing

/-- **Activities and average sensitivity of Boolean nested canalizing functions.** Let $n\ge2$.
Assign the bits to layers $0,\ldots,r-1$, with positive sizes $k_j$ and $k_{r-1}\ge2$.
For arbitrary exceptional bits $a_i$, let $f$ be the nested rule with no output flip.
Write $P_j=2^{n-\sum_{i<j} k_i}$ and $C_l=\sum_{j=l}^{r-1}(-1)^{j-l}P_{j+1}$.
Then $f$ is true on $C_0$ inputs and false on $\sum_{j=0}^r(-1)^jP_j$ inputs.
For either output flip $b$, each variable in layer $l$ changes $f\oplus b$ on a uniform
input with probability $A_l=C_l/2^{n-1}$. Here influence uses the sign encoding of the output.
Average sensitivity is $s=\sum_{l=0}^{r-1} k_l A_l<2$. For $n\ge3$, the $A_l$ decrease
strictly from the outermost layer inwards and $n/2^{n-1}\le s<2-1/2^{n-2}$.

Source: [Y. Li, J. O. Adeyeye, D. Murrugarra, B. Aguilar and R. Laubenbacher,
*Boolean nested canalizing functions: a comprehensive analysis*
(Theorems 5.1 and 5.2, Corollary 5.1) (not read; unverified)][li2013nested]. -/
public theorem nestedCanalizing_activities (layer : Fin n → ℕ) (a : BoolCube n) (b : Bool)
    (hn : 2 ≤ n) (hr : ∀ i, layer i < r) (hk : ∀ j < r, 0 < #{i | layer i = j})
    (hlast : 2 ≤ #{i | layer i = r - 1}) :
    let k := fun j => #{i | layer i = j}
    let P := fun j => (2 : ℝ) ^ (n - ∑ i ∈ range j, k i)
    let C := fun l => ∑ j ∈ Ico l r, (-1 : ℝ) ^ (j - l) * P (j + 1)
    let A := fun l => C l / 2 ^ (n - 1)
    let f := nestedCanalizing r layer a
    let F := fun x => cubeVal (f x ^^ b)
    (#{x | f x = true} : ℝ) = C 0 ∧
    (#{x | f x = false} : ℝ) = ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * P j ∧
    (∀ i, boolInfluence F i = A (layer i)) ∧
    boolTotalInfluence F = ∑ j ∈ range r, k j * A j ∧
    boolTotalInfluence F < 2 ∧
    (3 ≤ n → StrictAntiOn A (Set.Iio r) ∧ n / (2 : ℝ) ^ (n - 1) ≤ boolTotalInfluence F ∧
      boolTotalInfluence F < 2 - 1 / 2 ^ (n - 2)) := by
  intro k P C A f F
  have hw := weight_formula layer a r
  have hi : ∀ i, boolInfluence F i = A (layer i) := fun i => flip_count layer a b hn i (hr i)
  have hs : boolTotalInfluence F = ∑ j ∈ range r, k j * A j := by
    unfold boolTotalInfluence
    simp_rw [hi]
    exact total_formula layer r hr A
  refine ⟨hw.1, hw.2, hi, hs, ?_⟩
  rw [hs]
  exact activity_bounds layer hn hr hk hlast

end BooleanCube
