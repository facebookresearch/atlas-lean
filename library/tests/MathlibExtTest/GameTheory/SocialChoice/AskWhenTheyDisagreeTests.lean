/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.AskWhenTheyDisagree

/-!
# Tests for asking the expensive judge when the cheap ones disagree

One cheap judge; three and two cheap judges at $7/10$ with an expensive judge at $9/10$ ($91/100$
and $63/100$, $217/250$ and $21/50$); equal odds ($3/4$ twice against $9/10$); cheap judges at
$1/2$; two cheap judges at $3/4$ enough against $9/10$; an expensive judge worse on the
disagreements ($847/1000$); an expensive judge at $1/2$; and two dependent cheap judges. Every
hypothesis is proved.
-/

open MathlibExt.GameTheory.SocialChoice.AskWhenTheyDisagree Finset Real

namespace AskWhenTheyDisagreeTests

/-! ### One cheap judge -/

-- With one cheap judge, its verdict is always kept: the rule is right with probability `p`, the
-- expensive judge is never asked, and the ratio of all right to all wrong is `p/(1 - p)`.
example (p a : ℝ) : ruleRight (indepLaw ![p]) a = p ∧ askRate (indepLaw ![p]) = 0 ∧
    allRight (indepLaw ![p]) = p ∧ allWrong (indepLaw ![p]) = 1 - p := by
  obtain ⟨h1, h2, -, h4⟩ := ruleRight_eq le_rfl (indepLaw ![p]) a
  obtain ⟨hsum, hR, hW⟩ := h4 ![p]
  simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one] at hR hW
  refine ⟨?_, ?_, hR, hW⟩
  · rw [h1, hsum, hR, hW]
    ring
  · rw [h2, hsum, hR, hW]
    ring

/-! ### Three cheap judges at `7/10` and one at `9/10` -/

-- Three cheap judges right with probability `7/10`: the rule is right with probability `91/100`,
-- more than the expensive judge at `9/10`, and asks it with probability `63/100`.
example : ruleRight (indepLaw ![7 / 10, 7 / 10, 7 / 10]) (9 / 10) = 91 / 100 ∧
    askRate (indepLaw ![7 / 10, 7 / 10, 7 / 10]) = 63 / 100 := by
  obtain ⟨h1, h2, -, h4⟩ := ruleRight_eq (by norm_num) (indepLaw ![7 / 10, 7 / 10, 7 / 10])
    (9 / 10)
  obtain ⟨hsum, hR, hW⟩ := h4 ![7 / 10, 7 / 10, 7 / 10]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hR hW
  refine ⟨?_, ?_⟩
  · rw [h1, hsum, hR, hW]
    norm_num
  · rw [h2, hsum, hR, hW]
    norm_num

-- Two cheap judges right with probability `7/10`: the rule is right with probability
-- `217/250 = 0.868`, less than the expensive judge at `9/10`, and asks it with probability `21/50`.
example : ruleRight (indepLaw ![7 / 10, 7 / 10]) (9 / 10) = 217 / 250 ∧
    ruleRight (indepLaw ![7 / 10, 7 / 10]) (9 / 10) < 9 / 10 ∧
    askRate (indepLaw ![7 / 10, 7 / 10]) = 21 / 50 := by
  obtain ⟨h1, h2, -, h4⟩ := ruleRight_eq (by norm_num) (indepLaw ![7 / 10, 7 / 10]) (9 / 10)
  obtain ⟨hsum, hR, hW⟩ := h4 ![7 / 10, 7 / 10]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hR hW
  have h : ruleRight (indepLaw ![7 / 10, 7 / 10]) (9 / 10) = 217 / 250 := by
    rw [h1, hsum, hR, hW]
    norm_num
  refine ⟨h, by rw [h]; norm_num, ?_⟩
  rw [h2, hsum, hR, hW]
  norm_num

/-! ### Equal odds -/

-- Two cheap judges right with probability `3/4` have the product of odds `9`, the odds of an
-- expensive judge right with probability `9/10`: the rule is right with probability `9/10`, and
-- the log-odds agree.
example : ruleRight (indepLaw ![3 / 4, 3 / 4]) (9 / 10) = 9 / 10 ∧
    log ((9 / 10) / (1 - 9 / 10)) =
      ∑ i, log (![(3 : ℝ) / 4, 3 / 4] i / (1 - ![(3 : ℝ) / 4, 3 / 4] i)) := by
  have hp0 : ∀ i, (0 : ℝ) < ![3 / 4, 3 / 4] i := by
    intro i
    fin_cases i <;> norm_num
  have hp1 : ∀ i, ![(3 : ℝ) / 4, 3 / 4] i < 1 := by
    intro i
    fin_cases i <;> norm_num
  obtain ⟨-, h2⟩ := ruleRight_gt_iff (by norm_num) hp0 hp1 (a := 9 / 10) (by norm_num)
    (by norm_num)
  obtain ⟨h1, -, -, h4⟩ := ruleRight_eq (by norm_num) (indepLaw ![3 / 4, 3 / 4]) (9 / 10)
  obtain ⟨hsum, hR, hW⟩ := h4 ![3 / 4, 3 / 4]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hR hW
  have h : ruleRight (indepLaw ![3 / 4, 3 / 4]) (9 / 10) = 9 / 10 := by
    rw [h1, hsum, hR, hW]
    norm_num
  exact ⟨h, h2.1 h⟩

/-! ### Cheap judges without information -/

-- Cheap judges right with probability `1/2` never reach an expensive judge better than `1/2`; two
-- of them with an expensive judge at `9/10` give `7/10`.
example {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 1 / 2 < a) (ha1 : a ≤ 1) :
    ruleRight (indepLaw fun _ : Fin k => (1 / 2 : ℝ)) a < a ∧
    ruleRight (indepLaw ![1 / 2, 1 / 2]) (9 / 10) = 7 / 10 := by
  refine ⟨(equal_judges_needed hk).2 (by norm_num) le_rfl ha ha1, ?_⟩
  obtain ⟨h1, -, -, h4⟩ := ruleRight_eq (by norm_num) (indepLaw ![1 / 2, 1 / 2]) (9 / 10)
  obtain ⟨hsum, hR, hW⟩ := h4 ![1 / 2, 1 / 2]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hR hW
  rw [h1, hsum, hR, hW]
  norm_num

/-! ### Equal cheap judges -/

-- With equal cheap judges at `3/4` and an expensive judge at `9/10` (odds `3` and `9`), two cheap
-- judges are enough: `log 9 / log 3 = 2`.
example : 9 / 10 ≤ ruleRight (indepLaw fun _ : Fin 2 => (3 / 4 : ℝ)) (9 / 10) := by
  refine ((equal_judges_needed (k := 2) (by norm_num)).1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 ?_
  have h3 : (3 / 4 : ℝ) / (1 - 3 / 4) = 3 := by norm_num
  have h9 : (9 / 10 : ℝ) / (1 - 9 / 10) = 3 ^ 2 := by norm_num
  rw [h3, h9, log_pow, mul_div_assoc, div_self (log_pos (by norm_num : (1 : ℝ) < 3)).ne']
  norm_num

/-! ### An expensive judge that is worse on the disagreements -/

-- For three independent cheap judges at `7/10` and an expensive judge right with probability `8/10`
-- on their disagreements, the rule is right with probability `847/1000`, below a separate benchmark
-- of `9/10`.
example : ruleRight (indepLaw ![7 / 10, 7 / 10, 7 / 10]) (8 / 10) = 847 / 1000 := by
  obtain ⟨h1, -, -, h4⟩ := ruleRight_eq (by norm_num) (indepLaw ![7 / 10, 7 / 10, 7 / 10])
    (8 / 10)
  obtain ⟨hsum, hR, hW⟩ := h4 ![7 / 10, 7 / 10, 7 / 10]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hR hW
  rw [h1, hsum, hR, hW]
  norm_num

/-! ### An expensive judge no better than chance -/

-- An expensive judge right with probability `1/2` is met or exceeded by any number `k ≥ 1` of cheap
-- judges right with probability `3/4`.
example {k : ℕ} (hk : 1 ≤ k) :
    1 / 2 ≤ ruleRight (indepLaw fun _ : Fin k => (3 / 4 : ℝ)) (1 / 2) := by
  refine ((equal_judges_needed hk).1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 ?_
  have h : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  rw [h, log_one, zero_div]
  positivity

/-! ### Dependent cheap judges -/

-- The joint law of two cheap judges: both right `1/2`, both wrong `1/10`, one right `1/5` each.
private noncomputable def joint (v : Fin 2 → Bool) : ℝ :=
  if v 0 then (if v 1 then 1 / 2 else 1 / 5) else (if v 1 then 1 / 5 else 1 / 10)

-- With this law the rule is right with probability `1/2 + (2/5) a` and asks the expensive judge
-- with probability `2/5`.
example (a : ℝ) : ruleRight joint a = 1 / 2 + 2 / 5 * a ∧ askRate joint = 2 / 5 := by
  obtain ⟨h1, h2, -, -⟩ := ruleRight_eq (by norm_num) joint a
  have hsplit : ∀ f : (Fin 2 → Bool) → ℝ, ∑ v, f v =
      f ![true, true] + f ![true, false] + (f ![false, true] + f ![false, false]) := by
    intro f
    rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, piFinTwoEquiv_symm_apply]
    rfl
  have hsum : ∑ v, joint v = 1 := by
    rw [hsplit]
    norm_num [joint]
  have hR : allRight joint = 1 / 2 := by
    rw [allRight, hsplit]
    norm_num [joint, Fin.forall_fin_two]
  have hW : allWrong joint = 1 / 10 := by
    rw [allWrong, hsplit]
    norm_num [joint, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [h1, hsum, hR, hW]
    ring
  · rw [h2, hsum, hR, hW]
    norm_num

end AskWhenTheyDisagreeTests
