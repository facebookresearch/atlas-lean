/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Discrepancy.Counting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Field

/-!
# The partial coloring lemma

The partial coloring lemma of Beck and Spencer, in the counting form: for vectors $u_j$ with
$|u_{j,i}| \le M_j$ on a finite set $S$ and widths $r_j \ge 2$ with
$\sum_j e^{-r_j^2/4} \le |S|/96$, some $y \in \{-1, 0, 1\}^S$ with at least $|S|/16$ nonzero
entries has $|\langle y, u_j\rangle| \le r_j \sqrt{|S|} M_j$ for every $j$.

Each coloring of `S` is sorted into a bucket according to the rounded values of
$\langle \chi, u_j\rangle / (2 r_j \sqrt{|S|} M_j)$. A Chernoff bound and a pigeonhole principle
with product weights (in place of entropy) give a bucket with at least $2^{|S|} e^{-|S|/8}$
colorings, which is more than a Hamming ball of radius $|S|/16$ holds; half the difference of
two far-apart colorings in that bucket is `y`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Discrepancy

open Real Finset
open scoped symmDiff

variable {β : Type*}

/-- **Bucket of a value.** The integer nearest to $x / (2 r s)$, namely
$\lfloor x / (2 r s) + 1/2 \rfloor$. -/
private noncomputable def bucket (r s x : ℝ) : ℤ := ⌊x / (2 * r * s) + 1 / 2⌋

/-- **Values in one bucket are close.** If $r, s > 0$ and `x`, `x'` lie in the same bucket, then
$|x - x'| < 2 r s$. -/
private theorem abs_sub_lt_of_bucket_eq {r s x x' : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : bucket r s x = bucket r s x') : |x - x'| < 2 * r * s := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  have hp : 0 < 2 * r * s := by positivity
  have e : x / (2 * r * s) + 1 / 2 - (x' / (2 * r * s) + 1 / 2) = (x - x') / (2 * r * s) := by
    ring
  rw [e, abs_div, abs_of_pos hp, div_lt_one hp] at h1
  exact h1

/-- **Pointwise bound on the code length of a bucket.** For $r \ge 2$, $s > 0$ and
$\rho = e^{-r^2/2}$, the bucket $b$ of `X` satisfies
$-\log q_\rho(b) \le 2\rho + (\log 6 + r^2/2)\, e^{r |X|/s - r^2}$. -/
private theorem neg_log_intWeight_bucket_le {r s X : ℝ} (hr : 2 ≤ r) (hs : 0 < s) :
    -log (intWeight (exp (-r ^ 2 / 2)) (bucket r s X)) ≤
      2 * exp (-r ^ 2 / 2) + (log 6 + r ^ 2 / 2) * exp (r * (|X| / s) - r ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hρ0 : 0 < exp (-r ^ 2 / 2) := exp_pos _
  have hρ1 : exp (-r ^ 2 / 2) ≤ 1 / 2 := by
    have h1 : exp (-r ^ 2 / 2) ≤ exp (-2) := exp_le_exp.mpr (by nlinarith)
    have h2 : (2 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
    have h3 : exp (-2) ≤ 1 / 2 := by
      rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos 2) (by norm_num)]
      linarith
    linarith
  have hlog6 : 0 ≤ log 6 := log_nonneg (by norm_num)
  have hE0 : 0 < exp (r * (|X| / s) - r ^ 2) := exp_pos _
  by_cases hb : bucket r s X = 0
  · rw [hb]
    have hq : 1 - exp (-r ^ 2 / 2) ≤ intWeight (exp (-r ^ 2 / 2)) 0 := by
      simp only [intWeight, ↓reduceIte, Int.natAbs_zero, pow_zero, mul_one]
      linarith
    have hl : -log (intWeight (exp (-r ^ 2 / 2)) 0) ≤ -log (1 - exp (-r ^ 2 / 2)) :=
      neg_le_neg (log_le_log (by linarith) hq)
    have hl2 : -log (1 - exp (-r ^ 2 / 2)) ≤ 2 * exp (-r ^ 2 / 2) := by
      have h1 := one_sub_inv_le_log_of_pos (show 0 < 1 - exp (-r ^ 2 / 2) by linarith)
      have h3 : (1 - exp (-r ^ 2 / 2))⁻¹ ≤ 1 + 2 * exp (-r ^ 2 / 2) := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have : 0 ≤ (log 6 + r ^ 2 / 2) * exp (r * (|X| / s) - r ^ 2) := by positivity
    linarith
  · have hq : intWeight (exp (-r ^ 2 / 2)) (bucket r s X) =
        exp (-r ^ 2 / 2) / 3 * (1 / 2) ^ (bucket r s X).natAbs := by
      simp only [intWeight, hb, ↓reduceIte, zero_add]
    have hlog : log (exp (-r ^ 2 / 2) / 3 * (1 / 2) ^ (bucket r s X).natAbs) =
        -r ^ 2 / 2 - log 3 - (bucket r s X).natAbs * log 2 := by
      rw [log_mul (by positivity) (by positivity), log_div hρ0.ne' (by norm_num), log_pow,
        log_exp, one_div, log_inv]
      ring
    rw [hq, hlog]
    set x := X / (2 * r * s) with hx_def
    have hfl : (bucket r s X : ℝ) ≤ x + 1 / 2 ∧ x + 1 / 2 < bucket r s X + 1 :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have hx : 1 / 2 ≤ |x| := by
      by_contra h
      replace h := not_le.mp h
      apply hb
      change ⌊x + 1 / 2⌋ = 0
      rw [Int.floor_eq_zero_iff]
      have := abs_lt.mp h
      constructor <;> linarith [this.1, this.2]
    have hbabs : |(bucket r s X : ℝ)| ≤ |x| + 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le x, le_abs_self x, hfl.1, hfl.2]
    have hxabs : |x| = |X| / s / (2 * r) := by
      rw [hx_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * r * s)]
      field_simp
    set Y := |X| / s with hY
    have hY0 : 0 ≤ Y := by positivity
    have hYr : r ≤ Y := by
      have h1 : 1 / 2 ≤ Y / (2 * r) := hxabs ▸ hx
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hbY : |(bucket r s X : ℝ)| ≤ Y / r := by
      have h1 : Y / (2 * r) + 1 / 2 ≤ Y / r := by
        rw [div_add_div _ _ (by positivity) (by norm_num), div_le_div_iff₀ (by positivity) hr0]
        nlinarith
      rw [hxabs] at hbabs
      linarith
    have hnat : ((bucket r s X).natAbs : ℝ) = |(bucket r s X : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hE1 : 1 ≤ exp (r * Y - r ^ 2) := one_le_exp (by nlinarith)
    have hYE : Y / r ≤ exp (r * Y - r ^ 2) := by
      have h1 : Y / r ≤ r * Y - r ^ 2 + 1 := by
        rw [div_le_iff₀ hr0]
        nlinarith [mul_nonneg (sub_nonneg.mpr hYr) (show 0 ≤ r ^ 2 - 1 by nlinarith)]
      linarith [add_one_le_exp (r * Y - r ^ 2)]
    have hlog6' : log 6 = log 2 + log 3 := by
      rw [← log_mul (by norm_num) (by norm_num)]
      norm_num
    have hl2 : 0 ≤ log 2 := log_nonneg (by norm_num)
    have hl3 : 0 ≤ log 3 := log_nonneg (by norm_num)
    have k1 := mul_le_mul_of_nonneg_left hE1 (show 0 ≤ log 3 + r ^ 2 / 2 by positivity)
    have k2 := mul_le_mul_of_nonneg_right (hnat ▸ (hbY.trans hYE)) hl2
    rw [hlog6']
    nlinarith

/-- **Average code length of a bucket.** If $|u_i| \le M$ on a nonempty `S` and $r \ge 2$, then
summed over all colorings $T \subseteq S$, with $s = \sqrt{|S|} M$ and $\rho = e^{-r^2/2}$,
$\sum_T -\log q_\rho(b(T)) \le 2^{|S|} \cdot 12 e^{-r^2/4}$. -/
private theorem sum_neg_log_intWeight_le [DecidableEq β] (S : Finset β) (hS : S.Nonempty)
    (u : β → ℝ) {M r : ℝ} (hM : 0 < M) (hu : ∀ i ∈ S, |u i| ≤ M) (hr : 2 ≤ r) :
    ∑ T ∈ S.powerset, -log (intWeight (exp (-r ^ 2 / 2))
        (bucket r (√(#S : ℝ) * M) (signSum S T u))) ≤ 2 ^ #S * (12 * exp (-r ^ 2 / 4)) := by
  have hw : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have hs : 0 < √(#S : ℝ) * M := mul_pos (sqrt_pos.mpr hw) hM
  have hs2 : (√(#S : ℝ) * M) ^ 2 = #S * M ^ 2 := by rw [mul_pow, sq_sqrt hw.le]
  have hr0 : 0 < r := by linarith
  have hC : 0 ≤ log 6 + r ^ 2 / 2 := add_nonneg (log_nonneg (by norm_num)) (by positivity)
  have key : exp (-r ^ 2) * exp (r ^ 2 / 2) = exp (-r ^ 2 / 2) := by
    rw [← exp_add]; ring_nf
  have hmid : (#S : ℝ) * ((r / (√(#S : ℝ) * M)) ^ 2 * M ^ 2 / 2) = r ^ 2 / 2 := by
    rw [div_pow, hs2]
    field_simp
  calc ∑ T ∈ S.powerset, -log (intWeight (exp (-r ^ 2 / 2))
          (bucket r (√(#S : ℝ) * M) (signSum S T u)))
      ≤ ∑ T ∈ S.powerset, (2 * exp (-r ^ 2 / 2) + (log 6 + r ^ 2 / 2) *
          exp (r * (|signSum S T u| / (√(#S : ℝ) * M)) - r ^ 2)) :=
        sum_le_sum fun T _ => neg_log_intWeight_bucket_le hr hs
    _ = 2 ^ #S * (2 * exp (-r ^ 2 / 2)) + (log 6 + r ^ 2 / 2) * exp (-r ^ 2) *
          ∑ T ∈ S.powerset, exp (r / (√(#S : ℝ) * M) * |signSum S T u|) := by
        rw [sum_add_distrib, sum_const, card_powerset, nsmul_eq_mul, mul_sum]
        congr 1
        · push_cast; ring
        · refine sum_congr rfl fun T _ => ?_
          rw [mul_assoc, ← exp_add]
          congr 2
          ring
    _ ≤ 2 ^ #S * (2 * exp (-r ^ 2 / 2)) + (log 6 + r ^ 2 / 2) * exp (-r ^ 2) *
          (2 * (2 ^ #S * exp (#S * ((r / (√(#S : ℝ) * M)) ^ 2 * M ^ 2 / 2)))) := by
        gcongr
        exact sum_exp_abs_signSum_le S u _ M hu
    _ = 2 ^ #S * (2 * exp (-r ^ 2 / 2) * (1 + (log 6 + r ^ 2 / 2))) := by
        rw [hmid]
        linear_combination (2 * (log 6 + r ^ 2 / 2) * 2 ^ #S) * key
    _ ≤ 2 ^ #S * (12 * exp (-r ^ 2 / 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hexp : r ^ 2 / 4 + 1 ≤ exp (r ^ 2 / 4) := add_one_le_exp _
        have hlog6 : log 6 ≤ 5 := by
          linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]
        have hsplit : exp (-r ^ 2 / 2) * exp (r ^ 2 / 4) = exp (-r ^ 2 / 4) := by
          rw [← exp_add]; ring_nf
        have h1 : 1 + (log 6 + r ^ 2 / 2) ≤ 6 * exp (r ^ 2 / 4) := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (-r ^ 2 / 2)).le
        rw [← hsplit]
        linarith

/-- **Partial coloring lemma.** Let $S$ be a finite set, and for finitely many indices $j$ let
$u_j$ be real vectors with $|u_{j,i}| \le M_j$ for $i \in S$, where $M_j > 0$. Let $r_j \ge 2$
satisfy $\sum_j e^{-r_j^2/4} \le |S|/96$. Then some vector $y$ with all entries in
$\{-1, 0, 1\}$ has at least $|S|/16$ nonzero entries in $S$ and
$|\sum_{i \in S} y_i u_{j,i}| \le r_j \sqrt{|S|} M_j$ for every $j$. -/
theorem partial_coloring {ι : Type*} [Fintype ι] (S : Finset β) (u : ι → β → ℝ)
    (M r : ι → ℝ) (hM : ∀ j, 0 < M j) (hu : ∀ j, ∀ i ∈ S, |u j i| ≤ M j)
    (hr : ∀ j, 2 ≤ r j) (hsum : ∑ j, exp (-r j ^ 2 / 4) ≤ #S / 96) :
    ∃ y : β → ℝ, (∀ i, y i = 0 ∨ y i = 1 ∨ y i = -1) ∧
      (#S : ℝ) / 16 ≤ #{i ∈ S | y i ≠ 0} ∧
      ∀ j, |∑ i ∈ S, y i * u j i| ≤ r j * √(#S : ℝ) * M j := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, fun _ => Or.inl rfl, by simp, fun j => by simp⟩
  have hw : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have hρ0 : ∀ j, 0 < exp (-r j ^ 2 / 2) := fun j => exp_pos _
  have hρ1 : ∀ j, exp (-r j ^ 2 / 2) ≤ 1 := fun j =>
    exp_le_one_iff.mpr (by have := sq_nonneg (r j); linarith)
  let b : Finset β → ι → ℤ := fun T j => bucket (r j) (√(#S : ℝ) * M j) (signSum S T (u j))
  let q : (ι → ℤ) → ℝ := fun k => ∏ j, intWeight (exp (-r j ^ 2 / 2)) (k j)
  have hq0 : ∀ k, 0 < q k := fun k => prod_pos fun j _ => intWeight_pos (hρ0 j) (hρ1 j) _
  have hq1 : ∑ k ∈ S.powerset.image b, q k ≤ 1 :=
    sum_prod_le_one (fun j k => intWeight (exp (-r j ^ 2 / 2)) k)
      (fun j k => (intWeight_pos (hρ0 j) (hρ1 j) k).le)
      (fun j K => sum_intWeight_le_one (hρ0 j).le (hρ1 j) K) _
  obtain ⟨T₀, hT₀, hbig⟩ := exists_large_fiber S.powerset S.powerset_nonempty b q
    (fun T _ => hq0 (b T)) hq1
  rw [card_powerset] at hbig
  have hlog : -((2 : ℝ) ^ #S * (#S / 8)) ≤ ∑ T ∈ S.powerset, log (q (b T)) := by
    have h1 : ∑ T ∈ S.powerset, log (q (b T)) =
        ∑ j, ∑ T ∈ S.powerset, log (intWeight (exp (-r j ^ 2 / 2)) (b T j)) := by
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      exact log_prod fun j _ => (intWeight_pos (hρ0 j) (hρ1 j) _).ne'
    have h2 : ∀ j, -((2 : ℝ) ^ #S * (12 * exp (-r j ^ 2 / 4))) ≤
        ∑ T ∈ S.powerset, log (intWeight (exp (-r j ^ 2 / 2)) (b T j)) := by
      intro j
      have h3 : ∑ T ∈ S.powerset, -log (intWeight (exp (-r j ^ 2 / 2)) (b T j)) ≤
          2 ^ #S * (12 * exp (-r j ^ 2 / 4)) :=
        sum_neg_log_intWeight_le S hS (u j) (hM j) (hu j) (hr j)
      rw [sum_neg_distrib] at h3
      linarith
    rw [h1]
    calc -((2 : ℝ) ^ #S * (#S / 8)) ≤ -((2 : ℝ) ^ #S * (12 * ∑ j, exp (-r j ^ 2 / 4))) := by
          have : 12 * ∑ j, exp (-r j ^ 2 / 4) ≤ #S / 8 := by linarith
          have h4 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ #S)
          linarith
      _ = ∑ j, -((2 : ℝ) ^ #S * (12 * exp (-r j ^ 2 / 4))) := by
          rw [mul_sum, mul_sum, sum_neg_distrib]
      _ ≤ _ := sum_le_sum fun j _ => h2 j
  have hF : (2 : ℝ) ^ #S * exp (-((#S : ℝ) / 8)) ≤ #{T ∈ S.powerset | b T = b T₀} := by
    refine le_trans ?_ hbig
    push_cast
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hfar : ∃ T ∈ S.powerset, b T = b T₀ ∧ (#S : ℝ) / 16 ≤ #(T ∆ T₀) := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have hsub : {T ∈ S.powerset | b T = b T₀} ⊆
        {T ∈ S.powerset | (#(T ∆ T₀) : ℝ) < #S / 16} := by
      intro T hT
      rw [mem_filter] at hT ⊢
      exact ⟨hT.1, hcon T hT.1 hT.2⟩
    have h1 := card_le_card hsub
    have h2 := card_symmDiff_lt_le S T₀ (mem_powerset.mp hT₀) (#S / 16)
    have h3 : (2 : ℝ) ^ #S * exp (-((#S : ℝ) / 8)) ≤
        exp (log 2 * (#S / 16)) * (3 / 2) ^ #S := by
      calc _ ≤ _ := hF
        _ ≤ _ := by exact_mod_cast h1
        _ ≤ _ := h2
    have e2 : (2 : ℝ) ^ #S = exp (log 2 * #S) := by
      rw [← rpow_natCast, rpow_def_of_pos two_pos]
    have e3 : (3 / 2 : ℝ) ^ #S = exp (log (3 / 2) * #S) := by
      rw [← rpow_natCast, rpow_def_of_pos (by norm_num)]
    rw [e2, e3, ← exp_add, ← exp_add, exp_le_exp] at h3
    have hl43 : 1 / 4 ≤ log (4 / 3) := by
      have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
      norm_num at this ⊢
      linarith
    have hls : log (3 / 2) + log (4 / 3) = log 2 := by
      rw [← log_mul (by norm_num) (by norm_num)]
      norm_num
    have hl2 := log_two_lt_d9
    nlinarith [mul_le_mul_of_nonneg_left hl43 hw.le, mul_lt_mul_of_pos_left hl2 hw]
  obtain ⟨T, hT, hbT, hfarT⟩ := hfar
  have hTS : T ⊆ S := mem_powerset.mp hT
  have hT₀S : T₀ ⊆ S := mem_powerset.mp hT₀
  refine ⟨fun i => ((if i ∈ T then 1 else -1) - (if i ∈ T₀ then 1 else -1)) / 2, ?_, ?_, ?_⟩
  · intro i
    beta_reduce
    split_ifs <;> norm_num
  · refine hfarT.trans ?_
    exact_mod_cast card_le_card fun i hi => by
      rw [mem_filter]
      rcases mem_symmDiff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hTS h1, by norm_num [h1, h2]⟩
      · exact ⟨hT₀S h1, by norm_num [h1, h2]⟩
  · intro j
    beta_reduce
    have hsig : ∑ i ∈ S, ((if i ∈ T then 1 else -1) - (if i ∈ T₀ then 1 else -1)) / 2 * u j i =
        (signSum S T (u j) - signSum S T₀ (u j)) / 2 := by
      rw [signSum, signSum, ← sum_sub_distrib, Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hsig]
    have hbj : bucket (r j) (√(#S : ℝ) * M j) (signSum S T (u j)) =
        bucket (r j) (√(#S : ℝ) * M j) (signSum S T₀ (u j)) := congrFun hbT j
    have h1 := abs_sub_lt_of_bucket_eq (by linarith [hr j])
      (mul_pos (sqrt_pos.mpr hw) (hM j)) hbj
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    linarith

end MathlibExt.Combinatorics.Discrepancy
