/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HenonWanderingDomain.HalfLine
import Mathlib.Tactic.LinearCombination

/-!
# Bounded distortion on a half line

The ratio between a change of a half line solution at the first site and the change at a far site
which causes it is the same, up to a factor two, for all problems with the same forcing up to that
site.
-/

public section

namespace MathlibExt.Dynamics.HenonWanderingDomain

private theorem abs_sub_le_of_between {u v u' v' c c' S : ℝ} (h1 : min u v ≤ c) (h2 : c ≤ max u v)
    (h1' : min u' v' ≤ c') (h2' : c' ≤ max u' v') (h3 : |u' - u| ≤ S) (h4 : |v' - u| ≤ S)
    (h5 : |u' - v| ≤ S) (h6 : |v' - v| ≤ S) : |c - c'| ≤ S := by
  rw [abs_le] at *
  constructor
  · rcases min_choice u v with h | h <;> rcases max_choice u' v' with h' | h' <;>
      rw [h] at h1 <;> rw [h'] at h2' <;> linarith [h3.2, h4.2, h5.2, h6.2]
  · rcases max_choice u v with h | h <;> rcases min_choice u' v' with h' | h' <;>
      rw [h] at h2 <;> rw [h'] at h1' <;> linarith [h3.1, h4.1, h5.1, h6.1]

-- The ratios `ζ k / ζ (k + 1)` for a solution of `m k * ζ (k + 1) = A * ζ (k + 2) + B * ζ k` with
-- `ζ 0 = 0`.
private noncomputable def ratio (A B : ℝ) (m : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => A / (m k - B * ratio A B m k)

private theorem ratio_bounds {A B : ℝ} (hAB : IsCoeff A B) {m : ℕ → ℝ} (hm : ∀ k, 19 / 2 ≤ m k)
    (k : ℕ) : 0 ≤ ratio A B m k ∧ B * ratio A B m k ≤ jac := by
  have hA := hAB.A_pos
  have hB := hAB.B_pos
  have hj := jac_pos
  have hj' := jac_le
  induction k with
  | zero => simp [ratio, hj.le]
  | succ k ih =>
    have h1 : 9 ≤ m k - B * ratio A B m k := by linarith [hm k, ih.2]
    refine ⟨by rw [ratio]; positivity, ?_⟩
    rw [ratio, ← mul_div_assoc, mul_comm B A, hAB.mul_eq]
    rw [div_le_iff₀ (by linarith)]
    nlinarith

private theorem nine_le {A B : ℝ} (hAB : IsCoeff A B) {m : ℕ → ℝ} (hm : ∀ k, 19 / 2 ≤ m k)
    (k : ℕ) : 9 ≤ m k - B * ratio A B m k := by
  have := (ratio_bounds hAB hm k).2
  linarith [hm k, jac_le]

private theorem ratio_spec {A B : ℝ} (hAB : IsCoeff A B) {m ζ : ℕ → ℝ} (hm : ∀ k, 19 / 2 ≤ m k)
    (h0 : ζ 0 = 0) {N : ℕ}
    (h : ∀ k < N, m k * ζ (k + 1) = A * ζ (k + 2) + B * ζ k) :
    ∀ k ≤ N, ζ k = ratio A B m k * ζ (k + 1) := by
  intro k
  induction k with
  | zero => intro _; simp [ratio, h0]
  | succ k ih =>
    intro hk
    have h1 := h k (by omega)
    have h2 := ih (by omega)
    have h3 := nine_le hAB hm k
    rw [ratio, div_mul_eq_mul_div, eq_div_iff (by linarith)]
    linear_combination h1 + B * h2

-- Comparison of the ratios of two problems.
private theorem ratio_compare {A B : ℝ} (hAB : IsCoeff A B) {m m' d : ℕ → ℝ}
    (hm : ∀ k, 19 / 2 ≤ m k) (hm' : ∀ k, 19 / 2 ≤ m' k) {N : ℕ} (hd : ∀ k, 0 ≤ d k)
    (hmm : ∀ k < N, |m k - m' k| ≤ d k) (hdd : ∀ k, k + 1 < N → d k ≤ 8 * d (k + 1)) :
    ∀ k < N, |B * ratio A B m k - B * ratio A B m' k| ≤ d k ∧
      ratio A B m (k + 1) ≤ (1 + d k) * ratio A B m' (k + 1) := by
  have hA := hAB.A_pos
  have hj := jac_pos
  have hj' := jac_le
  have hsecond : ∀ k < N, |B * ratio A B m k - B * ratio A B m' k| ≤ d k →
      ratio A B m (k + 1) ≤ (1 + d k) * ratio A B m' (k + 1) := by
    intro k hk h1
    have h2 := nine_le hAB hm k
    have h3 := nine_le hAB hm' k
    have h4 := abs_le.mp (hmm k hk)
    have h5 := abs_le.mp h1
    have h6 := hd k
    rw [ratio, ratio, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    have h7 : m' k - B * ratio A B m' k ≤ (1 + d k) * (m k - B * ratio A B m k) := by
      nlinarith
    calc A * (m' k - B * ratio A B m' k) ≤ A * ((1 + d k) * (m k - B * ratio A B m k)) := by gcongr
      _ = _ := by ring
  intro k
  induction k with
  | zero =>
    intro hk
    have h1 : |B * ratio A B m 0 - B * ratio A B m' 0| ≤ d 0 := by simpa [ratio] using hd 0
    exact ⟨h1, hsecond 0 hk h1⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, -⟩ := ih (by omega)
    have h2 := nine_le hAB hm k
    have h3 := nine_le hAB hm' k
    have h4 := hmm k (by omega)
    have key : |B * ratio A B m (k + 1) - B * ratio A B m' (k + 1)| ≤ d (k + 1) := by
      have e1 : B * ratio A B m (k + 1) - B * ratio A B m' (k + 1) =
          jac * ((m' k - B * ratio A B m' k) - (m k - B * ratio A B m k)) /
            ((m k - B * ratio A B m k) * (m' k - B * ratio A B m' k)) := by
        rw [ratio, ratio, ← hAB.mul_eq]
        have h5 : m k - B * ratio A B m k ≠ 0 := by linarith
        have h6 : m' k - B * ratio A B m' k ≠ 0 := by linarith
        field_simp
      have h7 : |(m' k - B * ratio A B m' k) - (m k - B * ratio A B m k)| ≤ 2 * d k := by
        have h4' := abs_le.mp h4
        have h1' := abs_le.mp h1
        rw [abs_le]
        constructor <;> linarith
      have h9 := hdd k (by omega)
      have h10 := hd (k + 1)
      have h11 := hd k
      rw [e1]
      generalize m k - B * ratio A B m k = X at *
      generalize m' k - B * ratio A B m' k = Y at *
      have h8 : 81 ≤ X * Y := by nlinarith
      rw [abs_div, abs_mul, abs_of_pos hj, abs_of_pos (by linarith : 0 < X * Y),
        div_le_iff₀ (by linarith)]
      calc jac * |Y - X| ≤ 1 / 10 ^ 12 * (2 * d k) := by gcongr
        _ ≤ d (k + 1) * 81 := by linarith
        _ ≤ _ := by gcongr
    exact ⟨key, hsecond (k + 1) hk key⟩

-- The telescoping argument behind the distortion theorem.
private theorem telescope {A B : ℝ} (hAB : IsCoeff A B) {m m' ζ ζ' : ℕ → ℝ} {N : ℕ}
    (hm : ∀ k, 19 / 2 ≤ m k) (hm' : ∀ k, 19 / 2 ≤ m' k) (h0 : ζ 0 = 0) (h0' : ζ' 0 = 0)
    (h : ∀ k < N, m k * ζ (k + 1) = A * ζ (k + 2) + B * ζ k)
    (h' : ∀ k < N, m' k * ζ' (k + 1) = A * ζ' (k + 2) + B * ζ' k)
    (hmm : ∀ k < N, |m k - m' k| ≤ tiny * (20 * ((1 / 8 : ℝ) ^ (k + 1) + (1 / 8 : ℝ) ^ (N - k))))
    (hpos : 0 ≤ ζ (N + 1)) (hpos' : 0 ≤ ζ' (N + 1)) :
    ζ 1 * ζ' (N + 1) ≤ 2 * (ζ' 1 * ζ (N + 1)) := by
  have hspec := ratio_spec hAB hm h0 h
  have hspec' := ratio_spec hAB hm' h0' h'
  have hnn : ∀ j ≤ N + 1, 0 ≤ ζ (N + 1 - j) ∧ 0 ≤ ζ' (N + 1 - j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨hpos, hpos'⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have e1 : N + 1 - j = N + 1 - (j + 1) + 1 := by omega
      rw [e1] at h1 h2
      rw [hspec _ (by omega), hspec' _ (by omega)]
      exact ⟨mul_nonneg (ratio_bounds hAB hm _).1 h1, mul_nonneg (ratio_bounds hAB hm' _).1 h2⟩
  have hnn' : ∀ k ≤ N + 1, 0 ≤ ζ k ∧ 0 ≤ ζ' k := by
    intro k hk
    have := hnn (N + 1 - k) (by omega)
    rwa [show N + 1 - (N + 1 - k) = k by omega] at this
  have ht := tiny_pos
  have ht' := tiny_le
  have hcomp := ratio_compare hAB hm hm' (N := N)
    (d := fun k => tiny * (20 * ((1 / 8 : ℝ) ^ (k + 1) + (1 / 8 : ℝ) ^ (N - k))))
    (fun k => by positivity) hmm (by
      intro k hk
      have e1 : N - k = (N - (k + 1)) + 1 := by omega
      have e2 : (1 / 8 : ℝ) ^ (k + 1) = 8 * (1 / 8 : ℝ) ^ (k + 1 + 1) := by ring
      have e3 : (1 / 8 : ℝ) ^ (N - k) ≤ 8 * (1 / 8 : ℝ) ^ (N - (k + 1)) := by
        rw [e1, pow_succ]
        have : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (N - (k + 1)) := by positivity
        linarith
      calc tiny * (20 * ((1 / 8 : ℝ) ^ (k + 1) + (1 / 8 : ℝ) ^ (N - k)))
          ≤ tiny * (20 * (8 * (1 / 8 : ℝ) ^ (k + 1 + 1) + 8 * (1 / 8 : ℝ) ^ (N - (k + 1)))) := by
            rw [e2]; gcongr
        _ = _ := by ring)
  have main : ∀ k ≤ N, ζ 1 * ζ' (k + 1) ≤
      (1 + 1 / 4 * (1 - (1 / 8 : ℝ) ^ k) + 1 / 4 * (1 / 8 : ℝ) ^ (N - k)) *
        (ζ' 1 * ζ (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 := (hnn' 1 (by omega)).1
      have h2 := (hnn' 1 (by omega)).2
      have h3 : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (N - 0) := by positivity
      have h4 : 0 ≤ ζ' 1 * ζ 1 := mul_nonneg h2 h1
      rw [zero_add, pow_zero, sub_self, mul_zero, add_zero]
      nlinarith
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      obtain ⟨-, hc⟩ := hcomp k (by omega)
      have hs := hspec (k + 1) hk
      have hs' := hspec' (k + 1) hk
      have hr' : 0 < ratio A B m' (k + 1) := by
        rw [ratio]
        have := nine_le hAB hm' k
        have := hAB.A_pos
        positivity
      set p := (1 / 8 : ℝ) ^ (k + 1) with hp
      set q := (1 / 8 : ℝ) ^ (N - k) with hq
      have hp0 : 0 ≤ p := by positivity
      have hq0 : 0 ≤ q := by positivity
      have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have e1 : (1 / 8 : ℝ) ^ k = 8 * p := by rw [hp]; ring
      have e2 : (1 / 8 : ℝ) ^ (N - (k + 1)) = 8 * q := by
        rw [hq, show N - k = (N - (k + 1)) + 1 by omega]; ring
      have hp1' : 8 * p ≤ 1 := by rw [← e1]; exact pow_le_one₀ (by norm_num) (by norm_num)
      rw [e1] at ih
      rw [e2]
      set C := 1 + 1 / 4 * (1 - 8 * p) + 1 / 4 * q with hC
      have hC0 : 0 ≤ C := by linarith
      have hC2 : C ≤ 2 := by linarith
      have hz := (hnn' (k + 1 + 1) (by omega)).1
      have hz1 := (hnn' 1 (by omega)).2
      rw [hs, hs'] at ih
      have h5 : ratio A B m' (k + 1) * (ζ 1 * ζ' (k + 1 + 1)) ≤
          ratio A B m' (k + 1) *
            ((1 + 1 / 4 * (1 - p) + 1 / 4 * (8 * q)) * (ζ' 1 * ζ (k + 1 + 1))) := by
        have h6 : C * (1 + tiny * (20 * (p + q))) ≤ 1 + 1 / 4 * (1 - p) + 1 / 4 * (8 * q) := by
          have h7 : C * (tiny * (20 * (p + q))) ≤ 2 * (1 / 10 ^ 30 * (20 * (p + q))) := by gcongr
          rw [mul_add, mul_one]
          linarith
        calc _ = ζ 1 * (ratio A B m' (k + 1) * ζ' (k + 1 + 1)) := by ring
          _ ≤ C * (ζ' 1 * (ratio A B m (k + 1) * ζ (k + 1 + 1))) := ih
          _ ≤ C * (ζ' 1 * (((1 + tiny * (20 * (p + q))) * ratio A B m' (k + 1)) *
              ζ (k + 1 + 1))) := by gcongr
          _ = ratio A B m' (k + 1) * ((C * (1 + tiny * (20 * (p + q)))) *
              (ζ' 1 * ζ (k + 1 + 1))) := by ring
          _ ≤ _ := by gcongr
      exact le_of_mul_le_mul_left h5 hr'
  refine (main N le_rfl).trans ?_
  have h1 : 0 ≤ ζ' 1 * ζ (N + 1) :=
    mul_nonneg (hnn' 1 (by omega)).2 hpos
  have h2 : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ N := by positivity
  rw [Nat.sub_self, pow_zero]
  gcongr
  linarith

/-- Bounded distortion. Let `A`, `B` satisfy `IsCoeff` and let `E` be a perturbation with derivative
`E'`. Let `u`, `v` be solutions of half line problems with coefficients `A`, `B`, perturbation `E`
and boundary value `x`, and `u'`, `v'` such solutions with boundary value `x'`, and suppose that the
four forcings agree at the first `N` sites. If `u (N + 1) ≤ v (N + 1)` and
`u' (N + 1) ≤ v' (N + 1)`, then `(v 1 - u 1) * (v' (N + 1) - u' (N + 1))` is at most twice
`(v' 1 - u' 1) * (v (N + 1) - u (N + 1))`. -/
theorem IsHalfSolution.distortion {A B : ℝ} (hAB : IsCoeff A B) {E E' : ℝ → ℝ}
    (hE : IsPerturbation E E') {x x' : ℝ} {β γ β' γ' u v u' v' : ℕ → ℝ}
    (hu : IsHalfSolution A B E x β u) (hv : IsHalfSolution A B E x γ v)
    (hu' : IsHalfSolution A B E x' β' u') (hv' : IsHalfSolution A B E x' γ' v') {N : ℕ}
    (h1 : ∀ n < N, β n = γ n) (h2 : ∀ n < N, β n = β' n) (h3 : ∀ n < N, β n = γ' n)
    (hpos : u (N + 1) ≤ v (N + 1)) (hpos' : u' (N + 1) ≤ v' (N + 1)) :
    (v 1 - u 1) * (v' (N + 1) - u' (N + 1)) ≤ 2 * ((v' 1 - u' 1) * (v (N + 1) - u (N + 1))) := by
  choose c hc1 hc2 hc using fun n => sub_eq hE hu hv n
  choose c' hc1' hc2' hc' using fun n => sub_eq hE hu' hv' n
  have hm : ∀ c, 19 / 2 ≤ mult + E' c := by
    intro c
    have := (abs_le.mp (hE.abs_deriv_le c)).1
    linarith [ten_le_mult, tiny_le]
  refine telescope (N := N) hAB (m := fun k => mult + E' (c k)) (m' := fun k => mult + E' (c' k))
    (ζ := fun k => v k - u k) (ζ' := fun k => v' k - u' k) (fun k => hm _) (fun k => hm _)
    (by simp [hu.zero, hv.zero]) (by simp [hu'.zero, hv'.zero]) ?_ ?_ ?_
    (sub_nonneg.mpr hpos) (sub_nonneg.mpr hpos')
  · intro k hk
    have := hc k
    rw [h1 k hk, sub_self, add_zero] at this
    exact this
  · intro k hk
    have := hc' k
    rw [← h2 k hk, ← h3 k hk, sub_self, add_zero] at this
    exact this
  · intro k hk
    have e1 : mult + E' (c k) - (mult + E' (c' k)) = E' (c k) - E' (c' k) := by ring
    rw [e1]
    refine (hE.deriv_lipschitz _ _).trans ?_
    have := tiny_pos
    gcongr
    have hj : (1 / 8 : ℝ) ^ (min (k + 1) (N - k)) ≤
        (1 / 8 : ℝ) ^ (k + 1) + (1 / 8 : ℝ) ^ (N - k) := by
      have h4 : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (k + 1) := by positivity
      have h5 : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (N - k) := by positivity
      rcases min_choice (k + 1) (N - k) with h | h <;> rw [h] <;> linarith
    have hj' : 20 * (1 / 8 : ℝ) ^ (min (k + 1) (N - k)) ≤
        20 * ((1 / 8 : ℝ) ^ (k + 1) + (1 / 8 : ℝ) ^ (N - k)) := by gcongr
    have b1 : min (k + 1) (N - k) ≤ k + 1 := min_le_left _ _
    have b2 : k + 1 + min (k + 1) (N - k) ≤ N + 1 := by
      have := min_le_right (k + 1) (N - k)
      omega
    have h4 : ∀ n < N, γ n = β' n := fun n hn => by rw [← h1 n hn, h2 n hn]
    have h5 : ∀ n < N, γ n = γ' n := fun n hn => by rw [← h1 n hn, h3 n hn]
    exact abs_sub_le_of_between (hc1 k) (hc2 k) (hc1' k) (hc2' k)
      ((abs_sub_le_decay hAB hE hu hu' h2 _ _ b1 b2).trans hj')
      ((abs_sub_le_decay hAB hE hu hv' h3 _ _ b1 b2).trans hj')
      ((abs_sub_le_decay hAB hE hv hu' h4 _ _ b1 b2).trans hj')
      ((abs_sub_le_decay hAB hE hv hv' h5 _ _ b1 b2).trans hj')

end MathlibExt.Dynamics.HenonWanderingDomain
