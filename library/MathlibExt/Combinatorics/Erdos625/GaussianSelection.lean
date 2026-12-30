/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace DiscreteGaussian

open Real Finset

private noncomputable abbrev b (j : ℕ) : ℝ := (101/20) / 2^j
private noncomputable def H : ℕ → ℝ
  | 0 => 50 | 1 => 1184/125 | 2 => 671/200 | 3 => 373/200 | 4 => 137/100
  | 5 => 1171/1000 | 6 => 1083/1000 | 7 => 1041/1000 | 8 => 1021/1000 | 9 => 51 / 50
  | _ + 10 => 2

private noncomputable def M : ℕ → ℝ
  | 0 => 0 | 1 => 92/125 | 2 => 1303/1000 | 3 => 1921/1000 | 4 => 329/125
  | 5 => 3429/1000 | 6 => 537/125 | 7 => 1303/250 | 8 => 3081 / 500 | 9 => 7199/1000
  | n + 10 => 2 * ((n : ℝ) + 11)

private theorem cert (j : ℕ) : 0 ≤ H j ∧ 0 ≤ M j ∧ 1 + b j * H (j+1) ≤ H j ∧
    (j+1 : ℕ) - (291/100 : ℝ) + b (j+1) * M (j+1) ≤ M j := by
  by_cases hj : j < 10
  · interval_cases j <;> norm_num [H, M, b]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hj)
    rw [Nat.add_comm 10 k]
    have he : k + 10 + 1 = (k + 1) + 10 := by omega
    have low : (2 : ℝ)^10 ≤ 2^(k+10) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h₁ : b (k+10) ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by norm_num at low; linarith)
    have h₂ : b (k+10+1) ≤ 1/4 := by
      unfold b; rw [pow_succ]; apply (div_le_iff₀ (by positivity)).mpr
      norm_num at low; linarith
    rw [he] at h₂ ⊢; simp only [H, M, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    refine ⟨by norm_num, by positivity, by linarith, ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2 * ((k : ℝ)+1+11) by positivity),
      Nat.cast_nonneg (α := ℝ) k]

private theorem telescoping {p V F : ℕ → ℝ} (N : ℕ) (hN : 0 ≤ F N * p N)
    (h : ∀ i < N, V i * p i + F (i + 1) * p (i + 1) ≤ F i * p i) :
    (∑ i ∈ range N, V i * p i) ≤ F 0 * p 0 := by
  have hh := sum_le_sum (s := range N) (fun i hi => (le_sub_iff_add_le).mpr (h i (mem_range.mp hi)))
  have he : ∑ i ∈ range N, (F i * p i - F (i + 1) * p (i + 1)) = F 0*p 0 - F N*p N := by
    have ht := sum_range_sub (fun i => F i * p i) N
    simp only [Finset.sum_sub_distrib] at ht ⊢
    linarith only [ht]
  rw [he] at hh; linarith

private theorem first_mass (p : ℕ → ℝ) (N : ℕ) (h0 : ∀ i, 0 ≤ p i)
    (hr : ∀ i, p (i + 1) ≤ b i * p i) : ∑ i ∈ range N, p i ≤ 50 * p 0 := by
  have h := telescoping (p := p) (V := fun _ => 1) (F := H) N (mul_nonneg (cert N).1 (h0 N))
    (fun i _ => by nlinarith only [mul_le_mul_of_nonneg_left (hr i) (cert (i + 1)).1,
      mul_le_mul_of_nonneg_right (cert i).2.2.1 (h0 i)])
  simpa only [one_mul, H] using h

private theorem excess_one (p : ℕ → ℝ) (N : ℕ) (h0 : ∀ i, 0 ≤ p i)
    (hr : ∀ i, p (i + 1) ≤ b i * p i) :
    (∑ i ∈ range N, ((i+1 : ℕ) : ℝ) * p (i + 1)) ≤ (291/100) * ∑ i ∈ range N, p (i + 1) := by
  have h := telescoping (p := fun i => p (i + 1)) (V := fun i => ((i+1 : ℕ) : ℝ) - 291/100)
    (F := M) N (mul_nonneg (cert N).2.1 (h0 _)) (fun i _ => by
      nlinarith only [mul_le_mul_of_nonneg_left (hr (i + 1)) (cert (i + 1)).2.1,
        mul_le_mul_of_nonneg_right (cert i).2.2.2 (h0 (i + 1))])
  simp only [M, zero_mul, sub_mul, sum_sub_distrib, ← mul_sum, sub_nonpos] at h
  exact h

private noncomputable abbrev γ : ℝ := 347/1000
private theorem head_log {h : ℝ} (hh : 1 / 50 ≤ h) (hu : h < 1) :
    γ * (291 / 100) * h ≤ -log (1 - h) := by
  have h0 : 0 ≤ h := by linarith
  have ht := hasSum_pow_div_log_of_abs_lt_one (show |h| < 1 by rwa [abs_of_nonneg h0])
  have h2 := ht.summable.sum_le_tsum (range 2) (fun i _ =>
    div_nonneg (pow_nonneg h0 _) (by positivity))
  rw [ht.tsum_eq] at h2
  simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, zero_add, div_one,
    zero_add, pow_one] at h2
  dsimp only [γ]; nlinarith only [h2, mul_le_mul_of_nonneg_right hh h0]

private theorem split_entropy {h s x α m : ℝ} (hh : 0 < h) (hs : 0 < s) (hadd : h + s = 1)
    (hx : 0 ≤ x) (hα : 0 ≤ α) (hα' : α ≤ h) (hm : 0 ≤ m) (hx' : x ≤ 1)
    (hl : γ * h * m ≤ -log s) :
    s * negMulLog x + γ * s * (h * x - α) * m ≤ negMulLog (s * x + α) := by
  let C := negMulLog
  have hγ : 0 ≤ γ := by norm_num [γ]
  have hleft : s * C x + γ*s*(h*x-0)*m ≤ C (s*x) := by
    rw [show C (s*x) = _ from negMulLog_mul s x]
    dsimp only [C, negMulLog]; nlinarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hs.le hx)]
  have hright : s*C x + γ*s*(h*x-h)*m ≤ C (s*x+h) := by
    have hcon := concaveOn_negMulLog.2 (show x ∈ Set.Ici (0 : ℝ) from hx)
      (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) hs.le hh.le (by linarith : s+h=1)
    simp only [smul_eq_mul, negMulLog_one, mul_zero, add_zero, mul_one] at hcon
    have hneg := sub_nonpos.mpr (mul_le_of_le_one_right hh.le hx')
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγ hs.le) hneg) hm)).trans hcon
  let t := α/h
  have htp : 0 ≤ t := div_nonneg hα hh.le
  have htu : t ≤ 1 := (div_le_one hh).mpr hα'
  have ht : t*h=α := div_mul_cancel₀ _ hh.ne'
  have hcon := concaveOn_negMulLog.2 (show s*x ∈ Set.Ici (0 : ℝ) from mul_nonneg hs.le hx)
    (show s*x+h ∈ Set.Ici (0 : ℝ) from add_nonneg (mul_nonneg hs.le hx) hh.le)
    (sub_nonneg.mpr htu) htp (by ring : 1-t+t=1)
  simp only [smul_eq_mul] at hcon
  rw [show (1-t)*(s*x)+t*(s*x+h) = s*x+α by linear_combination ht] at hcon
  apply le_trans _ hcon
  have hmix := add_le_add (mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr htu))
    (mul_le_mul_of_nonneg_left hright htp)
  calc
    _ = (1-t)*(s*C x+γ*s*(h*x-0)*m) + t*(s*C x+γ*s*(h*x-h)*m) := by
      linear_combination γ*s*m*ht
    _ ≤ _ := hmix

/-- **Selection from finite rapidly decreasing size weights.** Let $p_i\ge0$, with total one
on $0\le i<N$, and $p_{i+1}\le (101/20)2^{-i}p_i$ for every $i\ge0$. For any selection of
weights $0\le y_i\le p_i$ on that interval, put $z=\sum_i y_i$ and $m=\sum_i i p_i$.
Then $(347/1000)(\sum_i i y_i-zm)\le-z\log z$, with the right side zero at $z=0$. This
bound applies to fractional selections, not just entire consecutive bins.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The inequality or limit above is derived here as an auxiliary estimate. -/
public theorem selection_entropy_bound (N : ℕ) (p y : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, p (i + 1) ≤ (101 / 20 : ℝ) / 2 ^ i * p i) (hN : ∑ i ∈ range N, p i = 1)
    (hy : ∀ i < N, 0 ≤ y i ∧ y i ≤ p i) :
    let z := ∑ i ∈ range N, y i
    (347/1000 : ℝ) * ((∑ i ∈ range N, i * y i) - z * ∑ i ∈ range N, i * p i) ≤ negMulLog z := by
  induction N generalizing p y with
  | zero => simp at hN
  | succ N ih =>
    let h := p 0
    let s := ∑ i ∈ range N, p (i + 1)
    let α := y 0
    have hadd : h+s=1 := by simpa only [sum_range_succ', add_comm, s, h] using hN
    have hs0 : 0 ≤ s := sum_nonneg fun i _ => hp _
    have hhead : 1 / 50 ≤ h := by
      have hh := first_mass p (N+1) hp hr; rw [hN] at hh; dsimp [h]; linarith only [hh]
    have ha := hy 0 (Nat.zero_lt_succ N)
    have hys := sum_le_sum (s := range N) (fun i hi => (hy (i + 1) (by
      have hh := mem_range.mp hi; omega)).2)
    have hmass : (∑ i ∈ range (N+1), y i) = (∑ i ∈ range N, y (i + 1)) + α := sum_range_succ' ..
    have hmom (f : ℕ → ℝ) : (∑ i ∈ range (N+1), (i : ℝ)*f i) =
        ∑ i ∈ range N, ((i+1 : ℕ) : ℝ) * f (i + 1) := by rw [sum_range_succ']; simp
    by_cases hs : s = 0
    · have hz (i) (hi : i ∈ range N) : p (i + 1) = 0 :=
        le_antisymm (hs ▸ single_le_sum (fun j _ => hp (j+1)) hi) (hp _)
      have hz' (i) (hi : i ∈ range N) : y (i + 1) = 0 := by
        have h := hy (i + 1) (by have hh := mem_range.mp hi; omega)
        rw [hz i hi] at h; exact le_antisymm h.2 h.1
      dsimp only; rw [hmom, hmom, hmass]
      have zY : (∑ i ∈ range N, ((i+1 : ℕ) : ℝ) * y (i + 1)) = 0 :=
        sum_eq_zero (fun i hi => by rw [hz' i hi, mul_zero])
      have zP : (∑ i ∈ range N, ((i+1 : ℕ) : ℝ) * p (i + 1)) = 0 :=
        sum_eq_zero (fun i hi => by rw [hz i hi, mul_zero])
      simp only [sum_eq_zero (fun i hi => hz' i hi), zero_add, zY, zP, mul_zero, sub_self]
      exact negMulLog_nonneg ha.1 (ha.2.trans (by dsimp [h] at hadd; linarith))
    have hs' := lt_of_le_of_ne hs0 (Ne.symm hs)
    let P (i : ℕ) := p (i + 1)/s
    let Y (i : ℕ) := y (i + 1)/s
    have hpn : (∑ i ∈ range N, P i) = 1 := by dsimp [P]; rw [← sum_div]; exact div_self hs
    have hratio (i : ℕ) : P (i + 1) ≤ (101/20 : ℝ)/2^i * P i := by
      dsimp only [P]; rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hs'.le
      apply (hr (i + 1)).trans
      apply mul_le_mul_of_nonneg_right _ (hp _)
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
    have hY (i) (hi : i < N) : 0 ≤ Y i ∧ Y i ≤ P i :=
      ⟨div_nonneg (hy _ (Nat.succ_lt_succ hi)).1 hs'.le,
        div_le_div_of_nonneg_right (hy _ (Nat.succ_lt_succ hi)).2 hs'.le⟩
    let x := ∑ i ∈ range N, Y i
    let m := ∑ i ∈ range N, ((i : ℝ)+1)*P i
    have hmean : m*s ≤ 291/100*s := by
      have h := excess_one p N hp hr
      dsimp only [m, P]; rw [sum_mul]
      simpa only [mul_assoc, div_mul_cancel₀ _ hs, Nat.cast_add, Nat.cast_one] using h
    have hx0 : 0 ≤ x := sum_nonneg fun i hi => (hY i (mem_range.mp hi)).1
    have hx1 : x ≤ 1 := (sum_le_sum (fun i hi => (hY i (mem_range.mp hi)).2)).trans_eq hpn
    have hlog := head_log hhead (by linarith : h<1)
    rw [show 1-h=s by linarith] at hlog
    have hγh : γ*h*m ≤ -log s := (mul_le_mul_of_nonneg_left
      ((le_of_mul_le_mul_right hmean hs') : m ≤ 291/100)
      (by dsimp [γ]; positivity [hp 0] : 0 ≤ γ*h)).trans
      (by linarith only [hlog] : γ*h*(291/100) ≤ -log s)
    have hp' (i) : 0 ≤ P i := div_nonneg (hp _) hs'.le
    have hsplit := split_entropy (show 0 < h by linarith) hs' hadd hx0 ha.1 ha.2
      (sum_nonneg fun i _ => mul_nonneg (by positivity) (hp' i) : 0 ≤ m) hx1 hγh
    have Hind := ih P Y hp' hratio hpn hY
    let I := ∑ i ∈ range N, (i : ℝ)*Y i
    let J := ∑ i ∈ range N, (i : ℝ)*P i
    have eqm : m = J+1 := by dsimp only [m,J]; simp_rw [add_mul, one_mul]; rw [sum_add_distrib,hpn]
    have tidy (f : ℕ → ℝ) : (∑ i ∈ range N, ((i+1 : ℕ) : ℝ)*f (i + 1)) =
        s * ((∑ i ∈ range N, (i : ℝ)*(f (i + 1)/s)) + ∑ i ∈ range N, f (i + 1)/s) := by
      rw [← sum_add_distrib, mul_sum]; apply sum_congr rfl; intro i hi; push_cast; field_simp
    have eqy : (∑ i ∈ range (N+1), y i) = s*x+α := by
      rw [hmass]; dsimp only [x,Y]; rw [← sum_div, mul_div_cancel₀ _ hs]
    dsimp only; rw [eqy, hmom, hmom, tidy y, tidy p]
    change γ * (s*(I+x) - (s*x+α)*(s*(J+∑ i ∈ range N, P i))) ≤ negMulLog (s*x+α)
    rw [hpn]
    apply le_trans _ hsplit
    change γ * (I - x*J) ≤ negMulLog x at Hind
    change _ ≤ s * negMulLog x + γ * s * (h*x-α) * m
    rw [eqm]
    have hc := congrArg (fun u => u * (γ*s*x*(J+1))) hadd
    nlinarith only [hc, mul_le_mul_of_nonneg_left Hind hs'.le]

end DiscreteGaussian
