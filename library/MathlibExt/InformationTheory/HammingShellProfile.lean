/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBallVolume
public import MathlibExt.InformationTheory.HammingBall
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# The outer layers of a Hamming ball

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.6 and Proposition 5.7(1), pp. 135–136. Vadhan gives the normalized volume
exponent for the q-ary ball. The limiting fraction in its outer shell, the finite ratio estimates
and the treatment of arbitrary asymptotically proportional radii are proved here.
-/

open Finset Filter Real
open scoped Topology

namespace MathlibExt.InformationTheory.HammingShellProfile

/-- **Size of one layer.** For an alphabet of $q≥2$ symbols, a length-$n$ word has this many
words at Hamming distance exactly $k$: choose the changed positions and a new symbol at each.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definitions 5.2 and 5.6, pp. 133, 135, use Hamming distance and ball size. Here this
integer count is the individual layer in the volume sum. -/
@[expose] public def shell (q n k : ℕ) := n.choose k * (q - 1) ^ k

/-- **Closed integer-radius volume.** Sum the layers of a length-$n$ word through distance
$r$, inclusive, over an alphabet of size $q≥2$. The strict relative radius is treated below.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.6, p. 135, normalizes the ball volume. This finite sum uses a closed integer
cutoff rather than the source's strict relative radius. -/
@[expose] public def volume (q n r : ℕ) := ∑ k ∈ range (r + 1), shell q n k

/-- **Layer and ball counts at any center.** For a word of length $n$ over any finite
alphabet, the exact shell and closed ball have the displayed sizes, independent of its entries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definitions 5.2 and 5.6, pp. 133, 135, measure relative balls around a word. Here the two
integer counts are linked by differencing adjacent balls. -/
public theorem counts {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ} (x : Fin n → A) (r : ℕ) :
    (Hamming.ball x r).card = volume (Fintype.card A) n r ∧
    (univ.filter fun y ↦ hammingDist x y = r).card = shell (Fintype.card A) n r := by
  have hv (r) : (Hamming.ball x r).card = volume (Fintype.card A) n r := by
    simp [Hamming.card_ball, volume, shell]
  refine ⟨hv _, ?_⟩; cases r with
  | zero =>
    have hs : (univ.filter fun y ↦ hammingDist x y = 0) = {x} := by ext; simp [eq_comm]
    rw [hs]; simp [shell]
  | succ r =>
    have he : (univ.filter fun y ↦ hammingDist x y = r + 1) =
        Hamming.ball x (r + 1) \ Hamming.ball x r := by
      ext y; simp [Hamming.mem_ball]; omega
    have hs : Hamming.ball x r ⊆ Hamming.ball x (r + 1) := fun y hy ↦ Hamming.mem_ball.mpr
      (Nat.le_succ_of_le (Hamming.mem_ball.mp hy))
    rw [he, card_sdiff_of_subset hs, hv, hv]; simp [volume, sum_range_succ]

private noncomputable def step (q n r : ℕ) : ℝ := r / (((n : ℝ) + 1 - r) * ((q - 1 : ℕ) : ℝ))
private noncomputable def term (q n r j : ℕ) := ∏ i ∈ range j, step q n (r - i)

private theorem step_nonneg {q n k : ℕ} (h : k ≤ n) : 0 ≤ step q n k := by
  unfold step; have h' : (k : ℝ) ≤ n := by exact_mod_cast h
  exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))

private theorem step_mono {q n a b : ℕ} (hq : 2 ≤ q) (hab : a ≤ b) (hb : b ≤ n) :
    step q n a ≤ step q n b := by
  have h : (0 : ℝ) < ((q - 1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have ab : (a : ℝ) ≤ b := by exact_mod_cast hab
  have bn : (b : ℝ) ≤ n := by exact_mod_cast hb
  have hd : 0 < ((n : ℝ) + 1 - b) * ((q - 1 : ℕ) : ℝ) := mul_pos (by linarith) h
  unfold step; gcongr

private theorem down {q n k : ℕ} (hq : 2 ≤ q) (hk : k < n) :
    (shell q n k : ℝ) = shell q n (k + 1) * step q n (k + 1) := by
  have hn : (k : ℝ) < n := by exact_mod_cast hk
  have h : (0 : ℝ) < ((q - 1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hc := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n k)
  push_cast [Nat.cast_sub hk.le] at hc
  unfold step shell; push_cast; rw [pow_succ]
  rw [show (n : ℝ) + 1 - (k + 1) = n - k by ring, ← mul_div_assoc,
    eq_div_iff (mul_pos (sub_pos.mpr hn) h).ne']
  linear_combination -((q - 1 : ℕ):ℝ) ^ k * ((q - 1 : ℕ):ℝ) * hc

private theorem term_eq {q n r : ℕ} (hq : 2 ≤ q) (hr : r ≤ n) (j : ℕ) :
    term q n r j = if j ≤ r then (shell q n (r - j) : ℝ) / shell q n r else 0 := by
  have hp : 0 < shell q n r := Nat.mul_pos (Nat.choose_pos hr) (pow_pos (by omega) _)
  induction j with
  | zero => simp [term, hp.ne']
  | succ j ih =>
    rw [term, prod_range_succ]; change term q n r j * step q n (r - j) = _
    by_cases hj : j < r
    · have he : r - j = (r - (j + 1)) + 1 := by omega
      have hd := down hq (show r - (j + 1) < n by omega)
      rw [← he] at hd
      simp only [ih, ite_eq_left hj.le, ite_eq_left (Nat.succ_le_of_lt hj)]
      rw [hd]; ring
    · rcases eq_or_lt_of_le (le_of_not_gt hj) with rfl | hlt
      · simp [step]
      · simp [ih, Nat.not_le_of_gt hlt, show ¬ j + 1 ≤ r by omega]

private theorem sum_term {q n r : ℕ} (hq : 2 ≤ q) (hr : r ≤ n) :
    ∑' j, term q n r j = (volume q n r : ℝ) / shell q n r := by
  rw [tsum_eq_sum (s := range (r + 1)) (fun j hj ↦ by
    simp [term_eq hq hr, show ¬ j ≤ r by simpa using hj])]
  rw [sum_congr rfl (fun j hj ↦ (term_eq hq hr j).trans
    (ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj)))), ← sum_div]
  simp [volume, ← Nat.cast_sum, sum_flip]

private theorem dom {q n r : ℕ} (hq : 2 ≤ q) (hr : r ≤ n) (j : ℕ) :
    term q n r j ≤ (step q n r) ^ j := by
  have h := Finset.prod_le_prod₀ (s := range j) (f := fun i ↦ step q n (r - i))
    (fun i _ ↦ step_nonneg ((Nat.sub_le ..).trans hr)) (fun i _ ↦ step_mono hq (Nat.sub_le ..) hr)
  simpa [term] using h

/-- **Exact finite ball-to-shell ratio.** For $2≤q$ and $r≤n$, divide the closed volume by
the size of layer $r$. The contribution $j$ places inward is the product of $j$ successive
backward ratios, starting at $r$; the empty product counts the outer shell itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.2, Definition 5.6, p. 135, uses the volume. This finite ratio formula, before taking
logarithms, follows here from consecutive binomial coefficients. -/
public theorem exact_ratio {q n r : ℕ} (hq : 2 ≤ q) (hr : r ≤ n) :
    (volume q n r : ℝ) / shell q n r = ∑ j ∈ range (r + 1), ∏ i ∈ range j,
      ((r - i : ℕ) : ℝ) / (((n : ℝ) + 1 - (r - i : ℕ)) * (q - 1 : ℕ)) := by
  rw [← sum_term hq hr]; exact tsum_eq_sum fun j hj ↦ by
    rw [term_eq hq hr, ite_eq_right (by simpa using hj)]

/-- **Geometric bounds for finite shells and balls.** For $q≥2$ and $j≤r≤n$, put
$b(k)=k/((n+1-k)(q-1))$. The mass of layer $r-j$ relative to the outer layer is between
$b(r-j)^j$ and $b(r)^j$. If $b(r)<1$, the ball-to-outer-shell ratio is between one and
$1/(1-b(r))$. These are finite inequalities, not approximations to the volume exponent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.2, Definition 5.6 and Proposition 5.7(1), p. 135, normalize log-volume. The geometric bounds
here concern ratios of the counts themselves. -/
public theorem geometric {q n r j : ℕ} (hq : 2 ≤ q) (hr : r ≤ n) (hj : j ≤ r) :
    let b (k : ℕ) : ℝ := k / (((n : ℝ) + 1 - k) * ((q - 1 : ℕ) : ℝ))
    let x := (shell q n (r - j) : ℝ) / shell q n r
    let v := (volume q n r : ℝ) / shell q n r
    b (r - j) ^ j ≤ x ∧ x ≤ b r ^ j ∧ (b r < 1 → 1 ≤ v ∧ v ≤ (1 - b r)⁻¹) := by
  intro b x v
  have eqx : term q n r j = x := by simp [term_eq hq hr, hj, x]
  rw [← eqx]
  refine ⟨?_, dom hq hr j, fun hb ↦ ⟨?_, ?_⟩⟩
  · have h := Finset.prod_le_prod₀ (s := range j) (f := fun _ ↦ step q n (r - j))
      (fun _ _ ↦ step_nonneg (by omega)) (fun i hi ↦ step_mono hq
        (Nat.sub_le_sub_left (Nat.le_of_lt (mem_range.mp hi)) r) ((Nat.sub_le ..).trans hr))
    change step q n (r - j) ^ j ≤ term q n r j
    simpa only [prod_const, card_range, term] using h
  · have hp : 0 < shell q n r := Nat.mul_pos (Nat.choose_pos hr) (pow_pos (by omega) _)
    change 1 ≤ (volume q n r : ℝ) / shell q n r
    rw [le_div_iff₀ (by exact_mod_cast hp), one_mul]; exact_mod_cast
      single_le_sum (f := shell q n) (fun _ _ ↦ Nat.zero_le _) (self_mem_range_succ r)
  · have h0 : 0 ≤ b r := step_nonneg hr
    rw [← show (∑' i : ℕ, (b r) ^ i) = _ from tsum_geometric_of_lt_one h0 hb]
    change (volume q n r : ℝ) / shell q n r ≤ _
    rw [← sum_term hq hr, tsum_eq_sum (s := range (r + 1)) (fun i hi ↦ by
      simp [term_eq hq hr, show ¬ i ≤ r by simpa using hi])]
    exact (sum_le_sum fun i _ ↦ dom hq hr i).trans
      ((summable_geometric_of_lt_one h0 hb).sum_le_tsum _ fun i _ ↦ pow_nonneg h0 i)

private theorem eventually_valid {r : ℕ → ℕ} {δ : ℝ} (hδ : δ < 1)
    (h : Tendsto (fun n ↦ (r n : ℝ) / n) atTop (𝓝 δ)) : ∀ᶠ n in atTop, r n ≤ n := by
  filter_upwards [h.eventually_lt_const hδ, eventually_ge_atTop 1] with n hn hn1
  exact_mod_cast ((div_lt_one (by positivity : (0 : ℝ) < n)).mp hn).le

private theorem step_limit {q : ℕ} (hq : 2 ≤ q) {r : ℕ → ℕ} {δ : ℝ} (hp : 0 < δ) (hδ : δ < 1)
    (h : Tendsto (fun n ↦ (r n : ℝ) / n) atTop (𝓝 δ)) (i : ℕ) :
    Tendsto (fun n ↦ step q n (r n - i)) atTop (𝓝 (δ / ((1 - δ) * (q - 1)))) := by
  have htop : Tendsto r atTop atTop := (tendsto_natCast_atTop_iff (R := ℝ)).mp (by
    apply (h.pos_mul_atTop hp tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn; field_simp)
  have hu : Tendsto (fun n ↦ ((r n - i : ℕ):ℝ) / n) atTop (𝓝 δ) := by
    have hs := h.sub (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ))
    rw [sub_zero] at hs; apply hs.congr'
    filter_upwards [htop.eventually_ge_atTop i] with n hn; rw [Nat.cast_sub hn, sub_div]
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hv := (((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).sub hu).mul_const ((q : ℝ) - 1)
  simp only [add_zero] at hv
  apply (hu.div hv (mul_ne_zero (by linarith) (by linarith))).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  let k := r n - i
  have hn' : (n : ℝ) ≠ 0 := by positivity
  change ((k : ℝ) / n) / ((1 + 1 / n - k / n) * ((q : ℝ) - 1)) = step q n k
  rw [show ((1 + 1 / (n : ℝ) - (k : ℝ) / n) * ((q : ℝ) - 1)) =
      (((n : ℝ) + 1 - k) * ((q : ℝ) - 1)) / n by field_simp,
    div_div_div_cancel_right₀ hn']; simp [step, Nat.cast_sub (by omega : 1 ≤ q)]

/-- **Outer-shell fraction and limiting layer profile.** Let $q≥2$ be fixed and let natural
radii $r_n/n→δ$ with $0<δ<1-1/q$. Write $ρ=δ/((1-δ)(q-1))$. The outer shell occupies a
fraction tending to $1-ρ$ of the closed ball. More generally at every fixed inward offset $j$
the fraction tends to $(1-ρ)ρ^j$. For $j>r_n$ the missing layer is counted as zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.2, Proposition 5.7(1), p. 135, gives the logarithmic volume limit. The nonlogarithmic shell
profile for general radius sequences is proved here. -/
public theorem profile {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hp : 0 < δ) (hd : δ < 1 - 1 / q)
    (r : ℕ → ℕ) (h : Tendsto (fun n ↦ (r n : ℝ) / n) atTop (𝓝 δ)) :
    let ρ := δ / ((1 - δ) * (q - 1))
    Tendsto (fun n ↦ (shell q n (r n) : ℝ) / volume q n (r n)) atTop (𝓝 (1 - ρ)) ∧
    ∀ j, Tendsto (fun n ↦ if j ≤ r n then (shell q n (r n - j) : ℝ) / volume q n (r n) else 0)
      atTop (𝓝 ((1 - ρ) * ρ ^ j)) := by
  intro ρ
  have hq' : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < q := by linarith
  have hd1 : δ < 1 := by linarith [one_div_pos.mpr hqpos]
  have hrho : 0 < ρ := div_pos hp (mul_pos (by linarith) (by linarith))
  have hr1 : ρ < 1 := by
    apply (div_lt_one (mul_pos (sub_pos.mpr hd1) (sub_pos.mpr hq'))).mpr
    have hh := mul_lt_mul_of_pos_right hd hqpos
    rw [sub_mul, one_mul, one_div_mul_cancel hqpos.ne'] at hh; linarith
  have hterm (j) : Tendsto (fun n ↦ term q n (r n) j) atTop (𝓝 (ρ ^ j)) := by
    simpa only [term, prod_const, card_range, ρ] using
      tendsto_finsetProd (range j) (fun i _ ↦ step_limit hq hp hd1 h i)
  obtain ⟨c, hrc, hc⟩ := exists_between hr1
  have hc0 := hrho.le.trans hrc.le
  have hbound : ∀ᶠ n in atTop, ∀ j, ‖term q n (r n) j‖ ≤ c ^ j := by
    have hst : Tendsto (fun n ↦ step q n (r n)) atTop (𝓝 ρ) := by
      simpa only [Nat.sub_zero] using step_limit hq hp hd1 h 0
    filter_upwards [eventually_valid hd1 h, hst.eventually_lt_const hrc] with n hn hstep j
    have hnn : 0 ≤ term q n (r n) j := prod_nonneg fun i _ ↦ step_nonneg (by omega)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (dom hq hn j).trans (pow_le_pow_left₀ (step_nonneg hn) hstep.le _)
  have hv := tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_lt_one hc0 hc) hterm hbound
  rw [tsum_geometric_of_lt_one hrho.le hr1] at hv
  have hb : Tendsto (fun n ↦ (volume q n (r n) : ℝ) / shell q n (r n)) atTop (𝓝 (1 - ρ)⁻¹) :=
    hv.congr' ((eventually_valid hd1 h).mono (fun n hn ↦ sum_term hq hn))
  have hs := hb.inv₀ (inv_ne_zero (by linarith))
  simp only [inv_div, inv_inv] at hs
  refine ⟨hs, fun j ↦ ((hs.mul (hterm j)).congr' ?_)⟩
  filter_upwards [eventually_valid hd1 h] with n hn
  have hpos : 0 < shell q n (r n) := Nat.mul_pos (Nat.choose_pos hn) (pow_pos (by omega) _)
  rw [term_eq hq hn]; split_ifs
  · field_simp [hpos.ne']
  · simp

/-- **Base-$q$ normalized log-volume at moving radii.** For a fixed alphabet size $q≥2$,
if the integer radii satisfy $r_n/n→δ$ with $0<δ<1-1/q$, then $\log_q(V(n,r_n))/n$ tends
to $H_q(δ)$. On the right `qaryEntropy` is measured in nats, hence the division by $\ln q$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.2, Definition 5.6 and Proposition 5.7(1), p. 135, state the normalized entropy limit at
fixed relative radius. Here the merged exponential volume bounds give convergence for arbitrary
integer cutoffs approaching that relative radius. -/
public theorem entropy_limit {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hd : δ < 1 - 1 / q)
    (r : ℕ → ℕ) (h : Tendsto (fun n ↦ (r n : ℝ) / n) atTop (𝓝 δ)) :
    Tendsto (fun n ↦ logb q (volume q n (r n)) / n) atTop (𝓝 (qaryEntropy q δ / log q)) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hd1 : δ < 1 := by linarith [one_div_pos.mpr hqpos]
  have hlog : Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ ↦ log (n : ℝ) / n) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hu := (tendsto_const_div_atTop_nhds_zero_nat (log 2)).add hh
    rw [zero_add] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun n ↦ div_nonneg
        (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [← add_div, ← log_mul (by norm_num) (by positivity)]; gcongr; linarith
  have hH := (qaryEntropy_continuous (q := q)).continuousAt.tendsto.comp h
  have hl := hH.sub hlog; rw [sub_zero] at hl
  have bounds : ∀ᶠ n in atTop,
      qaryEntropy q (r n / (n : ℝ)) - log ((n : ℝ) + 1) / n ≤ log (volume q n (r n)) / n ∧
      log (volume q n (r n)) / n ≤ qaryEntropy q (r n / (n : ℝ)) := by
    filter_upwards [eventually_valid hd1 h, h.eventually_lt_const hd, eventually_ge_atTop 1]
      with n hn hcut hlen
    have hn' : (0 : ℝ) < n := by exact_mod_cast hlen
    have hHn := HammingBallVolume.choose_mul_pow_ge hq hlen hn
    have he : (r n : ℝ) / n * n = r n := div_mul_cancel₀ _ hn'.ne'
    have hupper := HammingBallVolume.sum_choose_mul_pow_le_exp hq (by positivity) hcut.le he.ge
    have hlayer : shell q n (r n) ≤ volume q n (r n) := single_le_sum (f := shell q n)
      (fun _ _ ↦ Nat.zero_le _) (self_mem_range_succ _)
    have hlb : exp (n * qaryEntropy q (r n / (n : ℝ))) / (n + 1) ≤ (volume q n (r n) : ℝ) := by
      refine hHn.trans ?_
      have hh : (shell q n (r n) : ℝ) ≤ volume q n (r n) := by exact_mod_cast hlayer
      simpa [shell, Nat.cast_sub (by omega : 1 ≤ q)] using hh
    have hl' := log_le_log (by positivity) hlb
    rw [log_div (by positivity) (by positivity), log_exp] at hl'
    have hu := log_le_log ((div_pos (exp_pos _) (by positivity)).trans_le hlb) hupper
    rw [log_exp] at hu
    constructor
    · rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']; linarith
    · rw [div_le_iff₀ hn']; linarith
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hH (bounds.mono fun _ ↦ And.left)
    (bounds.mono fun _ ↦ And.right)
  exact (ht.div_const (log q)).congr (fun n ↦ by simp only [logb]; ring)

/-- **The floor and strict cutoffs give the same limits.** Fix $q≥2$ and an interior
relative radius $0<δ<1-1/q$. Let $r_n$ be either the strict cutoff $\lceil δn\rceil-1$ or
the closed cutoff $\lfloor δn\rfloor$. For $n>0$, a natural number $i$ satisfies $i≤r_n$
exactly when $i<δn$ for the strict cutoff, and exactly when $i≤δn$ for the closed one. For
both cutoffs, the ratio of `shell q n r_n` to `volume q n r_n` tends to $1-δ/((1-δ)(q-1))$,
and the base-$q$ logarithm of `volume q n r_n`, divided by $n$, tends to $H_q(δ)$, that is,
`qaryEntropy q δ` divided by $\ln q$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definitions 5.2 and 5.6, pp. 133, 135, use an open relative ball. Here the exact cutoff
predicates and their agreement in these limits are proved. -/
public theorem rounded {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hp : 0 < δ) (hd : δ < 1 - 1 / q)
    (strict : Bool) :
    let r (n : ℕ) := if strict then ⌈δ * n⌉₊ - 1 else ⌊δ * n⌋₊
    (∀ n > 0, ∀ i : ℕ, i ≤ r n ↔ if strict then (i : ℝ) < δ * n else (i : ℝ) ≤ δ * n) ∧
    Tendsto (fun n ↦ (shell q n (r n) : ℝ) / volume q n (r n)) atTop
      (𝓝 (1 - δ / ((1 - δ) * (q - 1)))) ∧
    Tendsto (fun n ↦ logb q (volume q n (r n)) / n) atTop (𝓝 (qaryEntropy q δ / log q)) := by
  intro r
  have hr (n : ℕ) (hn : 0 < n) : 0 < δ * n := by positivity
  refine ⟨fun n hn i ↦ ?_, ?_⟩
  · cases strict <;> simp only [r, Bool.false_eq_true, ite_false, ite_true]
    · exact Nat.le_floor_iff (hr n hn).le
    · rw [← Nat.lt_ceil]; have := Nat.ceil_pos.mpr (hr n hn); omega
  · have ht : Tendsto (fun n ↦ (r n : ℝ) / n) atTop (𝓝 δ) := by
      have hl := (tendsto_const_nhds (x := δ)).sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      rw [sub_zero] at hl
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds <;>
        filter_upwards [eventually_ge_atTop 1] with n hn
      · rw [le_div_iff₀ (by positivity : (0 : ℝ) < n), sub_mul, div_mul_cancel₀ _ (by positivity)]
        cases strict <;> simp only [r, Bool.false_eq_true, ite_false, ite_true]
        · linarith [Nat.lt_floor_add_one (δ * n)]
        · rw [Nat.cast_sub (Nat.ceil_pos.mpr (hr n hn) : 1 ≤ _)]
          push_cast; linarith [Nat.le_ceil (δ * n)]
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
        cases strict <;> simp only [r, Bool.false_eq_true, ite_false, ite_true]
        · exact Nat.floor_le (hr n hn).le
        · rw [Nat.cast_sub (Nat.ceil_pos.mpr (hr n hn) : 1 ≤ _)]
          push_cast; linarith [Nat.ceil_lt_add_one (hr n hn).le]
    exact ⟨(profile hq hp hd r ht).1, entropy_limit hq hd r ht⟩

end MathlibExt.InformationTheory.HammingShellProfile
