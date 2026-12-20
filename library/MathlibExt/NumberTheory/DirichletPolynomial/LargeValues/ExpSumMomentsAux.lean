/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Tools for the moments of exponential sums of separated sets

This file collects the elementary inputs of the second and fourth moment bounds for the
exponential sum $R_W(v) = \sum_{t \in W} |v|^{it}$ of a finite set $W$ of reals
([Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemmas 8.2 and 8.3)][guth2024largevalues]):

* the expansion $\int_{1/c}^{c} |\sum_a v^{i \lambda_a}|^2 \, dv \le
  \sum_{a, b} |\int_{1/c}^{c} v^{i(\lambda_a - \lambda_b)} \, dv|$ and the bounds
  $|\int_{1/c}^{c} v^{i\mu} \, dv| \le c$ and $|\mu| \, |\int_{1/c}^{c} v^{i\mu} \, dv| \le 2c$;
* packing for $\delta$-separated sets and the harmonic bound
  $\sum_{t' \in W,\, t' \ne t} |t - t'|^{-1} \le 2 (1 + \log |W|) / \delta$;
* the count of quadruples $(t_1, t_2, t_3, t_4) \in W^4$ with $t_1 + t_2 - t_3 - t_4$ within
  distance $1$ of a given real $s$, which is at most $6 E(W)$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory

/-! ### Expansion of squared moduli -/

-- For positive `x`, the conjugate of `x ^ (iμ)` is `x ^ (-iμ)`.
private theorem conj_ofReal_cpow_I_mul {x : ℝ} (hx : 0 < x) (μ : ℝ) :
    (starRingEnd ℂ) ((x : ℂ) ^ (I * μ)) = (x : ℂ) ^ (I * (-μ : ℝ)) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [cpow_def_of_ne_zero hx', cpow_def_of_ne_zero hx', ← exp_conj, ← ofReal_log hx.le]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I, ofReal_neg]
  ring

/-- **Expansion of a squared modulus.** For a finite family of reals $\lambda_a$ and $x > 0$,
$|\sum_a x^{i \lambda_a}|^2 = \operatorname{Re} \sum_{a, b} x^{i(\lambda_a - \lambda_b)}$. -/
public theorem norm_sq_sum_cpow_eq {α : Type*} (S : Finset α) (f : α → ℝ) {x : ℝ}
    (hx : 0 < x) :
    ‖∑ a ∈ S, (x : ℂ) ^ (I * f a)‖ ^ 2 =
      (∑ a ∈ S, ∑ b ∈ S, (x : ℂ) ^ (I * (f a - f b : ℝ))).re := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [← normSq_eq_norm_sq, ← ofReal_re (normSq _), ← mul_conj, map_sum, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [conj_ofReal_cpow_I_mul hx, ← cpow_add _ _ hx']
  congr 1
  push_cast
  ring

-- Interval integrability of `v ↦ v ^ (iμ)`.
private theorem intervalIntegrable_cpow_I_mul (μ a b : ℝ) :
    IntervalIntegrable (fun v : ℝ => (v : ℂ) ^ (I * μ)) volume a b :=
  intervalIntegral.intervalIntegrable_cpow (Or.inl (by simp))

-- `0 < c⁻¹ ≤ c` for `c ≥ 1`.
private theorem inv_le_self_of_one_le {c : ℝ} (hc : 1 ≤ c) : c⁻¹ ≤ c :=
  (inv_le_one_of_one_le₀ hc).trans hc

/-- **Trivial bound for the kernel.** For $c \ge 1$ and real $\mu$,
$|\int_{1/c}^{c} v^{i\mu} \, dv| \le c$. -/
public theorem norm_integral_cpow_le (c μ : ℝ) (hc : 1 ≤ c) :
    ‖∫ v in c⁻¹..c, (v : ℂ) ^ (I * μ)‖ ≤ c := by
  have hc0 : 0 < c := by linarith
  have hci := inv_le_self_of_one_le hc
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun v hv => ?_).trans ?_
  · rw [Set.uIoc_of_le hci] at hv
    have hv0 : 0 < v := (inv_pos.2 hc0).trans hv.1
    rw [norm_cpow_eq_rpow_re_of_pos hv0]
    simp
  · rw [one_mul, abs_of_nonneg (by linarith)]
    linarith [inv_pos.2 hc0]

/-- **Decay of the kernel.** For $c \ge 1$ and real $\mu$,
$|\mu| \, |\int_{1/c}^{c} v^{i\mu} \, dv| \le 2c$. -/
public theorem abs_mul_norm_integral_cpow_le (c μ : ℝ) (hc : 1 ≤ c) :
    |μ| * ‖∫ v in c⁻¹..c, (v : ℂ) ^ (I * μ)‖ ≤ 2 * c := by
  have hc0 : 0 < c := by linarith
  have hci0 : 0 < c⁻¹ := inv_pos.2 hc0
  rw [integral_cpow (Or.inl (by simp)), norm_div]
  have hre : (I * μ + 1).re = 1 := by simp
  have hden : |μ| ≤ ‖I * μ + 1‖ := by
    have := abs_im_le_norm (I * μ + 1)
    simpa using this
  have hden1 : 1 ≤ ‖I * μ + 1‖ := by
    have := abs_re_le_norm (I * μ + 1)
    rw [hre, abs_one] at this
    exact this
  have hnum : ‖(c : ℂ) ^ (I * μ + 1) - ((c⁻¹ : ℝ) : ℂ) ^ (I * μ + 1)‖ ≤ 2 * c := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_cpow_eq_rpow_re_of_pos hc0, norm_cpow_eq_rpow_re_of_pos hci0, hre,
      Real.rpow_one, Real.rpow_one]
    linarith [inv_le_self_of_one_le hc]
  have hD : 0 < ‖I * μ + 1‖ := by linarith
  calc |μ| * (‖(c : ℂ) ^ (I * μ + 1) - ((c⁻¹ : ℝ) : ℂ) ^ (I * μ + 1)‖ / ‖I * μ + 1‖)
      = (|μ| / ‖I * μ + 1‖) *
          ‖(c : ℂ) ^ (I * μ + 1) - ((c⁻¹ : ℝ) : ℂ) ^ (I * μ + 1)‖ := by ring
    _ ≤ 1 * (2 * c) := by
        refine mul_le_mul ((div_le_one hD).2 hden) hnum (norm_nonneg _) zero_le_one
    _ = 2 * c := one_mul _

/-- **Second moment by the kernel.** For a finite family of reals $\lambda_a$ and $c \ge 1$,
$$\int_{1/c}^{c} \Bigl|\sum_a |v|^{i\lambda_a}\Bigr|^2 dv
\le \sum_{a, b} \Bigl|\int_{1/c}^{c} v^{i(\lambda_a - \lambda_b)} \, dv\Bigr|.$$ -/
public theorem integral_norm_sq_sum_cpow_le {α : Type*} (S : Finset α) (f : α → ℝ) {c : ℝ}
    (hc : 1 ≤ c) :
    ∫ v in c⁻¹..c, ‖∑ a ∈ S, ((|v| : ℝ) : ℂ) ^ (I * f a)‖ ^ 2 ≤
      ∑ a ∈ S, ∑ b ∈ S, ‖∫ v in c⁻¹..c, (v : ℂ) ^ (I * (f a - f b : ℝ))‖ := by
  have hc0 : 0 < c := by linarith
  have hci := inv_le_self_of_one_le hc
  have hpos : ∀ v ∈ Set.uIcc c⁻¹ c, 0 < v := fun v hv => by
    rw [Set.uIcc_of_le hci] at hv
    exact (inv_pos.2 hc0).trans_le hv.1
  have hint : ∀ a ∈ S, ∀ b ∈ S, IntervalIntegrable
      (fun v : ℝ => ((v : ℂ) ^ (I * (f a - f b : ℝ))).re) volume c⁻¹ c := fun a _ b _ =>
    ⟨(intervalIntegrable_cpow_I_mul _ _ _).1.re, (intervalIntegrable_cpow_I_mul _ _ _).2.re⟩
  calc ∫ v in c⁻¹..c, ‖∑ a ∈ S, ((|v| : ℝ) : ℂ) ^ (I * f a)‖ ^ 2
      = ∫ v in c⁻¹..c, ∑ a ∈ S, ∑ b ∈ S, ((v : ℂ) ^ (I * (f a - f b : ℝ))).re := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [abs_of_pos (hpos v hv), norm_sq_sum_cpow_eq S f (hpos v hv), re_sum]
        exact Finset.sum_congr rfl fun a _ => re_sum _ _
    _ = ∑ a ∈ S, ∑ b ∈ S, ∫ v in c⁻¹..c, ((v : ℂ) ^ (I * (f a - f b : ℝ))).re := by
        rw [intervalIntegral.integral_finsetSum fun a ha => by
          have := IntervalIntegrable.sum S fun b hb => hint a ha b hb
          convert this using 1
          ext v
          simp [Finset.sum_apply]]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [intervalIntegral.integral_finsetSum fun b hb => hint a ha b hb]
    _ = ∑ a ∈ S, ∑ b ∈ S, (∫ v in c⁻¹..c, (v : ℂ) ^ (I * (f a - f b : ℝ))).re := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact reCLM.intervalIntegral_comp_comm (intervalIntegrable_cpow_I_mul _ _ _)
    _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => re_le_norm _

/-! ### Packing and harmonic sums -/

-- The pairwise separation of a subset.
private theorem Separated.mono {W W' : Finset ℝ} {δ : ℝ} (h : Separated W δ) (hW : W' ⊆ W) :
    Separated W' δ := fun s hs t ht hst => h s (hW hs) t (hW ht) hst

-- One-sided harmonic bound: if all points of a `δ`-separated set lie in `[t + δ, ∞)`, then
-- `∑ (x - t)⁻¹ ≤ H_{|S|} / δ`.
private theorem sum_inv_sub_le_harmonic {δ t : ℝ} (hδ : 0 < δ) (S : Finset ℝ)
    (hS : ∀ x ∈ S, t + δ ≤ x) (hsep : Separated S δ) :
    ∑ x ∈ S, (x - t)⁻¹ ≤ (harmonic S.card : ℝ) / δ := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hsub : s ⊆ insert a s := Finset.subset_insert a s
    have ih' := ih (fun x hx => hS x (hsub hx)) (hsep.mono hsub)
    have hta : t + δ ≤ a := hS a (Finset.mem_insert_self a s)
    -- all points of `insert a s` lie in `[t + δ, a]`
    have hcard := card_le_of_separated hδ hta
      (fun x hx => ⟨hS x hx, by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact le_rfl
        · exact (hlt x hx).le⟩) hsep
    rw [Finset.card_insert_of_notMem has] at hcard
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has, harmonic_succ]
    push_cast
    have hn : (0 : ℝ) < s.card + 1 := by positivity
    have hat : 0 < a - t := by linarith
    have key : (a - t)⁻¹ ≤ ((s.card : ℝ) + 1)⁻¹ / δ := by
      have : ((s.card : ℝ) + 1) ≤ (a - (t + δ)) / δ + 1 := by exact_mod_cast hcard
      rw [show (a - (t + δ)) / δ + 1 = (a - t) / δ by field_simp; ring, le_div_iff₀ hδ] at this
      rw [div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ (by positivity) this
    rw [add_div]
    linarith

-- `H_n ≤ 1 + log m` for `n ≤ m`.
private theorem harmonic_le_one_add_log_of_le {n m : ℕ} (h : n ≤ m) :
    (harmonic n : ℝ) ≤ 1 + Real.log m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [harmonic_zero, Rat.cast_zero]
    linarith [Real.log_natCast_nonneg m]
  · refine (harmonic_le_one_add_log n).trans ?_
    gcongr

/-- **Harmonic sums over separated sets.** If $W$ is a finite $\delta$-separated set of reals
with $\delta > 0$ and $t \in W$, then
$\sum_{t' \in W,\, t' \ne t} |t' - t|^{-1} \le 2 (1 + \log |W|)/\delta$. -/
public theorem sum_inv_abs_sub_le {W : Finset ℝ} {δ t : ℝ} (hδ : 0 < δ) (hW : Separated W δ)
    (ht : t ∈ W) :
    ∑ x ∈ W.erase t, |x - t|⁻¹ ≤ 2 * (1 + Real.log W.card) / δ := by
  set A := (W.erase t).filter (fun x => t < x) with hA
  set B := (W.erase t).filter (fun x => ¬ t < x) with hB
  have hAW : A ⊆ W := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hBW : B ⊆ W := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hsplit : ∑ x ∈ W.erase t, |x - t|⁻¹ = ∑ x ∈ A, (x - t)⁻¹ + ∑ x ∈ B, (t - x)⁻¹ := by
    rw [← Finset.sum_filter_add_sum_filter_not (W.erase t) (fun x => t < x)]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [abs_of_pos (by have := (Finset.mem_filter.1 hx).2; linarith)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [abs_sub_comm, abs_of_nonneg (by have := (Finset.mem_filter.1 hx).2; linarith)]
  -- separation from `t`
  have hfar : ∀ x ∈ W.erase t, δ ≤ |x - t| := fun x hx =>
    hW x (Finset.mem_of_mem_erase hx) t ht (Finset.ne_of_mem_erase hx)
  have hA' : ∑ x ∈ A, (x - t)⁻¹ ≤ (harmonic A.card : ℝ) / δ := by
    refine sum_inv_sub_le_harmonic hδ A (fun x hx => ?_) (hW.mono hAW)
    have hx' := Finset.mem_filter.1 hx
    have := hfar x hx'.1
    rw [abs_of_pos (by linarith [hx'.2])] at this
    linarith
  -- reflect the lower part
  have hinj : Function.Injective (fun x : ℝ => -x) := neg_injective
  have hB' : ∑ x ∈ B, (t - x)⁻¹ ≤ (harmonic B.card : ℝ) / δ := by
    have h := sum_inv_sub_le_harmonic hδ (B.image fun x => -x) (t := -t) (fun y hy => ?_) ?_
    · rw [Finset.sum_image fun x _ y _ hxy => hinj hxy,
        Finset.card_image_of_injective _ hinj] at h
      refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) h
      ring_nf
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hx' := Finset.mem_filter.1 hx
      have := hfar x hx'.1
      rw [abs_sub_comm, abs_of_nonneg (by linarith [not_lt.1 hx'.2])] at this
      linarith
    · intro y hy y' hy' hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
      have := hW x (hBW hx) x' (hBW hx') (fun h => hne (by rw [h]))
      rwa [show -x - -x' = -(x - x') by ring, abs_neg]
  rw [hsplit]
  have h1 := harmonic_le_one_add_log_of_le (Finset.card_le_card hAW)
  have h2 := harmonic_le_one_add_log_of_le (Finset.card_le_card hBW)
  calc ∑ x ∈ A, (x - t)⁻¹ + ∑ x ∈ B, (t - x)⁻¹
      ≤ (harmonic A.card : ℝ) / δ + (harmonic B.card : ℝ) / δ := add_le_add hA' hB'
    _ ≤ (1 + Real.log W.card) / δ + (1 + Real.log W.card) / δ := by gcongr
    _ = 2 * (1 + Real.log W.card) / δ := by ring

/-! ### Shifted energy -/

-- Autocorrelation of fibre counts: `#{(p, p') : j p = j p' + m} ≤ #{(p, p') : j p = j p'}`.
private theorem card_filter_shift_le {β : Type*} (P : Finset β) (j : β → ℤ) (m : ℤ) :
    ((P ×ˢ P).filter fun q => j q.1 = j q.2 + m).card ≤
      ((P ×ˢ P).filter fun q => j q.1 = j q.2).card := by
  classical
  set a : ℤ → ℕ := fun k => (P.filter fun p => j p = k).card with ha
  have hcount : ∀ g : ℤ → ℤ, ((P ×ˢ P).filter fun q => j q.1 = g (j q.2)).card =
      ∑ p' ∈ P, a (g (j p')) := by
    intro g
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun p' _ => ?_
    simp only [ha, Finset.card_filter]
  have h1 := hcount (fun k => k + m)
  have h0 := hcount id
  simp only [id] at h0 h1
  rw [h1, h0, Finset.sum_comp (fun k => a (k + m)) j, Finset.sum_comp a j]
  set S := P.image j
  have hfib : ∀ k, (P.filter fun p => j p = k).card = a k := fun k => rfl
  simp only [hfib, smul_eq_mul]
  -- `2 a(k) a(k + m) ≤ a(k)² + a(k + m)²` and the shifted squares sum to at most `∑ a(k)²`
  have hsq : ∑ k ∈ S, a (k + m) * a (k + m) ≤ ∑ k ∈ S, a k * a k := by
    rw [← Finset.sum_image (g := fun k => k + m) (f := fun k => a k * a k)
      fun x _ y _ hxy => add_right_cancel hxy]
    refine Finset.sum_le_sum_of_ne_zero fun k _ hk => ?_
    have hk' : a k ≠ 0 := fun h => hk (by rw [h, zero_mul])
    obtain ⟨p, hp⟩ := Finset.card_ne_zero.1 hk'
    rw [Finset.mem_filter] at hp
    exact Finset.mem_image.2 ⟨p, hp.1, hp.2⟩
  have hpt : ∀ k ∈ S, 2 * (a k * a (k + m)) ≤ a k * a k + a (k + m) * a (k + m) := by
    intro k _
    zify
    nlinarith [sq_nonneg ((a k : ℤ) - (a (k + m) : ℤ))]
  have h2 := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
  omega

/-- **Shifted energy.** For a finite set $W$ of reals and real $s$, the number of pairs
$((t_1, t_2), (t_3, t_4)) \in W^2 \times W^2$ with $|t_1 + t_2 - t_3 - t_4 - s| \le 1$ is at most
$6 E(W)$. -/
public theorem card_shifted_energy_le (W : Finset ℝ) (s : ℝ) :
    (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter
      fun q => |q.1.1 + q.1.2 - q.2.1 - q.2.2 - s| ≤ 1).card ≤ 6 * energy W := by
  classical
  set P := W ×ˢ W
  set j : ℝ × ℝ → ℤ := fun p => ⌊2 * (p.1 + p.2)⌋ with hj
  set M := Finset.Icc (⌊2 * s⌋ - 2) (⌊2 * s⌋ + 3)
  -- pairs with equal `j` give quadruples counted by the energy
  have hdiag : ((P ×ˢ P).filter fun q => j q.1 = j q.2).card ≤ energy W := by
    unfold energy
    refine Finset.card_le_card_of_injOn (fun q => (q.1.1, q.1.2, q.2.1, q.2.2))
      (fun q hq => ?_) ?_
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, P] at hq ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, he⟩ := hq
      refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
      have := Int.abs_sub_lt_one_of_floor_eq_floor he
      rw [abs_lt] at this
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
    · intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
  have hsub : (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter
      fun q => |q.1.1 + q.1.2 - q.2.1 - q.2.2 - s| ≤ 1) ⊆
      M.biUnion fun m => (P ×ˢ P).filter fun q => j q.1 = j q.2 + m := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_biUnion]
    refine ⟨j q.1 - j q.2, ?_, Finset.mem_filter.2 ⟨hq.1, by ring⟩⟩
    rw [abs_le] at hq
    obtain ⟨_, hl, hu⟩ := hq
    have a1 := Int.floor_le (2 * (q.1.1 + q.1.2))
    have a2 := Int.lt_floor_add_one (2 * (q.1.1 + q.1.2))
    have b1 := Int.floor_le (2 * (q.2.1 + q.2.2))
    have b2 := Int.lt_floor_add_one (2 * (q.2.1 + q.2.2))
    have c1 := Int.floor_le (2 * s)
    have c2 := Int.lt_floor_add_one (2 * s)
    rw [Finset.mem_Icc]
    constructor
    · have : ((⌊2 * s⌋ - 3 : ℤ) : ℝ) < ((j q.1 - j q.2 : ℤ) : ℝ) := by
        push_cast [hj]; linarith
      have := (show ⌊2 * s⌋ - 3 < j q.1 - j q.2 by exact_mod_cast this)
      omega
    · have : ((j q.1 - j q.2 : ℤ) : ℝ) < ((⌊2 * s⌋ + 4 : ℤ) : ℝ) := by
        push_cast [hj]; linarith
      have := (show j q.1 - j q.2 < ⌊2 * s⌋ + 4 by exact_mod_cast this)
      omega
  calc _ ≤ (M.biUnion fun m => (P ×ˢ P).filter fun q => j q.1 = j q.2 + m).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ m ∈ M, ((P ×ˢ P).filter fun q => j q.1 = j q.2 + m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ M, ((P ×ˢ P).filter fun q => j q.1 = j q.2).card :=
        Finset.sum_le_sum fun m _ => card_filter_shift_le P j m
    _ = 6 * ((P ×ˢ P).filter fun q => j q.1 = j q.2).card := by
        rw [Finset.sum_const, smul_eq_mul]
        congr 1
        simp only [M, Int.card_Icc]
        omega
    _ ≤ 6 * energy W := Nat.mul_le_mul_left 6 hdiag

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
