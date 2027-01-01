/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Linarith

/-!
# Nesterenko's linear-independence criterion

The exponential growth of the coefficients of integer linear forms and the exponential decay
of their values give a lower bound on the rational dimension of the span of the arguments.
-/

open Filter Topology

namespace MetaMathlibExt

private theorem sum_error {n : ℕ} (p : Fin n → ℤ) (x : Fin n → ℝ) (z : Fin n → ℤ) (q B : ℝ) :
    |q * (∑ i, (p i : ℝ) * x i) - B * ((∑ i, p i * z i : ℤ) : ℝ)| ≤
      ∑ i, |(p i : ℝ)| * |q * x i - B * z i| := by
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [mul_left_comm q, mul_left_comm B, ← mul_sub, abs_mul]

-- Every number of absolute value less than half a lattice spacing is closest to zero.
private theorem nearest_zero {x B : ℝ} (z : ℤ) (hx : |x| < |B| / 2) : |x| ≤ |x - B * z| := by
  by_cases hz : z = 0
  · simp [hz]
  have h₁ : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have h₂ : |B| ≤ |B * z| := by rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) h₁
  rw [abs_sub_comm]
  linarith [abs_sub_abs_le_abs_sub (B * z) x]

private theorem approximation_bound {s k : ℕ} (hs : 1 ≤ s) (θ : Fin s → ℝ)
    (hd : Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) = k + 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ Q : ℕ, 0 < Q →
      ∃ q : ℝ, 1 ≤ q ∧ q ≤ (Q : ℝ) ^ k ∧ ∀ (p : Fin s → ℤ) (H : ℝ),
        (∀ j, |(p j : ℝ)| ≤ H) → q * |∑ j, (p j : ℝ) * θ j| < δ →
        q * |∑ j, (p j : ℝ) * θ j| ≤ C * H / Q := by
  -- An integral basis avoids having to clear denominators in each linear form.
  let V := Submodule.span ℤ (Set.range θ)
  have : Module.Finite ℤ V := Module.Finite.span_of_finite ℤ (Set.finite_range θ)
  rw [Submodule.finrank_span_eq_finrank_span ℤ ℚ] at hd
  let e := Module.finBasisOfFinrankEq ℤ V hd
  let x (i : Fin (k + 1)) := (e i : ℝ)
  let c (j : Fin s) (i : Fin (k + 1)) :=
    e.repr ⟨θ j, Submodule.subset_span (Set.mem_range_self j)⟩ i
  have hexp (j : Fin s) : θ j = ∑ i, (c j i : ℝ) * x i := by
    have h := congrArg (fun u : V ↦ (u : ℝ))
      (e.sum_repr ⟨θ j, Submodule.subset_span (Set.mem_range_self j)⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, zsmul_eq_mul] using h.symm
  let B := x 0
  have hB : B ≠ 0 := fun h ↦ e.ne_zero 0 (Subtype.ext h)
  let A (j : Fin s) := ∑ i, |(c j i : ℝ)|
  have hA (j) : 0 ≤ A j := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let S := ∑ j, (A j + 1)
  have hS : 0 < S := Finset.sum_pos (fun j _ ↦ add_pos_of_nonneg_of_pos (hA j) zero_lt_one)
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  refine ⟨|B| / 2, S * |B|, half_pos (abs_pos.mpr hB), mul_pos hS (abs_pos.mpr hB), fun Q hQ ↦ ?_⟩
  obtain ⟨w, q, hq, hqQ, hw⟩ :=
    Real.exists_pi_nat_abs_mul_sub_lt (fun i : Fin k ↦ x i.succ / B) hQ
  let z : Fin (k + 1) → ℤ := Fin.cons (q : ℤ) w
  have hz (i) : |(q : ℝ) * x i - B * z i| ≤ |B| / Q := by
    cases i using Fin.cases with
    | zero =>
      simp only [z, Fin.cons_zero, Int.cast_natCast, B, mul_comm (q : ℝ), sub_self, abs_zero]
      exact div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
    | succ i =>
      calc
        _ = |B * ((q : ℝ) * (x i.succ / B) - w i)| := by
          simp only [z, Fin.cons_succ]
          rw [mul_sub, mul_left_comm B, mul_div_cancel₀ _ hB]
        _ ≤ |B| * (1 / (Q : ℝ)) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hw i).le (abs_nonneg _)
        _ = _ := by rw [← mul_div_assoc, mul_one]
  let u (j : Fin s) := ∑ i, c j i * z i
  have hu (j) : |(q : ℝ) * θ j - B * u j| ≤ (A j + 1) * (|B| / Q) := by
    rw [hexp j]
    refine (sum_error (c j) x z q B).trans ?_
    calc
      _ ≤ ∑ i, |(c j i : ℝ)| * (|B| / Q) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  refine ⟨q, by exact_mod_cast hq, by exact_mod_cast hqQ, fun p H hp hsmall ↦ ?_⟩
  rw [← abs_of_pos (Nat.cast_pos.mpr hq : (0 : ℝ) < q), ← abs_mul] at hsmall ⊢
  refine (nearest_zero (∑ j, p j * u j) hsmall).trans ((sum_error p θ u q B).trans ?_)
  calc
    _ ≤ ∑ j, H * ((A j + 1) * (|B| / Q)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul (hp j) (hu j) (abs_nonneg _) ((abs_nonneg _).trans (hp j))
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_div_assoc, ← mul_div_assoc, mul_comm H]

private theorem choose_rates {k : ℕ} {α β : ℝ} (hα : 0 < α) (hα' : α < 1) (hβ : 1 < β)
    (h : ((k + 1 : ℕ) : ℝ) < 1 - Real.log α / Real.log β) :
    ∃ a b g : ℝ, 0 < a ∧ a < α ∧ α < b ∧ β < g ∧ (g * b / a) ^ k * b < 1 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsmall : β ^ k * α < 1 := by
    cases k with
    | zero => simpa using hα'
    | succ k =>
      rw [← Real.log_neg_iff (by positivity), Real.log_mul (by positivity) hα.ne', Real.log_pow]
      push_cast at h ⊢
      have hdiv : Real.log α / Real.log β < -((k : ℝ) + 1) := by linarith
      linarith [(div_lt_iff₀ (Real.log_pos hβ)).mp hdiv]
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hb := tendsto_const_nhds (x := α) |>.add ht
  have hg := tendsto_const_nhds (x := β) |>.add ht
  have ha := tendsto_const_nhds (x := α) |>.sub ht
  have hlim := (((hg.mul hb).div ha (by simpa using hα.ne')).pow k).mul hb
  simp only [add_zero, sub_zero, mul_div_cancel_right₀ _ hα.ne'] at hlim
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht0, htα, ht'⟩ := (hpos.and
    ((ht.eventually_lt_const hα).and (hlim.eventually_lt_const hsmall))).exists
  exact ⟨α - t, α + t, β + t, sub_pos.mpr htα, sub_lt_self _ ht0, lt_add_of_pos_right _ ht0,
    lt_add_of_pos_right _ ht0, ht'⟩

private theorem geometric_obstruction {k N : ℕ} {a b g δ C : ℝ}
    (ha : 0 < a) (hab : a < b) (hg : 1 < g) (hδ : 0 < δ) (hC : 0 < C)
    (hr : (g * b / a) ^ k * b < 1)
    (h : ∀ Q : ℕ, 0 < Q → ∃ q : ℝ, 1 ≤ q ∧ q ≤ (Q : ℝ) ^ k ∧
      ∀ n ≥ N, q * b ^ (n + 1) < δ → q * a ^ (n + 1) ≤ C * g ^ (n + 1) / Q) : False := by
  let r := g * b / a
  have hb := ha.trans hab
  have hr1 : 1 ≤ r := (one_le_div ha).2 (hab.le.trans (le_mul_of_one_le_left hb.le hg.le))
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  let ε := min δ (b ^ N)
  have hε : 0 < ε := lt_min hδ (by positivity)
  obtain ⟨K, hK⟩ := exists_gt (C / (ε * b))
  have hK0 : 0 < K := lt_trans (by positivity) hK
  -- A single approximation, at precision Q of order r^M, controls all indices through M.
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ r ^ k * b) hr).const_mul ((K + 1) ^ k)
  rw [mul_zero] at ht
  obtain ⟨M, hNM, hM⟩ := ((eventually_ge_atTop N).and (ht.eventually_lt_const hε)).exists
  let Q := ⌈K * r ^ M⌉₊
  have hQ : K * r ^ M ≤ Q := Nat.le_ceil _
  have hQ0 : 0 < (Q : ℝ) := lt_of_lt_of_le (by positivity) hQ
  have hQ' : (Q : ℝ) ≤ (K + 1) * r ^ M := by
    rw [add_mul, one_mul]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ K * r ^ M)).le.trans
      (add_le_add_right (one_le_pow₀ hr1) _)
  obtain ⟨q, hq, hqQ, hq'⟩ := h Q (by exact_mod_cast hQ0)
  have hlate : q * b ^ M < ε := calc
    _ ≤ ((K + 1) * r ^ M) ^ k * b ^ M := by
      exact mul_le_mul_of_nonneg_right (hqQ.trans (pow_le_pow_left₀ hQ0.le hQ' _)) (by positivity)
    _ = (K + 1) ^ k * (r ^ k * b) ^ M := by rw [mul_pow, mul_pow, pow_right_comm r, mul_assoc]
    _ < ε := hM
  -- At a first crossing below ε the approximation bound would force q bⁿ⁺¹ < ε b,
  -- contradicting the preceding lower bound q bⁿ ≥ ε.
  have hearly (n : ℕ) (hn : N ≤ n) : n ≤ M → ε ≤ q * b ^ n := by
    induction n, hn using Nat.le_induction with
    | base => exact fun _ ↦ (min_le_right _ _).trans (le_mul_of_one_le_left (by positivity) hq)
    | succ n hn ih =>
      intro hnM
      by_contra! hx
      have hlo := hq' n hn (hx.trans_le (min_le_left _ _))
      have hsmall : C * r ^ (n + 1) < ε * b * Q := calc
        _ ≤ C * r ^ M := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hnM) hC.le
        _ < ε * b * (K * r ^ M) := by
          rw [← mul_assoc, mul_comm (ε * b) K]
          exact mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).1 hK) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by positivity)
      apply (lt_irrefl (ε * b))
      calc
        _ ≤ q * b ^ n * b := mul_le_mul_of_nonneg_right (ih (by omega)) hb.le
        _ = q * a ^ (n + 1) * (b / a) ^ (n + 1) := by
          rw [mul_assoc q (a ^ _), ← mul_pow, mul_div_cancel₀ _ ha.ne', pow_succ, mul_assoc]
        _ ≤ C * g ^ (n + 1) / Q * (b / a) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hlo (by positivity)
        _ = C * r ^ (n + 1) / Q := by
          rw [div_mul_eq_mul_div, mul_assoc, ← mul_pow, ← mul_div_assoc]
        _ < _ := (div_lt_iff₀ hQ0).2 hsmall
  exact hlate.not_ge (hearly M hNM le_rfl)

/--
**Nesterenko's linear-independence criterion.** Let $s \ge 1$, let
$\theta_1, \ldots, \theta_s \in \mathbb{R}$, and let $0 < \alpha < 1 < \beta$.
Suppose that integer linear forms $\ell_n(X) = \sum_{j=1}^s p_{j,n} X_j$, for $n \ge 1$,
satisfy $\limsup_{n \to \infty} |p_{j,n}|^{1/n} \le \beta$ for every $j$ and
$\lim_{n \to \infty} |\ell_n(\theta)|^{1/n} = \alpha$. Then
$$1 - \frac{\log \alpha}{\log \beta} \le
\dim_{\mathbb{Q}} \operatorname{span}_{\mathbb{Q}}\{\theta_1, \ldots, \theta_s\}.$$

The family is indexed by `Fin s`; `p n j` is the coefficient of `θ j` in
$\ell_{n+1}$, so the root exponent is $1/(n+1)$ for $n \in \mathbb{N}$.
The coefficient limsup is taken in the extended real numbers, including infinite
limits. The evaluated-form limit is an exact real limit, and `Real.log` is the
natural logarithm.

Sources: Yu. V. Nesterenko, "On the linear independence of numbers",
Vestnik Moskovskogo Universiteta, Seriya I, Matematika, Mekhanika (1985), no. 1,
pp. 46–49; Moscow University Mathematics Bulletin 40 (1985), no. 1, pp. 69–74.
K. Ball and T. Rivoal, "Irrationalité d'une infinité de valeurs de la fonction zêta
aux entiers impairs", Inventiones Mathematicae 146 (2001), pp. 193–207, Proposition 1,
https://doi.org/10.1007/s002220100168.
S. Fischler, "Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)",
Séminaire Bourbaki 910 (2002–2003), Astérisque 294 (2004), pp. 27–62, Théorème 6,
https://arxiv.org/abs/math/0303066v1.
-/
public theorem nesterenko_linear_independence_criterion
    (s : ℕ) (hs : 1 ≤ s) (θ : Fin s → ℝ) (α β : ℝ)
    (hα_pos : 0 < α) (hα_lt_one : α < 1) (hβ : 1 < β)
    (p : ℕ → Fin s → ℤ)
    (hp : ∀ j : Fin s,
      Filter.limsup (fun n : ℕ =>
        ((|(p n j : ℝ)| ^ (1 / ((n : ℝ) + 1)) : ℝ) : EReal)) Filter.atTop ≤
          (β : EReal))
    (hℓ : Filter.Tendsto (fun n : ℕ =>
      |∑ j : Fin s, (p n j : ℝ) * θ j| ^ (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds α)) :
    1 - Real.log α / Real.log β ≤
      (Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) : ℝ) := by
  let V := Submodule.span ℚ (Set.range θ)
  have hθ : ∃ j, θ j ≠ 0 := by
    by_contra! hzero
    obtain ⟨n, hn⟩ := (hℓ.eventually_const_lt hα_pos).exists
    simp [hzero, Real.zero_rpow (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0)] at hn
  obtain ⟨j, hj⟩ := hθ
  have : Nontrivial V := ⟨⟨⟨θ j, Submodule.subset_span (Set.mem_range_self j)⟩, 0,
    fun h ↦ hj (congrArg Subtype.val h)⟩⟩
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range θ)
  obtain ⟨k, hd⟩ := Nat.exists_eq_succ_of_ne_zero
    ((Module.finrank_pos_iff_of_free ℚ V).mpr inferInstance).ne'
  by_contra! hdim
  rw [show Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) = k + 1 from hd] at hdim
  obtain ⟨a, b, g, ha, haα, hαb, hβg, hr⟩ := choose_rates hα_pos hα_lt_one hβ hdim
  obtain ⟨δ, C, hδ, hC, happ⟩ := approximation_bound hs θ hd
  have hpow (x : ℝ) (n : ℕ) : (|x| ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) = |x| := by
    simpa only [one_div, Nat.cast_succ] using
      Real.rpow_inv_natCast_pow (abs_nonneg x) (Nat.succ_ne_zero n)
  have he : ∀ᶠ n in atTop, ∀ i, |(p n i : ℝ)| ≤ g ^ (n + 1) := by
    refine eventually_all.mpr fun i ↦ ?_
    filter_upwards [eventually_lt_of_limsup_lt ((hp i).trans_lt
      (EReal.coe_lt_coe_iff.mpr hβg))] with n hn
    exact (hpow _ n).symm.le.trans
      (pow_le_pow_left₀ (by positivity) (EReal.coe_lt_coe_iff.mp hn).le _)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (he.and ((hℓ.eventually_const_lt haα).and (hℓ.eventually_lt_const hαb)))
  refine geometric_obstruction (N := N) ha (haα.trans hαb) (hβ.trans hβg) hδ hC hr ?_
  intro Q hQ
  obtain ⟨q, hq, hqQ, hq'⟩ := happ Q hQ
  refine ⟨q, hq, hqQ, fun n hn hsmall ↦ ?_⟩
  obtain ⟨hc, hlo, hhi⟩ := hN n hn
  have hq0 := zero_le_one.trans hq
  refine le_trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ha.le hlo.le _).trans
    (hpow _ n).le) hq0) (hq' (p n) _ hc ?_)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hpow _ n).symm.le.trans
    (pow_le_pow_left₀ (by positivity) hhi.le _)) hq0) hsmall

end MetaMathlibExt
