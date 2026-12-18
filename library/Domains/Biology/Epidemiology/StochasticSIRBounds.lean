/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIR
public import Domains.Biology.Epidemiology.StochasticSIRChain
public import Mathlib.Probability.Process.HittingTime
import Domains.Biology.Epidemiology.SIRAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Deterministic bounds on the finite stochastic SIR epidemic

Let `Xₖ` and `Aₖ` denote the mean susceptible and newly recovered counts when `k` susceptibles
and `i` infectives are present initially. Tag one of the `k + 1` susceptibles. While it remains
susceptible, the other individuals evolve as the `k`-susceptible chain, with the extra hazard
of infection of the tagged individual. Convexity of the exponential in the backward equations
gives `Xₖ₊₁ ≥ (k + 1) exp(-(β / γ) Aₖ)` (`cavity`).

For the original `s` susceptibles, `S = s exp(-(β / γ) R)`. The forward recovery equation and
induction on `k ≤ s` bound `Aₖ` above by `(k / s) R + (1 - k / s) i (1 - exp(-γ t))`.
At `k = s - 1` this is strictly below `R` for positive times and remains strictly below in the
limit, because the deterministic epidemic recovers more than its `i` initial infectives.
The finite chain stops changing at its first absorbing jump, so bounded convergence identifies
the limiting mean susceptible count with its mean at extinction.

## References

* [R. R. Wilkinson, F. G. Ball and K. J. Sharkey, *The deterministic Kermack–McKendrick model
  bounds the general stochastic epidemic* (journal edition)][wilkinson2016bounds].
* [R. R. Wilkinson, F. G. Ball and K. J. Sharkey, *The deterministic Kermack–McKendrick model
  bounds the general stochastic epidemic* (arXiv v3, §1 and §2, Theorem 1, Corollary 1 and
  Theorem 2)][wilkinson2017boundsv3].
-/

namespace WantedExt.Biology.StochasticSIRBoundsWanted

open MeasureTheory Filter ProbabilityTheory
open MathlibExt.Biology.Epidemiology
open StochasticSIR
open scoped Topology NNReal

@[expose] public section

/-- The first time the stochastic SIR epidemic has no infectives, with `⊤` if it never does.
For a positive initial infective count, this is almost surely the source's
`inf {t > 0 | Y(t) = 0}`. The per-pair transmission rate is `β`. -/
noncomputable def epidemicDuration (β γ : ℝ) (N : ℕ) (x₀ : SIRState N) :
    ((ℕ → ℝ) × (ℕ → ℝ)) → WithTop ℝ≥0 :=
  hittingAfter (fun (t : ℝ≥0) ω => sirI (β * N) γ N x₀ ω.1 ω.2 t) {0} 0

end

noncomputable section

private def state (N s i : ℕ) : SIRState N :=
  (⟨min s N, by omega⟩, ⟨min i N, by omega⟩)

private abbrev chain (β γ : ℝ) (N : ℕ) := sirChannels (β * N) γ N

private def mean (β γ : ℝ) (N : ℕ) (f : SIRState N → ℝ) (s i : ℕ) (t : ℝ) :=
  ((ctmcTransition (chain β γ N).rateMatrix t).mulVec f) (state N s i)

private def sus (β γ : ℝ) (N s i : ℕ) := mean β γ N (fun y => (y.1.val : ℝ)) s i

-- New recoveries, excluding anyone already removed at time zero.
private def recov (β γ : ℝ) (N s i : ℕ) (t : ℝ) :=
  (s : ℝ) + i - mean β γ N (fun y => (y.1.val : ℝ) + y.2.val) s i t

private lemma generator {ι : Type*} [DecidableEq ι] [Fintype ι] {K : TwoChannel ι}
    (hK : K.IsValid) (f : ι → ℝ) (x : ι) :
    (K.rateMatrix.mulVec f) x = K.rate₁ x * (f (K.target₁ x) - f x) +
      K.rate₂ x * (f (K.target₂ x) - f x) := by
  classical
  have heq (y : ι) : K.rateMatrix x y =
      (if K.target₁ x = y then K.rate₁ x else 0) +
      (if K.target₂ x = y then K.rate₂ x else 0) - (if x = y then K.totalRate x else 0) := by
    by_cases h : y = x
    · subst y
      by_cases h₁ : K.target₁ x = x <;> by_cases h₂ : K.target₂ x = x <;>
        simp [TwoChannel.rateMatrix, h₁, h₂, hK.rate₁_eq_zero x, hK.rate₂_eq_zero x]
    · simp [TwoChannel.rateMatrix, h, Ne.symm h]
  simp only [Matrix.mulVec, dotProduct, heq, sub_mul, add_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, TwoChannel.totalRate]
  ring

private lemma mean_zero {β γ : ℝ} {N s i : ℕ} (f : SIRState N → ℝ) :
    mean β γ N f s i 0 = f (state N s i) := by simp [mean]

private lemma deriv_mean {β γ : ℝ} {N s i : ℕ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hN : 0 < N)
    (hsi : s + i ≤ N) (f : SIRState N → ℝ) (t : ℝ) :
    let m := mean β γ N f
    HasDerivAt (m s i) (β * s * i * (m (s - 1) (i + 1) t - m s i t) +
      γ * i * (m s (i - 1) t - m s i t)) t := by
  dsimp only
  let K := chain β γ N
  let x := state N s i
  have h := hasDerivAt_ctmcTransition_backward K.rateMatrix t
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp h x) j).mul_const (f j))
  have hs : s ≤ N := by omega
  have hi : i ≤ N := by omega
  have h₁ : K.target₁ x = state N (s - 1) (i + 1) := by
    apply Prod.ext <;> apply Fin.ext <;> simp [K, x, sirChannels, state, min_eq_left hs,
      min_eq_left hi]
    omega
  have h₂ : K.target₂ x = state N s (i - 1) := by
    apply Prod.ext <;> apply Fin.ext <;> simp [K, x, sirChannels, state, min_eq_left hi]
    omega
  have hK : K.IsValid := sirChannels_isValid (mul_nonneg hβ (Nat.cast_nonneg N)) hγ N
  apply hd.congr_deriv
  change ((K.rateMatrix * ctmcTransition K.rateMatrix t).mulVec f) x = _
  rw [← Matrix.mulVec_mulVec, generator hK, h₁, h₂]
  have hr₁ : K.rate₁ x = β * s * i := by
    simp only [K, x, sirChannels, state, min_eq_left hs, min_eq_left hi]
    field_simp [Nat.cast_ne_zero.mpr hN.ne']
  have hr₂ : K.rate₂ x = γ * i := by simp [K, x, sirChannels, state, min_eq_left hi]
  rw [hr₁, hr₂]
  rfl

private lemma deriv_recov_backward {β γ : ℝ} {N s i : ℕ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hN : 0 < N) (hsi : s + i ≤ N) (t : ℝ) :
    let A := recov β γ N
    HasDerivAt (A s i) (β * s * i * (A (s - 1) (i + 1) t - A s i t) +
      γ * i * (1 + A s (i - 1) t - A s i t)) t := by
  apply ((deriv_mean hβ hγ hN hsi (fun y => (y.1.val : ℝ) + y.2.val) t).const_sub
    ((s : ℝ) + i)).congr_deriv
  cases s <;> cases i <;> simp [recov, Nat.cast_succ] <;> ring

private lemma initial {β γ : ℝ} {N s i : ℕ} (hsi : s + i ≤ N) :
    sus β γ N s i 0 = s ∧ recov β γ N s i 0 = 0 := by
  simp [sus, recov, mean_zero, state, min_eq_left (show s ≤ N by omega),
    min_eq_left (show i ≤ N by omega)]

private lemma sus_nonneg {β γ : ℝ} {N s i : ℕ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ sus β γ N s i t := by
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg ((sirChannels_isValid (mul_nonneg hβ (Nat.cast_nonneg N)) hγ N).isRateMatrix
    |>.ctmcTransition_nonneg ht _ _) (Nat.cast_nonneg _)

-- Scalar comparison for a backward equation with constant exit rate.
private lemma linear_nonneg {f f' : ℝ → ℝ} {a : ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hf : ∀ t, 0 ≤ t → 0 ≤ f' t + a * f t)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have h := SIR.monotoneOn_Ici_of_hasDerivAt (a := 0)
    (fun u hu => (((hasDerivAt_id u).const_mul a).exp.mul (hd u hu))) (fun u hu => by
      dsimp
      nlinarith [mul_nonneg (Real.exp_pos (a * u)).le (hf u hu.le)])
  have h' := h Set.self_mem_Ici ht ht
  simp only [Pi.mul_apply, id_eq, mul_zero, Real.exp_zero, one_mul] at h'
  exact nonneg_of_mul_nonneg_right (h0.trans h') (Real.exp_pos _)

private lemma exp_tangent (x y : ℝ) : Real.exp x * (y - x) ≤ Real.exp y - Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_sub_cancel] at h
  linarith

-- Removing a tagged susceptible gives the killing rate β i. The exponential of minus the
-- smaller chain's mean cumulative infection pressure is a subsolution of its backward equation.
private lemma cavity {β γ : ℝ} {N : ℕ} (hβ : 0 < β) (hγ : 0 < γ) (hN : 0 < N)
    (s i : ℕ) (hsi : s + i ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    s * Real.exp (-(β / γ) * recov β γ N (s - 1) i t) ≤ sus β γ N s i t := by
  cases s with
  | zero => simpa using (sus_nonneg (N := N) (s := 0) (i := i) hβ.le hγ.le ht)
  | succ k =>
    let A := recov β γ N
    let X := sus β γ N
    let c := -(β / γ)
    have hc : c * γ = -β := by dsimp [c]; field_simp
    let B (j l : ℕ) (v : ℝ) := Real.exp (c * A j l v)
    have hki : k + i ≤ N := by omega
    have hd (u : ℝ) := (deriv_mean hβ.le hγ.le hN hsi (fun y => (y.1.val : ℝ)) u).sub
      ((((deriv_recov_backward hβ.le hγ.le hN hki u).const_mul c).exp).const_mul (k + 1 : ℝ))
    change (k + 1 : ℕ) * B k i t ≤ X (k + 1) i t
    rw [Nat.cast_add_one, ← sub_nonneg]
    apply linear_nonneg (a := β * (k + 1) * i + γ * i) _ (fun u _ => hd u) _ ht
    · change 0 ≤ X (k + 1) i 0 - (k + 1 : ℝ) * Real.exp (c * A k i 0)
      simp [X, A, (initial (β := β) (γ := γ) hsi).1, (initial (β := β) (γ := γ) hki).2]
    · intro u hu
      change 0 ≤ (β * (↑(k + 1) : ℝ) * i * (X k (i + 1) u - X (k + 1) i u) +
        γ * i * (X (k + 1) (i - 1) u - X (k + 1) i u) -
        (k + 1 : ℝ) * (B k i u * (c * (β * k * i * (A (k - 1) (i + 1) u - A k i u) +
          γ * i * (1 + A k (i - 1) u - A k i u))))) +
        (β * (k + 1 : ℝ) * i + γ * i) * (X (k + 1) i u - (k + 1 : ℝ) * B k i u)
      cases i with
      | zero => simp
      | succ l =>
        have h₁ := cavity hβ hγ hN k (l + 1 + 1) (by omega) hu
        have h₂ := cavity hβ hγ hN (k + 1) l (by omega) hu
        change k * B (k - 1) (l + 1 + 1) u ≤ X k (l + 1 + 1) u at h₁
        change (↑(k + 1) : ℝ) * B k l u ≤ X (k + 1) l u at h₂
        have e₁ := exp_tangent (c * A k (l + 1) u) (c * A (k - 1) (l + 1 + 1) u)
        have e₂ := exp_tangent (c * A k (l + 1) u) (c * A k l u)
        change B k (l + 1) u * _ ≤ B (k - 1) (l + 1 + 1) u - B k (l + 1) u at e₁
        change B k (l + 1) u * _ ≤ B k l u - B k (l + 1) u at e₂
        simp only [Nat.add_sub_cancel, Nat.cast_add_one] at h₂ ⊢
        linear_combination (norm := ring_nf) (β * (k + 1) * (l + 1)) * h₁ +
          (γ * (l + 1)) * h₂ + (β * (k + 1) * k * (l + 1)) * e₁ +
          (γ * (k + 1) * (l + 1)) * e₂ + ((k + 1) * (l + 1) * B k (l + 1) u) * hc
        exact le_rfl
termination_by 2 * s + i
decreasing_by all_goals omega

private lemma state_counts {N s i : ℕ} (hsi : s + i ≤ N) :
    (state N s i).1.val = s ∧ (state N s i).2.val = i :=
  ⟨min_eq_left (by omega), min_eq_left (by omega)⟩

private lemma mean_law {β γ : ℝ} {N s i : ℕ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {t : ℝ}
    (ht : 0 ≤ t) (f : SIRState N → ℝ) :
    let Y := fun ω : (ℕ → ℝ) × (ℕ → ℝ) => sirPath (β * N) γ N (state N s i) ω.1 ω.2 t
    Integrable (fun ω => f (Y ω)) clockLaw ∧ (∫ ω, f (Y ω) ∂clockLaw) = mean β γ N f s i t := by
  intro Y
  have hm : Measurable Y := measurable_sirPath _ _
  have hf : Integrable f (clockLaw.map Y) := .of_finite
  refine ⟨hf.comp_measurable hm, ?_⟩
  rw [← integral_map hm.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_fintype hf]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_measureReal_apply hm (measurableSet_singleton _)]
  have heq := clockLaw_real_sirPath_eq (mul_nonneg hβ (Nat.cast_nonneg N)) hγ
    (state N s i) j t.toNNReal
  have hpre : Y ⁻¹' {j} = {ω | Y ω = j} := by ext; simp
  rw [hpre]
  simpa only [Y, Real.coe_toNNReal _ ht, smul_eq_mul] using congrArg (· * f j) heq

private lemma ae_valid {β γ : ℝ} {N s i : ℕ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hsi : s + i ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂clockLaw, let y := sirPath (β * N) γ N (state N s i) ω.1 ω.2 t
      y.1.val + y.2.val ≤ N := by
  filter_upwards [ae_clockLaw_pos] with ω hω
  have hx : (state N s i).1.val + (state N s i).2.val ≤ N := by
    simpa only [(state_counts hsi).1, (state_counts hsi).2] using hsi
  exact (sir_timeChange (mul_nonneg hβ (Nat.cast_nonneg N)) hγ hx hω.1 hω.2 ht).2.2.1

-- The generator applied to the number not yet removed is minus the recovery rate,
-- on the invariant simplex only: outside it the infection jump can be truncated.
private lemma generator_living {β γ : ℝ} {N : ℕ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (y : SIRState N) (hy : y.1.val + y.2.val ≤ N) :
    ((chain β γ N).rateMatrix.mulVec (fun z => (z.1.val : ℝ) + z.2.val)) y = -γ * y.2.val := by
  rw [generator (sirChannels_isValid (mul_nonneg hβ (Nat.cast_nonneg N)) hγ N)]
  obtain ⟨⟨s, hs⟩, ⟨i, hi⟩⟩ := y
  change s + i ≤ N at hy
  cases s with
  | zero => cases i <;> simp [sirChannels, Nat.cast_succ]
  | succ s =>
    have hb : i + 1 ≤ N := by omega
    cases i <;> simp [sirChannels, min_eq_left hb, Nat.cast_succ]
    ring_nf
    simp

private lemma deriv_recov_forward {β γ : ℝ} {N s i : ℕ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hsi : s + i ≤ N) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (recov β γ N s i)
      (γ * (s + i - sus β γ N s i t - recov β γ N s i t)) t := by
  let K := chain β γ N
  let x := state N s i
  let g (z : SIRState N) : ℝ := z.1.val + (z.2.val : ℝ)
  let P := ctmcTransition K.rateMatrix
  have h := hasDerivAt_ctmcTransition_forward K.rateMatrix t
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp h x) j).mul_const (g j))
  have hq : mean β γ N (K.rateMatrix.mulVec g) s i t =
      mean β γ N (fun z => -γ * z.2.val) s i t := by
    rw [← (mean_law hβ hγ ht _).2, ← (mean_law hβ hγ ht _).2]
    apply integral_congr_ae
    filter_upwards [ae_valid hβ hγ hsi ht] with ω hω using generator_living hβ hγ _ hω
  apply (hd.const_sub ((s : ℝ) + i)).congr_deriv
  change -(((P t * K.rateMatrix).mulVec g) x) = _
  rw [← Matrix.mulVec_mulVec]
  change -mean β γ N (K.rateMatrix.mulVec g) s i t = _
  rw [hq]
  simp only [sus, recov, mean, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  simp_rw [mul_left_comm _ (-γ), ← Finset.mul_sum]
  ring

private lemma strict_increase {f f' : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hp : ∀ t, 0 < t → 0 < f' t) : StrictMonoOn f (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    fun t ht => by
      rw [interior_Ici] at ht
      rw [(hd t (Set.mem_Ioi.mp ht).le).deriv]
      exact hp t ht

private lemma linear_pos {f f' : ℝ → ℝ} {a : ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hf : ∀ t, 0 < t → 0 < f' t + a * f t)
    {t : ℝ} (ht : 0 < t) : 0 < f t := by
  have hm := strict_increase (fun u hu => (((hasDerivAt_id u).const_mul a).exp.mul (hd u hu)))
    (fun u hu => by dsimp; nlinarith [mul_pos (Real.exp_pos (a * u)) (hf u hu)])
  have h := hm Set.self_mem_Ici ht.le ht
  simp only [Pi.mul_apply, id_eq, mul_zero, Real.exp_zero, one_mul] at h
  exact pos_of_mul_pos_right (h0.trans_lt h) (Real.exp_pos _).le

private def baseRemoved (γ : ℝ) (i : ℕ) (t : ℝ) := (i : ℝ) * (1 - Real.exp (-γ * t))

private lemma deriv_baseRemoved (γ : ℝ) (i : ℕ) (t : ℝ) : HasDerivAt (baseRemoved γ i)
    (γ * (i - baseRemoved γ i t)) t := by
  apply (((((hasDerivAt_id t).const_mul (-γ)).exp).const_sub 1).const_mul (i : ℝ)).congr_deriv
  simp only [baseRemoved, id_eq]
  ring

private def envelope (γ : ℝ) (i : ℕ) (w : ℝ) (R : ℝ → ℝ) (t : ℝ) :=
  w * R t + (1 - w) * baseRemoved γ i t

section Comparison

variable {β γ : ℝ} {N s i : ℕ} {S I R : ℝ → ℝ}

private lemma susceptible_formula (hsol : SIR.IsSolution (β * N) γ N S I R) (hγ : 0 < γ)
    (hN : 0 < N) (hS : S 0 = s) (hR : R 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    S t = s * Real.exp (-(β / γ) * R t) := by
  have h := hsol.susceptible_mul_exp_eq hγ.ne' ht
  rw [hS, hR] at h
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one] at h
  have heq : β * N / γ * R t / N = β / γ * R t := by
    field_simp [Nat.cast_ne_zero.mpr hN.ne']
  rw [heq] at h
  rw [← h, mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

private lemma deriv_envelope (hsol : SIR.IsSolution (β * N) γ N S I R)
    (hS : S 0 = s) (hI : I 0 = i) (hR : R 0 = 0) (w : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (envelope γ i w R) (γ * (i + w * (s - S t) - envelope γ i w R t)) t := by
  apply (((hsol.hasDerivAt_removed t ht).const_mul w).add
    ((deriv_baseRemoved γ i t).const_mul (1 - w))).congr_deriv
  have h := hsol.total_eq ht
  rw [hS, hI, hR] at h
  dsimp [envelope]
  linear_combination (γ * w) * h

private lemma base_lt_removed (hsol : SIR.IsSolution (β * N) γ N S I R) (hβ : 0 < β)
    (hγ : 0 < γ) (hN : 0 < N) (hs : 0 < s) (hi : 0 < i) (hS : S 0 = s) (hI : I 0 = i)
    (hR : R 0 = 0) {t : ℝ} (ht : 0 < t) : baseRemoved γ i t < R t := by
  have hSpos : 0 < S 0 := hS ▸ Nat.cast_pos.mpr hs
  have hIpos : 0 < I 0 := hI ▸ Nat.cast_pos.mpr hi
  have hdec := strict_increase (fun u hu => (hsol.hasDerivAt_susceptible u hu).neg)
    (fun u hu => by
      have := (hsol.susceptible_pos_iff hu.le).2 hSpos
      have := (hsol.infected_pos_iff hu.le).2 hIpos
      rw [neg_neg]
      positivity)
  apply sub_pos.mp (linear_pos (f := R - baseRemoved γ i) (a := γ) ?_
    (fun u hu => (hsol.hasDerivAt_removed u hu).sub (deriv_baseRemoved γ i u)) ?_ ht)
  · simp [baseRemoved, hR]
  · intro u hu
    have h := hdec Set.self_mem_Ici hu.le hu
    have htot := hsol.total_eq hu.le
    simp only [Pi.neg_apply, neg_lt_neg_iff, hS] at h
    rw [hS, hI, hR] at htot
    dsimp
    nlinarith [mul_pos hγ (sub_pos.mpr h), congrArg (γ * ·) htot]

private lemma envelope_le {γ w : ℝ} {i : ℕ} {R : ℝ → ℝ} {t : ℝ} (hw : w ≤ 1)
    (hb : baseRemoved γ i t ≤ R t) : envelope γ i w R t ≤ R t := by
  unfold envelope
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hb)]

-- Induction on the number of susceptible individuals present. The comparison curve for
-- recoveries interpolates between initial infectives alone and the full deterministic epidemic.
private lemma compare_counts (hsol : SIR.IsSolution (β * N) γ N S I R) (hβ : 0 < β)
    (hγ : 0 < γ) (hN : s + i = N) (hs : 0 < s) (hi : 0 < i) (hS : S 0 = s)
    (hI : I 0 = i) (hR : R 0 = 0) (k : ℕ) (hk : k ≤ s) : ∀ t : ℝ, 0 ≤ t →
    k * Real.exp (-(β / γ) * R t) ≤ sus β γ N k i t ∧
      recov β γ N k i t ≤ envelope γ i (k / (s : ℝ)) R t := by
  have hN' : 0 < N := by omega
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hki : k + i ≤ N := by omega
  suffices hx : ∀ t, 0 ≤ t → k * Real.exp (-(β / γ) * R t) ≤ sus β γ N k i t by
    intro t ht
    refine ⟨hx t ht, sub_nonneg.mp (linear_nonneg (f := envelope γ i (k / (s : ℝ)) R -
      recov β γ N k i) (a := γ) ?_ (fun u hu => (deriv_envelope hsol hS hI hR _ hu).sub
      (deriv_recov_forward hβ.le hγ.le hki hu)) ?_ ht)⟩
    · simp [envelope, baseRemoved, hR, (initial (β := β) (γ := γ) hki).2]
    · intro u hu
      have hxu := hx u hu
      have hSf := susceptible_formula hsol hγ hN' hS hR hu
      have hkf : k / (s : ℝ) * S u = k * Real.exp (-(β / γ) * R u) := by
        rw [hSf]; field_simp
      have hks : k / (s : ℝ) * s = k := div_mul_cancel₀ _ hs'.ne'
      dsimp only [Pi.sub_apply]
      nlinarith [mul_nonneg hγ.le (sub_nonneg.mpr hxu), congrArg (γ * ·) hkf,
        congrArg (γ * ·) hks]
  cases k with
  | zero => intro t ht; simpa using (sus_nonneg (N := N) (s := 0) (i := i) hβ.le hγ.le ht)
  | succ k =>
    intro t ht
    have hprev := (compare_counts hsol hβ hγ hN hs hi hS hI hR k (by omega) t ht).2
    have hb : baseRemoved γ i t ≤ R t := by
      rcases ht.eq_or_lt with h | h
      · simp [← h, hR, baseRemoved]
      · exact (base_lt_removed hsol hβ hγ hN' hs hi hS hI hR h).le
    have hw : k / (s : ℝ) ≤ 1 := (div_le_one hs').2 (by exact_mod_cast (show k ≤ s by omega))
    have hA := hprev.trans (envelope_le hw hb)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hA (neg_nonpos.mpr (div_pos hβ hγ).le))) (Nat.cast_nonneg _)).trans
      (cavity hβ hγ hN' (k + 1) i hki ht)
termination_by k

private lemma gap_bound (hsol : SIR.IsSolution (β * N) γ N S I R) (hβ : 0 < β)
    (hγ : 0 < γ) (hN : s + i = N) (hs : 0 < s) (hi : 0 < i) (hS : S 0 = s)
    (hI : I 0 = i) (hR : R 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    s * Real.exp (-(β / γ) * envelope γ i ((s - 1 : ℕ) / (s : ℝ)) R t) ≤ sus β γ N s i t := by
  have hA := (compare_counts hsol hβ hγ hN hs hi hS hI hR (s - 1) (s.sub_le _) t ht).2
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hA (neg_nonpos.mpr (div_pos hβ hγ).le))) (Nat.cast_nonneg _)).trans
    (cavity hβ hγ (by omega) s i hN.le ht)

private lemma gap_weight {s : ℕ} (hs : 0 < s) : (s - 1 : ℕ) / (s : ℝ) < 1 :=
  (div_lt_one (Nat.cast_pos.mpr hs)).2 (by exact_mod_cast (show s - 1 < s by omega))

private lemma finite_comparison (hsol : SIR.IsSolution (β * N) γ N S I R) (hβ : 0 < β)
    (hγ : 0 < γ) (hN : s + i = N) (hs : 0 < s) (hi : 0 < i) (hS : S 0 = s)
    (hI : I 0 = i) (hR : R 0 = 0) : ∀ t : ℝ, 0 < t →
    S t < sus β γ N s i t ∧ recov β γ N s i t < R t := by
  have hx (t : ℝ) (ht : 0 < t) : S t < sus β γ N s i t := by
    apply lt_of_lt_of_le _ (gap_bound hsol hβ hγ hN hs hi hS hI hR ht.le)
    rw [susceptible_formula hsol hγ (by omega) hS hR ht.le]
    apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr hs)
    apply Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left _ (neg_neg_of_pos (div_pos hβ hγ)))
    unfold envelope
    have hb := base_lt_removed hsol hβ hγ (by omega) hs hi hS hI hR ht
    nlinarith [mul_pos (sub_pos.mpr (gap_weight hs)) (sub_pos.mpr hb)]
  intro t ht
  refine ⟨hx t ht, sub_pos.mp (linear_pos (f := R - recov β γ N s i) (a := γ) ?_
    (fun u hu => (hsol.hasDerivAt_removed u hu).sub
      (deriv_recov_forward hβ.le hγ.le hN.le hu)) ?_ ht)⟩
  · simp [hR, (initial (β := β) (γ := γ) hN.le).2]
  · intro u hu
    have hh := hsol.total_eq hu.le
    rw [hI, hR, hS] at hh
    dsimp only [Pi.sub_apply]
    nlinarith [mul_pos hγ (sub_pos.mpr (hx u hu)), congrArg (γ * ·) hh]

end Comparison

-- The first absorbing jump is an attained hitting time, not merely an infimum.
private lemma duration_spec {β γ : ℝ} {N : ℕ} {x : SIRState N} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hx : x.1.val + x.2.val ≤ N) {ω : (ℕ → ℝ) × (ℕ → ℝ)} (he₁ : ∀ j, 0 < ω.1 j)
    (he₂ : ∀ j, 0 < ω.2 j) : ∃ τ : ℝ≥0, epidemicDuration β γ N x ω = τ ∧
      ∀ t : ℝ, τ ≤ t → sirS (β * N) γ N x ω.1 ω.2 t = sirS (β * N) γ N x ω.1 ω.2 τ := by
  classical
  let K := chain β γ N
  let c := initClock ω.1 ω.2
  let p := (x, c)
  have hb := mul_nonneg hβ (Nat.cast_nonneg N)
  have hd := sir_dur_nonneg hb hγ.le hx he₁ he₂
  obtain ⟨j, _, hj⟩ := sir_exists_absorbing hb hγ.le hx he₁ he₂
  have hex : ∃ n, K.totalRate (K.config n p).1 = 0 := ⟨j, hj⟩
  let n := Nat.find hex
  have hn : K.totalRate (K.config n p).1 = 0 := Nat.find_spec hex
  have ha : ∀ m < n, K.totalRate (K.config m p).1 ≠ 0 := fun m hm => Nat.find_min hex hm
  let τ : ℝ≥0 := ⟨K.eventTime p n, Finset.sum_nonneg fun j _ => hd j⟩
  have hafter (t : ℝ) (ht : τ ≤ t) : sirPath (β * N) γ N x ω.1 ω.2 t = (K.config n p).1 :=
    K.realPath_eq x c ha hn hd le_rfl ht (fun h => (lt_irrefl _ h).elim)
  have hzero (y : SIRState N) : K.totalRate y = 0 ↔ y.2.val = 0 := by
    constructor
    · intro h
      have hle : K.rate₂ y ≤ K.totalRate y :=
        le_add_of_nonneg_left ((sirChannels_isValid hb hγ.le N).rate₁_nonneg y)
      rw [h] at hle
      change γ * (y.2.val : ℝ) ≤ 0 at hle
      exact_mod_cast le_antisymm (nonpos_of_mul_nonpos_right hle hγ) (Nat.cast_nonneg _)
    · intro h; simp [K, TwoChannel.totalRate, sirChannels, h]
  have hbefore (u : ℝ≥0) (hu : u < τ) : sirI (β * N) γ N x ω.1 ω.2 u ≠ 0 := by
    have hmex : ∃ m, m = n ∨ (u : ℝ) < K.eventTime p (m + 1) := ⟨n, Or.inl rfl⟩
    let m := Nat.find hmex
    have hmn : m ≤ n := Nat.find_min' hmex (Or.inl rfl)
    have hlo : K.eventTime p m ≤ u := by
      cases hm : m with
      | zero => simp [TwoChannel.eventTime]
      | succ l =>
        have h := Nat.find_min hmex (show l < m by omega)
        exact le_of_not_gt (fun hlt => h (Or.inr hlt))
    have hlt : m < n := lt_of_le_of_ne hmn fun h => by
      rw [h] at hlo
      exact (not_le_of_gt (show (u : ℝ) < τ by exact_mod_cast hu)) hlo
    have hy := K.realPath_eq x c ha hn hd hmn hlo (fun _ =>
      (Nat.find_spec hmex).resolve_left hlt.ne)
    change (K.realPath x c u).2.val ≠ 0
    rw [hy]
    exact fun heq => ha m hlt ((hzero _).2 heq)
  have hhit (u : ℝ≥0) : sirI (β * N) γ N x ω.1 ω.2 u = 0 ↔ τ ≤ u := by
    constructor
    · exact fun h => le_of_not_gt (fun hu => hbefore u hu h)
    · intro hu
      exact (congrArg (fun y : SIRState N => y.2.val) (hafter (u : ℝ) hu)).trans ((hzero _).mp hn)
  refine ⟨τ, ?_, fun t ht => congrArg (fun y : SIRState N => y.1.val)
    ((hafter t ht).trans (hafter τ le_rfl).symm)⟩
  simp only [epidemicDuration, hittingAfter_def, zero_le, Set.mem_singleton_iff, true_and, hhit]
  rw [ite_eq_left ⟨τ, le_rfl⟩]
  exact congrArg WithTop.some (csInf_Ici (a := τ))

private lemma recovered_law {β γ : ℝ} {N s i : ℕ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hsi : s + i = N) {t : ℝ} (ht : 0 ≤ t) :
    let Z := fun ω : (ℕ → ℝ) × (ℕ → ℝ) => (sirR (β * N) γ N (state N s i) ω.1 ω.2 t : ℝ)
    Integrable Z clockLaw ∧ (∫ ω, Z ω ∂clockLaw) = recov β γ N s i t := by
  intro Z
  let Y := fun ω : (ℕ → ℝ) × (ℕ → ℝ) => sirPath (β * N) γ N (state N s i) ω.1 ω.2 t
  let g := fun z : SIRState N => (z.1.val : ℝ) + z.2.val
  have hl := mean_law (s := s) (i := i) hβ hγ ht g
  have heq : Z =ᵐ[clockLaw] fun ω => N - g (Y ω) := by
    filter_upwards [ae_valid hβ hγ hsi.le ht] with ω hω
    change (Y ω).1.val + (Y ω).2.val ≤ N at hω
    change (↑(N - (Y ω).1.val - (Y ω).2.val) : ℝ) = N - ((Y ω).1.val + ((Y ω).2.val : ℝ))
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  refine ⟨((integrable_const (N : ℝ)).sub hl.1).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_sub (integrable_const _) hl.1, integral_const]
  simp only [probReal_univ, one_smul]
  rw [hl.2]
  simp only [recov, ← Nat.cast_add, hsi, g]

private lemma extinction_limit {β γ : ℝ} {N s i : ℕ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hsi : s + i ≤ N) :
    let x := state N s i
    let X := fun (t : ℝ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) => (sirS (β * N) γ N x ω.1 ω.2 t : ℝ)
    let T := epidemicDuration β γ N x
    let F := fun ω => X ((T ω).untopD 0 : ℝ≥0) ω
    (∀ᵐ ω ∂clockLaw, T ω ≠ ⊤) ∧ Integrable F clockLaw ∧
      Tendsto (fun t => ∫ ω, X t ω ∂clockLaw) atTop (𝓝 (∫ ω, F ω ∂clockLaw)) := by
  intro x X T F
  have hpath : ∀ᵐ ω ∂clockLaw, ∃ τ : ℝ≥0, T ω = τ ∧ ∀ t : ℝ, τ ≤ t → X t ω = X τ ω := by
    filter_upwards [ae_clockLaw_pos] with ω hω
    have hx : x.1.val + x.2.val ≤ N := by simpa [x, (state_counts hsi).1, (state_counts hsi).2]
    obtain ⟨τ, hτ, h⟩ := duration_spec hβ hγ hx hω.1 hω.2
    exact ⟨τ, hτ, fun t ht => congrArg Nat.cast (h t ht)⟩
  have hlim : ∀ᵐ ω ∂clockLaw, Tendsto (fun t => X t ω) atTop (𝓝 (F ω)) := by
    filter_upwards [hpath] with ω ⟨τ, hτ, h⟩
    apply tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨(τ : ℝ), fun t ht => ?_⟩)
    simp only [F, hτ, WithTop.untopD_coe]
    exact (h t ht).symm
  have hm (t : ℝ) : AEStronglyMeasurable (X t) clockLaw :=
    ((measurable_of_countable (fun y : SIRState N => (y.1.val : ℝ))).comp
      (measurable_sirPath x t)).aestronglyMeasurable
  have hbd (t : ℝ) (ω) : ‖X t ω‖ ≤ N := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ (sirPath (β * N) γ N x ω.1 ω.2 t).1.isLt)
  refine ⟨hpath.mono fun ω ⟨τ, hτ, _⟩ => hτ ▸ WithTop.coe_ne_top, ?_, ?_⟩
  · exact ⟨aestronglyMeasurable_of_tendsto_ae atTop hm hlim,
      HasFiniteIntegral.of_bounded (ae_of_all _ (fun ω => hbd _ ω))⟩
  · exact tendsto_integral_filter_of_dominated_convergence (fun _ => (N : ℝ))
      (.of_forall hm) (.of_forall fun t => ae_of_all _ (hbd t)) (integrable_const _) hlim

-- Passing a pointwise strict inequality to the limit would lose strictness. The missing
-- susceptible contributes a positive gap even at infinity, since R∞ exceeds i.
private lemma limit_comparison {β γ : ℝ} {N s i : ℕ} {S I R : ℝ → ℝ}
    (hsol : SIR.IsSolution (β * N) γ N S I R) (hβ : 0 < β) (hγ : 0 < γ)
    (hN : s + i = N) (hs : 0 < s) (hi : 0 < i) (hS : S 0 = s) (hI : I 0 = i)
    (hR : R 0 = 0) {L : ℝ} (hL : Tendsto (sus β γ N s i) atTop (𝓝 L)) :
    ∃ Sinf, Tendsto S atTop (𝓝 Sinf) ∧ Sinf < L := by
  obtain ⟨Sinf, Rinf, hSl, _, hRl, _, hle, hsum, _⟩ := hsol.tendsto_final_size
    (mul_nonneg hβ.le (Nat.cast_nonneg N)) hγ (Nat.cast_nonneg _)
    (hS ▸ Nat.cast_nonneg s) (hI ▸ Nat.cast_nonneg i) hR.ge
  let c := -(β / γ)
  have hc : c < 0 := neg_neg_of_pos (div_pos hβ hγ)
  have hlim : Tendsto (fun t => s * Real.exp (c * R t)) atTop (𝓝 (s * Real.exp (c * Rinf))) :=
    ((Real.continuous_exp.tendsto _).comp (hRl.const_mul c)).const_mul (s : ℝ)
  have hSf : Sinf = s * Real.exp (c * Rinf) := tendsto_nhds_unique hSl <|
    hlim.congr' ((eventually_ge_atTop 0).mono fun _ ht =>
      (susceptible_formula hsol hγ (by omega) hS hR ht).symm)
  rw [hS, hI, hR] at hsum
  rw [hS] at hle
  have hri : (i : ℝ) < Rinf := by
    have hr : 0 < Rinf := by linarith [show 0 < (i : ℝ) from Nat.cast_pos.mpr hi]
    have hlt := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hc hr))
      (show 0 < (s : ℝ) from Nat.cast_pos.mpr hs)
    linarith
  let w := (s - 1 : ℕ) / (s : ℝ)
  have hw : w < 1 := gap_weight hs
  have hbase : Tendsto (baseRemoved γ i) atTop (𝓝 (i : ℝ)) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hγ)
    unfold baseRemoved
    simpa [Function.comp_def, neg_mul] using ((h.const_sub 1).const_mul (i : ℝ))
  have henv := (hRl.const_mul w).add (hbase.const_mul (1 - w))
  have hlower := ((Real.continuous_exp.tendsto _).comp (henv.const_mul c)).const_mul (s : ℝ)
  refine ⟨Sinf, hSl, lt_of_lt_of_le ?_ (le_of_tendsto_of_tendsto hlower hL
    ((eventually_ge_atTop 0).mono fun _ ht => gap_bound hsol hβ hγ hN hs hi hS hI hR ht))⟩
  rw [hSf]
  apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr hs)
  apply Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left _ hc)
  nlinarith [mul_pos (sub_pos.mpr hw) (sub_pos.mpr hri)]

end

/-- **The deterministic Kermack–McKendrick model bounds the general stochastic epidemic.**
In a finite population with a nonrandom initial state, at least one susceptible and one
infective, and no initial recoveries, the deterministic susceptible count is strictly below
its stochastic expectation, and the deterministic recovered count is strictly above its
stochastic expectation, at every positive time. At stochastic extinction, the expected
susceptible count is strictly above the deterministic limit, so the expected number of
initial susceptibles infected is strictly smaller than the deterministic final size.

The source's nontrivial SIR regime has `β > 0` and `γ > 0`: zero transmission prevents the
strict susceptible bound, and zero recovery is the separate SI model. One initial susceptible
is allowed. Under `clockLaw`, `sirS` and `sirR` are the count process with transition rates
`β*x*y` and `γ*y`, equivalent to independent rate-`β` Poisson contacts and independent
rate-`γ` exponential infectious periods, independent of the contacts (Section 1).
Both repository models use transmission divided by `N`, hence the parameter `β * N`.
The deterministic limit is characterized by convergence, as in
`SIR.IsSolution.tendsto_final_size`, which reuses `SIR.IsSolution.final_size`.
Extinction is almost surely finite; `untopD 0` only specifies the value on the null event of
infinite duration. Integrability is included so all displayed integrals are expectations.

R. R. Wilkinson, F. G. Ball and K. J. Sharkey, "The deterministic Kermack–McKendrick model
bounds the general stochastic epidemic", Journal of Applied Probability 53 (2016), 1031–1040,
https://doi.org/10.1017/jpr.2016.62; arXiv:1602.01730, Sections 1–2, Theorem 1, Corollary 1
and Theorem 2, https://doi.org/10.48550/arXiv.1602.01730. -/
public theorem deterministic_bounds (β γ : ℝ) (N : ℕ) (x₀ : SIRState N)
    (hβ : 0 < β) (hγ : 0 < γ) (hS₀ : 1 ≤ (x₀.1 : ℕ)) (hI₀ : 1 ≤ (x₀.2 : ℕ))
    (hN : (x₀.1 : ℕ) + (x₀.2 : ℕ) = N) (S I R : ℝ → ℝ)
    (hsol : SIR.IsSolution (β * N) γ N S I R)
    (hS : S 0 = (x₀.1 : ℕ)) (hI : I 0 = (x₀.2 : ℕ)) (hR : R 0 = 0) :
    let X := fun (t : ℝ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) =>
      (sirS (β * N) γ N x₀ ω.1 ω.2 t : ℝ)
    let Z := fun (t : ℝ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) =>
      (sirR (β * N) γ N x₀ ω.1 ω.2 t : ℝ)
    let T := epidemicDuration β γ N x₀
    (∀ t : ℝ, 0 < t → Integrable (X t) clockLaw ∧ S t < ∫ ω, X t ω ∂clockLaw) ∧
    (∀ t : ℝ, 0 < t → Integrable (Z t) clockLaw ∧ (∫ ω, Z t ω ∂clockLaw) < R t) ∧
    (∀ᵐ ω ∂clockLaw, T ω ≠ ⊤) ∧
    ∃ Sinf : ℝ, Tendsto S atTop (𝓝 Sinf) ∧
      Integrable (fun ω => X ((T ω).untopD 0 : ℝ≥0) ω) clockLaw ∧
      Sinf < (∫ ω, X ((T ω).untopD 0 : ℝ≥0) ω ∂clockLaw) ∧
      (x₀.1 : ℕ) - (∫ ω, X ((T ω).untopD 0 : ℝ≥0) ω ∂clockLaw) < S 0 - Sinf := by
  intro X Z T
  let s := x₀.1.val
  let i := x₀.2.val
  have hx : state N s i = x₀ := Prod.ext (Fin.ext (state_counts hN.le).1)
    (Fin.ext (state_counts hN.le).2)
  have hX (t : ℝ) (ht : 0 ≤ t) : Integrable (X t) clockLaw ∧
      (∫ ω, X t ω ∂clockLaw) = sus β γ N s i t := by
    simpa only [hx, X, sus, sirS] using mean_law (N := N) (s := s) (i := i) hβ.le hγ.le ht
      (fun y => (y.1.val : ℝ))
  have hZ (t : ℝ) (ht : 0 ≤ t) : Integrable (Z t) clockLaw ∧
      (∫ ω, Z t ω ∂clockLaw) = recov β γ N s i t := by
    simpa only [hx] using recovered_law (s := s) (i := i) hβ.le hγ.le hN ht
  have hcmp := finite_comparison hsol hβ hγ hN hS₀ hI₀ hS hI hR
  have hext := extinction_limit (s := s) (i := i) hβ.le hγ hN.le
  simp only [hx] at hext
  obtain ⟨hT, hint, hEnd⟩ := hext
  have hlim := hEnd.congr' ((eventually_ge_atTop 0).mono fun t ht => (hX t ht).2)
  obtain ⟨Sinf, hSl, hlt⟩ := limit_comparison hsol hβ hγ hN hS₀ hI₀ hS hI hR hlim
  exact ⟨fun t ht => ⟨(hX t ht.le).1, (hX t ht.le).2 ▸ (hcmp t ht).1⟩,
    fun t ht => ⟨(hZ t ht.le).1, (hZ t ht.le).2 ▸ (hcmp t ht).2⟩,
    hT, Sinf, hSl, hint, hlt, hS ▸ sub_lt_sub_left hlt _⟩

end WantedExt.Biology.StochasticSIRBoundsWanted
