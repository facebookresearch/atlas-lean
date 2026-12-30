/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.NumberTheory.LSeries.ZeroCounts
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LFunctionBound
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LocalZeros
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.PolyaVinogradov

/-!
# Zeros of Dirichlet L-functions and their local multiplicities

For `T ≥ 2` and real `σ`, `totalZeros_crude` bounds the number of zeros in the critical strip
with `re s ≥ σ` and `|im s| ≤ T`, counted with multiplicity over nonprincipal characters modulo
primes `r ≤ T`, by `A T ^ 4` for an absolute `A > 0`. When `σ < 1` and
`depth T σ ≤ log T / 1000`, `local_occupancy` bounds the number for the same character in each
separation class about any such zero by `H * depth T σ` for an absolute `H > 0`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open ComplexZeroCounts

/-- For a Dirichlet character `χ` of nonzero modulus, the zeros `s` of `L(s, χ)` with
`0 < re s < 1`, `σ ≤ re s` and `|im s| ≤ U`. -/
def lZeros {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (σ U : ℝ) : Set ℂ :=
  {s | σ ≤ s.re ∧ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ U ∧ χ.LFunction s = 0}

open scoped Classical in
/-- The number of zeros, with multiplicity, of the `L(s, χ)` with `χ` a nontrivial Dirichlet
character modulo `r`, with `0 < re s < 1`, `σ ≤ re s` and `|im s| ≤ U` (`0` for `r = 0`). -/
noncomputable def zeroCount (r : ℕ) (σ U : ℝ) : ℕ :=
  if h : r = 0 then 0 else
    haveI : NeZero r := ⟨h⟩
    ∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
      countWithMultiplicity χ.LFunction (lZeros χ σ U)

open Finset Real

/-- For every nonprincipal Dirichlet character `χ` of nonzero modulus and real `σ, T`,
the set `lZeros χ σ T` is finite. -/
lemma lZeros_finite {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    (hχ : χ ≠ 1) (σ T : ℝ) : (lZeros χ σ T).Finite := by
  have hn := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simp : 1 ≤ (1 : ℂ).re)
  have ha : AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall 1 (2 * (1 + |T|))) :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  apply (zeros_closedBall_finite (by positivity) ha hn).subset
  rintro z ⟨-, hp, hlt, hi, hz⟩
  refine ⟨?_, hz⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    abs_of_nonpos (sub_nonpos.mpr hlt.le)]
  linarith [le_abs_self T]

namespace Internal

/-- For real `T, σ`, the sum of `zeroCount r σ T` over primes `r ≤ T`, cast to `ℝ`. -/
noncomputable def totalZeros (T σ : ℝ) : ℝ :=
  ((∑ r ∈ (range (⌊T⌋₊ + 1)).filter Nat.Prime, zeroCount r σ T : ℕ) : ℝ)

/-- For real `T` and `σ ≥ 1`, `totalZeros T σ` is zero. -/
lemma totalZeros_vanish (T σ : ℝ) (hσ : 1 ≤ σ) : totalZeros T σ = 0 := by
  have hz {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) : lZeros χ σ T = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro z ⟨h, _, h', _⟩
    exact h'.not_ge (hσ.trans h)
  simp [totalZeros, zeroCount, hz, countWithMultiplicity]

open scoped Classical in
/-- The finite set of complex Dirichlet characters modulo `r : ℕ` other than `1`. -/
noncomputable def nonprincipal (r : ℕ) :=
  (@univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1

/-- Pairs of a prime `r ≤ T` and a nonprincipal complex Dirichlet character modulo `r`,
for a real bound `T`. -/
abbrev Family (T : ℝ) := Σ r : ↥(Nat.primesLE ⌊T⌋₊), ↥(nonprincipal r.val)

/-- The modulus of each member of `Family T` is prime. -/
lemma family_prime {T : ℝ} (i : Family T) : i.1.val.Prime :=
  Nat.prime_of_mem_primesLE i.1.property

/-- The character of each member of `Family T` is not the principal character. -/
lemma family_nontriv {T : ℝ} (i : Family T) : i.2.val ≠ 1 := by
  classical
  exact (mem_erase.mp i.2.property).1

/-- For `i : Family T` and real `σ`, the zeros `z` of its L-function with `0 < re z < 1`,
`σ ≤ re z` and `|im z| ≤ T`. -/
noncomputable def roots {T : ℝ} (i : Family T) (σ : ℝ) : Set ℂ :=
  have : NeZero i.1.val := ⟨(family_prime i).ne_zero⟩
  lZeros i.2.val σ T

/-- For `i : Family T` and `z : ℂ`, the analytic order of its L-function at `z`, converted to
a natural number with infinite order mapped to zero. -/
noncomputable def order {T : ℝ} (i : Family T) (z : ℂ) : ℕ :=
  have : NeZero i.1.val := ⟨(family_prime i).ne_zero⟩
  analyticOrderNatAt i.2.val.LFunction z

private lemma roots_finite {T : ℝ} (i : Family T) (σ : ℝ) : (roots i σ).Finite := by
  have : NeZero i.1.val := ⟨(family_prime i).ne_zero⟩
  exact lZeros_finite (family_nontriv i) σ T

-- Give each zero as many distinct indices as its analytic order.
/-- Triples of a member of `Family T`, a complex number and a natural number. -/
abbrev Event (T : ℝ) := Σ _ : Family T, Σ _ : ℂ, ℕ

private noncomputable def copies {T : ℝ} (i : Family T) (σ : ℝ) : Finset (Σ _ : ℂ, ℕ) :=
  (roots_finite i σ).toFinset.sigma fun z => range (order i z)

/-- For real `T, σ`, the finite set of triples `(i, z, j)` with `i : Family T`,
`z ∈ roots i σ` and `j : ℕ` strictly less than `order i z`. -/
@[no_expose] noncomputable def events (T σ : ℝ) : Finset (Event T) :=
  univ.sigma fun i => copies i σ

/-- For real `T, σ`, the cardinality of `events T σ` cast to `ℝ` equals `totalZeros T σ`. -/
lemma events_card (T σ : ℝ) : ((events T σ).card : ℝ) = totalZeros T σ := by
  classical
  unfold totalZeros
  congr 1
  change _ = ∑ r ∈ Nat.primesLE ⌊T⌋₊, zeroCount r σ T
  rw [events, card_sigma, Fintype.sum_sigma,
    ← sum_attach (Nat.primesLE ⌊T⌋₊) (fun r => zeroCount r σ T)]
  refine sum_congr rfl fun r _ => ?_
  have h : r.val ≠ 0 := (Nat.prime_of_mem_primesLE r.property).ne_zero
  have : NeZero r.val := ⟨h⟩
  rw [zeroCount, dite_eq_right h]
  change _ = ∑ χ ∈ nonprincipal r.val, countWithMultiplicity χ.LFunction (lZeros χ σ T)
  rw [← sum_attach (nonprincipal r.val)]
  refine sum_congr rfl fun χ _ => ?_
  let i : Family T := ⟨r, χ⟩
  change (copies i σ).card = ∑ᶠ z ∈ roots i σ, order i z
  rw [copies, card_sigma, finsum_mem_eq_finite_toFinset_sum _ (roots_finite i σ)]
  simp only [card_range]

private noncomputable def centre (t : ℝ) : ℂ := 1 + ((1 / 16 : ℝ) : ℂ) + Complex.I * t

private lemma centre_re (t : ℝ) : (centre t).re = 1 + 1 / 16 := by simp [centre]

private lemma centre_im (t : ℝ) : (centre t).im = t := by simp [centre]

private lemma disc_bound : ∃ A : ℝ, 0 < A ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ (r : ℕ) [NeZero r],
    (r : ℝ) ≤ T → ∀ (χ : DirichletCharacter ℂ r), χ ≠ 1 → ∀ t : ℝ, |t| ≤ T →
    ∀ s ∈ Metric.closedBall (centre t) 1,
      ‖χ.LFunction s‖ ≤ exp (A * log T) * ‖χ.LFunction (centre t)‖ := by
  obtain ⟨K, hK, hlow⟩ := centre_lower (show (1 : ℝ) < 1 + 1 / 16 by norm_num)
  have hk : 0 < K := by linarith
  refine ⟨2 * log (128 * K) + 2, by have := log_nonneg (show 1 ≤ 128 * K by linarith); linarith,
    fun {T} hT r _ hrT χ hχ t ht s hs => ?_⟩
  have ht0 : 0 < T := by linarith
  rw [Metric.mem_closedBall, dist_eq_norm] at hs
  have h₁ := (Complex.abs_re_le_norm (s - centre t)).trans hs
  have h₂ := (Complex.abs_im_le_norm (s - centre t)).trans hs
  rw [Complex.sub_re, centre_re] at h₁
  rw [Complex.sub_im, centre_im] at h₂
  have hσ : 1 / 16 ≤ s.re := by linarith [(abs_le.mp h₁).1]
  have hnorm : ‖s‖ ≤ 4 * T := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos (by linarith : 0 < s.re)]
    have hi := abs_sub_abs_le_abs_sub s.im t
    linarith [(abs_le.mp h₁).2]
  have hl : (1 : ℝ) / 2 ≤ log T := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hT]
  have h0 : 0 < s.re := by linarith
  rw [LFunction_eq_abelContinuation χ hχ h0]
  refine (norm_abelContinuation_le _ (norm_abelPartialSum_le χ hχ) h0).trans ?_
  calc
    _ ≤ (4 * T) * (2 * T) / (1 / 16) := by gcongr
    _ ≤ 128 * T ^ 2 * (K * ‖χ.LFunction (centre t)‖) := by
      linarith [mul_le_mul_of_nonneg_left (hlow r χ (centre t) (centre_re t)) (sq_nonneg T)]
    _ = exp (log (128 * K) + 2 * log T) * ‖χ.LFunction (centre t)‖ := by
      rw [exp_add, exp_log (by positivity), two_mul, exp_add, exp_log ht0]; ring
    _ ≤ _ := by
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left hl (Real.log_nonneg (show 1 ≤ 128 * K by linarith))]

private noncomputable def discZeros {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (t R : ℝ) := {z | z ∈ Metric.closedBall (centre t) R ∧ χ.LFunction z = 0}

private lemma disc_finite {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1)
    (t R : ℝ) (hR : 0 < R) : (discZeros χ t R).Finite := by
  have ha : AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall (centre t) (2 * R)) := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hn := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ)
    (show 1 ≤ (centre t).re by rw [centre_re]; norm_num)
  simpa only [discZeros, two_mul, add_self_div_two] using
    zeros_closedBall_finite (by positivity) ha hn

private lemma local_geometry {d t : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 1000)
    {z : ℂ} (h₁ : 1 - d ≤ z.re) (h₂ : z.re < 1) (h₃ : |z.im - t| ≤ d) :
    z ∈ Metric.closedBall (centre t) (1 / 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, centre_re, centre_im,
    abs_of_nonpos (show z.re - (1 + 1 / 16) ≤ 0 by linarith)]
  linarith

private lemma local_kernel {s z : ℂ} {d : ℝ} (hd : 0 < d) (hs : s.re = 1 + d)
    (hz : z.re < 1) (n : ℕ) :
    0 ≤ ((n : ℂ) / (s - z)).re ∧
      (1 - d ≤ z.re → |z.im - s.im| ≤ d → (n : ℝ) ≤ 5 * d * ((n : ℂ) / (s - z)).re) := by
  have hr : 0 < s.re - z.re := by linarith
  have hsq : 0 < (s.re - z.re) * (s.re - z.re) + (s.im - z.im) * (s.im - z.im) :=
    add_pos_of_pos_of_nonneg (mul_pos hr hr) (mul_self_nonneg _)
  simp only [Complex.div_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  refine ⟨by positivity, fun hx hy => ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ hsq, mul_left_comm (5 * d) (n : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := (abs_le.mp hy).1
  have h2 := (abs_le.mp hy).2
  nlinarith [mul_nonneg (show 0 ≤ 2 * d - (s.re - z.re) by linarith) hr.le,
    mul_nonneg (show 0 ≤ d + (s.im - z.im) by linarith)
      (show 0 ≤ d - (s.im - z.im) by linarith)]

private lemma local_disc_count : ∃ H : ℝ, 0 < H ∧ ∀ {T d : ℝ}, 2 ≤ T → 0 < d → d ≤ 1 / 1000 →
    1 ≤ d * log T → ∀ (r : ℕ) [NeZero r], (r : ℝ) ≤ T →
    ∀ (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1) (t : ℝ), |t| ≤ T →
    (∑ z ∈ (disc_finite hχ t (1 / 2) (by norm_num)).toFinset with
        1 - d ≤ z.re ∧ |z.im - t| ≤ d, ((analyticOrderAt χ.LFunction z).toNat : ℝ)) ≤
      H * (d * log T) := by
  obtain ⟨A, hA, hA'⟩ := disc_bound
  obtain ⟨C, hC, hC'⟩ := logDeriv_sub_sum_zeros_le
  obtain ⟨D, hD, hD'⟩ := logDeriv_LFunction_le
  refine ⟨5 * (C * A + D), by positivity, ?_⟩
  intro T d hT hd hd' hdt r _ hrT χ hχ t ht
  let s : ℂ := 1 + (d : ℂ) + Complex.I * t
  have hs : s.re = 1 + d := by simp [s]
  have hi : s.im = t := by simp [s]
  have hs0 : s ∈ Metric.closedBall (centre t) (1 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, centre_re, centre_im, hs, hi, sub_self, abs_zero,
      add_zero, abs_le]
    constructor <;> linarith
  have hn (z : ℂ) (hz : 1 ≤ z.re) := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hz
  have hmain := hC' χ.LFunction (centre t) 1 (exp (A * log T)) one_pos
    (fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z)
    (hn _ (by rw [centre_re]; norm_num)) (hA' hT r hrT χ hχ t ht) s hs0 (hn _ (by linarith))
  let S := (disc_finite hχ t (1 / 2) (by norm_num)).toFinset
  let W (z : ℂ) := ((analyticOrderAt χ.LFunction z).toNat : ℂ) / (s - z)
  rw [log_exp, div_one] at hmain
  change ‖deriv χ.LFunction s / χ.LFunction s - ∑ᶠ z ∈ discZeros χ t (1 / 2), W z‖ ≤ _ at hmain
  rw [finsum_mem_eq_finite_toFinset_sum W (disc_finite hχ t (1 / 2) (by norm_num))] at hmain
  have hsum : ‖∑ z ∈ S, W z‖ ≤ C * (A * log T) + D / d := by
    have h' := (hD' r χ s d hd (by linarith) hs).2
    rw [← norm_sub_rev] at hmain
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hmain h')
  have hz (z : ℂ) (h : z ∈ S) : z.re < 1 :=
    lt_of_not_ge fun h' => hn z h' ((Set.Finite.mem_toFinset _).mp h).2
  calc
    _ ≤ ∑ z ∈ S with 1 - d ≤ z.re ∧ |z.im - t| ≤ d, 5 * d * (W z).re := by
      refine sum_le_sum fun z h => ?_
      obtain ⟨hz', h1, h2⟩ := mem_filter.mp h
      exact (local_kernel hd hs (hz z hz') _).2 h1 (by rwa [hi])
    _ ≤ ∑ z ∈ S, 5 * d * (W z).re := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z h _ => ?_
      exact mul_nonneg (by positivity) (local_kernel hd hs (hz z h) _).1
    _ ≤ 5 * d * (C * (A * log T) + D / d) := by
      rw [← mul_sum, ← Complex.re_sum]
      exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hsum) (by positivity)
    _ ≤ _ := by
      have he : d * (D / d) = D := mul_div_cancel₀ _ hd.ne'
      linarith [mul_le_mul_of_nonneg_left hdt hD.le]

private lemma completed_order {r : ℕ} [NeZero r] (hr : r.Prime)
    {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1) {z : ℂ} (hz : 0 < z.re) :
    analyticOrderAt χ.LFunction z = analyticOrderAt χ.completedLFunction z := by
  have hu : (χ.gammaFactor z)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    rcases χ.even_or_odd with h | h
    · rw [h.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hz
    · rw [h.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hA : Differentiable ℂ (fun s => (χ.gammaFactor s)⁻¹) := by
    rcases χ.even_or_odd with h | h
    · simp_rw [h.gammaFactor_def]
      exact Complex.differentiable_Gammaℝ_inv
    · simp_rw [h.gammaFactor_def]
      exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  have he : χ.LFunction = χ.completedLFunction * (fun s => (χ.gammaFactor s)⁻¹) := by
    funext s
    rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inr hr.ne_one), Pi.mul_apply, div_eq_mul_inv]
  have hc := (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt z
  rw [he, analyticOrderAt_mul hc (hA.analyticAt z),
    (hA.analyticAt z).analyticOrderAt_eq_zero.mpr hu, add_zero]

private lemma reflect_order {r : ℕ} [NeZero r] (hr : r.Prime)
    {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1) {z : ℂ} (hz : 0 < z.re) (hz' : z.re < 1) :
    analyticOrderAt χ.LFunction z = analyticOrderAt χ⁻¹.LFunction (1 - z) := by
  have hprim := isPrimitive_of_prime_of_ne_one hr hχ
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne_zero
  let F (s : ℂ) := (r : ℂ) ^ (s - 1 / 2) * χ.rootNumber
  have hF : Differentiable ℂ F := by
    unfold F
    fun_prop (disch := exact hn)
  have hF₀ (s : ℂ) : F s ≠ 0 := mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hn)) (DirichletCharacter.rootNumber_ne_zero hprim)
  let g (s : ℂ) := 1 - s
  have hg : AnalyticAt ℂ g (1 - z) := by unfold g; fun_prop
  have hg' : deriv g (1 - z) ≠ 0 := by simp [g]
  have he : χ.completedLFunction ∘ g = F * χ⁻¹.completedLFunction :=
    funext hprim.completedLFunction_one_sub
  have H := analyticOrderAt_comp_of_deriv_ne_zero (f := χ.completedLFunction) hg hg'
  rw [he, analyticOrderAt_mul (hF.analyticAt _)
    ((DirichletCharacter.differentiable_completedLFunction (inv_ne_one.mpr hχ)).analyticAt _),
    (hF.analyticAt _).analyticOrderAt_eq_zero.mpr (hF₀ _), zero_add,
    show g (1 - z) = z by simp [g]] at H
  rw [completed_order hr hχ hz,
    completed_order hr (inv_ne_one.mpr hχ) (by simp; linarith : 0 < (1 - z).re)]
  exact H.symm

private lemma disc_count : ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ (r : ℕ) [NeZero r],
    (r : ℝ) ≤ T → ∀ (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1) (t : ℝ), |t| ≤ T →
    (∑ z ∈ (disc_finite hχ t (3 / 4) (by norm_num)).toFinset,
      ((analyticOrderAt χ.LFunction z).toNat : ℝ)) ≤ K * log T := by
  obtain ⟨A, hA, h⟩ := disc_bound
  have hc : 0 < log (1 / (3 / 4)) := log_pos (by norm_num)
  refine ⟨A / log (1 / (3 / 4)), by positivity, fun {T} hT r _ hrT χ hχ t ht => ?_⟩
  have hJ := zeroCount_closedBall_le_of_lt χ.LFunction (centre t) (3 / 4) 1 _ (by norm_num)
    (by norm_num) (fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z)
    (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by rw [centre_re]; norm_num))
    (h hT r hrT χ hχ t ht)
  rw [countWithMultiplicity, show {ρ | ρ ∈ Metric.closedBall (centre t) (3 / 4) ∧
      χ.LFunction ρ = 0} = discZeros χ t (3 / 4) from rfl,
    finsum_mem_eq_finite_toFinset_sum _ (disc_finite hχ t (3 / 4) (by norm_num)), Nat.cast_sum,
    log_exp] at hJ
  exact hJ.trans_eq (by ring)

private lemma right_count : ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ (r : ℕ) [NeZero r],
    (r : ℝ) ≤ T → ∀ (χ : DirichletCharacter ℂ r), χ ≠ 1 → ∀ Z : Finset ℂ,
    (∀ z ∈ Z, 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T) →
    (∑ z ∈ Z, ((analyticOrderAt χ.LFunction z).toNat : ℝ)) ≤ K * T ^ 2 := by
  classical
  obtain ⟨K, hK, hk⟩ := disc_count
  refine ⟨17 * K, by positivity, ?_⟩
  intro T hT r _ hrT χ hχ Z hz
  have ht : 0 < T := by linarith
  have hl := log_nonneg (show 1 ≤ T by linarith)
  let J := range (⌊16 * T⌋₊ + 1)
  let bin (z : ℂ) : ℕ := ⌊8 * (z.im + T)⌋₊
  have hbin (z) (h : z ∈ Z) : bin z ∈ J := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(abs_le.mp (hz z h).2.2).2]))
  rw [← sum_fiberwise_of_maps_to hbin]
  calc
    _ ≤ ∑ _k ∈ J, K * log T := by
      refine sum_le_sum fun k h => ?_
      let t := (k : ℝ) / 8 - T
      have hkt : (k : ℝ) ≤ 16 * T := (Nat.cast_le.mpr
        (Nat.le_of_lt_succ (mem_range.mp h))).trans (Nat.floor_le (by positivity))
      have hkt' : |t| ≤ T := by
        unfold t
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
      have hd := hk hT r hrT χ hχ t hkt'
      let D := (disc_finite hχ t (3 / 4) (by norm_num)).toFinset
      let Y := Z.filter (fun z => bin z = k)
      let F (z : ℂ) := ((analyticOrderAt χ.LFunction z).toNat : ℝ)
      calc
        _ = ∑ z ∈ Y.filter (fun z => χ.LFunction z = 0), F z := by
          symm
          refine sum_subset (filter_subset _ _) fun z hz' hn => ?_
          have hn' : χ.LFunction z ≠ 0 := fun h0 => hn (mem_filter.mpr ⟨hz', h0⟩)
          have ha := (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
          simp [F, ha.analyticOrderAt_eq_zero.mpr hn']
        _ ≤ ∑ z ∈ D, F z := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => Nat.cast_nonneg _)
          intro z h'
          obtain ⟨hY, hzero⟩ := mem_filter.mp h'
          obtain ⟨hZ, he⟩ := mem_filter.mp hY
          obtain ⟨h1, h2, h3⟩ := hz z hZ
          refine (Set.Finite.mem_toFinset _).mpr ⟨?_, hzero⟩
          have hb : (k : ℝ) ≤ 8 * (z.im + T) ∧ 8 * (z.im + T) < k + 1 := by
            rw [← he]
            exact ⟨Nat.floor_le (by linarith [(abs_le.mp h3).1]), Nat.lt_floor_add_one _⟩
          rw [Metric.mem_closedBall, dist_eq_norm]
          refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
          rw [Complex.sub_re, Complex.sub_im, centre_re, centre_im,
            abs_of_nonpos (show z.re - (1 + 1 / 16) ≤ 0 by linarith)]
          unfold t
          rw [abs_of_nonneg (show 0 ≤ z.im - ((k : ℝ) / 8 - T) by linarith)]
          linarith
        _ ≤ _ := hd
    _ ≤ 17 * T * (K * T) := by
      rw [sum_const, nsmul_eq_mul]
      have hJ : (J.card : ℝ) ≤ 17 * T := by
        rw [show J = range (⌊16 * T⌋₊ + 1) from rfl, card_range, Nat.cast_add, Nat.cast_one]
        linarith [Nat.floor_le (show 0 ≤ 16 * T by positivity)]
      exact mul_le_mul hJ (mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos ht]) hK.le)
        (by positivity) (by positivity)
    _ = _ := by ring

/-- There is an absolute `A > 0` such that `totalZeros T σ ≤ A T ^ 4` for every real
`T ≥ 2` and every real `σ`. -/
lemma totalZeros_crude : ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ,
    totalZeros T σ ≤ A * T ^ 4 := by
  classical
  obtain ⟨K, hK, hk⟩ := right_count
  refine ⟨4 * K, by positivity, fun T hT σ => ?_⟩
  have ht : 0 < T := by linarith
  have hc (i : Family T) : ((copies i σ).card : ℝ) ≤ 2 * K * T ^ 2 := by
    have hr := family_prime i
    have : NeZero i.1.val := ⟨hr.ne_zero⟩
    have hχ := family_nontriv i
    have hrT : (i.1.val : ℝ) ≤ T := by
      have h := Nat.le_of_mem_primesLE i.1.property
      exact (Nat.cast_le.mpr h).trans (Nat.floor_le ht.le)
    let Z := (roots_finite i σ).toFinset
    let P (z : ℂ) := 1 / 2 ≤ z.re
    let g (z : ℂ) := 1 - z
    have hz (z) (h : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T := by
      obtain ⟨-, h1, h2, h3, -⟩ := (roots_finite i σ).mem_toFinset.mp h
      exact ⟨h1, h2, h3⟩
    have hright := hk hT _ hrT i.2.val hχ (Z.filter P) (by
      intro z h
      obtain ⟨hZ, hp⟩ := mem_filter.mp h
      exact ⟨hp, (hz _ hZ).2.1.le, (hz _ hZ).2.2⟩)
    have hleft := hk hT _ hrT i.2.val⁻¹ (inv_ne_one.mpr hχ)
      ((Z.filter (fun z => ¬ P z)).image g) (by
        intro w h
        obtain ⟨z, h1, rfl⟩ := mem_image.mp h
        obtain ⟨hZ, hp⟩ := mem_filter.mp h1
        obtain ⟨ha, _, hc⟩ := hz _ hZ
        unfold P at hp
        simp only [g, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
          zero_sub, abs_neg]
        exact ⟨by linarith, by linarith, hc⟩)
    rw [sum_image (by intro a _ b _ e; exact sub_right_injective e)] at hleft
    rw [copies, card_sigma, Nat.cast_sum]
    simp only [card_range]
    rw [← sum_filter_add_sum_filter_not Z P, show 2 * K * T ^ 2 = K * T ^ 2 + K * T ^ 2 by ring]
    refine add_le_add hright (le_trans (le_of_eq ?_) hleft)
    refine sum_congr rfl fun z h => ?_
    obtain ⟨h1, h2, -⟩ := hz _ (mem_filter.mp h).1
    exact congrArg (fun e : ENat => (e.toNat : ℝ)) (reflect_order hr hχ h1 h2)
  have hf : (Fintype.card (Family T) : ℝ) ≤ 2 * T ^ 2 := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _i : ↥(Nat.primesLE ⌊T⌋₊), T := by
        refine sum_le_sum fun r _ => ?_
        have hr := (Nat.prime_of_mem_primesLE r.property)
        have : NeZero r.val := ⟨hr.ne_zero⟩
        rw [Fintype.card_coe]
        have h := Nat.le_of_mem_primesLE r.property
        refine le_trans (b := (r.val : ℝ)) (Nat.cast_le.mpr ?_)
          ((Nat.cast_le.mpr h).trans (Nat.floor_le ht.le))
        unfold nonprincipal
        refine (card_le_card (erase_subset _ _)).trans ?_
        rw [card_univ]
        exact (Nat.card_eq_fintype_card.symm.trans
          (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r.val)).le.trans
          (Nat.totient_le _)
      _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, sq, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ ht.le
        have h : (Nat.primesLE ⌊T⌋₊).card ≤ ⌊T⌋₊ + 1 := by
          rw [Nat.primesLE_eq_filter_range]
          exact (card_filter_le _ _).trans_eq (card_range _)
        have h' := Nat.cast_le (α := ℝ) |>.mpr h
        push_cast at h'
        linarith [Nat.floor_le ht.le]
  rw [← events_card, events, card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _i : Family T, 2 * K * T ^ 2 := sum_le_sum fun i _ => hc i
    _ ≤ 2 * T ^ 2 * (2 * K * T ^ 2) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by ring

-- The effective horizontal scale is at least 1/log T, even for σ arbitrarily near one.
/-- The quantity `1 + (1 - σ) log T` for real `T, σ`. -/
noncomputable def depth (T σ : ℝ) := 1 + (1 - σ) * log T

/-- For `i, j : Event T`, the natural floor of the absolute difference of the imaginary
parts of their complex coordinates times `log T`. -/
noncomputable def separation {T : ℝ} (i j : Event T) : ℕ :=
  ⌊|j.2.1.im - i.2.1.im| * log T⌋₊

/-- If `(i, z, j) ∈ events T σ`, then `z ∈ roots i σ` and `j < order i z`. -/
lemma event_mem {T σ : ℝ} {p : Event T} (hp : p ∈ events T σ) :
    p.2.1 ∈ roots p.1 σ ∧ p.2.2 < order p.1 p.2.1 := by
  simpa only [events, copies, mem_sigma, mem_univ, true_and, Set.Finite.mem_toFinset,
    mem_range] using hp

/-- The modulus of each member of `Family T` is at most `T`. -/
lemma family_le {T : ℝ} (i : Family T) : (i.1.val : ℝ) ≤ T := by
  have h : i.1.val ≤ ⌊T⌋₊ := Nat.le_of_mem_primesLE i.1.property
  have hT : 0 ≤ T := by
    by_contra! ht
    exact (family_prime i).pos.not_ge (h.trans_eq (Nat.floor_of_nonpos ht.le))
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hT)

private lemma count_slice {T σ : ℝ} (i : Family T) (u : Finset (Event T))
    (hu : u ⊆ events T σ) (hi : ∀ p ∈ u, p.1 = i) (Z : Finset ℂ)
    (hz : ∀ p ∈ u, p.2.1 ∈ Z) : (u.card : ℝ) ≤ ∑ z ∈ Z, (order i z : ℝ) := by
  have h : u.card ≤ (Z.sigma fun z => range (order i z)).card := by
    apply card_le_card_of_injOn (fun p : Event T => p.2)
    · intro p hp
      have hm := (event_mem (hu hp)).2
      rw [hi p hp] at hm
      exact mem_sigma.mpr ⟨hz p hp, mem_range.mpr hm⟩
    · rintro ⟨p, x⟩ hp ⟨q, y⟩ hq (hxy : x = y)
      have hp' : p = i := hi _ hp
      have hq' : q = i := hi _ hq
      simp [hp', hq', hxy]
  simp only [card_sigma, card_range] at h
  exact_mod_cast h

private lemma same_cluster : ∃ H : ℝ, 0 < H ∧ ∀ {T σ : ℝ}, 2 ≤ T → σ < 1 →
    depth T σ ≤ log T / 1000 → ∀ (i : Family T) (u : Finset (Event T)), u ⊆ events T σ →
    (∀ p ∈ u, p.1 = i) → (∀ p ∈ u, ∀ q ∈ u, |p.2.1.im - q.2.1.im| * log T ≤ 1) →
    (u.card : ℝ) ≤ H * depth T σ := by
  obtain ⟨H, hH, h⟩ := local_disc_count
  refine ⟨H, hH, ?_⟩
  intro T σ ht hσ hnear i u hu hi hdist
  have hlog := log_pos (show 1 < T by linarith)
  have h1 : 1 ≤ depth T σ := le_add_of_nonneg_right (mul_nonneg (by linarith) hlog.le)
  let d := depth T σ / log T
  have hd : 0 < d := div_pos (by linarith) hlog
  have hd' : d ≤ 1 / 1000 := (div_le_iff₀ hlog).mpr (by linarith)
  have hdlog : d * log T = depth T σ := div_mul_cancel₀ _ hlog.ne'
  have hσd : 1 - d ≤ σ := by
    apply le_of_mul_le_mul_right _ hlog
    unfold depth at hdlog
    linarith
  rcases u.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp only [card_empty, Nat.cast_zero]; exact mul_nonneg hH.le (by linarith)
  have : NeZero i.1.val := ⟨(family_prime i).ne_zero⟩
  have hroot (p) (hp : p ∈ u) : p.2.1 ∈ lZeros i.2.val σ T := by
    have e := (event_mem (hu hp)).1
    rw [hi p hp] at e
    exact e
  have hb := h ht hd hd' (hdlog.symm ▸ h1) i.1.val (family_le i)
    i.2.val (family_nontriv i) q.2.1.im (hroot q hq).2.2.2.1
  rw [hdlog] at hb
  refine (count_slice i u hu hi _ ?_).trans hb
  intro p hp
  obtain ⟨hre, _, hlt, _, he⟩ := hroot p hp
  have him : |p.2.1.im - q.2.1.im| ≤ d := by
    apply le_of_mul_le_mul_right _ hlog
    rw [hdlog]
    exact (hdist p hp q hq).trans h1
  exact mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
    ⟨local_geometry hd hd' (hσd.trans hre) hlt him, he⟩, hσd.trans hre, him⟩

-- Each distance shell can meet two intervals of length 1 / log T.
open scoped Classical in
/-- There is an absolute `H > 0` such that for all real `T ≥ 2` and `σ < 1` with
`depth T σ ≤ log T / 1000`, every `i ∈ events T σ` and every natural `k`, at most
`H * depth T σ` elements `j ∈ events T σ` have `j.1 = i.1` and `separation i j = k`. -/
lemma local_occupancy : ∃ H : ℝ, 0 < H ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, σ < 1 →
    depth T σ ≤ log T / 1000 → ∀ i ∈ events T σ, ∀ k : ℕ,
      ((((events T σ).filter fun j : Event T => j.1 = i.1).filter
        (fun j => separation i j = k)).card : ℝ) ≤ H * depth T σ := by
  obtain ⟨H, hH, h⟩ := same_cluster
  refine ⟨2 * H, by positivity, fun T ht σ hσ hnear i _ k => ?_⟩
  let S := ((events T σ).filter fun j : Event T => j.1 = i.1).filter fun j => separation i j = k
  let P (j : Event T) := i.2.1.im ≤ j.2.1.im
  have hg (p) (hp : p ∈ S) : (k : ℝ) ≤ |p.2.1.im - i.2.1.im| * log T ∧
      |p.2.1.im - i.2.1.im| * log T < k + 1 := by
    rw [← (mem_filter.mp hp).2]
    exact ⟨Nat.floor_le (mul_nonneg (abs_nonneg _) (log_nonneg (by linarith))),
      Nat.lt_floor_add_one _⟩
  have side (u : Finset (Event T)) (hu : u ⊆ S)
      (hs : ∀ p ∈ u, ∀ q ∈ u, P p ↔ P q) : (u.card : ℝ) ≤ H * depth T σ := by
    refine h ht hσ hnear i.1 u (fun p hp => (mem_filter.mp (mem_filter.mp (hu hp)).1).1)
      (fun p hp => (mem_filter.mp (mem_filter.mp (hu hp)).1).2) ?_
    intro p hp q hq
    have hp' := hg _ (hu hp)
    have hq' := hg _ (hu hq)
    have hh := hs p hp q hq
    unfold P at hh
    by_cases e : i.2.1.im ≤ p.2.1.im
    · rw [abs_of_nonneg (sub_nonneg.mpr e)] at hp'
      rw [abs_of_nonneg (sub_nonneg.mpr (hh.mp e))] at hq'
      cases le_total p.2.1.im q.2.1.im with
      | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
      | inr h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge e))] at hp'
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (mt hh.mpr e)))] at hq'
      cases le_total p.2.1.im q.2.1.im with
      | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
      | inr h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have ha := side (S.filter P) (filter_subset _ _) fun p hp q hq =>
    iff_of_true (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have hb := side (S.filter (fun j => ¬P j)) (filter_subset _ _) fun p hp q hq =>
    iff_of_false (mem_filter.mp hp).2 (mem_filter.mp hq).2
  change (S.card : ℝ) ≤ _
  rw [← card_filter_add_card_filter_not P, Nat.cast_add]
  linarith

end Internal

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
