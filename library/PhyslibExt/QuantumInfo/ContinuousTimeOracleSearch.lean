/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Continuous-time search with a rank-one oracle

Unit-strength Hamiltonian search achieves certainty in time proportional to the square root of
the number of labels, and no common time-dependent driver can improve the order for exact search.

## i. Overview

There is one unknown marked label $w$ among $N\ge1$ orthonormal basis states. When the oracle
is active, it adds $P_w=|w\rangle\langle w|$ to the Hamiltonian. For the uniform ket $s$, the
constant driver $|s\rangle\langle s|$ lets the system reach $w$ with certainty at time
$\pi\sqrt N/2$. The complex marked amplitude includes the global dynamical phase.

For the converse the driver can vary with time and need not obey a norm bound, but is the
same for all marks. Given normalized trajectories on $[0,T]$ solving the marked and unmarked
Schrödinger equations from a common initial state, success with probability one for every mark
implies $T\ge\sqrt N-1$. The Hilbert space consists of the $N$ labels, with no ancillary system.
Existence of a time-dependent propagator is not part of the statement.

## ii. Key results

* `ContinuousTimeSearch.success_probability` and `ContinuousTimeSearch.certain_at` give the
  exact time-dependent probability and a time of certainty for the explicit constant driver.
* `ContinuousTimeSearch.exact_search_time` proves the lower bound for arbitrary common drivers
  and exact computational-basis success, without prescribing any output phase.

## iii. Table of contents

* A. Oracle and explicit search evolution
* B. Evolution in the two spectral modes
* C. Speed of separation from a reference trajectory
* D. Success probabilities and the time bound

## iv. References

E. Farhi and S. Gutmann, *Analog analogue of a digital quantum computation*, Phys. Rev. A
57 (1998), no. 4, 2403–2406, [DOI](https://doi.org/10.1103/PhysRevA.57.2403), read in
[arXiv:quant-ph/9612026v1](https://arxiv.org/pdf/quant-ph/9612026v1), (2)–(5), p. 2;
(6)–(12), p. 3; (13)–(19), p. 4; and (20)–(22) and (A3), p. 5. They give the explicit evolution and
probability and compare the driven oracle trajectories with a reference trajectory. Their
bound (22) uses the separation parameter in (17); the exact-search bound $\sqrt N-1$ under
unit-strength marked projectors is proved here. They describe the argument as an analogue of
the oracle proof of Bennett, Bernstein, Brassard and Vazirani [3]; [3] was not consulted here.
Units take $\hbar=1$.
-/

@[expose] public section

noncomputable section

open Finset Complex InnerProductSpace NormedSpace
open scoped ComplexConjugate

namespace ContinuousTimeSearch

/-! ## A. Oracle and explicit search evolution -/

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Complex Hilbert space on the labels. -/
private abbrev V (J : Type*) :=
  EuclideanSpace ℂ J

/-- Complex linear operators on the label space. -/
@[nolint unusedArguments]
private abbrev Op (J : Type*) [Fintype J] :=
  V J →L[ℂ] V J

/-- Computational basis ket for a single label. -/
private def ket (w : J) : V J :=
  EuclideanSpace.single w 1

/-- **The unit-strength mark oracle.** The hidden label $w$ contributes the rank-one
Hamiltonian $|w\rangle\langle w|$. On a ket it keeps the $w$ coordinate and sets all other
coordinates to zero. The same energy scale is used for every label.

Source: E. Farhi and S. Gutmann, *Analog analogue of a digital quantum computation*, Phys. Rev. A
57 (1998), no. 4, 2403–2406, [DOI](https://doi.org/10.1103/PhysRevA.57.2403), read in
[arXiv:quant-ph/9612026v1, (2), p. 2](https://arxiv.org/pdf/quant-ph/9612026v1#page=2). -/
def oracle (w : J) : EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J :=
  rankOne ℂ (EuclideanSpace.single w 1) (EuclideanSpace.single w 1)

/-- Positive square-root time scale when the label type is nonempty. -/
private def root (J : Type*) [Fintype J] :=
  Real.sqrt (Fintype.card J)

/-- Real overlap of a basis ket with the uniform initial ket. -/
private def amp (J : Type*) [Fintype J] : ℝ :=
  (root J)⁻¹

/-- **Uniform initial ket.** On $N\ge1$ basis labels each amplitude is the same positive
real $1/\sqrt N$, independently of which label is marked.

Source: E. Farhi and S. Gutmann, *Analog analogue of a digital quantum computation*, Phys. Rev. A
57 (1998), no. 4, 2403–2406, [DOI](https://doi.org/10.1103/PhysRevA.57.2403), read in
[arXiv:quant-ph/9612026v1, (A3), p. 5](https://arxiv.org/pdf/quant-ph/9612026v1#page=5).
The paper writes the uniform ket explicitly in its appendix on discrete search. -/
def uniformState (J : Type*) [Fintype J] : EuclideanSpace ℂ J :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt (Fintype.card J))⁻¹ : ℝ) : ℂ)

/-- Sum of the oracle projector and the fixed uniform-state projector. -/
private def H (w : J) :=
  oracle w + rankOne ℂ (uniformState J) (uniformState J)

/-- **State of the explicit Hamiltonian search.** Starting in the uniform ket $s$, evolve for
real time $t$ under $H=|w\rangle\langle w|+|s\rangle\langle s|$. The state is the operator
exponential $e^{-itH}s$, with $\hbar=1$ and unit oracle strength.

Source: E. Farhi and S. Gutmann, *Analog analogue of a digital quantum computation*, Phys. Rev. A
57 (1998), no. 4, 2403–2406, [DOI](https://doi.org/10.1103/PhysRevA.57.2403), read in
[arXiv:quant-ph/9612026v1, (2)–(5), p. 2](https://arxiv.org/pdf/quant-ph/9612026v1#page=2).
The input in (3) can be any fixed normalized ket; here it is the uniform ket (A3), p. 5. -/
def searchState (w : J) (t : ℝ) : EuclideanSpace ℂ J :=
  NormedSpace.exp ((-(t : ℂ) * Complex.I) • (oracle w + rankOne ℂ (uniformState J)
    (uniformState J))) (uniformState J)

/-! ## B. Evolution in the two spectral modes -/

omit [DecidableEq J] in
private lemma root_sq : root J ^ 2 = (Fintype.card J : ℝ) :=
  Real.sq_sqrt (by positivity)

omit [DecidableEq J] in
private lemma root_pos [Nonempty J] : 0 < root J :=
  Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)

omit [DecidableEq J] in
private lemma s_norm [Nonempty J] : ‖uniformState J‖ = 1 := by
  have h := EuclideanSpace.norm_sq_eq (uniformState J)
  rw [show (∑ i : J, ‖uniformState J i‖ ^ 2) = (Fintype.card J : ℝ) * (amp J) ^ 2 by
      simp [uniformState, amp, Complex.norm_real, Real.norm_eq_abs, root,
        abs_of_nonneg (Real.sqrt_nonneg _)]] at h
  have h2 : (Fintype.card J : ℝ) * (amp J) ^ 2 = 1 := by
    rw [← root_sq]; unfold amp
    field_simp [(root_pos (J := J)).ne']
  nlinarith [norm_nonneg (uniformState J)]

private lemma eval_o (w : J) (v : V J) : oracle w v = v w • ket w := by
  simp [oracle, ket, EuclideanSpace.inner_single_left]

private lemma eval_ss [Nonempty J] (w : J) :
    H w (uniformState J) = uniformState J + (amp J : ℂ) • ket w := by
  change oracle w (uniformState J) +
    rankOne ℂ (uniformState J) (uniformState J) (uniformState J) = _
  rw [eval_o, rankOne_apply, inner_self_eq_norm_sq_to_K, s_norm]
  simp [add_comm, uniformState, amp, root]

private lemma eval_ww (w : J) : H w (ket w) = ket w + (amp J : ℂ) • uniformState J := by
  change oracle w (ket w) + rankOne ℂ (uniformState J) (uniformState J) (ket w) = _
  rw [eval_o, rankOne_apply]
  simp [ket, EuclideanSpace.inner_single_right, uniformState, amp, root]

omit [DecidableEq J] in
private lemma eig_exp (A : Op J) (v : V J) (c : ℂ) (h : A v = c • v) :
    NormedSpace.exp A v = Complex.exp c • v := by
  have pw (k : ℕ) : (A ^ k) v = c ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
  let ev : Op J →L[ℂ] V J := ContinuousLinearMap.apply ℂ (V J) v
  have e1 :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map ev.toLinearMap.toAddMonoidHom
      ev.continuous
  have e2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const v
  change HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (A ^ k) v) (NormedSpace.exp A v) at e1
  simp_rw [pw, smul_smul] at e1; rw [Complex.exp_eq_exp_ℂ]; exact e1.unique e2

-- Diagonalize on the two vectors s+w and s−w. At dimension one the second is zero,
-- which still satisfies the eigenvector equation needed by the exponential series.
private lemma modes [Nonempty J] (w : J) (t : ℝ) :
    let U := NormedSpace.exp ((-(t : ℂ) * Complex.I) • H w)
    let α : ℂ := (amp J : ℂ)
    U (uniformState J + ket w) =
      Complex.exp ((-(t : ℂ) * Complex.I) * (1 + α)) • (uniformState J + ket w) ∧
      U (uniformState J - ket w) =
        Complex.exp ((-(t : ℂ) * Complex.I) * (1 - α)) • (uniformState J - ket w) := by
  intro U α; constructor
  · apply eig_exp; change (-(t : ℂ) * Complex.I) • H w (uniformState J + ket w) = _
    rw [map_add, eval_ss, eval_ww, ← smul_smul (-(t : ℂ) * Complex.I)]; congr 1
    simp [add_smul, smul_add, α]; abel
  · apply eig_exp; change (-(t : ℂ) * Complex.I) • H w (uniformState J - ket w) = _
    rw [map_sub, eval_ss, eval_ww, ← smul_smul (-(t : ℂ) * Complex.I)]; congr 1
    simp [sub_smul, smul_sub, α]; abel

private lemma formula [Nonempty J] (w : J) (t : ℝ) :
    searchState w t w =
      Complex.exp (-(t : ℂ) * Complex.I) *
        ((amp J : ℂ) * (Real.cos (t * amp J) : ℂ) -
          Complex.I * (Real.sin (t * amp J) : ℂ)) := by
  let U := NormedSpace.exp ((-(t : ℂ) * Complex.I) • H w)
  have h := modes w t; obtain ⟨p, m⟩ := h; rw [map_add] at p; rw [map_sub] at m
  have hp := congrArg (fun v : V J ↦ v w) p; have hm := congrArg (fun v : V J ↦ v w) m
  change searchState w t w + U (ket w) w = _ * ((uniformState J + ket w) w) at hp
  change searchState w t w - U (ket w) w = _ * ((uniformState J - ket w) w) at hm
  have hplus :
    (-(t : ℂ) * Complex.I) * (1 + (amp J : ℂ)) =
      -(t : ℂ) * Complex.I + ((-(t * amp J) : ℝ) : ℂ) * Complex.I :=
    by push_cast; ring
  have hminus :
    (-(t : ℂ) * Complex.I) * (1 - (amp J : ℂ)) =
      -(t : ℂ) * Complex.I + ((t * amp J : ℝ) : ℂ) * Complex.I :=
    by push_cast; ring
  rw [hplus, Complex.exp_add, Complex.exp_ofReal_mul_I] at hp
  rw [hminus, Complex.exp_add, Complex.exp_ofReal_mul_I] at hm
  simp only [uniformState, ket, PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply, ite_true,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] at hp hm
  simp only [amp, root, Complex.ofReal_inv] at *
  linear_combination (hp + hm) / 2

private lemma prob [Nonempty J] (w : J) (t : ℝ) :
    ‖searchState w t w‖ ^ 2 =
      Real.sin (t * amp J) ^ 2 + amp J ^ 2 * Real.cos (t * amp J) ^ 2 := by
  rw [formula, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.mul_re, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-! ## C. Speed of separation from a reference trajectory -/

/-- Oracle contribution to the real derivative of one squared trajectory distance. -/
private def term (w : J) (v q : V J) : ℝ :=
  -2 * ((v w) * conj (q w)).im

omit [DecidableEq J] in
private lemma real_self (A : Op J) (h : A.toLinearMap.IsSymmetric) (v : V J) :
    (inner ℂ v (A v)).im = 0 := by
  have hh := congrArg Complex.im (inner_conj_symm (A v) v)
  have he : inner ℂ (A v) v = inner ℂ v (A v) := h v v
  simp only [Complex.conj_im, he] at hh; linarith

-- Only the oracle contributes to the real derivative: the driver is Hermitian.
private lemma term_deriv (w : J) (A : Op J) (hA : A.toLinearMap.IsSymmetric) (v q : ℝ → V J)
    {t : ℝ} {K : Set ℝ} (hv : HasDerivWithinAt v (-Complex.I • ((A + oracle w) (v t))) K t)
    (hq : HasDerivWithinAt q (-Complex.I • (A (q t))) K t) :
    HasDerivWithinAt (fun u ↦ ‖v u - q u‖ ^ 2) (term w (v t) (q t)) K t := by
  let := InnerProductSpace.rclikeToReal ℂ (V J)
  have hd := (hv.sub hq).norm_sq; convert hd using 1
  change
    _ =
      2 *
        (inner ℂ (v t - q t)
            ((-Complex.I) • ((A + oracle w) (v t)) - (-Complex.I) • (A (q t)))).re
  have splitD :
    (-Complex.I) • ((A + oracle w) (v t)) - (-Complex.I) • (A (q t)) =
      (-Complex.I) • (A (v t - q t)) + (-Complex.I) • (oracle w (v t)) :=
    by rw [map_sub, smul_sub, add_apply, smul_add]; abel
  rw [splitD, inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re, eval_o,
    inner_smul_right]
  unfold ket; rw [EuclideanSpace.inner_single_right]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, real_self A hA, term, PiLp.sub_apply, Complex.sub_im, Complex.sub_re,
    Complex.conj_im, Complex.conj_re, one_mul]
  ring

omit [DecidableEq J] in
private lemma term_bound (w : J) (v q : V J) (hv : ‖v‖ = 1) : ‖term w v q‖ ≤ 2 * ‖q w‖ := by
  have h := PiLp.norm_apply_le v w; rw [hv] at h
  rw [term, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * ‖v w * conj (q w)‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)
    _ ≤ _ := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (norm_nonneg (q w))]

omit [DecidableEq J] in
private lemma norm_one_l1 (q : V J) (hq : ‖q‖ = 1) : ∑ w, ‖q w‖ ≤ root J := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : J ↦ (1 : ℝ)) (fun w ↦ ‖q w‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← EuclideanSpace.norm_sq_eq, hq] at h
  nlinarith [root_sq (J := J), show 0 ≤ root J from Real.sqrt_nonneg _]

private lemma exact_ket (w : J) (v : V J) (hv : ‖v‖ = 1) (hw : ‖v w‖ = 1) :
    v = EuclideanSpace.single w (v w) := by
  apply sub_eq_zero.mp; apply norm_eq_zero.mp
  have hh := norm_sub_sq (𝕜 := ℂ) v (EuclideanSpace.single w (v w))
  rw [hv, PiLp.norm_single, hw, EuclideanSpace.inner_single_right, Complex.mul_conj'] at hh
  simp [hw] at hh; nlinarith [norm_nonneg (v - EuclideanSpace.single w (v w))]

omit [DecidableEq J] in
private lemma end_dist (w : J) (v q : V J) (hv : ‖v‖ = 1) (hq : ‖q‖ = 1) (hw : ‖v w‖ = 1) :
    2 - 2 * ‖q w‖ ≤ ‖v - q‖ ^ 2 := by
  classical
  rw [norm_sub_sq (𝕜 := ℂ), hv, hq]; have eq := exact_ket w v hv hw
  have h : (inner ℂ v q).re ≤ ‖q w‖ := by
    conv_lhs => enter [1, 2]; rw [eq]
    rw [EuclideanSpace.inner_single_left]
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj, hw, one_mul])
  change _ ≤ 1 ^ 2 - 2 * (inner ℂ v q).re + 1 ^ 2; linarith

open Set in
private lemma speed [Nonempty J] {T : ℝ} (hT : 0 ≤ T) (D : ℝ → Op J) (v : J → ℝ → V J)
    (q : ℝ → V J) (hD : ∀ t ∈ Icc 0 T, (D t).toLinearMap.IsSymmetric)
    (init : ∀ w, v w 0 = q 0) (nv : ∀ w t, t ∈ Icc 0 T → ‖v w t‖ = 1)
    (nq : ∀ t ∈ Icc 0 T, ‖q t‖ = 1)
    (hv :
      ∀ w t,
        t ∈ Icc 0 T →
          HasDerivWithinAt (v w) (-Complex.I • ((D t + oracle w) (v w t))) (Icc 0 T) t)
    (hq : ∀ t ∈ Icc 0 T, HasDerivWithinAt q (-Complex.I • (D t (q t))) (Icc 0 T) t)
    (success : ∀ w, ‖v w T w‖ = 1) : root J - 1 ≤ T := by
  let L := fun t ↦ ∑ w, ‖v w t - q t‖ ^ 2; let d := fun t ↦ ∑ w, term w (v w t) (q t)
  have deriv (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt L (d t) (Icc 0 T) t :=
    HasDerivWithinAt.fun_sum fun w _ ↦
      term_deriv w (D t) (hD t ht) (v w) q (hv w t ht) (hq t ht)
  have bound (t : ℝ) (ht : t ∈ Ico 0 T) : ‖d t‖ ≤ 2 * root J := by
    have h := Ico_subset_Icc_self ht
    calc
      ‖d t‖ ≤ ∑ w, ‖term w (v w t) (q t)‖ := norm_sum_le ..
      _ ≤ ∑ w, 2 * ‖q t w‖ := (Finset.sum_le_sum fun w _ ↦ term_bound w _ _ (nv w t h))
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact norm_one_l1 _ (nq t h)
  have eT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have upper := norm_image_sub_le_of_norm_deriv_le_segment' deriv bound T eT
  have z : L 0 = 0 := by simp [L, init]
  rw [z, sub_zero, sub_zero, Real.norm_eq_abs] at upper
  -- Unit success forces a single occupied coordinate, but does not fix its phase.
  have lo :=
    Finset.sum_le_sum (s := univ) fun w _ ↦
      end_dist w (v w T) (q T) (nv w T eT) (nq T eT) (success w)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at lo
  have hh : (Fintype.card J : ℝ) * 2 - 2 * root J ≤ 2 * root J * T := by
    calc
      _ ≤ (Fintype.card J : ℝ) * 2 - 2 * ∑ w, ‖q T w‖ :=
        sub_le_sub_left
          (mul_le_mul_of_nonneg_left (norm_one_l1 _ (nq T eT)) (by norm_num : (0 : ℝ) ≤ 2)) _
      _ ≤ L T := lo
      _ ≤ _ := (le_abs_self _).trans upper
  apply le_of_not_gt; intro h'; have := mul_lt_mul_of_pos_left h' (root_pos (J := J))
  nlinarith [root_sq (J := J)]

/-! ## D. Success probabilities and the time bound -/

/-- **Complex amplitude on the marked label.** For $N\ge1$ labels let $x=1/\sqrt N$.
Starting in the uniform ket and driving the unit-strength mark projector with the uniform
projector, the marked amplitude at real time $t$ is
$e^{-it}(x\cos(xt)-i\sin(xt))$. No independence of the two projectors is required when $N=1$.

Source: E. Farhi and S. Gutmann, *Analog analogue of a digital quantum computation*, Phys. Rev. A
57 (1998), no. 4, 2403–2406, [DOI](https://doi.org/10.1103/PhysRevA.57.2403), read in
[arXiv:quant-ph/9612026v1, (6)–(12), p. 3](https://arxiv.org/pdf/quant-ph/9612026v1#page=3).
Their expressions use initial overlap $x$ and energy $E$; here $x=1/\sqrt N$ and $E=1$. -/
theorem marked_amplitude [Nonempty J] (w : J) (t : ℝ) :
    let x := (Real.sqrt (Fintype.card J))⁻¹
    searchState w t w = Complex.exp (-(t : ℂ) * Complex.I) *
      ((x : ℂ) * (Real.cos (t * x) : ℂ) - Complex.I * (Real.sin (t * x) : ℂ)) := by
  exact formula w t

/-- **Probability of finding the marked label at any time.** For $N\ge1$ labels the Born
probability in the uniform-start Hamiltonian search is
$\sin^2(t/\sqrt N)+\cos^2(t/\sqrt N)/N$. Both the oracle and the uniform driving projector
have strength one, and the time is real.

Source: E. Farhi and S. Gutmann, *Analog analogue of a digital quantum computation*, Phys. Rev. A
57 (1998), no. 4, 2403–2406, [DOI](https://doi.org/10.1103/PhysRevA.57.2403), read in
[arXiv:quant-ph/9612026v1, (6)–(12), p. 3](https://arxiv.org/pdf/quant-ph/9612026v1#page=3).
Their expressions use initial overlap $x$ and energy $E$; here $x=1/\sqrt N$ and $E=1$. -/
theorem success_probability [Nonempty J] (w : J) (t : ℝ) :
    ‖searchState w t w‖ ^ 2 = Real.sin (t / Real.sqrt (Fintype.card J)) ^ 2 +
      Real.cos (t / Real.sqrt (Fintype.card J)) ^ 2 / Fintype.card J := by
  rw [prob]; change _ = Real.sin (t / root J) ^ 2 + Real.cos (t / root J) ^ 2 / Fintype.card J
  rw [div_eq_mul_inv t, ← root_sq (J := J), div_eq_mul_inv]; simp only [amp, inv_pow]; ring

/-- **A time of certain search.** Measuring in the label basis at $t=\pi\sqrt N/2$ finds
the unknown mark with probability one for the specified uniform initial state and constant
driver. No minimal-time assertion about this driver is made for the singleton problem.

Source: E. Farhi and S. Gutmann, *Analog analogue of a digital quantum computation*, Phys. Rev. A
57 (1998), no. 4, 2403–2406, [DOI](https://doi.org/10.1103/PhysRevA.57.2403), read in
[arXiv:quant-ph/9612026v1, (6)–(12), p. 3](https://arxiv.org/pdf/quant-ph/9612026v1#page=3).
Their expressions use initial overlap $x$ and energy $E$; here $x=1/\sqrt N$ and $E=1$. -/
theorem certain_at [Nonempty J] (w : J) :
    ‖searchState w (Real.pi * Real.sqrt (Fintype.card J) / 2) w‖ ^ 2 = 1 := by
  rw [success_probability]
  have ht : Real.pi * root J / 2 / root J = Real.pi / 2 := by field_simp [(root_pos (J := J)).ne']
  change Real.sin (Real.pi * root J / 2 / root J) ^ 2 +
    Real.cos (Real.pi * root J / 2 / root J) ^ 2 / Fintype.card J = 1
  rw [ht, Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num

open Set in
/-- **Time needed by any exact unit-strength Hamiltonian search.** There are $N\ge1$ labels.
On $[0,T]$, let $D(t)$ be a common Hermitian driver. Suppose the given normalized trajectories
$\psi_w$ and $\phi$ start at the same ket and satisfy
$i\psi'_w=(D(t)+|w\rangle\langle w|)\psi_w$ and $i\phi'=D(t)\phi$. Their derivatives are
within the interval, and no norm bound is imposed on $D(t)$. If for every mark $w$ the final
amplitude $\langle w|\psi_w(T)\rangle$ has modulus one, then $T\ge\sqrt N-1$. The final
phase may depend on $w$. This compares trajectories on the label Hilbert space itself, not on
a larger system with ancillary registers, and does not construct a time-ordered exponential.

Source: E. Farhi and S. Gutmann, *Analog analogue of a digital quantum computation*, Phys. Rev. A
57 (1998), no. 4, 2403–2406, [DOI](https://doi.org/10.1103/PhysRevA.57.2403), read in
[arXiv:quant-ph/9612026v1, (13)–(19), p. 4](https://arxiv.org/pdf/quant-ph/9612026v1#page=4),
and (20)–(22), p. 5.
The authors bound the growth of the summed squared distance from the reference trajectory and
credit Bennett, Bernstein, Brassard and Vazirani [3] for the oracle proof they adapt; [3] was
not consulted here. Their (17) prescribes a separation. The bound $\sqrt N-1$ using exact success
up to phase is proved here. -/
theorem exact_search_time [Nonempty J] {T : ℝ} (hT : 0 ≤ T)
    (D : ℝ → (EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J))
    (ψ : J → ℝ → EuclideanSpace ℂ J) (φ : ℝ → EuclideanSpace ℂ J)
    (hD : ∀ t ∈ Icc 0 T, (D t).toLinearMap.IsSymmetric) (init : ∀ w, ψ w 0 = φ 0)
    (nψ : ∀ w t, t ∈ Icc 0 T → ‖ψ w t‖ = 1) (nφ : ∀ t ∈ Icc 0 T, ‖φ t‖ = 1)
    (hψ : ∀ w t, t ∈ Icc 0 T → HasDerivWithinAt (ψ w)
      (-Complex.I • ((D t + oracle w) (ψ w t))) (Icc 0 T) t)
    (hφ : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (-Complex.I • D t (φ t)) (Icc 0 T) t)
    (success : ∀ w, ‖ψ w T w‖ = 1) : Real.sqrt (Fintype.card J) - 1 ≤ T := by
  exact speed hT D ψ φ hD init nψ nφ hψ hφ success

end ContinuousTimeSearch
