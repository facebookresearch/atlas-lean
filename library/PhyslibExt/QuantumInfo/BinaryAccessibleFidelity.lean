/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.AccessibleFidelity
public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Pure.Qubit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Accessible fidelity of two equally likely qubit states

A receiver measures one qubit and sends only a classical outcome for use in preparing a new qubit.

## i. Overview

The input is one of two known pure states, each with probability one half. A protocol uses an
arbitrary finite POVM followed by an arbitrary, possibly mixed, replacement state for each
outcome. The score is the mean fidelity of the replacement with the actual pure input. It is
not the probability of identifying the input. If $s$ is the magnitude of the input overlap, the
greatest score is $(1+\sqrt{1-s^2+s^4})/2$. Both orthogonal inputs and identical rays give one.

## ii. Key results

* `PhyslibExt.QuantumInfo.AccessibleFidelity.meanFidelity` scores a measurement and replacement
  rule for the uniform binary ensemble.
* `BinaryAccessibleFidelity.fidelity_bound` bounds every such protocol, without restrictions on
  the number of outcomes, the ranks of the effects or the purities of the replacements.
* `BinaryAccessibleFidelity.accessible_fidelity` gives the maximum and a single binary measurement
  that attains it with pure replacements and also maximizes correct discrimination.

## iii. Table of contents

* A. Qubit matrix coordinates
* B. The affine bound in the plane of the two inputs
* C. Summing the Born scores of an arbitrary protocol
* D. A binary measurement with optimal replacements
* E. Sharp fidelity and minimum-error discrimination

## iv. References

C. A. Fuchs and M. Sasaki, *Squeezing Quantum Information through a Classical Channel: Measuring
the “Quantumness” of a Set of Quantum States*,
[arXiv:quant-ph/0302092v3](https://arxiv.org/abs/quant-ph/0302092),
(6)–(10), p. 5; (15)–(16), p. 7; §4.1, (32)–(38), p. 10, (40)–(56), pp. 11–12, and
(69)–(76), p. 14. They give the general binary-prior result and identify the equal-prior case
and the Helstrom measurement. They note that (73) had been assumed without proof in Fuchs [5];
that earlier work was not consulted here. This module treats only equal priors, with arbitrary
complex qubit inputs. Its per-effect affine inequality is proved here.
-/

@[expose] public section

noncomputable section

open Matrix Complex Finset WithLp
open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace

namespace BinaryAccessibleFidelity

/-! ## A. Qubit matrix coordinates -/

/-- Computational basis labels for one qubit. -/
private abbrev Q :=
  Qubit

/-- Euclidean space for the three real coefficients of a qubit operator. -/
private abbrev E :=
  EuclideanSpace ℝ (Fin 3)

/-- Hermitian qubit matrices. -/
private abbrev H :=
  HermitianMat Q ℂ

/-- Matrix with scalar part $c$ and three real traceless coordinates $v$. -/
private def pack (c : ℝ) (v : E) : Matrix Q Q ℂ :=
  !![↑(c + v 2), (⟨v 0, v 1⟩ : ℂ); (⟨v 0, -v 1⟩ : ℂ), ↑(c - v 2)]

private lemma herm (c : ℝ) (v : E) : (pack c v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pack, Complex.ext_iff]

/-- Hermitian operator represented by the four real coordinates. -/
private def hpack (c : ℝ) (v : E) : H :=
  ⟨pack c v, herm ..⟩

/-- Half of the trace of a qubit effect. -/
private def sc (A : H) : ℝ :=
  ((A.mat 0 0).re + (A.mat 1 1).re) / 2

/-- Three real traceless coordinates of a Hermitian qubit operator. -/
private def vc (A : H) : E :=
  toLp 2 ![(A.mat 0 1).re, (A.mat 0 1).im, ((A.mat 0 0).re - (A.mat 1 1).re) / 2]

private lemma invpack (A : H) : hpack (sc A) (vc A) = A := by
  have hs (i j : Q) : star (A.mat j i) = A.mat i j := congrFun₂ A.H.eq i j
  have hi (i : Q) : (A.mat i i).im = 0 := by
    have h := congrArg Complex.im (hs i i)
    change -(A.mat i i).im = (A.mat i i).im at h; linarith
  have hre := congrArg Complex.re (hs 0 1); have him := congrArg Complex.im (hs 0 1)
  change (A.mat 1 0).re = (A.mat 0 1).re at hre
  change -(A.mat 1 0).im = (A.mat 0 1).im at him
  change (A 1 0).re = (A 0 1).re at hre; change -(A 1 0).im = (A 0 1).im at him
  ext1; ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [hpack, pack, sc, vc] <;>
    linarith [hi 0, hi 1]

private lemma inn (v w : E) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]

private lemma nsq (v : E) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inn]; ring

private lemma overlap (c d : ℝ) (v w : E) :
    inner ℝ (hpack c v) (hpack d w) = 2 * (c * d + inner ℝ v w) := by
  rw [HermitianMat.inner_eq_re_trace, inn]; change ((pack c v * pack d w).trace).re = _
  norm_num [pack, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Complex.mul_re]; ring

private lemma tr (c : ℝ) (v : E) : (hpack c v).trace = 2 * c := by
  rw [HermitianMat.trace_eq_re_trace]; change ((pack c v).trace).re = _
  simp [pack, Matrix.trace, Fin.sum_univ_two]; ring

private lemma scale_inv (c : ℝ) (v : E) : sc (hpack c v) = c ∧ vc (hpack c v) = v := by
  constructor
  · simp [sc, hpack, pack]
  · ext i; fin_cases i <;> simp [vc, hpack, pack]

private lemma cone {A : H} (h : 0 ≤ A) : ‖vc A‖ ≤ sc A := by
  let v := vc A; let c := sc A; have hp := HermitianMat.zero_le_iff.mp h
  rw [← invpack A] at hp; change (pack c v).PosSemidef at hp
  have h1 := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := 0))).1
  have h2 := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := 1))).1
  have hd := (Complex.nonneg_iff.mp hp.det_nonneg).1
  simp [pack, Matrix.det_fin_two, Complex.mul_re] at h1 h2 hd
  change ‖v‖ ≤ c; nlinarith [nsq v, norm_nonneg v]

-- For a vector in the unit ball, twice the proposed matrix is its Gram square
-- plus a nonnegative scalar multiple of the identity.
private lemma mkpos (v : E) : ‖v‖ ≤ 1 → 0 ≤ hpack 1 v := by
  intro hv; let A := pack 1 v; have hA := (herm 1 v).eq
  have eqn : Aᴴ * A + ((1 - ‖v‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix Q Q ℂ) = (2 : ℂ) • A := by
    rw [hA, nsq]; ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [A, pack, Complex.mul_re, Complex.mul_im, pow_two] <;>
      ring
  have hc : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have pos :=
    (Matrix.posSemidef_conjTranspose_mul_self A).add
      (Matrix.PosSemidef.one.smul
        (show (0 : ℂ) ≤ ((1 - ‖v‖ ^ 2 : ℝ) : ℂ) from Complex.nonneg_iff.mpr ⟨hc, rfl⟩))
  rw [eqn] at pos
  refine HermitianMat.zero_le_iff.mpr ?_
  have h := pos.smul (by norm_num [Complex.le_def] : (0 : ℂ) ≤ 1 / 2); convert h using 1
  norm_num [smul_smul]; rfl

/-- Trace-one density matrix with prescribed vector in the closed unit ball. -/
private def unitState (v : E) (hv : ‖v‖ ≤ 1) : MState Q where
  M := (1 / 2 : ℝ) • hpack 1 v
  nonneg := smul_nonneg (by norm_num) (mkpos _ hv)
  tr := by simp [HermitianMat.trace_smul, tr]

/-- Full three-vector of a density matrix; its norm is one for a pure state. -/
private def r (ρ : MState Q) : E :=
  (2 : ℝ) • vc ρ.M

private lemma scR (ρ : MState Q) : sc ρ.M = 1 / 2 := by
  have h := ρ.tr
  rw [← invpack ρ.M, tr] at h; linarith

private lemma ball (ρ : MState Q) : ‖r ρ‖ ≤ 1 := by
  have h := cone ρ.nonneg; rw [scR] at h
  simp [r, norm_smul]; linarith

private lemma scsm (c : ℝ) (A : H) : sc (c • A) = c * sc A := by
  simp [sc, Complex.real_smul, Complex.mul_re]; ring

private lemma vcsm (c : ℝ) (A : H) : vc (c • A) = c • vc A := by
  ext i
  fin_cases i <;> simp [vc, Complex.real_smul, Complex.mul_re, Complex.mul_im]; ring

private lemma rr (v : E) (hv : ‖v‖ ≤ 1) : r (unitState v hv) = v := by
  simp [r, unitState, vcsm, (scale_inv 1 v).2, smul_smul]

private lemma expval (A : H) (ρ : MState Q) : inner ℝ A ρ.M = sc A + inner ℝ (vc A) (r ρ) := by
  conv_lhs => rw [← invpack A, ← invpack ρ.M, overlap]
  rw [scR]; simp only [r, real_inner_smul_right]; ring

private lemma state_pair (ρ σ : MState Q) :
    inner ℝ ρ.M σ.M = (1 + inner ℝ (r ρ) (r σ)) / 2 := by
  rw [expval, scR]
  simp only [r, real_inner_smul_left, real_inner_smul_right]; ring

private lemma purepair (p q : Ket Q) :
    inner ℝ (r (MState.pure p)) (r (MState.pure q)) = 2 * ‖Braket.dot p q‖ ^ 2 - 1 := by
  have h := MState.pure_inner p q
  change inner ℝ (MState.pure p).M (MState.pure q).M = _ at h; rw [state_pair] at h
  linarith

private lemma pureunit (p : Ket Q) : ‖r (MState.pure p)‖ = 1 := by
  have h := purepair p p
  rw [Braket.dot_self_eq_one, norm_one, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (r (MState.pure p))]

/-! ## B. The affine bound in the plane of the two inputs -/

/-- Midpoint of the two pure input vectors. -/
private def mid (a b : E) :=
  (1 / 2 : ℝ) • (a + b)

/-- Half the difference of the two pure input vectors. -/
private def dif (a b : E) :=
  (1 / 2 : ℝ) • (a - b)

/-- Unit direction of a nonzero vector, and zero at the origin. -/
private def dir (v : E) :=
  ‖v‖⁻¹ • v

private lemma dir_ball (v : E) : ‖dir v‖ ≤ 1 := by
  by_cases h : v = 0
  · simp [dir, h]
  · simp [dir, norm_smul, norm_ne_zero_iff.mpr h]

private lemma recover (v : E) : ‖v‖ • dir v = v := by
  by_cases h : v = 0
  · simp [dir, h]
  · simp [dir, smul_smul, norm_ne_zero_iff.mpr h]

private lemma dir_inner (v : E) : inner ℝ (dir v) v = ‖v‖ := by
  by_cases h : v = 0
  · simp [dir, h]
  · rw [dir, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr h]

private lemma geom (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    let m := mid a b
    let d := dif a b
    inner ℝ m d = 0 ∧
      ‖m‖ ^ 2 = (1 + inner ℝ a b) / 2 ∧ ‖m‖ ^ 2 + ‖d‖ ^ 2 = 1 ∧ a = m + d ∧ b = m - d := by
  intro m d; have hba := real_inner_comm b a; change _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [m, d, mid, dif]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      real_inner_self_eq_norm_sq, ha, hb]
    linarith
  · dsimp [m, mid]; rw [norm_smul, mul_pow, norm_add_sq_real]; norm_num [ha, hb]; ring
  · dsimp [m, d, mid, dif]
    rw [norm_smul, norm_smul, mul_pow, mul_pow, norm_add_sq_real, norm_sub_sq_real]
    norm_num [ha, hb]; ring
  · dsimp [m, d, mid, dif]; module
  · dsimp [m, d, mid, dif]; module

-- Orthogonal contractions can be used as coordinate axes even when one of them is zero.
-- The square of the residual norm gives the two-coordinate Bessel bound.
private lemma disk (u v w : E) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : inner ℝ u v = 0) :
    (inner ℝ w u) ^ 2 + (inner ℝ w v) ^ 2 ≤ ‖w‖ ^ 2 := by
  let x := inner ℝ w u; let z := inner ℝ w v; have h0 := sq_nonneg ‖w - x • u - z • v‖
  rw [← real_inner_self_eq_norm_sq] at h0
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h, show inner ℝ v u = 0 by rw [real_inner_comm, h],
    show inner ℝ u w = x by rw [real_inner_comm],
    show inner ℝ v w = z by rw [real_inner_comm]] at h0
  change x ^ 2 + z ^ 2 ≤ ‖w‖ ^ 2
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h0
  change
    0 ≤
      ‖w‖ ^ 2 - x * x - z * z - (x * x - x ^ 2 * ‖u‖ ^ 2 - x * (z * 0)) -
        (z * z - z * (x * 0) - z ^ 2 * ‖v‖ ^ 2) at h0
  nlinarith only [h0,
    mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - ‖u‖ ^ 2 by nlinarith [norm_nonneg u]),
    mul_nonneg (sq_nonneg z) (show 0 ≤ 1 - ‖v‖ ^ 2 by nlinarith [norm_nonneg v])]

private lemma cs2 (A B x z : ℝ) (hh : x ^ 2 + z ^ 2 ≤ 1) :
    A * x + B * z ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
  have hp : 0 ≤ A ^ 2 + B ^ 2 := by positivity
  nlinarith [Real.sqrt_nonneg (A ^ 2 + B ^ 2), Real.sq_sqrt hp,
    mul_le_mul_of_nonneg_left hh hp, sq_nonneg (A * z - B * x)]

/-- Square of the unnormalized optimal output vector length. -/
private def delta (s t : ℝ) :=
  t ^ 4 + s ^ 2

private lemma delta_pos {s t : ℝ} (h : s ^ 2 + t ^ 2 = 1) : 0 < delta s t := by
  unfold delta
  nlinarith [sq_nonneg (s ^ 2 - 1 / 2), sq_nonneg (t ^ 2 - 1 / 2), sq_nonneg s,
    sq_nonneg (t ^ 2), mul_self_nonneg (t ^ 2), sq_nonneg (t ^ 2 - 1)]

-- The right side is nonnegative. After squaring and using the disk constraint, the gap
-- is the nonnegative multiple t⁶z². No division by the trace of an effect is needed.
private lemma affine {s t e x z : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (hst : s ^ 2 + t ^ 2 = 1)
    (hd : x ^ 2 + z ^ 2 ≤ e ^ 2) :
    Real.sqrt ((t ^ 2 * x) ^ 2 + (s * (e + s * z)) ^ 2) ≤
      e * Real.sqrt (delta s t) + (s ^ 3 / Real.sqrt (delta s t)) * z := by
  let D := delta s t; have hD : 0 < D := delta_pos hst; have hR := Real.sqrt_pos.mpr hD
  have hR2 := Real.sq_sqrt hD.le
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg t]
  have hz : -e ≤ z := by nlinarith [sq_nonneg x]
  have hDs : s ^ 3 ≤ D := by
    dsimp [D, delta]
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs1), sq_nonneg (t ^ 2)]
  have hn : 0 ≤ D * e + s ^ 3 * z := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hDs) he,
      mul_nonneg (pow_nonneg hs 3) (by linarith : 0 ≤ z + e)]
  have ident :
    (D * e + s ^ 3 * z) ^ 2 - D * (t ^ 4 * (e ^ 2 - z ^ 2) + (s * (e + s * z)) ^ 2) =
      t ^ 6 * z ^ 2 :=
    by
    dsimp [D, delta]
    linear_combination (norm := ring) (t ^ 4 * z ^ 2) * (t ^ 2 - s ^ 2) * hst
  have bound : D * ((t ^ 2 * x) ^ 2 + (s * (e + s * z)) ^ 2) ≤ (D * e + s ^ 3 * z) ^ 2 := by
    nlinarith only [ident, mul_nonneg (pow_nonneg (sq_nonneg t) 3) (sq_nonneg z),
      mul_nonneg hD.le (mul_nonneg (sq_nonneg (t ^ 2)) (sub_nonneg.mpr hd))]
  change _ ≤ e * Real.sqrt D + (s ^ 3 / Real.sqrt D) * z
  rw [show e * Real.sqrt D + (s ^ 3 / Real.sqrt D) * z = (D * e + s ^ 3 * z) / Real.sqrt D
      by field_simp; nlinarith only [congrArg (e * ·) hR2]]
  apply (le_div_iff₀ hR).mpr; apply (sq_le_sq₀ (by positivity) hn).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), hR2, mul_comm]; exact bound

/-! ## C. Summing the Born scores of an arbitrary protocol -/

/-- Equal-prior fidelity contribution of one effect and its replacement, in real coordinates. -/
private def term (e : ℝ) (v o a b : E) :=
  ((e + inner ℝ v a) * (1 + inner ℝ o a) + (e + inner ℝ v b) * (1 + inner ℝ o b)) / 4

private lemma axes_orth {m d : E} (h : inner ℝ m d = 0) : inner ℝ (dir m) (dir d) = 0 := by
  simp only [dir, real_inner_smul_left, real_inner_smul_right, h, mul_zero]

private lemma component (v m : E) : inner ℝ v m = ‖m‖ * inner ℝ v (dir m) := by
  rw [← real_inner_smul_right, recover]

private lemma term_axes (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (e : ℝ) (v o : E) :
    let m := mid a b
    let d := dif a b
    let s := ‖m‖
    let t := ‖d‖
    let z := inner ℝ v (dir m)
    let x := inner ℝ v (dir d)
    term e v o a b =
      (e + s * z + t ^ 2 * x * inner ℝ o (dir d) + s * (e + s * z) * inner ℝ o (dir m)) /
        2 := by
  intro m d s t z x; obtain ⟨_, _, _, ha', hb'⟩ := geom a b ha hb
  unfold term
  conv_lhs => rw [show a = m + d from ha', show b = m - d from hb']
  simp only [inner_add_right, inner_sub_right]
  rw [component v m, component v d, component o m, component o d]; dsimp only [s, t, z, x]
  ring

private lemma term_upper (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (e : ℝ) (v o : E)
    (he : ‖v‖ ≤ e) (ho : ‖o‖ ≤ 1) :
    let m := mid a b
    let d := dif a b
    let s := ‖m‖
    let t := ‖d‖
    let z := inner ℝ v (dir m)
    let R := Real.sqrt (delta s t)
    term e v o a b ≤ (e + s * z + e * R + (s ^ 3 / R) * z) / 2 := by
  intro m d s t z R; let x := inner ℝ v (dir d); have hg := geom a b ha hb
  have hmd : inner ℝ (dir d) (dir m) = 0 := by rw [real_inner_comm]; exact axes_orth hg.1
  have hv := disk _ _ v (dir_ball d) (dir_ball m) hmd
  have hw := disk _ _ o (dir_ball d) (dir_ball m) hmd
  have h1 :=
    cs2 (t ^ 2 * x) (s * (e + s * z)) (inner ℝ o (dir d)) (inner ℝ o (dir m))
      (by nlinarith [norm_nonneg o])
  have h2 :=
    affine (s := s) (t := t) (x := x) (z := z) (e := e) (norm_nonneg m)
      ((norm_nonneg v).trans he) hg.2.2.1
      (hv.trans ((sq_le_sq₀ (norm_nonneg v) ((norm_nonneg v).trans he)).mpr he))
  rw [term_axes _ _ ha hb]
  change
    (e + s * z + t ^ 2 * x * inner ℝ o (dir d) + s * (e + s * z) * inner ℝ o (dir m)) / 2 ≤
      _
  change _ ≤ e * R + (s ^ 3 / R) * z at h2; linarith

private lemma totals {X : Type*} [Fintype X] (P : POVM X Q) :
    (∑ i, sc (P.mats i)) = 1 ∧ (∑ i, vc (P.mats i)) = 0 := by
  have h := congrArg HermitianMat.mat P.normalized; rw [HermitianMat.mat_finset_sum] at h
  change ∑ i, (P.mats i).mat = (1 : Matrix Q Q ℂ) at h
  have he (i j : Q) := congrFun₂ h i j; simp only [Matrix.sum_apply] at he
  have re (i j : Q) := congrArg Complex.re (he i j)
  have im (i j : Q) := congrArg Complex.im (he i j)
  simp only [Complex.re_sum, Complex.im_sum] at re im
  constructor
  · simp only [sc, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, re]; norm_num
  · ext k
    fin_cases k <;>
      simp [vc, WithLp.ofLp_sum, Finset.sum_apply, div_eq_mul_inv, ← Finset.sum_mul,
        Finset.sum_sub_distrib]
    · simpa using re 0 1
    · simpa using im 0 1
    · have h0 := re 0 0; have h1 := re 1 1; simp at h0 h1; linarith

/-- Mean of the two Born-weighted replacement fidelities. -/
private def fidelity {X : Type*} [Fintype X] (p q : Ket Q) (P : POVM X Q)
    (R : X → MState Q) : ℝ :=
  ∑ k,
    ((P.measure (MState.pure p) k : ℝ) * inner ℝ (R k).M (MState.pure p).M +
        (P.measure (MState.pure q) k : ℝ) * inner ℝ (R k).M (MState.pure q).M) /
      2

private lemma fidelity_eq {X : Type*} [Fintype X] (p q : Ket Q) (P : POVM X Q)
    (R : X → MState Q) :
    fidelity p q P R =
      ∑ k,
        term (sc (P.mats k)) (vc (P.mats k)) (r (R k)) (r (MState.pure p))
          (r (MState.pure q)) :=
  by
  unfold fidelity; apply Finset.sum_congr rfl; intro k _
  change ((inner ℝ _ _) * _ + (inner ℝ _ _) * _) / 2 = _
  rw [state_pair, state_pair, expval, expval]; unfold term; ring

private lemma upper {X : Type*} [Fintype X] (p q : Ket Q) (P : POVM X Q)
    (R : X → MState Q) :
    let a := r (MState.pure p)
    let b := r (MState.pure q)
    fidelity p q P R ≤ (1 + Real.sqrt (delta ‖mid a b‖ ‖dif a b‖)) / 2 := by
  intro a b; let m := mid a b; let d := dif a b; let s := ‖m‖
  let z := fun k ↦ inner ℝ (vc (P.mats k)) (dir m); let K := Real.sqrt (delta s ‖d‖)
  have hz : ∑ k, z k = 0 := by simp only [z, ← sum_inner, (totals P).2, inner_zero_left]
  rw [fidelity_eq]
  refine
    (Finset.sum_le_sum
          (fun k _ ↦
            term_upper a b (pureunit p) (pureunit q) _ _ _ (cone (P.nonneg k))
              (ball (R k)))).trans_eq
      ?_
  change
    (∑ k, (sc (P.mats k) + s * z k + sc (P.mats k) * K + (s ^ 3 / K) * z k) / 2) =
      (1 + K) / 2
  simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    (totals P).1, hz]
  ring

/-! ## D. A binary measurement with optimal replacements -/

/-- Binary measurement along the difference of the two input vectors. -/
private def twoTest (d : E) : POVM Bool Q where
  mats k := (1 / 2 : ℝ) • hpack 1 (if k then dir d else -dir d)
  nonneg k := smul_nonneg (by norm_num) (mkpos _ (by cases k <;> simp [dir_ball]))
  normalized := by
    ext1; rw [HermitianMat.mat_finset_sum, Fintype.sum_bool]
    change
      (1 / 2 : ℝ) • pack 1 (dir d) + (1 / 2 : ℝ) • pack 1 (-dir d) = (1 : Matrix Q Q ℂ)
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        norm_num [hpack, pack, HermitianMat.mat_smul, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Matrix.one_apply] <;>
      ring

/-- Optimal replacement direction for one of the two measurement outcomes. -/
private def outVec (m d : E) (k : Bool) :=
  (Real.sqrt (delta ‖m‖ ‖d‖))⁻¹ • (m + (if k then ‖d‖ else -‖d‖) • d)

private lemma out_norm (m d : E) (hm : inner ℝ m d = 0) (ht : ‖m‖ ^ 2 + ‖d‖ ^ 2 = 1)
    (k : Bool) : ‖outVec m d k‖ = 1 := by
  let D := delta ‖m‖ ‖d‖; have hD : 0 < D := delta_pos ht; have hR := Real.sqrt_pos.mpr hD
  have hR2 := Real.sq_sqrt hD.le
  have hin (c : ℝ) (hc : c ^ 2 = ‖d‖ ^ 2) : ‖m + c • d‖ ^ 2 = D := by
    rw [norm_add_sq_real, real_inner_smul_right, hm, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, hc]
    dsimp [D, delta]; ring
  have h := hin (if k then ‖d‖ else -‖d‖) (by cases k <;> simp); unfold outVec
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hR.le]
  change (Real.sqrt D)⁻¹ * _ = 1; rw [inv_mul_eq_one₀ hR.ne']
  nlinarith [norm_nonneg (m + (if k then ‖d‖ else -‖d‖) • d)]

/-- Pair of trace-one optimal replacement states. -/
private def pairOut (p q : Ket Q) (k : Bool) :=
  let a := r (MState.pure p)
  let b := r (MState.pure q)
  let m := mid a b
  let d := dif a b
  unitState (outVec m d k)
    ((out_norm m d (geom a b (pureunit p) (pureunit q)).1
        (geom a b (pureunit p) (pureunit q)).2.2.1 k).le)

private lemma term_mid (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (e : ℝ) (v o : E) :
    let m := mid a b
    let d := dif a b
    term e v o a b =
      (e + inner ℝ v m + (e + inner ℝ v m) * inner ℝ o m + inner ℝ v d * inner ℝ o d) / 2 := by
  intro m d; obtain ⟨_, _, _, ha', hb'⟩ := geom a b ha hb; unfold term
  conv_lhs => rw [show a = m + d from ha', show b = m - d from hb']
  simp only [inner_add_right, inner_sub_right]; ring

private lemma attain_term (m d : E) (hm : inner ℝ m d = 0) (ht : ‖m‖ ^ 2 + ‖d‖ ^ 2 = 1)
    (k : Bool) :
    let o := outVec m d k
    let v := vc ((twoTest d).mats k)
    let e := sc ((twoTest d).mats k)
    (e + inner ℝ v m + (e + inner ℝ v m) * inner ℝ o m + inner ℝ v d * inner ℝ o d) / 2 =
      (1 + Real.sqrt (delta ‖m‖ ‖d‖)) / 4 := by
  intro o v e; let R := Real.sqrt (delta ‖m‖ ‖d‖)
  have hR : 0 < R := Real.sqrt_pos.mpr (delta_pos ht)
  have hr : R ^ 2 = ‖d‖ ^ 4 + ‖m‖ ^ 2 := Real.sq_sqrt (delta_pos ht).le
  have hdm : inner ℝ d m = 0 := by rw [real_inner_comm]; exact hm
  have hdir : inner ℝ (dir d) m = 0 := by rw [dir, real_inner_smul_left, hdm, mul_zero]
  change _ = (1 + R) / 4
  cases k <;>
            simp only [o, v, e, twoTest, Bool.false_eq_true, ite_false, ite_true, scsm,
              vcsm, (scale_inv 1 _).1, (scale_inv 1 _).2, outVec, real_inner_smul_left,
              inner_neg_left, dir_inner, hdir, inner_add_left, real_inner_self_eq_norm_sq,
              hdm, hm, mul_zero, add_zero, zero_add, neg_zero] <;>
          change _ = (1 + Real.sqrt (delta ‖m‖ ‖d‖)) / 4 <;>
        field_simp [hR.ne', show Real.sqrt (delta ‖m‖ ‖d‖) ≠ 0 from hR.ne'] <;>
      dsimp [R] at hr <;>
    nlinarith only [hr]

private lemma attains (p q : Ket Q) :
    let a := r (MState.pure p)
    let b := r (MState.pure q)
    let m := mid a b
    let d := dif a b
    fidelity p q (twoTest d) (pairOut p q) = (1 + Real.sqrt (delta ‖m‖ ‖d‖)) / 2 := by
  intro a b m d; have hg := geom a b (pureunit p) (pureunit q); rw [fidelity_eq]
  have h (k : Bool) :
    term (sc ((twoTest d).mats k)) (vc ((twoTest d).mats k)) (r (pairOut p q k)) a b =
      (1 + Real.sqrt (delta ‖m‖ ‖d‖)) / 4 :=
    by
    rw [term_mid _ _ (pureunit p) (pureunit q)]; simp only [pairOut, rr]
    exact attain_term m d hg.1 hg.2.2.1 k
  change (∑ k, term _ _ _ a b) = _; simp_rw [h]; simp; ring

private lemma radii (p q : Ket Q) :
    let s := ‖Braket.dot p q‖
    let a := r (MState.pure p)
    let b := r (MState.pure q)
    let m := mid a b
    let d := dif a b
    ‖m‖ ^ 2 = s ^ 2 ∧
      ‖d‖ ^ 2 = 1 - s ^ 2 ∧
        delta ‖m‖ ‖d‖ = 1 - s ^ 2 + s ^ 4 ∧ ‖d‖ = Real.sqrt (1 - s ^ 2) := by
  intro s a b m d; have h := geom a b (pureunit p) (pureunit q)
  have hm : ‖m‖ ^ 2 = s ^ 2 := by rw [h.2.1, purepair]; dsimp [s]; ring
  have hd : ‖d‖ ^ 2 = 1 - s ^ 2 := by linarith [h.2.2.1]
  refine ⟨hm, hd, ?_, ?_⟩
  · unfold delta; rw [show ‖d‖ ^ 4 = (‖d‖ ^ 2) ^ 2 by ring, hd, hm]; ring
  · rw [← hd, Real.sqrt_sq (norm_nonneg _)]

/-- Equal-prior discrimination probability for a binary measurement. -/
private def guess (p q : Ket Q) (P : POVM Bool Q) :=
  ((P.measure (MState.pure p) true : ℝ) + (P.measure (MState.pure q) false : ℝ)) / 2

private lemma guess_eq (p q : Ket Q) (P : POVM Bool Q) :
    guess p q P =
      1 / 2 + inner ℝ (vc (P.mats true)) (dif (r (MState.pure p)) (r (MState.pure q))) := by
  obtain ⟨hc, hv⟩ := totals P; rw [Fintype.sum_bool] at hc hv
  have hv' : vc (P.mats false) = -vc (P.mats true) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa [add_comm] using hv
  change (inner ℝ (P.mats true) _ + inner ℝ (P.mats false) _) / 2 = _
  rw [expval, expval, hv', inner_neg_left, dif, real_inner_smul_right, inner_sub_right]
  linarith

private lemma guess_upper (p q : Ket Q) (P : POVM Bool Q) :
    guess p q P ≤ (1 + Real.sqrt (1 - ‖Braket.dot p q‖ ^ 2)) / 2 := by
  let d := dif (r (MState.pure p)) (r (MState.pure q)); obtain ⟨hc, hv⟩ := totals P
  rw [Fintype.sum_bool] at hc hv
  have he : ‖vc (P.mats true)‖ ≤ 1 / 2 := by
    have h1 := cone (P.nonneg true); have h2 := cone (P.nonneg false)
    have h' : vc (P.mats false) = -vc (P.mats true) := by
      rw [eq_neg_iff_add_eq_zero]
      simpa [add_comm] using hv
    rw [h', norm_neg] at h2; linarith
  rw [guess_eq, ← (radii p q).2.2.2]; have h := real_inner_le_norm (vc (P.mats true)) d
  change 1 / 2 + inner ℝ _ d ≤ (1 + ‖d‖) / 2
  nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg d)]

private lemma guess_attain (p q : Ket Q) :
    let d := dif (r (MState.pure p)) (r (MState.pure q))
    guess p q (twoTest d) = (1 + Real.sqrt (1 - ‖Braket.dot p q‖ ^ 2)) / 2 :=
  by
  intro d; rw [guess_eq, ← (radii p q).2.2.2]
  change 1 / 2 + inner ℝ (vc ((1 / 2 : ℝ) • hpack 1 (dir d))) d = (1 + ‖d‖) / 2
  rw [vcsm, (scale_inv ..).2, real_inner_smul_left, dir_inner]; ring


/-! ## E. Sharp fidelity and minimum-error discrimination -/

local notation "meanFidelity" p:arg q:arg M:arg R:arg =>
  PhyslibExt.QuantumInfo.AccessibleFidelity.meanFidelity
    (ProbDistribution.RandVar.mk (fun b : Bool => cond b p q) ProbDistribution.uniform) M R

/-- **Mean input–output fidelity.** The input is a unit ket $p$ or $q$ with equal probabilities.
For an outcome $k$ with effect $E_k$ and replacement density matrix $R_k$, the term for a pure
input $u$ is $\langle u|E_k|u\rangle\langle u|R_k|u\rangle$. Sum over outcomes and take the
mean over the two inputs. The classical alphabet is finite; replacements need not be pure.

Source: C. A. Fuchs and M. Sasaki, *Squeezing Quantum Information through a Classical Channel:
Measuring the “Quantumness” of a Set of Quantum States*, Quantum Inf. Comput. 3 (2003),
no. 5, 377–404, [DOI](https://doi.org/10.26421/QIC3.5-1), read in
[arXiv:quant-ph/0302092v3, (6)–(10), p. 5](https://arxiv.org/pdf/quant-ph/0302092v3#page=5),
specialized to equal input probabilities. -/
theorem uniform_mean_eq {X : Type} [Fintype X] (p q : Ket Qubit) (P : POVM X Qubit)
    (R : X → MState Qubit) : meanFidelity p q P R =
    ∑ k, ((P.measure (MState.pure p) k : ℝ) * inner ℝ (R k).M (MState.pure p).M +
      (P.measure (MState.pure q) k : ℝ) * inner ℝ (R k).M (MState.pure q).M) / 2 := by
  have w (i : Bool) : ((ProbDistribution.uniform : ProbDistribution Bool) i : ℝ) = 1 / 2 := by
    change (1 : ℝ) / (Finset.univ : Finset Bool).card = _
    norm_num
  unfold PhyslibExt.QuantumInfo.AccessibleFidelity.meanFidelity
  simp only [Fintype.sum_bool, w, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  change (1 : ℝ) / 2 * (inner ℝ (P.mats i) (MState.pure p).M * inner ℝ (R i).M (MState.pure p).M) +
    1 / 2 * (inner ℝ (P.mats i) (MState.pure q).M * inner ℝ (R i).M (MState.pure q).M) =
    (inner ℝ (P.mats i) (MState.pure p).M * inner ℝ (R i).M (MState.pure p).M +
    inner ℝ (P.mats i) (MState.pure q).M * inner ℝ (R i).M (MState.pure q).M) / 2
  ring

/-- **Correct-label probability for binary discrimination.** For this score, report the first
input on the positive outcome and the second on the negative one. With equal priors this gives
$(\langle p|E_+|p\rangle+\langle q|E_-|q\rangle)/2$. No replacement state is involved.

Source: C. A. Fuchs and M. Sasaki, *Squeezing Quantum Information through a Classical Channel:
Measuring the “Quantumness” of a Set of Quantum States*, Quantum Inf. Comput. 3 (2003),
no. 5, 377–404, [DOI](https://doi.org/10.26421/QIC3.5-1), read in
[arXiv:quant-ph/0302092v3, (74)–(76), p. 14](https://arxiv.org/pdf/quant-ph/0302092v3#page=14).
The authors identify the optimal binary discrimination measurement as Helstrom's [9]; [9] was
not consulted here. -/
def guessProbability (p q : Ket Qubit) (P : POVM Bool Qubit) : ℝ :=
  ((P.measure (MState.pure p) true : ℝ) + (P.measure (MState.pure q) false : ℝ)) / 2

/-- **Binary accessible-fidelity bound.** For independent uses of a source emitting $p$ or $q$
with equal priors, consider a single input use. For every finite measurement and every choice of
a replacement density matrix based only on its outcome, the mean fidelity is at most
$(1+\sqrt{1-s^2+s^4})/2$, where $s=|\langle p,q\rangle|$. The input kets are arbitrary
complex qubits. Neither a projective measurement nor rank-one effects are assumed.

Source: C. A. Fuchs and M. Sasaki, *Squeezing Quantum Information through a Classical Channel:
Measuring the “Quantumness” of a Set of Quantum States*, Quantum Inf. Comput. 3 (2003),
no. 5, 377–404, [DOI](https://doi.org/10.26421/QIC3.5-1), read in
[arXiv:quant-ph/0302092v3, §4.1, (35)–(56),
pp. 10–12](https://arxiv.org/pdf/quant-ph/0302092v3#page=10),
and (71)–(73), p. 14. They prove the bound for general binary priors. -/
theorem fidelity_bound {X : Type*} [Fintype X] (p q : Ket Qubit) (P : POVM X Qubit)
    (R : X → MState Qubit) :
    let s := ‖Braket.dot p q‖
    (∑ k, ((P.measure (MState.pure p) k : ℝ) * inner ℝ (R k).M (MState.pure p).M +
      (P.measure (MState.pure q) k : ℝ) * inner ℝ (R k).M (MState.pure q).M) / 2) ≤
      (1 + Real.sqrt (1 - s^2 + s^4))/2 := by
  intro s; rw [← (radii p q).2.2.1]; exact upper p q P R

/-- **Sharp accessible fidelity of two equiprobable pure qubit states.** Among all protocols
using a finite POVM and an outcome-dependent qubit replacement, the greatest mean fidelity is
$(1+\sqrt{1-s^2+s^4})/2$ for overlap magnitude $s$. A binary measurement attains this with
pure replacements (each has purity one). That same measurement is also optimal for guessing
the input label, with correct probability $(1+\sqrt{1-s^2})/2$. These probabilities need not
coincide. If the rays coincide, either label is equally likely, yet perfect fidelity is possible.

Source: C. A. Fuchs and M. Sasaki, *Squeezing Quantum Information through a Classical Channel:
Measuring the “Quantumness” of a Set of Quantum States*, Quantum Inf. Comput. 3 (2003),
no. 5, 377–404, [DOI](https://doi.org/10.26421/QIC3.5-1), read in
[arXiv:quant-ph/0302092v3, §4.1, (69)–(76),
p. 14](https://arxiv.org/pdf/quant-ph/0302092v3#page=14),
and (15)–(16), p. 7 for the replacement rule. They give the binary optimum and identify the
attaining measurement as Helstrom's [9]. They state that (73) was assumed without proof in
Fuchs [5]; [5] and [9] were not consulted here. -/
theorem accessible_fidelity (p q : Ket Qubit) :
    let s := ‖Braket.dot p q‖
    let F := (1 + Real.sqrt (1 - s^2 + s^4))/2
    IsGreatest {z : ℝ | ∃ (X : Type) (fX : Fintype X), letI := fX
      ∃ (P : POVM X Qubit) (R : X → MState Qubit), meanFidelity p q P R = z} F ∧
    ∃ (P : POVM Bool Qubit) (R : Bool → MState Qubit), meanFidelity p q P R = F ∧
      (∀ k, inner ℝ (R k).M (R k).M = 1) ∧
      IsGreatest {z : ℝ | ∃ P' : POVM Bool Qubit, guessProbability p q P' = z}
        (guessProbability p q P) ∧ guessProbability p q P = (1 + Real.sqrt (1-s^2))/2 := by
  intro s F
  let a := r (MState.pure p); let b := r (MState.pure q)
  let m := mid a b; let d := dif a b
  let P := twoTest d; let R := pairOut p q
  have hF : meanFidelity p q P R = F := (uniform_mean_eq p q P R).trans <| (attains p q).trans (by rw [(radii p q).2.2.1])
  have hG : guessProbability p q P = (1+Real.sqrt (1-s^2))/2 := guess_attain p q
  refine ⟨⟨⟨Bool, inferInstance, P, R, hF⟩, ?_⟩, P, R, hF, ?_, ⟨⟨P,rfl⟩, ?_⟩, hG⟩
  · rintro _ ⟨X, fX, E, σ, rfl⟩
    rw [uniform_mean_eq]; exact fidelity_bound p q E σ
  · intro k; rw [state_pair, real_inner_self_eq_norm_sq]
    have hn : ‖r (R k)‖=1 := by
      simp only [R, pairOut, rr]
      exact out_norm m d (geom a b (pureunit p) (pureunit q)).1
        (geom a b (pureunit p) (pureunit q)).2.2.1 k
    rw [hn]; norm_num
  · rintro _ ⟨P',rfl⟩; rw [hG]; exact guess_upper p q P'

end BinaryAccessibleFidelity
