/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import Physlib.Relativity.PauliMatrices.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The optimal three-bit, one-qubit random access code

## i. Overview

Three independent uniform bits are encoded into one qubit. Given an index chosen uniformly and
independently of the input string, the receiver uses its binary measurement to guess that bit.
The largest mean success probability is
$(1+1/\sqrt{3})/2$. Eight pure states at the vertices of a Bloch-sphere cube attain the same
probability on each of the twenty-four string/index pairs.

## ii. Key results

`QubitRandomAccess.optimal_three_to_one` gives both the maximum over arbitrary density-state
encodings and binary POVMs and the pointwise success probability of the cube code.

## iii. Table of contents

* A. Uniform mean and the upper bound for binary POVMs
* B. Pure cube states and Pauli measurements
* C. The sharp three-to-one bound

## iv. References

A. Ambainis, D. Leung, L. Mančinska and M. Ozols, *Quantum Random Access Codes with Shared
Randomness*, arXiv:0810.2937v3, §3.3.2, (49)–(53), p. 15, and §3.7, Theorem 4, pp. 20–21.
Their historical account (§1.2, p. 3) credits the three-bit construction to Chuang, as reported
in Ambainis et al. [2, 3]; those earlier works were not consulted here.
-/

@[expose] public section

noncomputable section

open Matrix Complex HermitianMat PauliMatrix
open scoped Matrix ComplexOrder RealInnerProductSpace

namespace QubitRandomAccess

/-! ## A. Uniform mean and the upper bound for binary POVMs -/

private abbrev Q := Fin 2
private abbrev X := Fin 3 → Bool
private abbrev H := HermitianMat Q ℂ
private abbrev Dec := Fin 3 → POVM Bool Q
private abbrev Enc := X → MState Q

private def triple : (Bool × Bool × Bool) ≃ X where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv x := rfl
  right_inv x := by funext j; fin_cases j <;> rfl

private lemma sum_triples {G : Type*} [AddCommMonoid G] (f : X → G) :
    ∑ x : X, f x = ∑ t : Bool × Bool × Bool, f ![t.1, t.2.1, t.2.2] :=
  (Fintype.sum_equiv triple _ _ (fun _ ↦ rfl)).symm

private def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- **Mean success of a three-bit, one-qubit random access code.** Average the probability of
recovering $x_j$ over all eight strings $x$ and all three requested bits $j$. An encoding assigns
an arbitrary qubit density state to each string; each decoder is a two-outcome POVM. There is no
restriction to pure states, unbiased effects or projective measurements.

Source: A. Ambainis, D. Leung, L. Mančinska and M. Ozols, *Quantum Random Access Codes with
Shared Randomness*,
[arXiv:0810.2937v3, §3.4, (54)–(55), p. 17](https://arxiv.org/pdf/0810.2937v3#page=17),
for the uniform average for a fixed pure encoding and orthogonal decoders. Section 3.7 and
Appendix B treat mixed states and binary POVMs. -/
def meanSuccess (E : (Fin 3 → Bool) → MState (Fin 2)) (D : Fin 3 → POVM Bool (Fin 2)) : ℝ :=
  (∑ x : Fin 3 → Bool, ∑ j : Fin 3, ((D j).measure (E x) (x j) : ℝ)) / 24

private def difference (D : POVM Bool Q) : H := D.mats false - D.mats true
private def center (ρ : MState Q) : H := ρ.M - (1/2 : ℝ) • 1
private def signedSum (D : Dec) (x : X) : H := ∑ j, sgn (x j) • difference (D j)

private lemma unitH : inner ℝ (1 : H) (1 : H) = 2 := by rw [HermitianMat.inner_one]; norm_num

private lemma sum_effects (D : POVM Bool Q) : D.mats false + D.mats true = 1 := by
  simpa [add_comm] using D.normalized

-- Positivity, not idempotence, bounds the length of the difference of the two effects.
private lemma difference_bound (D : POVM Bool Q) : inner ℝ (difference D) (difference D) ≤ 2 := by
  have h := congrArg (fun A : H ↦ inner ℝ A A) (sum_effects D)
  simp only [HermitianMat.inner_add_left, HermitianMat.inner_add_right, unitH] at h
  simp only [difference, HermitianMat.inner_sub_left, HermitianMat.inner_sub_right]
  linarith [HermitianMat.inner_ge_zero (D.nonneg true) (D.nonneg false),
    HermitianMat.inner_ge_zero (D.nonneg false) (D.nonneg true)]

private lemma center_bound (ρ : MState Q) : inner ℝ (center ρ) (center ρ) ≤ 1/2 := by
  have h := HermitianMat.inner_le_mul_trace ρ.nonneg ρ.nonneg
  rw [ρ.tr] at h
  simp only [center, HermitianMat.inner_sub_left, HermitianMat.inner_sub_right,
    HermitianMat.inner_smul_left, HermitianMat.inner_smul_right, HermitianMat.inner_one,
    HermitianMat.one_inner, HermitianMat.trace_sub, HermitianMat.trace_smul,
    HermitianMat.trace_one, ρ.tr, Fintype.card_fin]
  norm_num only [Nat.cast_ofNat]; linarith

private lemma measured (D : POVM Bool Q) (ρ : MState Q) (b : Bool) :
    2 * (D.measure ρ b : ℝ) = 1 + sgn b * inner ℝ (difference D) ρ.M := by
  have h := congrArg (fun A : H ↦ inner ℝ A ρ.M) (sum_effects D)
  simp only [HermitianMat.inner_add_left, HermitianMat.one_inner, ρ.tr] at h
  change 2 * inner ℝ (D.mats b) ρ.M = _
  cases b <;> simp only [sgn, difference, inner_sub_left, Bool.false_eq_true,
    ite_false, ite_true, one_mul, neg_one_mul] <;> linarith

private lemma signs_cancel (D : Dec) : (∑ x : X, signedSum D x) = 0 := by
  rw [sum_triples]; simp [signedSum, Fintype.sum_prod_type, Fin.sum_univ_three, sgn]; abel

private lemma variance (D : Dec) : (∑ x : X, inner ℝ (signedSum D x) (signedSum D x)) ≤ 48 := by
  have he : (∑ x : X, inner ℝ (signedSum D x) (signedSum D x)) =
      8 * ∑ j, inner ℝ (difference (D j)) (difference (D j)) := by
    rw [sum_triples]
    simp only [signedSum, inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, sgn]; ring
  rw [he, Fin.sum_univ_three]
  linarith [difference_bound (D 0), difference_bound (D 1), difference_bound (D 2)]

private lemma bias (E : Enc) (D : Dec) :
    2 * (∑ x : X, ∑ j, ((D j).measure (E x) (x j) : ℝ)) =
    24 + ∑ x : X, inner ℝ (signedSum D x) (center (E x)) := by
  have per (x : X) : (∑ j : Fin 3, 2 * ((D j).measure (E x) (x j) : ℝ)) =
      3 + inner ℝ (signedSum D x) (E x).M := by
    simp_rw [measured]; simp [Finset.sum_add_distrib, signedSum, sum_inner]
  have hzero : ∑ x : X, inner ℝ (signedSum D x) ((1/2 : ℝ) • (1 : H)) = 0 := by
    rw [← sum_inner, signs_cancel]; simp
  simp_rw [center, inner_sub_right]; rw [Finset.sum_sub_distrib, hzero, sub_zero]
  simp_rw [Finset.mul_sum, per]; norm_num [Finset.sum_add_distrib]

private lemma upper (E : Enc) (D : Dec) : meanSuccess E D ≤ (1 + 1 / Real.sqrt 3) / 2 := by
  let r := Real.sqrt 3
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hsq : r^2 = 3 := Real.sq_sqrt (by norm_num)
  -- Complete a square in the real Hilbert space of Hermitian matrices.
  have per (x : X) : 4*r * inner ℝ (signedSum D x) (center (E x)) ≤
      inner ℝ (signedSum D x) (signedSum D x) + 6 := by
    let A := signedSum D x
    let B := center (E x)
    have h := HermitianMat.inner_self_nonneg (A := A - (2*r) • B)
    simp only [HermitianMat.inner_sub_left, HermitianMat.inner_sub_right,
      HermitianMat.inner_smul_left, HermitianMat.inner_smul_right] at h
    rw [HermitianMat.inner_comm B A] at h
    change 4*r * inner ℝ A B ≤ inner ℝ A A + 6
    have h12 : 2*r * (2*r * inner ℝ B B) = 12 * inner ℝ B B := by
      linear_combination 4 * inner ℝ B B * hsq
    linarith [center_bound (E x)]
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ per i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hh
  have cnt : (∑ _x : X, (6 : ℝ)) = 48 := by norm_num
  rw [cnt] at hh
  have hh' : r * (∑ x : X, inner ℝ (signedSum D x) (center (E x))) ≤ 24 := by
    linarith [variance D]
  have hb := bias E D
  unfold meanSuccess; change _ ≤ (1 + 1/r)/2
  have bmul := mul_le_mul_of_nonneg_left hb.le hr.le
  field_simp [hr.ne']; nlinarith

/-! ## B. Pure cube states and Pauli measurements -/

private abbrev M := Matrix Q Q ℂ

private def bloch (a b c : ℝ) : M :=
  !![(1+(c:ℂ))/2, ((a:ℂ)-I*(b:ℂ))/2; ((a:ℂ)+I*(b:ℂ))/2, (1-(c:ℂ))/2]

private lemma bloch_hermitian (a b c : ℝ) : (bloch a b c).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bloch, Matrix.conjTranspose_apply]; ring

private lemma bloch_idempotent (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    bloch a b c * bloch a b c = bloch a b c := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [bloch, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> nlinarith

private def blochH (a b c : ℝ) : H := ⟨bloch a b c, bloch_hermitian a b c⟩

private def sphereState (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : MState Q where
  M := blochH a b c
  nonneg := by
    apply HermitianMat.zero_le_iff.mpr
    have hp := Matrix.posSemidef_self_mul_conjTranspose (bloch a b c)
    rw [(bloch_hermitian a b c).eq, bloch_idempotent a b c h] at hp; exact hp
  tr := by
    rw [HermitianMat.trace_eq_re_trace]; change (bloch a b c).trace.re = 1
    simp [bloch, Matrix.trace, Fin.sum_univ_two]; ring

private def coord (x : X) (j : Fin 3) := sgn (x j) / Real.sqrt 3

private lemma cube_unit (x : X) : (coord x 0)^2 + (coord x 1)^2 + (coord x 2)^2 = 1 := by
  have hh (s : Bool) : (sgn s)^2 = 1 := by cases s <;> norm_num [sgn]
  simp only [coord, div_pow, hh, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- **Cube encoding of three bits into one qubit.** The string $x$ is encoded as the density
matrix $(I+r_0X+r_1Y+r_2Z)/2$, where $r_j=(-1)^{x_j}/\sqrt{3}$. These eight Bloch vectors
are the vertices of an inscribed cube; bit zero gives the positive sign and bit one the
negative sign.

Source: A. Ambainis, D. Leung, L. Mančinska and M. Ozols, *Quantum Random Access Codes with
Shared Randomness*,
[arXiv:0810.2937v3, §3.3.2, (50)–(51), p. 15](https://arxiv.org/pdf/0810.2937v3#page=15).
In §1.2, p. 3, the authors attribute the three-bit generalization to Chuang, as mentioned in
Ambainis et al. [2, 3], not consulted here. -/
def cubeEncoding (x : Fin 3 → Bool) : MState (Fin 2) :=
  let r (j : Fin 3) : ℂ := ((if x j then -1 else 1 : ℝ) / Real.sqrt 3 : ℝ)
  { M := ⟨!![(1+r 2)/2, (r 0-I*r 1)/2; (r 0+I*r 1)/2, (1-r 2)/2],
      by exact bloch_hermitian (coord x 0) (coord x 1) (coord x 2)⟩
    nonneg := by exact (sphereState _ _ _ (cube_unit x)).nonneg
    tr := by exact (sphereState _ _ _ (cube_unit x)).tr }

private def axis (j : Fin 3) := pauliMatrix (.inr j)

private def effect (j : Fin 3) (s : Bool) : H :=
  (1/2 : ℝ) • ((1 : H) + sgn s • ⟨axis j, pauliMatrix_selfAdjoint _⟩)

private lemma effect_nonneg (j : Fin 3) (s : Bool) : 0 ≤ effect j s := by
  apply HermitianMat.zero_le_iff.mpr
  have hp := Matrix.posSemidef_self_mul_conjTranspose (effect j s).mat
  rw [(effect j s).H.eq] at hp
  convert hp using 1
  let A := (1/2 : ℝ) • ((1 : M) + sgn s • axis j)
  change A = A * A
  dsimp only [A]; ext a b
  fin_cases j <;> cases s <;> fin_cases a <;> fin_cases b <;>
    norm_num [axis, pauliMatrix, sgn, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ext_iff]

/-- **Pauli decoder for the three-bit random access code.** For the requested index $j$ measure
$X,Y,Z$ respectively. The two effects $(I+\sigma_j)/2$ and $(I-\sigma_j)/2$ return the bits
zero and one, respectively.

Source: A. Ambainis, D. Leung, L. Mančinska and M. Ozols, *Quantum Random Access Codes with
Shared Randomness*,
[arXiv:0810.2937v3, §§3.3.1–3.3.2, pp. 14–15](https://arxiv.org/pdf/0810.2937v3#page=14),
Fig. 6 and (49)–(50). The three-bit construction is credited on p. 3 to Chuang, as reported in
[2, 3], not consulted here. -/
def pauliDecoder (j : Fin 3) : POVM Bool (Fin 2) where
  mats s := (1/2 : ℝ) • ((1 : HermitianMat (Fin 2) ℂ) + (if s then -1 else 1 : ℝ) •
    ⟨pauliMatrix (.inr j), pauliMatrix_selfAdjoint _⟩)
  nonneg := by exact effect_nonneg j
  normalized := by
    rw [Fintype.sum_bool]; apply Subtype.ext
    change (1/2 : ℝ) • ((1 : M) + (-1 : ℝ) • axis j) +
      (1/2 : ℝ) • ((1 : M) + (1 : ℝ) • axis j) = 1
    module

private lemma born (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (j : Fin 3) (s : Bool) :
    ((pauliDecoder j).measure (sphereState a b c h) s : ℝ) = (1 + sgn s * ![a,b,c] j)/2 := by
  change inner ℝ (effect j s) (sphereState a b c h).M = _
  rw [HermitianMat.inner_eq_re_trace]
  change ((((1/2 : ℝ) • ((1 : M) + sgn s • axis j)) * bloch a b c).trace.re) = _
  fin_cases j <;> cases s <;>
    simp [axis, pauliMatrix, bloch, sgn, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.one_apply, Complex.mul_re, Complex.mul_im, Complex.real_smul, Matrix.smul_apply] <;>
    ring

private lemma pointwise (x : X) (j : Fin 3) :
    ((pauliDecoder j).measure (cubeEncoding x) (x j) : ℝ) = (1 + 1 / Real.sqrt 3)/2 := by
  change ((pauliDecoder j).measure (sphereState _ _ _ (cube_unit x)) (x j) : ℝ) = _
  rw [born]
  have hc : ![coord x 0, coord x 1, coord x 2] j = coord x j := by fin_cases j <;> rfl
  rw [hc]; unfold coord; cases x j <;> simp [sgn, div_eq_mul_inv]

private lemma cube_pure (x : X) : ∃ ψ, cubeEncoding x = MState.pure ψ := by
  apply (cubeEncoding x).pure_iff_purity_one.mpr
  apply Subtype.ext
  change inner ℝ (cubeEncoding x).M (cubeEncoding x).M = 1
  rw [HermitianMat.inner_eq_re_trace]
  let A := bloch (coord x 0) (coord x 1) (coord x 2)
  change (A * A).trace.re = 1
  dsimp only [A]
  rw [bloch_idempotent _ _ _ (cube_unit x)]; exact congrArg Complex.re (cubeEncoding x).tr'

/-! ## C. The sharp three-to-one bound -/

/-- **Optimal three-bit, one-qubit random access code.** The largest uniform mean probability of
recovering a requested bit is $(1+1/\sqrt{3})/2$, over all qubit density-state encodings and all
three binary POVMs. The cube encoding consists of pure states, and its Pauli decoders attain
this probability for every string and every requested bit, not only on average.

Source: A. Ambainis, D. Leung, L. Mančinska and M. Ozols, *Quantum Random Access Codes with
Shared Randomness*,
[arXiv:0810.2937v3, (50)–(53), p. 15](https://arxiv.org/pdf/0810.2937v3#page=15),
Theorem 3, p. 19, and Theorem 4, pp. 20–21. On p. 3 the authors credit the three-bit
construction to Chuang, as reported in [2, 3], not consulted here. Theorems 3–4 bound worst-case
success with shared randomness. Here the optimum is stated for the uniform mean of a fixed
encoder and three binary POVMs; the cube code attains it without shared randomness. -/
theorem optimal_three_to_one :
    IsGreatest {p : ℝ | ∃ E : (Fin 3 → Bool) → MState (Fin 2), ∃ D : Fin 3 → POVM Bool (Fin 2),
      p = meanSuccess E D} ((1 + 1 / Real.sqrt 3)/2) ∧
    (∀ x, ∃ ψ, cubeEncoding x = MState.pure ψ) ∧
    (∀ x j, ((pauliDecoder j).measure (cubeEncoding x) (x j) : ℝ) = (1 + 1 / Real.sqrt 3)/2) := by
  refine ⟨⟨⟨cubeEncoding, pauliDecoder, ?_⟩, ?_⟩, cube_pure, pointwise⟩
  · simp [meanSuccess, pointwise]; ring
  · rintro _ ⟨E, D, rfl⟩; exact upper E D

end QubitRandomAccess
