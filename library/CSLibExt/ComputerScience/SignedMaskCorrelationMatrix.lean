/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Crypto.SymmetricKey.PilingUp
public import CSLibExt.Complexity.BooleanFunctions.KKL.KKLfromHC
public import Cslib.Probability.PMF
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Signed mask-correlation matrices

`Cslib.Crypto.SymmetricKey.MaskCorrelation.walshMatrix` records integer Walsh entries,
and `Cslib.Crypto.SymmetricKey.MaskCorrelation.correlationMatrix` normalizes them in `ℚ`.
Both matrices index input masks first and output masks second.

## Main results

* `Cslib.Crypto.SymmetricKey.MaskCorrelation.signedMaskCorrelationMatrix_spec`: for any
  dimensions, the signed entry is the Fourier–Walsh coefficient, the correlation of the
  parity-error bit, and twice its bias under uniform input, with both zero masks allowed.

## References

J. Daemen, R. Govaerts and J. Vandewalle, “Correlation Matrices”, Definition 1
and §4, https://doi.org/10.1007/3-540-60590-8_21 (with the mask index order transposed);
J. Daemen, *Cipher and Hash Function Design*, §5.4.2;
C. Carlet, *Boolean Functions for Cryptography and Coding Theory*, §2.3 and §3.4.
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Crypto.SymmetricKey.MaskCorrelation

open Cslib.Crypto.SymmetricKey.PilingUp

/-- For a map $S$ from $n$-bit to $m$-bit vectors, the integer Walsh matrix has input masks $u$ as
rows and output masks $v$ as columns. Its entry $W_S(u,v)$ is the sum over all $n$-bit inputs $x$ of
$+1$ if $u\cdot x=v\cdot S(x)$ and $-1$ otherwise, with both dot products taken modulo two. -/
noncomputable def walshMatrix {n m : ℕ} (S : (Fin n → Bool) → (Fin m → Bool)) :
    Matrix (Fin n → Bool) (Fin m → Bool) ℤ :=
  Matrix.of fun u v =>
    ∑ x : Fin n → Bool, (-1 : ℤ) ^ (parity u x ^^ parity v (S x)).toNat

/-- For a map $S$ from $n$-bit to $m$-bit vectors, the rational signed correlation at input mask $u$
and output mask $v$ is $C_S(u,v)=W_S(u,v)/2^n$, where $W_S(u,v)$ is the number of inputs on which
the two masked parities agree minus the number on which they disagree. -/
noncomputable def correlationMatrix {n m : ℕ} (S : (Fin n → Bool) → (Fin m → Bool)) :
    Matrix (Fin n → Bool) (Fin m → Bool) ℚ :=
  Matrix.of fun u v => (walshMatrix S u v : ℚ) / 2 ^ n

private theorem parity_sign_character {n : ℕ} (u x : Fin n → Bool) :
    bitSign (parity u x) =
      StatMech.Probability.khc_walshChar (Finset.univ.filter fun i => u i) x := by
  have h (s : Finset (Fin n)) :
      bitSign (decide (∑ i ∈ s, (if u i && x i then (1 : ZMod 2) else 0) = 1)) =
        ∏ i ∈ s, if u i then bitSign (x i) else 1 := by
    induction s using Finset.induction_on with
    | empty => simp [bitSign]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, decide_add_one, bitSign_xor, ih]
      congr 1
      cases hu : u i <;> cases hx : x i <;> norm_num [hu, hx, bitSign]
  unfold parity StatMech.Probability.khc_walshChar
  rw [Finset.prod_filter]
  exact h Finset.univ

private theorem correlationMatrix_eq_sum {n m : ℕ}
    (S : (Fin n → Bool) → (Fin m → Bool)) (u : Fin n → Bool) (v : Fin m → Bool) :
    (correlationMatrix S u v : ℝ) =
      (∑ x : Fin n → Bool, bitSign (parity u x ^^ parity v (S x))) / 2 ^ n := by
  simp only [correlationMatrix, walshMatrix, Matrix.of_apply]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  cases h : parity u x ^^ parity v (S x) <;> simp [bitSign]

private theorem uniform_correlation_eq_sum (n : ℕ) (f : (Fin n → Bool) → Bool) :
    correlation ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map f) =
      (∑ x : Fin n → Bool, bitSign (f x)) / 2 ^ n := by
  classical
  have hmap (b : Bool) :
      (((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map f) b).toReal =
        ∑ x : Fin n → Bool, if b = f x then ((2 : ℝ) ^ n)⁻¹ else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp)]
    simp [apply_ite, Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [correlation_eq_sum_sign]
  simp_rw [hmap, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite, ← Finset.sum_mul, div_eq_mul_inv]

/-- **Signed mask-correlation matrix of a binary map.** For any dimensions `n, m : ℕ` (at `0`,
`Fin 0 → Bool` is a singleton and empty parity is `false`) and any deterministic binary map, each
rational matrix entry, viewed in the reals, is the normalized Fourier–Walsh coefficient of the
output-component sign function at the input mask's support.
It is also the correlation of the parity-error bit under uniform input. If `p` is the
probability that the parities agree, the signed correlation is `2 * p - 1` and the signed
bias is `p - 1 / 2`, half the correlation. Both zero masks are allowed; no condition is
imposed on the output distribution or invertibility of the map.

Sources: J. Daemen, R. Govaerts and J. Vandewalle, “Correlation Matrices”, Definition 1
and §4, https://doi.org/10.1007/3-540-60590-8_21 (with the mask index order transposed);
J. Daemen, *Cipher and Hash Function Design*, §5.4.2;
C. Carlet,
*Boolean Functions for Cryptography and Coding Theory*, §2.3 and §3.4 (not read; unverified).
The theorem proved here holds for all natural widths `n, m : ℕ`, including zero widths. -/
public theorem signedMaskCorrelationMatrix_spec (n m : ℕ)
    (S : (Fin n → Bool) → (Fin m → Bool)) (u : Fin n → Bool) (v : Fin m → Bool) :
    let μ := (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map
      (fun x => parity u x ^^ parity v (S x))
    let p := (μ false).toReal
    (correlationMatrix S u v : ℝ) =
        StatMech.Probability.khc_fourierCoeff (fun x => bitSign (parity v (S x)))
          (Finset.univ.filter fun i => u i) ∧
      (correlationMatrix S u v : ℝ) = correlation μ ∧
      (correlationMatrix S u v : ℝ) = 2 * p - 1 ∧
      bias μ = p - 1 / 2 ∧
      (correlationMatrix S u v : ℝ) = 2 * bias μ
    := by
  classical
  let μ := (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map
    (fun x => parity u x ^^ parity v (S x))
  have hfourier : (correlationMatrix S u v : ℝ) =
      StatMech.Probability.khc_fourierCoeff (fun x => bitSign (parity v (S x)))
        (Finset.univ.filter fun i => u i) := by
    rw [correlationMatrix_eq_sum]
    unfold StatMech.Probability.khc_fourierCoeff StatMech.Probability.bnt_uexp
    rw [Fintype.card_fin]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [bitSign_xor, parity_sign_character, mul_comm]
  have hcorr : (correlationMatrix S u v : ℝ) = correlation μ := by
    rw [correlationMatrix_eq_sum, uniform_correlation_eq_sum]
  have hprob := pmf_bool_toReal_add μ
  refine ⟨hfourier, hcorr, ?_, rfl, ?_⟩
  · rw [hcorr]
    unfold correlation
    linarith
  · rw [hcorr, correlation_eq_two_mul_bias]

end Cslib.Crypto.SymmetricKey.MaskCorrelation
