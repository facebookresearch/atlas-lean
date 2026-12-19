/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.SignedMaskCorrelationMatrix

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Composition of signed mask-correlation matrices

`Cslib.Crypto.SymmetricKey.MaskCorrelation.signedMaskCorrelationMatrix_comp` expresses
composition of arbitrary binary maps of positive widths as multiplication of their signed
correlation matrices. The proof uses Walsh expansion over every intermediate mask.

The private helpers `Cslib.Crypto.SymmetricKey.MaskCorrelation.maskEquiv`,
`Cslib.Crypto.SymmetricKey.MaskCorrelation.entry_sum`, and
`Cslib.Crypto.SymmetricKey.MaskCorrelation.mask_expansion` identify masks with coordinate
subsets, express entries as averages against Walsh characters, and expand the output
sign function.

## Main results

* `Cslib.Crypto.SymmetricKey.MaskCorrelation.signedMaskCorrelationMatrix_comp`: the
  correlation of a composite map is the sum of products over all intermediate masks.

## References

J. Daemen, R. Govaerts and J. Vandewalle, “Correlation Matrices”, equations (15)–(16),
https://doi.org/10.1007/3-540-60590-8_21, with the mask indices transposed.

J. Daemen, *Cipher and Hash Function Design*, §5.4.2, equations (5.23)–(5.24),
https://cs.ru.nl/~joan/papers/JDA_Thesis_1995.pdf.
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Crypto.SymmetricKey.MaskCorrelation

open Cslib.Crypto.SymmetricKey.PilingUp

private def maskEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun u := Finset.univ.filter fun i => u i
  invFun s i := decide (i ∈ s)
  left_inv u := by
    funext i
    simp
  right_inv s := by
    ext i
    simp

private theorem entry_sum (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (S : (Fin n → Bool) → (Fin m → Bool)) (u : Fin n → Bool) (v : Fin m → Bool) :
    (correlationMatrix S u v : ℝ) =
      (∑ x : Fin n → Bool,
        StatMech.Probability.khc_walshChar (Finset.univ.filter fun i => u i) x *
          bitSign (parity v (S x))) / 2 ^ n := by
  rw [(signedMaskCorrelationMatrix_spec n m hn hm S u v).1]
  unfold StatMech.Probability.khc_fourierCoeff StatMech.Probability.bnt_uexp
  rw [Fintype.card_fin]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

private theorem mask_expansion (m ℓ : ℕ) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (T : (Fin m → Bool) → (Fin ℓ → Bool)) (w : Fin ℓ → Bool) (y : Fin m → Bool) :
    bitSign (parity w (T y)) =
      ∑ v : Fin m → Bool, (correlationMatrix T v w : ℝ) *
        StatMech.Probability.khc_walshChar (Finset.univ.filter fun i => v i) y := by
  rw [← StatMech.Probability.khc_fourier_expansion (fun z => bitSign (parity w (T z))) y]
  symm
  apply Fintype.sum_equiv (maskEquiv m)
  intro v
  rw [(signedMaskCorrelationMatrix_spec m ℓ hm hℓ T v w).1]
  rfl

/-- **Composition of signed mask-correlation matrices.** Let $n,m,\ell$ be positive widths.
Let $S$ be any fixed map from $n$-bit to $m$-bit vectors, and $T$ any fixed map from
$m$-bit to $\ell$-bit vectors. Write $C_F$ for the rational signed correlation matrix
of a map $F$, with input masks as rows and output masks as columns. For every input mask
$u$ and output mask $w$, the entry $C_{T\circ S}(u,w)$ is the sum of $C_S(u,v)C_T(v,w)$
over all $m$-bit masks $v$, including zero. Each matrix is normalized by its own input
size: $2^n$ for $S$ and $T\circ S$, and $2^m$ for $T$.

Source: J. Daemen, R. Govaerts and J. Vandewalle, “Correlation Matrices”, equations (15)–(16),
https://doi.org/10.1007/3-540-60590-8_21, with the mask indices transposed.

Source: J. Daemen, *Cipher and Hash Function Design*, §5.4.2, equations (5.23)–(5.24),
https://cs.ru.nl/~joan/papers/JDA_Thesis_1995.pdf. -/
public theorem signedMaskCorrelationMatrix_comp (n m ℓ : ℕ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (S : (Fin n → Bool) → (Fin m → Bool))
    (T : (Fin m → Bool) → (Fin ℓ → Bool)) (u : Fin n → Bool) (w : Fin ℓ → Bool) :
    correlationMatrix (T ∘ S) u w =
      ∑ v : Fin m → Bool, correlationMatrix S u v * correlationMatrix T v w
    := by
  classical
  apply Rat.cast_injective (α := ℝ)
  push_cast
  calc
    (correlationMatrix (T ∘ S) u w : ℝ) =
        (∑ x : Fin n → Bool,
          StatMech.Probability.khc_walshChar (Finset.univ.filter fun i => u i) x *
            bitSign (parity w (T (S x)))) / 2 ^ n :=
      entry_sum n ℓ hn hℓ (T ∘ S) u w
    _ = (∑ x : Fin n → Bool, ∑ v : Fin m → Bool,
        (StatMech.Probability.khc_walshChar (Finset.univ.filter fun i => u i) x *
          StatMech.Probability.khc_walshChar (Finset.univ.filter fun i => v i) (S x)) *
          (correlationMatrix T v w : ℝ)) / 2 ^ n := by
      simp_rw [mask_expansion m ℓ hm hℓ T w, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = ∑ v : Fin m → Bool,
        ((∑ x : Fin n → Bool,
          StatMech.Probability.khc_walshChar (Finset.univ.filter fun i => u i) x *
            StatMech.Probability.khc_walshChar (Finset.univ.filter fun i => v i) (S x)) /
          2 ^ n) * (correlationMatrix T v w : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_div]
      simp_rw [← Finset.sum_mul, div_mul_eq_mul_div]
    _ = ∑ v : Fin m → Bool,
        (correlationMatrix S u v : ℝ) * (correlationMatrix T v w : ℝ) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [entry_sum n m hn hm S u v]
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      symm
      let sign : ZMod 2 →+ Additive ℝ :=
        { toFun a := Additive.ofMul (bitSign (decide (a = 1)))
          map_zero' := by
            change bitSign (decide ((0 : ZMod 2) = 1)) = 1
            norm_num [bitSign]
          map_add' a b := by
            change bitSign (decide (a + b = 1)) =
              bitSign (decide (a = 1)) * bitSign (decide (b = 1))
            rw [decide_add_one, bitSign_xor] }
      have h := congrArg Additive.toMul
        (map_sum sign (fun i : Fin m => if v i && S x i then (1 : ZMod 2) else 0)
          Finset.univ)
      change bitSign (parity v (S x)) =
        ∏ i, bitSign (decide ((if v i && S x i then (1 : ZMod 2) else 0) = 1)) at h
      rw [h]
      unfold StatMech.Probability.khc_walshChar
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      cases hv : v i <;> cases hx : S x i <;>
        norm_num [hv, hx, bitSign, StatMech.Probability.khc_sign]

end Cslib.Crypto.SymmetricKey.MaskCorrelation

end
