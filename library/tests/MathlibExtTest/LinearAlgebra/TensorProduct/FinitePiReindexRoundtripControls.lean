/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.PiBijectiveRelationTensorCoherence
public import MathlibExtTest.LinearAlgebra.TensorProduct.FinitePiMixedCoefficientReindexControls

/-!
# Actual inverse and composed finite reindexing on nonflat classes

The original nonzero class is moved by the earned swap isomorphism and recovered
by its actual native inverse. The two-swap composite retains the same class,
and composing transport with first-factor restriction preserves the computed
nonzero factor. No flatness or tensor exactness result is inferred.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.FinitePiReindexRoundtrip

open MathlibExt.FiniteRelationCoefficient MathlibExt.PiRelationCoefficient
open MathlibExt.PiRelationReindex
open IntegralTwoRelationEndPairs NonflatTwoRelationTensorControls
open FinitePiRelationNonflat FinitePiBijectiveReindexNonflat

/-- **Actual original nonflat tensor class is recovered by inverse transport.**
**Local data.** Work over \(\mathbb Z\) with \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\). Here \(e=\operatorname{swap}(0,2)\), \(w_2=[1_M\otimes\operatorname{Pi.single}(2,g_1)]\), and
\(v_0=\rho_{M,e}(w_2)\).

Let \(M=\mathbb Z/2\mathbb Z\), \(A=\operatorname{diag}(8,4)\) in each
\(\operatorname{Fin}3\) factor, and \(e=\operatorname{swap}(0,2)\).
For the original \(w_2\ne0\) and \(v_0=\rho_{M,e}(w_2)\),
the actual native inverse gives \(\rho_{M,e}^{-1}(v_0)=w_2\).

Source: derived here.
-/
theorem original_nonflat_inverse_roundtrip :
    (piReindexTensorQuotientIso (M := M) e (fun _ : Fin 3 => A)).symm v₀ = w₂ := by
  exact (piReindexTensorQuotientIso (M := M) e (fun _ : Fin 3 => A)).symm_apply_apply w₂

/-- **The actual composite finite swap transport equals its original composed map.**
**Local data.** Work over \(\mathbb Z\) with \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\). Here \(e=\operatorname{swap}(0,2)\), \(w_2=[1_M\otimes\operatorname{Pi.single}(2,g_1)]\), and
\(v_0=\rho_{M,e}(w_2)\).

For \(e\), \(M\), the original three-factor presentation, and \(w_2\),
the two earned tensor quotient maps satisfy
\(\rho_{M,e}(\rho_{M,e}(w_2))=\rho_{M,e;e}(w_2)\).
Every object is the original coefficient-range quotient.

Source: derived here.
-/
theorem original_nonflat_composed_swap :
    piReindexTensorQuotientIso (M := M) e (fun _ : Fin 3 => A)
        (piReindexTensorQuotientIso (M := M) e (fun _ : Fin 3 => A) w₂) =
      piReindexTensorQuotientIso (M := M) (e.trans e) (fun _ : Fin 3 => A) w₂ := by
  simpa only [LinearEquiv.trans_apply] using
    congrArg (fun c => c w₂)
      (piReindexTensorQuotientIso_trans (M := M) e e (fun _ : Fin 3 => A))

/-- **The original finite swap composes to the identity index map.**
**Local data.** Work over \(\mathbb Z\) with \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\). Here \(e=\operatorname{swap}(0,2)\), \(w_2=[1_M\otimes\operatorname{Pi.single}(2,g_1)]\), and
\(v_0=\rho_{M,e}(w_2)\).

For \(e=\operatorname{swap}(0,2):\operatorname{Fin}3\simeq\operatorname{Fin}3\),
the composite bijection satisfies \(e;e=\mathrm{id}\). This is a property of
the native index permutation, independently of any quotient comparison.

Source: derived here.
-/
theorem original_swap_involutive : e.trans e = Equiv.refl (Fin 3) := by
  simpa only [e] using Equiv.swap_swap (0 : Fin 3) 2

/-- **Two actual finite swap transports recover the original nonflat class.**
**Local data.** Work over \(\mathbb Z\) with \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\). Here \(e=\operatorname{swap}(0,2)\), \(w_2=[1_M\otimes\operatorname{Pi.single}(2,g_1)]\), and
\(v_0=\rho_{M,e}(w_2)\).

For \(M=\mathbb Z/2\mathbb Z\), the original three-factor presentation and
\(w_2=[1_M\otimes n_2]\), the composed earned maps satisfy
\(\rho_{M,e}(\rho_{M,e}(w_2))=w_2\). The original class is nonzero by its
third-factor detector, so the composition does not silently kill it.

Source: derived here.
-/
theorem original_nonflat_double_swap_roundtrip :
    piReindexTensorQuotientIso (M := M) e (fun _ : Fin 3 => A)
      (piReindexTensorQuotientIso (M := M) e (fun _ : Fin 3 => A) w₂) = w₂ := by
  rw [original_nonflat_composed_swap]
  simp only [original_swap_involutive, piReindexTensorQuotientIso_refl]

end MathlibExtTest.FinitePiReindexRoundtrip
