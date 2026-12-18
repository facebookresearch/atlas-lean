/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.PiBijectiveRelationTensorKernelTransport
public import MathlibExtTest.LinearAlgebra.TensorProduct.FinitePiBijectiveReindexNonflatControls

/-!
# A mixed original coefficient family detects incorrect reindexing

The original third factor uses the lower coefficient and the original first
factor uses the upper coefficient. Swapping those factors moves a nonzero
quotient and nonflat tensor value into the first factor; retaining the old
coefficient order gives zero there. All values belong to the original quotients.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.FinitePiMixedCoefficientReindex

open MathlibExt.FiniteRelationCoefficient MathlibExt.PiRelationCoefficient
open MathlibExt.PiRelationReindex
open IntegralTwoRelationEndPairs IntegralTwoRelationQuotientControls
open NonflatTwoRelationTensorControls FinitePiRelationInteger FinitePiRelationNonflat
open FinitePiBijectiveReindexNonflat

/-- **The actual mixed three-factor coefficient family.**
Work over \(\mathbb Z\) with \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), and \(A=\operatorname{diag}(8,4)\).
The original pair \(X_2\) is lowerPair, while \(X_0,X_1\) are upperPair.
Each keeps its original relation companion and ordered End multiplication.

Source: derived here.
-/
def X (i : Fin 3) : relationEndPairs A := if i = 2 then lowerPair else upperPair

/-- **Original coefficient at the third factor.**
**Local data.** Work over \(\mathbb Z\), \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\), with \(e=\operatorname{swap}(0,2)\). The original family is \(X_2=\operatorname{lowerPair}\),
\(X_0=X_1=\operatorname{upperPair}\), \(q=[(g_0)_i]\), and \(t=[1_M\otimes(g_0)_i]\).

For the mixed original family \(X\), one has \(X_2=\operatorname{lowerPair}\).

Source: derived here.
-/
private theorem X_two : X (2 : Fin 3) = lowerPair := by simp only [X, if_pos rfl]

/-- **Original coefficient at the first factor.**
**Local data.** Work over \(\mathbb Z\), \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\), with \(e=\operatorname{swap}(0,2)\). The original family is \(X_2=\operatorname{lowerPair}\),
\(X_0=X_1=\operatorname{upperPair}\), \(q=[(g_0)_i]\), and \(t=[1_M\otimes(g_0)_i]\).

For the same mixed family, \(X_0=\operatorname{upperPair}\), since \(0\ne2\) in \(I\).

Source: derived here.
-/
private theorem X_zero : X (0 : Fin 3) = upperPair := by
  simp only [X, if_neg (by decide : (0 : Fin 3) ≠ 2)]

/-- **Original nonzero class of the second coordinate generator.**
**Local data.** Work over \(\mathbb Z\), \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\), with \(e=\operatorname{swap}(0,2)\). The original family is \(X_2=\operatorname{lowerPair}\),
\(X_0=X_1=\operatorname{upperPair}\), \(q=[(g_0)_i]\), and \(t=[1_M\otimes(g_0)_i]\).

Let \(C=V/\operatorname{range} A\), and let \(g_0,g_1\) be the original coordinate
generators. Then \([g_1]\ne0\) in \(C\), because the original upper quotient
action sends it to the already detected nonzero class \([2g_0]\).

Source: derived here.
-/
theorem original_gen1_class_nonzero : (Submodule.Quotient.mk gen1 : C) ≠ 0 := by
  intro h
  have hh := congrArg (relationQuotientEnd upperPair) h
  have hz : relationQuotientEnd upperPair (Submodule.Quotient.mk gen1) = 0 :=
    hh.trans (map_zero _)
  rw [upper_quotient_gen1] at hz
  exact twice_gen0_class_nonzero hz

/-- **Original constant generator class of the three-factor quotient.**
**Local data.** Work over \(\mathbb Z\), \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\), with \(e=\operatorname{swap}(0,2)\). The original family is \(X_2=\operatorname{lowerPair}\),
\(X_0=X_1=\operatorname{upperPair}\), \(q=[(g_0)_i]\), and \(t=[1_M\otimes(g_0)_i]\).

Let \(C_3=(I\to V)/\operatorname{range}(A_\Pi)\), with \(A\) in every factor.
The class \(q=[(g_0)_i]\) is the actual original quotient representative.

Source: derived here.
-/
def q : C₃ := Submodule.Quotient.mk (fun _ : Fin 3 => gen0)

/-- **The constant original quotient class is retained by the native swap.**
**Local data.** Work over \(\mathbb Z\), \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\), with \(e=\operatorname{swap}(0,2)\). The original family is \(X_2=\operatorname{lowerPair}\),
\(X_0=X_1=\operatorname{upperPair}\), \(q=[(g_0)_i]\), and \(t=[1_M\otimes(g_0)_i]\).

For the native \(e=\operatorname{swap}(0,2)\) and original \(q\),
\(\bar\rho_e(q)=q\) in the actual three-factor quotient.

Source: derived here.
-/
theorem q_swap : piReindexRelationQuotientIso e (fun _ : Fin 3 => A) q = q := by
  simp only [q, piReindexRelationQuotientIso_mk]
  rfl

/-- **Correct mixed reindexing has a nonzero original first-factor value.**
**Local data.** Work over \(\mathbb Z\), \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\), with \(e=\operatorname{swap}(0,2)\). The original family is \(X_2=\operatorname{lowerPair}\),
\(X_0=X_1=\operatorname{upperPair}\), \(q=[(g_0)_i]\), and \(t=[1_M\otimes(g_0)_i]\).

For \(X\), \(q\), and \(e\) above, let \(c_3\) be the earned original quotient
component chart. Then \(c_3(\bar b_{\Phi(X\circ e)}(\bar\rho_e(q)))_0=[g_1]\).
The actual coefficient at that factor is lowerPair because \(e(0)=2\).

Source: derived here.
-/
theorem correct_reindexed_quotient_first :
    piRelationQuotientChart (fun _ : Fin 3 => A)
      (relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) (fun k => X (e k)))
        (piReindexRelationQuotientIso e (fun _ : Fin 3 => A) q)) 0 =
      (Submodule.Quotient.mk gen1 : C) := by
  rw [q_swap]
  have h := LinearMap.congr_fun
    (piRelationQuotientChart_action (fun _ : Fin 3 => A) (fun k => X (e k))) q
  have h₀ := congrFun h (0 : Fin 3)
  have hv : piRelationQuotientChart (fun _ : Fin 3 => A)
      (relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) (fun k => X (e k))) q) 0 =
      relationQuotientEnd lowerPair (Submodule.Quotient.mk gen0) := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, q,
      piRelationQuotientChart_mk, e_zero, X_two] using h₀
  simpa only [relationQuotientEnd_mk, lower_gen0] using hv

/-- **Retaining the unreindexed coefficient gives zero on the same first factor.**
**Local data.** Work over \(\mathbb Z\), \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\), with \(e=\operatorname{swap}(0,2)\). The original family is \(X_2=\operatorname{lowerPair}\),
\(X_0=X_1=\operatorname{upperPair}\), \(q=[(g_0)_i]\), and \(t=[1_M\otimes(g_0)_i]\).

For the same \(q\), the original family \(X\) has upperPair at factor zero, so
\(c_3(\bar b_{\Phi(X)}(q))_0=0\). Since \([g_1]\ne0\), this detects a forgotten
coefficient reindexing in the preceding actual quotient square.

Source: derived here.
-/
theorem unreindexed_quotient_first_zero :
    piRelationQuotientChart (fun _ : Fin 3 => A)
      (relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) X) q) 0 = (0 : C) := by
  have h := LinearMap.congr_fun (piRelationQuotientChart_action (fun _ : Fin 3 => A) X) q
  have h₀ := congrFun h (0 : Fin 3)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, q,
    piRelationQuotientChart_mk, X_zero, relationQuotientEnd_mk,
    upper_gen0, Submodule.Quotient.mk_zero] using h₀

/-- **Original constant pure tensor class for the actual nonflat coefficient.**
**Local data.** Work over \(\mathbb Z\), \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\), with \(e=\operatorname{swap}(0,2)\). The original family is \(X_2=\operatorname{lowerPair}\),
\(X_0=X_1=\operatorname{upperPair}\), \(q=[(g_0)_i]\), and \(t=[1_M\otimes(g_0)_i]\).

Let \(M=\mathbb Z/2\mathbb Z\) and
\(Q_3=(M\otimes_{\mathbb Z}(I\to V))/J_3\), with the actual coefficient-range
submodule. Define \(t=[1_M\otimes(g_0)_i]\) in the original tensor quotient.

Source: derived here.
-/
def t : Q₃ := Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] (fun _ : Fin 3 => gen0))

/-- **The actual constant pure tensor class is retained by the native swap.**
**Local data.** Work over \(\mathbb Z\), \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\), with \(e=\operatorname{swap}(0,2)\). The original family is \(X_2=\operatorname{lowerPair}\),
\(X_0=X_1=\operatorname{upperPair}\), \(q=[(g_0)_i]\), and \(t=[1_M\otimes(g_0)_i]\).

For \(t\) and \(e\), the original tensor quotient transport satisfies
\(\rho_{M,e}(t)=t\); this tensors an already earned index isomorphism.

Source: derived here.
-/
theorem t_swap : piReindexTensorQuotientIso (M := M) e (fun _ : Fin 3 => A) t = t := by
  simp only [t, piReindexTensorQuotientIso_mk_tmul]
  rfl

/-- **Correct mixed reindexing gives a nonzero nonflat first-factor tensor value.**
**Local data.** Work over \(\mathbb Z\), \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\), with \(e=\operatorname{swap}(0,2)\). The original family is \(X_2=\operatorname{lowerPair}\),
\(X_0=X_1=\operatorname{upperPair}\), \(q=[(g_0)_i]\), and \(t=[1_M\otimes(g_0)_i]\).

Let \(c_{M,3}\) be the earned finite tensor component chart and
\(Q=(M\otimes_{\mathbb Z}V)/J\) the original one-factor quotient.
Then \(c_{M,3}(T_{\Phi(X\circ e)}(\rho_{M,e}(t)))_0=[1_M\otimes g_1]\).
The original one-factor detector proves that this class is nonzero.

Source: derived here.
-/
theorem correct_reindexed_tensor_first :
    finitePiTensorQuotientChart M (fun _ : Fin 3 => A)
      (tensorRelationEnd M (piRelationPair (fun _ : Fin 3 => A) (fun k => X (e k)))
        (piReindexTensorQuotientIso (M := M) e (fun _ : Fin 3 => A) t)) 0 =
      (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) := by
  rw [t_swap]
  have h := LinearMap.congr_fun
    (finitePiTensorQuotientChart_action (M := M) (fun _ : Fin 3 => A)
      (fun k => X (e k))) t
  have h₀ := congrFun h (0 : Fin 3)
  have hv : finitePiTensorQuotientChart M (fun _ : Fin 3 => A)
      (tensorRelationEnd M (piRelationPair (fun _ : Fin 3 => A) (fun k => X (e k))) t) 0 =
      tensorRelationEnd M lowerPair (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen0)) := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, t,
      finitePiTensorQuotientChart_mk_tmul, e_zero, X_two] using h₀
  exact hv.trans lower_tensor_gen0

/-- **Unreindexed mixed tensor coefficients kill the same first-factor value.**
**Local data.** Work over \(\mathbb Z\), \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\), with \(e=\operatorname{swap}(0,2)\). The original family is \(X_2=\operatorname{lowerPair}\),
\(X_0=X_1=\operatorname{upperPair}\), \(q=[(g_0)_i]\), and \(t=[1_M\otimes(g_0)_i]\).

For the same original \(t\) and actual coefficient module \(M\), the first
coefficient of \(X\) is upperPair. Its original tensor action is zero, so
\(c_{M,3}(T_{\Phi(X)}(t))_0=0\) in the original one-factor quotient.

Source: derived here.
-/
theorem unreindexed_tensor_first_zero :
    finitePiTensorQuotientChart M (fun _ : Fin 3 => A)
      (tensorRelationEnd M (piRelationPair (fun _ : Fin 3 => A) X) t) 0 = (0 : Q) := by
  have h := LinearMap.congr_fun
    (finitePiTensorQuotientChart_action (M := M) (fun _ : Fin 3 => A) X) t
  have h₀ := congrFun h (0 : Fin 3)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, t,
    finitePiTensorQuotientChart_mk_tmul, X_zero,
    upper_tensor_relationEnd_zero, LinearMap.zero_apply] using h₀

/-- **The actual mixed original quotient coefficient family changes under the swap.**
**Local data.** Work over \(\mathbb Z\), \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\), with \(e=\operatorname{swap}(0,2)\). The original family is \(X_2=\operatorname{lowerPair}\),
\(X_0=X_1=\operatorname{upperPair}\), \(q=[(g_0)_i]\), and \(t=[1_M\otimes(g_0)_i]\).

For \(X\) above, \(\Phi(X\circ e)\) and \(\Phi(X)\) induce unequal original
quotient End maps. Their values on the same \(q\) have first components
\([g_1]\ne0\) and zero, respectively.

Source: derived here.
-/
theorem actual_mixed_quotient_operators_unequal :
    relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) (fun k => X (e k))) ≠
      relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) X) := by
  intro h
  have hq := congrArg (fun b => piRelationQuotientChart (fun _ : Fin 3 => A) (b q) 0) h
  have hc : piRelationQuotientChart (fun _ : Fin 3 => A)
      (relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) (fun k => X (e k))) q) 0 =
      (Submodule.Quotient.mk gen1 : C) := by
    simpa only [q_swap] using correct_reindexed_quotient_first
  rw [hc, unreindexed_quotient_first_zero] at hq
  exact original_gen1_class_nonzero hq

/-- **The actual mixed nonflat tensor coefficient family changes under the swap.**
**Local data.** Work over \(\mathbb Z\), \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\), with \(e=\operatorname{swap}(0,2)\). The original family is \(X_2=\operatorname{lowerPair}\),
\(X_0=X_1=\operatorname{upperPair}\), \(q=[(g_0)_i]\), and \(t=[1_M\otimes(g_0)_i]\).

For \(M=\mathbb Z/2\mathbb Z\), the actual tensor quotient End maps induced by
\(\Phi(X\circ e)\) and \(\Phi(X)\) are unequal. The same original \(t\)
has first component \([1_M\otimes g_1]\ne0\) and zero under those maps.

Source: derived here.
-/
theorem actual_mixed_tensor_operators_unequal :
    tensorRelationEnd M (piRelationPair (fun _ : Fin 3 => A) (fun k => X (e k))) ≠
      tensorRelationEnd M (piRelationPair (fun _ : Fin 3 => A) X) := by
  intro h
  have ht := congrArg (fun b => finitePiTensorQuotientChart M
    (fun _ : Fin 3 => A) (b t) 0) h
  have hc : finitePiTensorQuotientChart M (fun _ : Fin 3 => A)
      (tensorRelationEnd M (piRelationPair (fun _ : Fin 3 => A) (fun k => X (e k))) t) 0 =
      (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) := by
    simpa only [t_swap] using correct_reindexed_tensor_first
  rw [hc, unreindexed_tensor_first_zero] at ht
  exact tensor_gen1_class_nonzero ht

end MathlibExtTest.FinitePiMixedCoefficientReindex
