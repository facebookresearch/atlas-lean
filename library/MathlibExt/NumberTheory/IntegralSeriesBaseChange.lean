/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Tactic

/-!
# Coefficient detection in integral power-series base change

An element of a tensor product involves only finitely many module elements. The rows of
coefficients of their series belong to a finite rank integer lattice. Expanding the rows
in a basis of the preimage of a coefficient submodule gives an integral tensor lift.

## References

* Brian Conrad, Math 248B, *Algebraic theory of q-expansions*, Lemma 2.6 and Proposition 2.7,
  p. 3, <https://math.stanford.edu/~conrad/248BPage/handouts/qexp.pdf>.
-/

namespace MathlibExt.NumberTheory

open Module TensorProduct
open scoped TensorProduct

private noncomputable def coeffMap (M : Type*) [AddCommGroup M] :
    M ⊗[ℤ] PowerSeries ℤ →ₗ[ℤ] (ℕ → M) := LinearMap.pi fun n ↦
  (TensorProduct.rid ℤ M).toLinearMap.comp ((PowerSeries.coeff n).lTensor M)

private lemma onTensor {M : Type*} [AddCommGroup M] (m : M) (s : PowerSeries ℤ) (n : ℕ) :
    coeffMap M (m ⊗ₜ[ℤ] s) n = PowerSeries.coeff n s • m := rfl

private lemma rewriteRows {M : Type*} [AddCommGroup M] (P : Submodule ℤ M)
    (x : M ⊗[ℤ] PowerSeries ℤ)
    (hx : ∀ n, coeffMap M x n ∈ P) : ∃ y : P ⊗[ℤ] PowerSeries ℤ, P.subtype.rTensor _ y=x := by
  classical
  obtain ⟨s,hs⟩ := TensorProduct.exists_finset x
  let m (i : s) := i.val.1
  let a (i : s) := i.val.2
  have ex : x = ∑ i : s, m i ⊗ₜ[ℤ] a i := hs.trans (Finset.sum_attach ..).symm
  let L : (s → ℤ) →ₗ[ℤ] M := (Pi.basisFun ℤ s).constr ℤ m
  have Lval (r : s → ℤ) : L r = ∑ i, r i • m i := by simp [L,Basis.constr_apply_fintype]
  let U := P.comap L
  have mem (n : ℕ) : (fun i ↦ PowerSeries.coeff n (a i)) ∈ U := by
    change L _ ∈ P; rw [Lval]; have h := hx n
    rw [ex,map_sum,Finset.sum_apply] at h; simpa only [onTensor] using h
  let row (n : ℕ) : U := ⟨_,mem n⟩
  let b := Free.chooseBasis ℤ U
  let t (j : Free.ChooseBasisIndex ℤ U) := PowerSeries.mk (fun n ↦ b.repr (row n) j)
  have series (i : s) : a i=∑ j, (b j).val i • t j := by
    apply PowerSeries.ext; intro n; rw [map_sum]
    have eq := congrArg (fun u : U ↦ u.val i) (b.sum_repr (row n))
    simp only [Submodule.coe_sum,SetLike.val_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at eq
    change (∑ j, b.repr (row n) j * (b j).val i) = PowerSeries.coeff n (a i) at eq
    refine eq.symm.trans (Finset.sum_congr rfl (fun j _ ↦ ?_))
    rw [zsmul_eq_mul,PowerSeries.coeff_intCast_mul]
    simp only [t,PowerSeries.coeff_mk,Int.cast_id]; ring
  let g (j : Free.ChooseBasisIndex ℤ U) : P := ⟨L (b j), (b j).prop⟩
  refine ⟨∑ j, g j ⊗ₜ[ℤ] t j,?_⟩; rw [ex,map_sum]
  simp only [LinearMap.rTensor_tmul,Submodule.subtype_apply,g,Lval,TensorProduct.sum_tmul]
  conv_rhs => arg 2; ext i; rw [series i,TensorProduct.tmul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl
  intro i _; exact TensorProduct.smul_tmul ..

/-- **Base change to integral power series is injective and detects coefficient submodules.**
For any abelian group $M$, the map sending $m\otimes s$ to the series with coefficients
$s_n m$ is injective. For $P\subseteq M$ its image meets the series with coefficients in
$P$ exactly in the image of $P\otimes_{\mathbb Z}\mathbb Z[[q]]$. Neither finite generation
nor torsion-freeness is assumed for $M$.

Source: Brian Conrad, Math 248B, *Algebraic theory of q-expansions*, Lemma 2.6 and Proposition
2.7, p. 3, <https://math.stanford.edu/~conrad/248BPage/handouts/qexp.pdf>. The finite row
lattice proof is derived here. -/
public theorem integral_series_base_change (M : Type*) [AddCommGroup M] :
    ∃ F : M ⊗[ℤ] PowerSeries ℤ →ₗ[ℤ] (ℕ → M),
      (∀ m s n, F (m ⊗ₜ[ℤ] s) n = PowerSeries.coeff n s • m) ∧ Function.Injective F ∧
      ∀ (P : Submodule ℤ M) x, (∀ n, F x n ∈ P) ↔ x ∈ LinearMap.range (P.subtype.rTensor _) := by
  refine ⟨coeffMap M,onTensor,?_,fun P x ↦ ⟨rewriteRows P x,?_⟩⟩
  · apply (injective_iff_map_eq_zero _).mpr; intro x h
    obtain ⟨y,rfl⟩ := rewriteRows (⊥ : Submodule ℤ M) x (fun n ↦ by simp [h])
    have := Subsingleton.elim y 0; simp [this]
  · rintro ⟨y,rfl⟩ n; induction y with
    | tmul m s =>
      rw [LinearMap.rTensor_tmul,onTensor]; exact P.smul_mem _ m.prop
    | add x y hx hy => simpa only [map_add,Pi.add_apply] using P.add_mem hx hy

end MathlibExt.NumberTheory
