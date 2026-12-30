/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Cardinality
import MathlibExt.Combinatorics.Enumerative.SubspaceCount

/-!
# The rank of a product with a fixed matrix over a finite field

Split the middle space into the kernel of the fixed matrix and a copy of its image. The second
component of a variable matrix determines its product rank. Once this component is fixed, the
remaining rank comes from the first component restricted to its kernel; the first component is
unconstrained on a complement. Count each rank stratum by its image and a frame in the dual.
-/

namespace Matrix.ProductRankCount

open Module MathlibExt

private def frames (q p b : ℕ) : ℕ := ∏ i ∈ Finset.range b, (q ^ p - q ^ i)

-- Choose coordinates on the target. The rows of a map are the images of the dual basis.
private theorem card_surjections (K U W : Type*) [Field K] [Finite K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (b : ℕ) (hW : Module.finrank K W = b) (hb : b ≤ Module.finrank K U) :
    Nat.card {f : U →ₗ[K] W // Function.Surjective f} =
      frames (Nat.card K) (Module.finrank K U) b := by
  classical
  let B := Module.finBasisOfFinrankEq K W hW
  let rows : (U →ₗ[K] W) ≃ (Fin b → Module.Dual K U) := {
    toFun := fun f ↦ f.dualMap ∘ B.dualBasis
    invFun := fun v ↦ B.equivFun.symm.toLinearMap.comp (LinearMap.pi v)
    left_inv := by
      intro f
      ext x
      apply B.equivFun.injective
      ext i
      simp [LinearMap.dualMap_apply]
    right_inv := by
      intro v
      funext i
      ext x
      change B.dualBasis i (B.equivFun.symm (fun j ↦ v j x)) = v i x
      rw [B.dualBasis_apply]
      exact congrFun (B.equivFun.apply_symm_apply (fun j ↦ v j x)) i }
  have independent (f : U →ₗ[K] W) : Function.Surjective f ↔ LinearIndependent K (rows f) := by
    change Function.Surjective f ↔ LinearIndependent K (f.dualMap ∘ B.dualBasis)
    rw [← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot]
    refine ⟨B.dualBasis.linearIndependent.map' f.dualMap, fun hi ↦ ?_⟩
    simpa only [B.dualBasis.span_eq, disjoint_iff, top_inf_eq] using Submodule.range_ker_disjoint hi
  let e : {f : U →ₗ[K] W // Function.Surjective f} ≃
      {v : Fin b → Module.Dual K U // LinearIndependent K v} := rows.subtypeEquiv independent
  let : Fintype K := Fintype.ofFinite K
  have : Finite (Module.Dual K U) := Module.finite_of_finite K
  rw [Nat.card_congr e,
    card_linearIndependent (K := K) (V := Module.Dual K U) (by simpa using hb),
    Subspace.dual_finrank_eq, frames, Nat.card_eq_fintype_card]
  exact Fin.prod_univ_eq_prod_range
    (fun i ↦ Fintype.card K ^ Module.finrank K U - Fintype.card K ^ i) b

-- Restriction to the image and inclusion into the ambient space are inverse operations.
private def rangeFiberEquiv (K U V : Type*) [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] (W : Submodule K V) :
    {f : U →ₗ[K] V // f.range = W} ≃ {g : U →ₗ[K] W // Function.Surjective g} where
  toFun f := ⟨f.val.codRestrict W (fun x ↦ f.property.le (f.val.mem_range_self x)), by
    intro y
    obtain ⟨x, hx⟩ := f.property.ge y.property
    exact ⟨x, Subtype.ext hx⟩⟩
  invFun g := ⟨W.subtype.comp g.val, by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr g.property),
      W.range_subtype]⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem rank_maps (K U V : Type*) [Field K] [Finite K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (b : ℕ) (hb : b ≤ Module.finrank K U) :
    Nat.card {f : U →ₗ[K] V // Module.finrank K f.range = b} =
      MathlibExt.gaussBinom (Nat.card K) (Module.finrank K V) b *
        frames (Nat.card K) (Module.finrank K U) b := by
  classical
  have : Finite (U →ₗ[K] V) := Module.finite_of_finite K
  have : Finite V := Module.finite_of_finite K
  let := Fintype.ofFinite {W : Submodule K V // Module.finrank K W = b}
  have fiber (W : {W : Submodule K V // Module.finrank K W = b}) :
      Nat.card {f : U →ₗ[K] V // f.range = W.val} = frames (Nat.card K) (Module.finrank K U) b :=
    (Nat.card_congr (rangeFiberEquiv K U V W.val)).trans
      (card_surjections K U W.val b W.property hb)
  have e := Equiv.sigmaSubtypeFiberEquivSubtype (fun f : U →ₗ[K] V ↦ f.range)
    (p := fun f ↦ Module.finrank K f.range = b) (q := fun W ↦ Module.finrank K W = b)
    (fun _ ↦ Iff.rfl)
  rw [← Nat.card_congr e, Nat.card_sigma, Finset.sum_const_nat (fun W _ ↦ fiber W),
    Finset.card_univ, Fintype.card_eq_nat_card, Submodule.card_submodule_finrank_eq_gaussBinom]

private theorem matrix_split (K : Type*) [Field K] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (b c : ℕ) :
    Nat.card {B : Matrix (Fin n) (Fin p) K // B.rank = b ∧ (A * B).rank = c} =
      Nat.card (Σ Y : {Y : (Fin p → K) →ₗ[K] A.mulVecLin.range // Module.finrank K Y.range = c},
        {X : (Fin p → K) →ₗ[K] A.mulVecLin.ker // Module.finrank K (X.prod Y.val).range = b}) := by
  classical
  let f := A.mulVecLin
  obtain ⟨Q, hQ⟩ := f.ker.exists_isCompl
  let s := LinearMap.equivProdOfSurjectiveOfIsCompl (f.ker.projectionOnto Q hQ) f.rangeRestrict
    (Submodule.range_projectionOnto hQ) f.range_rangeRestrict
    (by simpa only [Submodule.ker_projectionOnto, LinearMap.ker_rangeRestrict] using hQ.symm)
  let e : Matrix (Fin n) (Fin p) K ≃ₗ[K]
      (((Fin p → K) →ₗ[K] f.ker) × ((Fin p → K) →ₗ[K] f.range)) :=
    (Matrix.toLin'.trans s.congrRight).trans (LinearMap.prodEquiv K).symm
  apply Nat.card_congr
  refine (e.toEquiv.subtypeEquiv (q := fun z =>
    Module.finrank K (z.1.prod z.2).range = b ∧ Module.finrank K z.2.range = c) ?_).trans ?_
  · intro B
    have hB : Module.finrank K ((e B).1.prod (e B).2).range = B.rank := by
      change Module.finrank K (s.toLinearMap.comp B.mulVecLin).range = _
      rw [LinearMap.range_comp]
      exact (s.submoduleMap B.mulVecLin.range).finrank_eq.symm
    have hAB : (A * B).rank = Module.finrank K (e B).2.range := by
      change Module.finrank K (Matrix.toLin' (A * B)).range = _
      rw [Matrix.toLin'_mul]
      change Module.finrank K (f.range.subtype.comp (e B).2).range = _
      rw [LinearMap.range_comp]
      exact (Submodule.equivMapOfInjective _ f.range.subtype_injective
        (e B).2.range).finrank_eq.symm
    rw [← hB, hAB]
    exact Iff.rfl
  · exact {
      toFun := fun ⟨⟨X, Y⟩, hX, hY⟩ => ⟨⟨Y, hY⟩, ⟨X, hX⟩⟩
      invFun := fun ⟨⟨Y, hY⟩, ⟨X, hX⟩⟩ => ⟨⟨X, Y⟩, hX, hY⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem fixed_y_count (K P N C : Type*) [Field K]
    [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    [AddCommGroup C] [Module K C]
    (Y : P →ₗ[K] C) (b : ℕ) (hcb : finrank K Y.range ≤ b) :
    Nat.card {X : P →ₗ[K] N // finrank K (X.prod Y).range = b} =
      Nat.card K ^ (finrank K N * finrank K Y.range) *
        Nat.card {f : Y.ker →ₗ[K] N // finrank K f.range = b - finrank K Y.range} := by
  classical
  obtain ⟨U, hU⟩ := Y.ker.exists_isCompl
  have hdim : finrank K U = finrank K Y.range := by
    have := Submodule.finrank_add_eq_of_isCompl hU
    have := Y.finrank_range_add_finrank_ker
    omega
  have hrank (X : P →ₗ[K] N) : finrank K (X.prod Y).range =
      finrank K Y.range + finrank K (X.domRestrict Y.ker).range := by
    have hk : finrank K (X.domRestrict Y.ker).ker = finrank K (X.prod Y).ker := by
      rw [LinearMap.ker_prod, inf_comm]
      exact (X.ker.submoduleOfEquivInf Y.ker).finrank_eq
    have := (X.prod Y).finrank_range_add_finrank_ker
    have := (X.domRestrict Y.ker).finrank_range_add_finrank_ker
    have := Y.finrank_range_add_finrank_ker
    omega
  let e : (P →ₗ[K] N) ≃ ((Y.ker →ₗ[K] N) × (U →ₗ[K] N)) :=
    (LinearMap.ofIsComplProdEquiv hU).symm.toEquiv
  let S := {f : Y.ker →ₗ[K] N // finrank K f.range = b - finrank K Y.range}
  calc
    _ = Nat.card (S × (U →ₗ[K] N)) := by
      apply Nat.card_congr
      refine (e.subtypeEquiv (q := fun z => finrank K z.1.range = b - finrank K Y.range)
        ?_).trans (Equiv.prodSubtypeFstEquivSubtypeProd
          (α := Y.ker →ₗ[K] N) (β := U →ₗ[K] N)
          (p := fun f => finrank K f.range = b - finrank K Y.range))
      intro X
      change finrank K (X.prod Y).range = b ↔
        finrank K (X.domRestrict Y.ker).range = b - finrank K Y.range
      rw [hrank]
      omega
    _ = _ := by
      rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := K) (V := U →ₗ[K] N),
        Module.finrank_linearMap, hdim, Nat.mul_comm (finrank K Y.range), Nat.mul_comm]

private theorem frames_add (q p c d : ℕ) (hc : c ≤ p) :
    frames q p (c + d) = frames q p c * (q ^ (c * d) * frames q (p - c) d) := by
  have term (i : ℕ) : q ^ p - q ^ (c + i) = q ^ c * (q ^ (p - c) - q ^ i) := by
    rw [Nat.mul_sub, ← pow_add, ← pow_add, show c + (p - c) = p by omega]
  simp only [frames, Finset.prod_range_add, term, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, ← pow_mul]

private theorem feasible_count (K : Type*) [Field K] [Finite K] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (b c : ℕ) (hp : b ≤ p) (hcb : c ≤ b)
    (hd : b - c ≤ n - A.rank) :
    Nat.card {B : Matrix (Fin n) (Fin p) K // B.rank = b ∧ (A * B).rank = c} =
      (Nat.card K) ^ (c * (n - A.rank - (b - c))) * gaussBinom (Nat.card K) (n - A.rank) (b - c) *
        gaussBinom (Nat.card K) A.rank c * frames (Nat.card K) p b := by
  classical
  let P := Fin p → K
  let N := A.mulVecLin.ker
  let C := A.mulVecLin.range
  let Yspace := {Y : P →ₗ[K] C // finrank K Y.range = c}
  let q := Nat.card K
  have hn : finrank K N = n - A.rank := by
    have hr := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hr
    change A.rank + finrank K N = n at hr
    omega
  have hC : finrank K C = A.rank := rfl
  have hP : finrank K P = p := Module.finrank_fin_fun K
  have hY : Nat.card Yspace = gaussBinom q A.rank c * frames q p c := by
    simpa only [hP, hC] using rank_maps K P C c (by omega)
  let _ : Finite (P →ₗ[K] C) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Finite (P →ₗ[K] N) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype Yspace := Fintype.ofFinite Yspace
  have fiber (Y : Yspace) : Nat.card {X : P →ₗ[K] N // finrank K (X.prod Y.val).range = b} =
      q ^ ((n - A.rank) * c) * (gaussBinom q (n - A.rank) (b - c) * frames q (p - c) (b - c)) := by
    have hy : finrank K Y.val.ker = p - c := by
      have h := Y.val.finrank_range_add_finrank_ker
      rw [Y.property, hP] at h
      omega
    rw [fixed_y_count K P N C Y.val b (Y.property.le.trans hcb), Y.property,
      rank_maps K Y.val.ker N (b - c) (by omega), hn, hy]
  have hs := matrix_split (p := p) K A b c
  rw [Nat.card_sigma, Finset.sum_const_nat (fun Y _ => fiber Y), Finset.card_univ,
    Fintype.card_eq_nat_card] at hs
  change _ = Nat.card Yspace * _ at hs
  rw [hY] at hs
  have hfr : frames q p b = frames q p c * (q ^ (c * (b - c)) * frames q (p - c) (b - c)) := by
    simpa only [Nat.add_sub_of_le hcb] using frames_add q p c (b - c) (by omega)
  have hex : (n - A.rank) * c = c * (n - A.rank - (b - c)) + c * (b - c) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hd, Nat.mul_comm]
  change _ = q ^ _ * gaussBinom q _ _ * gaussBinom q _ _ * frames q p b
  rw [hs, hfr, hex, pow_add]
  ac_rfl

end Matrix.ProductRankCount

namespace Matrix

open MathlibExt ProductRankCount

/-- **Counting matrices of prescribed rank with a prescribed product rank.** Let $A$ be a fixed
$m\times n$ matrix of rank $a$ over a finite field $K$ of order $q$. For natural numbers $p,b,c$,
count the $n\times p$ matrices $B$ of rank $b$ for which $AB$ has rank $c$. If
$b\le\min(n,p)$, $c\le\min(a,b)$, and $d=b-c\le n-a$, the count is
$q^{c(n-a-d)}\binom{n-a}{d}_q\binom{a}{c}_q\prod_{i=0}^{b-1}(q^p-q^i)$.
Otherwise the count is zero. Empty dimensions and the rank-zero matrix are included.

Source: R. W. Nóbrega, D. Silva and B. F. Uchôa-Filho, *On the Capacity of Multiplicative
Finite-Field Matrix Channels*, IEEE Transactions on Information Theory 59 (2013), 4949–4960,
[DOI](https://doi.org/10.1109/TIT.2013.2253542), read in
[arXiv:1105.6115v4](https://arxiv.org/pdf/1105.6115v4), (2), p. 2, and Theorem 3(1), (9),
p. 6. Their formula gives the conditional rank probability for a left transfer matrix uniform
at its given rank; their channel assumes the input column dimension is at least the other two
dimensions. The unnormalized count for a fixed left matrix in arbitrary dimensions is derived
here. -/
public theorem natCard_rank_eq_mul_rank_eq {K : Type*} [Field K] [Finite K] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (b c : ℕ) :
    Nat.card {B : Matrix (Fin n) (Fin p) K // B.rank = b ∧ (A * B).rank = c} =
      if b ≤ min n p ∧ c ≤ min A.rank b ∧ b - c ≤ n - A.rank then
        (Nat.card K) ^ (c * (n - A.rank - (b - c))) * gaussBinom (Nat.card K) (n - A.rank) (b - c) *
          gaussBinom (Nat.card K) A.rank c * ∏ i ∈ Finset.range b, (Nat.card K ^ p - Nat.card K ^ i)
      else 0 := by
  split_ifs with h
  · exact feasible_count K A b c (le_trans h.1 (min_le_right ..))
      (le_trans h.2.1 (min_le_right ..)) h.2.2
  · have : IsEmpty {B : Matrix (Fin n) (Fin p) K // B.rank = b ∧ (A * B).rank = c} := by
      refine ⟨fun ⟨B, hb, hc⟩ => h ?_⟩
      subst b; subst c
      refine ⟨le_min B.rank_le_height B.rank_le_width, rank_mul_le A B, ?_⟩
      have hlow := rank_mul_ge A B
      rw [Fintype.card_fin] at hlow
      omega
    exact Nat.card_of_isEmpty

end Matrix
