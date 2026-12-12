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
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import MathlibExt.Combinatorics.Enumerative.SubspaceCount

/-!
# Mutually annihilating pairs of matrices of prescribed ranks

For a fixed square matrix `A`, the conditions `A * B = 0` and `B * A = 0` make `B` a map from the
quotient by the image of `A` to the kernel of `A`. Both spaces have dimension equal to the
nullity of `A`, and passing to this map preserves the rank of `B`.
-/

namespace Matrix.AnnihilatingPairs

open Module

private theorem card_surjections (K U W : Type*) [Field K] [Finite K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (r : ℕ) (hW : finrank K W = r) :
    Nat.card {f : U →ₗ[K] W // Function.Surjective f} =
      ∏ i ∈ Finset.range r, (Nat.card K ^ finrank K U - Nat.card K ^ i) := by
  classical
  let B := Module.finBasisOfFinrankEq K W hW
  let rows : (U →ₗ[K] W) ≃ₗ[K] (Fin r → Module.Dual K U) :=
    B.equivFun.congrRight.trans (LinearEquiv.linearMapPi K).symm
  have independent (f : U →ₗ[K] W) : Function.Surjective f ↔ LinearIndependent K (rows f) := by
    have hrows : rows f = f.dualMap ∘ B.dualBasis := by
      funext i
      ext x
      exact (B.dualBasis_apply i (f x)).symm
    rw [hrows, ← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot]
    refine ⟨B.dualBasis.linearIndependent.map' f.dualMap, fun hi ↦ ?_⟩
    simpa only [B.dualBasis.span_eq, disjoint_iff, top_inf_eq] using Submodule.range_ker_disjoint hi
  let e : {f : U →ₗ[K] W // Function.Surjective f} ≃
      {v : Fin r → Module.Dual K U // LinearIndependent K v} :=
    rows.toEquiv.subtypeEquiv independent
  rw [Nat.card_congr e]
  by_cases hr : r ≤ finrank K U
  · let : Fintype K := Fintype.ofFinite K
    have : Finite (Module.Dual K U) := Module.finite_of_finite K
    rw [card_linearIndependent (K := K) (V := Module.Dual K U) (by simpa using hr),
      Subspace.dual_finrank_eq, Nat.card_eq_fintype_card]
    exact Fin.prod_univ_eq_prod_range (fun i ↦ Fintype.card K ^ finrank K U - Fintype.card K ^ i) r
  · have : IsEmpty {v : Fin r → Module.Dual K U // LinearIndependent K v} :=
      ⟨fun v ↦ hr (by simpa using v.property.fintype_card_le_finrank)⟩
    rw [Nat.card_of_isEmpty]
    symm
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (lt_of_not_ge hr)) (Nat.sub_self _)

private def rangeFiberEquiv (K U W : Type*) [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] (S : Submodule K W) :
    {f : U →ₗ[K] W // f.range = S} ≃ {g : U →ₗ[K] S // Function.Surjective g} where
  toFun f := ⟨f.val.codRestrict S (fun x ↦ f.property.le (f.val.mem_range_self x)), by
    intro y
    obtain ⟨x, hx⟩ := f.property.ge y.property
    exact ⟨x, Subtype.ext hx⟩⟩
  invFun g := ⟨S.subtype.comp g.val, by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr g.property),
      S.range_subtype]⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem rank_card (K U W : Type*) [Field K] [Finite K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (r : ℕ) :
    Nat.card {f : U →ₗ[K] W // Module.finrank K f.range = r} =
      MathlibExt.gaussBinom (Nat.card K) (Module.finrank K W) r *
        ∏ i ∈ Finset.range r, (Nat.card K ^ Module.finrank K U - Nat.card K ^ i) := by
  classical
  have : Finite (U →ₗ[K] W) := Module.finite_of_finite K
  have : Finite W := Module.finite_of_finite K
  let := Fintype.ofFinite {S : Submodule K W // finrank K S = r}
  have fiber (S : {S : Submodule K W // finrank K S = r}) :
      Nat.card {f : U →ₗ[K] W // f.range = S.val} =
        ∏ i ∈ Finset.range r, (Nat.card K ^ finrank K U - Nat.card K ^ i) :=
    (Nat.card_congr (rangeFiberEquiv K U W S.val)).trans (card_surjections K U S.val r S.property)
  have e := Equiv.sigmaSubtypeFiberEquivSubtype (fun f : U →ₗ[K] W ↦ f.range)
    (p := fun f ↦ finrank K f.range = r) (q := fun S ↦ finrank K S = r) (fun _ ↦ Iff.rfl)
  rw [← Nat.card_congr e, Nat.card_sigma, Finset.sum_const_nat (fun S _ ↦ fiber S),
    Finset.card_univ, Fintype.card_eq_nat_card, Submodule.card_submodule_finrank_eq_gaussBinom]

private theorem fixed_card {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : V →ₗ[K] V) (b : ℕ) :
    Nat.card {B : V →ₗ[K] V // A.comp B = 0 ∧ B.comp A = 0 ∧ Module.finrank K B.range = b} =
      Nat.card {g : (V ⧸ A.range) →ₗ[K] A.ker // Module.finrank K g.range = b} := by
  let expand (g : (V ⧸ A.range) →ₗ[K] A.ker) := A.ker.subtype.comp (g.comp A.range.mkQ)
  have rank_expand (g : (V ⧸ A.range) →ₗ[K] A.ker) :
      Module.finrank K (expand g).range = Module.finrank K g.range := by
    dsimp only [expand]
    rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top]
    exact (g.range.equivMapOfInjective A.ker.subtype Subtype.val_injective).finrank_eq.symm
  let factor (B : V →ₗ[K] V) (h₁ : A.comp B = 0) (h₂ : B.comp A = 0) :
      (V ⧸ A.range) →ₗ[K] A.ker :=
    A.range.liftQ (B.codRestrict A.ker (fun x => DFunLike.congr_fun h₁ x)) (by
      rintro _ ⟨x, rfl⟩
      apply Subtype.ext
      exact DFunLike.congr_fun h₂ x)
  have expand_factor (B : V →ₗ[K] V) (h₁ : A.comp B = 0) (h₂ : B.comp A = 0) :
      expand (factor B h₁ h₂) = B := by
    ext x
    rfl
  apply Nat.card_congr
  refine {
    toFun := fun ⟨B, h₁, h₂, hb⟩ => ⟨factor B h₁ h₂, ?_⟩
    invFun := fun ⟨g, hg⟩ => ⟨expand g, ?_, ?_, (rank_expand g).trans hg⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [← rank_expand, expand_factor B h₁ h₂, hb]
  · ext x
    exact (g (A.range.mkQ x)).property
  · ext x
    have hz : A.range.mkQ (A x) = 0 := (Submodule.Quotient.mk_eq_zero A.range).mpr ⟨x, rfl⟩
    change ((g (A.range.mkQ (A x)) : A.ker) : V) = 0
    rw [hz, map_zero]
    rfl
  · rintro ⟨B, h₁, h₂, hb⟩
    exact Subtype.ext (expand_factor B h₁ h₂)
  · rintro ⟨g, hg⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := A.range.mkQ_surjective y
    rfl

private def rankNumber (q d r : ℕ) : ℕ :=
  MathlibExt.gaussBinom q d r * ∏ i ∈ Finset.range r, (q ^ d - q ^ i)

private theorem matrix_rank_card (K : Type*) [Field K] [Finite K] (n r : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // A.rank = r} = rankNumber (Nat.card K) n r := by
  let V := Fin n → K
  have e : {A : Matrix (Fin n) (Fin n) K // A.rank = r} ≃
      {f : V →ₗ[K] V // finrank K f.range = r} :=
    Matrix.toLin'.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
  exact (Nat.card_congr e).trans (by simpa [V, rankNumber] using rank_card K V V r)

private theorem mul_zero_iff_comp {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) : A * B = 0 ↔ A.toLin'.comp B.toLin' = 0 := by
  rw [← Matrix.toLin'_mul]
  exact ⟨fun h => by rw [h, map_zero], fun h => Matrix.toLin'.injective (by rwa [map_zero])⟩

private theorem fixed_matrix_card {K : Type*} [Field K] [Finite K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : ℕ) :
    Nat.card {B : Matrix (Fin n) (Fin n) K // A * B = 0 ∧ B * A = 0 ∧ B.rank = b} =
      rankNumber (Nat.card K) (n - A.rank) b := by
  let V := Fin n → K
  let f := A.toLin'
  have e : {B : Matrix (Fin n) (Fin n) K // A * B = 0 ∧ B * A = 0 ∧ B.rank = b} ≃
      {g : V →ₗ[K] V // f.comp g = 0 ∧ g.comp f = 0 ∧ finrank K g.range = b} :=
    Matrix.toLin'.toEquiv.subtypeEquiv fun B =>
      and_congr (mul_zero_iff_comp A B) (and_congr (mul_zero_iff_comp B A) Iff.rfl)
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := f.range.finrank_quotient_add_finrank
  change A.rank + finrank K f.ker = finrank K (Fin n → K) at h₁
  change finrank K (V ⧸ f.range) + A.rank = finrank K (Fin n → K) at h₂
  rw [finrank_fin_fun] at h₁ h₂
  have hk : finrank K f.ker = n - A.rank := by omega
  have hc : finrank K (V ⧸ f.range) = n - A.rank := by omega
  refine (Nat.card_congr e).trans ((fixed_card f b).trans ?_)
  simpa only [hk, hc, rankNumber] using rank_card K (V ⧸ f.range) f.ker b

end Matrix.AnnihilatingPairs

namespace Matrix

open AnnihilatingPairs

/-- **Mutually annihilating matrix pairs of prescribed ranks.** Let $q$ be the order of a finite
field. Write $R(d,r)=\binom{d}{r}_q\prod_{i=0}^{r-1}(q^d-q^i)$ for the number of $d\times d$
matrices of rank $r$. The number of ordered pairs $(A,B)$ of $n\times n$ matrices with
$AB=BA=0$, $\operatorname{rank} A=a$ and $\operatorname{rank} B=b$ is $R(n,a)R(n-a,b)$ if
$a+b\le n$, and zero otherwise. In dimension zero there is one pair, of ranks $(0,0)$.

Source: Y. Huang, *Mutually annihilating matrices, and a Cohen–Lenstra series for the nodal
singularity*, Journal of Algebra 619 (2023), 26–50,
[DOI](https://doi.org/10.1016/j.jalgebra.2022.11.021),
read in [arXiv:2110.15566v3](https://arxiv.org/pdf/2110.15566v3), §3.1, (3.1)–(3.3), p. 8.
Huang identifies all partners of a fixed $A$ with linear maps from the quotient by its image
to its kernel, counts those partners without fixing their rank, and gives the square-matrix
count at fixed nullity. The joint count with both ranks prescribed, including the impossible
ranks and the empty dimension, is derived here. -/
public theorem natCard_mutually_annihilating_rank_pairs (K : Type*) [Field K] [Finite K]
    (n a b : ℕ) :
    let q := Nat.card K
    let R (d r : ℕ) := MathlibExt.gaussBinom q d r * ∏ i ∈ Finset.range r, (q ^ d - q ^ i)
    Nat.card {p : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K //
      p.1 * p.2 = 0 ∧ p.2 * p.1 = 0 ∧ p.1.rank = a ∧ p.2.rank = b} =
      if a + b ≤ n then R n a * R (n - a) b else 0 := by
  classical
  let M := Matrix (Fin n) (Fin n) K
  let U := {A : M // A.rank = a}
  let F (A : U) := {B : M // A.val * B = 0 ∧ B * A.val = 0 ∧ B.rank = b}
  let e : {p : M × M // p.1 * p.2 = 0 ∧ p.2 * p.1 = 0 ∧ p.1.rank = a ∧ p.2.rank = b} ≃
      (Σ A : U, F A) := {
    toFun := fun ⟨⟨A, B⟩, hAB, hBA, ha, hb⟩ => ⟨⟨A, ha⟩, ⟨B, hAB, hBA, hb⟩⟩
    invFun := fun ⟨⟨A, ha⟩, ⟨B, hAB, hBA, hb⟩⟩ => ⟨(A, B), hAB, hBA, ha, hb⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let q := Nat.card K
  let _ := Fintype.ofFinite U
  have hF (A : U) : Nat.card (F A) = rankNumber q (n - a) b := by
    simpa only [F, A.property] using fixed_matrix_card A.val b
  change Nat.card _ = if a + b ≤ n then rankNumber q n a * rankNumber q (n - a) b else 0
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_const_nat (fun A _ => hF A),
    Finset.card_univ, Fintype.card_eq_nat_card, matrix_rank_card]
  split_ifs with h
  · rfl
  · by_cases ha : n < a
    · simp [rankNumber, MathlibExt.gaussBinom_eq_zero_of_lt q n a ha, q]
    · have hb : n - a < b := by omega
      simp [rankNumber, MathlibExt.gaussBinom_eq_zero_of_lt q (n - a) b hb, q]

end Matrix
