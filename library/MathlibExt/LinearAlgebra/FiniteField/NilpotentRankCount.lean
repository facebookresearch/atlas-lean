/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import MathlibExt.LinearAlgebra.FiniteField.NilpotentCount
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projection
import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.Combinatorics.Enumerative.SubspaceCount

/-!
# Nilpotent matrices of prescribed rank over a finite field

For each subspace `W`, there are as many nilpotent endomorphisms landing in `W` as maps
from the coordinate space of dimension `n - 1` into `W`. The first count uses the total
nilpotent count on `W` itself. Subtracting the counts for proper subspaces gives equality
for each exact image, hence for each rank.
-/

namespace Matrix.NilpotentRanks

/-- If `f ∘ g` dies after `n` steps, `g ∘ f` dies after one more step. -/
private theorem nilpotent_flip {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] (f : V →ₗ[K] U) (g : U →ₗ[K] V)
    (h : IsNilpotent (f.comp g)) : IsNilpotent (g.comp f) := by
  obtain ⟨n, hn⟩ := h
  have comm : (g.comp f).comp g = g.comp (f.comp g) := rfl
  refine ⟨n + 1, ?_⟩
  rw [Module.End.iterate_succ, ← LinearMap.comp_assoc,
    Module.End.commute_pow_left_of_commute comm n, hn]
  simp

private theorem bounded_nil (K V : Type*) [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (W : Submodule K V) :
    Nat.card {T : Module.End K V // IsNilpotent T ∧ T.range ≤ W} =
      Nat.card K ^ ((Module.finrank K V - 1) * Module.finrank K W) := by
  obtain ⟨C, hC⟩ := exists_isCompl W
  -- First corestrict to W. Composing with the inclusion in the other order gives the W-block.
  let corestrict : {T : Module.End K V // IsNilpotent T ∧ T.range ≤ W} ≃
      {f : V →ₗ[K] W // IsNilpotent (f.comp W.subtype)} := {
    toFun := fun T ↦ by
      let f := T.val.codRestrict W (fun x ↦ T.property.2 (T.val.mem_range_self x))
      exact ⟨f, nilpotent_flip W.subtype f T.property.1⟩
    invFun := fun f ↦ ⟨W.subtype.comp f.val, nilpotent_flip f.val W.subtype f.property, by
      rintro _ ⟨x, rfl⟩
      exact (f.val x).property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  -- Restrict along W and C; only the W-block carries a nilpotence condition.
  let split : (Module.End K W × (C →ₗ[K] W)) ≃ₗ[K] (V →ₗ[K] W) :=
    LinearMap.ofIsComplProdEquiv hC
  let blocks : {f : V →ₗ[K] W // IsNilpotent (f.comp W.subtype)} ≃
      {p : Module.End K W × (C →ₗ[K] W) // IsNilpotent p.1} :=
    split.symm.toEquiv.subtypeEquiv (fun _ ↦ Iff.rfl)
  rw [Nat.card_congr (corestrict.trans (blocks.trans Equiv.prodSubtypeFstEquivSubtypeProd)),
    Nat.card_prod, Module.End.natCard_isNilpotent K W,
    Module.natCard_eq_pow_finrank (K := K) (V := C →ₗ[K] W), Module.finrank_linearMap,
    ← pow_add]
  by_cases hW : Module.finrank K W = 0
  · simp [hW]
  · rw [Nat.mul_comm (Module.finrank K W) (Module.finrank K W - 1), ← Nat.add_mul]
    have hdim := Submodule.finrank_add_eq_of_isCompl hC
    have : Module.finrank K W - 1 + Module.finrank K C = Module.finrank K V - 1 := by omega
    rw [this]

/-- On a finite poset, the cardinalities over principal lower sets determine the fiber sizes. -/
private theorem exact_fiber_eq_of_le {X Y P : Type*} [Finite X] [Finite Y] [Finite P]
    [PartialOrder P] (f : X → P) (g : Y → P)
    (h : ∀ p, Nat.card {x // f x ≤ p} = Nat.card {y // g y ≤ p}) (p : P) :
    Nat.card {x // f x = p} = Nat.card {y // g y = p} := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite P
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h ⊢
  induction p using (wellFounded_lt : WellFounded ((· < ·) : P → P → Prop)).induction with
  | h p ih =>
    let s := Finset.univ.filter (· ≤ p)
    let F (q : P) := (Finset.univ.filter (fun x => f x = q)).card
    let G (q : P) := (Finset.univ.filter (fun y => g y = q)).card
    have total : ∑ q ∈ s, F q = ∑ q ∈ s, G q := calc
      _ = _ := Finset.sum_card_fiberwise_eq_card_filter Finset.univ s f
      _ = (Finset.univ.filter (fun y => g y ∈ s)).card := by simpa [s] using h p
      _ = _ := (Finset.sum_card_fiberwise_eq_card_filter Finset.univ s g).symm
    have strict : ∑ q ∈ s.erase p, F q = ∑ q ∈ s.erase p, G q := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
      exact ih q (lt_of_le_of_ne (Finset.mem_filter.mp hmem).2 hne)
    have hp : p ∈ s := by simp [s]
    rw [← Finset.add_sum_erase s F hp, ← Finset.add_sum_erase s G hp, strict] at total
    exact Nat.add_right_cancel total

open Module

/-- In coordinates on `W`, a map with image `W` is a matrix with independent rows. -/
private noncomputable def rangeFrames {K : Type*} [Field K] {n m r : ℕ}
    (W : Submodule K (Fin n → K)) (hW : finrank K W = r) :
    {f : (Fin m → K) →ₗ[K] (Fin n → K) // f.range = W} ≃
      {v : Fin r → Fin m → K // LinearIndependent K v} := by
  classical
  let b := finBasisOfFinrankEq K W hW
  let d := Pi.basisFun K (Fin m)
  let restrict : {f : (Fin m → K) →ₗ[K] (Fin n → K) // f.range = W} ≃
      {g : (Fin m → K) →ₗ[K] W // g.range = ⊤} := {
    toFun f := ⟨f.1.codRestrict W (fun x ↦ f.2.le (f.1.mem_range_self x)), by
      simp [LinearMap.range_codRestrict, f.2]⟩
    invFun g := ⟨W.subtype.comp g.1, by simp [LinearMap.range_comp, g.2]⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  refine restrict.trans (((toLin d b).toEquiv.subtypeEquiv (p := fun A ↦ LinearIndependent K A.row)
    (q := fun g ↦ g.range = ⊤) ?_).symm)
  intro A
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← A.rank_eq_finrank_span_row,
    Fintype.card_fin, A.rank_eq_finrank_range_toLin b d, Submodule.eq_top_iff_finrank_eq, hW]
  exact eq_comm

private theorem rect_card (K : Type*) [Field K] [Finite K] (n m r : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin m) K // A.rank = r} =
      MathlibExt.gaussBinom (Nat.card K) n r *
        ∏ i ∈ Finset.range r, (Nat.card K ^ m - Nat.card K ^ i) := by
  classical
  let _ := Fintype.ofFinite K
  by_cases hr : r ≤ m
  · let maps := (toLin' (R := K) (m := Fin n) (n := Fin m)).toEquiv.subtypeEquiv
      (p := fun A ↦ A.rank = r) (q := fun f ↦ finrank K f.range = r) (fun _ ↦ Iff.rfl)
    let images := Equiv.sigmaSubtypeFiberEquivSubtype
      (fun f : (Fin m → K) →ₗ[K] (Fin n → K) ↦ f.range)
      (q := fun W ↦ finrank K W = r) (p := fun f ↦ finrank K f.range = r) (fun _ ↦ Iff.rfl)
    rw [Nat.card_congr ((maps.trans images.symm).trans
      (Equiv.sigmaEquivProdOfEquiv fun W ↦ rangeFrames W.1 W.2)), Nat.card_prod,
      Submodule.card_submodule_finrank_eq_gaussBinom,
      card_linearIndependent (K := K) (V := Fin m → K) (by simpa using hr)]
    simp only [finrank_fin_fun, Nat.card_eq_fintype_card, ← Fin.prod_univ_eq_prod_range]
  · have : IsEmpty {A : Matrix (Fin n) (Fin m) K // A.rank = r} :=
      ⟨fun A ↦ hr (A.2 ▸ A.1.rank_le_width)⟩
    rw [Nat.card_of_isEmpty, Finset.prod_eq_zero (Finset.mem_range.mpr (lt_of_not_ge hr))
      (Nat.sub_self (Nat.card K ^ m)), mul_zero]

/-- Restricting the codomain to `W` counts the rectangular maps with image contained in `W`. -/
private theorem bounded_maps (K U V : Type*) [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W : Submodule K V) :
    Nat.card {f : U →ₗ[K] V // f.range ≤ W} = Nat.card K ^ (finrank K U * finrank K W) := by
  let e : {f : U →ₗ[K] V // f.range ≤ W} ≃ (U →ₗ[K] W) := {
    toFun := fun f => f.1.codRestrict W fun x => f.2 (f.1.mem_range_self x)
    invFun := fun g => ⟨W.subtype.comp g, fun _ ⟨x, hx⟩ => hx ▸ (g x).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K), Module.finrank_linearMap]

private theorem group_by_image {X P : Type*} [Finite X] (f : X → P) (p : P → Prop)
    [Fintype {W // p W}] :
    Nat.card {x : X // p (f x)} = ∑ W : {W // p W}, Nat.card {x : X // f x = W.val} := by
  rw [← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype f (p := fun x => p (f x))
    (q := p) (fun _ => Iff.rfl)), Nat.card_sigma]

private theorem compare_rank (K : Type*) [Field K] [Finite K] (n r : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // IsNilpotent A ∧ A.rank = r} =
      Nat.card {B : Matrix (Fin n) (Fin (n - 1)) K // B.rank = r} := by
  classical
  let V := Fin n → K
  let U := Fin (n - 1) → K
  let X := {f : End K V // IsNilpotent f}
  let Y := U →ₗ[K] V
  let H (x : X) := x.val.range
  let F (y : Y) := y.range
  have : Finite (End K V) := Module.finite_of_finite K
  have : Finite Y := Module.finite_of_finite K
  have : Finite (Submodule K V) := Finite.of_injective _ SetLike.coe_injective
  have hb (W : Submodule K V) : Nat.card {x : X // H x ≤ W} = Nat.card {y : Y // F y ≤ W} := by
    have e := Equiv.subtypeSubtypeEquivSubtypeInter (fun f : End K V => IsNilpotent f)
      (fun f => f.range ≤ W)
    refine (Nat.card_congr e).trans ((bounded_nil K V W).trans ?_)
    simpa only [V, U, finrank_fin_fun] using (bounded_maps K U V W).symm
  have he := exact_fiber_eq_of_le H F hb
  let _ := Fintype.ofFinite {W : Submodule K V // finrank K W = r}
  let e := Matrix.toLinAlgEquiv' (n := Fin n) (R := K)
  let en : {A : Matrix (Fin n) (Fin n) K // IsNilpotent A ∧ A.rank = r} ≃
      {x : X // finrank K (H x) = r} :=
    (e.toEquiv.subtypeEquiv (p := fun A => IsNilpotent A ∧ A.rank = r)
      (q := fun f : End K V => IsNilpotent f ∧ finrank K f.range = r)
      (fun A => and_congr (IsNilpotent.map_iff (f := e) e.injective).symm Iff.rfl)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun f : End K V => IsNilpotent f)
        (fun f => finrank K f.range = r)).symm
  let er : {B : Matrix (Fin n) (Fin (n - 1)) K // B.rank = r} ≃
      {y : Y // finrank K (F y) = r} := Matrix.toLin'.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr en, Nat.card_congr er,
    group_by_image H (fun W => finrank K W = r), group_by_image F (fun W => finrank K W = r)]
  exact Finset.sum_congr rfl (fun W _ => he W.val)

end Matrix.NilpotentRanks

namespace Matrix

/-- **Rank distribution of nilpotent matrices over a finite field.** For $n\ge1$, the number
of nilpotent $n\times n$ matrices of rank $r$ over a field of order $q$ equals the number of
$n\times(n-1)$ matrices of rank $r$. Both counts are

$$\binom{n}{r}_q\prod_{i=0}^{r-1}(q^{n-1}-q^i).$$

In positive dimension no full-rank matrix is nilpotent. In dimension zero the rectangular
matrix is also taken to have zero columns, and the unique matrix has rank zero.

Source: J. Fulman and R. Guralnick, *Cohen Lenstra partitions and mutually annihilating
matrices over a finite field*, Linear Algebra and its Applications 645 (2022), 1–8,
[DOI](https://doi.org/10.1016/j.laa.2022.03.005), read in
[arXiv:2111.09433v1](https://arxiv.org/pdf/2111.09433v1). Corollary 2.2(1), p. 2, gives the
partition measure at fixed number of parts, using Theorem 2.1 from Fulman [4]. Lemma 3.1,
p. 3, credited there to Stong [9], gives the count by Jordan type; the proof of (2), §3.2,
p. 5, specializes it to nilpotents. The displayed fixed-rank product, its rectangular-matrix
interpretation and the boundary cases are derived here. -/
public theorem natCard_isNilpotent_rank (K : Type*) [Field K] [Finite K] (n r : ℕ) :
    let q := Nat.card K
    let N := Nat.card {A : Matrix (Fin n) (Fin n) K // IsNilpotent A ∧ A.rank = r}
    N = Nat.card {B : Matrix (Fin n) (Fin (n - 1)) K // B.rank = r} ∧
      N = MathlibExt.gaussBinom q n r * ∏ i ∈ Finset.range r, (q ^ (n - 1) - q ^ i) := by
  have heq := NilpotentRanks.compare_rank K n r
  exact ⟨heq, heq.trans (NilpotentRanks.rect_card K n (n - 1) r)⟩

end Matrix
