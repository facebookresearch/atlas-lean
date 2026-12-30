/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Orbit
public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Specialization
public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Substitution

/-!
# Matrices for consecutive monomial boxes

Reduce the products of each basis monomial with the coordinate variables. Clear all the
rational function denominators at once, before evaluating the coefficients in the series
algebra. This gives the same matrix identity at the orbit and at every geometric point.
-/

open MvPolynomial Finset
open scoped RatFunc Polynomial

namespace AutomaticDecimalTranscendence

variable {S T R M L Ω σ : Type} [Field S] [Field T] [CommRing R] [Field M] [Field L]
  [Field Ω] [Fintype σ] [Algebra ℚ⟮X⟯ S] {Y : σ → S} {d m : ℕ}

private theorem reduce_products (B : BoxBasis ℚ⟮X⟯ Y d) (D : BoxBasis ℚ⟮X⟯ Y m) (h : d < m) :
    ∃ δ : ℚ[X], δ ≠ 0 ∧ ∃ b : Fin B.size → Option σ → Fin D.size → ℚ[X],
      ∀ i s, (∑ j, D.poly j * C (b i s j : ℚ⟮X⟯)) -
        C (δ : ℚ⟮X⟯) * (s.elim 1 X * B.poly i) ∈
          RingHom.ker (aeval Y : MvPolynomial σ ℚ⟮X⟯ →ₐ[ℚ⟮X⟯] S) := by
  have hr (i : Fin B.size) (s : Option σ) : ∃ c : Fin D.size → ℚ⟮X⟯,
      ∑ j, c j • aeval Y (D.poly j) = aeval Y (s.elim 1 X * B.poly i) := by
    cases s with
    | some s => simpa only [Option.elim_some, map_mul, aeval_X] using B.repr_mul D h i s
    | none =>
      simpa only [Option.elim_none, one_mul, BoxBasis.poly, map_prod, map_pow, aeval_X] using
        D.repr (B.exp i) (fun s => (B.le i s).trans h.le)
  choose c hc using hr
  obtain ⟨δ, hd, b, hb⟩ := common_denominator
    (fun x : Fin B.size × Option σ × Fin D.size => c x.1 x.2.1 x.2.2)
  refine ⟨δ, hd, fun i s j => b (i, s, j), ?_⟩
  intro i s
  rw [RingHom.sub_mem_ker_iff, map_sum, map_mul, aeval_C, ← hc, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul, aeval_C, hb, map_mul, Algebra.smul_def]
  dsimp
  ring

private theorem simultaneous_matrix (B : BoxBasis ℚ⟮X⟯ Y d) (D : BoxBasis ℚ⟮X⟯ Y m) (h : d < m)
    (Z : ℚ[X] →+* R) (F : σ → R) (a : R) :
    ∃ (δ : ℚ[X]), δ ≠ 0 ∧ ∃ A : Matrix (Fin D.size) (Fin B.size) R,
      ∀ (W : Type) [Field W] (e : R →+* W) (φ : MvPolynomial σ ℚ⟮X⟯ →+* W),
        (∀ p : ℚ[X], φ (C (p : ℚ⟮X⟯)) = e (Z p)) →
        (∀ f ∈ RingHom.ker (aeval Y : MvPolynomial σ ℚ⟮X⟯ →ₐ[ℚ⟮X⟯] S), φ f = 0) →
        ∀ i, ∑ j, φ (D.poly j) * e (A j i) =
          e (Z δ) * ((∑ s, φ (X s) * e (F s)) - e a) * φ (B.poly i) := by
  obtain ⟨δ, hd, b, hb⟩ := reduce_products B D h
  let f (s : Option σ) := s.elim (-a) F
  let A : Matrix (Fin D.size) (Fin B.size) R :=
    Matrix.of fun j i => ∑ s, Z (b i s j) * f s
  refine ⟨δ, hd, A, ?_⟩
  intro W _ e φ hp hφ i
  have hcol (s : Option σ) : ∑ j, φ (D.poly j) * e (Z (b i s j)) =
      e (Z δ) * (φ (s.elim 1 X) * φ (B.poly i)) := by
    have he := hφ _ (hb i s)
    rw [map_sub, sub_eq_zero] at he
    simpa only [map_sum, map_mul, hp] using he
  change (∑ j, φ (D.poly j) * e (∑ s, Z (b i s j) * f s)) = _
  simp_rw [map_sum, map_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hcol]
  rw [Fintype.sum_option]
  simp only [f, Option.elim_none, Option.elim_some, map_one, one_mul, map_neg]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul]
  rw [add_comm]
  simp only [mul_neg, sub_eq_add_neg]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    ring
  · ring

variable [CharZero M] [Algebra ℚ⟮X⟯ M] [Algebra ℚ⟮X⟯ Ω] [Algebra M Ω]
  [IsScalarTower ℚ⟮X⟯ M Ω] [IsAlgClosed Ω]

/-- Let `S` and `M` be fields over `ℚ(X)`, `Ω` an algebraically closed field extending `M`
over `ℚ(X)`, and `e : L →+* Ω` and `q : S →+* T` field embeddings. For a commutative ring `R`,
suppose `Z : ℚ[X] →+* R`, `P : R →+* L` and `V : R →+* T` satisfy the stated polynomial
compatibilities through `e` and `q`. Let `F` be a finite tuple in `R` with `e(P(F))` equal to
the image of `G` from `M`, and `a : R` with `e(P(a))` algebraic over `ℚ(X)`. Assume a linear
form over `ℚ(X)` is nonzero at `Y` in `S` but vanishes on every tuple in `M` algebraic over
`ℚ(X)` whose pairing with `G` is also algebraic over `ℚ(X)`. If `q(Y)` paired with `V(F)`
equals `V(a)`, then for monomial bases at `Y` with bounds `d < m` there is a matrix over `R`
from the smaller to the larger coordinates, injective under `P`, whose columns under `V` pair
to zero with the larger basis row evaluated at `q(Y)`. -/
public theorem matrix_step (B : BoxBasis ℚ⟮X⟯ Y d) (D : BoxBasis ℚ⟮X⟯ Y m) (h : d < m)
    (Z : ℚ[X] →+* R) (F : σ → R) (a : R) (P : R →+* L) (e : L →+* Ω)
    (hZ : ∀ p : ℚ[X], e (P (Z p)) = algebraMap ℚ⟮X⟯ Ω (p : ℚ⟮X⟯))
    (G : σ → M) (hF : ∀ s, e (P (F s)) = algebraMap M Ω (G s))
    (ha : IsIntegral ℚ⟮X⟯ (e (P a))) (r : σ → ℚ⟮X⟯)
    (hr : (∑ i, Y i * algebraMap ℚ⟮X⟯ S (r i)) ≠ 0)
    (hG : ∀ x : σ → M, (∀ i, IsIntegral ℚ⟮X⟯ (x i)) → IsIntegral ℚ⟮X⟯ (∑ i, x i * G i) →
      ∑ i, x i * algebraMap ℚ⟮X⟯ M (r i) = 0)
    (V : R →+* T) (q : S →+* T)
    (hV : ∀ p : ℚ[X], V (Z p) = q (algebraMap ℚ⟮X⟯ S (p : ℚ⟮X⟯)))
    (hY : ∑ i, q (Y i) * V (F i) = V a) :
    ∃ A : Matrix (Fin D.size) (Fin B.size) R, Function.Injective (A.map P).mulVec ∧
      ∀ i, ∑ j, q (aeval Y (D.poly j)) * V (A j i) = 0 := by
  let π := (aeval Y : MvPolynomial σ ℚ⟮X⟯ →ₐ[ℚ⟮X⟯] S)
  obtain ⟨δ, hd, A, hA⟩ := simultaneous_matrix B D h Z F a
  refine ⟨A, ?_, ?_⟩
  · have hh : (∑ i, X i * C (r i)) ∉ RingHom.ker π := by
      simpa only [RingHom.mem_ker, π, map_sum, map_mul, aeval_X, aeval_C] using hr
    have hd' : e (P (Z δ)) ≠ 0 := by
      rw [hZ]
      exact (map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero hd)
    have : (RingHom.ker π).IsPrime := RingHom.ker_isPrime π
    refine injective_mul_of_evaluations (RingHom.ker π) G r hh hG _ ha _ hd'
      B.poly B.independent_mod D.poly e (A.map P) ?_
    intro x hx i
    have H := hA Ω (e.comp P) (aeval x).toRingHom
      (fun p => (aeval_C x _).trans (hZ p).symm) (mem_zeroLocus_iff.mp hx) i
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.comp_apply,
      aeval_X, hF, Matrix.map_apply] using H
  · intro i
    have H := hA T V (q.comp π.toRingHom)
      (fun p => (congrArg q (aeval_C Y _)).trans (hV p).symm)
      (fun f hf => (congrArg q (RingHom.mem_ker.mp hf)).trans (map_zero q)) i
    simpa only [π, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
      hY, sub_self,
      mul_zero, zero_mul] using H

end AutomaticDecimalTranscendence
