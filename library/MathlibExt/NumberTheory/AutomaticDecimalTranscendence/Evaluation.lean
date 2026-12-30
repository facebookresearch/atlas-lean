/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Matrices
public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Coordinates
public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Jet
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Auxiliary vectors after specialization

A ring of series has two maps: an injective formal realization and a value map. Clear the
rational function denominators of each linear relation before applying the value map.
The two maps then give the hypotheses on the multiplication matrices used by the jet argument.
-/

open scoped RatFunc PowerSeries LaurentSeries Polynomial
open Submodule Matrix Finset

namespace AutomaticDecimalTranscendence

variable {S T R L σ : Type} [Field S] [Field T] [CommRing R] [Field L]
  [Algebra ℚ⟮X⟯ S] [Fintype σ]

omit [Fintype σ] in
private theorem specialize (P : R →+* L) (hp : Function.Injective P) (V : R →+* T)
    (q : S →+* T) (e : ℚ⸨X⸩ →+* L) (Z : ℚ[X] →+* R)
    (hP : ∀ p : ℚ[X], P (Z p) = e (algebraMap ℚ⟮X⟯ ℚ⸨X⸩ (p : ℚ⟮X⟯)))
    (hV : ∀ p : ℚ[X], V (Z p) = q (algebraMap ℚ⟮X⟯ S (p : ℚ⟮X⟯)))
    (F : σ → ℚ⟦X⟧) (f : σ → R) (hf : ∀ i, P (f i) = e (F i))
    (J : Type) [Fintype J] (u : J → σ) (a : J → ℚ⟮X⟯) (i : σ)
    (h : ∑ j, a j • (F (u j) : ℚ⸨X⸩) = (F i : ℚ⸨X⸩)) :
    ∑ j, q (algebraMap ℚ⟮X⟯ S (a j)) * V (f (u j)) = V (f i) := by
  obtain ⟨d, hd, b, hb⟩ := common_denominator a
  have he : ∑ j, Z (b j) * f (u j) = Z d * f i := by
    apply hp
    simp only [map_sum, map_mul, hf, hP, hb]
    simp only [Algebra.smul_def] at h
    rw [← h, map_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul, mul_assoc]
  have hn := congrArg V he
  simp only [map_sum, map_mul, hV, hb, mul_assoc] at hn
  rw [← Finset.mul_sum] at hn
  apply mul_left_cancel₀ (show q (algebraMap ℚ⟮X⟯ S (d : ℚ⟮X⟯)) ≠ 0 from
    (map_ne_zero _).mpr ((map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero hd)))
  exact hn

private theorem step [Algebra ℚ L] (P : R →+* L) (V : R →+* T) (q : S →+* T)
    (e : ℚ⸨X⸩ →+* L) (Z : ℚ[X] →+* R)
    (hP : ∀ p : ℚ[X], P (Z p) = e (algebraMap ℚ⟮X⟯ ℚ⸨X⸩ (p : ℚ⟮X⟯)))
    (hV : ∀ p : ℚ[X], V (Z p) = q (algebraMap ℚ⟮X⟯ S (p : ℚ⟮X⟯)))
    (F : σ → ℚ⟦X⟧) (f : σ → R) (hf : ∀ i, P (f i) = e (F i))
    (a : R) (ha : IsIntegral ℚ (P a)) (Y : σ → S) (hY : ∑ i, q (Y i) * V (f i) = V a)
    (r : σ → ℚ⟮X⟯) (hr : (∑ i, Y i * algebraMap ℚ⟮X⟯ S (r i)) ≠ 0)
    (hG : ∀ x : σ → ℚ⸨X⸩, (∀ i, IsIntegral ℚ⟮X⟯ (x i)) →
      IsIntegral ℚ⟮X⟯ (∑ i, x i * (F i : ℚ⸨X⸩)) →
      ∑ i, x i * algebraMap ℚ⟮X⟯ ℚ⸨X⸩ (r i) = 0)
    {d m : ℕ} (B : BoxBasis ℚ⟮X⟯ Y d) (D : BoxBasis ℚ⟮X⟯ Y m) (h : d < m) :
    ∃ A : Matrix (Fin D.size) (Fin B.size) R, Function.Injective (A.map P).mulVec ∧
      ∀ i, ∑ j, q (MvPolynomial.aeval Y (D.poly j)) * V (A j i) = 0 := by
  let Ω := AlgebraicClosure L
  let ρ := algebraMap L Ω
  let ψ := ρ.comp e
  let _ : Algebra ℚ⸨X⸩ Ω := ψ.toAlgebra
  let _ : Algebra ℚ⟮X⟯ Ω := (ψ.comp (algebraMap ℚ⟮X⟯ ℚ⸨X⸩)).toAlgebra
  have : IsScalarTower ℚ⟮X⟯ ℚ⸨X⸩ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero ℚ⸨X⸩ := by
    constructor
    intro m n hmn
    have he : (m : ℚ) = n := (algebraMap ℚ ℚ⸨X⸩).injective (by simpa only [map_natCast] using hmn)
    exact_mod_cast he
  have hα : IsIntegral ℚ⟮X⟯ (ρ (P a)) :=
    ha.map_of_comp_eq (algebraMap ℚ ℚ⟮X⟯) ρ (RingHom.ext_rat _ _)
  refine matrix_step B D h Z f a P ρ ?_ (fun i => (F i : ℚ⸨X⸩)) ?_ hα r hr hG V q hV hY
  · exact fun p => congrArg ρ (hP p)
  · exact fun i => congrArg ρ (hf i)

private theorem pair_step {m n H : ℕ} {K : Type} [Field K] [Algebra K R]
    (V : R →+* T) (y : Fin n → T) (A : Matrix (Fin n) (Fin m) R)
    (h : ∀ i, ∑ j, y j * V (A j i) = 0) (x : Fin m → R) (z : R)
    (b : Fin n → Fin H → K) :
    ∑ j, y j * V ((A *ᵥ x) j + ∑ r, b j r • z ^ r.val) =
      ∑ j, y j * ∑ r, V (algebraMap K R (b j r)) * V z ^ r.val := by
  simp only [map_add, map_sum, Algebra.smul_def, map_mul, map_pow, mul_add, Finset.sum_add_distrib]
  rw [add_eq_right]
  simp only [mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro i _
  simp_rw [← mul_assoc, ← Finset.sum_mul, h, zero_mul]

/-- Let `K` be a field of characteristic zero, `R` a commutative `K`-algebra, `P : R →ₐ[K] K⟦X⟧`
injective, and `e : ℚ((X)) →+* K((X))` a field embedding. Let `S` be a field over `ℚ(X)`,
`q : S →+* T` a field embedding, and `V : R →+* T` and `Z : ℚ[X] →+* R` ring maps. Assume
`P ∘ Z` and `V ∘ Z` on polynomials agree with the embeddings through `e` and `q`, respectively.
For `p > 1`, let a finite family `F` in `ℚ[[X]]` containing `1` lie in the `ℚ(X)`-span of its
substitutions `X ↦ X^p`, with `P(f i) = e(F i)`. Suppose pairing `q(Y)` with `V(f)` gives
`V a` outside `q(S)`, with `P a` algebraic over `ℚ`. For any natural `l` and `z : R`, there
exist an exponent bound `d`, a monomial basis of that box at `Y`, a nonzero array of `K`
coefficients of length `H` per basis element, and a vector `w` over `R`. The polynomials with
those coefficients at `z` and the vector `w` have the same pairing under `V` with the basis
row at `q(Y)`, and `P(w)` vanishes through degree `l(H + d * card σ)`. -/
public theorem short_vector {K : Type} [Field K] [CharZero K] [Algebra K R]
    (P : R →ₐ[K] K⟦X⟧) (hp : Function.Injective P) (V : R →+* T)
    (q : S →+* T) (e : ℚ⸨X⸩ →+* K⸨X⸩) (Z : ℚ[X] →+* R)
    (hP : ∀ p : ℚ[X], (P (Z p) : K⸨X⸩) = e (algebraMap ℚ⟮X⟯ ℚ⸨X⸩ (p : ℚ⟮X⟯)))
    (hV : ∀ p : ℚ[X], V (Z p) = q (algebraMap ℚ⟮X⟯ S (p : ℚ⟮X⟯)))
    (p : ℕ) [NeZero p] (hp' : 1 < p) (F : σ → ℚ⟦X⟧)
    (hF : ∀ i, (F i : ℚ⸨X⸩) ∈ span ℚ⟮X⟯ (Set.range fun j => LaurentSeries.expand ℚ p (F j)))
    (o : σ) (ho : F o = 1) (f : σ → R) (hf : ∀ i, (P (f i) : K⸨X⸩) = e (F i))
    (a : R) (ha : IsIntegral ℚ (P a : K⸨X⸩)) (Y : σ → S)
    (hY : ∑ i, q (Y i) * V (f i) = V a) (hn : V a ∉ Set.range q) (l : ℕ) (z : R) :
    ∃ (d H : ℕ) (B : BoxBasis ℚ⟮X⟯ Y d) (b : Fin B.size → Fin H → K), b ≠ 0 ∧
      ∃ w : Fin B.size → R,
        (∀ i k, k < l * (H + Fintype.card σ * d) + 1 → PowerSeries.coeff k (P (w i)) = 0) ∧
        ∑ i, q (∏ s, Y s ^ B.exp i s) * V (w i) =
          ∑ i, q (∏ s, Y s ^ B.exp i s) * ∑ r, V (algebraMap K R (b i r)) * V z ^ r.val := by
  let L := (HahnSeries.ofPowerSeries ℤ K).comp P.toRingHom
  have hi : Function.Injective L := by
    intro x y h
    exact hp (HahnSeries.ofPowerSeries_injective (Γ := ℤ) h)
  have ho' : V (f o) = 1 := by
    have he : f o = 1 := hi (by change (P (f o) : K⸨X⸩) = L 1; rw [hf, ho]; simp)
    rw [he, map_one]
  obtain ⟨r, hr, hG⟩ := exists_coordinate p hp' F hF q Y (V ∘ f) o ho ho'
    (by simpa only [Function.comp_apply, hY] using hn) (specialize L hi V q e Z hP hV F f hf)
  let t := 2 * l + 1
  obtain ⟨B, d, hpos, hd⟩ := BoxBasis.exists_slow ℚ⟮X⟯ Y t
  let U := fun n => B (d + n)
  choose A hinj heval using fun n => step L V q e Z hP hV F f hf a ha Y hY r hr hG
    (U n) (U (n + 1)) (by omega)
  let D := Fintype.card σ * (d + t)
  obtain ⟨H, n, hn', b, hb, x, hw⟩ := auxiliary_vector (u := fun n => (U n).size) z A P hinj
    (hpos d) (fun j => (B d).size_mono (U j) (Nat.le_add_right _ _)) hd
    (show 2 * l < t from Nat.lt_succ_self _) D
  refine ⟨d + (n + 1), H, U (n + 1), b, hb,
    fun i => (A n *ᵥ x) i + ∑ r, b i r • z ^ r.val, ?_, ?_⟩
  · intro i k hk
    exact hw i k (hk.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left l
      (Nat.add_le_add_left (Nat.mul_le_mul_left (Fintype.card σ) (by omega)) H)) 1))
  · have he := pair_step V _ (A n) (heval n) x z b
    simpa only [BoxBasis.poly, map_prod, map_pow, MvPolynomial.aeval_X] using he

end AutomaticDecimalTranscendence
