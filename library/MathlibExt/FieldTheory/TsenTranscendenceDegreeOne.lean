/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Norm.Basic
import MathlibExt.FieldTheory.Tsen
import MathlibExt.LinearAlgebra.Matrix.HomogeneousDeterminant

/-!
# Tsen's theorem in transcendence degree one

Let `K` be an extension of transcendence degree one of an algebraically closed field `k`. This file
shows that every homogeneous polynomial over `K` of degree `d > 0` in finitely many variables, more
than `d` of them, has a zero with coordinates in `K` other than the origin, and that the norm from
every finite extension of `K` is surjective. For the rational function field `K = k(X)`, the first
statement is `MathlibExt.FieldTheory.TsenWanted.tsen`.

Both results apply to function fields of curves over `k`: a field `K` that satisfies
`AlgebraicCurve.IsCurveOver k K` and is essentially of finite type over `k` has transcendence degree
one over `k`, by `AlgebraicCurve.IsCurveOver.trdeg_eq_one_of_perfectField`.

## Main statements

* `MvPolynomial.IsHomogeneous.exists_ne_zero_eval_eq_zero_of_trdeg_eq_one`: Tsen's theorem, on the
  zeros of homogeneous polynomials.
* `Algebra.norm_surjective_of_trdeg_eq_one`: the surjectivity of norms.

## References

First proof of Tsen's theorem: C. Tsen, Divisionsalgebren über Funktionenkörpern, Nachr. Ges. Wiss.
Göttingen 1933 335–339; reformulated by C. Chevalley and Lang; textbook in Lang, Algebra, rev 3rd
ed. This formalization makes no claim of independence or priority.
-/

public section

open Module MvPolynomial

section QuasiAlgebraicallyClosed

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

-- The norm of a form over a finite extension `K` of `F` is, on vectors over `F`, a form over `F`:
-- the determinant of the matrix of multiplication by the form.
private theorem exists_isHomogeneous_eval_eq_norm [FiniteDimensional F K] {σ : Type*} {d : ℕ}
    {p : MvPolynomial σ K} (hp : p.IsHomogeneous d) :
    ∃ q : MvPolynomial σ F, q.IsHomogeneous (finrank F K * d) ∧
      ∀ x : σ → F, eval x q = Algebra.norm F (eval (algebraMap F K ∘ x) p) := by
  classical
  let b := finBasis F K
  let M : Matrix (Fin (finrank F K)) (Fin (finrank F K)) (MvPolynomial σ F) :=
    .of fun i j => ∑ a ∈ p.support, monomial a (Algebra.leftMulMatrix b (p.coeff a) i j)
  refine ⟨M.det, ?_, fun x => ?_⟩
  · simpa using M.isHomogeneous_det_of_row (fun _ => d) fun i j => .sum _ _ _ fun a ha =>
      isHomogeneous_monomial _ (hp.degree_eq_sum_deg_support ha).symm
  · rw [RingHom.map_det, Algebra.norm_eq_matrix_det b, eval_eq, map_sum]
    congr 1
    ext i j
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply,
      map_sum, eval_monomial, Finsupp.prod, Function.comp_apply, ← map_pow, ← map_prod]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm, mul_comm (p.coeff a), ← Algebra.smul_def, map_smul, Matrix.smul_apply,
      smul_eq_mul]

-- From here on `F` is quasi-algebraically closed, or `C₁`: every form over `F` in more variables
-- than its positive degree has a zero other than the origin.
variable (hF : ∀ (n d : ℕ) (f : MvPolynomial (Fin n) F), f.IsHomogeneous d → 0 < d → d < n →
  ∃ x : Fin n → F, (∃ i, x i ≠ 0) ∧ eval x f = 0)

include hF

-- A finite extension of a `C₁` field is `C₁`: write the variables of a form over `K` in coordinates
-- on a basis of `K` over `F` and take the norm.
private theorem exists_zero_of_finiteDimensional [FiniteDimensional F K] {σ : Type*} [Fintype σ]
    {d : ℕ} {p : MvPolynomial σ K} (hp : p.IsHomogeneous d) (hd : 0 < d)
    (hdσ : d < Fintype.card σ) : ∃ x : σ → K, (∃ i, x i ≠ 0) ∧ eval x p = 0 := by
  let b := finBasis F K
  let e := Fintype.equivFin (σ × Fin (finrank F K))
  let g : σ → MvPolynomial (Fin _) K := fun i => ∑ j, C (b j) * X (e (i, j))
  obtain ⟨q, hq, h⟩ := exists_isHomogeneous_eval_eq_norm (F := F) (hp.aeval g (n := 1) fun i =>
    .sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _)
  rw [one_mul] at hq
  obtain ⟨y, ⟨m, hm⟩, hy⟩ := hF _ _ q hq (mul_pos finrank_pos hd) (by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    exact Nat.mul_lt_mul_of_pos_right hdσ finrank_pos)
  rw [h, Algebra.norm_eq_zero_iff, map_aeval] at hy
  refine ⟨fun i => ∑ j, y (e (i, j)) • b j, ⟨(e.symm m).1, fun h0 => hm ?_⟩, ?_⟩
  · simpa using Fintype.linearIndependent_iff.mp b.linearIndependent _ h0 (e.symm m).2
  · refine (eval₂Hom_congr (RingHom.ext eval_C).symm (funext fun i => ?_) rfl).trans hy
    simp [g, Algebra.smul_def, mul_comm]

-- An algebraic extension of a `C₁` field is `C₁`: the coefficients of a form over `K` generate a
-- finite extension of `F`.
private theorem exists_zero_of_isAlgebraic [Algebra.IsAlgebraic F K] {σ : Type*} [Fintype σ]
    {d : ℕ} {p : MvPolynomial σ K} (hp : p.IsHomogeneous d) (hd : 0 < d)
    (hdσ : d < Fintype.card σ) : ∃ x : σ → K, (∃ i, x i ≠ 0) ∧ eval x p = 0 := by
  let E := IntermediateField.adjoin F (p.coeffs : Set K)
  have : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨q, hq⟩ : p ∈ Set.range (map (algebraMap E K)) :=
    mem_range_map_iff_coeffs_subset.mpr fun c hc =>
      ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, rfl⟩
  obtain ⟨x, ⟨i, hi⟩, hx⟩ := exists_zero_of_finiteDimensional hF
    (.of_map (algebraMap E K).injective (hq ▸ hp)) hd hdσ
  refine ⟨algebraMap E K ∘ x, ⟨i, (map_ne_zero _).mpr hi⟩, ?_⟩
  rw [← hq, eval_map, ← map_zero (algebraMap E K), ← hx, eval₂_comp]

variable (K) in
-- The norm from a finite extension of a `C₁` field is surjective: for `n = [K : F]` and `a` in `F`,
-- the form `N(x₀ b₀ + ⋯ + xₙ₋₁ bₙ₋₁) - a xₙ ^ n` of degree `n` in `n + 1` variables has a zero `x`
-- other than the origin, and `xₙ ≠ 0`.
private theorem norm_surjective_of_exists_zero [FiniteDimensional F K] :
    Function.Surjective (Algebra.norm F : K → F) := by
  intro a
  let b := finBasis F K
  obtain ⟨q, hq, h⟩ := exists_isHomogeneous_eval_eq_norm (F := F) (σ := Fin (finrank F K + 1))
    (d := 1) (p := ∑ j, C (b j) * X j.castSucc) (.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _)
  rw [mul_one] at hq
  obtain ⟨x, ⟨i, hi⟩, hx⟩ := hF _ _ (q - C a * X (.last _) ^ finrank F K)
    (hq.sub (isHomogeneous_C_mul_X_pow _ _ _)) finrank_pos (Nat.lt_succ_self _)
  have hu : Algebra.norm F (∑ j, x j.castSucc • b j) = a * x (.last _) ^ finrank F K := by
    rw [map_sub, h, sub_eq_zero] at hx
    simpa [Algebra.smul_def, mul_comm] using hx
  have h0 : x (.last _) ≠ 0 := fun h0 => by
    rw [h0, zero_pow finrank_pos.ne', mul_zero, Algebra.norm_eq_zero_iff] at hu
    exact hi (Fin.lastCases h0 (Fintype.linearIndependent_iff.mp b.linearIndependent _ hu) i)
  refine ⟨(x (.last _))⁻¹ • ∑ j, x j.castSucc • b j, ?_⟩
  rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, hu, mul_left_comm, ← mul_pow,
    inv_mul_cancel₀ h0, one_pow, mul_one]

end QuasiAlgebraicallyClosed

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]

/-- **Tsen's theorem in transcendence degree one.** Let $k$ be an algebraically closed field and
$K$ an extension of $k$ of transcendence degree one, such as the function field of a curve over $k$;
$K$ need not be finitely generated over $k$. Then every homogeneous polynomial over $K$ of degree
$d > 0$ in finitely many variables, more than $d$ of them, has a zero with coordinates in $K$ other
than the origin. In other words, $K$ is a $C_1$ field.

Source: C. Tsen, Divisionsalgebren über Funktionenkörpern, Nachr. Ges. Wiss. Göttingen
1933 335–339 (first proof of Tsen's theorem); reformulated by C. Chevalley and Lang; textbook in
Lang, Algebra, rev 3rd ed. This formalization makes no claim of independence or priority. -/
theorem MvPolynomial.IsHomogeneous.exists_ne_zero_eval_eq_zero_of_trdeg_eq_one
    (h : Algebra.trdeg k K = 1) {σ : Type*} [Fintype σ] {d : ℕ} {p : MvPolynomial σ K}
    (hp : p.IsHomogeneous d) (hd : 0 < d) (hdσ : d < Fintype.card σ) :
    ∃ x : σ → K, (∃ i, x i ≠ 0) ∧ eval x p = 0 := by
  -- For a transcendence basis `{t}`, the field `K` is algebraic over `k(t)`, a copy of `RatFunc k`.
  obtain ⟨ι, t, ht⟩ := exists_isTranscendenceBasis' k K
  obtain ⟨_, ⟨i⟩⟩ := Cardinal.eq_one_iff_unique.mp (ht.cardinalMk_eq_trdeg.trans h)
  let _ : Unique ι := uniqueOfSubsingleton i
  have hK := ht.isAlgebraic_field
  rw [Set.range_unique] at hK
  let e := RatFunc.algEquivOfTranscendental _ (algebraicIndependent_unique_type_iff.mp ht.1)
  let _ : Algebra (RatFunc k) K := ((algebraMap _ K).comp e.toRingEquiv.toRingHom).toAlgebra
  have : Algebra.IsAlgebraic (RatFunc k) K :=
    .of_ringHom_of_comp_eq e (RingHom.id K) e.surjective Function.injective_id rfl
  exact exists_zero_of_isAlgebraic (MathlibExt.FieldTheory.TsenWanted.tsen k) hp hd hdσ

/-- **Surjectivity of norms in transcendence degree one.** Let $k$ be an algebraically closed field,
$K$ an extension of $k$ of transcendence degree one, such as the function field of a curve over $k$,
and $L$ a finite extension of $K$, separable or not. Then every element of $K$ is the norm
$N_{L/K}(u)$ of an element $u$ of $L$.

Source: C. Tsen, Divisionsalgebren über Funktionenkörpern, Nachr. Ges. Wiss. Göttingen
1933 335–339 (first proof of Tsen's theorem, of which this is a classical consequence). This
formalization makes no claim of independence or priority. -/
theorem Algebra.norm_surjective_of_trdeg_eq_one (h : Algebra.trdeg k K = 1) (L : Type*) [Field L]
    [Algebra K L] [FiniteDimensional K L] : Function.Surjective (Algebra.norm K : L → K) :=
  norm_surjective_of_exists_zero L fun _ _ _ hf hd hn =>
    hf.exists_ne_zero_eval_eq_zero_of_trdeg_eq_one h hd (by rwa [Fintype.card_fin])
