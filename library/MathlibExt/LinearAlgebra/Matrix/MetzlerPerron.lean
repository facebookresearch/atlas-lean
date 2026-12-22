/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearizedStability
public import MathlibExt.LinearAlgebra.Matrix.Irreducible
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Monoid

/-!
# The Perron root of an irreducible Metzler matrix and the linear system it drives

A real square matrix `W` is *Metzler* when its off-diagonal entries are nonnegative, and it is
*irreducible* when its off-diagonal support is strongly connected
(`MetaMathlibExt.Matrix.IsSupportIrreducible`). Adding a large enough multiple of the identity
makes it an irreducible nonnegative matrix (`IsSupportIrreducible.isIrreducible_add_smul_one`), to
which the Perron–Frobenius theorem for irreducible nonnegative matrices
(`Matrix.IsIrreducible.perron_frobenius`) applies. The results below derive from it the
Perron–Frobenius theorem for irreducible Metzler matrices and the long-term behaviour of the
linear system `x' = W x`.

## Main results

For a Metzler matrix `W` with irreducible support on a nonempty finite index type:

* `IsSupportIrreducible.exists_perron`: there are a real `r` and vectors `u`, `v` with positive
  entries such that `W v = r v` and `uᵀ W = r uᵀ`.
* `IsSupportIrreducible.eq_smul_of_mulVec_eq_smul`: every real eigenvector for `r` is a multiple
  of `v`.
* `IsSupportIrreducible.rootMultiplicity_charpoly_eq_one`: `r` is a simple root of the
  characteristic polynomial (algebraic multiplicity one).
* `IsSupportIrreducible.re_lt_of_mem_spectrum`: every other complex eigenvalue `μ` has
  `Re μ < r`, so `r` is the dominant eigenvalue.
* `IsSupportIrreducible.isHurwitz_sub`: the deflated matrix `W - r • 1 - (u ⬝ᵥ v)⁻¹ • v uᵀ` is
  Hurwitz.
* `IsSupportIrreducible.tendsto_exp_neg_mul_smul`: every solution of `x' = W x` on `[0, ∞)`
  satisfies `e^{-r t} x(t) → ((u ⬝ᵥ x(0)) / (u ⬝ᵥ v)) v`.
* `IsSupportIrreducible.tendsto_normalize`, `IsSupportIrreducible.tendsto_log_sum_div`: when
  `x(0)` is nonnegative and nonzero, `x(t) / ∑ᵢ xᵢ(t) → v / ∑ᵢ vᵢ` and
  `log (∑ᵢ xᵢ(t)) / t → r`.

For any real square matrix on a finite index type, `eigenvalue_eq_of_dotProduct_ne_zero`: a right
and a left eigenvector whose dot product is nonzero have the same eigenvalue.
-/

@[expose] public section

open Filter Topology Polynomial
open scoped Matrix

namespace MetaMathlibExt.Matrix

variable {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ}

/-! ### Shifting to a nonnegative matrix -/

omit [Fintype ι] in
/-- **Shifting an irreducible Metzler matrix.** Let `W` be a real square matrix on a finite index
type whose off-diagonal entries are nonnegative and whose off-diagonal support is strongly
connected. If `c` is a real number with `W i i + c > 0` for every `i`, then `W + c • 1` is an
irreducible nonnegative matrix in the sense of `Matrix.IsIrreducible`. -/
theorem IsSupportIrreducible.isIrreducible_add_smul_one [Finite ι] [DecidableEq ι]
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {c : ℝ}
    (hc : ∀ i, 0 < W i i + c) : (W + c • (1 : Matrix ι ι ℝ)).IsIrreducible := by
  have := Fintype.ofFinite ι
  have hA : ∀ i j, (W + c • (1 : Matrix ι ι ℝ)) i j = W i j + if i = j then c else 0 := by
    intro i j
    by_cases h : i = j <;> simp [h]
  have hA0 : ∀ i j, 0 ≤ (W + c • (1 : Matrix ι ι ℝ)) i j := by
    intro i j
    rw [hA]
    by_cases h : i = j
    · subst h
      simp only [ite_true]
      linarith [hc i]
    · simp only [h, ite_false, add_zero]
      exact hW i j h
  rw [Matrix.isIrreducible_iff_exists_pow_pos hA0]
  intro i j
  have key : ∀ k, Relation.ReflTransGen (fun k l ↦ k ≠ l ∧ W k l ≠ 0) i k →
      ∃ n : ℕ, 0 < ((W + c • (1 : Matrix ι ι ℝ)) ^ (n + 1)) i k := by
    intro k hk
    induction hk with
    | refl => exact ⟨0, by simpa [hA] using hc i⟩
    | @tail k l _ hkl ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      have hpos : 0 < (W + c • (1 : Matrix ι ι ℝ)) k l := by
        rw [hA]
        simp only [hkl.1, ite_false, add_zero]
        exact lt_of_le_of_ne (hW k l hkl.1) (Ne.symm hkl.2)
      exact (Finset.sum_pos_iff_of_nonneg (fun x _ => mul_nonneg
        (Matrix.pow_apply_nonneg hA0 _ i x) (hA0 x l))).2
          ⟨k, Finset.mem_univ _, mul_pos hn hpos⟩
  obtain ⟨n, hn⟩ := key j (hirr i j)
  exact ⟨n + 1, Nat.succ_pos n, hn⟩

-- A shift that makes every diagonal entry positive.
private theorem diag_add_shift_pos (W : Matrix ι ι ℝ) (i : ι) :
    0 < W i i + (1 + ∑ j, |W j j|) := by
  have h1 : |W i i| ≤ ∑ j, |W j j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (W j j)) (Finset.mem_univ i)
  have h2 : -|W i i| ≤ W i i := neg_abs_le _
  linarith

-- The shifted matrix acts on vectors as `W x + c x`.
private theorem add_smul_one_mulVec [DecidableEq ι] (W : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    (W + c • (1 : Matrix ι ι ℝ)) *ᵥ x = W *ᵥ x + c • x := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem vecMul_add_smul_one [DecidableEq ι] (W : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    x ᵥ* (W + c • (1 : Matrix ι ι ℝ)) = x ᵥ* W + c • x := by
  rw [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one]

private theorem dotProduct_pos_of_pos [Nonempty ι] {u v : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hv : ∀ i, 0 < v i) : 0 < u ⬝ᵥ v :=
  Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty

/-- **A left and a right eigenvector with nonzero dot product share their eigenvalue.** Let `W`
be a real square matrix on a finite index type, and let `u`, `v` be real vectors with
`u ⬝ᵥ v ≠ 0`, `W v = s v` and `uᵀ W = r uᵀ`. Then `s = r`.

Source: derived here (both eigenvalues are `uᵀ W v / u ⬝ᵥ v`). -/
theorem eigenvalue_eq_of_dotProduct_ne_zero {r s : ℝ} {u v : ι → ℝ} (huv : u ⬝ᵥ v ≠ 0)
    (hWv : W *ᵥ v = s • v) (huW : u ᵥ* W = r • u) : s = r := by
  have h1 : u ⬝ᵥ (W *ᵥ v) = s * (u ⬝ᵥ v) := by
    rw [hWv, dotProduct_smul, smul_eq_mul]
  have h2 : u ⬝ᵥ (W *ᵥ v) = r * (u ⬝ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, huW, smul_dotProduct, smul_eq_mul]
  exact mul_right_cancel₀ huv (h1.symm.trans h2)

-- Two eigenvalues, one with a positive right and one with a positive left eigenvector, agree.
private theorem eigenvalue_eq_of_pos [Nonempty ι] {r s : ℝ} {u v : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hv : ∀ i, 0 < v i) (hWv : W *ᵥ v = s • v) (huW : u ᵥ* W = r • u) : s = r :=
  eigenvalue_eq_of_dotProduct_ne_zero (dotProduct_pos_of_pos hu hv).ne' hWv huW

/-! ### The Perron root -/

/-- **Perron root of an irreducible Metzler matrix.** Let `W` be a real square matrix on a
nonempty finite index type whose off-diagonal entries are nonnegative and whose off-diagonal
support is strongly connected. Then there are a real number `r` and vectors `u`, `v` with
positive entries such that `W v = r v` and `uᵀ W = r uᵀ`. -/
theorem IsSupportIrreducible.exists_perron [Nonempty ι] (hirr : IsSupportIrreducible W)
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) :
    ∃ (r : ℝ) (u v : ι → ℝ), (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ W *ᵥ v = r • v ∧
      u ᵥ* W = r • u := by
  classical
  set c : ℝ := 1 + ∑ j, |W j j|
  have hA := hirr.isIrreducible_add_smul_one hW (diag_add_shift_pos W)
  obtain ⟨s, v, -, hv, hAv, -⟩ := hA.perron_frobenius
  obtain ⟨s', u, -, hu, hAu, -⟩ := hA.transpose.perron_frobenius
  have hWv : W *ᵥ v = (s - c) • v := by
    rw [add_smul_one_mulVec] at hAv
    rw [sub_smul, ← hAv]
    abel
  have huW : u ᵥ* W = (s' - c) • u := by
    rw [Matrix.mulVec_transpose, vecMul_add_smul_one] at hAu
    rw [sub_smul, ← hAu]
    abel
  have hss : s - c = s' - c := eigenvalue_eq_of_pos hu hv hWv huW
  exact ⟨s - c, u, v, hu, hv, hWv, hss ▸ huW⟩

/-- **The Perron eigenspace is a line.** Let `W` be a real square matrix on a finite index type
whose off-diagonal entries are nonnegative and whose off-diagonal support is strongly connected,
and let `v` have positive entries with `W v = r v`. Then every real vector `x` with `W x = r x`
is a multiple of `v`. -/
theorem IsSupportIrreducible.eq_smul_of_mulVec_eq_smul (hirr : IsSupportIrreducible W)
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hWv : W *ᵥ v = r • v) {x : ι → ℝ} (hx : W *ᵥ x = r • x) : ∃ a : ℝ, x = a • v := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, funext fun i => (IsEmpty.false i).elim⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => x i / v i)
    Finset.univ_nonempty
  set a := x k / v k
  set y : ι → ℝ := x - a • v
  have hy0 : ∀ i, 0 ≤ y i := by
    intro i
    have h := hk i (Finset.mem_univ i)
    have hvi := hv i
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have : a * v i ≤ x i := by
      have := (le_div_iff₀ hvi).1 h
      linarith
    linarith
  have hyk : y k = 0 := by
    simp only [y, a, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [(hv k).ne']
    ring
  set c : ℝ := 1 + ∑ j, |W j j|
  have hA := hirr.isIrreducible_add_smul_one hW (diag_add_shift_pos W)
  set A := W + c • (1 : Matrix ι ι ℝ)
  have hWy : W *ᵥ y = r • y := by
    simp only [y, Matrix.mulVec_sub, Matrix.mulVec_smul, hx, hWv, smul_sub, smul_comm r a]
  have hAy : A *ᵥ y = (r + c) • y := by
    rw [add_smul_one_mulVec, hWy]
    exact (add_smul _ _ _).symm
  have hpow : ∀ n : ℕ, (A ^ n) *ᵥ y = (r + c) ^ n • y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hAy, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  refine ⟨a, ?_⟩
  have hyz : y = 0 := by
    funext j
    obtain ⟨n, -, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).1 hA k j
    have hsum : ∑ l, (A ^ n) k l * y l = 0 := by
      have := congrFun (hpow n) k
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hyk, mul_zero] at this
      exact this
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      mul_nonneg (Matrix.pow_apply_nonneg hA.nonneg n k l) (hy0 l))).1 hsum j (Finset.mem_univ j)
    exact (mul_eq_zero.1 hterm).resolve_left hn.ne'
  have := congrArg (· + a • v) hyz
  simpa [y] using this

/-- **The Perron root is algebraically simple.** Let `W` be a real square matrix on a nonempty
finite index type whose off-diagonal entries are nonnegative and whose off-diagonal support is
strongly connected, and let `u`, `v` have positive entries with `W v = r v` and `uᵀ W = r uᵀ`.
Then `r` is a root of multiplicity one of the characteristic polynomial of `W`. -/
theorem IsSupportIrreducible.rootMultiplicity_charpoly_eq_one [DecidableEq ι] [Nonempty ι]
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hWv : W *ᵥ v = r • v) (huW : u ᵥ* W = r • u) :
    W.charpoly.rootMultiplicity r = 1 := by
  set f : Module.End ℝ (ι → ℝ) := Matrix.toLin' W
  have hf : ∀ x, (f - r • 1) x = W *ᵥ x - r • x := fun x => by
    simp [f, Matrix.toLin'_apply]
  have hv0 : v ≠ 0 := fun h => by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := hv i
    simp [h] at this
  have huv := dotProduct_pos_of_pos hu hv
  have hle : f.maxGenEigenspace r ≤ Submodule.span ℝ {v} := by
    intro x hx
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f r x).1 hx
    clear hx
    induction k generalizing x with
    | zero => simp_all
    | succ k ih =>
      have hk' : ((f - r • 1) ^ k) ((f - r • 1) x) = 0 := by
        rw [← mul_apply_eq_comp, ← pow_succ]
        exact hk
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (ih hk')
      have hdot : u ⬝ᵥ (f - r • 1) x = 0 := by
        rw [hf, dotProduct_sub, Matrix.dotProduct_mulVec, huW, smul_dotProduct,
          dotProduct_smul, sub_self]
      rw [← ha, dotProduct_smul, smul_eq_mul] at hdot
      have ha0 : a = 0 := (mul_eq_zero.1 hdot).resolve_right huv.ne'
      have hx' : W *ᵥ x = r • x := by
        have := ha.symm
        rw [ha0, zero_smul, hf, sub_eq_zero] at this
        exact this
      obtain ⟨b, hb⟩ := hirr.eq_smul_of_mulVec_eq_smul hW hv hWv hx'
      exact Submodule.mem_span_singleton.2 ⟨b, hb.symm⟩
  have hge : Submodule.span ℝ {v} ≤ f.maxGenEigenspace r := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Module.End.mem_maxGenEigenspace]
    exact ⟨1, by rw [pow_one, hf, hWv, sub_self]⟩
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq,
    le_antisymm hle hge, finrank_span_singleton hv0]

/-! ### Dominance -/

-- Membership in the complex spectrum of a real matrix, as the vanishing of a determinant.
private theorem mem_spectrum_iff_det [DecidableEq ι] {A : Matrix ι ι ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      (μ • (1 : Matrix ι ι ℂ) - A.map Complex.ofReal).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one]
  rfl

/-- **The Perron root is dominant.** Let `W` be a real square matrix on a finite index type whose
off-diagonal entries are nonnegative and whose off-diagonal support is strongly connected, and
let `u` have positive entries with `uᵀ W = r uᵀ`. Then every complex eigenvalue `μ ≠ r` of `W`
(a point of the spectrum of its complexification) has `Re μ < r`. -/
theorem IsSupportIrreducible.re_lt_of_mem_spectrum [DecidableEq ι]
    (hirr : IsSupportIrreducible W)
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (huW : u ᵥ* W = r • u) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)))
    (hne : μ ≠ r) : μ.re < r := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact absurd hμ (by simp [spectrum.of_subsingleton])
  set c : ℝ := 1 + ∑ j, |W j j|
  have hA := hirr.isIrreducible_add_smul_one hW (diag_add_shift_pos W)
  obtain ⟨s, w, hs, hw, hAw, hbound⟩ := hA.perron_frobenius
  have hWw : W *ᵥ w = (s - c) • w := by
    rw [add_smul_one_mulVec] at hAw
    rw [sub_smul, ← hAw]
    abel
  have hsr : s - c = r := eigenvalue_eq_of_pos hu hw hWw huW
  have hdet : ((μ + c) • (1 : Matrix ι ι ℂ) -
      (W + c • (1 : Matrix ι ι ℝ)).map Complex.ofReal).det = 0 := by
    rw [mem_spectrum_iff_det] at hμ
    convert hμ using 2
    ext i j
    by_cases h : i = j <;> simp [h, add_smul]
  have hn := hbound _ hdet
  have hsq : ‖μ + c‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
    add_zero] at hsq
  by_contra hle
  push Not at hle
  have him : μ.im = 0 := by nlinarith [sq_nonneg μ.im]
  have hre : μ.re = r := by nlinarith
  exact hne (Complex.ext (by simpa using hre) (by simpa using him))

/-- **An eigenvalue with a real eigenvector lies in the complex spectrum.** Let `W` be a real
square matrix on a finite index type. If `v ≠ 0` and `W v = r v`, then `r` lies in the complex
spectrum of `W` (the spectrum of its complexification). -/
theorem mem_spectrum_of_mulVec_eq_smul [DecidableEq ι] {r : ℝ} {v : ι → ℝ} (hv : v ≠ 0)
    (hWv : W *ᵥ v = r • v) : (r : ℂ) ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)) := by
  rw [mem_spectrum_iff_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun i => (v i : ℂ), fun h => hv (funext fun i => ?_), ?_⟩
  · have := congrFun h i
    simpa using this
  · have hmap : W.map Complex.ofReal *ᵥ (fun i => (v i : ℂ)) = fun i => ((W *ᵥ v) i : ℂ) := by
      funext i
      simp [Matrix.mulVec, dotProduct]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmap, hWv]
    funext i
    simp

-- Complex eigenvectors for the Perron root are complex multiples of `v`.
private theorem IsSupportIrreducible.eq_smul_of_mulVec_eq_smul_complex
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hWv : W *ᵥ v = r • v) {z : ι → ℂ}
    (hz : W.map Complex.ofReal *ᵥ z = (r : ℂ) • z) :
    ∃ a : ℂ, z = a • fun i => (v i : ℂ) := by
  classical
  have hre : W *ᵥ (fun i => (z i).re) = r • fun i => (z i).re := by
    funext i
    have := congrArg Complex.re (congrFun hz i)
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using this
  have him : W *ᵥ (fun i => (z i).im) = r • fun i => (z i).im := by
    funext i
    have := congrArg Complex.im (congrFun hz i)
    simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using this
  obtain ⟨a, ha⟩ := hirr.eq_smul_of_mulVec_eq_smul hW hv hWv hre
  obtain ⟨b, hb⟩ := hirr.eq_smul_of_mulVec_eq_smul hW hv hWv him
  refine ⟨⟨a, b⟩, funext fun i => Complex.ext ?_ ?_⟩
  · have := congrFun ha i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp [this]
  · have := congrFun hb i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp [this]

/-- **Deflating the Perron root gives a Hurwitz matrix.** Let `W` be a real square matrix on a
nonempty finite index type whose off-diagonal entries are nonnegative and whose off-diagonal
support is strongly connected, and let `u`, `v` have positive entries with `W v = r v` and
`uᵀ W = r uᵀ`. Then every complex eigenvalue of `W - r • 1 - (u ⬝ᵥ v)⁻¹ • v uᵀ` has negative real
part. -/
theorem IsSupportIrreducible.isHurwitz_sub [DecidableEq ι] [Nonempty ι]
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hWv : W *ᵥ v = r • v) (huW : u ᵥ* W = r • u) :
    (W - r • (1 : Matrix ι ι ℝ) - (u ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v u).IsHurwitz := by
  intro μ hμ
  by_contra hre
  push Not at hre
  set M := W - r • (1 : Matrix ι ι ℝ) - (u ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v u
  rw [mem_spectrum_iff_det, ← Matrix.exists_mulVec_eq_zero_iff] at hμ
  obtain ⟨z, hz0, hz⟩ := hμ
  set uc : ι → ℂ := fun i => (u i : ℂ)
  set vc : ι → ℂ := fun i => (v i : ℂ)
  set Wc := W.map Complex.ofReal
  have huv := dotProduct_pos_of_pos hu hv
  have hMz : M.map Complex.ofReal *ᵥ z = μ • z := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz
    exact hz.symm
  have hMc : M.map Complex.ofReal =
      Wc - (r : ℂ) • (1 : Matrix ι ι ℂ) - (((u ⬝ᵥ v)⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec vc uc := by
    ext i j
    by_cases h : i = j <;> simp [M, Wc, uc, vc, h, Matrix.vecMulVec_apply]
  have hexp : M.map Complex.ofReal *ᵥ z =
      Wc *ᵥ z - (r : ℂ) • z - (((u ⬝ᵥ v)⁻¹ : ℝ) : ℂ) • ((uc ⬝ᵥ z) • vc) := by
    rw [hMc, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  have hWcz : uc ⬝ᵥ (Wc *ᵥ z) = (r : ℂ) * (uc ⬝ᵥ z) := by
    rw [Matrix.dotProduct_mulVec]
    have : uc ᵥ* Wc = (r : ℂ) • uc := by
      funext j
      have := congrFun huW j
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      simp only [uc, Wc, Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply,
        smul_eq_mul]
      exact_mod_cast this
    rw [this, smul_dotProduct, smul_eq_mul]
  have hucvc : uc ⬝ᵥ vc = ((u ⬝ᵥ v : ℝ) : ℂ) := by
    simp [uc, vc, dotProduct]
  have huz : uc ⬝ᵥ z = 0 := by
    have h1 : uc ⬝ᵥ (M.map Complex.ofReal *ᵥ z) = uc ⬝ᵥ (μ • z) := by rw [hMz]
    rw [hexp, dotProduct_sub, dotProduct_sub, hWcz] at h1
    simp only [dotProduct_smul, smul_eq_mul, hucvc] at h1
    have hne : ((u ⬝ᵥ v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast huv.ne'
    have h2 : (μ + 1) * (uc ⬝ᵥ z) = 0 := by
      have : (((u ⬝ᵥ v)⁻¹ : ℝ) : ℂ) * ((u ⬝ᵥ v : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ huv.ne', Complex.ofReal_one]
      linear_combination (-1 : ℂ) * h1 - (uc ⬝ᵥ z) * this
    have hμ1 : μ + 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    exact (mul_eq_zero.1 h2).resolve_left hμ1
  have hWz : Wc *ᵥ z = ((r : ℂ) + μ) • z := by
    rw [hexp, huz, zero_smul, smul_zero, sub_zero] at hMz
    rw [add_smul, ← hMz]
    abel
  have hspec : (r : ℂ) + μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)) := by
    rw [mem_spectrum_iff_det, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨z, hz0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hWz, sub_self]
  have hμ0 : μ = 0 := by
    by_contra hμ0
    have hne : (r : ℂ) + μ ≠ r := fun h => hμ0 (by simpa using h)
    have := hirr.re_lt_of_mem_spectrum hW hu huW hspec hne
    simp at this
    linarith
  rw [hμ0, add_zero] at hWz
  obtain ⟨a, ha⟩ := hirr.eq_smul_of_mulVec_eq_smul_complex hW hv hWv hWz
  have ha0 : a = 0 := by
    rw [ha, dotProduct_smul, smul_eq_mul] at huz
    have hne : uc ⬝ᵥ vc ≠ 0 := by
      rw [hucvc]
      exact_mod_cast huv.ne'
    exact (mul_eq_zero.1 huz).resolve_right hne
  exact hz0 (by rw [ha, ha0, zero_smul])

/-! ### The linear system `x' = W x` -/

-- Solutions of a linear system whose matrix is Hurwitz tend to zero, by Lyapunov's indirect
-- method applied to the solution scaled into the basin it guarantees.
private theorem tendsto_zero_of_isHurwitz [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHurwitz)
    {y : ℝ → ι → ℝ} (hy : ∀ t, 0 ≤ t → HasDerivAt y (M *ᵥ y t) t) :
    Tendsto y atTop (𝓝 0) := by
  have hfA : HasFDerivAt (fun x : ι → ℝ => M *ᵥ x)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' M)) 0 := by
    have : (fun x : ι → ℝ => M *ᵥ x) = LinearMap.toContinuousLinearMap (Matrix.toLin' M) := by
      funext x
      simp [Matrix.toLin'_apply]
    rw [this]
    exact ContinuousLinearMap.hasFDerivAt _
  obtain ⟨δ, C, α, hδ, -, hα, hdecay⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
      (Matrix.mulVec_zero M) hfA hM
  set ε : ℝ := δ / (2 * (‖y 0‖ + 1))
  have hε : 0 < ε := by positivity
  have hsol : ∀ t, 0 ≤ t → HasDerivAt (fun s => ε • y s) (M *ᵥ (ε • y t)) t := by
    intro t ht
    rw [Matrix.mulVec_smul]
    exact (hy t ht).const_smul ε
  have hsmall : ‖ε • y 0 - 0‖ < δ := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg hε.le]
    have h0 := norm_nonneg (y 0)
    have h1 : ε * (2 * (‖y 0‖ + 1)) = δ := by
      simp only [ε]
      field_simp
    nlinarith
  have hb := hdecay (fun s => ε • y s) hsol hsmall
  have hlim : Tendsto (fun s => ε • y s) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hexp : Tendsto (fun t : ℝ => C * Real.exp (-(α * t)) * ‖ε • y 0 - 0‖) atTop (𝓝 0) := by
      have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hα)).const_mul C).mul_const ‖ε • y 0 - 0‖
      simpa [Function.comp_def] using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hexp
    filter_upwards [eventually_ge_atTop 0] with t ht
    simpa using hb t ht
  have := hlim.const_smul ε⁻¹
  simpa [smul_smul, inv_mul_cancel₀ hε.ne'] using this

/-- **Long-term behaviour of `x' = W x`.** Let `W` be a real square matrix on a nonempty finite
index type whose off-diagonal entries are nonnegative and whose off-diagonal support is strongly
connected, and let `u`, `v` have positive entries with `W v = r v` and `uᵀ W = r uᵀ`. Then every
`x : ℝ → (ι → ℝ)` with `x'(t) = W x(t)` at every `t ≥ 0` satisfies
`e^{-r t} x(t) → ((u ⬝ᵥ x(0)) / (u ⬝ᵥ v)) v` as `t → ∞`. -/
theorem IsSupportIrreducible.tendsto_exp_neg_mul_smul [Nonempty ι]
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hWv : W *ᵥ v = r • v) (huW : u ᵥ* W = r • u)
    {x : ℝ → ι → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (W *ᵥ x t) t) :
    Tendsto (fun t => Real.exp (-(r * t)) • x t) atTop
      (𝓝 (((u ⬝ᵥ x 0) / (u ⬝ᵥ v)) • v)) := by
  classical
  set κ := (u ⬝ᵥ x 0) / (u ⬝ᵥ v)
  set z : ℝ → ι → ℝ := fun t => Real.exp (-(r * t)) • x t
  have huv := dotProduct_pos_of_pos hu hv
  have hz : ∀ t, 0 ≤ t → HasDerivAt z ((W - r • (1 : Matrix ι ι ℝ)) *ᵥ z t) t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp (-(r * s))) (Real.exp (-(r * t)) * (-r)) t := by
      have := ((hasDerivAt_id t).const_mul r).neg.exp
      simpa [mul_comm] using this
    convert he.smul (hx t ht) using 1
    funext i
    simp only [z, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  -- the weighted total `u ⬝ᵥ z` is constant
  have hs : ∀ t, 0 ≤ t → u ⬝ᵥ z t = u ⬝ᵥ x 0 := by
    intro t ht
    have hderiv : ∀ s, 0 ≤ s → HasDerivAt (fun s => u ⬝ᵥ z s) 0 s := by
      intro s hs0
      have h := (hz s hs0)
      have hlin : HasDerivAt (fun s => u ⬝ᵥ z s) (u ⬝ᵥ ((W - r • (1 : Matrix ι ι ℝ)) *ᵥ z s))
          s := by
        have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          ((hasDerivAt_pi.1 h) i).const_mul (u i)
        simpa [dotProduct] using this
      convert hlin using 1
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one,
        huW, sub_self, zero_dotProduct]
    have hc := constant_of_has_deriv_right_zero (f := fun s => u ⬝ᵥ z s) (a := 0) (b := t)
      (fun s hs => (hderiv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    simpa [z] using hc
  set y : ℝ → ι → ℝ := fun t => z t - κ • v
  have huy : ∀ t, 0 ≤ t → u ⬝ᵥ y t = 0 := by
    intro t ht
    simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, hs t ht, κ]
    field_simp
    ring
  have hy : ∀ t, 0 ≤ t → HasDerivAt y
      ((W - r • (1 : Matrix ι ι ℝ) - (u ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v u) *ᵥ y t) t := by
    intro t ht
    have h := (hz t ht).sub_const (κ • v)
    convert h using 1
    have hWr : (W - r • (1 : Matrix ι ι ℝ)) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hWv, sub_self]
    have hzy : (W - r • (1 : Matrix ι ι ℝ)) *ᵥ z t = (W - r • (1 : Matrix ι ι ℝ)) *ᵥ y t := by
      simp only [y, Matrix.mulVec_sub, Matrix.mulVec_smul, hWr, smul_zero, sub_zero]
    rw [hzy, Matrix.sub_mulVec _ _ (y t), Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, huy t ht, zero_smul, smul_zero, sub_zero]
  have hy0 := tendsto_zero_of_isHurwitz (hirr.isHurwitz_sub hW hu hv hWv huW) hy
  have := hy0.add_const (κ • v)
  simpa [y] using this

/-- **The composition settles on the Perron vector.** Let `W` be a real square matrix on a
nonempty finite index type whose off-diagonal entries are nonnegative and whose off-diagonal
support is strongly connected, and let `v` have positive entries with `W v = r v`. Then every
`x : ℝ → (ι → ℝ)` with `x'(t) = W x(t)` at every `t ≥ 0`, whose initial value `x(0)` is
nonnegative and nonzero, satisfies `x(t) / ∑ᵢ xᵢ(t) → v / ∑ᵢ vᵢ` as `t → ∞`. -/
theorem IsSupportIrreducible.tendsto_normalize [Nonempty ι] (hirr : IsSupportIrreducible W)
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hWv : W *ᵥ v = r • v) {x : ℝ → ι → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (W *ᵥ x t) t)
    (hx0 : ∀ i, 0 ≤ x 0 i) (hx0' : x 0 ≠ 0) :
    Tendsto (fun t => (∑ i, x t i)⁻¹ • x t) atTop (𝓝 ((∑ i, v i)⁻¹ • v)) := by
  classical
  obtain ⟨r', u, v', hu, hv', hWv', huW⟩ := hirr.exists_perron hW
  have hr : r = r' := eigenvalue_eq_of_pos hu hv hWv huW
  subst hr
  have hlim := hirr.tendsto_exp_neg_mul_smul hW hu hv hWv huW hx
  set κ := (u ⬝ᵥ x 0) / (u ⬝ᵥ v)
  have huv := dotProduct_pos_of_pos hu hv
  have hux : 0 < u ⬝ᵥ x 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x 0 i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0' (funext h)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hu j).le (hx0 j))
      ⟨i, Finset.mem_univ _, mul_pos (hu i) (lt_of_le_of_ne (hx0 i) (Ne.symm hi))⟩
  have hκ : 0 < κ := div_pos hux huv
  have hsv : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  have hsum : Tendsto (fun t => ∑ i, (Real.exp (-(r * t)) • x t) i) atTop
      (𝓝 (∑ i, (κ • v) i)) :=
    tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.1 hlim) i
  have hne : ∑ i, (κ • v) i ≠ 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (mul_pos hκ hsv).ne'
  have hmain := (hsum.inv₀ hne).smul hlim
  have hlimit : (∑ i, (κ • v) i)⁻¹ • (κ • v) = (∑ i, v i)⁻¹ • v := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, smul_smul]
    congr 1
    field_simp
  rw [hlimit] at hmain
  refine hmain.congr fun t => ?_
  have he := (Real.exp_pos (-(r * t))).ne'
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, smul_smul]
  rcases eq_or_ne (∑ i, x t i) 0 with h | h
  · simp [h]
  · congr 1
    field_simp

/-- **Long-run growth rate.** Let `W` be a real square matrix on a nonempty finite index type
whose off-diagonal entries are nonnegative and whose off-diagonal support is strongly connected,
and let `v` have positive entries with `W v = r v`. Then every `x : ℝ → (ι → ℝ)` with
`x'(t) = W x(t)` at every `t ≥ 0`, whose initial value `x(0)` is nonnegative and nonzero,
satisfies `log (∑ᵢ xᵢ(t)) / t → r` as `t → ∞`. -/
theorem IsSupportIrreducible.tendsto_log_sum_div [Nonempty ι] (hirr : IsSupportIrreducible W)
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hWv : W *ᵥ v = r • v) {x : ℝ → ι → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (W *ᵥ x t) t)
    (hx0 : ∀ i, 0 ≤ x 0 i) (hx0' : x 0 ≠ 0) :
    Tendsto (fun t => Real.log (∑ i, x t i) / t) atTop (𝓝 r) := by
  classical
  obtain ⟨r', u, v', hu, hv', hWv', huW⟩ := hirr.exists_perron hW
  have hr : r = r' := eigenvalue_eq_of_pos hu hv hWv huW
  subst hr
  have hlim := hirr.tendsto_exp_neg_mul_smul hW hu hv hWv huW hx
  set κ := (u ⬝ᵥ x 0) / (u ⬝ᵥ v)
  have huv := dotProduct_pos_of_pos hu hv
  have hux : 0 < u ⬝ᵥ x 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x 0 i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0' (funext h)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hu j).le (hx0 j))
      ⟨i, Finset.mem_univ _, mul_pos (hu i) (lt_of_le_of_ne (hx0 i) (Ne.symm hi))⟩
  have hκ : 0 < κ := div_pos hux huv
  have hsv : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  set S : ℝ → ℝ := fun t => ∑ i, (Real.exp (-(r * t)) • x t) i
  have hS : Tendsto S atTop (𝓝 (κ * ∑ i, v i)) := by
    have := tendsto_finsetSum (s := Finset.univ) (fun i _ => (tendsto_pi_nhds.1 hlim) i)
    simpa [S, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] using this
  have hpos : 0 < κ * ∑ i, v i := mul_pos hκ hsv
  have hlog : Tendsto (fun t => Real.log (S t) / t) atTop (𝓝 0) :=
    ((Real.continuousAt_log hpos.ne').tendsto.comp hS).div_atTop tendsto_id
  have hev : ∀ᶠ t in atTop, Real.log (∑ i, x t i) / t = r + Real.log (S t) / t := by
    filter_upwards [hS.eventually (lt_mem_nhds hpos), eventually_gt_atTop 0] with t hSt ht
    have hSx : S t = Real.exp (-(r * t)) * ∑ i, x t i := by
      simp [S, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hxpos : 0 < ∑ i, x t i := by
      rw [hSx] at hSt
      exact pos_of_mul_pos_right hSt (Real.exp_pos _).le
    rw [hSx, Real.log_mul (Real.exp_pos _).ne' hxpos.ne', Real.log_exp]
    field_simp
    ring
  have := hlog.const_add r
  rw [add_zero] at this
  exact this.congr' (hev.mono fun t ht => ht.symm)

end MetaMathlibExt.Matrix
