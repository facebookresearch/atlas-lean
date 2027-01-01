/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.GridRank
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Selection of a nonzero minor for the two quadratic units

The row-rank estimate selects actual pairs of integral exponents inside a bounded rectangle.
This constructs the arithmetic determinant; nonvanishing by itself is not a lower bound.
-/

namespace MetaMathlibExt.StarkHeegner

open Matrix

private lemma select_minor {I J : Type*} [Fintype I] [Finite J] [DecidableEq I]
    (A : Matrix I J ℝ) (h : LinearIndependent ℝ A.row) :
    ∃ f : I → J, (A.submatrix id f).det ≠ 0 := by
  classical
  let ft : Fintype J := Fintype.ofFinite _
  obtain ⟨b, hb, hs, hi⟩ := exists_linearIndependent ℝ (Set.range A.col)
  let fb : Fintype b := ((Set.finite_range _).subset hb).fintype
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hi
  change Fintype.card b = Module.finrank ℝ
    (Submodule.span ℝ (Set.range (Subtype.val : b → _))) at hcard
  rw [Subtype.range_coe, hs, ← A.rank_eq_finrank_span_cols, h.rank_matrix] at hcard
  let e := (Fintype.equivOfCardEq hcard).symm
  choose f hf using fun i : I ↦ hb (e i).property
  refine ⟨f, ?_⟩
  apply (isUnit_iff_ne_zero.mp ∘ (A.submatrix id f).isUnit_iff_isUnit_det.mp ∘
    Matrix.linearIndependent_col_iff_isUnit.mp)
  convert hi.comp e e.injective using 1
  funext i
  exact hf i

private lemma node_injective {a q R S : ℕ} (ha : 0 < a) (hq : 0 < q)
    (hn : ∀ r s : ℕ, 0 < r → 0 < s → r < R → s < S → r * q ≠ s * a) :
    Function.Injective (fun z : Fin R × Fin S ↦ z.1.val * q + z.2.val * a) := by
  intro x y he
  change x.1.val * q + x.2.val * a = y.1.val * q + y.2.val * a at he
  have h (r r' : Fin R) (s s' : Fin S) (hr : r.val < r'.val)
      (he : r.val * q + s.val * a = r'.val * q + s'.val * a) : False := by
    have hh := Nat.mul_lt_mul_of_pos_right hr hq
    have hs : s'.val < s.val := by
      by_contra! hc
      have hh' := Nat.mul_le_mul_right a hc
      omega
    apply hn (r'.val - r.val) (s.val - s'.val) (by omega) (by omega)
      (by omega) (by omega)
    rw [Nat.sub_mul, Nat.sub_mul]
    omega
  have h1 : x.1.val = y.1.val := le_antisymm (le_of_not_gt fun hl ↦ h _ _ _ _ hl he.symm)
    (le_of_not_gt fun hl ↦ h _ _ _ _ hl he)
  rw [h1, Nat.add_left_cancel_iff] at he
  exact Prod.ext (Fin.ext h1) (Fin.ext (Nat.eq_of_mul_eq_mul_right ha he))

/-- **Nonzero interpolation minor for the two units.** Let $a,q>0$ be integers and suppose no
positive $r<R,s<S$ satisfy $rq=sa$. If $RS>L(K-1)$, there exist pairs $(r_j,s_j)$ with
$r_j<R+L$, $s_j<S$ for which the square determinant with rows $0\le\ell<L,0\le k<K$ and columns
$j$ has nonzero determinant. Its entries are $(r_jq+s_ja)^k(\varepsilon^{r_j}\eta^{s_j})^\ell$,
where $\varepsilon=(5+\sqrt{21})/2$ and $\eta=23+4\sqrt{33}$.

Source: [OpenMaths, *Two logarithms I: interpolation determinants*
(§6, (6.13))][openmaths2026twologsi]. The power basis replaces the binomial basis. -/
public theorem fixed_unit_minor {a q R S K L : ℕ} (ha : 0 < a) (hq : 0 < q)
    (hn : ∀ r s : ℕ, 0 < r → 0 < s → r < R → s < S → r * q ≠ s * a)
    (hsize : L * (K - 1) < R * S) :
    ∃ r s : Fin L × Fin K → ℕ, (∀ j, r j < R + L ∧ s j < S) ∧
      (Matrix.of fun i j : Fin L × Fin K ↦ ((r j * q + s j * a : ℕ) : ℝ) ^ i.2.val *
        ((((5 + Real.sqrt 21) / 2) ^ r j * (23 + 4 * Real.sqrt 33) ^ s j) ^ i.1.val)).det ≠ 0 := by
  let u := (5 + Real.sqrt 21) / 2
  let v := 23 + 4 * Real.sqrt 33
  let X (z : Fin R × Fin S) : ℝ := (z.1.val * q + z.2.val * a : ℕ)
  let Y (z : Fin R × Fin S) := u ^ z.1.val * v ^ z.2.val
  let shift (i : Fin L) : ℝ := (i.val * q : ℕ)
  have hX : Function.Injective X := Nat.cast_injective.comp (node_injective ha hq hn)
  have hu : 1 < u := by dsimp only [u]; linarith [Real.sqrt_nonneg 21]
  have hY (z) : Y z ≠ 0 := by dsimp [Y, u, v]; positivity
  have hi := interpolation_grid_rank (K := K) u hu X Y hX hY shift (by simpa using hsize)
  let A : Matrix (Fin L × Fin K) ((Fin R × Fin S) × Fin L) ℝ := Matrix.of fun i z ↦
    (X z.1 + shift z.2) ^ i.2.val * (u ^ z.2.val * Y z.1) ^ i.1.val
  obtain ⟨f, hf⟩ := select_minor A hi
  let r (j) := (f j).1.1.val + (f j).2.val
  let s (j) := (f j).1.2.val
  refine ⟨r, s, fun j ↦ ⟨Nat.add_lt_add (f j).1.1.isLt (f j).2.isLt, (f j).1.2.isLt⟩, ?_⟩
  convert hf using 2
  ext i j
  change _ = (X (f j).1 + shift (f j).2) ^ i.2.val * (u ^ (f j).2.val * Y (f j).1) ^ i.1.val
  dsimp only [Matrix.of_apply, r, s, X, shift, Y]
  push_cast
  rw [pow_add]
  dsimp only [u, v]
  ring

end MetaMathlibExt.StarkHeegner
