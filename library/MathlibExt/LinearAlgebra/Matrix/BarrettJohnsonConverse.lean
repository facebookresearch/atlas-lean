/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The converse of the Barrett-Johnson inequalities for totally nonnegative matrices (AimPL 1.55)

AimPL, Theory and applications of total positivity, Problem 1.55 (A. Khare): for partitions `λ =
(λ₁, …, λ_r)`, `μ = (μ₁, …, μ_r)` of `n`, if `μ` majorizes `λ` then for all TN matrices `A`, `λ₁! ⋯
λ_r! ∑_I ∏_k det A_{I_k × I_k} ≥ μ₁! ⋯ μ_r! ∑_J ∏_k det A_{J_k × J_k}`, the sums over partitions `I
= (I₁, …, I_r)`, `J` of `[n]` with `|I_k| = λ_k`, `|J_k| = μ_k`. Is the converse true? The list
adds: this has now been answered affirmatively.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace MathlibExt.Algebra.BarrettJohnsonConverseAIMLinearAlgebraProblem15Wanted

/-!
Source: AimPL: Theory and applications of total positivity, Problem 1.55 (A. Khare),
http://aimpl.org/totalpos/1/ (remark: 'This has now been answered affirmatively.'). UnsolvedMath
record UM-20002221 (`AIM-LINEAR_ALGEBRA-0015`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`λ` and `μ` are nonincreasing sequences of `r ≥ 1` nonnegative integers summing to `n ≥ 1` (zero
parts let two partitions share the length `r`; they change neither side). The sums run over ordered
set partitions `(I₁, …, I_r)` of `{1, …, n}` with `|I_k| = λ_k`, encoded as maps `f : Fin n → Fin r`
with `|f⁻¹(k)| = λ_k`, as in Skandera and Soskin. Totally nonnegative is Mathlib's
`Matrix.IsTotallyNonneg` (every minor with increasing rows and columns is `≥ 0`). `μ` majorizes `λ`
means `λ₁ + ⋯ + λᵢ ≤ μ₁ + ⋯ + μᵢ` for all `i`.

Index the matrix by the cells of the diagram of `μ`, ordered by column. Its entries are one
within a column and zero between columns. A nonzero summand for `λ` assigns each column's
cells to distinct rows, so no initial segment can contain more cells than it did in `μ`.
-/

/-- `λ₁! ⋯ λ_r! ∑ det A[I₁] ⋯ det A[I_r]`, the sum over the ordered set partitions `(I₁, …, I_r)`
of `{1, …, n}` with `|I_k| = λ_k` (encoded as the maps `f : Fin n → Fin r` with `|f⁻¹(k)| = λ_k`),
where `A[I]` is the principal submatrix of `A` on the rows and columns in `I`. -/
noncomputable def symmetrizedFischerProduct {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin r → ℕ) : ℝ :=
  (∏ k, ((lam k).factorial : ℝ)) *
    ∑ f : Fin n → Fin r with ∀ k, (Finset.univ.filter fun i => f i = k).card = lam k,
      ∏ k, (A.submatrix (fun i : {i // f i = k} => i.1) (fun i => i.1)).det

/-- AimPL Theory and applications of total positivity, Problem 1.55, as a claim: if `λ` and `μ` are
nonincreasing sequences of `r` nonnegative integers summing to `n ≥ 1` and
`λ₁! ⋯ λ_r! ∑_I ∏ det A[I_k] ≥ μ₁! ⋯ μ_r! ∑_J ∏ det A[J_k]` for every totally nonnegative real
`n × n` matrix `A`, then `μ` majorizes `λ`: `λ₁ + ⋯ + λᵢ ≤ μ₁ + ⋯ + μᵢ` for every `i`. -/
def barrettJohnsonConverse : Prop :=
  ∀ (n r : ℕ) (lam mu : Fin r → ℕ), 1 ≤ n → 1 ≤ r → Antitone lam → Antitone mu →
    ∑ k, lam k = n → ∑ k, mu k = n →
    (∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsTotallyNonneg →
      symmetrizedFischerProduct A mu ≤ symmetrizedFischerProduct A lam) →
    ∀ i : ℕ, ∑ k : Fin r with k.val < i, lam k ≤ ∑ k : Fin r with k.val < i, mu k

open Finset

variable {n r : ℕ}

-- Repeating consecutive rows and columns of the identity gives all-ones diagonal blocks.
-- In each minor, repeated indices kill the determinant; otherwise use total nonnegativity
-- of the identity itself.
private lemma blocks_totallyNonneg {c : Fin n → ℕ} (hc : Monotone c) :
    ((1 : Matrix ℕ ℕ ℝ).submatrix c c).IsTotallyNonneg := by
  intro m u v hu hv
  rw [Matrix.submatrix_submatrix]
  by_cases h : Function.Injective (c ∘ u)
  · by_cases h' : Function.Injective (c ∘ v)
    · exact Matrix.IsTotallyNonneg.one ((hc.comp hu.monotone).strictMono_of_injective h)
        ((hc.comp hv.monotone).strictMono_of_injective h')
    · unfold Function.Injective at h'
      push Not at h'
      obtain ⟨i, j, he, hij⟩ := h'
      exact (Matrix.det_zero_of_column_eq hij (by
        intro k
        rw [Matrix.submatrix_apply, Matrix.submatrix_apply, he])).ge
  · unfold Function.Injective at h
    push Not at h
    obtain ⟨i, j, he, hij⟩ := h
    exact (Matrix.det_zero_of_row_eq hij (by
      funext k
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, he])).ge

-- A principal minor is one if its indices lie in distinct blocks, and zero otherwise.
private lemma blocks_det {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    [Decidable (Function.Injective d)] :
    ((1 : Matrix ℕ ℕ ℝ).submatrix d d).det = if Function.Injective d then 1 else 0 := by
  split
  next hd => rw [Matrix.submatrix_one d hd, Matrix.det_one]
  next hd =>
    unfold Function.Injective at hd
    push Not at hd
    obtain ⟨i, j, he, hij⟩ := hd
    exact Matrix.det_zero_of_row_eq hij (by
      funext k
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, he])

-- Thus a positive product sum amounts to assigning the prescribed numbers of cells
-- to the rows, never using a column twice in the same row.
private lemma blocks_positive_iff (c : Fin n → ℕ) (p : Fin r → ℕ) :
    0 < symmetrizedFischerProduct ((1 : Matrix ℕ ℕ ℝ).submatrix c c) p ↔
      ∃ f : Fin n → Fin r, (∀ k, #{x | f x = k} = p k) ∧
        ∀ x y, f x = f y → c x = c y → x = y := by
  classical
  unfold symmetrizedFischerProduct
  have hfact : 0 < ∏ k, ((p k).factorial : ℝ) :=
    prod_pos fun k _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [mul_pos_iff_of_pos_left hfact]
  simp only [Matrix.submatrix_submatrix, blocks_det]
  constructor
  · intro h
    obtain ⟨f, hf, hne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    refine ⟨f, (mem_filter.mp hf).2, ?_⟩
    intro x y hxy hc
    have hk := prod_ne_zero_iff.mp hne (f x) (mem_univ _)
    have hinj : Function.Injective (fun z : {z // f z = f x} => c z.1) := by
      by_contra hn
      exact hk (ite_eq_right hn)
    exact congrArg Subtype.val (hinj (a₁ := ⟨x, rfl⟩) (a₂ := ⟨y, hxy.symm⟩) hc)
  · rintro ⟨f, hf, hinj⟩
    refine sum_pos' (fun _ _ => prod_nonneg fun _ _ => ?_) ⟨f, mem_filter.mpr ⟨mem_univ _, hf⟩,
      prod_pos fun k _ => ?_⟩
    · split <;> simp
    · have hk : Function.Injective (c ∘ fun z : {z // f z = k} => z.1) := by
        intro x y hxy
        exact Subtype.ext (hinj _ _ (x.property.trans y.property.symm) hxy)
      rw [ite_eq_left hk]
      exact zero_lt_one

-- In every column the original diagram of μ maximizes the number of cells in the
-- first i rows. Either all the cells already lie there, or all i slots are occupied.
private lemma prefix_card_le {mu : Fin r → ℕ} (hm : Antitone mu)
    (g f : Fin n → Fin r) (c : Fin n → ℕ) (bound : ∀ x, c x < mu (g x))
    (fill : ∀ k d, d < mu k → ∃ x, g x = k ∧ c x = d)
    (hinj : ∀ x y, f x = f y → c x = c y → x = y) (i : ℕ) :
    #{x | (f x).val < i} ≤ #{x | (g x).val < i} := by
  let cols := univ.image c
  have count (a : Fin n → Fin r) : #{x | (a x).val < i} =
      ∑ d ∈ cols, #{x ∈ univ.filter (fun x => (a x).val < i) | c x = d} :=
    card_eq_sum_card_fiberwise fun x _ => mem_image_of_mem c (mem_univ x)
  rw [count f, count g]
  refine sum_le_sum fun d _ => ?_
  by_cases h : ∀ x, c x = d → (g x).val < i
  · apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩,
      (mem_filter.mp hx).2⟩
  · push Not at h
    obtain ⟨z, hz, hzi⟩ := h
    apply le_trans (b := #{k : Fin r | k.val < i})
    · refine card_le_card_of_injOn f (fun x hx => ?_) ?_
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hx).1).2⟩
      · intro x hx y hy he
        exact hinj x y he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    · apply card_le_card_of_surjOn g
      intro k hk
      have hkg : k ≤ g z := Fin.le_def.mpr (le_trans (mem_filter.mp hk).2.le hzi)
      obtain ⟨x, hx, hxd⟩ := fill k d (hz ▸ lt_of_lt_of_le (bound z) (hm hkg))
      exact ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx ▸ (mem_filter.mp hk).2⟩, hxd⟩, hx⟩

/--
Resolved true: Skandera and Soskin proved (Theorem 5.2) that `λ₁! ⋯ λ_r! ∑_I ∏ det A[I_k] ≥ μ₁! ⋯
μ_r! ∑_J ∏ det A[J_k]` holds for every totally nonnegative `A` if and only if `λ` is majorized by
`μ`; for the converse, a totally nonnegative matrix built from `μ` makes the left side `0` and the
right side positive. AimPL records the converse as answered affirmatively. Source: AimPL: Theory and
applications of total positivity, Problem 1.55 (A. Khare), http://aimpl.org/totalpos/1/ (remark:
'This has now been answered affirmatively.'); resolution: M. Skandera and D. Soskin, Barrett-Johnson
inequalities for totally nonnegative matrices, Linear Multilinear Algebra 73 (2025), no. 10,
2320-2343, arXiv:2209.06466, Theorem 5.2 of the journal version (authors' copy
https://www.lehigh.edu/~mas906/papers/fischer.pdf): for partitions λ = (λ₁, …, λ_r), μ = (μ₁, …,
μ_s) of n, λ₁!⋯λ_r! ∑ det(A_{I₁,I₁})⋯det(A_{I_r,I_r}) ≥ μ₁!⋯μ_s! ∑ det(A_{J₁,J₁})⋯det(A_{J_s,J_s})
for all TNN A if and only if λ ⪯ μ, the converse by the matrix A = B(μ^⊤), on which the left side is
0 and the right side positive (Proposition 3.1); arXiv v3 states only the forward direction; AimPL
records the converse as answered affirmatively, https://doi.org/10.1080/03081087.2024.2446784.
-/
public theorem barrettJohnsonConverse_holds : barrettJohnsonConverse := by
  -- Only the size and row order of μ matter for constructing the test matrix.
  -- Positivity forces a valid assignment for λ even without assuming its size or order.
  intro n r lam mu _hn _hr _hlam hmu _hsum hsize hle i
  let Cells := Σ k : Fin r, Fin (mu k)
  let a : Fin n ≃ Cells := Fintype.equivOfCardEq (by simp [Cells, hsize])
  let col : Fin n → ℕ := fun x => (a x).2.val
  let e := (Tuple.sort col).trans a
  let c : Fin n → ℕ := fun x => (e x).2.val
  let g : Fin n → Fin r := fun x => (e x).1
  have hc : Monotone c := Tuple.monotone_sort col
  have bound (x) : c x < mu (g x) := (e x).2.isLt
  have fill (k d) (hd : d < mu k) : ∃ x, g x = k ∧ c x = d := by
    obtain ⟨x, hx⟩ := e.surjective ⟨k, ⟨d, hd⟩⟩
    refine ⟨x, ?_⟩
    unfold g c
    rw [hx]
    exact ⟨rfl, rfl⟩
  have unique (x y) (hg : g x = g y) (h : c x = c y) : x = y := by
    apply e.injective
    unfold g at hg
    unfold c at h
    generalize e x = u, e y = v at hg h ⊢
    obtain ⟨k, j⟩ := u
    obtain ⟨l, t⟩ := v
    change k = l at hg
    subst l
    exact congrArg (Sigma.mk k) (Fin.ext h)
  have hg (k) : #{x | g x = k} = mu k := by
    refine (card_bij (t := range (mu k)) (fun x _ => c x) ?_ ?_ ?_).trans (card_range _)
    · intro x hx
      exact mem_range.mpr (by rw [← (mem_filter.mp hx).2]; exact bound x)
    · intro x hx y hy he
      exact unique x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    · intro d hd
      obtain ⟨x, hx, hxd⟩ := fill k d (mem_range.mp hd)
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, hxd⟩
  have hpos := (blocks_positive_iff c mu).mpr ⟨g, hg, unique⟩
  obtain ⟨f, hf, hinj⟩ := (blocks_positive_iff c lam).mp
    (hpos.trans_le (hle _ (blocks_totallyNonneg hc)))
  have count (b : Fin n → Fin r) (p : Fin r → ℕ) (hb : ∀ k, #{x | b x = k} = p k) :
      ∑ k : Fin r with k.val < i, p k = #{x | (b x).val < i} := by
    simp only [← hb, sum_card_fiberwise_eq_card_filter, mem_filter, mem_univ, true_and]
  rw [count f lam hf, count g mu hg]
  exact prefix_card_le hmu g f c bound fill hinj i

end MathlibExt.Algebra.BarrettJohnsonConverseAIMLinearAlgebraProblem15Wanted
