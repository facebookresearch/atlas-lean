/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import MathlibExt.Analysis.SpectralRadiusSummable
public import MathlibExt.Analysis.SpectralRadiusSummableReal
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Domains.Biology.Ecology.LifeCyclePathWeight
public import Domains.Biology.Ecology.FundamentalMatrixMomentsLongMeanLongevityMean
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variances of the occupancy times

`occVarMatrix_occupancy_variance` identifies the variance of a stage's visit count
with the corresponding entry of the occupancy variance matrix.

## References

* S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
  “Interacting effects of unobserved heterogeneity and individual stochasticity in the life
  history of the southern fulmar”, *Journal of Animal Ecology* (2018), Section 3.4.1, Eq. (5),
  doi:10.1111/1365-2656.12752 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted

open scoped Topology

/-- **Occupancy count along a path.** `occCount j l i` is the number of time steps the path
`l` from the starting stage `j` spends in stage `i`: the count of `i` in `j :: l` (the
states at times `0, …, k - 1` for a path of length `k - 1`, absorbed at time `k`). -/
def occCount {S : Type*} [Fintype S] [DecidableEq S] (j : S) (l : List S) (i : S) : ℕ :=
  (j :: l).count i

/-- **Occupancy variance matrix** `V = (2 N_dg - I) N - N ⊙ N` (Jenouvrier et al. 2018,
Eq. (5)): `N_dg` is the diagonal matrix with the diagonal of the fundamental matrix `N`, and
`⊙` (`Matrix.hadamard`) is the elementwise product. -/
noncomputable def occVarMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : Matrix S S ℝ :=
  let N := fundamentalMatrix U
  (((2 : ℝ) • Matrix.diagonal (Matrix.diag N) - 1) * N) - Matrix.hadamard N N

section

variable {S : Type*} [Fintype S] [DecidableEq S]

private def shortPaths : ℕ → Finset (List S)
  | 0 => ∅
  | n + 1 => insert [] ((Finset.univ ×ˢ shortPaths n).image fun p : S × List S => p.1 :: p.2)

private theorem mem_shortPaths (n : ℕ) (l : List S) : l ∈ shortPaths n ↔ l.length < n := by
  induction n generalizing l with
  | zero => simp [shortPaths]
  | succ n ih =>
    cases l with
    | nil => simp [shortPaths]
    | cons x l => simp [shortPaths, Finset.mem_image, ih]

private theorem sum_shortPaths_succ (n : ℕ) (f : List S → ℝ) :
    ∑ l ∈ shortPaths (n + 1), f l = f [] + ∑ x, ∑ l ∈ shortPaths n, f (x :: l) := by
  rw [shortPaths, Finset.sum_insert (by simp)]
  congr 1
  rw [Finset.sum_image]
  · exact Finset.sum_product _ _ _
  · intro a _ b _ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

private def listCases (S : Type*) : Unit ⊕ (S × List S) ≃ List S where
  toFun := Sum.elim (fun _ => []) (fun p => p.1 :: p.2)
  invFun
    | [] => Sum.inl ()
    | x :: l => Sum.inr (x, l)
  left_inv := by
    intro x
    rcases x with _ | ⟨x, l⟩ <;> rfl
  right_inv := by
    intro l
    cases l <;> rfl

omit [Fintype S] [DecidableEq S] in
private theorem tsum_list_eq (f : List S → ℝ) [Fintype S] (hf : Summable f) :
    ∑' l, f l = f [] + ∑ x, ∑' l, f (x :: l) := by
  let g := f ∘ listCases S
  have hg : Summable g := (listCases S).summable_iff.2 hf
  have hl := hg.comp_injective Sum.inl_injective
  have hr := hg.comp_injective Sum.inr_injective
  dsimp only [Function.comp_def] at hl hr
  rw [← (listCases S).tsum_eq f]
  change (∑' z, g z) = _
  rw [hl.tsum_sum hr]
  have hprod : (∑' p : S × List S, g (Sum.inr p)) = ∑ x, ∑' l, f (x :: l) := by
    rw [hr.tsum_prod, tsum_fintype]
    rfl
  rw [hprod]
  simp [g, listCases, tsum_fintype]

private theorem vecMul_one_sub_apply (U : Matrix S S ℝ) (v : S → ℝ) (j : S) :
    Matrix.vecMul v (1 - U) j = v j - ∑ x, U x j * v x := by
  rw [Matrix.vecMul_sub, Matrix.vecMul_one]
  simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, mul_comm]

/-- A nonnegative solution of the path recursion bounds the finite path sums.
Summability then gives the same recursion for the full sums, which determines them uniquely. -/
private theorem hasSum_of_path_recursion {U : Matrix S S ℝ} (hU0 : ∀ x j, 0 ≤ U x j)
    (hunit : IsUnit (1 - U)) (f : S → List S → ℝ) (g : S → S → List S → ℝ)
    (hf : ∀ j l, 0 ≤ f j l) (hg : ∀ j x l, 0 ≤ g j x l)
    (hgs : ∀ j x, Summable (g j x))
    (hstep : ∀ j x l, f j (x :: l) = U x j * (f x l + g j x l))
    (v : S → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hrec : ∀ j, v j = f j [] + ∑ x, U x j * (v x + ∑' l, g j x l)) :
    ∀ j, HasSum (f j) (v j) := by
  have hbound : ∀ n j, (∑ l ∈ shortPaths n, f j l) ≤ v j := by
    intro n
    induction n with
    | zero => simpa [shortPaths] using hv
    | succ n ih =>
      intro j
      rw [sum_shortPaths_succ, hrec j]
      refine add_le_add le_rfl ?_
      apply Finset.sum_le_sum
      intro x _
      simp only [hstep, ← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (ih x) ((hgs j x).sum_le_tsum _ fun l _ => hg j x l)) (hU0 x j)
  have hs (j : S) : Summable (f j) := by
    apply summable_of_sum_le (c := v j) (hf j)
    intro t
    have ht : t ⊆ shortPaths (t.sup List.length + 1) := fun l hl =>
      (mem_shortPaths _ _).2 (Nat.lt_succ_of_le (Finset.le_sup hl))
    exact (Finset.sum_le_sum_of_subset_of_nonneg ht fun l _ _ => hf j l).trans (hbound _ j)
  let a : S → ℝ := fun j => ∑' l, f j l
  have ha (j : S) : a j = f j [] + ∑ x, U x j * (a x + ∑' l, g j x l) := by
    change (∑' l, f j l) = _
    rw [tsum_list_eq _ (hs j)]
    simp_rw [hstep, tsum_mul_left, (hs _).tsum_add (hgs _ _)]
    rfl
  have heq : Matrix.vecMul a (1 - U) = Matrix.vecMul v (1 - U) := by
    funext j
    simp only [vecMul_one_sub_apply]
    have ha' := ha j
    have hv' := hrec j
    simp only [mul_add, Finset.sum_add_distrib] at ha' hv'
    linarith
  have hav := Matrix.vecMul_injective_of_isUnit hunit heq
  intro j
  exact (congrFun hav j) ▸ (hs j).hasSum

private theorem pathWeight_nonneg (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1) (j : S) (l : List S) :
    0 ≤ pathWeight U j l := by
  induction l generalizing j with
  | nil => exact sub_nonneg.mpr (hUsub j)
  | cons x l ih => exact mul_nonneg (hU0 x j) (ih x)

private theorem hasSum_pathWeight {U : Matrix S S ℝ} (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1) (hunit : IsUnit (1 - U)) :
    ∀ j, HasSum (pathWeight U j) 1 := by
  refine hasSum_of_path_recursion hU0 hunit (pathWeight U) (fun _ _ _ => 0)
    (pathWeight_nonneg U hU0 hUsub) (fun _ _ _ => le_rfl) (fun _ _ => summable_zero)
    (fun j x l => by simp [pathWeight]) (fun _ => 1) (fun _ => zero_le_one) ?_
  intro j
  simp [pathWeight]

private theorem occCount_nil_cast (i j : S) :
    (occCount j [] i : ℝ) = (1 : Matrix S S ℝ) i j := by
  by_cases h : i = j <;> simp [occCount, Matrix.one_apply, h, eq_comm]

private theorem occCount_cons_cast (i j x : S) (l : List S) :
    (occCount j (x :: l) i : ℝ) =
      (1 : Matrix S S ℝ) i j + (occCount x l i : ℝ) := by
  change (([j] ++ (x :: l)).count i : ℝ) = _ + ((x :: l).count i : ℝ)
  rw [List.count_append, Nat.cast_add, ← occCount_nil_cast i j]
  rfl

private theorem fundamentalMatrix_row_recursion {U : Matrix S S ℝ}
    (hunit : IsUnit (1 - U)) (i j : S) :
    fundamentalMatrix U i j = (1 : Matrix S S ℝ) i j +
      ∑ x, U x j * fundamentalMatrix U i x := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have h := congrArg (fun A : Matrix S S ℝ => A i j) (Matrix.nonsing_inv_mul (1 - U) hdet)
  change Matrix.vecMul (fundamentalMatrix U i) (1 - U) j = _ at h
  rw [vecMul_one_sub_apply] at h
  linarith

end

/-- **Variances of the occupancy times.** Let `U` be the transient matrix of a life cycle with
finitely many living stages `S`: entries nonnegative with column sums at most `1` (the death
probabilities `1 - ∑ i, U i j` are nonnegative) and spectral radius below `1`, and weigh each path
`l` from stage `j` by `pathWeight U j l`. Then the variance of the number of time steps that an
individual starting in stage `j` spends in stage `i` is the entry `V i j` of
`V = (2 N_dg - I) N - N ⊙ N`.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in the life
history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1,
"Longevity and stage occupancy", Eq. (5), doi:10.1111/1365-2656.12752 (not read; unverified),
crediting H. Caswell (2001, 2006, 2009). -/
public theorem occVarMatrix_occupancy_variance {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ)
    (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ i j, (∑' l : List S, pathWeight U j l * (occCount j l i : ℝ) ^ 2) -
        (∑' l : List S, pathWeight U j l * (occCount j l i : ℝ)) ^ 2 = occVarMatrix U i j
    := by
  intro i j
  have hunit := Matrix.isUnit_one_sub_of_spectralRadius_lt_one hρ
  have hw := pathWeight_nonneg U hU0 hUsub
  have hm := hasSum_pathWeight hU0 hUsub hunit
  let d : S → ℝ := (1 : Matrix S S ℝ) i
  let n : S → ℝ := fundamentalMatrix U i
  let c (j : S) (l : List S) : ℝ := occCount j l i
  have hd (j : S) : 0 ≤ d j := by
    by_cases h : i = j <;> simp [d, Matrix.one_apply, h]
  have hd₂ (j : S) : d j ^ 2 = d j := by
    by_cases h : i = j <;> simp [d, Matrix.one_apply, h]
  have hn : ∀ j, 0 ≤ n j := fun j => Matrix.inv_one_sub_nonneg hU0 hρ i j
  have hN : ∀ j, n j = d j + ∑ x, U x j * n x := fundamentalMatrix_row_recursion hunit i
  have hc (j : S) : c j [] = d j := occCount_nil_cast i j
  have hcons (j x : S) (l : List S) : c j (x :: l) = d j + c x l :=
    occCount_cons_cast i j x l
  let f (j : S) (l : List S) := pathWeight U j l * c j l
  have hf (j : S) (l : List S) : 0 ≤ f j l := mul_nonneg (hw j l) (Nat.cast_nonneg _)
  have hmean : ∀ j, HasSum (f j) (n j) := by
    refine hasSum_of_path_recursion hU0 hunit f (fun j x l => d j * pathWeight U x l)
      hf (fun j x l => mul_nonneg (hd j) (hw x l))
      (fun j x => ((hm x).mul_left (d j)).summable) ?_ n hn ?_
    · intro j x l
      dsimp only [f]
      rw [hcons, pathWeight]
      ring
    · intro j
      simp only [f, hc, pathWeight, tsum_mul_left, (hm _).tsum_eq, mul_one]
      rw [hN j]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
  let k := 2 * n i - 1
  have hni : n i = 1 + ∑ x, U x i * n x := by simpa [d] using hN i
  have hk : 0 ≤ k := by
    have h := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => mul_nonneg (hU0 x i) (hn x)
    dsimp [k]
    linarith
  have hsource (j : S) : k * d j = d j * (1 + 2 * ∑ x, U x j * n x) := by
    by_cases h : i = j
    · subst j
      simp only [d, Matrix.one_apply_eq, mul_one, one_mul, k]
      linarith
    · simp [d, h]
  have hsecond : ∀ j, HasSum (fun l => pathWeight U j l * c j l ^ 2) (k * n j) := by
    let g (j x : S) (l : List S) := d j * (pathWeight U x l + 2 * f x l)
    have hg (j x : S) : HasSum (g j x) (d j * (1 + 2 * n x)) :=
      (((hm x).add ((hmean x).mul_left 2)).mul_left (d j))
    refine hasSum_of_path_recursion hU0 hunit _
      g (fun j l => mul_nonneg (hw j l) (sq_nonneg _))
      (fun j x l => mul_nonneg (hd j) (add_nonneg (hw x l) (mul_nonneg (by norm_num) (hf x l))))
      (fun j x => (hg j x).summable) ?_ _ (fun j => mul_nonneg hk (hn j)) ?_
    · intro j x l
      simp only [g, f, hcons, pathWeight, add_sq, hd₂]
      ring
    · intro j
      simp only [(hg _ _).tsum_eq, pathWeight, hc, hd₂]
      have hsum : (∑ x, U x j * (k * n x + d j * (1 + 2 * n x))) =
          k * (∑ x, U x j * n x) + d j * (∑ x, U x j) + (2 * d j) * (∑ x, U x j * n x) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hsum]
      conv_lhs => rw [hN j, mul_add, hsource j]
      ring
  change (∑' l, pathWeight U j l * c j l ^ 2) - (∑' l, f j l) ^ 2 = _
  rw [(hsecond j).tsum_eq, (hmean j).tsum_eq]
  simp [occVarMatrix, sub_mul, Matrix.diagonal_mul, Matrix.hadamard_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.diag, k, n]
  ring

end WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted
