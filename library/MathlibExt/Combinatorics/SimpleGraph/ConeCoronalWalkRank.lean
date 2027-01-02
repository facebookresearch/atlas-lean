/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.SimpleGraph.CycleGames
public import MathlibExt.LinearAlgebra.Matrix.AllOnesKrylov
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coronal and walk rank of a graph cone

The cone adds a single universal vertex. Its coronal is a fractional linear expression in
the original coronal. A possible common factor at minus one explains why adjoining this vertex
does not always raise the walk rank. The link to rank is the degree of the reduced denominator:
each distinct eigenvalue seen by the all-ones vector contributes one pole and one independent
walk direction, including when eigenvalues have multiplicities.
-/

open Matrix Polynomial Finset

namespace SimpleGraph.ConeWalk

/-- **Cone over a finite simple graph.**

Keep all original edges and add one new vertex adjacent to every original vertex.

Source: C. Zhu and Q. Yue, *A Characterization of Walk-Matrix Equivalence at Corank Two via
Reciprocal WQH Switching*, [arXiv:2609.36895v2](https://arxiv.org/pdf/2609.36895v2#page=10),
§5, p. 10,
notation $U(X)=X\vee K_1$. -/
public abbrev adjoinApex {ι : Type*} (G : SimpleGraph ι) : SimpleGraph (ι ⊕ Unit) :=
  MetaMathlibExt.graphJoin G (⊥ : SimpleGraph Unit)

/-- **All-ones resolvent coronal of a graph.**

For adjacency matrix $A$ and the all-ones vector $e$, the graph coronal is the rational
function $e^T(xI-A)^{-1}e$. Here the indeterminate belongs to $\mathbb R(x)$.

Source: C. Zhu and Q. Yue, *A Characterization of Walk-Matrix Equivalence at Corank Two via
Reciprocal WQH Switching*, [arXiv:2609.36895v2](https://arxiv.org/pdf/2609.36895v2#page=10),
§5, p. 10, where the coronal is attributed to McLeman and McNicholas [13]. -/
@[expose] public noncomputable def graphCoronal {ι : Type*} [Fintype ι] (G : SimpleGraph ι) :
    RatFunc ℝ := by
  classical
  let M := Matrix.scalar ι (RatFunc.X : RatFunc ℝ) - (G.adjMatrix ℝ).map RatFunc.C
  exact ∑ i, (M⁻¹ *ᵥ (fun _ ↦ 1)) i

/-- **Matrix of all-ones walk vectors in increasing degree.**

Column $k$ is $A^k e$ for $0\le k<|V|$ in the given vertex labeling.

Source: C. Zhu and Q. Yue, *A Characterization of Walk-Matrix Equivalence at Corank Two via
Reciprocal WQH Switching*, [arXiv:2609.36895v2, pp. 1–3](https://arxiv.org/pdf/2609.36895v2).
-/
public noncomputable abbrev walkMatrix {ι : Type*} [Fintype ι] (G : SimpleGraph ι) :
    Matrix ι (Fin (Fintype.card ι)) ℝ := by
  classical
  exact (G.adjMatrix ℝ).allOnesKrylov (Fintype.card ι)

private abbrev RF := RatFunc ℝ
private abbrev Pol := ℝ[X]
private noncomputable def emb : Pol →+* RF := algebraMap Pol RF
private noncomputable def x : RF := RatFunc.X
private noncomputable def pencil {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix ι ι RF :=
  Matrix.scalar ι x - A.map RatFunc.C
private noncomputable def cor {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : RF :=
  ∑ i, ((pencil A)⁻¹ *ᵥ (fun _ ↦ 1)) i
private noncomputable def walk {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix ι (Fin (Fintype.card ι)) ℝ := fun i k ↦ ((A ^ k.val) *ᵥ (fun _ ↦ 1)) i
private noncomputable def border {ι : Type*} (A : Matrix ι ι ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks A (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0
private noncomputable def active {ι : Type*} [Fintype ι] (l b : ι → ℝ) : Finset ℝ := by
  classical exact (univ.filter fun i ↦ b i ≠ 0).image l
private noncomputable def weight {ι : Type*} [Fintype ι] (l b : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if l i = t then (b i)^2 else 0
private noncomputable def rows {ι : Type*} [Fintype ι] (l b : ι → ℝ) :
    Matrix ι (Fin (Fintype.card ι)) ℝ :=
  fun i k ↦ b i * l i ^ k.val
private noncomputable def D (s : Finset ℝ) : Pol := ∏ t ∈ s, (Polynomial.X - Polynomial.C t)
private noncomputable def H (s : Finset ℝ) (w : ℝ → ℝ) : Pol :=
  ∑ t ∈ s, Polynomial.C (w t) * D (s.erase t)
private noncomputable def moment (s : Finset ℝ) (w : ℝ → ℝ) : RF :=
  ∑ t ∈ s, RatFunc.C (w t) / (x - RatFunc.C t)

section

private theorem pencil_unit {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    IsUnit (pencil A).det := by
  have h : (A.charmatrix).map emb = pencil A := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [pencil, x, emb, Matrix.scalar_apply, Matrix.charmatrix_apply_eq]
    · simp [pencil, x, emb, Matrix.scalar_apply, hij]
  rw [← h]
  change IsUnit (emb.mapMatrix A.charmatrix).det
  rw [← RingHom.map_det, ← Matrix.charpoly, isUnit_iff_ne_zero]
  exact RatFunc.algebraMap_ne_zero A.charpoly_monic.ne_zero

private theorem reduced_unique {h m g d : Pol} (hm : m.Monic) (hd : d.Monic)
    (hc : IsCoprime h m) (hg : IsCoprime g d) (he : emb h / emb m = emb g / emb d) :
    h = g ∧ m = d := by
  have hem : emb m ≠ 0 := RatFunc.algebraMap_ne_zero hm.ne_zero
  have hed : emb d ≠ 0 := RatFunc.algebraMap_ne_zero hd.ne_zero
  have hp : h * d = g * m := by
    apply RatFunc.algebraMap_injective ℝ
    simpa only [emb, map_mul] using (div_eq_div_iff hem hed).mp he
  have hm' : m ∣ d := hc.symm.dvd_of_dvd_mul_left (hp ▸ dvd_mul_left _ _)
  have hd' : d ∣ m := hg.symm.dvd_of_dvd_mul_left (hp.symm ▸ dvd_mul_left _ _)
  have hmd := Polynomial.eq_of_monic_of_associated hm hd (associated_of_dvd_dvd hm' hd')
  subst d
  exact ⟨mul_right_cancel₀ hm.ne_zero hp, rfl⟩

open scoped Classical in
private theorem cone_adj {ι : Type*} (G : SimpleGraph ι) :
    (adjoinApex G).adjMatrix ℝ = border (G.adjMatrix ℝ) := by
  ext (i | u) (j | v) <;>
    simp [adjoinApex, MetaMathlibExt.graphJoin, border,
      SimpleGraph.adjMatrix_apply, SimpleGraph.sup_adj, SimpleGraph.sum,
      completeBipartiteGraph, Matrix.fromBlocks]

end

section

/- The coronal in an orthogonal eigenbasis is a sum of simple fractions weighted by the
squared coordinates of the all-ones vector. -/
private theorem cor_in_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A U : Matrix ι ι ℝ) (l : ι → ℝ) (hA : A = U * diagonal l * Uᵀ)
    (hu : Uᵀ * U = 1) (huv : U * Uᵀ = 1) :
    let b := Uᵀ *ᵥ (fun _ ↦ (1 : ℝ))
    cor A = ∑ i, RatFunc.C ((b i) ^ 2) / (x - RatFunc.C (l i)) := by
  intro b
  let V := U.map (RatFunc.C : ℝ →+* RF)
  let d := fun i ↦ x - RatFunc.C (l i)
  have hd (i : ι) : d i ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ Polynomial.X_ne_C (l i) (RatFunc.algebraMap_injective ℝ h)
  have hVV : V * Vᵀ = 1 := by
    change U.map RatFunc.C * Uᵀ.map RatFunc.C = _
    rw [← Matrix.map_mul, huv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hAU : A * U = U * diagonal l := by rw [hA, Matrix.mul_assoc, hu, mul_one]
  have hAV : A.map RatFunc.C * V = V * diagonal (fun i ↦ RatFunc.C (l i)) := by
    simpa only [V, Matrix.map_mul, diagonal_map (map_zero RatFunc.C)] using
      congrArg (fun M : Matrix ι ι ℝ ↦ M.map (RatFunc.C : ℝ →+* RF)) hAU
  have hPV : pencil A * V = V * diagonal d := by
    rw [pencil, sub_mul, hAV, Matrix.scalar_comm x (Commute.all x) V, ← mul_sub,
      scalar_apply, diagonal_sub]
  have hinv : (pencil A)⁻¹ = V * diagonal (fun i ↦ (d i)⁻¹) * Vᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPV, Matrix.mul_assoc V, diagonal_mul_diagonal]
    simpa only [mul_inv_cancel₀ (hd _), diagonal_one, mul_one] using hVV
  let e := fun _ : ι ↦ (1 : RF)
  have hb : Vᵀ *ᵥ e = fun i ↦ RatFunc.C (b i) := by
    funext i
    simpa only [Function.comp_def, map_one, transpose_map, b, V, e] using
      (RatFunc.C.map_mulVec Uᵀ (fun _ ↦ (1 : ℝ)) i).symm
  calc
    cor A = e ⬝ᵥ (pencil A)⁻¹ *ᵥ e := by simp [cor, dotProduct, e]
    _ = (Vᵀ *ᵥ e) ⬝ᵥ diagonal (fun i ↦ (d i)⁻¹) *ᵥ (Vᵀ *ᵥ e) := by
      rw [hinv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
    _ = _ := by
      rw [hb]
      apply Finset.sum_congr rfl
      intro i _
      rw [mulVec_diagonal, map_pow RatFunc.C, div_eq_mul_inv]
      dsimp only [d]
      ring

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- A real symmetric matrix admits an orthogonal diagonalization indexed by `ι` itself. -/
private theorem spectral_data (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    ∃ (U : Matrix ι ι ℝ) (l : ι → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * diagonal l * Uᵀ := by
  have h : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  refine ⟨h.eigenvectorUnitary, h.eigenvalues, ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  · exact h.spectral_theorem

/- In an orthonormal eigenbasis, the walk columns are powers of the eigenvalues
weighted by the coordinates of the all-ones vector. The change of basis preserves rank. -/
private theorem walk_rank_in_basis (A U : Matrix ι ι ℝ) (l : ι → ℝ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hA : A = U * diagonal l * Uᵀ) :
    (walk A).rank = (rows l (Uᵀ *ᵥ (fun _ ↦ 1))).rank := by
  have h : SemiconjBy Uᵀ A (diagonal l) := by
    change Uᵀ * A = diagonal l * Uᵀ
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]
  have hrows : Uᵀ * walk A = rows l (Uᵀ *ᵥ (fun _ ↦ 1)) := by
    ext i k
    change (Uᵀ *ᵥ ((A ^ k.val) *ᵥ (fun _ ↦ 1))) i = (Uᵀ *ᵥ (fun _ ↦ 1)) i * l i ^ k.val
    rw [mulVec_mulVec, (h.pow_right k.val).eq, ← mulVec_mulVec, diagonal_pow, mulVec_diagonal,
      Pi.pow_apply, mul_comm]
  have hunit : IsUnit Uᵀ := ⟨⟨Uᵀ, U, hUtU, hUUt⟩, rfl⟩
  rw [← hrows, rank_mul_eq_right_of_isUnit_det _ _ (Uᵀ.isUnit_iff_isUnit_det.mp hunit)]

end

section

/- Every active label has positive weight: at least one of its squares is positive. -/
private theorem weight_pos {ι : Type*} [Fintype ι] (l b : ι → ℝ) {t : ℝ} (ht : t ∈ active l b) :
    0 < weight l b t := by
  classical
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
  have hb : b i ≠ 0 := (Finset.mem_filter.mp hi).2
  unfold weight
  apply Finset.sum_pos'
  · intro j _
    exact ite_nonneg (sq_nonneg _) le_rfl
  · exact ⟨i, Finset.mem_univ i, by simpa using sq_pos_of_ne_zero hb⟩

/- At a repeated label the squared coefficients add; zero coefficients contribute no residue. -/
private theorem group_residues {ι : Type*} [Fintype ι] (l b : ι → ℝ) :
    (∑ i, RatFunc.C ((b i) ^ 2) / (x - RatFunc.C (l i))) =
      moment (active l b) (weight l b) := by
  classical
  calc
    _ = ∑ i, ∑ t ∈ active l b,
          if l i = t then RatFunc.C ((b i) ^ 2) / (x - RatFunc.C t) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hb : b i = 0
      · simp [hb]
      · have hi : l i ∈ active l b :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩, rfl⟩
        simp [hi]
    _ = _ := by
      rw [Finset.sum_comm, moment]
      apply Finset.sum_congr rfl
      intro t _
      rw [weight, map_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : l i = t <;> simp [h]

end

section

/- The weighted power matrix has rank equal to the number of distinct nodes carrying
at least one nonzero weight. -/
private theorem active_rank {ι : Type*} [Fintype ι] (l b : ι → ℝ) :
    (rows l b).rank = (active l b).card := by
  classical
  let s := active l b
  have mem_iff (x : ℝ) : x ∈ s ↔ ∃ i, b i ≠ 0 ∧ l i = x := by
    simp [s, active]
  apply le_antisymm
  · -- Each nonzero row is a multiple of the power vector of its active node.
    let v (x : s) (j : Fin (Fintype.card ι)) := (x : ℝ) ^ j.val
    rw [Matrix.rank_eq_finrank_span_row]
    calc
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
        apply Submodule.finrank_mono
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        by_cases hi : b i = 0
        · have hz : (rows l b).row i = 0 := by ext j; simp [rows, hi]
          rw [hz]
          exact Submodule.zero_mem _
        · let x : s := ⟨l i, (mem_iff _).2 ⟨i, hi, rfl⟩⟩
          change b i • v x ∈ _
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
      _ ≤ Fintype.card s := finrank_range_le_card (R := ℝ) v
      _ = s.card := Fintype.card_coe _
  · -- Take one row per active node and the first `s.card` columns.
    let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    choose r hr hl using fun i : Fin s.card ↦ (mem_iff _).1 (e i).property
    have hs : s.card ≤ Fintype.card ι :=
      Finset.card_image_le.trans (Finset.card_le_univ _)
    let c : Fin s.card → Fin (Fintype.card ι) := Fin.castLE hs
    have hinj : Function.Injective (l ∘ r) := by
      intro i j h
      apply e.injective
      exact Subtype.ext ((hl i).symm.trans (h.trans (hl j)))
    have hd : ((rows l b).submatrix r c).det ≠ 0 := by
      change (Matrix.of fun i j ↦ b (r i) * Matrix.vandermonde (l ∘ r) i j).det ≠ 0
      rw [Matrix.det_mul_column]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr i)
        (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
    simpa only [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] using
      (rows l b).rank_submatrix_le r c

end

section

/- The sum of simple fractions with positive weights over `s` has reduced numerator `H s w`
    and monic denominator `D s`, also when `s` is empty. -/
private theorem partial_data (s : Finset ℝ) (w : ℝ → ℝ) (hw : ∀ t ∈ s, 0 < w t) :
    (D s).Monic ∧ (D s).natDegree = s.card ∧ (H s w).natDegree ≤ (D s).natDegree ∧
      IsCoprime (H s w) (D s) ∧ moment s w = emb (H s w) / emb (D s) := by
  classical
  have hm : (D s).Monic := monic_prod_X_sub_C id s
  have hd (u : Finset ℝ) : (D u).natDegree = u.card := natDegree_finsetProd_X_sub_C_eq_card u id
  refine ⟨hm, hd s, ?_, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le s _ fun t _ ↦ (natDegree_C_mul_le _ _).trans ?_
    rw [hd (s.erase t), hd s]
    exact card_erase_le
  · refine IsCoprime.prod_right fun t ht ↦ IsCoprime.symm ?_
    apply (EuclideanDomain.dvd_or_coprime _ _ (irreducible_X_sub_C t)).resolve_left
    rw [dvd_iff_isRoot, IsRoot, H, eval_finsetSum, sum_eq_single_of_mem t ht]
    · simp only [eval_mul, eval_C, D, eval_prod, eval_sub, eval_X]
      exact mul_ne_zero (hw t ht).ne' (prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr (mem_erase.mp hj).1.symm)
    · intro j _ hjt
      simp only [eval_mul, eval_C, D, eval_prod, eval_sub, eval_X]
      rw [prod_eq_zero (mem_erase.mpr ⟨hjt.symm, ht⟩) (sub_self t), mul_zero]
  · have hD : emb (D s) ≠ 0 := RatFunc.algebraMap_ne_zero hm.ne_zero
    apply (eq_div_iff hD).mpr
    rw [moment, Finset.sum_mul, H, map_sum]
    apply sum_congr rfl
    intro t ht
    have hfac : (X - C t) * D (s.erase t) = D s := s.mul_prod_erase (fun j ↦ X - C j) ht
    have hlin : emb (X - C t) = x - RatFunc.C t := map_sub emb _ _
    have hne : x - RatFunc.C t ≠ 0 := hlin ▸ RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero t)
    rw [← hfac, map_mul, hlin, ← mul_assoc, div_mul_cancel₀ _ hne, map_mul]
    rfl

end

section

/- The leading term of `X * m` survives subtraction of `h`, even if `h = 0`. -/
private theorem coneDen_monic_natDegree {h m : Pol} (hm : m.Monic)
    (hdeg : h.natDegree ≤ m.natDegree) :
    (X * m - h).Monic ∧ (X * m - h).natDegree = m.natDegree + 1 := by
  have hlt : h.natDegree < (X * m).natDegree := by
    rw [natDegree_X_mul hm.ne_zero]
    exact Nat.lt_succ_of_le hdeg
  exact ⟨(monic_X.mul hm).sub_of_left (degree_lt_degree hlt),
    (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (natDegree_X_mul hm.ne_zero)⟩

/- At zero the transformed denominator is the negative of the original numerator. -/
private theorem coneDen_eval_zero (h m : Pol) : (X * m - h).eval 0 = -h.eval 0 := by
  simp

/- At `-1` the transformed numerator is the sum of the two original values. -/
private theorem coneNum_eval_neg_one (h m : Pol) :
    ((X + 2) * h + m).eval (-1) = m.eval (-1) + h.eval (-1) := by
  norm_num [add_comm]

/- Coprimality survives the cone transform when `-1` is not a common zero of the output. -/
private theorem isCoprime_coneNum_coneDen {h m : Pol} (hcop : IsCoprime h m)
    (heval : m.eval (-1) + h.eval (-1) ≠ 0) : IsCoprime ((X + 2) * h + m) (X * m - h) := by
  let d := X * m - h
  have hmd : IsCoprime m d := IsCoprime.mul_sub_right_right_iff.mpr hcop.symm
  have hd : d.eval (-1) ≠ 0 := by
    simpa [d, neg_add_rev, sub_eq_add_neg, add_comm] using neg_ne_zero.mpr heval
  have hlin : IsCoprime (X + 1) d := by
    have hc : IsCoprime (X - C (-1 : ℝ)) d :=
      (irreducible_X_sub_C (-1 : ℝ)).coprime_iff_not_dvd.mpr fun hdvd ↦
        hd (dvd_iff_isRoot.mp hdvd)
    simpa using hc
  have hid : (X + 2) * d + ((X + 2) * h + m) = (X + 1) ^ 2 * m := by
    dsimp [d]
    ring
  apply IsCoprime.of_mul_add_right_left (z := X + 2)
  change IsCoprime ((X + 2) * d + ((X + 2) * h + m)) d
  rw [hid]
  exact hlin.pow_left.mul_left hmd

end

section

/- Adjoining an all-ones row and column with a zero corner transforms the coronal
by a fractional linear function over `RatFunc ℝ`. -/
private theorem border_coronal {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : IsUnit (pencil A).det) (hU : IsUnit (pencil (border A)).det)
    (hden : x - cor A ≠ 0) :
    cor (border A) = (1 + (x + 2) * cor A) / (x - cor A) := by
  let u := (pencil A)⁻¹ *ᵥ (fun _ ↦ (1 : RF))
  have hu : pencil A *ᵥ u = (fun _ ↦ 1) := by
    rw [show u = _ from rfl, mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
  have hsum : ∑ i, u i = cor A := rfl
  let z := (1 + cor A) / (x - cor A)
  have hz : z * (x - cor A) = 1 + cor A := div_mul_cancel₀ _ hden
  let v : ι ⊕ Unit → RF := Sum.elim ((1 + z) • u) (fun _ ↦ z)
  have hblock : pencil (border A) = fromBlocks (pencil A) (of fun _ _ ↦ -1)
      (of fun _ _ ↦ -1) (of fun _ _ ↦ x) := by
    ext (i | i) (j | j) <;> simp [pencil, border, fromBlocks, scalar_apply, diagonal_apply]
  have hsolve : pencil (border A) *ᵥ v = (fun _ ↦ 1) := by
    rw [hblock, fromBlocks_mulVec]
    funext i
    cases i with
    | inl i =>
      change (pencil A *ᵥ ((1 + z) • u)) i + (∑ _ : Unit, -1 * z) = 1
      rw [mulVec_smul, hu]
      simp
    | inr i =>
      change (∑ j, -1 * ((1 + z) * u j)) + (∑ _ : Unit, x * z) = 1
      simp only [neg_one_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, hsum,
        Fintype.sum_unique]
      linear_combination hz
  have hinv : (pencil (border A))⁻¹ *ᵥ (fun _ ↦ 1) = v := by
    rw [← hsolve, mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
  unfold cor at ⊢
  rw [hinv, Fintype.sum_sum_type]
  change (∑ j, (1 + z) * u j) + (∑ _ : Unit, z) = (1 + (x + 2) * cor A) / (x - cor A)
  rw [← Finset.mul_sum, hsum, Fintype.sum_unique, eq_div_iff hden]
  linear_combination (1 + cor A) * hz

end

private theorem reduced_rank {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hs : A.IsSymm) (h m : Pol) (hm : m.Monic) (hc : IsCoprime h m)
    (he : cor A = emb h / emb m) : (walk A).rank = m.natDegree ∧ h.natDegree ≤ m.natDegree := by
  obtain ⟨U, l, hu, huv, ha⟩ := spectral_data A hs
  let b := Uᵀ *ᵥ (fun _ ↦ (1 : ℝ))
  let s := active l b
  let w := weight l b
  obtain ⟨hD, hdeg, hle, hcop, hfrac⟩ := partial_data s w (fun _ ht ↦ weight_pos l b ht)
  have hgamma : cor A = moment s w := (cor_in_basis A U l ha hu huv).trans (group_residues l b)
  have hid := reduced_unique hm hD hc hcop (he.symm.trans (hgamma.trans hfrac))
  rw [hid.1, hid.2]
  exact ⟨(walk_rank_in_basis A U l hu huv ha).trans ((active_rank l b).trans hdeg.symm), hle⟩

private theorem border_fraction {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h m : Pol) (hm : m.Monic) (hd : (X * m - h).Monic) (he : cor A = emb h / emb m) :
    cor (border A) = emb ((X + 2) * h + m) / emb (X * m - h) := by
  have hm' : emb m ≠ 0 := RatFunc.algebraMap_ne_zero hm.ne_zero
  have hd' : emb (X * m - h) ≠ 0 := RatFunc.algebraMap_ne_zero hd.ne_zero
  have heg : x * emb m - emb h ≠ 0 := by simpa [emb, x] using hd'
  have hn : x - cor A ≠ 0 := by
    rw [he, sub_ne_zero]
    intro eq
    exact heg (sub_eq_zero.mpr ((eq_div_iff hm').mp eq))
  rw [border_coronal A (pencil_unit A) (pencil_unit _) hn, he]
  change _ = emb ((X + 2) * h + m) / emb (X * m - h)
  have ex : emb X = x := rfl
  simp only [map_add, map_sub, map_mul, map_ofNat, ex]
  field_simp [hm', heg]
  ring

open scoped Classical in
private theorem cor_graph {ι : Type*} [Fintype ι] (G : SimpleGraph ι) :
    graphCoronal G = cor (G.adjMatrix ℝ) := rfl

open scoped Classical in
private theorem cor_cone {ι : Type*} [Fintype ι] (G : SimpleGraph ι) :
    graphCoronal (adjoinApex G) = cor (border (G.adjMatrix ℝ)) := by
  rw [cor_graph, cone_adj]
  congr 1

/-- **Walk-matrix rank is the degree of the reduced coronal denominator.**

For a finite graph write $\Gamma=h/m$ with coprime real polynomials and $m$ monic. Then
$\operatorname{rank}W=\deg m$. In particular a repeated adjacency eigenvalue contributes
only once, and only when the all-ones vector has a nonzero projection on its eigenspace.

Source: C. Zhu and Q. Yue, *A Characterization of Walk-Matrix Equivalence at Corank Two via
Reciprocal WQH Switching*, [arXiv:2609.36895v2](https://arxiv.org/pdf/2609.36895v2#page=10),
§5, p. 10, immediately before Proposition 5.2, citing [8,9] for the walk-rank relation. -/
public theorem rank_of_reduced_coronal {ι : Type*} [Fintype ι] (G : SimpleGraph ι)
    (h m : ℝ[X]) (hm : m.Monic) (hc : IsCoprime h m)
    (he : graphCoronal G = algebraMap ℝ[X] (RatFunc ℝ) h / algebraMap ℝ[X] (RatFunc ℝ) m) :
    (walkMatrix G).rank = m.natDegree := by
  classical
  exact (reduced_rank (G.adjMatrix ℝ) G.isSymm_adjMatrix h m hm hc he).1

/-- **Coronal and walk-rank update for adding a universal vertex.**

Let $U$ be the cone over $G$, and write $\Gamma_G=h/m$ in lowest terms with $m$ monic. Then
$\Gamma_U=((x+2)h+m)/(xm-h)$. If $m(-1)+h(-1)\ne0$, these are the reduced numerator and
monic denominator, and the walk rank increases by exactly one. The new denominator at zero
is $-h(0)$ and the new numerator at minus one is $m(-1)+h(-1)$ under the same condition.

Source: C. Zhu and Q. Yue, *A Characterization of Walk-Matrix Equivalence at Corank Two via
Reciprocal WQH Switching*, [arXiv:2609.36895v2](https://arxiv.org/pdf/2609.36895v2#page=10),
Proposition 5.2(1), pp. 10–11. This is the universal-vertex operation $U(G)$, not the
separate two-vertex operation in part (2). -/
public theorem cone_update {ι : Type*} [Fintype ι] (G : SimpleGraph ι)
    (h m : ℝ[X]) (hm : m.Monic) (hc : IsCoprime h m)
    (he : graphCoronal G = algebraMap ℝ[X] (RatFunc ℝ) h / algebraMap ℝ[X] (RatFunc ℝ) m) :
    let U := adjoinApex G
    let N := (X + 2) * h + m
    let D := X * m - h
    graphCoronal U = algebraMap ℝ[X] (RatFunc ℝ) N / algebraMap ℝ[X] (RatFunc ℝ) D ∧
      (m.eval (-1) + h.eval (-1) ≠ 0 →
        (graphCoronal U).num = N ∧ (graphCoronal U).denom = D ∧
        (walkMatrix U).rank = (walkMatrix G).rank + 1 ∧
        (graphCoronal U).denom.eval 0 = -h.eval 0 ∧
        (graphCoronal U).num.eval (-1) = m.eval (-1) + h.eval (-1)) := by
  classical
  let A := G.adjMatrix ℝ
  obtain ⟨hr, hle⟩ := reduced_rank A G.isSymm_adjMatrix h m hm hc he
  obtain ⟨hd, hdeg⟩ := coneDen_monic_natDegree hm hle
  have hrat : graphCoronal (adjoinApex G) = emb ((X + 2) * h + m) / emb (X * m - h) := by
    rw [cor_cone]
    exact border_fraction A h m hm hd he
  refine ⟨hrat, fun htest ↦ ?_⟩
  have hc' := isCoprime_coneNum_coneDen hc htest
  let z := graphCoronal (adjoinApex G)
  have hnum := reduced_unique z.monic_denom hd z.isCoprime_num_denom hc'
    (z.num_div_denom.trans hrat)
  refine ⟨hnum.1, hnum.2, ?_, ?_, ?_⟩
  · rw [rank_of_reduced_coronal (adjoinApex G) _ _ hd hc' hrat, hdeg]
    exact congrArg (· + 1) hr.symm
  · exact (congrArg (Polynomial.eval 0) hnum.2).trans (coneDen_eval_zero h m)
  · exact (congrArg (Polynomial.eval (-1)) hnum.1).trans (coneNum_eval_neg_one h m)

end SimpleGraph.ConeWalk
