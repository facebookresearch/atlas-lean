/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Compactness
import MathlibExt.NumberTheory.ReverseMinkowski.GaussianWeight
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# The extremal stable lattice

This file proves the extremal step of the proof of the reverse Minkowski theorem: for `s > 0`
some full-rank stable lattice `L*` minimizes the Gaussian mass `γ_s(V(L))` of the Voronoi cell
over all full-rank stable lattices, and either `L*` is a local minimum of `A ↦ γ_s(V(A L*))` over
the linear maps `A` of determinant `1` near the identity, or `L*` has a primitive sublattice of
intermediate rank and determinant `1`.

* `le_det_gram_comp`, `det_gram_comp_of_card_eq`: Gram determinants under a linear map.
* `gaussMass_voronoiCell_lowerSemicontinuousAt`: `B ↦ γ_s(V(ℤ B))` is lower semicontinuous at
  every linearly independent family `B` of `finrank ℝ E` vectors.
* `exists_mem_stableBases`: the `ℤ`-span of an orthonormal basis is stable.
* `exists_isStable_gaussMass_voronoiCell_min`: the extremal dichotomy.

## References

* O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199
  (2024); arXiv:1611.05979v6, Section 2.4, Proposition 2.5 (not read; unverified).
* O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199
  (2024); arXiv:1611.05979v6, Section 4.2, proof of Proposition 4.14 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false


open Module Real Submodule Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ENNReal

section Gram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Gram determinants under a map that does not shrink much.** Let $E$ be a real inner product
space, $A : E \to E$ a linear map and $c \ge 0$ with $c\|x\| \le \|Ax\|$ for every $x \in E$. For
every family $v_1, \dots, v_j$ of vectors of $E$, $c^{2j} \det G(v) \le \det G(Av)$, where
$G(v) = (\langle v_i, v_k \rangle)_{i,k}$ is the Gram matrix and $Av = (Av_1, \dots, Av_j)$. -/
theorem le_det_gram_comp {j : ℕ} (A : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ x, c * ‖x‖ ≤ ‖A x‖) (v : Fin j → E) :
    c ^ (2 * j) * (Matrix.gram ℝ v).det ≤ (Matrix.gram ℝ (A ∘ v)).det := by
  classical
  by_cases hv : LinearIndependent ℝ v
  swap
  · have h0 : (Matrix.gram ℝ v).det = 0 := by
      by_contra h
      exact hv (Matrix.det_gram_ne_zero_iff_linearIndependent.1 h)
    rw [h0, mul_zero]
    exact Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)
  set u := gramSchmidtNormed ℝ v with hu
  have hon : Orthonormal ℝ u := gramSchmidtNormed_orthonormal hv
  have hmem : ∀ i, v i ∈ span ℝ (Set.range u) := by
    intro i
    rw [hu, span_gramSchmidtNormed_range, span_gramSchmidt]
    exact subset_span (Set.mem_range_self i)
  have hexp : ∀ x ∈ span ℝ (Set.range u), x = ∑ k, ⟪u k, x⟫ • u k := by
    intro x hx
    obtain ⟨c', rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 hx
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hon.inner_right_fintype]
  set R : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun k i ↦ ⟪u k, v i⟫ with hR
  have hv' : v = fun i ↦ ∑ k, R k i • u k := by
    funext i
    conv_lhs => rw [hexp _ (hmem i)]
    simp only [hR, Matrix.of_apply]
  have hAv : A ∘ v = fun i ↦ ∑ k, R k i • A (u k) := by
    funext i
    simp only [Function.comp_apply]
    conv_lhs => rw [hexp _ (hmem i)]
    simp only [map_sum, map_smul, hR, Matrix.of_apply]
  have hgu : Matrix.gram ℝ u = 1 := Matrix.gram_eq_one_iff_orthonormal.2 hon
  have h1 : (Matrix.gram ℝ v).det = R.det ^ 2 := by
    rw [gram_eq_transpose_mul_mul u R v fun i ↦ congrFun hv' i, hgu, Matrix.mul_one, Matrix.det_mul,
      Matrix.det_transpose]
    ring
  have h2 : (Matrix.gram ℝ (A ∘ v)).det =
      R.det ^ 2 * (Matrix.gram ℝ (fun k ↦ A (u k))).det := by
    rw [gram_eq_transpose_mul_mul (fun k ↦ A (u k)) R (A ∘ v) fun i ↦ congrFun hAv i,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [h1, h2]
  have hG := Matrix.isHermitian_gram ℝ (fun k ↦ A (u k))
  have heig : ∀ k, c ^ 2 ≤ hG.eigenvalues k := by
    intro k
    rw [hG.eigenvalues_eq k, Matrix.star_dotProduct_gram_mulVec]
    set x : Fin j → ℝ := ⇑(hG.eigenvectorBasis k) with hx
    have hx1 : ∑ i, x i * x i = 1 := by
      have h := hG.eigenvectorBasis.orthonormal.1 k
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
      simpa [hx, Real.norm_eq_abs, sq_abs, sq] using h
    have hw : ∑ i, x i • A (u i) = A (∑ i, x i • u i) := by simp [map_sum, map_smul]
    have hn : ‖∑ i, x i • u i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [real_inner_smul_left, hon.inner_right_fintype]
      exact hx1
    have hAx := hA (∑ i, x i • u i)
    rw [hw, RCLike.re_to_real, real_inner_self_eq_norm_sq]
    have h0 : 0 ≤ c * ‖∑ i, x i • u i‖ := mul_nonneg hc (norm_nonneg _)
    have h3 := pow_le_pow_left₀ h0 hAx 2
    rw [mul_pow, hn, mul_one] at h3
    exact h3
  rw [hG.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  have hprod : c ^ (2 * j) ≤ ∏ k, hG.eigenvalues k := by
    calc c ^ (2 * j) = ∏ _k : Fin j, c ^ 2 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ ≤ ∏ k, hG.eigenvalues k :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ heig k
  calc c ^ (2 * j) * R.det ^ 2 = R.det ^ 2 * c ^ (2 * j) := by ring
    _ ≤ R.det ^ 2 * ∏ k, hG.eigenvalues k := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)

/-- **Gram determinants of a basis under a linear map.** Let $E$ be a real inner product space of
finite dimension $n$, $A : E \to E$ a linear map and $(v_i)_{i \in I}$ a family of vectors of $E$
indexed by a finite set with $n$ elements. Then $\det G(Av) = (\det A)^2 \det G(v)$, where
$G(v) = (\langle v_i, v_k \rangle)_{i,k}$ is the Gram matrix and $Av = (Av_i)_{i \in I}$. -/
theorem det_gram_comp_of_card_eq [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : E →ₗ[ℝ] E) (v : ι → E) (hcard : Fintype.card ι = finrank ℝ E) :
    (Matrix.gram ℝ (A ∘ v)).det = (LinearMap.det A) ^ 2 * (Matrix.gram ℝ v).det := by
  let o : OrthonormalBasis ι ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (Fintype.equivFinOfCardEq hcard).symm
  have hM : ∀ w : ι → E, Matrix.gram ℝ w =
      (o.toBasis.toMatrix w).transpose * o.toBasis.toMatrix w := by
    intro w
    have hMo : (Matrix.of fun i j ↦ (o.repr (w j)).ofLp i) = o.toBasis.toMatrix w := by
      ext i j
      simp [Basis.toMatrix_apply]
    rw [Matrix.gram_eq_conjTranspose_mul o, Matrix.conjTranspose_eq_transpose_of_trivial, hMo]
  have hT : o.toBasis.toMatrix (A ∘ v) =
      LinearMap.toMatrix o.toBasis o.toBasis A * o.toBasis.toMatrix v := by
    ext i j
    have h := congrFun (LinearMap.toMatrix_mulVec_repr (v₁ := o.toBasis) (v₂ := o.toBasis) A
      (v j)) i
    rw [Basis.toMatrix_apply, Function.comp_apply, ← h, Matrix.mul_apply, Matrix.mulVec,
      dotProduct]
    simp [Basis.toMatrix_apply]
  simp only [hM, hT, Matrix.transpose_mul, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix]
  ring

end Gram

section Voronoi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Interior points of a Voronoi cell under small changes of the lattice.** Let $E$ be
a real inner product space and $n$ its dimension ($n = 0$ when $E$ is infinite-dimensional). For a
family $b = (b_1, \dots, b_n)$ of vectors of $E$, write
$\Lambda(b) = \mathbb{Z}b_1 + \dots + \mathbb{Z}b_n$ for the subgroup it generates. Let $b \in E^n$
be linearly independent over $\mathbb{R}$ and $x \in E$ with $\langle x, y \rangle < \|y\|^2/2$ for
every nonzero $y \in \Lambda(b)$. Then every $b'$ in some neighborhood of $b$ in $E^n$ has $x$ in
the Voronoi cell $V(\Lambda(b')) = \{z \in E : \langle z, y \rangle \le \|y\|^2/2 \text{ for all } y
\in \Lambda(b')\}$. -/
theorem eventually_mem_voronoiCell {B : Fin (finrank ℝ E) → E} (hB : LinearIndependent ℝ B)
    {x : E} (hx : ∀ y ∈ span ℤ (Set.range B), y ≠ 0 → ⟪x, y⟫ < ‖y‖ ^ 2 / 2) :
    ∀ᶠ B' in 𝓝 B, x ∈ voronoiCell (span ℤ (Set.range B')) := by
  classical
  let T : (Fin (finrank ℝ E) → ℝ) →ₗ[ℝ] E :=
    ∑ i, (LinearMap.proj i : (Fin (finrank ℝ E) → ℝ) →ₗ[ℝ] ℝ).smulRight (B i)
  have hT : ∀ c, T c = ∑ i, c i • B i := fun c ↦ by simp [T]
  have hTinj : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [hT] at hc
    funext i
    exact Fintype.linearIndependent_iff.1 hB c hc i
  obtain ⟨K, hK0, hK⟩ := T.exists_antilipschitzWith hTinj
  have hbound : ∀ c : Fin (finrank ℝ E) → ℝ, ‖c‖ ≤ K * ‖∑ i, c i • B i‖ := fun c ↦ by
    rw [← hT]
    exact ZeroHomClass.bound_of_antilipschitz T hK c
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK0
  set κ : ℝ := 1 / (K : ℝ) with hκ
  have hκpos : 0 < κ := by positivity
  have hpert : ∀ᶠ B' in 𝓝 B, ∑ i, ‖B' i - B i‖ < κ / 2 := by
    have hcont : Continuous fun B' : Fin (finrank ℝ E) → E ↦ ∑ i, ‖B' i - B i‖ := by fun_prop
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simp; linarith)
  have hlow : ∀ B' : Fin (finrank ℝ E) → E, ∑ i, ‖B' i - B i‖ < κ / 2 →
      ∀ c : Fin (finrank ℝ E) → ℝ, κ / 2 * ‖c‖ ≤ ‖∑ i, c i • B' i‖ := by
    intro B' hB' c
    have h1 : κ * ‖c‖ ≤ ‖∑ i, c i • B i‖ := by
      rw [hκ, one_div, inv_mul_le_iff₀ hKpos]
      exact hbound c
    have h2 : ‖∑ i, c i • (B' i - B i)‖ ≤ ‖c‖ * ∑ i, ‖B' i - B i‖ := by
      calc _ ≤ ∑ i, ‖c i • (B' i - B i)‖ := norm_sum_le _ _
        _ ≤ ∑ i, ‖c‖ * ‖B' i - B i‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (norm_le_pi_norm c i) (norm_nonneg _)
        _ = _ := by rw [Finset.mul_sum]
    have h3 : ∑ i, c i • B i = ∑ i, c i • B' i - ∑ i, c i • (B' i - B i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_sub]; abel
    have h4 : ‖∑ i, c i • B i‖ ≤ ‖∑ i, c i • B' i‖ + ‖∑ i, c i • (B' i - B i)‖ := by
      rw [h3]
      exact norm_sub_le _ _
    have h5 : ‖c‖ * ∑ i, ‖B' i - B i‖ ≤ ‖c‖ * (κ / 2) :=
      mul_le_mul_of_nonneg_left hB'.le (norm_nonneg _)
    nlinarith
  set R₀ : ℝ := 2 * (2 * ‖x‖ + 1) / κ with hR₀
  set N : ℕ := ⌈R₀⌉₊ with hN
  set Zs : Set (Fin (finrank ℝ E) → ℤ) := Set.pi Set.univ fun _ ↦ Set.Icc (-(N : ℤ)) N with hZs
  have hZfin : Zs.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  have hev : ∀ z ∈ Zs, ∀ᶠ B' in 𝓝 B,
      z ≠ 0 → ⟪x, ∑ i, z i • B' i⟫ < ‖∑ i, z i • B' i‖ ^ 2 / 2 := by
    intro z _
    by_cases hz : z = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hz h
    · have hcont1 : Continuous fun B' : Fin (finrank ℝ E) → E ↦ ⟪x, ∑ i, z i • B' i⟫ := by
        fun_prop
      have hcont2 : Continuous fun B' : Fin (finrank ℝ E) → E ↦ ‖∑ i, z i • B' i‖ ^ 2 / 2 := by
        fun_prop
      have hy : ∑ i, z i • B i ∈ span ℤ (Set.range B) :=
        sum_mem fun i _ ↦ zsmul_mem (subset_span (Set.mem_range_self i)) _
      have hy0 : ∑ i, z i • B i ≠ 0 := by
        intro h0
        apply hz
        funext i
        exact Fintype.linearIndependent_iff.1 (hB.restrict_scalars' ℤ) z h0 i
      exact (hcont1.continuousAt.eventually_lt hcont2.continuousAt (hx _ hy hy0)).mono
        fun _ h _ ↦ h
  have hevall := (eventually_all_finite hZfin).2 hev
  filter_upwards [hpert, hevall] with B' hB' hB'all
  intro y hy
  obtain ⟨z, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hy
  by_cases hz0 : z = 0
  · simp [hz0]
  by_cases hzZ : z ∈ Zs
  · exact (hB'all z hzZ hz0).le
  have hlarge : R₀ < ‖(fun i ↦ (z i : ℝ))‖ := by
    simp only [hZs, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, not_forall] at hzZ
    obtain ⟨i, hi⟩ := hzZ
    have hi' : (N : ℤ) < |z i| := by
      rw [not_and_or, not_le, not_le] at hi
      rcases hi with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    calc R₀ ≤ N := Nat.le_ceil R₀
      _ < |(z i : ℝ)| := by exact_mod_cast hi'
      _ = ‖(fun i ↦ (z i : ℝ)) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(fun i ↦ (z i : ℝ))‖ := norm_le_pi_norm (fun i ↦ (z i : ℝ)) i
  have hsumeq : ∑ i, (z i : ℝ) • B' i = ∑ i, z i • B' i := by
    simp [Int.cast_smul_eq_zsmul]
  have hnorm := hlow B' hB' (fun i ↦ (z i : ℝ))
  rw [hsumeq] at hnorm
  have h1 : κ / 2 * R₀ < κ / 2 * ‖(fun i ↦ (z i : ℝ))‖ :=
    mul_lt_mul_of_pos_left hlarge (by positivity)
  have h2 : κ / 2 * R₀ = 2 * ‖x‖ + 1 := by
    rw [hR₀]
    field_simp
  have hxy : ‖x‖ ≤ ‖∑ i, z i • B' i‖ / 2 := by linarith
  calc ⟪x, ∑ i, z i • B' i⟫ ≤ ‖x‖ * ‖∑ i, z i • B' i‖ := real_inner_le_norm _ _
    _ ≤ ‖∑ i, z i • B' i‖ / 2 * ‖∑ i, z i • B' i‖ :=
        mul_le_mul_of_nonneg_right hxy (norm_nonneg _)
    _ = ‖∑ i, z i • B' i‖ ^ 2 / 2 := by ring

variable [MeasurableSpace E] [BorelSpace E]

/-- **Strictness almost everywhere of the defining inequalities of a Voronoi cell.** Let $E$ be a
real inner product space of finite dimension $n$, with the Lebesgue measure that its inner product
defines. For a family $b = (b_1, \dots, b_n)$ of vectors of $E$, write $\Lambda(b) = \mathbb{Z}b_1 +
\dots + \mathbb{Z}b_n$ for the subgroup it generates. For every $b \in E^n$ and almost every $x \in
E$: if $x$ lies in the Voronoi cell $V(\Lambda(b)) = \{z \in E : \langle z, y \rangle \le \|y\|^2/2
\text{ for all } y \in \Lambda(b)\}$, then $\langle x, y \rangle < \|y\|^2/2$ for every nonzero $y
\in \Lambda(b)$. -/
theorem ae_mem_strict_of_mem_voronoiCell (B : Fin (finrank ℝ E) → E) :
    ∀ᵐ x, x ∈ voronoiCell (span ℤ (Set.range B)) →
      ∀ y ∈ span ℤ (Set.range B), y ≠ 0 → ⟪x, y⟫ < ‖y‖ ^ 2 / 2 := by
  classical
  have hcount : (span ℤ (Set.range B) : Set E).Countable := by
    have : (span ℤ (Set.range B) : Set E) ⊆
        Set.range fun z : Fin (finrank ℝ E) → ℤ ↦ ∑ i, z i • B i := by
      intro y hy
      obtain ⟨z, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hy
      exact ⟨z, rfl⟩
    exact (Set.countable_range _).mono this
  have hN : volume (⋃ y ∈ (span ℤ (Set.range B) : Set E) \ {0},
      {x : E | ⟪x, y⟫ = ‖y‖ ^ 2 / 2}) = 0 := by
    refine (measure_biUnion_null_iff (hcount.mono Set.sdiff_subset)).2 fun y hy ↦ ?_
    have hy0 : y ≠ 0 := hy.2
    let P : AffineSubspace ℝ E :=
      AffineSubspace.mk' ((1 / 2 : ℝ) • y) (LinearMap.ker (innerₛₗ ℝ y))
    have hmemP : ∀ x, x ∈ P ↔ ⟪y, x - (1 / 2 : ℝ) • y⟫ = 0 := fun x ↦ by
      simp [P, AffineSubspace.mem_mk', vsub_eq_sub]
    have hne : P ≠ ⊤ := by
      intro hP
      have h0 : (0 : E) ∈ P := by rw [hP]; exact AffineSubspace.mem_top _ _ _
      rw [hmemP, zero_sub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
        neg_eq_zero, mul_eq_zero] at h0
      rcases h0 with h | h
      · norm_num at h
      · exact hy0 (by simpa using h)
    refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_affineSubspace volume P hne)
    simp only [Set.mem_ofPred_eq] at hx
    rw [SetLike.mem_coe, hmemP, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm, hx]
    ring
  refine (measure_eq_zero_iff_ae_notMem.1 hN).mono fun x hx hxV y hy hy0 ↦ ?_
  rcases (hxV y hy).lt_or_eq with h | h
  · exact h
  · exact absurd (Set.mem_biUnion
      (show y ∈ (span ℤ (Set.range B) : Set E) \ {0} from ⟨hy, hy0⟩) h) hx

/-- **Lower semicontinuity of the Gaussian measure of the Voronoi cell.** Let $E$ be a real inner
product space of finite dimension $n$ and $s > 0$. For a family $b = (b_1, \dots, b_n)$ of vectors
of $E$, write $\Lambda(b) = \mathbb{Z}b_1 + \dots + \mathbb{Z}b_n$ for the subgroup it generates. At
every $b \in E^n$ that is linearly independent over $\mathbb{R}$, the function
$b' \mapsto \gamma_s(V(\Lambda(b')))$ on $E^n$ is lower semicontinuous, where $V(\Lambda) = \{x \in
E : \langle x, y \rangle \le \|y\|^2/2 \text{ for all } y \in \Lambda\}$ is the Voronoi cell.

The Gaussian measure of a set $S \subseteq E$ with parameter $s > 0$ is
$\gamma_s(S) = s^{-n} \int_S e^{-\pi \|x\|^2/s^2}\,dx$, for the Lebesgue measure that the inner
product of $E$ defines and $n = \dim E$. -/
theorem gaussMass_voronoiCell_lowerSemicontinuousAt {s : ℝ} (hs : 0 < s)
    {B : Fin (finrank ℝ E) → E} (hB : LinearIndependent ℝ B) :
    LowerSemicontinuousAt
      (fun B' : Fin (finrank ℝ E) → E ↦ gaussMass s (voronoiCell (span ℤ (Set.range B')))) B := by
  classical
  set g : E → ℝ := fun x ↦ (s ^ finrank ℝ E)⁻¹ * gaussWeight s x with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (inv_nonneg.2 (pow_nonneg hs.le _)) (Real.exp_pos _).le
  have hgint : Integrable g := (integrable_gaussWeight hs).const_mul _
  have hgm : Measurable g := by
    simp only [hg, gaussWeight]
    fun_prop
  let Λf : (Fin (finrank ℝ E) → E) → ℝ≥0∞ := fun B' ↦
    ∫⁻ x in voronoiCell (span ℤ (Set.range B')), ENNReal.ofReal (g x)
  have hfin : ∀ B', Λf B' ≠ ⊤ := fun B' ↦
    ((setLIntegral_le_lintegral _ _).trans_lt hgint.lintegral_lt_top).ne
  have hfeq : ∀ B', gaussMass s (voronoiCell (span ℤ (Set.range B'))) = (Λf B').toReal := by
    intro B'
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0)
      hgm.aestronglyMeasurable
  let F : (Fin (finrank ℝ E) → E) → E → ℝ≥0∞ := fun B' ↦
    (voronoiCell (span ℤ (Set.range B'))).indicator fun x ↦ ENNReal.ofReal (g x)
  have hΛF : ∀ B', Λf B' = ∫⁻ x, F B' x := fun B' ↦
    (lintegral_indicator (isClosed_voronoiCell _).measurableSet _).symm
  have hmeas : ∀ B', AEMeasurable (F B') := fun B' ↦
    ((ENNReal.measurable_ofReal.comp hgm).indicator
      (isClosed_voronoiCell _).measurableSet).aemeasurable
  have hpt : ∀ᵐ x, F B x ≤ liminf (fun B' ↦ F B' x) (𝓝 B) := by
    filter_upwards [ae_mem_strict_of_mem_voronoiCell B] with x hx
    by_cases hxV : x ∈ voronoiCell (span ℤ (Set.range B))
    · have hev : ∀ᶠ B' in 𝓝 B, F B' x = ENNReal.ofReal (g x) :=
        (eventually_mem_voronoiCell hB (hx hxV)).mono fun B' h ↦ by
          simp [F, Set.indicator_of_mem h]
      rw [liminf_congr hev, liminf_const]
      simp [F, Set.indicator_of_mem hxV]
    · simp [F, Set.indicator_of_notMem hxV]
  have hFatou : Λf B ≤ liminf Λf (𝓝 B) := by
    calc Λf B = ∫⁻ x, F B x := hΛF B
      _ ≤ ∫⁻ x, liminf (fun B' ↦ F B' x) (𝓝 B) := lintegral_mono_ae hpt
      _ ≤ liminf (fun B' ↦ ∫⁻ x, F B' x) (𝓝 B) := lintegral_liminf_le' hmeas
      _ = liminf Λf (𝓝 B) := by simp only [← hΛF]
  intro y hy
  have hy' : y < (Λf B).toReal := by rw [← hfeq]; exact hy
  by_cases hy0 : y < 0
  · refine Eventually.of_forall fun B' ↦ hy0.trans_le ?_
    change 0 ≤ gaussMass s (voronoiCell (span ℤ (Set.range B')))
    rw [hfeq]
    exact ENNReal.toReal_nonneg
  push Not at hy0
  have h1 : ENNReal.ofReal y < Λf B := (ENNReal.ofReal_lt_iff_lt_toReal hy0 (hfin B)).2 hy'
  have h2 := eventually_lt_of_lt_liminf (h1.trans_le hFatou)
  exact h2.mono fun B' h ↦ by
    change y < gaussMass s (voronoiCell (span ℤ (Set.range B')))
    rw [hfeq]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hy0 (hfin B')).1 h

end Voronoi

section Nonempty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Existence of short bases of stable lattices.** Let $E$ be a real inner product space of finite
dimension $n \ge 1$. Then the set $\mathcal{B}(E)$ of families $b = (b_1, \dots, b_n) \in E^n$ that
are linearly independent over $\mathbb{R}$, satisfy $\|b_i\| \le C_n$ for every $i$, where
$C_n = n\,(\sqrt{n}^{\,n} + 1)$, and generate a stable subgroup
$\mathbb{Z}b_1 + \dots + \mathbb{Z}b_n$ is nonempty.

A $\mathbb{Z}$-submodule $L$ is stable when $\det(L) = 1$ and $\det(L') \ge 1$ for every subgroup
$L' \subseteq L$. The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis
$b_1, \dots, b_k$ is $\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has
determinant $1$), and a $\mathbb{Z}$-submodule that is not discrete is given determinant $0$. -/
theorem exists_mem_stableBases (hn : 1 ≤ finrank ℝ E) : (stableBases E).Nonempty := by
  classical
  set o := stdOrthonormalBasis ℝ E
  have hli : LinearIndependent ℝ ⇑o := o.orthonormal.linearIndependent
  have := discreteTopology_span_of_linearIndependent hli
  refine ⟨⇑o, fun i ↦ ?_, hli, ?_, fun M hM ↦ ?_⟩
  · rw [o.orthonormal.1 i]
    have h1 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    unfold stableBasisBound
    have h2 : (1 : ℝ) ≤ √(finrank ℝ E : ℝ) ^ finrank ℝ E + 1 := by
      have := pow_nonneg (Real.sqrt_nonneg (finrank ℝ E : ℝ)) (finrank ℝ E)
      linarith
    nlinarith
  · rw [latticeDet_span_of_linearIndependent (hli.restrict_scalars' ℤ),
      Matrix.gram_eq_one_iff_orthonormal.2 o.orthonormal, Matrix.det_one, Real.sqrt_one]
  · have := discreteTopology_of_le hM
    let m := finBasis ℤ M
    have hm : ∀ l, ∃ z : Fin (finrank ℝ E) → ℤ, ∑ i, z i • o i = (m l : E) :=
      fun l ↦ (mem_span_range_iff_exists_fun ℤ).1 (hM (m l).2)
    choose Z hZ using hm
    set G : Matrix (Fin (finrank ℤ M)) (Fin (finrank ℤ M)) ℤ :=
      Matrix.of fun l l' ↦ ∑ i, Z l i * Z l' i with hG
    have hgram : Matrix.gram ℝ (fun l ↦ (m l : E)) = G.map (Int.cast : ℤ → ℝ) := by
      ext l l'
      rw [Matrix.gram, Matrix.of_apply, ← hZ l, ← hZ l']
      simp only [← Int.cast_smul_eq_zsmul ℝ, sum_inner, real_inner_smul_left,
        o.orthonormal.inner_right_fintype, hG, Matrix.map_apply, Matrix.of_apply]
      push_cast
      rfl
    have hpos : 0 < (Matrix.gram ℝ (fun l ↦ (m l : E))).det :=
      (Matrix.posDef_gram_of_linearIndependent (linearIndependent_real_of_basis M m)).det_pos
    rw [hgram, ← Int.cast_det] at hpos
    have hG1 : (1 : ℝ) ≤ (G.det : ℝ) := by
      have : (0 : ℤ) < G.det := by exact_mod_cast hpos
      exact_mod_cast this
    rw [latticeDet_eq_sqrt_det_gram, hgram, ← Int.cast_det]
    exact Real.one_le_sqrt.2 hG1

end Nonempty

/-- **An extremal stable lattice.** Let $E$ be a real inner product space of finite dimension
$n \ge 1$ and $s > 0$. There is a full-rank lattice $L^* \subseteq E$ (a discrete
$\mathbb{Z}$-submodule whose real span is $E$) that is stable and has the following two properties.

1. $\gamma_s(V(L^*)) \le \gamma_s(V(L))$ for every stable full-rank lattice $L \subseteq E$, where
   $V(L) = \{x \in E : \langle x, y \rangle \le \|y\|^2/2 \text{ for all } y \in L\}$ is the Voronoi
   cell.
2. Either some neighborhood $U$ of the identity $I$ among the continuous linear maps $E \to E$, with
   the operator norm, satisfies $\gamma_s(V(L^*)) \le \gamma_s(V(AL^*))$ for every $A \in U$ with
   $\det A = 1$, where $AL^* = \{Ay : y \in L^*\}$; or $L^*$ has a primitive sublattice $L'$ (that
   is, $L' \subseteq L^*$ and every point of $L^*$ in the real span of $L'$ lies in $L'$) with
   $0 < \operatorname{rank} L' < n$ and $\det(L') = 1$.

A $\mathbb{Z}$-submodule $L$ is stable when $\det(L) = 1$ and $\det(L') \ge 1$ for every subgroup
$L' \subseteq L$. The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis
$b_1, \dots, b_k$ is $\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has
determinant $1$), and a $\mathbb{Z}$-submodule that is not discrete is given determinant $0$. The
Gaussian measure of a set $S \subseteq E$ with parameter $s > 0$ is
$\gamma_s(S) = s^{-n} \int_S e^{-\pi \|x\|^2/s^2}\,dx$, for the Lebesgue measure that the inner
product of $E$ defines and $n = \dim E$. -/
theorem exists_isStable_gaussMass_voronoiCell_min {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {s : ℝ} (hs : 0 < s) (hn : 1 ≤ finrank ℝ E) :
    ∃ (Ls : Submodule ℤ E) (_ : DiscreteTopology Ls) (_ : IsZLattice ℝ Ls), IsStable Ls ∧
      (∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L], IsStable L →
        gaussMass s (voronoiCell Ls) ≤ gaussMass s (voronoiCell L)) ∧
      ((∀ᶠ A : E →L[ℝ] E in 𝓝 (ContinuousLinearMap.id ℝ E),
          LinearMap.det (A : E →ₗ[ℝ] E) = 1 →
            gaussMass s (voronoiCell Ls) ≤
              gaussMass s (voronoiCell (Ls.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)))) ∨
        ∃ L' : Submodule ℤ E, IsPrimitive Ls L' ∧ 0 < finrank ℤ L' ∧
          finrank ℤ L' < finrank ℝ E ∧ latticeDet L' = 1) := by
  classical
  have hlsc : LowerSemicontinuousOn
      (fun B : Fin (finrank ℝ E) → E ↦ gaussMass s (voronoiCell (span ℤ (Set.range B))))
      (stableBases E) := fun B hB ↦
    (gaussMass_voronoiCell_lowerSemicontinuousAt hs hB.2.1).lowerSemicontinuousWithinAt _
  obtain ⟨Bs, hBsS, hBsmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (exists_mem_stableBases hn) isCompact_stableBases hlsc
  have hBsli : LinearIndependent ℝ Bs := hBsS.2.1
  obtain ⟨Ls, hLs⟩ : ∃ Ls : Submodule ℤ E, Ls = span ℤ (Set.range Bs) := ⟨_, rfl⟩
  have hLsdisc : DiscreteTopology Ls := by
    rw [hLs]; exact discreteTopology_span_of_linearIndependent hBsli
  have hLsZ : IsZLattice ℝ Ls := ⟨by rw [hLs]; exact span_span_of_linearIndependent hBsli⟩
  have hLsst : IsStable Ls := by rw [hLs]; exact hBsS.2.2
  have hLsdet : latticeDet Ls = √(Matrix.gram ℝ Bs).det := by
    subst hLs
    exact latticeDet_span_of_linearIndependent (hBsli.restrict_scalars' ℤ)
  have hglob : ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L], IsStable L →
      gaussMass s (voronoiCell Ls) ≤ gaussMass s (voronoiCell L) := by
    intro L _ _ hL
    obtain ⟨b, hb⟩ := exists_basis_norm_le_of_isStable L hL
    have hcoe : (fun i ↦ (b i : E)) = ⇑(b.ofZLatticeBasis ℝ L) := by
      funext i
      simp [Basis.ofZLatticeBasis_apply]
    have hspanL : span ℤ (Set.range fun i ↦ (b i : E)) = L := by
      rw [hcoe, Basis.ofZLatticeBasis_span]
    have hbS : (fun i ↦ (b i : E)) ∈ stableBases E := by
      refine ⟨hb, ?_, ?_⟩
      · rw [hcoe]; exact (b.ofZLatticeBasis ℝ L).linearIndependent
      · rw [hspanL]; exact hL
    have := isMinOn_iff.1 hBsmin _ hbS
    simp only [hspanL] at this
    rw [hLs]
    exact this
  refine ⟨Ls, hLsdisc, hLsZ, hLsst, hglob, ?_⟩
  by_cases hb : ∃ L' : Submodule ℤ E, IsPrimitive Ls L' ∧ 0 < finrank ℤ L' ∧
      finrank ℤ L' < finrank ℝ E ∧ latticeDet L' = 1
  · exact Or.inr hb
  left
  push Not at hb
  have hgt : ∀ M ≤ Ls, 0 < finrank ℤ M → finrank ℤ M < finrank ℝ E → 1 < latticeDet M := by
    intro M hM h0 hlt
    obtain ⟨S, hSp, hSrank, hSdet⟩ : ∃ S, IsPrimitive Ls S ∧ finrank ℤ S = finrank ℤ M ∧
        latticeDet S ≤ latticeDet M :=
      ⟨_, isPrimitive_saturation hM, finrank_saturation hM, latticeDet_saturation_le hM⟩
    have hS1 := hLsst.2 S hSp.1
    by_contra hle
    push Not at hle
    exact hb S hSp (hSrank ▸ h0) (hSrank ▸ hlt) (le_antisymm (hSdet.trans hle) hS1)
  obtain ⟨η, hη1, hη⟩ : ∃ η : ℝ, 1 < η ∧ ∀ M ≤ Ls, 0 < finrank ℤ M →
      finrank ℤ M < finrank ℝ E → η ≤ latticeDet M := by
    have hTf := finite_latticeDet_le Ls 2
    set T₁ := hTf.toFinset.filter (fun d ↦ 1 < d) with hT₁def
    by_cases hT₁ : T₁.Nonempty
    · refine ⟨min (T₁.min' hT₁) 2,
        lt_min (Finset.mem_filter.1 (T₁.min'_mem hT₁)).2 one_lt_two, fun M hM h0 hlt ↦ ?_⟩
      by_cases h2 : latticeDet M ≤ 2
      · exact (min_le_left _ _).trans (T₁.min'_le _ (Finset.mem_filter.2
          ⟨hTf.mem_toFinset.2 ⟨M, ⟨hM, h2⟩, rfl⟩, hgt M hM h0 hlt⟩))
      · exact (min_le_right _ _).trans (le_of_lt (not_le.1 h2))
    · refine ⟨2, one_lt_two, fun M hM h0 hlt ↦ ?_⟩
      by_contra h2
      push Not at h2
      exact hT₁ ⟨_, Finset.mem_filter.2
        ⟨hTf.mem_toFinset.2 ⟨M, ⟨hM, h2.le⟩, rfl⟩, hgt M hM h0 hlt⟩⟩
  have hnpos : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hηinv : 0 < η⁻¹ := by positivity
  have hηinv1 : η⁻¹ < 1 := inv_lt_one_of_one_lt₀ hη1
  set δ : ℝ := (1 - η⁻¹) / finrank ℝ E with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) hnpos
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one hnpos]
    linarith
  set c : ℝ := 1 - δ with hc
  have hc0 : 0 < c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hcn : η⁻¹ ≤ c ^ finrank ℝ E := by
    have h := one_add_mul_le_pow (a := -δ) (by linarith) (finrank ℝ E)
    have heq : 1 + (finrank ℝ E : ℝ) * -δ = η⁻¹ := by
      rw [hδ]
      field_simp
      ring
    rw [heq] at h
    simpa [hc, sub_eq_add_neg] using h
  filter_upwards [Metric.ball_mem_nhds (ContinuousLinearMap.id ℝ E) hδ0] with A hA hdet
  rw [Metric.mem_ball, dist_eq_norm] at hA
  set A' : E →ₗ[ℝ] E := (A : E →ₗ[ℝ] E) with hA'
  have hAlow : ∀ x, c * ‖x‖ ≤ ‖A' x‖ := by
    intro x
    have h1 : ‖(A - ContinuousLinearMap.id ℝ E) x‖ ≤ ‖A - ContinuousLinearMap.id ℝ E‖ * ‖x‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h2 : (A - ContinuousLinearMap.id ℝ E) x = A' x - x := by simp [hA']
    rw [h2] at h1
    have h3 : ‖x‖ ≤ ‖A' x‖ + ‖A' x - x‖ := by
      have := norm_sub_le (A' x) (A' x - x)
      rwa [sub_sub_cancel] at this
    have h5 : ‖A - ContinuousLinearMap.id ℝ E‖ * ‖x‖ ≤ δ * ‖x‖ :=
      mul_le_mul_of_nonneg_right hA.le (norm_nonneg _)
    rw [hc]
    nlinarith
  have hAinj : Function.Injective A' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h := hAlow x
    rw [hx, norm_zero] at h
    have : ‖x‖ = 0 := le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg x)
    exact norm_eq_zero.1 this
  obtain ⟨L, hL⟩ : ∃ L : Submodule ℤ E, L = Ls.map (A'.restrictScalars ℤ) := ⟨_, rfl⟩
  have hABli : LinearIndependent ℝ (A' ∘ Bs) := hBsli.map' A' (LinearMap.ker_eq_bot.2 hAinj)
  have hLspan : L = span ℤ (Set.range (A' ∘ Bs)) := by
    rw [hL, hLs, Submodule.map_span, ← Set.range_comp]
    rfl
  have hLdisc : DiscreteTopology L := by
    rw [hLspan]; exact discreteTopology_span_of_linearIndependent hABli
  have hLZ : IsZLattice ℝ L := ⟨by rw [hLspan]; exact span_span_of_linearIndependent hABli⟩
  have hLst : IsStable L := by
    refine ⟨?_, fun N hN ↦ ?_⟩
    · have hdet' : latticeDet L = √(Matrix.gram ℝ (A' ∘ Bs)).det := by
        subst hLspan
        exact latticeDet_span_of_linearIndependent (hABli.restrict_scalars' ℤ)
      rw [hdet', det_gram_comp_of_card_eq A' Bs (by simp), hdet, one_pow, one_mul, ← hLsdet]
      exact hLsst.1
    · have : DiscreteTopology N := discreteTopology_of_le hN
      let m := finBasis ℤ N
      have hw : ∀ l, ∃ w ∈ Ls, A' w = (m l : E) := by
        intro l
        have hml : (m l : E) ∈ L := hN (m l).2
        rw [hL] at hml
        obtain ⟨w, hw, hwm⟩ := Submodule.mem_map.1 hml
        exact ⟨w, hw, hwm⟩
      choose w hwLs hwm using hw
      have hAw : A' ∘ w = fun l ↦ (m l : E) := funext hwm
      have hmli : LinearIndependent ℤ (fun l ↦ (m l : E)) :=
        m.linearIndependent.map' N.subtype N.ker_subtype
      have hwli : LinearIndependent ℤ w := by
        rw [← hAw] at hmli
        exact LinearIndependent.of_comp (A'.restrictScalars ℤ) hmli
      have hMLs : span ℤ (Set.range w) ≤ Ls :=
        Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hwLs l)
      have : DiscreteTopology (span ℤ (Set.range w)) := discreteTopology_of_le hMLs
      have hMrank : finrank ℤ (span ℤ (Set.range w)) = finrank ℤ N := by
        rw [finrank_span_eq_card hwli, Fintype.card_fin]
      have hNdet : latticeDet N = √(Matrix.gram ℝ (A' ∘ w)).det := by
        rw [latticeDet_eq_sqrt_det_gram, hAw]
      have hMdet : latticeDet (span ℤ (Set.range w)) = √(Matrix.gram ℝ w).det :=
        latticeDet_span_of_linearIndependent hwli
      have hjn : finrank ℤ N ≤ finrank ℝ E := by
        have := Submodule.finrank_mono hN
        rwa [ZLattice.rank ℝ L] at this
      rcases Nat.eq_zero_or_pos (finrank ℤ N) with hj0 | hjpos
      · rw [latticeDet_eq_one_of_finrank_eq_zero N hj0]
      rcases hjn.lt_or_eq with hjlt | hjeq
      · have hMη := hη _ hMLs (by rw [hMrank]; exact hjpos) (by rw [hMrank]; exact hjlt)
        have hgr := le_det_gram_comp A' hc0.le hAlow w
        have hsq : c ^ finrank ℤ N * latticeDet (span ℤ (Set.range w)) ≤ latticeDet N := by
          rw [hNdet, hMdet]
          calc c ^ finrank ℤ N * √(Matrix.gram ℝ w).det =
                √(c ^ (2 * finrank ℤ N) * (Matrix.gram ℝ w).det) := by
                rw [Real.sqrt_mul (pow_nonneg hc0.le _), pow_mul',
                  Real.sqrt_sq (pow_nonneg hc0.le _)]
            _ ≤ _ := Real.sqrt_le_sqrt hgr
        have hcj : c ^ finrank ℝ E ≤ c ^ finrank ℤ N := pow_le_pow_of_le_one hc0.le hc1 hjlt.le
        have hMpos : 0 < latticeDet (span ℤ (Set.range w)) := by linarith
        calc (1 : ℝ) = η⁻¹ * η := (inv_mul_cancel₀ (by linarith)).symm
          _ ≤ c ^ finrank ℝ E * latticeDet (span ℤ (Set.range w)) :=
              mul_le_mul hcn hMη (by linarith) (pow_nonneg hc0.le _)
          _ ≤ c ^ finrank ℤ N * latticeDet (span ℤ (Set.range w)) :=
              mul_le_mul_of_nonneg_right hcj hMpos.le
          _ ≤ latticeDet N := hsq
      · have hcard : Fintype.card (Fin (finrank ℤ N)) = finrank ℝ E := by
          rw [Fintype.card_fin]; exact hjeq
        rw [hNdet, det_gram_comp_of_card_eq A' w hcard, hdet, one_pow, one_mul, ← hMdet]
        exact hLsst.2 _ hMLs
  rw [← hL]
  exact hglob L hLst


end MathlibExt.GeometryOfNumbers
