/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Convex.Covering

/-!
# Congruent central sections

`hyperplaneSectionsDetermineUpToReflection_refuted` gives a counterexample in each
dimension at least three.

Source: AIM workshop Sections of convex bodies, problem list,
https://aimath.org/pastworkshops/sectionsconvexproblems.pdf, Problem 4. UnsolvedMath record
UM-20001273 (`AIM-CONVEX_GEOMETRY-0005`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Geometry.CongruentHyperplaneSectionsAIMConvexGeometryProblem5Wanted

open scoped Pointwise

/-- Euclidean space `ℝⁿ`. -/
abbrev En (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Every central hyperplane section of `K` is the image of the corresponding section of `L` under
an orthogonal transformation of the hyperplane: for every linear hyperplane `H` there is a linear
isometry `φ` of `H` with `φ (K ∩ H) = L ∩ H`. -/
def CongruentCentralHyperplaneSections {n : ℕ} (K L : Set (En n)) : Prop :=
  ∀ H : Submodule ℝ (En n), Module.finrank ℝ H + 1 = n →
    ∃ φ : H ≃ₗᵢ[ℝ] H, φ '' {x : H | (x : En n) ∈ K} = {x : H | (x : En n) ∈ L}

/-- For some `n ≥ 3`, congruence of all central hyperplane sections determines a convex body
(`ConvexCovering.IsConvexBody` of MathlibExt: compact, convex, nonempty interior) with the origin in
its interior, in particular a star body, up to reflection in the origin (the `k = n - 1` case of the
AIM question, Sections of convex bodies, Problem 4). -/
def hyperplaneSectionsDetermineUpToReflection : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ ∀ K L : Set (En n),
    ConvexCovering.IsConvexBody K → (0 : En n) ∈ interior K →
    ConvexCovering.IsConvexBody L → (0 : En n) ∈ interior L →
    CongruentCentralHyperplaneSections K L → K = L ∨ K = -L

section Helpers

variable {n : ℕ}

private def body (i j : Fin n) : Set (En n) :=
  {x | ‖x‖ ^ 2 + max (x i) 0 * |x j| ≤ 2}

private lemma coord_bound (x y : En n) (i : Fin n) : |x i - y i| ≤ ‖x - y‖ := by
  simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i

-- The loss of convexity in the product is absorbed by the squared norm.
private lemma product_bound (x y : En n) (i j : Fin n) :
    -(‖x - y‖ ^ 2) ≤ (max (x i) 0 - max (y i) 0) * (|x j| - |y j|) := by
  apply neg_le_of_abs_le
  rw [abs_mul, sq]
  exact mul_le_mul ((abs_max_sub_max_le_abs _ _ _).trans (coord_bound x y i))
    ((abs_abs_sub_abs_le_abs_sub _ _).trans (coord_bound x y j)) (abs_nonneg _) (norm_nonneg _)

private lemma norm_mix (x y : En n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  rw [show b = 1 - a by linarith]
  ring

private lemma body_convex (i j : Fin n) : Convex ℝ (body i j) := by
  intro x hx y hy a b ha hb hab
  simp only [body, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  have h₁ : max (a * x i + b * y i) 0 ≤ a * max (x i) 0 + b * max (y i) 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) (by positivity)
  have h₂ : |a * x j + b * y j| ≤ a * |x j| + b * |y j| := by
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x j) (b * y j)
  rw [norm_mix x y ha hb hab]
  apply (add_le_add le_rfl (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))).trans
  have hp := mul_le_mul_of_nonneg_left (product_bound x y i j) (mul_nonneg ha hb)
  have hc := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  rw [show b = 1 - a by linarith] at hp hc ⊢
  linarith only [hp, hc]

private lemma body_properties (i j : Fin n) :
    ConvexCovering.IsConvexBody (body i j) ∧ (0 : En n) ∈ interior (body i j) := by
  have hc : Continuous (fun x : En n => ‖x‖ ^ 2 + max (x i) 0 * |x j|) :=
    (continuous_norm.pow 2).add (((PiLp.continuous_apply _ _ i).max continuous_const).mul
      (PiLp.continuous_apply _ _ j).abs)
  have hi : (0 : En n) ∈ interior (body i j) :=
    mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset
      ((isOpen_lt hc (continuous_const (y := (2 : ℝ)))).mem_nhds (x := (0 : En n))
        (by norm_num)) fun _ hx => le_of_lt hx
  refine ⟨⟨?_, body_convex i j, ⟨0, hi⟩⟩, hi⟩
  apply (isCompact_closedBall (0 : En n) 2).of_isClosed_subset (isClosed_le hc continuous_const)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖x‖ ^ 2 + max (x i) 0 * |x j| ≤ 2 at hx
  nlinarith [show 0 ≤ max (x i) 0 * |x j| by positivity]

-- Scaling each vector by the length of the other makes the two lengths equal.
private lemma swap_product {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) :
    ∃ e : E ≃ₗᵢ[ℝ] E, ∀ x : E,
      max (inner ℝ u x) 0 * |inner ℝ v x| =
        max (inner ℝ v (e x)) 0 * |inner ℝ u (e x)| := by
  by_cases hu : u = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ E, by simp [hu]⟩
  by_cases hv : v = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ E, by simp [hv]⟩
  let S := (Submodule.span ℝ {‖v‖ • u - ‖u‖ • v})ᗮ
  have he : S.reflection (‖v‖ • u) = ‖u‖ • v :=
    Submodule.reflection_sub (by simp [norm_smul, mul_comm])
  have h (x : E) : ‖v‖ * inner ℝ u x = ‖u‖ * inner ℝ v (S.reflection x) := by
    have hx := S.reflection.inner_map_map (‖v‖ • u) x
    rw [he, real_inner_smul_left, real_inner_smul_left] at hx
    exact hx.symm
  refine ⟨S.reflection, fun x => ?_⟩
  have h' := h (S.reflection x)
  rw [S.reflection_involutive x] at h'
  have hm := congrArg (fun r : ℝ => max r 0) (h x)
  have ha := congrArg abs h'
  simp only [abs_mul, abs_norm] at ha
  have hmax : ‖v‖ * max (inner ℝ u x) 0 = ‖u‖ * max (inner ℝ v (S.reflection x)) 0 := by
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_max_of_nonneg _ _ (norm_nonneg _),
      mul_zero, mul_zero]
    exact hm
  apply mul_left_cancel₀ (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv))
  linear_combination
    ‖u‖ * |inner ℝ v x| * hmax - ‖u‖ * max (inner ℝ v (S.reflection x)) 0 * ha

private lemma sections (i j : Fin n) :
    CongruentCentralHyperplaneSections (body i j) (body j i) := by
  intro H _
  let u (k : Fin n) := H.orthogonalProjectionOnto (EuclideanSpace.single k (1 : ℝ))
  have coord (k : Fin n) (x : H) : inner ℝ (u k) x = (x : En n) k := by
    unfold u
    rw [H.inner_orthogonalProjectionOnto_eq_of_mem_right, EuclideanSpace.inner_single_left]
    simp
  obtain ⟨e, he⟩ := swap_product (u i) (u j)
  simp only [coord] at he
  have mem (x : H) : (x : En n) ∈ body i j ↔ (e x : En n) ∈ body j i := by
    change ‖x‖ ^ 2 + max ((x : En n) i) 0 * |(x : En n) j| ≤ 2 ↔
      ‖e x‖ ^ 2 + max ((e x : En n) j) 0 * |(e x : En n) i| ≤ 2
    rw [e.norm_map, he]
  refine ⟨e, Set.ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mem x).mp hx
  · intro hy
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (mem x).mpr hy, rfl⟩

private lemma distinct_bodies (i j : Fin n) (hij : i ≠ j) :
    body i j ≠ body j i ∧ body i j ≠ -body j i := by
  let x (t : ℝ) : En n := EuclideanSpace.single i (-1) + EuclideanSpace.single j t
  have hn (t : ℝ) : ‖x t‖ ^ 2 = 1 + t ^ 2 := by
    simp [x, norm_add_sq_real, EuclideanSpace.inner_single_left,
      hij, Real.norm_eq_abs]
  have hi (t : ℝ) : x t i = -1 := by
    simp [x, hij]
  have hj (t : ℝ) : x t j = t := by
    simp [x, hij.symm]
  constructor
  · intro he
    have hm : x 1 ∈ body i j := by norm_num [body, hn, hi, hj]
    rw [he] at hm
    norm_num [body, hn, hi, hj] at hm
  · intro he
    have hm : x (-1) ∈ body i j := by norm_num [body, hn, hi, hj]
    rw [he] at hm
    change -x (-1) ∈ body j i at hm
    norm_num [body, hn, hi, hj] at hm

end Helpers

/--
Resolved false for hyperplane sections in every dimension `n ≥ 3`: Zhang (Theorem 1.3) constructed
convex bodies `K ≠ ±L` in `ℝⁿ` such that for every unit vector `ξ` an orthogonal map of `ξ^⊥`
carries `K ∩ ξ^⊥` onto `L ∩ ξ^⊥`. That the origin is interior to both bodies, which the statement
here requires, is not stated in the source.
Source: AIM workshop Sections of convex bodies, problem list,
https://aimath.org/pastworkshops/sectionsconvexproblems.pdf, Problem 4; resolution: N. Zhang, On
bodies with congruent sections or projections, J. Differential Equations 265 (2018), 2064-2075,
arXiv:1711.10445, Theorem 1.3: for every n ≥ 3 there are convex bodies K, L ⊂ ℝⁿ with K ≠ L and K ≠
-L such that for every ξ ∈ Sⁿ⁻¹ some orthogonal transformation φ_ξ ∈ O(n - 1) of ξ^⊥ satisfies φ_ξ(K
∩ ξ^⊥) = L ∩ ξ^⊥ (Section 3 of arXiv:1711.10445 defines K and L by radial functions in C²₊(Sⁿ⁻¹);
the source does not state that the origin is interior to K and L); this answers Problem 1.1 of the
paper, the same question (Gardner, Geometric tomography, Problem 7.3), negatively,
https://doi.org/10.1016/j.jde.2018.04.025.
-/
public theorem hyperplaneSectionsDetermineUpToReflection_refuted :
    ¬ hyperplaneSectionsDetermineUpToReflection := by
  rintro ⟨n, hn, h⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  obtain ⟨hK, hK₀⟩ := body_properties i j
  obtain ⟨hL, hL₀⟩ := body_properties j i
  obtain ⟨hne, hneg⟩ := distinct_bodies i j (by simp [i, j])
  exact (h _ _ hK hK₀ hL hL₀ (sections i j)).elim hne hneg

end MathlibExt.Geometry.CongruentHyperplaneSectionsAIMConvexGeometryProblem5Wanted
