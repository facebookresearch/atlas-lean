/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Classes

/-!
# The seventeen integral wallpaper groups are crystallographic

Each integral wallpaper group `MathlibExt.Geometry.Wallpaper.WallpaperType.intModel w` is a group
of affine maps of `E 2`, not of isometries. This file shows that, after a linear change of
coordinates, it is the group of affine maps of a crystallographic group of isometries.

* `MathlibExt.Geometry.Wallpaper.exists_isCrystallographicGroup_conjBy`: if `Γ` is an integral
  group and the linear automorphism `T` of `E 2` turns every matrix of the point group of `Γ` into
  an orthogonal map, then the conjugate `T Γ T⁻¹` consists of isometries and they form a
  crystallographic group.
* `MathlibExt.Geometry.Wallpaper.PointGroupClass.exists_frame`: for each of the thirteen point
  groups such a `T` exists: the identity for the square-lattice classes, whose matrices are signed
  permutation matrices, and the hexagonal frame `(1, 0)`, `(-1/2, √3/2)` for the five classes
  `c3`, `c6`, `d3a`, `d3b` and `d6`.
* `MathlibExt.Geometry.Wallpaper.WallpaperType.exists_isCrystallographicGroup_affConj`: every
  integral wallpaper group is affinely conjugate to the group of affine maps of a crystallographic
  group of isometries.
-/

@[expose] public section

noncomputable section

open MathlibExt.Geometry.CrystallographicShared

namespace MathlibExt.Geometry.Wallpaper

/-! ### Affine maps whose linear parts preserve norms -/

section Isometries

variable {d : ℕ}

/-- An isometry is determined by its affine map. -/
private theorem toAffHom_injective :
    Function.Injective (toAffHom : EuclideanIsom d →* AffineGroup d) :=
  AffineIsometryEquiv.toAffineEquiv_injective

/-- If every element of a group `Γ` of affine maps of `E d` has a norm-preserving linear part,
then `Γ` is the group of affine maps of the group of isometries it consists of. -/
private theorem toAff_comap_toAffHom (Γ : Subgroup (AffineGroup d))
    (hΓ : ∀ g ∈ Γ, ∀ x, ‖g.linear x‖ = ‖x‖) : toAff (Γ.comap toAffHom) = Γ := by
  refine le_antisymm (Subgroup.map_comap_le _ _) fun g hg ↦ ?_
  exact ⟨⟨g, hΓ g hg⟩, hg, rfl⟩

/-- The linear part of an affine automorphism of `E d` is `x ↦ g x - g 0`. -/
private theorem linear_apply_eq_sub (g : AffineGroup d) (x : E d) : g.linear x = g x - g 0 := by
  simpa using g.toAffineMap.linear_apply_vsub x 0

end Isometries

/-! ### Conjugation by a linear automorphism -/

section Conj

variable (T : E 2 ≃ₗ[ℝ] E 2)

/-- The inverse of a linear automorphism, as an affine map, is its inverse. -/
private theorem inv_toAffineEquiv_apply (y : E 2) :
    (T.toAffineEquiv : AffineGroup 2)⁻¹ y = T.symm y := by
  rw [AffineEquiv.inv_def, ← LinearEquiv.coe_toAffineEquiv T.symm]
  rfl

/-- The conjugate `T h T⁻¹` of an affine map `h` by a linear automorphism `T`. -/
private theorem conj_toAffineEquiv_apply (h : AffineGroup 2) (y : E 2) :
    (T.toAffineEquiv * h * T.toAffineEquiv⁻¹) y = T (h (T.symm y)) := by
  rw [AffineEquiv.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, Function.comp_apply,
    inv_toAffineEquiv_apply, LinearEquiv.coe_toAffineEquiv]

/-- The linear part of `T h T⁻¹` is `T ∘ h.linear ∘ T⁻¹`. -/
private theorem linear_conj_toAffineEquiv_apply (h : AffineGroup 2) (x : E 2) :
    (T.toAffineEquiv * h * T.toAffineEquiv⁻¹).linear x = T (h.linear (T.symm x)) := by
  rw [linear_apply_eq_sub (T.toAffineEquiv * h * T.toAffineEquiv⁻¹), linear_apply_eq_sub h,
    conj_toAffineEquiv_apply, conj_toAffineEquiv_apply, map_zero, map_sub]

end Conj

/-! ### Integral groups made of isometries -/

/-- Only finitely many integer points lie in a closed ball. -/
private theorem finite_intLattice_inter_closedBall (c : E 2) (R : ℝ) :
    {n : E 2 | n ∈ intLattice ∧ ‖n - c‖ ≤ R}.Finite := by
  obtain ⟨K, hK⟩ := exists_nat_ge (‖c‖ + R)
  refine (((Finset.Icc (-K : ℤ) K ×ˢ Finset.Icc (-K : ℤ) K : Finset (ℤ × ℤ)) :
    Set (ℤ × ℤ)).toFinite.image fun p ↦ (WithLp.toLp 2 ![(p.1 : ℝ), p.2] : E 2)).subset ?_
  rintro n ⟨hn, hnc⟩
  obtain ⟨a, ha⟩ := hn 0
  obtain ⟨b, hb⟩ := hn 1
  have hnK : ‖n‖ ≤ K := by
    have := norm_sub_norm_le n c
    linarith
  have hbound (m : ℤ) (i : Fin 2) (hm : n i = m) : -(K : ℤ) ≤ m ∧ m ≤ K := by
    have h := (PiLp.norm_apply_le n i).trans hnK
    rw [hm, Real.norm_eq_abs] at h
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  refine ⟨(a, b), Finset.mem_coe.2 (Finset.mem_product.2
    ⟨Finset.mem_Icc.2 (hbound a 0 ha), Finset.mem_Icc.2 (hbound b 1 hb)⟩), ?_⟩
  ext i
  fin_cases i <;> simp [ha, hb]

/-- **Conjugating an integral group into a crystallographic group.** Let $\Gamma$ be an integral
group of invertible affine maps of $\mathbb{R}^2$ with point group $P$, and let $T$ be a real-linear
automorphism of $\mathbb{R}^2$ with $\lVert T A T^{-1} x \rVert = \lVert x \rVert$ for every
$A \in P$ and every $x \in \mathbb{R}^2$. Then there is a crystallographic group $G$ of isometries
of $\mathbb{R}^2$ whose elements, viewed as affine maps, form exactly the group
$T \Gamma T^{-1} = \{T g T^{-1} : g \in \Gamma\}$.

A group $\Gamma$ of invertible affine maps of $\mathbb{R}^2$ is integral if the linear part of each
of its elements is $x \mapsto A x$ for some $A \in \mathrm{GL}_2(\mathbb{Z})$, if it contains the
translation $x \mapsto x + v$ exactly when $v \in \mathbb{Z}^2$, and if its point group is finite;
the point group of $\Gamma$ is the set of the $A \in \mathrm{GL}_2(\mathbb{Z})$ such that some
element of $\Gamma$ has linear part $x \mapsto A x$. A group $G$ of isometries of $\mathbb{R}^2$ is
crystallographic if for every point $x$ and every $\varepsilon > 0$ only finitely many $g \in G$
satisfy $\operatorname{dist}(g x, x) \le \varepsilon$, and if $G$ contains the translations by two
linearly independent vectors. An isometry of $\mathbb{R}^2$ is here an affine bijection of
$\mathbb{R}^2$ onto itself that preserves the Euclidean distance.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem exists_isCrystallographicGroup_conjBy {Γ : Subgroup (AffineGroup 2)}
    (hΓ : IsIntegralGroup Γ) (T : E 2 ≃ₗ[ℝ] E 2)
    (hT : ∀ A ∈ pointGroup Γ, ∀ x, ‖T (intLinear A (T.symm x))‖ = ‖x‖) :
    ∃ G : Subgroup (EuclideanIsom 2),
      IsCrystallographicGroup G ∧ toAff G = conjBy T.toAffineEquiv Γ := by
  have hiso : ∀ g ∈ conjBy T.toAffineEquiv Γ, ∀ x, ‖g.linear x‖ = ‖x‖ := by
    intro g hg x
    have hg₀ := mem_conjBy.1 hg
    obtain ⟨A, hA⟩ := hΓ.exists_linear_eq _ hg₀
    have hg' : g = T.toAffineEquiv * (T.toAffineEquiv⁻¹ * g * T.toAffineEquiv) *
        T.toAffineEquiv⁻¹ := by
      group
    rw [hg', linear_conj_toAffineEquiv_apply, hA]
    exact hT A (mem_pointGroup.2 ⟨_, hg₀, hA⟩) x
  refine ⟨(conjBy T.toAffineEquiv Γ).comap toAffHom, ⟨?_, ?_⟩, toAff_comap_toAffHom _ hiso⟩
  · intro x ε _
    obtain ⟨t, ht, hΓt⟩ := hΓ.exists_eq_cocycleGroup
    have hC : ∀ v, ‖T.symm v‖ ≤
        ‖(T.symm.toContinuousLinearEquiv : E 2 →L[ℝ] E 2)‖ * ‖v‖ := fun v ↦
      (T.symm.toContinuousLinearEquiv : E 2 →L[ℝ] E 2).le_opNorm v
    refine ((hΓ.finite_pointGroup.biUnion fun A _ ↦
      (finite_intLattice_inter_closedBall (T.symm x - intLinear A (T.symm x) - t A)
        (‖(T.symm.toContinuousLinearEquiv : E 2 →L[ℝ] E 2)‖ * ε)).image
          fun n ↦ T.toAffineEquiv * affOfInt A (t A + n) * T.toAffineEquiv⁻¹).preimage
            toAffHom_injective.injOn).subset ?_
    rintro g ⟨hg, hgx⟩
    have hh : T.toAffineEquiv⁻¹ * toAffHom g * T.toAffineEquiv ∈ Γ := mem_conjBy.1 hg
    rw [hΓt] at hh
    obtain ⟨A, hA, n, hn, hEq⟩ := mem_cocycleGroup.1 hh
    have key : T.toAffineEquiv * affOfInt A (t A + n) * T.toAffineEquiv⁻¹ = toAffHom g := by
      rw [← hEq]
      group
    refine Set.mem_biUnion hA ⟨n, ⟨hn, ?_⟩, key⟩
    have h₁ : g x = T (affOfInt A (t A + n) (T.symm x)) := by
      rw [← conj_toAffineEquiv_apply, key]
      rfl
    have h₂ : n - (T.symm x - intLinear A (T.symm x) - t A) = T.symm (g x - x) := by
      rw [map_sub, h₁, LinearEquiv.symm_apply_apply, affOfInt_apply]
      abel
    rw [h₂]
    calc ‖T.symm (g x - x)‖ ≤ ‖(T.symm.toContinuousLinearEquiv : E 2 →L[ℝ] E 2)‖ * ‖g x - x‖ :=
          hC _
      _ ≤ ‖(T.symm.toContinuousLinearEquiv : E 2 →L[ℝ] E 2)‖ * ε := by
          rw [← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left hgx (norm_nonneg _)
  · have hb : (fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : E 2)) =
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
      funext i
      simp
    refine ⟨fun i ↦ T (EuclideanSpace.single i 1), ?_, fun i ↦ ?_⟩
    · have hli : LinearIndependent ℝ fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : E 2) := by
        rw [hb]
        exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
      exact hli.map' T.toLinearMap T.ker
    · refine ⟨AffineIsometryEquiv.constVAdd ℝ (E 2) (T (EuclideanSpace.single i 1)), ?_,
        isTranslationBy_iff.2 rfl⟩
      rw [Subgroup.mem_comap, mem_conjBy]
      change T.toAffineEquiv⁻¹ * AffineEquiv.constVAdd ℝ (E 2) (T (EuclideanSpace.single i 1)) *
        T.toAffineEquiv ∈ Γ
      rw [AffineEquiv.inv_mul_constVAdd_mul]
      change AffineEquiv.constVAdd ℝ (E 2) (T.symm (T (EuclideanSpace.single i 1))) ∈ Γ
      rw [LinearEquiv.symm_apply_apply]
      exact (hΓ.constVAdd_mem_iff _).2 (single_mem_intLattice i)

/-! ### Orthogonal frames for the thirteen point groups -/

/-- A criterion for `T ∘ A ∘ T⁻¹` to preserve norms: `‖T z‖ ^ 2` is a quadratic form `Q` of the
coordinates of `z` that the integer matrix `A` preserves. -/
private theorem norm_conj_eq_of_form (T : E 2 ≃ₗ[ℝ] E 2) (Q : ℝ → ℝ → ℝ)
    (hQ : ∀ z : E 2, ‖T z‖ ^ 2 = Q (z 0) (z 1)) (A : GL (Fin 2) ℤ)
    (hA : ∀ a b : ℝ, Q (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * a +
        ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) * b)
      (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * a +
        ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) * b) = Q a b) (x : E 2) :
    ‖T (intLinear A (T.symm x))‖ = ‖x‖ := by
  have h := hQ (intLinear A (T.symm x))
  simp only [intLinear_apply, Fin.sum_univ_two] at h
  rw [hA, ← hQ, T.apply_symm_apply] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The squared norm of a vector of `E 2` is the sum of the squares of its coordinates. -/
private theorem norm_sq_eq (z : E 2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- The linear automorphism of `E 2` sending the standard basis to the hexagonal frame `(1, 0)`,
`(-1/2, √3/2)`. -/
private def hexFrame : E 2 ≃ₗ[ℝ] E 2 where
  toFun z := WithLp.toLp 2 ![z 0 - z 1 / 2, √3 / 2 * z 1]
  map_add' z w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c z := by
    ext i
    fin_cases i <;> simp <;> ring
  invFun x := WithLp.toLp 2 ![x 0 + x 1 / √3, 2 / √3 * x 1]
  left_inv z := by
    have h : (√3 : ℝ) ≠ 0 := by positivity
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
  right_inv x := by
    have h : (√3 : ℝ) ≠ 0 := by positivity
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp

/-- The first coordinate of `hexFrame z`. -/
private theorem hexFrame_apply_zero (z : E 2) : hexFrame z 0 = z 0 - z 1 / 2 :=
  rfl

/-- The second coordinate of `hexFrame z`. -/
private theorem hexFrame_apply_one (z : E 2) : hexFrame z 1 = √3 / 2 * z 1 :=
  rfl

/-- The squared norm of `hexFrame z` is the hexagonal quadratic form of the coordinates of
`z`. -/
private theorem norm_sq_hexFrame (z : E 2) : ‖hexFrame z‖ ^ 2 = z 0 ^ 2 - z 0 * z 1 + z 1 ^ 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [norm_sq_eq, hexFrame_apply_zero, hexFrame_apply_one]
  linear_combination z 1 ^ 2 / 4 * h3

/-- If every matrix of a class preserves the form `a ^ 2 + b ^ 2`, the identity frame turns the
class into orthogonal maps. -/
private theorem PointGroupClass.exists_frame_of_square {c : PointGroupClass}
    (h : ∀ M ∈ c.elements, M 0 0 * M 0 0 + M 1 0 * M 1 0 = 1 ∧
      M 0 0 * M 0 1 + M 1 0 * M 1 1 = 0 ∧ M 0 1 * M 0 1 + M 1 1 * M 1 1 = 1) :
    ∃ T : E 2 ≃ₗ[ℝ] E 2, ∀ A ∈ c.subgroup, ∀ x, ‖T (intLinear A (T.symm x))‖ = ‖x‖ := by
  refine ⟨LinearEquiv.refl ℝ (E 2), fun A hA x ↦ norm_conj_eq_of_form _
    (fun a b ↦ a ^ 2 + b ^ 2) (fun z ↦ by rw [LinearEquiv.refl_apply]; exact norm_sq_eq z) A
    (fun a b ↦ ?_) x⟩
  obtain ⟨h₁, h₂, h₃⟩ := h _ (PointGroupClass.mem_subgroup.1 hA)
  have h₁' : ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    exact_mod_cast h₁
  have h₂' : ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 +
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by
    exact_mod_cast h₂
  have h₃' : ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 +
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    exact_mod_cast h₃
  linear_combination a ^ 2 * h₁' + 2 * a * b * h₂' + b ^ 2 * h₃'

/-- If every matrix of a class preserves the form `a ^ 2 - a b + b ^ 2`, the hexagonal frame turns
the class into orthogonal maps. -/
private theorem PointGroupClass.exists_frame_of_hex {c : PointGroupClass}
    (h : ∀ M ∈ c.elements, M 0 0 * M 0 0 - M 0 0 * M 1 0 + M 1 0 * M 1 0 = 1 ∧
      M 0 1 * M 0 1 - M 0 1 * M 1 1 + M 1 1 * M 1 1 = 1 ∧
      2 * M 0 0 * M 0 1 - M 0 0 * M 1 1 - M 0 1 * M 1 0 + 2 * M 1 0 * M 1 1 = -1) :
    ∃ T : E 2 ≃ₗ[ℝ] E 2, ∀ A ∈ c.subgroup, ∀ x, ‖T (intLinear A (T.symm x))‖ = ‖x‖ := by
  refine ⟨hexFrame, fun A hA x ↦ norm_conj_eq_of_form _
    (fun a b ↦ a ^ 2 - a * b + b ^ 2) norm_sq_hexFrame A (fun a b ↦ ?_) x⟩
  obtain ⟨h₁, h₂, h₃⟩ := h _ (PointGroupClass.mem_subgroup.1 hA)
  have h₁' : ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 -
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 +
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    exact_mod_cast h₁
  have h₂' : ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 -
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 +
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    exact_mod_cast h₂
  have h₃' : 2 * ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 -
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 +
      2 * ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -1 := by
    exact_mod_cast h₃
  beta_reduce
  linear_combination a ^ 2 * h₁' + b ^ 2 * h₂' + a * b * h₃'

/-- **Orthogonal frames for the thirteen point groups.** For each of the thirteen point-group labels
$c$, there is a real-linear automorphism $T$ of $\mathbb{R}^2$ such that
$\lVert T A T^{-1} x \rVert = \lVert x \rVert$ for every matrix $A$ in the representative subgroup
of $c$ and every $x \in \mathbb{R}^2$.

A point-group label is one of the thirteen symbols $c_1$, $c_2$, $c_3$, $c_4$, $c_6$, $d_{1p}$,
$d_{1c}$, $d_{2p}$, $d_{2c}$, $d_{3a}$, $d_{3b}$, $d_4$, $d_6$, each with a fixed list of
$2 \times 2$ integer matrices, its representative. The representative subgroup of a label is the
subgroup of $\mathrm{GL}_2(\mathbb{Z})$ formed by the matrices of its list.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
theorem PointGroupClass.exists_frame (c : PointGroupClass) :
    ∃ T : E 2 ≃ₗ[ℝ] E 2, ∀ A ∈ c.subgroup, ∀ x, ‖T (intLinear A (T.symm x))‖ = ‖x‖ := by
  cases c with
  | c1 => exact exists_frame_of_square (by decide +kernel)
  | c2 => exact exists_frame_of_square (by decide +kernel)
  | c3 => exact exists_frame_of_hex (by decide +kernel)
  | c4 => exact exists_frame_of_square (by decide +kernel)
  | c6 => exact exists_frame_of_hex (by decide +kernel)
  | d1p => exact exists_frame_of_square (by decide +kernel)
  | d1c => exact exists_frame_of_square (by decide +kernel)
  | d2p => exact exists_frame_of_square (by decide +kernel)
  | d2c => exact exists_frame_of_square (by decide +kernel)
  | d3a => exact exists_frame_of_hex (by decide +kernel)
  | d3b => exact exists_frame_of_hex (by decide +kernel)
  | d4 => exact exists_frame_of_square (by decide +kernel)
  | d6 => exact exists_frame_of_hex (by decide +kernel)

/-! ### The seventeen wallpaper groups as crystallographic groups -/

/-- **Each integral model comes from a crystallographic group.** For each wallpaper label $w$ there
are a crystallographic group $G$ of isometries of $\mathbb{R}^2$ and an invertible affine map
$\varphi$ of $\mathbb{R}^2$ with $\varphi \Gamma \varphi^{-1} = \Gamma_w$, where $\Gamma$ is the
group of the elements of $G$ viewed as affine maps and $\Gamma_w$ is the integral model of $w$.

The integral model of a wallpaper label $w$ is the group $\Gamma_w$ of the affine maps
$x \mapsto A x + t_w(A) + n$ of $\mathbb{R}^2$ with $A \in P_w$ and $n \in \mathbb{Z}^2$, where
$P_w \le \mathrm{GL}_2(\mathbb{Z})$ is the subgroup of the matrices in the representative list of
the point-group label of $w$ (p1 $\mapsto c_1$, p2 $\mapsto c_2$, pm, pg $\mapsto d_{1p}$, cm
$\mapsto d_{1c}$, pmm, pmg, pgg $\mapsto d_{2p}$, cmm $\mapsto d_{2c}$, p4 $\mapsto c_4$, p4m, p4g
$\mapsto d_4$, p3 $\mapsto c_3$, p3m1 $\mapsto d_{3b}$, p31m $\mapsto d_{3a}$, p6 $\mapsto c_6$, p6m
$\mapsto d_6$), and $t_w \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ sends the matrices of
determinant $-1$ to $(a/2, b/2)$ and all other matrices to $0$, where $(a, b)$ is $(1, 0)$ for pg
and pmg, $(1, 1)$ for pgg and p4g, and $(0, 0)$ for the other thirteen labels. A wallpaper label is
one of the seventeen symbols p1, p2, pm, pg, cm, pmm, pmg, pgg, cmm, p4, p4m, p4g, p3, p3m1, p31m,
p6 and p6m. A point-group label is one of the thirteen symbols $c_1$, $c_2$, $c_3$, $c_4$, $c_6$,
$d_{1p}$, $d_{1c}$, $d_{2p}$, $d_{2c}$, $d_{3a}$, $d_{3b}$, $d_4$, $d_6$, each with a fixed list of
$2 \times 2$ integer matrices, its representative.

A group $G$ of isometries of $\mathbb{R}^2$ is crystallographic if for every point $x$ and every
$\varepsilon > 0$ only finitely many $g \in G$ satisfy
$\operatorname{dist}(g x, x) \le \varepsilon$, and if $G$ contains the translations by two linearly
independent vectors. An isometry of $\mathbb{R}^2$ is here an affine bijection of $\mathbb{R}^2$
onto itself that preserves the Euclidean distance.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem WallpaperType.exists_isCrystallographicGroup_affConj (w : WallpaperType) :
    ∃ G : Subgroup (EuclideanIsom 2), IsCrystallographicGroup G ∧ AffConj (toAff G) w.intModel := by
  obtain ⟨T, hT⟩ := w.pointGroupClass.exists_frame
  obtain ⟨G, hG, hGΓ⟩ := exists_isCrystallographicGroup_conjBy w.isIntegralGroup_intModel T
    (by rw [w.pointGroup_intModel]; exact hT)
  refine ⟨G, hG, T.toAffineEquiv⁻¹, ?_⟩
  rw [hGΓ, ← conjBy_mul, inv_mul_cancel, conjBy_one]

end MathlibExt.Geometry.Wallpaper
