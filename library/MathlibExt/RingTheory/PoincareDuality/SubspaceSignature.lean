/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.Signature

/-!
# Inertia indices of a real bilinear form restricted to subspaces

Let `B` be a real bilinear form on `M`. For a subspace `W` of `M` we work with the inertia
indices `sigPos` and `sigNeg` of the restriction `B|W`, comparing subspaces of `M` inside `M`
rather than as subspaces of `W`. The statements are thin wrappers around
`MathlibExt.RingTheory.PoincareDuality.Signature`:

* `sigPos_restrict_eq_finrank_iff`: `sigPos (B|W) = dim W` if and only if `B` is positive
  definite on `W`;
* `nondegenerate_restrict_iff`: for symmetric `B`, `B|W` is nondegenerate if and only if no
  nonzero element of `W` is `B`-orthogonal to all of `W`;
* `sigPos_add_sigNeg_restrict`: for symmetric `B` nondegenerate on `W`,
  `sigPos (B|W) + sigNeg (B|W) = dim W`;
* `sigPos_restrict_sup`, `nondegenerate_restrict_sup_iff`: for symmetric `B` and two
  `B`-orthogonal subspaces `W₁`, `W₂` (with `W₁ ⊓ W₂ = ⊥` for the inertia indices), the inertia
  indices and the nondegeneracy of `B` on `W₁ ⊔ W₂` are computed from those on `W₁` and `W₂`;
* `sigPos_restrict_map`, `nondegenerate_restrict_map_iff`: transport along a linear map that
  is injective on `W` and carries `B` on `W` to `B'` on its image.
-/

@[expose] public section

namespace MathlibExt.RingTheory.PoincareDuality

open Module

variable {M M' : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup M'] [Module ℝ M']

namespace SubspaceSignature

variable (B : LinearMap.BilinForm ℝ M)

/-- `sigNeg (B|W) = sigPos ((-B)|W)`. -/
theorem sigNeg_restrict (W : Submodule ℝ M) :
    sigNeg (B.restrict W).toQuadraticMap = sigPos ((-B).restrict W).toQuadraticMap := by
  rw [← sigPos_neg]
  congr 1

/-- For a real bilinear form $B$ (`B`) on a finite-dimensional real vector space $M$ and a
subspace $W \subseteq M$, the positive index (`sigPos`) of $x \mapsto B(x, x)$ on $W$ equals
$\dim_{\mathbb{R}} W$ if and only if $B(x, x) > 0$ for every nonzero $x \in W$. -/
theorem sigPos_restrict_eq_finrank_iff [FiniteDimensional ℝ M] (W : Submodule ℝ M) :
    sigPos (B.restrict W).toQuadraticMap = finrank ℝ W ↔ ∀ x ∈ W, x ≠ 0 → 0 < B x x := by
  rw [← LinearMap.BilinForm.pos_iff_sigPos_eq_finrank]
  constructor
  · intro h x hx hx0
    exact h ⟨x, hx⟩ fun h0 => hx0 (congrArg Subtype.val h0)
  · intro h x hx0
    exact h x x.2 fun h0 => hx0 (Subtype.ext h0)

/-- For symmetric `B`, nondegeneracy of `B|W` means: an element of `W` that is `B`-orthogonal to
all of `W` is zero. -/
theorem nondegenerate_restrict_iff (hB : B.IsSymm) (W : Submodule ℝ M) :
    (B.restrict W).Nondegenerate ↔ ∀ x ∈ W, (∀ y ∈ W, B x y = 0) → x = 0 := by
  constructor
  · intro h x hx hxy
    have := h.1 ⟨x, hx⟩ fun y => by simpa using hxy y y.2
    simpa [Subtype.ext_iff] using this
  · intro h
    refine ⟨fun x hx => Subtype.ext (h x x.2 fun y hy => by simpa using hx ⟨y, hy⟩),
      fun x hx => Subtype.ext (h x x.2 fun y hy => ?_)⟩
    rw [hB.eq]
    simpa using hx ⟨y, hy⟩

/-- For a symmetric real bilinear form $B$ on a finite-dimensional real vector space $M$ and a
subspace $W \subseteq M$ on which $B$ is nondegenerate (`(B.restrict W).Nondegenerate`), the
positive and negative indices (`sigPos`, `sigNeg`) of $x \mapsto B(x, x)$ on $W$ add up to
$\dim_{\mathbb{R}} W$. -/
theorem sigPos_add_sigNeg_restrict [FiniteDimensional ℝ M] (hB : B.IsSymm) {W : Submodule ℝ M}
    (hW : (B.restrict W).Nondegenerate) :
    sigPos (B.restrict W).toQuadraticMap + sigNeg (B.restrict W).toQuadraticMap =
      finrank ℝ W :=
  (LinearMap.BilinForm.nondegenerate_iff_sigPos_add_sigNeg_eq (hB.restrict W)).mp hW

/-- **Additivity of `sigPos` over a `B`-orthogonal sum.** For a symmetric real bilinear form $B$
on a finite-dimensional real vector space $M$ and subspaces $W_1, W_2 \subseteq M$ with
$W_1 \cap W_2 = 0$ and $B(x, y) = 0$ for $x \in W_1$, $y \in W_2$, the positive index
(`sigPos`) of $x \mapsto B(x, x)$ on $W_1 + W_2$ is the sum of its positive indices on $W_1$
and on $W_2$. -/
theorem sigPos_restrict_sup [FiniteDimensional ℝ M] (hB : B.IsSymm) {W₁ W₂ : Submodule ℝ M}
    (hdisj : W₁ ⊓ W₂ = ⊥) (horth : ∀ x ∈ W₁, ∀ y ∈ W₂, B x y = 0) :
    sigPos (B.restrict (W₁ ⊔ W₂)).toQuadraticMap =
      sigPos (B.restrict W₁).toQuadraticMap + sigPos (B.restrict W₂).toQuadraticMap :=
  QuadraticForm.sigPos_restrict_sup (Q := B.toQuadraticMap) (disjoint_iff.mpr hdisj)
    fun x hx y hy => by
      rw [LinearMap.BilinMap.polar_toQuadraticMap, horth x hx y hy, hB.eq, horth x hx y hy,
        add_zero]

/-- **Additivity of `sigNeg` over a `B`-orthogonal sum.** For a symmetric real bilinear form $B$
on a finite-dimensional real vector space $M$ and subspaces $W_1, W_2 \subseteq M$ with
$W_1 \cap W_2 = 0$ and $B(x, y) = 0$ for $x \in W_1$, $y \in W_2$, the negative index
(`sigNeg`) of $x \mapsto B(x, x)$ on $W_1 + W_2$ is the sum of its negative indices on $W_1$
and on $W_2$. -/
theorem sigNeg_restrict_sup [FiniteDimensional ℝ M] (hB : B.IsSymm) {W₁ W₂ : Submodule ℝ M}
    (hdisj : W₁ ⊓ W₂ = ⊥) (horth : ∀ x ∈ W₁, ∀ y ∈ W₂, B x y = 0) :
    sigNeg (B.restrict (W₁ ⊔ W₂)).toQuadraticMap =
      sigNeg (B.restrict W₁).toQuadraticMap + sigNeg (B.restrict W₂).toQuadraticMap := by
  simp only [sigNeg_restrict]
  exact sigPos_restrict_sup (-B) hB.neg hdisj fun x hx y hy => by simp [horth x hx y hy]

/-- **Nondegeneracy over a `B`-orthogonal sum.** For symmetric `B` and `B`-orthogonal subspaces
`W₁`, `W₂`, `B` is nondegenerate on `W₁ ⊔ W₂` if and only if it is nondegenerate on `W₁` and on
`W₂`. -/
theorem nondegenerate_restrict_sup_iff (hB : B.IsSymm) {W₁ W₂ : Submodule ℝ M}
    (horth : ∀ x ∈ W₁, ∀ y ∈ W₂, B x y = 0) :
    (B.restrict (W₁ ⊔ W₂)).Nondegenerate ↔
      (B.restrict W₁).Nondegenerate ∧ (B.restrict W₂).Nondegenerate := by
  have horth' : ∀ x ∈ W₂, ∀ y ∈ W₁, B x y = 0 := fun x hx y hy => by
    rw [hB.eq]; exact horth y hy x hx
  simp only [nondegenerate_restrict_iff B hB]
  constructor
  · intro h
    refine ⟨fun x hx hxy => h x (Submodule.mem_sup_left hx) fun z hz => ?_,
      fun x hx hxy => h x (Submodule.mem_sup_right hx) fun z hz => ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
      rw [LinearMap.map_add, hxy a ha, horth x hx b hb, add_zero]
    · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
      rw [LinearMap.map_add, hxy b hb, horth' x hx a ha, add_zero]
  · rintro ⟨h₁, h₂⟩ z hz hzy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    have ha0 : a = 0 := h₁ a ha fun y hy => by
      have := hzy y (Submodule.mem_sup_left hy)
      rwa [LinearMap.map_add, LinearMap.add_apply, horth' b hb y hy, add_zero] at this
    have hb0 : b = 0 := h₂ b hb fun y hy => by
      have := hzy y (Submodule.mem_sup_right hy)
      rwa [LinearMap.map_add, LinearMap.add_apply, horth a ha y hy, zero_add] at this
    rw [ha0, hb0, add_zero]

/-- The linear equivalence `W ≃ f(W)` induced by a linear map `f` injective on `W`. -/
noncomputable def mapEquiv (f : M →ₗ[ℝ] M') {W : Submodule ℝ M} (hf : Set.InjOn f W) :
    W ≃ₗ[ℝ] W.map f :=
  LinearEquiv.ofBijective ((f.domRestrict W).codRestrict (W.map f)
      fun x => Submodule.mem_map_of_mem x.2)
    ⟨fun x y hxy => Subtype.ext (hf x.2 y.2 (congrArg Subtype.val hxy)), by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩⟩

/-- `mapEquiv f hf` acts as `f`. -/
@[simp]
theorem mapEquiv_apply (f : M →ₗ[ℝ] M') {W : Submodule ℝ M} (hf : Set.InjOn f W) (x : W) :
    (mapEquiv f hf x : M') = f x :=
  rfl

/-- **Transport of `sigPos`.** If `f` is injective on `W` and `B' (f x) (f y) = B x y` for
`x, y ∈ W`, then `sigPos (B'|f(W)) = sigPos (B|W)`. -/
theorem sigPos_restrict_map (B' : LinearMap.BilinForm ℝ M') (f : M →ₗ[ℝ] M')
    {W : Submodule ℝ M} (hf : Set.InjOn f W) (h : ∀ x ∈ W, ∀ y ∈ W, B' (f x) (f y) = B x y) :
    sigPos (B'.restrict (W.map f)).toQuadraticMap = sigPos (B.restrict W).toQuadraticMap :=
  LinearMap.BilinForm.sigPos_eq_of_map_eq_mul_of_pos (mapEquiv f hf) one_pos fun x y => by
    simp [h x x.2 y y.2]

/-- **Transport of `sigNeg`.** Let $B$ and $B'$ be real bilinear forms on real vector spaces $M$
and $M'$, let $f : M \to M'$ be a linear map and let $W \subseteq M$ be a subspace. If $f$ is
injective on $W$ and $B'(f(x), f(y)) = B(x, y)$ for $x, y \in W$, then the negative index
(`sigNeg`) of $x \mapsto B'(x, x)$ on $f(W)$ equals that of $x \mapsto B(x, x)$ on $W$. -/
theorem sigNeg_restrict_map (B' : LinearMap.BilinForm ℝ M') (f : M →ₗ[ℝ] M')
    {W : Submodule ℝ M} (hf : Set.InjOn f W) (h : ∀ x ∈ W, ∀ y ∈ W, B' (f x) (f y) = B x y) :
    sigNeg (B'.restrict (W.map f)).toQuadraticMap = sigNeg (B.restrict W).toQuadraticMap :=
  LinearMap.BilinForm.sigNeg_eq_of_map_eq_mul_of_pos (mapEquiv f hf) one_pos fun x y => by
    simp [h x x.2 y y.2]

/-- **Transport of nondegeneracy.** If `f` is injective on `W` and `B' (f x) (f y) = B x y`
for `x, y ∈ W`, then `B'` is nondegenerate on `f(W)` if and only if `B` is nondegenerate
on `W`. -/
theorem nondegenerate_restrict_map_iff (B' : LinearMap.BilinForm ℝ M') (f : M →ₗ[ℝ] M')
    {W : Submodule ℝ M} (hf : Set.InjOn f W) (h : ∀ x ∈ W, ∀ y ∈ W, B' (f x) (f y) = B x y) :
    (B'.restrict (W.map f)).Nondegenerate ↔ (B.restrict W).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_iff_of_map_eq_mul (mapEquiv f hf) one_ne_zero fun x y => by
    simp [h x x.2 y y.2]

end SubspaceSignature

end MathlibExt.RingTheory.PoincareDuality
