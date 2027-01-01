/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.InnerProductSpace.Gleason.Defs

/-!
# Weights of finite-dimensional subspaces under a frame function

Let `H` be a separable complex Hilbert space and `f` a frame function on its unit sphere
(`SphereFrameFunction`). This file shows that the sum of `f` over a finite orthonormal family
depends only on the span of the family, which defines the *weight* of a finite-dimensional
subspace, and that the weight is additive on orthogonal finite-dimensional subspaces.

The argument follows Gleason (1957; the restriction remark of §1, p. 886, and the basis
completion in the proof of Theorem 4.1, p. 893): complete a finite orthonormal family `e`
spanning `K` by a Hilbert basis `c` of `Kᗮ`; the union is a Hilbert basis of `H`, so
`∑ f (eᵢ) = 1 - ∑' f (cⱼ)`, and the right-hand side only depends on `K`. Separability makes
every Hilbert basis countable, so the frame-function axiom, which quantifies over index types of
one fixed universe, applies to it after reindexing.

## Main declarations

* `countable_of_orthonormal`: in a separable inner product space every orthonormal family has a
  countable index type.
* `SphereFrameFunction.onUnit`: `f` extended by zero off the unit sphere.
* `SphereFrameFunction.hasSum_hilbertBasis`: `f` sums to `1` along every Hilbert basis.
* `SphereFrameFunction.weight`, `SphereFrameFunction.sum_eq_weight`: the weight of a subspace
  spanned by a finite orthonormal family is the sum of `f` over that family.
* `SphereFrameFunction.weight_sup`: the weight is additive on orthogonal finite-dimensional
  subspaces.

## References

* A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. 6 (1957),
  885-893.
-/

@[expose] public section

-- The namespace is kept from the wanted statements of Gleason's theorem.
set_option linter.dupNamespace false

universe u v

namespace MathlibExt.Analysis.Gleason

open scoped InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Orthonormal families in a separable space are countable.** Let $H$ be a separable complex
inner product space, not necessarily complete, and $(v_i)_{i \in I}$ an orthonormal family in $H$.
Then the index set $I$ is countable (finite or countably infinite). -/
theorem countable_of_orthonormal [TopologicalSpace.SeparableSpace H] {ι : Type*} {v : ι → H}
    (hv : Orthonormal ℂ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (v i) (1 / 2))
    (fun i j hij => Metric.ball_disjoint_ball ?_) (fun _ => Metric.isOpen_ball)
    (fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  rw [dist_eq_norm]
  have h2 : ‖v i - v j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, hv.norm_eq_one i, hv.norm_eq_one j, hv.inner_eq_zero hij]
    norm_num
  nlinarith [norm_nonneg (v i - v j)]

end MathlibExt.Analysis.Gleason

namespace MathlibExt.Analysis.GleasonWanted.Analysis

open Module Submodule MathlibExt.Analysis.Gleason
open scoped InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace SphereFrameFunction

variable (f : SphereFrameFunction.{u, v} H)

-- The frame function `f` extended by `0` off the unit sphere: `f.onUnit x = f x` if `‖x‖ = 1` and
-- `f.onUnit x = 0` otherwise.
noncomputable def onUnit (x : H) : ℝ :=
  if hx : ‖x‖ = 1 then f.f ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩ else 0

-- On a unit vector `x`, `f.onUnit x` is the value of `f` at `x`.
theorem onUnit_of_norm_eq_one {x : H} (hx : ‖x‖ = 1) :
    f.onUnit x = f.f ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩ := by
  simp [onUnit, hx]

-- `f.onUnit` agrees with `f` on the unit sphere.
theorem onUnit_coe (x : Metric.sphere (0 : H) 1) : f.onUnit x = f.f x :=
  f.onUnit_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.2)

-- `f.onUnit` is nonnegative.
theorem onUnit_nonneg (x : H) : 0 ≤ f.onUnit x := by
  unfold onUnit
  split_ifs
  · exact f.nonneg _
  · exact le_rfl

variable [TopologicalSpace.SeparableSpace H]

-- In a separable space, `f` sums to `1` along every Hilbert basis, whatever the universe of its
-- index type: the index type is countable (`countable_of_orthonormal`), so the basis can be
-- reindexed by a type in the universe of `SphereFrameFunction.basis_sum`.
theorem hasSum_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H) :
    HasSum (fun i => f.onUnit (b i)) 1 := by
  have := countable_of_orthonormal b.orthonormal
  let e := equivShrink.{v} ι
  have hon : Orthonormal ℂ (b ∘ e.symm) := b.orthonormal.comp _ e.symm.injective
  have hrange : Set.range (b ∘ e.symm) = Set.range b := e.symm.surjective.range_comp _
  let b' : HilbertBasis _ ℂ H := HilbertBasis.mk hon (by rw [hrange, b.dense_span])
  have h := f.basis_sum b'
  rw [← e.symm.hasSum_iff]
  convert h using 1
  funext i
  simp only [Function.comp_apply, b', HilbertBasis.coe_mk]
  exact f.onUnit_of_norm_eq_one (b.orthonormal.norm_eq_one _)

-- **Completion by a Hilbert basis of the complement.** For a finite orthonormal family `e` spanning
-- `K` and a Hilbert basis `c` of `Kᗮ`, the sum of `f` over `e` plus the sum of `f` over `c` is `1`.
theorem sum_add_tsum_orthogonal {ι κ : Type*} [Fintype ι] {e : ι → H} (he : Orthonormal ℂ e)
    {K : Submodule ℂ H} (hK : span ℂ (Set.range e) = K) (c : HilbertBasis κ ℂ Kᗮ) :
    ∑ i, f.onUnit (e i) + ∑' j, f.onUnit (c j : H) = 1 := by
  classical
  let v : ι ⊕ κ → H := Sum.elim e fun j => (c j : H)
  have hcK : ∀ j, (c j : H) ∈ Kᗮ := fun j => (c j).2
  have heK : ∀ i, e i ∈ K := fun i => hK ▸ subset_span (Set.mem_range_self i)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · simpa [v] using orthonormal_iff_ite.mp he i i'
    · simpa [v] using inner_right_of_mem_orthogonal (heK i) (hcK j')
    · simpa [v] using inner_left_of_mem_orthogonal (heK i') (hcK j)
    · have := orthonormal_iff_ite.mp c.orthonormal j j'
      simpa [v, Submodule.coe_inner] using this
  have hsp : (span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hyv : ∀ s, ⟪v s, y⟫_ℂ = 0 := fun s =>
      inner_right_of_mem_orthogonal (subset_span (Set.mem_range_self s)) hy
    have hyK : y ∈ Kᗮ := by
      refine orthogonal_le (?_ : K ≤ span ℂ (Set.range v)) hy
      rw [← hK, span_le]
      rintro _ ⟨i, rfl⟩
      exact subset_span ⟨Sum.inl i, rfl⟩
    have hrepr : c.repr ⟨y, hyK⟩ = 0 := by
      ext j
      rw [c.repr_apply_apply, Submodule.coe_inner]
      simpa [v] using hyv (Sum.inr j)
    have : (⟨y, hyK⟩ : Kᗮ) = 0 := c.repr.map_eq_zero_iff.mp hrepr
    simpa using congrArg Subtype.val this
  have hsum := f.hasSum_hilbertBasis (HilbertBasis.mkOfOrthogonalEqBot hv hsp)
  simp only [HilbertBasis.coe_mkOfOrthogonalEqBot] at hsum
  have hr : Summable fun j => f.onUnit (c j : H) :=
    (hsum.summable.comp_injective Sum.inr_injective :)
  have h := Summable.tsum_sum (f := fun s => f.onUnit (v s)) Summable.of_finite hr
  rw [hsum.tsum_eq, tsum_fintype] at h
  simpa [v] using h.symm

-- The sum of `f` over a finite orthonormal family is at most `1`.
theorem sum_le_one {ι : Type*} [Fintype ι] {e : ι → H} (he : Orthonormal ℂ e) :
    ∑ i, f.onUnit (e i) ≤ 1 := by
  obtain ⟨w, c, -⟩ := exists_hilbertBasis ℂ (span ℂ (Set.range e))ᗮ
  have h := f.sum_add_tsum_orthogonal he rfl c
  have : 0 ≤ ∑' j, f.onUnit (c j : H) := tsum_nonneg fun j => f.onUnit_nonneg (c j : H)
  linarith

-- `f.onUnit x ≤ 1` for every `x`.
theorem onUnit_le_one (x : H) : f.onUnit x ≤ 1 := by
  by_cases hx : ‖x‖ = 1
  · have he : Orthonormal ℂ fun _ : Unit => x := by
      rw [orthonormal_iff_ite]
      intro _ _
      simp [inner_self_eq_norm_sq_to_K, hx]
    simpa using f.sum_le_one he
  · simp [onUnit, hx]

/-- **The sum over a finite orthonormal family depends only on its span.** Let $H$ be a separable
complex Hilbert space and $f$ a frame function on the unit sphere of $H$: a function from the unit
vectors of $H$ to $\mathbb{R}$, written $x \mapsto f(x)$, with $f(x) \ge 0$ for every unit vector
$x$ and such that, for every Hilbert basis $(b_\lambda)_{\lambda \in \Lambda}$ of $H$, the family
$(f(b_\lambda))_{\lambda \in \Lambda}$ is unconditionally summable with sum $1$. Let
$(e_i)_{i \in I}$ and $(e'_j)_{j \in J}$ be orthonormal families in $H$ with finite index sets $I$,
$J$ that span the same subspace. Then $\sum_{i \in I} f(e_i) = \sum_{j \in J} f(e'_j)$. -/
theorem sum_eq_sum_of_span_eq {ι ι' : Type*} [Fintype ι] [Fintype ι'] {e : ι → H}
    {e' : ι' → H} (he : Orthonormal ℂ e) (he' : Orthonormal ℂ e')
    (h : span ℂ (Set.range e) = span ℂ (Set.range e')) :
    ∑ i, f.onUnit (e i) = ∑ i, f.onUnit (e' i) := by
  obtain ⟨w, c, -⟩ := exists_hilbertBasis ℂ (span ℂ (Set.range e))ᗮ
  have h1 := f.sum_add_tsum_orthogonal he rfl c
  have h2 := f.sum_add_tsum_orthogonal he' h.symm c
  linarith

/-- **Weight of a subspace.** Let $H$ be a complex Hilbert space, $f$ a frame function on the unit
sphere of $H$: a function from the unit vectors of $H$ to $\mathbb{R}$, written $x \mapsto f(x)$,
with $f(x) \ge 0$ for every unit vector $x$ and such that, for every Hilbert basis
$(b_\lambda)_{\lambda \in \Lambda}$ of $H$, the family $(f(b_\lambda))_{\lambda \in \Lambda}$ is
unconditionally summable with sum $1$, and $K$ a subspace of $H$. If $K$ is spanned by a finite
orthonormal family $e_1, \dots, e_n$, the weight of $K$ is $f(e_1) + \dots + f(e_n)$ for one such
family chosen once and for all; otherwise, that is, when $K$ is infinite-dimensional, the weight of
$K$ is $0$.

The zero subspace is spanned by the empty family and has weight $0$. When $H$ is separable the
weight does not depend on the chosen family. -/
@[no_expose] noncomputable def weight (K : Submodule ℂ H) : ℝ :=
  open Classical in
  if h : ∃ (n : ℕ) (e : Fin n → H), Orthonormal ℂ e ∧ span ℂ (Set.range e) = K then
    ∑ i, f.onUnit (h.choose_spec.choose i)
  else 0

-- The sum of `f` over a finite orthonormal family is the weight of its span.
theorem sum_eq_weight {ι : Type*} [Fintype ι] {e : ι → H} (he : Orthonormal ℂ e) :
    ∑ i, f.onUnit (e i) = f.weight (span ℂ (Set.range e)) := by
  have hex : ∃ (n : ℕ) (e' : Fin n → H), Orthonormal ℂ e' ∧
      span ℂ (Set.range e') = span ℂ (Set.range e) := by
    refine ⟨_, e ∘ (Fintype.equivFin ι).symm, he.comp _ (Equiv.injective _), ?_⟩
    rw [(Equiv.surjective _).range_comp]
  simp only [weight, hex, ↓reduceDIte]
  exact f.sum_eq_sum_of_span_eq he hex.choose_spec.choose_spec.1
    hex.choose_spec.choose_spec.2.symm

omit [TopologicalSpace.SeparableSpace H] in
-- The weight of every subspace is nonnegative.
theorem weight_nonneg (K : Submodule ℂ H) : 0 ≤ f.weight K := by
  unfold weight
  split_ifs
  · exact Finset.sum_nonneg fun i _ => f.onUnit_nonneg _
  · exact le_rfl

-- The weight of the line through a unit vector `x` is `f x`.
theorem weight_span_singleton {x : H} (hx : ‖x‖ = 1) : f.weight (ℂ ∙ x) = f.onUnit x := by
  have he : Orthonormal ℂ fun _ : Unit => x := by
    rw [orthonormal_iff_ite]
    intro _ _
    simp [inner_self_eq_norm_sq_to_K, hx]
  have := f.sum_eq_weight he
  rw [Set.range_const] at this
  simpa using this.symm

-- The weight of a finite-dimensional subspace `K` is the sum of `f` over any orthonormal basis of
-- `K`.
theorem weight_eq_sum_orthonormalBasis {K : Submodule ℂ H} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ K) : f.weight K = ∑ i, f.onUnit (b i : H) := by
  have he : Orthonormal ℂ fun i => (b i : H) := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  rw [f.sum_eq_weight he]
  congr 1
  have : Set.range (fun i => (b i : H)) = K.subtype '' Set.range b := by
    rw [← Set.range_comp]
    rfl
  rw [this, span_image, ← b.coe_toBasis, b.toBasis.span_eq, map_subtype_top]

/-- **Additivity of the weight.** Let $H$ be a separable complex Hilbert space and $f$ a frame
function on the unit sphere of $H$: a function from the unit vectors of $H$ to $\mathbb{R}$, written
$x \mapsto f(x)$, with $f(x) \ge 0$ for every unit vector $x$ and such that, for every Hilbert basis
$(b_\lambda)_{\lambda \in \Lambda}$ of $H$, the family $(f(b_\lambda))_{\lambda \in \Lambda}$ is
unconditionally summable with sum $1$. For a subspace $K$ of $H$ spanned by a finite orthonormal
family $e_1, \dots, e_n$ (with $n = 0$ for $K = 0$), the weight $w(K)$ is $f(e_1) + \dots + f(e_n)$.
If $K$ and $L$ are orthogonal finite-dimensional subspaces of $H$, then $w(K + L) = w(K) + w(L)$. -/
theorem weight_sup {K L : Submodule ℂ H} [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    (hKL : K ⟂ L) : f.weight (K ⊔ L) = f.weight K + f.weight L := by
  let bK := stdOrthonormalBasis ℂ K
  let bL := stdOrthonormalBasis ℂ L
  let e : Fin (finrank ℂ K) ⊕ Fin (finrank ℂ L) → H :=
    Sum.elim (fun i => (bK i : H)) fun j => (bL j : H)
  have hK : Orthonormal ℂ fun i => (bK i : H) := bK.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hL : Orthonormal ℂ fun j => (bL j : H) := bL.orthonormal.comp_linearIsometry L.subtypeₗᵢ
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · simpa [e] using orthonormal_iff_ite.mp hK i i'
    · simpa [e] using hKL.inner_eq (bK i).2 (bL j').2
    · simpa [e] using hKL.symm.inner_eq (bL j).2 (bK i').2
    · simpa [e] using orthonormal_iff_ite.mp hL j j'
  have hspan : ∀ {M : Submodule ℂ H} [FiniteDimensional ℂ M],
      span ℂ (Set.range fun i => (stdOrthonormalBasis ℂ M i : H)) = M := by
    intro M _
    have : Set.range (fun i => (stdOrthonormalBasis ℂ M i : H)) =
        M.subtype '' Set.range (stdOrthonormalBasis ℂ M) := by
      rw [← Set.range_comp]
      rfl
    rw [this, span_image, ← OrthonormalBasis.coe_toBasis, Basis.span_eq, map_subtype_top]
  have h := f.sum_eq_weight he
  rw [Set.Sum.elim_range, span_union, hspan, hspan, Fintype.sum_sum_type] at h
  rw [← h, f.weight_eq_sum_orthonormalBasis bK, f.weight_eq_sum_orthonormalBasis bL]
  rfl

end SphereFrameFunction

end MathlibExt.Analysis.GleasonWanted.Analysis
