/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Symplectic bases and Lagrangian subspaces

Let `B` be a bilinear form on a module `M` over a commutative ring `R`. A basis `b` of `M`
indexed by `ι ⊕ ι`, with vectors `eᵢ = b (inl i)` and `fᵢ = b (inr i)`, is *symplectic* for `B`
when `B eᵢ eⱼ = B fᵢ fⱼ = 0` and `B eᵢ fⱼ = δᵢⱼ`. This file develops these bases and the linear
algebra of totally isotropic, coisotropic and Lagrangian submodules.

Here a form is alternating when `B x x = 0` for all `x` (`LinearMap.BilinForm.IsAlt`). The weaker
condition of skew-symmetry, `B x y = -B y x`, does not suffice in characteristic `2`: the form
`(x, y) ↦ x * y` on `ZMod 2` is skew-symmetric and nondegenerate on a space of dimension one.

With the convention `B eᵢ fᵢ = 1` used here, the matrix of `B` in a symplectic basis is
`-Matrix.J ι R`, the negative of Mathlib's standard symplectic matrix
(`IsSymplecticBasis.toMatrix_eq`).

The main result is the linear Darboux theorem: a nondegenerate alternating bilinear form on a
finite-dimensional vector space over any field has a symplectic basis indexed by
`Fin n ⊕ Fin n`, so the dimension of the space is even. The proof only uses field arithmetic:
pick `e` and `f` with `B e f = 1`, pass to the orthogonal complement of their span, on which the
restricted form is again nondegenerate, and use induction on the dimension.

## Main declarations

* `LinearMap.BilinForm.IsSymplecticBasis`: the predicate that a basis indexed by `ι ⊕ ι` is
  symplectic for a bilinear form.
* `LinearMap.BilinForm.IsSymplecticBasis.apply_inl`, `.apply_inr`: pairing a vector with a
  symplectic basis vector reads off one of its coordinates.
* `LinearMap.BilinForm.standardSymplecticForm`: the standard alternating form `∑ᵢ (eᵢ* ∧ fᵢ*)`
  attached to a basis indexed by `ι ⊕ ι`; `isSymplecticBasis_iff_eq_standardSymplecticForm` says
  that an alternating form has `b` as a symplectic basis exactly when it equals this form.
* `LinearMap.BilinForm.exists_isSymplecticBasis`: every nondegenerate alternating form on a
  finite-dimensional vector space has a symplectic basis; `IsAlt.even_finrank` and
  `exists_isSymplecticBasis_of_finrank_eq` derive the parity of the dimension and a symplectic
  basis indexed by `Fin n ⊕ Fin n` whenever the dimension is `2 * n`; `symplecticBasis` is a
  chosen one.
* `LinearMap.BilinForm.IsSymplecticBasis.toMatrix_eq`: the matrix of `B` in a symplectic basis is
  `-Matrix.J ι R`.
* `LinearMap.BilinForm.IsAlt.nondegenerate_of_finrank_eq_two`: a nonzero alternating form on a
  two-dimensional space is nondegenerate.
* `LinearMap.BilinForm.IsTotallyIsotropic`, `IsCoisotropic`, `IsLagrangian`: submodules `W` with
  `W ≤ Wᗮ`, `Wᗮ ≤ W` and `Wᗮ = W` respectively, where `Wᗮ` is `B.orthogonal W`.
* `LinearMap.BilinForm.IsTotallyIsotropic.two_mul_finrank_le` and
  `isLagrangian_iff_isTotallyIsotropic_and_two_mul_finrank_eq`: for a nondegenerate form, a
  totally isotropic subspace has at most half the dimension of the space, and a subspace is
  Lagrangian exactly when it is totally isotropic of half the dimension.
* `LinearMap.BilinForm.IsSymplecticBasis.orthogonal_span_image`: the orthogonal complement of the
  span of a set of symplectic basis vectors, and the resulting classification of such spans as
  totally isotropic, coisotropic, Lagrangian or symplectic.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 22:
  Example 22.2, Proposition 22.5 (c)–(e), Proposition 22.7, and the spans of symplectic basis
  vectors in Exercise 22.6 (in a general form).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Module Submodule
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

section CommRing

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}

/-- A basis `b` of `M` indexed by `ι ⊕ ι` is a *symplectic basis* for the bilinear form `B` if,
writing `eᵢ = b (inl i)` and `fᵢ = b (inr i)`, we have `B eᵢ eⱼ = 0` and `B fᵢ fⱼ = 0` for all
`i, j`, `B eᵢ fᵢ = 1` for all `i`, and `B eᵢ fⱼ = 0` for all `i ≠ j`.

The predicate is meant for alternating forms: it says nothing about the values `B fᵢ eⱼ`, so for
instance the symmetric form of a hyperbolic plane, with `B e f = B f e = 1` and
`B e e = B f f = 0`, also satisfies it. For an alternating form, `B fᵢ eⱼ = -δᵢⱼ` follows
(`inr_inl_self`, `inr_inl_of_ne`). -/
structure IsSymplecticBasis (B : BilinForm R M) (b : Basis (ι ⊕ ι) R M) : Prop where
  /-- The form vanishes on any two vectors `eᵢ`, `eⱼ`. -/
  inl_inl : ∀ i j, B (b (.inl i)) (b (.inl j)) = 0
  /-- The form vanishes on any two vectors `fᵢ`, `fⱼ`. -/
  inr_inr : ∀ i j, B (b (.inr i)) (b (.inr j)) = 0
  /-- The form takes the value `1` on each pair `eᵢ`, `fᵢ`. -/
  inl_inr_self : ∀ i, B (b (.inl i)) (b (.inr i)) = 1
  /-- The form vanishes on `eᵢ`, `fⱼ` when `i ≠ j`. -/
  inl_inr_of_ne : ∀ ⦃i j⦄, i ≠ j → B (b (.inl i)) (b (.inr j)) = 0

namespace IsSymplecticBasis

variable {b : Basis (ι ⊕ ι) R M}

/-- If `b` is a symplectic basis for `B`, with `eᵢ = b (inl i)` and `fⱼ = b (inr j)`, then
`B eᵢ fⱼ` is `1` when `i = j` and `0` otherwise. -/
theorem inl_inr [DecidableEq ι] (hb : B.IsSymplecticBasis b) (i j : ι) :
    B (b (.inl i)) (b (.inr j)) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact hb.inl_inr_self i
  · exact hb.inl_inr_of_ne h

/-- If `b` is a symplectic basis for an alternating form `B`, then `B fᵢ eᵢ = -1`, where
`eᵢ = b (inl i)` and `fᵢ = b (inr i)`. -/
theorem inr_inl_self (hb : B.IsSymplecticBasis b) (hB : B.IsAlt) (i : ι) :
    B (b (.inr i)) (b (.inl i)) = -1 := by
  rw [← hB.neg_eq, hb.inl_inr_self]

/-- If `b` is a symplectic basis for an alternating form `B` and `i ≠ j`, then `B fᵢ eⱼ = 0`,
where `eⱼ = b (inl j)` and `fᵢ = b (inr i)`. -/
theorem inr_inl_of_ne (hb : B.IsSymplecticBasis b) (hB : B.IsAlt) {i j : ι} (h : i ≠ j) :
    B (b (.inr i)) (b (.inl j)) = 0 := by
  rw [← hB.neg_eq, hb.inl_inr_of_ne h.symm, neg_zero]

/-- If `b` is a symplectic basis for `B`, then for every vector `v` and index `j`, the value
`B v fⱼ` (where `fⱼ = b (inr j)`) is the coordinate of `v` along `eⱼ = b (inl j)` in the basis
`b`. -/
theorem apply_inr (hb : B.IsSymplecticBasis b) (v : M) (j : ι) :
    B v (b (.inr j)) = b.repr v (.inl j) := by
  classical
  have h : B.flip (b (.inr j)) = b.coord (.inl j) := by
    refine b.ext fun s => ?_
    rcases s with i | i
    · by_cases hij : i = j
      · subst hij
        simp [hb.inl_inr_self]
      · simp [hb.inl_inr_of_ne hij, hij]
    · simp [hb.inr_inr]
  simpa using LinearMap.congr_fun h v

/-- If `b` is a symplectic basis for an alternating form `B`, then for every vector `v` and
index `j`, the value `B v eⱼ` (where `eⱼ = b (inl j)`) is minus the coordinate of `v` along
`fⱼ = b (inr j)` in the basis `b`. -/
theorem apply_inl (hb : B.IsSymplecticBasis b) (hB : B.IsAlt) (v : M) (j : ι) :
    B v (b (.inl j)) = -b.repr v (.inr j) := by
  classical
  have h : B.flip (b (.inl j)) = -b.coord (.inr j) := by
    refine b.ext fun s => ?_
    rcases s with i | i
    · simp [hb.inl_inl]
    · by_cases hij : i = j
      · subst hij
        simp [hb.inr_inl_self hB]
      · simp [hb.inr_inl_of_ne hB hij, hij]
  simpa using LinearMap.congr_fun h v

/-- If `b` is a symplectic basis for `B`, the coordinate of a vector `v` along `eⱼ = b (inl j)`
in the basis `b` is `B v fⱼ`, where `fⱼ = b (inr j)`. -/
theorem repr_inl (hb : B.IsSymplecticBasis b) (v : M) (j : ι) :
    b.repr v (.inl j) = B v (b (.inr j)) :=
  (hb.apply_inr v j).symm

/-- If `b` is a symplectic basis for an alternating form `B`, the coordinate of a vector `v`
along `fⱼ = b (inr j)` in the basis `b` is `-B v eⱼ`, where `eⱼ = b (inl j)`. -/
theorem repr_inr (hb : B.IsSymplecticBasis b) (hB : B.IsAlt) (v : M) (j : ι) :
    b.repr v (.inr j) = -B v (b (.inl j)) := by
  rw [hb.apply_inl hB, neg_neg]

/-- An alternating bilinear form that admits a symplectic basis is nondegenerate. -/
theorem nondegenerate (hb : B.IsSymplecticBasis b) (hB : B.IsAlt) : B.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hB.isRefl).mpr fun v hv => ?_
  have h : b.repr v = 0 := by
    ext (j | j)
    · simp [hb.repr_inl, hv]
    · simp [hb.repr_inr hB, hv]
  simpa using congrArg b.repr.symm h

end IsSymplecticBasis

section StandardForm

variable [Fintype ι]

/-- The *standard symplectic form* attached to a basis `b` of `M` indexed by `ι ⊕ ι`: writing
`xᵢ` and `yᵢ` for the coordinates of a vector along `b (inl i)` and `b (inr i)`, it sends
`(v, w)` to `∑ᵢ (xᵢ(v) yᵢ(w) - yᵢ(v) xᵢ(w))` (see `standardSymplecticForm_apply`). -/
noncomputable def standardSymplecticForm (b : Basis (ι ⊕ ι) R M) : BilinForm R M :=
  ∑ i, ((b.coord (.inl i)).smulRight (b.coord (.inr i)) -
    (b.coord (.inr i)).smulRight (b.coord (.inl i)))

/-- The value of the standard symplectic form of a basis `b` indexed by `ι ⊕ ι` on vectors
`v, w` is `∑ᵢ (xᵢ(v) yᵢ(w) - yᵢ(v) xᵢ(w))`, where `xᵢ` and `yᵢ` are the coordinates along
`b (inl i)` and `b (inr i)`. -/
theorem standardSymplecticForm_apply (b : Basis (ι ⊕ ι) R M) (v w : M) :
    standardSymplecticForm b v w =
      ∑ i, (b.repr v (.inl i) * b.repr w (.inr i) - b.repr v (.inr i) * b.repr w (.inl i)) := by
  simp [standardSymplecticForm, LinearMap.sum_apply]

/-- The standard symplectic form of a basis indexed by `ι ⊕ ι` is alternating. -/
theorem isAlt_standardSymplecticForm (b : Basis (ι ⊕ ι) R M) :
    (standardSymplecticForm b).IsAlt := by
  intro v
  simp [standardSymplecticForm_apply, mul_comm]

/-- A basis `b` indexed by `ι ⊕ ι` is a symplectic basis for its own standard symplectic
form. -/
theorem isSymplecticBasis_standardSymplecticForm (b : Basis (ι ⊕ ι) R M) :
    (standardSymplecticForm b).IsSymplecticBasis b := by
  classical
  exact
    { inl_inl := fun i j => by simp [standardSymplecticForm_apply]
      inr_inr := fun i j => by simp [standardSymplecticForm_apply]
      inl_inr_self := fun i => by simp [standardSymplecticForm_apply, Finsupp.single_apply]
      inl_inr_of_ne := fun i j h => by
        simp [standardSymplecticForm_apply, Finsupp.single_apply, Ne.symm h] }

/-- The standard symplectic form of a basis indexed by `ι ⊕ ι` is nondegenerate. -/
theorem nondegenerate_standardSymplecticForm (b : Basis (ι ⊕ ι) R M) :
    (standardSymplecticForm b).Nondegenerate :=
  (isSymplecticBasis_standardSymplecticForm b).nondegenerate (isAlt_standardSymplecticForm b)

/-- If a basis `b` indexed by `ι ⊕ ι` is symplectic for an alternating form `B`, then `B` is the
standard symplectic form of `b`. -/
theorem IsSymplecticBasis.eq_standardSymplecticForm {b : Basis (ι ⊕ ι) R M}
    (hb : B.IsSymplecticBasis b) (hB : B.IsAlt) : B = standardSymplecticForm b := by
  have hs := isSymplecticBasis_standardSymplecticForm b
  refine ext_basis b fun s t => ?_
  rcases t with j | j
  · rw [hb.apply_inl hB, hs.apply_inl (isAlt_standardSymplecticForm b)]
  · rw [hb.apply_inr, hs.apply_inr]

/-- A basis `b` indexed by `ι ⊕ ι` is symplectic for an alternating form `B` if and only if `B`
is the standard symplectic form of `b`. -/
theorem isSymplecticBasis_iff_eq_standardSymplecticForm (hB : B.IsAlt) (b : Basis (ι ⊕ ι) R M) :
    B.IsSymplecticBasis b ↔ B = standardSymplecticForm b :=
  ⟨fun hb => hb.eq_standardSymplecticForm hB,
    fun h => h ▸ isSymplecticBasis_standardSymplecticForm b⟩

/-- If `b` is a symplectic basis for an alternating form `B`, then for all vectors `v, w`,
`B v w = ∑ᵢ (xᵢ(v) yᵢ(w) - yᵢ(v) xᵢ(w))`, where `xᵢ` and `yᵢ` are the coordinates along
`b (inl i)` and `b (inr i)`. -/
theorem IsSymplecticBasis.apply_eq_sum {b : Basis (ι ⊕ ι) R M} (hb : B.IsSymplecticBasis b)
    (hB : B.IsAlt) (v w : M) :
    B v w =
      ∑ i, (b.repr v (.inl i) * b.repr w (.inr i) - b.repr v (.inr i) * b.repr w (.inl i)) := by
  rw [hb.eq_standardSymplecticForm hB, standardSymplecticForm_apply]

/-- If `b` is a symplectic basis for an alternating form `B`, the matrix of `B` in the basis `b`
is `-Matrix.J ι R`. The sign comes from the conventions: here `B eᵢ fᵢ = 1`, while Mathlib's
`Matrix.J ι R = fromBlocks 0 (-1) 1 0` has the entry `-1` in the position of `(eᵢ, fᵢ)`. -/
theorem IsSymplecticBasis.toMatrix_eq [DecidableEq ι] {b : Basis (ι ⊕ ι) R M}
    (hb : B.IsSymplecticBasis b) (hB : B.IsAlt) : BilinForm.toMatrix b B = -Matrix.J ι R := by
  ext (i | i) (j | j)
  · simp [BilinForm.toMatrix_apply, Matrix.J, hb.inl_inl]
  · simp [BilinForm.toMatrix_apply, Matrix.J, hb.inl_inr, Matrix.one_apply]
  · by_cases h : i = j
    · subst h
      simp [BilinForm.toMatrix_apply, Matrix.J, hb.inr_inl_self hB]
    · simp [BilinForm.toMatrix_apply, Matrix.J, hb.inr_inl_of_ne hB h, h]
  · simp [BilinForm.toMatrix_apply, Matrix.J, hb.inr_inr]

/-- The matrix of the standard symplectic form of a basis `b` indexed by `ι ⊕ ι`, in the basis
`b`, is `-Matrix.J ι R` (Mathlib's standard symplectic matrix has the opposite sign). -/
theorem toMatrix_standardSymplecticForm [DecidableEq ι] (b : Basis (ι ⊕ ι) R M) :
    BilinForm.toMatrix b (standardSymplecticForm b) = -Matrix.J ι R :=
  (isSymplecticBasis_standardSymplecticForm b).toMatrix_eq (isAlt_standardSymplecticForm b)

end StandardForm

/-! ### Isotropic, coisotropic and Lagrangian submodules -/

/-- A submodule `W` is *totally isotropic* for the bilinear form `B` if it is contained in its
orthogonal complement `B.orthogonal W`, that is, `B x y = 0` for all `x, y ∈ W`
(see `isTotallyIsotropic_iff`). In symplectic linear algebra such a subspace is called an
*isotropic subspace*; *totally isotropic* is the name in the language of quadratic forms. For a
nonzero submodule the condition implies that it contains a nonzero isotropic vector (so the
restriction is not anisotropic in the sense of `QuadraticMap.Anisotropic`), but not conversely;
for an alternating form every vector is isotropic.

Not to be confused with `QuadraticMap.IsTotallyIsotropic` (`Q x = 0` on the submodule): for the
quadratic map `Q = LinearMap.BilinMap.toQuadraticMap B`, `x ↦ B x x`, that condition follows from
this one and is equivalent to it when `B` is symmetric and
`2` is invertible, but it is strictly weaker in general; for an alternating form every submodule
is totally isotropic for `LinearMap.BilinMap.toQuadraticMap B`. -/
def IsTotallyIsotropic (B : BilinForm R M) (W : Submodule R M) : Prop :=
  W ≤ B.orthogonal W

/-- A submodule `W` is *coisotropic* for the bilinear form `B` if it contains its orthogonal
complement `B.orthogonal W`. -/
def IsCoisotropic (B : BilinForm R M) (W : Submodule R M) : Prop :=
  B.orthogonal W ≤ W

/-- A submodule `W` is *Lagrangian* for the bilinear form `B` if it equals its orthogonal
complement `B.orthogonal W`. -/
def IsLagrangian (B : BilinForm R M) (W : Submodule R M) : Prop :=
  B.orthogonal W = W

variable {W : Submodule R M}

/-- A submodule `W` is totally isotropic for `B` if and only if `B x y = 0` for all `x, y ∈ W`. -/
theorem isTotallyIsotropic_iff : B.IsTotallyIsotropic W ↔ ∀ x ∈ W, ∀ y ∈ W, B x y = 0 :=
  ⟨fun h x hx _ hy => h hy x hx, fun h y hy x hx => h x hx y hy⟩

/-- A submodule `W` is totally isotropic for `B` if and only if the restriction of `B` to `W` is the
zero form. -/
theorem isTotallyIsotropic_iff_restrict_eq_zero : B.IsTotallyIsotropic W ↔ B.restrict W = 0 := by
  rw [isTotallyIsotropic_iff]
  refine ⟨fun h => ?_, fun h x hx y hy => ?_⟩
  · ext x y
    exact h x x.2 y y.2
  · simpa using LinearMap.congr_fun₂ h ⟨x, hx⟩ ⟨y, hy⟩

/-- A submodule is Lagrangian for `B` if and only if it is totally isotropic and coisotropic. -/
theorem isLagrangian_iff_isTotallyIsotropic_and_isCoisotropic :
    B.IsLagrangian W ↔ B.IsTotallyIsotropic W ∧ B.IsCoisotropic W := by
  rw [IsLagrangian, le_antisymm_iff, and_comm]
  rfl

/-- A Lagrangian submodule is totally isotropic. -/
theorem IsLagrangian.isTotallyIsotropic (h : B.IsLagrangian W) : B.IsTotallyIsotropic W :=
  (isLagrangian_iff_isTotallyIsotropic_and_isCoisotropic.mp h).1

/-- A Lagrangian submodule is coisotropic. -/
theorem IsLagrangian.isCoisotropic (h : B.IsLagrangian W) : B.IsCoisotropic W :=
  (isLagrangian_iff_isTotallyIsotropic_and_isCoisotropic.mp h).2

/-! ### Spans of symplectic basis vectors and their classification -/

namespace IsSymplecticBasis

variable {b : Basis (ι ⊕ ι) R M}

/-- If `b` is a symplectic basis for an alternating form `B` and `s` is a set of indices, the
orthogonal complement of the span of `{b t | t ∈ s}` is the span of the vectors `b t` with
`Sum.swap t ∉ s`; here `Sum.swap` exchanges `inl i` and `inr i`. -/
theorem orthogonal_span_image (hb : B.IsSymplecticBasis b) (hB : B.IsAlt)
    (s : Set (ι ⊕ ι)) :
    B.orthogonal (span R (b '' s)) = span R (b '' (Sum.swap ⁻¹' s)ᶜ) := by
  ext x
  have hpair : ∀ t, B (b t) x = 0 ↔ b.repr x t.swap = 0 := by
    rintro (j | j)
    · rw [← hB.neg_eq, hb.apply_inl hB, neg_neg, Sum.swap_inl]
    · rw [← hB.neg_eq, hb.apply_inr, neg_eq_zero, Sum.swap_inr]
  change x ∈ (span R (b '' s)).orthogonalBilin B ↔ _
  rw [mem_orthogonalBilin_span, b.mem_span_image]
  constructor
  · intro h u hu hus
    have := (hpair u.swap).mp (h ⟨u.swap, hus, rfl⟩)
    rw [Sum.swap_swap] at this
    exact Finsupp.mem_support_iff.mp hu this
  · rintro h _ ⟨t, ht, rfl⟩
    rw [hpair]
    by_contra hne
    exact h (Finsupp.mem_support_iff.mpr hne) (by simpa [Sum.swap_swap] using ht)

section Nontrivial

variable [Nontrivial R]

private theorem span_image_le_span_image_iff (b : Basis (ι ⊕ ι) R M) {s t : Set (ι ⊕ ι)} :
    span R (b '' s) ≤ span R (b '' t) ↔ s ⊆ t := by
  refine ⟨fun h u hu => ?_, fun h => span_mono (Set.image_mono h)⟩
  have := b.mem_span_image.mp (h (subset_span ⟨u, hu, rfl⟩))
  simpa using this

/-- If `b` is a symplectic basis for an alternating form `B`, the span of `{b t | t ∈ s}` is
totally isotropic if and only if no index `t ∈ s` has its partner `Sum.swap t` in `s`. -/
theorem isTotallyIsotropic_span_image_iff (hb : B.IsSymplecticBasis b) (hB : B.IsAlt)
    (s : Set (ι ⊕ ι)) :
    B.IsTotallyIsotropic (span R (b '' s)) ↔ ∀ t ∈ s, t.swap ∉ s := by
  rw [IsTotallyIsotropic, hb.orthogonal_span_image hB, span_image_le_span_image_iff]
  rfl

/-- If `b` is a symplectic basis for an alternating form `B`, the span of `{b t | t ∈ s}` is
coisotropic if and only if every index `t` whose partner `Sum.swap t` is not in `s` lies
in `s`. -/
theorem isCoisotropic_span_image_iff (hb : B.IsSymplecticBasis b) (hB : B.IsAlt)
    (s : Set (ι ⊕ ι)) :
    B.IsCoisotropic (span R (b '' s)) ↔ ∀ t, t.swap ∉ s → t ∈ s := by
  rw [IsCoisotropic, hb.orthogonal_span_image hB, span_image_le_span_image_iff]
  rfl

/-- If `b` is a symplectic basis for an alternating form `B`, the span of `{b t | t ∈ s}` is
Lagrangian if and only if, for every index `t`, exactly one of `t` and its partner `Sum.swap t`
lies in `s`. -/
theorem isLagrangian_span_image_iff (hb : B.IsSymplecticBasis b) (hB : B.IsAlt)
    (s : Set (ι ⊕ ι)) :
    B.IsLagrangian (span R (b '' s)) ↔ ∀ t, t ∈ s ↔ t.swap ∉ s := by
  rw [isLagrangian_iff_isTotallyIsotropic_and_isCoisotropic,
    hb.isTotallyIsotropic_span_image_iff hB, hb.isCoisotropic_span_image_iff hB]
  exact ⟨fun ⟨h₁, h₂⟩ t => ⟨h₁ t, h₂ t⟩, fun h => ⟨fun t => (h t).1, fun t => (h t).2⟩⟩

/-- If `b` is a symplectic basis for an alternating form `B`, the span of the vectors
`b (inl i)`, `i ∈ ι`, is Lagrangian. -/
theorem isLagrangian_span_range_inl (hb : B.IsSymplecticBasis b) (hB : B.IsAlt) :
    B.IsLagrangian (span R (Set.range (b ∘ Sum.inl))) := by
  rw [Set.range_comp, hb.isLagrangian_span_image_iff hB]
  rintro (i | i) <;> simp

end Nontrivial

end IsSymplecticBasis

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V}

/-! ### Symplectic subspaces spanned by symplectic basis vectors -/

namespace IsSymplecticBasis

variable {ι : Type*} {b : Basis (ι ⊕ ι) K V}

/-- If `b` is a symplectic basis for an alternating form `B` on a finite-dimensional vector
space, the restriction of `B` to the span of `{b t | t ∈ s}` is nondegenerate if and only if `s`
contains the partner `Sum.swap t` of each of its indices `t`. -/
theorem restrict_span_image_nondegenerate_iff [FiniteDimensional K V]
    (hb : B.IsSymplecticBasis b) (hB : B.IsAlt)
    (s : Set (ι ⊕ ι)) :
    (B.restrict (span K (b '' s))).Nondegenerate ↔ ∀ t ∈ s, t.swap ∈ s := by
  rw [restrict_nondegenerate_iff_isCompl_orthogonal hB.isRefl,
    isCompl_orthogonal_iff_disjoint hB.isRefl, hb.orthogonal_span_image hB]
  constructor
  · intro h t ht
    by_contra hts
    have hmem : b t ∈ span K (b '' s) ⊓ span K (b '' (Sum.swap ⁻¹' s)ᶜ) :=
      ⟨subset_span ⟨t, ht, rfl⟩, subset_span ⟨t, hts, rfl⟩⟩
    rw [h.eq_bot, mem_bot] at hmem
    exact b.ne_zero t hmem
  · intro h
    refine b.linearIndependent.disjoint_span_image ?_
    rw [Set.disjoint_left]
    exact fun t ht hts => hts (h t ht)

end IsSymplecticBasis

/-! ### Existence of symplectic bases -/

/-- A family `v` indexed by `ι ⊕ ι` satisfying the relations of a symplectic basis for an
alternating form is linearly independent. -/
private theorem linearIndependent_of_symplectic_relations {ι : Type*} [Finite ι]
    (hB : B.IsAlt) (v : ι ⊕ ι → V)
    (h₁ : ∀ i j, B (v (.inl i)) (v (.inl j)) = 0) (h₂ : ∀ i j, B (v (.inr i)) (v (.inr j)) = 0)
    (h₃ : ∀ i, B (v (.inl i)) (v (.inr i)) = 1)
    (h₄ : ∀ i j, i ≠ j → B (v (.inl i)) (v (.inr j)) = 0) :
    LinearIndependent K v := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg s
  have key : ∀ t, ∑ s, g s * B (v s) (v t) = 0 := fun t => by
    simpa [map_sum, LinearMap.sum_apply] using congrArg (fun x => B x (v t)) hg
  rcases s with j | j
  · have h := key (.inr j)
    rw [Fintype.sum_sum_type] at h
    simp only [h₂, mul_zero, Finset.sum_const_zero, add_zero] at h
    rwa [Finset.sum_eq_single j (fun i _ hij => by rw [h₄ i j hij, mul_zero]) (by simp),
      h₃, mul_one] at h
  · have h := key (.inl j)
    rw [Fintype.sum_sum_type] at h
    simp only [h₁, mul_zero, Finset.sum_const_zero, zero_add] at h
    rwa [Finset.sum_eq_single j (fun i _ hij => by
        rw [← hB.neg_eq, h₄ j i (Ne.symm hij), neg_zero, mul_zero]) (by simp),
      ← hB.neg_eq, h₃, mul_neg, mul_one, neg_eq_zero] at h

/-- The existence of symplectic bases, by strong induction on the dimension. -/
private theorem exists_isSymplecticBasis_aux (d : ℕ) :
    ∀ (E : Type*) [AddCommGroup E] [Module K E] [FiniteDimensional K E] (φ : BilinForm K E),
      φ.IsAlt → φ.Nondegenerate → finrank K E = d →
      ∃ n, ∃ b : Basis (Fin n ⊕ Fin n) K E, φ.IsSymplecticBasis b := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro E _ _ _ φ hφ hN hd
  rcases subsingleton_or_nontrivial E with hV | hV
  · exact ⟨0, Basis.empty E, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩⟩
  -- Choose `e ≠ 0` and `f` with `φ e f = 1`.
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨w, hw⟩ : ∃ w, φ e w ≠ 0 := by
    by_contra! h
    exact he (hN.1 e h)
  set f := (φ e w)⁻¹ • w with hf
  have hef : φ e f = 1 := by simp [hf, hw]
  have hfe : φ f e = -1 := by rw [← hφ.neg_eq, hef]
  have hee : φ e e = 0 := hφ.self_eq_zero e
  have hff : φ f f = 0 := hφ.self_eq_zero f
  -- The plane `S` spanned by `e, f` and its orthogonal complement `T`.
  set S : Submodule K E := span K {e, f} with hS
  set T := φ.orthogonal S with hT
  have heS : e ∈ S := subset_span (by simp)
  have hfS : f ∈ S := subset_span (by simp)
  have hTS : ∀ t ∈ T, φ e t = 0 ∧ φ f t = 0 ∧ φ t e = 0 ∧ φ t f = 0 := fun t ht =>
    ⟨ht e heS, ht f hfS, hφ.isRefl _ _ (ht e heS), hφ.isRefl _ _ (ht f hfS)⟩
  have hdisj : Disjoint S T := by
    rw [Submodule.disjoint_def]
    intro x hxS hxT
    obtain ⟨a, c, rfl⟩ := mem_span_pair.mp hxS
    have h₁ := hxT e heS
    have h₂ := hxT f hfS
    simp only [map_add, map_smul, smul_eq_mul, hee, hef, hfe, hff, mul_zero, mul_one,
      mul_neg, zero_add, add_zero, neg_eq_zero] at h₁ h₂
    simp [h₁, h₂]
  have hcompl : IsCompl S T := (isCompl_orthogonal_iff_disjoint hφ.isRefl).mpr hdisj
  have hTT : φ.orthogonal T = S := orthogonal_orthogonal hN hφ.isRefl S
  have hTnd : (φ.restrict T).Nondegenerate :=
    (restrict_nondegenerate_iff_isCompl_orthogonal hφ.isRefl).mpr (hTT ▸ hcompl.symm)
  have hTalt : (φ.restrict T).IsAlt := fun x => hφ.self_eq_zero _
  have hTlt : finrank K T < d := by
    rw [← hd]
    refine Submodule.finrank_lt fun htop => ?_
    have := (hTS e (htop ▸ mem_top)).2.1
    rw [hfe] at this
    exact one_ne_zero (neg_eq_zero.mp this)
  obtain ⟨n, bT, hbT⟩ := ih _ hTlt T (φ.restrict T) hTalt hTnd rfl
  -- Dimension count.
  have hLI : LinearIndependent K ![e, f] := LinearIndependent.pair_iff.mpr fun a c hac => by
    have h₁ := congrArg (φ e) hac
    have h₂ := congrArg (φ f) hac
    simp only [map_add, map_smul, smul_eq_mul, hee, hef, hfe, hff, mul_zero, mul_one,
      mul_neg, zero_add, add_zero, neg_eq_zero, map_zero] at h₁ h₂
    exact ⟨h₂, h₁⟩
  have hS2 : finrank K S = 2 := by
    have := finrank_span_eq_card hLI
    rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at this
  have hT2 : finrank K T = n + n := by
    rw [finrank_eq_card_basis bT, Fintype.card_sum, Fintype.card_fin]
  have hdim := Submodule.finrank_add_eq_of_isCompl hcompl
  -- Glue `e, f` in front of the symplectic basis of `T`.
  set v : Fin (n + 1) ⊕ Fin (n + 1) → E :=
    Sum.elim (Fin.cons e fun i => (bT (.inl i) : E)) (Fin.cons f fun i => (bT (.inr i) : E))
    with hv
  have hT₁ : ∀ i j, φ (bT (.inl i) : E) (bT (.inl j)) = 0 := fun i j => by
    simpa using hbT.inl_inl i j
  have hT₂ : ∀ i j, φ (bT (.inr i) : E) (bT (.inr j)) = 0 := fun i j => by
    simpa using hbT.inr_inr i j
  have hT₃ : ∀ i, φ (bT (.inl i) : E) (bT (.inr i)) = 1 := fun i => by
    simpa using hbT.inl_inr_self i
  have hT₄ : ∀ i j, i ≠ j → φ (bT (.inl i) : E) (bT (.inr j)) = 0 := fun i j h => by
    simpa using hbT.inl_inr_of_ne h
  have hm : ∀ s, (bT s : E) ∈ T := fun s => (bT s).2
  have h₁ : ∀ i j, φ (v (.inl i)) (v (.inl j)) = 0 := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [hv, hee, (hTS _ (hm _)).1, (hTS _ (hm _)).2.2.1, hT₁]
  have h₂ : ∀ i j, φ (v (.inr i)) (v (.inr j)) = 0 := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [hv, hff, (hTS _ (hm _)).2.1, (hTS _ (hm _)).2.2.2, hT₂]
  have h₃ : ∀ i, φ (v (.inl i)) (v (.inr i)) = 1 := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [hv, hef, hT₃]
  have h₄ : ∀ i j, i ≠ j → φ (v (.inl i)) (v (.inr j)) = 0 := by
    intro i j hij
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact absurd rfl hij
    · simp [hv, (hTS _ (hm _)).1]
    · simp [hv, (hTS _ (hm _)).2.2.2]
    · simp only [ne_eq, Fin.succ_inj] at hij
      simp [hv, hT₄ _ _ hij]
  have hvLI : LinearIndependent K v :=
    linearIndependent_of_symplectic_relations hφ v h₁ h₂ h₃ h₄
  refine ⟨n + 1, basisOfLinearIndependentOfCardEqFinrank hvLI (by simp; omega), ?_⟩
  exact ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃, by simpa using h₄⟩

variable [FiniteDimensional K V]

/-- **Linear Darboux theorem.** Every nondegenerate alternating bilinear form `B` on a
finite-dimensional vector space `V` over a field has a symplectic basis: for some `n` there is a
basis `(e₀, …, eₙ₋₁, f₀, …, fₙ₋₁)` of `V`, indexed by `Fin n ⊕ Fin n`, with `B eᵢ eⱼ = 0`,
`B fᵢ fⱼ = 0` and `B eᵢ fⱼ = δᵢⱼ` for all `i, j`. -/
theorem exists_isSymplecticBasis (hB : B.IsAlt) (hN : B.Nondegenerate) :
    ∃ n, ∃ b : Basis (Fin n ⊕ Fin n) K V, B.IsSymplecticBasis b :=
  exists_isSymplecticBasis_aux _ V B hB hN rfl

/-- A finite-dimensional vector space over a field that carries a nondegenerate alternating
bilinear form has even dimension. -/
theorem IsAlt.even_finrank (hB : B.IsAlt) (hN : B.Nondegenerate) : Even (finrank K V) := by
  obtain ⟨n, b, -⟩ := exists_isSymplecticBasis hB hN
  exact ⟨n, by rw [finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin]⟩

/-- If `B` is a nondegenerate alternating bilinear form on a vector space `V` of dimension
`2 * n` over a field, then `B` has a symplectic basis indexed by `Fin n ⊕ Fin n`. -/
theorem exists_isSymplecticBasis_of_finrank_eq (hB : B.IsAlt) (hN : B.Nondegenerate) {n : ℕ}
    (hn : finrank K V = 2 * n) : ∃ b : Basis (Fin n ⊕ Fin n) K V, B.IsSymplecticBasis b := by
  obtain ⟨m, b, hb⟩ := exists_isSymplecticBasis hB hN
  have hm : m = n := by
    rw [finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin] at hn
    omega
  subst hm
  exact ⟨b, hb⟩

/-- A chosen symplectic basis of a finite-dimensional vector space `V` over a field for a
nondegenerate alternating bilinear form `B`, indexed by `Fin m ⊕ Fin m` where `m` is half the
dimension of `V` (see `isSymplecticBasis_symplecticBasis`). -/
noncomputable def symplecticBasis (hB : B.IsAlt) (hN : B.Nondegenerate) :
    Basis (Fin (finrank K V / 2) ⊕ Fin (finrank K V / 2)) K V :=
  (exists_isSymplecticBasis_of_finrank_eq hB hN
    (Nat.two_mul_div_two_of_even (IsAlt.even_finrank hB hN)).symm).choose

/-- The chosen basis `symplecticBasis hB hN` is a symplectic basis for the nondegenerate
alternating form `B`. -/
theorem isSymplecticBasis_symplecticBasis (hB : B.IsAlt) (hN : B.Nondegenerate) :
    B.IsSymplecticBasis (symplecticBasis hB hN) :=
  (exists_isSymplecticBasis_of_finrank_eq hB hN
    (Nat.two_mul_div_two_of_even (IsAlt.even_finrank hB hN)).symm).choose_spec

/-- A nonzero alternating bilinear form on a two-dimensional vector space over a field is
nondegenerate. -/
theorem IsAlt.nondegenerate_of_finrank_eq_two (hB : B.IsAlt) (hB₀ : B ≠ 0) (h : finrank K V = 2) :
    B.Nondegenerate := by
  let b := Module.finBasisOfFinrankEq K V h
  have h₁₀ : B (b 1) (b 0) = -B (b 0) (b 1) := (hB.neg_eq _ _).symm
  have hc : B (b 0) (b 1) ≠ 0 := by
    refine fun hc => hB₀ (ext_basis b fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [hB.self_eq_zero, hc, h₁₀]
  rw [nondegenerate_iff_det_ne_zero b, Matrix.det_fin_two]
  simp [BilinForm.toMatrix_apply, hB.self_eq_zero, h₁₀, hc]

/-! ### Dimension of totally isotropic and Lagrangian subspaces -/

variable {W : Submodule K V}

/-- For a nondegenerate reflexive bilinear form on a finite-dimensional vector space, a subspace
is coisotropic if and only if its orthogonal complement is totally isotropic. -/
theorem isCoisotropic_iff_isTotallyIsotropic_orthogonal (hN : B.Nondegenerate) (hR : B.IsRefl) :
    B.IsCoisotropic W ↔ B.IsTotallyIsotropic (B.orthogonal W) := by
  rw [IsCoisotropic, IsTotallyIsotropic, orthogonal_orthogonal hN hR]

/-- For a nondegenerate bilinear form on a finite-dimensional vector space `V`, twice the
dimension of a totally isotropic subspace is at most the dimension of `V`. -/
theorem IsTotallyIsotropic.two_mul_finrank_le (hN : B.Nondegenerate) (hW : B.IsTotallyIsotropic W) :
    2 * finrank K W ≤ finrank K V := by
  have h₁ := Submodule.finrank_mono hW
  have h₂ := finrank_orthogonal hN W
  have h₃ := Submodule.finrank_le W
  omega

/-- For a nondegenerate bilinear form on a finite-dimensional vector space `V`, the dimension of
`V` is at most twice the dimension of a coisotropic subspace. -/
theorem IsCoisotropic.finrank_le_two_mul (hN : B.Nondegenerate) (hW : B.IsCoisotropic W) :
    finrank K V ≤ 2 * finrank K W := by
  have h₁ := Submodule.finrank_mono hW
  have h₂ := finrank_orthogonal hN W
  have h₃ := Submodule.finrank_le W
  omega

/-- For a nondegenerate bilinear form on a finite-dimensional vector space `V`, a subspace `W` is
Lagrangian if and only if it is totally isotropic and twice its dimension is the dimension
of `V`. -/
theorem isLagrangian_iff_isTotallyIsotropic_and_two_mul_finrank_eq (hN : B.Nondegenerate) :
    B.IsLagrangian W ↔ B.IsTotallyIsotropic W ∧ 2 * finrank K W = finrank K V := by
  have h₂ := finrank_orthogonal hN W
  have h₃ := Submodule.finrank_le W
  refine ⟨fun h => ⟨h.isTotallyIsotropic, ?_⟩, fun ⟨hW, hdim⟩ => ?_⟩
  · have : finrank K (B.orthogonal W) = finrank K W := by rw [h]
    omega
  · exact (Submodule.eq_of_le_of_finrank_eq hW (by omega)).symm

end Field

end LinearMap.BilinForm
