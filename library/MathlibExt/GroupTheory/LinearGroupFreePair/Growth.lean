/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LinearGroupFreePair.Padic
public import MathlibExt.GroupTheory.LinearGroupFreePair.Span
import MathlibExt.GroupTheory.LinearGroupFreePair.Bounds
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic

/-!
# Expansion or roots of unity

A nonzero element of a countable field of characteristic zero that is
not a root of unity expands under a suitable complex or p-adic embedding.
Suppose also that the field is algebraically closed and a positive-
dimensional representation spans the matrix space and has indecomposable
paired image. Such an eigenvalue of a determinant-one rescaling then
gives a free pair in the original group.
-/

open Matrix IntermediateField

namespace MathlibExt.GroupTheory.LinearGroupFreePair

variable {K : Type} [Field K] [Countable K] [CharZero K] {x : K}

private theorem integral_embedding (hx : x ≠ 0) (hi : IsIntegral ℤ x)
    (hn : ¬ IsOfFinOrder x) : ∃ σ : K →+* ℂ, 1 < ‖σ x‖ := by
  let y := AdjoinSimple.gen ℚ x
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional (hi.tower_top (A := ℚ))
  have : NumberField ℚ⟮x⟯ := NumberField.mk
  have hy : y ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
  have hy' : IsIntegral ℤ y := (isIntegral_algebraMap_iff (B := K)).mp hi
  obtain ⟨σ, hσ⟩ : ∃ φ : ℚ⟮x⟯ →+* ℂ, 1 < ‖φ y‖ := by
    by_contra! hb
    obtain ⟨n, hp, he⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one ℚ⟮x⟯ ℂ hy hy' hb
    exact hn (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hp, congrArg Subtype.val he⟩)
  have hc : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.mp
    (Cardinal.mk_complex.symm ▸ Cardinal.aleph0_lt_continuum)
  obtain ⟨τ, hτ⟩ := extend_embedding K hc σ
  exact ⟨τ, (show τ x = σ y from hτ y).symm ▸ hσ⟩

/-- A nonzero element of a countable field of characteristic zero that
is not a root of unity expands in a normed field with compact unit balls
in subfields containing any prescribed finite set. -/
public theorem expanding_embedding (hx : x ≠ 0) (hn : ¬ IsOfFinOrder x) :
    ∃ (F : Type) (_ : NormedField F) (σ : K →+* F), CompactSubfields F ∧ 1 < ‖σ x‖ := by
  have hc : CompactSubfields ℂ := by
    intro s _
    refine ⟨⊤, Set.subset_univ _, ?_⟩
    simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : ℂ) 1
  by_cases ht : IsAlgebraic ℚ x
  · by_cases hi : IsIntegral ℤ x
    · obtain ⟨σ, hσ⟩ := integral_embedding hx hi hn
      exact ⟨ℂ, inferInstance, σ, hc, hσ⟩
    · obtain ⟨p, hp, σ, hσ⟩ := padic_embedding ht hi
      exact ⟨PadicAlgCl p, inferInstance, σ, compact_padic p, hσ⟩
  · obtain ⟨σ, hσ⟩ := transcendental_embedding ht
    exact ⟨ℂ, inferInstance, σ, hc, hσ⟩

/-- In positive dimension over a countable algebraically closed field of
characteristic zero, suppose a representation spans the matrix space and
its paired image is indecomposable under finite subspace covers. If the
group admits no free pair, every characteristic root of every nonzero
scalar multiple of a group matrix with determinant one after rescaling
is a root of unity. -/
public theorem Paired.torsion_roots [IsAlgClosed K] {G : Type} [Group G] {n : ℕ} [NeZero n]
    {ρ : G →* Mat n K} (hp : Paired ρ) (hs : Submodule.span K (Set.range ρ) = ⊤)
    (hf : ¬ ∃ f : Fin 2 → G, Function.Injective (FreeGroup.lift f))
    (g : G) {u : K} (hu : u ≠ 0) (hd : (u • ρ g).det = 1)
    (hr : x ∈ (u • ρ g).charpoly.roots) : IsOfFinOrder x := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [det_eq_prod_roots_charpoly, Multiset.prod_eq_zero hr] at hd
    exact zero_ne_one hd
  by_contra hn
  obtain ⟨F, hF, σ, hc, hσ⟩ := expanding_embedding hx hn
  let π : G →* Mat n F := σ.mapMatrix.toMonoidHom.comp ρ
  have he : σ.mapMatrix (u • ρ g) = σ u • π g :=
    Matrix.map_smulₛₗ σ σ u (map_mul σ u) _
  have hd' : (σ u • π g).det = 1 := by rw [← he, ← σ.map_det, hd, map_one]
  have hr' : Module.End.HasEigenvalue (σ u • π g).toLin' (σ x) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin', ← he,
      RingHom.mapMatrix_apply, charpoly_map]
    exact Polynomial.IsRoot.map σ ((Polynomial.mem_roots (charpoly_monic _).ne_zero).mp hr)
  obtain ⟨v, hv⟩ := hr'.exists_hasEigenvector
  exact hf (Separates.free_pair (hp.separates hs σ)
    (hc.expanding g ((map_ne_zero_iff σ σ.injective).mpr hu) hd' hσ hv.2 hv.apply_eq_smul))

end MathlibExt.GroupTheory.LinearGroupFreePair
