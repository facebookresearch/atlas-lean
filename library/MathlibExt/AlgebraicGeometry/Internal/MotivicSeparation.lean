/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicPresentation

/-!
# Descent of the comparison to arbitrary infinite fields

Inside an algebraic closure of the common field, adjoin the algebraic constants to both
presentations at once. The independent coordinates stay independent and the compositum is
the same on both sides.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial IntermediateField

variable {k K H L σ : Type} [Field k] [Field K] [Field H] [Field L] [Algebra k K]
  {a : k} {s : k[X]} {m : ℕ} {x y t u : K} {z : σ → K}

/-- Existence of a generating family of the specified form. -/
def HasRaw (K : Type) [Field K] [Algebra k K] (a : k) (s : k[X]) (m : ℕ) : Prop :=
  ∃ (σ : Type) (x y t u : K) (z : σ → K), Raw a s m x y t u z

private theorem map_parameters [Algebra k L] (f : K →ₐ[k] L) (x t : K) (z : σ → K) :
    f ∘ parameters x t z = parameters (f x) (f t) (f ∘ z) := by
  funext j
  rcases j with _ | (_ | j) <;> rfl

/-- Transport a presentation along an isomorphism. -/
theorem HasRaw.equiv [Algebra k L] (h : HasRaw K a s m) (f : K ≃ₐ[k] L) : HasRaw L a s m := by
  obtain ⟨σ, x, y, t, u, z, h⟩ := h
  refine ⟨σ, f x, f y, f t, f u, f ∘ z, ?_, ?_, ?_, ?_⟩
  · have he := h.curve.map f.toAlgHom.toRingHom
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toAlgHom,
      AlgEquiv.commutes] using he
  · have he := congrArg f h.twist
    simp only [weight, map_add, map_mul, map_pow, map_sub, map_one, f.commutes,
      ← aeval_algHom_apply f] at he
    exact he
  · have hi := h.indep.map' (f := f.toAlgHom) f.injective
    rw [map_parameters] at hi
    exact hi
  · intro A hx hy ht hu hz
    have he := h.gen (A.comap f.toAlgHom) hx hy ht hu hz
    apply top_unique
    intro b _
    obtain ⟨c, rfl⟩ := f.surjective b
    exact (show c ∈ A.comap f.toAlgHom by rw [he]; trivial)

private theorem extend_constants [Algebra k H] [Algebra k L] [Algebra H L]
    [IsScalarTower k H L] [Algebra.IsAlgebraic k H] (f : K →ₐ[k] L)
    (hg : ∀ A : IntermediateField H L, (∀ z, f z ∈ A) → A = ⊤) (h : HasRaw K a s m) :
    HasRaw L (algebraMap k H a) (s.map (algebraMap k H)) m := by
  obtain ⟨σ, x, y, t, u, z, h⟩ := h
  refine ⟨σ, f x, f y, f t, f u, f ∘ z, ?_, ?_, ?_, ?_⟩
  · rw [← IsScalarTower.algebraMap_apply]
    have he := h.curve.map f.toRingHom
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f.commutes] at he
    exact he
  · rw [← IsScalarTower.algebraMap_apply, aeval_map_algebraMap]
    have he := congrArg f h.twist
    simp only [weight, map_add, map_mul, map_pow, map_sub, map_one, f.commutes,
      ← aeval_algHom_apply f] at he
    exact he
  · have hi := h.indep.map' (f := f) f.injective
    rw [map_parameters] at hi
    exact hi.extendScalars H
  · intro A hx hy ht hu hz
    have he := h.gen ((A.restrictScalars k).comap f) hx hy ht hu hz
    exact hg A (fun b => show b ∈ (A.restrictScalars k).comap f from he.symm ▸ mem_top)

private theorem with_closure (k K : Type) [Field k] [Field K] [Algebra k K] :
    ∃ (H L : Type) (_ : Field H) (_ : Field L) (_ : Algebra k H) (_ : Algebra k L)
      (_ : Algebra H L) (_ : IsScalarTower k H L) (_ : IsAlgClosed H)
      (_ : Algebra.IsAlgebraic k H) (f : K →ₐ[k] L),
      ∀ A : IntermediateField H L, (∀ z, f z ∈ A) → A = ⊤ := by
  let M := AlgebraicClosure K
  let H := algebraicClosure k M
  let i := IsScalarTower.toAlgHom k K M
  let L := IntermediateField.adjoin H (Set.range i)
  let f : K →ₐ[k] L := i.codRestrict (L.restrictScalars k).toSubalgebra
    (fun z => subset_adjoin H _ ⟨z, rfl⟩)
  refine ⟨H, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsAlgClosure.isAlgClosed k, inferInstance, f, ?_⟩
  intro A hA
  have hle : L ≤ A.map L.val := by
    apply adjoin_le_iff.mpr
    rw [Set.range_subset_iff]
    intro z
    exact ⟨f z, hA z, rfl⟩
  refine top_unique (fun z _ => ?_)
  obtain ⟨b, hb, he⟩ := hle z.property
  exact (show b = z from Subtype.ext he) ▸ hb

/-- For an infinite field `k` and `a ≠ 0` with elliptic `model a` and nonzero `c₄,c₆`, there exists
a simple twist `s` over `k` such that no extension field `K` of `k` admits both `HasRaw K a s 1`
and `HasRaw K a s 2`. -/
theorem separating_polynomial [Infinite k] (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    (h₄ : (model a).c₄ ≠ 0) (h₆ : (model a).c₆ ≠ 0) :
    ∃ s : k[X], SimpleTwist s ∧ ∀ (K : Type) [_f : Field K] [_a : Algebra k K],
      HasRaw K a s 1 → HasRaw K a s 2 → False := by
  suffices ∃ s : k[X], SimpleTwist s ∧ ∀ (H L : Type) [_h : Field H] [_l : Field L]
      [_a : Algebra k H] [_b : Algebra H L] [_c : IsAlgClosed H],
      let i := algebraMap k H
      ∀ (A B : IntermediateField H L), Presentation (i a) (s.map i) 1 A →
        Presentation (i a) (s.map i) 2 B → False by
    obtain ⟨s, hs, h⟩ := this
    refine ⟨s, hs, ?_⟩
    intro K _ _ hx hy
    obtain ⟨H, L, _, _, _, _, _, _, _, _, f, hf⟩ := with_closure k K
    obtain ⟨_, _, _, _, _, _, h₁⟩ := extend_constants f hf hx
    obtain ⟨_, _, _, _, _, _, h₂⟩ := extend_constants f hf hy
    have ha' := (_root_.map_ne_zero (algebraMap k H)).mpr ha
    obtain ⟨A, hA⟩ := h₁.presentation ha' hs.map
    obtain ⟨B, hB⟩ := h₂.presentation ha' hs.map
    exact h H L A B hA hB
  have hc (H : Type) [Field H] [Algebra k H] : let i := algebraMap k H
      i a ≠ 0 ∧ (model (i a)).IsElliptic ∧ (model (i a)).c₄ ≠ 0 ∧ (model (i a)).c₆ ≠ 0 := by
    intro i
    refine ⟨(_root_.map_ne_zero i).mpr ha, elliptic_map_model i hΔ, ?_, ?_⟩
    · rw [← map_model, WeierstrassCurve.map_c₄]; exact (_root_.map_ne_zero _).mpr h₄
    · rw [← map_model, WeierstrassCurve.map_c₆]; exact (_root_.map_ne_zero _).mpr h₆
  by_cases h₅ : (5 : k) = 0
  · refine ⟨X ^ 4 + X, wild_simple k, ?_⟩
    intro H L _ _ _ _ _ i A B hA hB
    have hp : CharP H 5 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr
      (by simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using congrArg i h₅)
    obtain ⟨h₁, h₂, h₃, h₄'⟩ := hc H
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X] at hA hB
    exact no_wild_presentation h₁ h₂ h₃ h₄' hA hB
  · obtain ⟨r, hr, hz, hs⟩ := choose_four k
    refine ⟨Lagrange.nodal Finset.univ r, hs, ?_⟩
    intro H L _ _ _ _ _ i A B hA hB
    have hp : (5 : H) ≠ 0 := by simpa only [map_ofNat, map_zero] using i.injective.ne h₅
    have he : (Lagrange.nodal Finset.univ r).map i = Lagrange.nodal Finset.univ (i ∘ r) := by
      simp only [Lagrange.nodal, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
        map_C, Function.comp_apply]
    obtain ⟨h₁, h₂, h₃, h₄'⟩ := hc H
    rw [he] at hA hB
    exact no_tame_presentation h₁ h₂ h₃ h₄' hp (i.injective.comp hr)
      (by rw [Function.comp_apply, hz, map_zero]) hA hB

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
