/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicPure

/-!
# Separation of the stabilised twists away from characteristic five

To compare presentations over algebraically closed `k` of characteristic other than five, take
`a ≠ 0` with elliptic `model a`, four distinct branch values and positive exponents coprime to
five. Each surface subfield then lies in the other by the purely transcendental extension test.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial IntermediateField Elliptic

variable {k K B : Type} [Field k] [Field B] [Field K] [Algebra k K]
  {a : k} {m : ℕ} {r : Fin 4 → k} {A S : IntermediateField k K}

/-- An unstabilised surface realising a twist, inside an extension by rational functions. -/
def Presentation (a : k) (s : k[X]) (m : ℕ) (A : IntermediateField k K) : Prop :=
  PureOver A K ∧ ∃ (i : CubicField a →ₐ[k] A) (t u : A), Surface i t u ∧
    Transcendental k⟮t⟯ (i (Xf (model a))) ∧ i (w a) = aeval t s ^ m * u ^ 5

private theorem superfield_infinite [Infinite k] (S : IntermediateField k K) : Infinite S :=
  Infinite.of_injective (algebraMap k S) (algebraMap k S).injective

attribute [local instance] superfield_infinite

/-- For infinite `k` and `PureOver S K`, if `u⁵ ∈ S` then `u ∈ S`. -/
theorem radical_mem [Infinite k] {u : K} (hs : PureOver S K) (hu : u ^ 5 ∈ S) : u ∈ S := by
  let c := (⟨u ^ 5, hu⟩ : S)
  have ha : IsAlgebraic S u := by
    refine ⟨X ^ 5 - C c, X_pow_sub_C_ne_zero (by decide) _, ?_⟩
    rw [map_sub, map_pow, aeval_X, aeval_C]; exact sub_self _
  obtain ⟨b, rfl⟩ := hs.scalar ha
  exact b.property

/-- For infinite `k`, elliptic `model a` and `PureOver S K`, the image of every `k`-embedding of
`CubicField a` into `K` lies in `S`. -/
theorem model_mem [Infinite k] (hΔ : (model a).IsElliptic) (hs : PureOver S K)
    (j : CubicField a →ₐ[k] K) : ∀ z, j z ∈ S := by
  have hxy := image_model j
  rw [IsScalarTower.algebraMap_apply k S K] at hxy
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hs.model (elliptic_map_model _ hΔ) hxy
  exact contains_model S j (by rw [hx]; exact x.property) (by rw [hy]; exact y.property)

/-- Over algebraically closed `k` of characteristic other than five, assume `a ≠ 0`, elliptic
`model a`, injective `r` and positive `m` coprime to five. If `A` has a presentation for the nodal
polynomial of `r` with exponent `m` and `PureOver S K`, then `A ≤ S`. -/
private theorem Presentation.le [IsAlgClosed k]
    (h : Presentation a (Lagrange.nodal Finset.univ r) m A)
    (hs : PureOver S K) (ha : a ≠ 0) (hΔ : (model a).IsElliptic) (h₅ : (5 : k) ≠ 0)
    (hr : Function.Injective r) (hm : Nat.Coprime 5 m) (hm' : 0 < m) : A ≤ S := by
  obtain ⟨_, i, t, u, hsurf, _, he⟩ := h
  let j := A.val.comp i
  have he' : j (w a) = four r (t : K) ^ m * (u : K) ^ 5 := by
    rw [← aeval_nodal_four]
    change A.val (i (w a)) = aeval (A.val t) _ ^ m * A.val u ^ 5
    rw [he, map_mul, map_pow, map_pow, aeval_algHom_apply]
  have hw := weighted_image ha hΔ j hm' he'
  have hj := model_mem hΔ hs j
  obtain ⟨b, hb⟩ := hs.parameter ha hΔ h₅ hr hm hw
  have ht : (t : K) ∈ S := by rw [hb]; exact b.property
  have hf : four r (t : K) ∈ S := prod_mem (fun l _ => S.sub_mem ht (S.algebraMap_mem _))
  have hu : (u : K) ∈ S := by
    apply radical_mem hs
    have hv : (u : K) ^ 5 = j (w a) / four r (t : K) ^ m := by
      rw [he', mul_div_cancel_left₀ _ (pow_ne_zero _ hw.2.1)]
    rw [hv]; exact S.div_mem (hj _) (pow_mem hf m)
  have hall := hsurf.generate (S.comap A.val) hj ht hu
  intro z hz
  exact (show (⟨z, hz⟩ : A) ∈ S.comap A.val by rw [hall]; trivial)

/-- Over an algebraically closed field of characteristic different from five, for `a ≠ 0`, elliptic
`model a` with nonzero `c₄,c₆`, and four distinct values starting at zero, no ambient field admits
both exponent-one and exponent-two presentations for the nodal polynomial of `r`. -/
theorem no_tame_presentation [IsAlgClosed k] (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    (h₄ : (model a).c₄ ≠ 0) (h₆ : (model a).c₆ ≠ 0) (h₅ : (5 : k) ≠ 0)
    (hr : Function.Injective r) (hr₀ : r 0 = 0)
    (h₁ : Presentation a (Lagrange.nodal Finset.univ r) 1 A)
    (h₂ : Presentation a (Lagrange.nodal Finset.univ r) 2 S) : False := by
  have hAS : A = S := le_antisymm (h₁.le h₂.1 ha hΔ h₅ hr (by decide) (by decide))
    (h₂.le h₁.1 ha hΔ h₅ hr (by decide) (by decide))
  subst S
  obtain ⟨_, i, t, u, hi, hti, hx⟩ := h₁
  obtain ⟨_, j, T, U, hj, hTj, hy⟩ := h₂
  rw [aeval_nodal_four, pow_one] at hx
  rw [aeval_nodal_four] at hy
  exact no_tame_surface ha hΔ h₄ h₆ h₅ hr hr₀ hi hj hti hTj hx hy

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
