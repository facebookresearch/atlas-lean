/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicWildSurface

/-!
# Independent coordinates of the surface fields

In `Raw a s m x y t u z` the first coordinate, the parameter and the free variables are
independent. When `a ≠ 0` and `SimpleTwist s`, the two remaining coordinates are algebraic over
`k⟮x,t⟯`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial IntermediateField Elliptic

variable {k K F σ : Type} [Field k] [Field K] [Field F] [Algebra k K]
  {a : k} {s : k[X]} {m : ℕ} {x y t u : K} {z : σ → K}

/-- The two independent surface coordinates followed by the free coordinates. -/
def parameters {A : Type} (x t : A) (z : σ → A) : Option (Option σ) → A
  | none => x
  | some none => t
  | some (some i) => z i

/-- Equations and independence for a field-valued generic point of a stabilised twist. -/
structure Raw (a : k) (s : k[X]) (m : ℕ) (x y t u : K) (z : σ → K) : Prop where
  /-- The cubic equation. -/
  curve : OnModel (algebraMap k K a) x y
  /-- The normalised twist equation. -/
  twist : weight (algebraMap k K a) x y = algebraMap k K a * (aeval t s ^ m * u ^ 5)
  /-- Independent parameters. -/
  indep : AlgebraicIndependent k (parameters x t z)
  /-- All coordinates together generate the field. -/
  gen : ∀ L : IntermediateField k K, x ∈ L → y ∈ L → t ∈ L → u ∈ L → (∀ j, z j ∈ L) → L = ⊤

/-- Polynomial coordinates of the remaining independent variables stay independent over
both surface parameters. -/
theorem independent_extra (h : AlgebraicIndependent k (parameters x t z)) :
    AlgebraicIndependent k⟮x, t⟯ z := by
  let S : Set (Option (Option σ)) := {none, some none}
  let v := parameters x t z
  let e : σ → ↥(Sᶜ : Set (Option (Option σ))) := fun j => ⟨some (some j), by simp [S]⟩
  have einj : Function.Injective e := fun i j hij =>
    Option.some.inj (Option.some.inj (congrArg Subtype.val hij))
  have h₁ : AlgebraicIndependent (Algebra.adjoin k (v '' S))
      (fun j : ↥(Sᶜ : Set (Option (Option σ))) => v j) :=
    ((AlgebraicIndependent.iff_adjoin_image S).mp h).2
  have h₂ : AlgebraicIndependent (Algebra.adjoin k (v '' S)) z := h₁.comp e einj
  have heq : v '' S = {x, t} := Set.image_pair v none (some none)
  rw [heq] at h₂
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr h₂

/-- A transcendence basis generating as a field gives a rational presentation. -/
theorem pure_of_basis (hz : AlgebraicIndependent k z)
    (hg : IntermediateField.adjoin k (Set.range z) = ⊤) : PureOver k K := by
  let R := MvPolynomial σ k
  let f : R →ₐ[k] K := MvPolynomial.aeval z
  have hi : Function.Injective f := algebraicIndependent_iff_injective_aeval.mp hz
  refine ⟨σ, f, ?_⟩
  intro alg
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hi
  let g : FractionRing R →ₐ[k] K := IsFractionRing.liftAlgHom hi
  have hf (p : R) : g (algebraMap R (FractionRing R) p) = f p := by
    unfold g; rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
  have hle : IntermediateField.adjoin k (Set.range z) ≤ g.fieldRange := by
    rw [adjoin_le_iff, Set.range_subset_iff]
    exact fun j => AlgHom.mem_fieldRange.mpr ⟨_, (hf (MvPolynomial.X j)).trans
      (MvPolynomial.aeval_X z j)⟩
  rw [hg] at hle
  apply IsFractionRing.of_field
  intro y
  obtain ⟨w, rfl⟩ := AlgHom.mem_fieldRange.mp (hle (show y ∈ ⊤ from mem_top))
  obtain ⟨p, q, _, hw⟩ := IsFractionRing.div_surjective R w
  refine ⟨p, q, ?_⟩
  change g w = f p / f q
  rw [← hw, map_div₀, hf, hf]

/-- The second coordinate is algebraic over any field containing the first and the parameter. -/
theorem second_algebraic {b x y : K} (F : IntermediateField k K)
    (hb : b ∈ F) (hx : x ∈ F) (he : OnModel b x y) : IsAlgebraic F y := by
  let a := (⟨b, hb⟩ : F)
  let t := (⟨x, hx⟩ : F)
  let p : F[X] := X ^ 2 + C ((1 + a) * t + a ^ 2) * X - C (t ^ 3 + a * t ^ 2)
  have hn : p ≠ 0 := by
    intro h
    have hh := congrArg (fun f : F[X] => f.coeff 2) h
    simp only [p, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_zero]
      at hh
    norm_num at hh
  refine ⟨p, hn, ?_⟩
  unfold p
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
  rw [add_mul, ← add_assoc]
  exact he

/-- For `Raw a s m x y t u z` with `a ≠ 0` and `SimpleTwist s`, both `y` and `u` are algebraic over
`k⟮x,t⟯`. -/
theorem Raw.algebraic (h : Raw a s m x y t u z) (ha : a ≠ 0) (hs : SimpleTwist s) :
    let F := k⟮x, t⟯
    y ∈ algebraicClosure F K ∧ u ∈ algebraicClosure F K := by
  intro F
  let L := algebraicClosure F K
  let b := algebraMap k K a
  have hx : x ∈ F := subset_adjoin k _ (by simp)
  have ht : t ∈ F := subset_adjoin k _ (by simp)
  have hy : y ∈ L := mem_algebraicClosure_iff.mpr
    (second_algebraic F (F.algebraMap_mem a) hx h.curve)
  have hF (r : K) (h : r ∈ F) : r ∈ L := L.algebraMap_mem (⟨r, h⟩ : F)
  have hb := hF _ (F.algebraMap_mem a)
  have hx' := hF _ hx
  have hw : weight b x y ∈ L := L.add_mem (L.mul_mem (L.add_mem hb hx')
    (L.add_mem (pow_mem hb 2) (L.mul_mem (L.sub_mem hb L.one_mem) hx')))
    (L.mul_mem (L.add_mem (L.add_mem L.one_mem hb) hx') hy)
  have hm (p : k[X]) : aeval t p ∈ F := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact F.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C]
      exact F.mul_mem (F.algebraMap_mem c) (pow_mem ht n)
  have htr : Transcendental k t := h.indep.transcendental (some none)
  have hn := (map_ne_zero_iff _ (transcendental_iff_injective.mp htr)).mpr hs.1.ne_zero
  have hb₀ : b ≠ 0 := (_root_.map_ne_zero _).mpr ha
  have hu : u ^ 5 ∈ L := by
    have he : weight b x y / (b * aeval t s ^ m) = u ^ 5 := by
      rw [show weight b x y = b * (aeval t s ^ m * u ^ 5) from h.twist, ← mul_assoc, mul_comm,
        mul_div_cancel_right₀ _ (mul_ne_zero hb₀ (pow_ne_zero _ hn))]
    rw [← he]
    exact L.div_mem hw (L.mul_mem hb (pow_mem (hF _ (hm s)) m))
  exact ⟨hy, mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow (by decide : 0 < 5) (mem_algebraicClosure_iff.mp hu))⟩

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
