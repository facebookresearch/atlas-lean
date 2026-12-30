/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicQuinticFactors
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Ideal.Height

/-!
# Parametrising hypersurfaces through their generic points

To embed a height-one residue field in a rational function field, it suffices to find
coordinates satisfying one nonzero equation and specialising back to the generic point.
A pair of fractions with a common numerator and denominator describes this specialisation.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal

variable {k R K L : Type} [Field k] [CommRing R] [Field K] [Field L]

/-- A common numerator and denominator satisfying the two cross-multiplication identities, with
nonzero specialised denominator. -/
def SpecPair (i : R →+* K) (j : R →+* L) (x : K) (y : L) : Prop :=
  ∃ a b, j b ≠ 0 ∧ x * i b = i a ∧ y * j b = j a

namespace SpecPair

variable {i : R →+* K} {j : R →+* L} {x x' : K} {y y' : L}

/-- Polynomial expressions specialise at every point. -/
theorem of_map (i : R →+* K) (j : R →+* L) (a : R) : SpecPair i j (i a) (j a) :=
  ⟨a, 1, by simp, by simp, by simp⟩

/-- Specialisation respects sums. -/
theorem add (h : SpecPair i j x y) (h' : SpecPair i j x' y') : SpecPair i j (x+x') (y+y') := by
  obtain ⟨a, b, hb, ha, hy⟩ := h
  obtain ⟨c, d, hd, hc, hy'⟩ := h'
  refine ⟨a*d+c*b, b*d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, ← ha, ← hc]; ring
  · rw [map_add, map_mul, map_mul, map_mul, ← hy, ← hy']; ring

/-- Specialisation respects products. -/
theorem mul (h : SpecPair i j x y) (h' : SpecPair i j x' y') : SpecPair i j (x*x') (y*y') := by
  obtain ⟨a, b, hb, ha, hy⟩ := h
  obtain ⟨c, d, hd, hc, hy'⟩ := h'
  refine ⟨a*c, b*d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_, ?_⟩
  · rw [map_mul, map_mul, ← ha, ← hc]; ring
  · rw [map_mul, map_mul, ← hy, ← hy']; ring

/-- Specialisation respects differences. -/
theorem sub (h : SpecPair i j x y) (h' : SpecPair i j x' y') : SpecPair i j (x-x') (y-y') := by
  simpa [sub_eq_add_neg] using h.add ((of_map i j (-1)).mul h')

/-- For injective `i`, a nonzero specialised value implies generic nonvanishing. -/
theorem ne_zero (h : SpecPair i j x y) (hi : Function.Injective i) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨a, b, hb, ha, he⟩ := h
  intro hx
  have ha₀ : a = 0 := hi (by rw [← ha, hx, zero_mul, map_zero])
  exact mul_ne_zero hy hb (by rw [he, ha₀, map_zero])

/-- For injective `i`, division is allowed when the specialised denominator is nonzero. -/
theorem div (h : SpecPair i j x y) (h' : SpecPair i j x' y') (hi : Function.Injective i)
    (hy : y' ≠ 0) : SpecPair i j (x/x') (y/y') := by
  have hx := h'.ne_zero hi hy
  rw [div_eq_mul_inv, div_eq_mul_inv]
  apply h.mul
  obtain ⟨a,b,hb,ha,he⟩ := h'
  exact ⟨b, a, by rw [← he]; exact mul_ne_zero hy hb,
    by rw [← ha, inv_mul_cancel_left₀ hx], by rw [← he, inv_mul_cancel_left₀ hy]⟩

/-- A simultaneous specialisation for a polynomial in the supplied coordinates. -/
private theorem aeval {σ : Type} [Algebra k R] [Algebra k K] [Algebra k L]
    {i : R →ₐ[k] K} {j : R →ₐ[k] L} {z : σ → K} {w : σ → L}
    (h : ∀ t, SpecPair i.toRingHom j.toRingHom (z t) (w t)) (p : MvPolynomial σ k) :
    SpecPair i.toRingHom j.toRingHom (MvPolynomial.aeval z p) (MvPolynomial.aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using of_map i.toRingHom j.toRingHom (algebraMap k R a)
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
  | mul_X p t hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact hp.mul (h t)

end SpecPair

open MvPolynomial

/-- A rational parametrisation specialising to the generic point embeds its residue field. -/
theorem residue_embedding_of_specialization {σ : Type} [Algebra k R] [Algebra k K]
    (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime] (ht : Q.height = 1)
    (i : R →ₐ[k] K) (hi : Function.Injective i) (j : R →ₐ[k] Q.ResidueField)
    (z : σ → K) (hz : ∀ t, SpecPair i.toRingHom j.toRingHom (z t)
      (algebraMap (MvPolynomial σ k) Q.ResidueField (X t)))
    (p : MvPolynomial σ k) (hp : p ≠ 0) (he : aeval z p = 0) :
    Nonempty (Q.ResidueField →ₐ[k] K) := by
  let M := MvPolynomial σ k
  let ρ : M →ₐ[k] Q.ResidueField := IsScalarTower.toAlgHom k M _
  let f : M →ₐ[k] K := aeval z
  have hρ : aeval (fun t : σ => ρ (X t)) = ρ := by ext; simp
  have hle : RingHom.ker f ≤ Q := by
    intro t htq
    by_contra hq
    have hspec := SpecPair.aeval (i := i) (j := j) (w := fun t : σ => ρ (X t)) hz t
    rw [hρ] at hspec
    exact hspec.ne_zero hi (mt Ideal.algebraMap_residueField_eq_zero.mp hq) htq
  have heq : RingHom.ker f = Q := by
    apply hle.eq_or_lt.resolve_right
    intro hlt
    have hp' : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
    have h₁ := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h₂ : 1 ≤ (RingHom.ker f).height := by
      rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
      intro hbot
      have hm : p ∈ RingHom.ker f := he
      rw [hbot] at hm
      exact hp hm
    rw [ht] at h₁
    have h₃ := (add_le_add_left h₂ 1).trans h₁
    exact absurd h₃ (by norm_num)
  let g := Ideal.Quotient.liftₐ Q f heq.ge
  have hgi : Function.Injective g := by
    intro x y he'
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← heq, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr he'
  exact ⟨IsFractionRing.liftAlgHom hgi⟩

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal
