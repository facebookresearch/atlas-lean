/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.TestRings
public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.Spectrum

/-!
# Affinoid perfectoid test objects over two points with the same image

Let `Z₁` and `Z₂` be affinoid perfectoid pairs of characteristic `p` with morphisms to a third one
`X`. Consider valuations on the rings of `Z₁` and `Z₂` which are at most `1` on the plus rings,
which induce on the ring of `X` the order relation of one valuation, and for which a topologically
nilpotent unit of the ring of `X` lying in its plus ring has value less than `1`. They are dominated
by a common affinoid perfectoid pair of characteristic `p` over `X` (`exists_test_object`).
-/

@[expose] public noncomputable section

open Topology NNReal CategoryTheory

namespace MathlibExt.AlgebraicGeometry.PerfectoidVDescent

open MathlibExt.RingTheory.CompleteHuberPairModels

/-- An integral element over a subring with an inverse in that subring lies in the subring. -/
private theorem mem_of_isIntegral_of_mul_eq_one {C : Type*} [CommRing C] {D : Subring C} {x y : C}
    (hx : IsIntegral D x) (hy : y ∈ D) (hyx : y * x = 1) : x ∈ D := by
  obtain ⟨P, hP, hPx⟩ := hx
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one,
    one_mul] at hPx
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · rw [h0, Finset.sum_range_zero, pow_zero, zero_add] at hPx
    have : x = 0 := by rw [← mul_one x, hPx, mul_zero]
    rw [this]
    exact D.zero_mem
  · obtain ⟨d, hd⟩ : ∃ d, P.natDegree = d + 1 := ⟨P.natDegree - 1, by omega⟩
    rw [hd] at hPx
    have h1 : x = -∑ i ∈ Finset.range (d + 1), algebraMap D C (P.coeff i) * y ^ (d - i) := by
      have h2 : y ^ d * x ^ (d + 1) = x := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, hyx, one_pow, one_mul]
      have h3 : ∀ i ∈ Finset.range (d + 1), y ^ d * (algebraMap D C (P.coeff i) * x ^ i) =
          algebraMap D C (P.coeff i) * y ^ (d - i) := by
        intro i hi
        have hi' : i ≤ d := by have := Finset.mem_range.1 hi; omega
        have h4 : y ^ d = y ^ (d - i) * y ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
        rw [h4]
        calc y ^ (d - i) * y ^ i * (algebraMap D C (P.coeff i) * x ^ i) =
            algebraMap D C (P.coeff i) * y ^ (d - i) * (y * x) ^ i := by rw [mul_pow]; ring
          _ = _ := by rw [hyx, one_pow, mul_one]
      have h5 := congrArg (fun z ↦ y ^ d * z) hPx
      simp only [mul_add, mul_zero, Finset.mul_sum] at h5
      rw [Finset.sum_congr rfl h3, h2] at h5
      exact eq_neg_of_add_eq_zero_right h5
    rw [h1]
    exact D.neg_mem (D.sum_mem fun i _ ↦ D.mul_mem (P.coeff i).2 (D.pow_mem hy _))

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {X Z₁ Z₂ : CharPPerfectoidPair p} (h₁ : Z₁ ⟶ X) (h₂ : Z₂ ⟶ X)
  {Γ₀ Γ₁ Γ₂ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]

/-- Let `h₁ : Z₁ ⟶ X` and `h₂ : Z₂ ⟶ X` be morphisms of affinoid perfectoid pairs of characteristic
`p`, and let `t` be a topologically nilpotent unit of the ring of `X` lying in its plus ring. Let
`w₀`, `w₁`, `w₂` be valuations on the rings of `X`, `Z₁`, `Z₂` such that `w₁` and `w₂` induce the
order relation of `w₀`, such that `w₀ t < 1`, and such that `w₁` and `w₂` are at most `1` on the
plus rings. Then there are an affinoid perfectoid pair `W` of characteristic `p` and morphisms
`k₁ : W ⟶ Z₁` and `k₂ : W ⟶ Z₂` with `k₁ ≫ h₁ = k₂ ≫ h₂` and the following properties, where
elements are pulled back along the morphisms. If `w₁ a ≤ w₁ b`, then the pullback of `a` to `W` is
the product of the pullback of `b` and an element of the plus ring of `W`, and similarly for `w₂`.
If the pullback of `a` along `k₁` lies in the plus ring of `W`, then `w₁ a ≤ 1`. If `α` and `β` have
the same pullback to `W`, then for every natural number `n` there are elements `a` and `s` of the
ring of `X` with `w₀ s ≠ 0`, `w₁ (s * α - a) ≤ w₁ (t ^ n * s)` and
`w₂ (s * β - a) ≤ w₂ (t ^ n * s)`. -/
theorem exists_test_object {t : X.ring} (htX : t ∈ X.plus) (hu : IsUnit t)
    (hn : IsTopologicallyNilpotent t) (w₀ : Valuation X.ring Γ₀) (w₁ : Valuation Z₁.ring Γ₁)
    (w₂ : Valuation Z₂.ring Γ₂) (e₁ : ∀ a b, w₁ (h₁.hom a) ≤ w₁ (h₁.hom b) ↔ w₀ a ≤ w₀ b)
    (e₂ : ∀ a b, w₂ (h₂.hom a) ≤ w₂ (h₂.hom b) ↔ w₀ a ≤ w₀ b) (ht : w₀ t < 1)
    (hw₁ : ∀ a ∈ Z₁.plus, w₁ a ≤ 1) (hw₂ : ∀ a ∈ Z₂.plus, w₂ a ≤ 1) :
    ∃ (W : CharPPerfectoidPair p) (k₁ : W ⟶ Z₁) (k₂ : W ⟶ Z₂), k₁ ≫ h₁ = k₂ ≫ h₂ ∧
      (∀ a b, w₁ a ≤ w₁ b → ∃ d ∈ W.plus, k₁.hom a = k₁.hom b * d) ∧
      (∀ a b, w₂ a ≤ w₂ b → ∃ d ∈ W.plus, k₂.hom a = k₂.hom b * d) ∧
      (∀ a, k₁.hom a ∈ W.plus → w₁ a ≤ 1) ∧
      ∀ α β, k₁.hom α = k₂.hom β → ∀ n : ℕ, ∃ a s, w₀ s ≠ 0 ∧
        w₁ (h₁.hom s * α - h₁.hom a) ≤ w₁ (h₁.hom (t ^ n * s)) ∧
          w₂ (h₂.hom s * β - h₂.hom a) ≤ w₂ (h₂.hom (t ^ n * s)) := by
  have hn₁ := hn.map h₁.continuous
  have hn₂ := hn.map h₂.continuous
  have HX := isPerfectTate_plus htX hu hn
  have H₁ := isPerfectTate_plus (h₁.plus t htX) (hu.map h₁.hom) hn₁
  have H₂ := isPerfectTate_plus (h₂.plus t htX) (hu.map h₂.hom) hn₂
  obtain ⟨T, _, D, G₁, G₂, hcomm, H, hne, hG₁, hG₂, hGD, hdesc⟩ :=
    exists_test_ring w₀ w₁ w₂ h₁.hom h₂.hom e₁ e₂ HX.char HX.perfect H₁.perfect H₂.perfect t hu ht
      (fun a ↦ (exists_pow_mul_mem_plus hn₁ a).imp fun _ hm ↦ hw₁ _ hm)
      (fun a ↦ (exists_pow_mul_mem_plus hn₂ a).imp fun _ hm ↦ hw₂ _ hm)
  have hG₁D : ∀ a, w₁ a ≤ 1 → G₁ a ∈ D := fun a ha ↦ by
    obtain ⟨d, hd, h⟩ := hG₁ a 1 (by rwa [map_one])
    rwa [h, map_one, one_mul]
  have hG₂D : ∀ a, w₂ a ≤ 1 → G₂ a ∈ D := fun a ha ↦ by
    obtain ⟨d, hd, h⟩ := hG₂ a 1 (by rwa [map_one])
    rwa [h, map_one, one_mul]
  have hG₂t : G₂ (h₂.hom t) = G₁ (h₁.hom t) := (hcomm t).symm
  let k₁ : RingMap Z₁.toHuberPair (completedPair H hne).toHuberPair :=
    ringMapOfBounded (hu.map h₁.hom) hn₁ ((toPair H hne).comp G₁)
      (fun a ha ↦ toPair_mem_plus H hne (hG₁D a (hw₁ a ha))) (isTopologicallyNilpotent_toPair H hne)
  let k₂ : RingMap Z₂.toHuberPair (completedPair H hne).toHuberPair :=
    ringMapOfBounded (hu.map h₂.hom) hn₂ ((toPair H hne).comp G₂)
      (fun a ha ↦ toPair_mem_plus H hne (hG₂D a (hw₂ a ha))) (by
        rw [RingHom.comp_apply, hG₂t]
        exact isTopologicallyNilpotent_toPair H hne)
  refine ⟨completedPair H hne, k₁, k₂, ?_, fun a b hab ↦ ?_, fun a b hab ↦ ?_, fun a ha ↦ ?_,
    fun α β hαβ n ↦ ?_⟩
  · apply RingMap.ext
    ext a
    exact congrArg (toPair H hne) (hcomm a)
  · obtain ⟨d, hd, h⟩ := hG₁ a b hab
    refine ⟨toPair H hne d, toPair_mem_plus H hne hd, ?_⟩
    change toPair H hne (G₁ a) = toPair H hne (G₁ b) * toPair H hne d
    rw [h, map_mul]
  · obtain ⟨d, hd, h⟩ := hG₂ a b hab
    refine ⟨toPair H hne d, toPair_mem_plus H hne hd, ?_⟩
    change toPair H hne (G₂ a) = toPair H hne (G₂ b) * toPair H hne d
    rw [h, map_mul]
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨d, hd, h⟩ := hG₁ 1 a (by rw [map_one]; exact hlt.le)
    have h1 : toCompletion H d * toCompletion H (G₁ a) = 1 := by
      rw [← map_mul, mul_comm, ← h, map_one, map_one]
    have h2 : toCompletion H (G₁ a) ∈ hatSubring H :=
      mem_of_isIntegral_of_mul_eq_one (D := hatSubring H) ha (toCompletion_mem_hatSubring H hd) h1
    have h3 := mem_scaled_of_toCompletion H (n := 0) (a := G₁ a)
      ⟨_, h2, by simp⟩
    obtain ⟨d', hd', h4⟩ := h3
    refine absurd (hGD a ?_) (not_le.2 hlt)
    have h5 : d' = G₁ a := by simpa using h4
    rwa [← h5]
  · have h1 : toPair H hne (G₁ α - G₂ β) = toPair H hne (G₁ (h₁.hom t)) ^ (n + 1) * 0 := by
      rw [mul_zero, map_sub, sub_eq_zero]
      exact hαβ
    obtain ⟨d, hd, h2⟩ := exists_eq_of_toPair H hne (Subring.zero_mem _) h1
    refine hdesc α β n ⟨d, hd, ?_⟩
    refine H.t_unit.mul_left_cancel ?_
    rw [← h2, pow_succ']
    ring

end

end MathlibExt.AlgebraicGeometry.PerfectoidVDescent
