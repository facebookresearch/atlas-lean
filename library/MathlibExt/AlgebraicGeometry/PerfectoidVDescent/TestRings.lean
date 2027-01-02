/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.ResidueFields

/-!
# Test rings over two valuations with the same restriction

Fix a prime `p`. Let `A₀`, `A₁` and `A₂` be commutative rings with `p = 0` in which every element
has exactly one `p`-th root, with homomorphisms from `A₀` to `A₁` and to `A₂`. Consider valuations
on the three rings such that those on `A₁` and `A₂` induce on `A₀` the order relation of the
valuation of `A₀`, and a unit `t` of `A₀` with value less than `1` such that every element of `A₁`
and every element of `A₂` has value at most `1` after multiplication by some power of the image of
`t`. Then `A₁` and `A₂` map to a common perfect Tate ring which dominates their valuations
(`exists_test_ring`).
-/

@[expose] public noncomputable section

open TensorProduct

namespace MathlibExt.AlgebraicGeometry.PerfectoidVDescent

universe u v₀ v₁ v₂

section
variable {p : ℕ} [hp : Fact p.Prime]

private theorem bijective_pow_valuationSubring {K : Type*} [Field K] (B : ValuationSubring K)
    (hK : Function.Bijective fun x : K ↦ x ^ p) : Function.Bijective fun x : B ↦ x ^ p := by
  constructor
  · intro x y hxy
    exact Subtype.ext (hK.1 (congrArg Subtype.val hxy))
  · intro x
    obtain ⟨y, hy⟩ := hK.2 (x : K)
    simp only at hy
    have hyB : y ∈ B := by
      rw [← ValuationSubring.valuation_le_one_iff]
      by_contra h
      have h1 := (ValuationSubring.valuation_le_one_iff B (x : K)).2 x.2
      rw [← hy, map_pow] at h1
      exact absurd h1 (not_le.2 (one_lt_pow₀ (not_le.1 h) hp.out.ne_zero))
    exact ⟨⟨y, hyB⟩, Subtype.ext hy⟩

private theorem val_eq_one_of_isUnit {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {b : v.valuationSubring} (hb : IsUnit b) : v (b : K) = 1 := by
  obtain ⟨c, hc⟩ := hb.exists_right_inv
  have h1 : v (b : K) * v (c : K) = 1 := by
    rw [← map_mul, show (b : K) * (c : K) = 1 from congrArg Subtype.val hc, map_one]
  have h2 : v (b : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 b.2
  have h3 : v (c : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 c.2
  refine le_antisymm h2 ?_
  rw [← h1]
  exact mul_le_of_le_one_right' h3

/-- Let `F` be a valued residue field of a valuation `w` on a commutative ring `A`, and let `G` be a
ring homomorphism from `A` to a commutative ring `T` which on the elements of value at most `1` is
given by a ring homomorphism `lam` from the valuation ring of `F`. Let `t : A` be such that `G t` is
a unit and every element of `A` has value at most `1` after multiplication by some power of `t`. If
`w a ≤ w b`, then `G a` is the product of `G b` and an element of the image of `lam`. -/
private theorem exists_eq_mul_of_le {A Γ T : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ]
    [CommRing T] {w : Valuation A Γ} (F : ValuedResidueField w) (lam : F.val.valuationSubring →+* T)
    (G : A →+* T) (hG : ∀ (a : A) (ha : F.map a ∈ F.val.valuationSubring), G a = lam ⟨_, ha⟩)
    {t : A} (ht : IsUnit (G t)) (hb : ∀ a, ∃ m : ℕ, w (t ^ m * a) ≤ 1) {a b : A}
    (hab : w a ≤ w b) : ∃ d, G a = G b * lam d := by
  have hmem : ∀ x : A, w x ≤ 1 → F.map x ∈ F.val.valuationSubring := fun x hx ↦
    (Valuation.mem_valuationSubring_iff _ _).2 (by rw [F.val_map]; exact hx)
  by_cases hb0 : F.map b = 0
  · have ha0 : F.map a = 0 := by
      rw [F.map_eq_zero_iff] at hb0 ⊢
      rw [hb0] at hab
      exact le_zero_iff.1 hab
    obtain ⟨m, hm⟩ := hb a
    refine ⟨0, ?_⟩
    rw [map_zero, mul_zero]
    apply (ht.pow m).mul_left_cancel
    rw [mul_zero, ← map_pow, ← map_mul, hG _ (hmem _ hm), ← map_zero lam]
    congr 1
    refine Subtype.ext ?_
    change F.map (t ^ m * a) = 0
    rw [map_mul, ha0, mul_zero]
  · have hd : F.map a / F.map b ∈ F.val.valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff, map_div₀, F.val_map, F.val_map]
      exact div_le_one_of_le₀ hab zero_le
    obtain ⟨m, hm⟩ := hb b
    have hm' : w (t ^ m * a) ≤ 1 := by
      rw [map_mul] at hm ⊢
      exact (mul_le_mul_right hab _).trans hm
    refine ⟨⟨_, hd⟩, ?_⟩
    apply (ht.pow m).mul_left_cancel
    rw [← mul_assoc, ← map_pow, ← map_mul, ← map_mul, hG _ (hmem _ hm), hG _ (hmem _ hm'),
      ← map_mul]
    congr 1
    refine Subtype.ext ?_
    change F.map (t ^ m * a) = F.map (t ^ m * b) * (F.map a / F.map b)
    rw [map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ hb0]

variable {A₀ A₁ A₂ : Type u} [CommRing A₀] [CommRing A₁] [CommRing A₂]
  {Γ₀ : Type v₀} {Γ₁ : Type v₁} {Γ₂ : Type v₂} [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]

/-- Let `p` be a prime. Let `f₁ : A₀ →+* A₁` and `f₂ : A₀ →+* A₂` be homomorphisms of commutative
rings with `p = 0` in which every element has exactly one `p`-th root, and let `w₀`, `w₁`, `w₂` be
valuations on these rings such that `w₁` and `w₂` induce on `A₀` the order relation of `w₀`. Let
`t : A₀` be a unit with `w₀ t < 1`, such that every element of `A₁` and every element of `A₂` has
value at most `1` after multiplication by some power of the image of `t`. Then there are a
commutative ring `T` with a subring `D`, and homomorphisms `G₁ : A₁ →+* T` and `G₂ : A₂ →+* T` which
agree on `A₀`, with the following properties, where `t` also denotes its images.
`IsPerfectTate p D t` holds, and `1` is not of the form `t * d` with `d ∈ D`. If `w₁ a ≤ w₁ b`, then
`G₁ a = G₁ b * d` for some `d ∈ D`, and similarly for `w₂` and `G₂`. If `G₁ a ∈ D`, then `w₁ a ≤ 1`.
If `G₁ α - G₂ β = t ^ n * d` with `d ∈ D` and a natural number `n`, then there are `a s : A₀` with
`w₀ s ≠ 0`, `w₁ (s * α - a) ≤ w₁ (t ^ n * s)` and `w₂ (s * β - a) ≤ w₂ (t ^ n * s)`. -/
theorem exists_test_ring (w₀ : Valuation A₀ Γ₀) (w₁ : Valuation A₁ Γ₁) (w₂ : Valuation A₂ Γ₂)
    (f₁ : A₀ →+* A₁) (f₂ : A₀ →+* A₂) (h₁ : ∀ a b, w₁ (f₁ a) ≤ w₁ (f₁ b) ↔ w₀ a ≤ w₀ b)
    (h₂ : ∀ a b, w₂ (f₂ a) ≤ w₂ (f₂ b) ↔ w₀ a ≤ w₀ b) (hchar : (p : A₀) = 0)
    (hA₀ : Function.Bijective fun a : A₀ ↦ a ^ p) (hA₁ : Function.Bijective fun a : A₁ ↦ a ^ p)
    (hA₂ : Function.Bijective fun a : A₂ ↦ a ^ p) (t : A₀) (hu : IsUnit t) (ht : w₀ t < 1)
    (hb₁ : ∀ a, ∃ m : ℕ, w₁ (f₁ t ^ m * a) ≤ 1) (hb₂ : ∀ a, ∃ m : ℕ, w₂ (f₂ t ^ m * a) ≤ 1) :
    ∃ (T : Type u) (_ : CommRing T) (D : Subring T) (G₁ : A₁ →+* T) (G₂ : A₂ →+* T),
      (∀ a, G₁ (f₁ a) = G₂ (f₂ a)) ∧ IsPerfectTate p D (G₁ (f₁ t)) ∧
      (1 : T) ∉ scaled D (G₁ (f₁ t)) 1 ∧ (∀ a b, w₁ a ≤ w₁ b → ∃ d ∈ D, G₁ a = G₁ b * d) ∧
      (∀ a b, w₂ a ≤ w₂ b → ∃ d ∈ D, G₂ a = G₂ b * d) ∧ (∀ a, G₁ a ∈ D → w₁ a ≤ 1) ∧
      ∀ (α : A₁) (β : A₂) (n : ℕ), (∃ d ∈ D, G₁ α - G₂ β = G₁ (f₁ t) ^ n * d) →
        ∃ a s, w₀ s ≠ 0 ∧ w₁ (f₁ s * α - f₁ a) ≤ w₁ (f₁ (t ^ n * s)) ∧
          w₂ (f₂ s * β - f₂ a) ≤ w₂ (f₂ (t ^ n * s)) := by
  -- the valued residue fields and their valuation rings
  let F₀ := valuedResidueField w₀
  let F₁ := valuedResidueField w₁
  let F₂ := valuedResidueField w₂
  obtain ⟨θ₁, hθ₁, hθ₁'⟩ := F₀.exists_map F₁ f₁ h₁
  obtain ⟨θ₂, hθ₂, hθ₂'⟩ := F₀.exists_map F₂ f₂ h₂
  let B₀ := F₀.val.valuationSubring
  let B₁ := F₁.val.valuationSubring
  let B₂ := F₂.val.valuationSubring
  let _ : Algebra B₀ B₁ := (valuationSubringMap B₀ B₁ θ₁ hθ₁').toAlgebra
  let _ : Algebra B₀ B₂ := (valuationSubringMap B₀ B₂ θ₂ hθ₂').toAlgebra
  have hff₁ : Module.FaithfullyFlat B₀ B₁ := faithfullyFlat_valuationSubringMap B₀ B₁ θ₁ hθ₁'
  have hff₂ : Module.FaithfullyFlat B₀ B₂ := faithfullyFlat_valuationSubringMap B₀ B₂ θ₂ hθ₂'
  have hchar₁ : (p : A₁) = 0 := by rw [← map_natCast f₁, hchar, map_zero]
  have hchar₂ : (p : A₂) = 0 := by rw [← map_natCast f₂, hchar, map_zero]
  have hcharB : (p : B₀) = 0 := Subtype.ext (by
    change ((p : B₀) : F₀.K) = 0
    push_cast
    rw [← map_natCast F₀.map, hchar, map_zero])
  let E := B₁ ⊗[B₀] B₂
  have hcharE : (p : E) = 0 := by rw [← map_natCast (algebraMap B₀ E), hcharB, map_zero]
  have hperfE : Function.Bijective fun a : E ↦ a ^ p :=
    bijective_pow_tensorProduct hcharB (bijective_pow_valuationSubring _ (F₀.perfect hchar hA₀))
      (bijective_pow_valuationSubring _ (F₁.perfect hchar₁ hA₁))
      (bijective_pow_valuationSubring _ (F₂.perfect hchar₂ hA₂))
  -- the pseudo-uniformizer
  have h10 : w₁ (f₁ t) < 1 := by
    rw [← map_one w₁, ← not_le, ← map_one f₁, h₁, map_one, not_le]; exact ht
  have h20 : w₂ (f₂ t) < 1 := by
    rw [← map_one w₂, ← not_le, ← map_one f₂, h₂, map_one, not_le]; exact ht
  let tB : B₀ := ⟨F₀.map t, (Valuation.mem_valuationSubring_iff _ _).2
    (by rw [F₀.val_map]; exact ht.le)⟩
  have htB0 : tB ≠ 0 := by
    intro h
    exact (hu.map F₀.map).ne_zero (congrArg Subtype.val h)
  let tE : E := algebraMap B₀ E tB
  have htf : ∀ x : E, tE * x = 0 → x = 0 := fun x hx ↦
    eq_zero_of_smul_tensorProduct htB0 (by rw [Algebra.smul_def]; exact hx)
  let loc : E →+* Localization.Away tE := algebraMap E (Localization.Away tE)
  have hinj : Function.Injective loc := fun x y h ↦ eq_of_algebraMap_eq htf h
  have H : IsPerfectTate p loc.range (loc tE) := isPerfectTate_localization tE hcharE hperfE
  -- the maps from the two rings
  let j₁ : w₁.integer →+* B₁ := (F₁.map.comp w₁.integer.subtype).codRestrict B₁.toSubring
    fun a ↦ (Valuation.mem_valuationSubring_iff _ _).2 (by
      change F₁.val (F₁.map (a : A₁)) ≤ 1
      rw [F₁.val_map]; exact a.2)
  let j₂ : w₂.integer →+* B₂ := (F₂.map.comp w₂.integer.subtype).codRestrict B₂.toSubring
    fun a ↦ (Valuation.mem_valuationSubring_iff _ _).2 (by
      change F₂.val (F₂.map (a : A₂)) ≤ 1
      rw [F₂.val_map]; exact a.2)
  let i₁ : B₁ →+* E := (Algebra.TensorProduct.includeLeft : B₁ →ₐ[B₀] E)
  let i₂ : B₂ →+* E := (Algebra.TensorProduct.includeRight : B₂ →ₐ[B₀] E)
  have hi : ∀ b : B₀, i₁ (algebraMap B₀ B₁ b) = i₂ (algebraMap B₀ B₂ b) := fun b ↦
    ((Algebra.TensorProduct.includeLeft : B₁ →ₐ[B₀] E).commutes b).trans
      ((Algebra.TensorProduct.includeRight : B₂ →ₐ[B₀] E).commutes b).symm
  have hi₁ : ∀ b : B₀, i₁ (algebraMap B₀ B₁ b) = algebraMap B₀ E b := fun b ↦
    (Algebra.TensorProduct.includeLeft : B₁ →ₐ[B₀] E).commutes b
  have hj₁ : ∀ (a : A₀) (ha : w₀ a ≤ 1) (ha' : w₁ (f₁ a) ≤ 1), j₁ ⟨f₁ a, ha'⟩ =
      algebraMap B₀ B₁ ⟨F₀.map a, (Valuation.mem_valuationSubring_iff _ _).2
        (by rw [F₀.val_map]; exact ha)⟩ := fun a ha ha' ↦ Subtype.ext (hθ₁ a).symm
  have hj₂ : ∀ (a : A₀) (ha : w₀ a ≤ 1) (ha' : w₂ (f₂ a) ≤ 1), j₂ ⟨f₂ a, ha'⟩ =
      algebraMap B₀ B₂ ⟨F₀.map a, (Valuation.mem_valuationSubring_iff _ _).2
        (by rw [F₀.val_map]; exact ha)⟩ := fun a ha ha' ↦ Subtype.ext (hθ₂ a).symm
  have ht₁ : i₁ (j₁ ⟨f₁ t, h10.le⟩) = tE := by rw [hj₁ t ht.le, hi₁]
  have ht₂ : i₂ (j₂ ⟨f₂ t, h20.le⟩) = tE := by rw [hj₂ t ht.le, ← hi, hi₁]
  have hut : IsUnit (loc tE) := IsLocalization.Away.algebraMap_isUnit tE
  obtain ⟨G₁, hG₁⟩ := exists_extension (D := w₁.integer) h10.le (hu.map f₁) hb₁
    ((loc.comp i₁).comp j₁) (by
      rw [RingHom.comp_apply, RingHom.comp_apply, ht₁]; exact hut)
  obtain ⟨G₂, hG₂⟩ := exists_extension (D := w₂.integer) h20.le (hu.map f₂) hb₂
    ((loc.comp i₂).comp j₂) (by
      rw [RingHom.comp_apply, RingHom.comp_apply, ht₂]; exact hut)
  have hG₁' : ∀ (a : A₁) (ha : w₁ a ≤ 1), G₁ a = loc (i₁ (j₁ ⟨a, ha⟩)) := fun a ha ↦ hG₁ a ha
  have hG₂' : ∀ (a : A₂) (ha : w₂ a ≤ 1), G₂ a = loc (i₂ (j₂ ⟨a, ha⟩)) := fun a ha ↦ hG₂ a ha
  have hG₁t : G₁ (f₁ t) = loc tE := by rw [hG₁' _ h10.le, ht₁]
  have hG₂t : G₂ (f₂ t) = loc tE := by rw [hG₂' _ h20.le, ht₂]
  have hcomm : ∀ a, G₁ (f₁ a) = G₂ (f₂ a) := by
    intro a
    obtain ⟨m, hm⟩ := hb₁ (f₁ a)
    have h3 : w₀ (t ^ m * a) ≤ 1 := by
      rw [← map_one w₀, ← h₁, map_one, map_one, map_mul, map_pow]; exact hm
    have h4 : w₂ (f₂ (t ^ m * a)) ≤ 1 := by
      rw [← map_one w₂, ← map_one f₂, h₂, map_one]; exact h3
    have h5 : w₁ (f₁ (t ^ m * a)) ≤ 1 := by rw [map_mul, map_pow]; exact hm
    have h6 : G₁ (f₁ (t ^ m * a)) = G₂ (f₂ (t ^ m * a)) := by
      rw [hG₁' _ h5, hG₂' _ h4, hj₁ _ h3, hj₂ _ h3, hi]
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hG₁t, hG₂t] at h6
    exact (hut.pow m).mul_left_cancel h6
  have hG₁'' : ∀ (a : A₁) (ha : F₁.map a ∈ F₁.val.valuationSubring),
      G₁ a = (loc.comp i₁) ⟨_, ha⟩ := fun a ha ↦
    hG₁' a (by rwa [Valuation.mem_valuationSubring_iff, F₁.val_map] at ha)
  have hG₂'' : ∀ (a : A₂) (ha : F₂.map a ∈ F₂.val.valuationSubring),
      G₂ a = (loc.comp i₂) ⟨_, ha⟩ := fun a ha ↦
    hG₂' a (by rwa [Valuation.mem_valuationSubring_iff, F₂.val_map] at ha)
  refine ⟨Localization.Away tE, inferInstance, loc.range, G₁, G₂, hcomm, ?_, ?_,
    fun a b hab ↦ ?_, fun a b hab ↦ ?_, ?_, ?_⟩
  · rw [hG₁t]; exact H
  · rw [hG₁t]
    rintro ⟨_, ⟨e, rfl⟩, he⟩
    have h1 : loc (tE * e) = loc 1 := by
      rw [map_mul, map_one, ← he, pow_one]; rfl
    have h2 : tB • e = 1 := (Algebra.smul_def (R := B₀) (A := E) tB e).trans (hinj h1)
    have h3 := val_eq_one_of_isUnit (isUnit_of_smul_eq_one_tensorProduct h2)
    rw [show ((tB : B₀) : F₀.K) = F₀.map t from rfl, F₀.val_map] at h3
    exact absurd h3 ht.ne
  · obtain ⟨d, hd⟩ := exists_eq_mul_of_le F₁ (loc.comp i₁) G₁ hG₁'' (by rw [hG₁t]; exact hut)
      hb₁ hab
    exact ⟨_, ⟨i₁ d, rfl⟩, hd⟩
  · obtain ⟨d, hd⟩ := exists_eq_mul_of_le F₂ (loc.comp i₂) G₂ hG₂'' (by rw [hG₂t]; exact hut)
      hb₂ hab
    exact ⟨_, ⟨i₂ d, rfl⟩, hd⟩
  · rintro a ⟨e, he⟩
    by_contra hlt
    rw [not_le] at hlt
    have hne : F₁.map a ≠ 0 := by
      intro h
      rw [F₁.map_eq_zero_iff] at h
      rw [h] at hlt
      exact absurd hlt (not_lt.2 zero_le)
    let β : B₁ := ⟨(F₁.map a)⁻¹, (Valuation.mem_valuationSubring_iff _ _).2 (by
      rw [map_inv₀, F₁.val_map]
      exact inv_le_one_of_one_le₀ hlt.le)⟩
    obtain ⟨m, hm⟩ := hb₁ a
    have hm' : w₁ (f₁ t ^ m) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le h10.le
    have h1 : loc (i₁ β) * G₁ (f₁ t ^ m * a) = G₁ (f₁ t ^ m) := by
      rw [hG₁' _ hm, hG₁' _ hm', ← map_mul, ← map_mul]
      congr 2
      refine Subtype.ext ?_
      change (F₁.map a)⁻¹ * F₁.map (f₁ t ^ m * a) = F₁.map (f₁ t ^ m)
      rw [map_mul, mul_left_comm, inv_mul_cancel₀ hne, mul_one]
    have h2 : i₁ β * e = 1 := by
      apply hinj
      rw [map_mul, map_one, show loc e = G₁ a from he]
      have hut' : IsUnit (G₁ (f₁ t ^ m)) := by rw [map_pow, hG₁t]; exact hut.pow m
      apply hut'.mul_left_cancel
      rw [mul_one, mul_left_comm, ← map_mul, h1]
    have h3 : IsUnit (algebraMap B₁ E β) := IsUnit.of_mul_eq_one e h2
    have h4 := val_eq_one_of_isUnit (h3.of_map (algebraMap B₁ E) β)
    rw [show ((β : B₁) : F₁.K) = (F₁.map a)⁻¹ from rfl, map_inv₀, F₁.val_map] at h4
    have h5 : w₁ a = 1 := by rw [← inv_inv (w₁ a), h4, inv_one]
    exact absurd h5 hlt.ne'
  · rintro α β n ⟨_, ⟨e, rfl⟩, hd⟩
    obtain ⟨m, hmα, hmβ⟩ : ∃ m : ℕ, w₁ (f₁ t ^ m * α) ≤ 1 ∧ w₂ (f₂ t ^ m * β) ≤ 1 := by
      obtain ⟨m₁, hm₁⟩ := hb₁ α
      obtain ⟨m₂, hm₂⟩ := hb₂ β
      refine ⟨m₂ + m₁, ?_, ?_⟩
      · rw [pow_add, mul_assoc, map_mul, map_pow]
        exact mul_le_one' (pow_le_one₀ zero_le h10.le) hm₁
      · rw [add_comm, pow_add, mul_assoc, map_mul, map_pow]
        exact mul_le_one' (pow_le_one₀ zero_le h20.le) hm₂
    have h1 : i₁ (j₁ ⟨_, hmα⟩) - i₂ (j₂ ⟨_, hmβ⟩) = tE ^ (m + n) * e := by
      apply hinj
      rw [map_sub, ← hG₁', ← hG₂', map_mul G₁, map_mul G₂, map_pow G₁, map_pow G₂, hG₁t, hG₂t,
        ← mul_sub, hd, hG₁t, map_mul loc, map_pow loc, pow_add, mul_assoc]
    have h2 : (j₁ ⟨_, hmα⟩) ⊗ₜ[B₀] (1 : B₂) - (1 : B₁) ⊗ₜ[B₀] (j₂ ⟨_, hmβ⟩) =
        (tB ^ (m + n)) • e := by
      rw [Algebra.smul_def (R := B₀) (A := E), map_pow]
      exact h1
    obtain ⟨a₀, ⟨s₁, hs₁⟩, s₂, hs₂⟩ := exists_common_approx _ h2
    obtain ⟨a, s, hs, hsa⟩ := F₀.exists_fraction (a₀ : F₀.K)
    have hw₀s : w₀ s ≠ 0 := fun h ↦ hs (F₀.map_eq_zero_iff.2 h)
    have hs₁' : F₁.map (f₁ t ^ m * α) - θ₁ (a₀ : F₀.K) =
        θ₁ (F₀.map t) ^ (m + n) * (s₁ : F₁.K) := by
      have h3 := congrArg (Subtype.val : B₁ → F₁.K) hs₁
      rw [← map_pow θ₁]
      exact h3
    have hs₂' : F₂.map (f₂ t ^ m * β) - θ₂ (a₀ : F₀.K) =
        θ₂ (F₀.map t) ^ (m + n) * (s₂ : F₂.K) := by
      have h3 := congrArg (Subtype.val : B₂ → F₂.K) hs₂
      rw [← map_pow θ₂]
      exact h3
    refine ⟨a, t ^ m * s, ?_, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero ((hu.pow m).map w₀).ne_zero hw₀s
    · have h4 : F₁.map (f₁ (t ^ m * s) * α - f₁ a) =
          F₁.map (f₁ (t ^ n * (t ^ m * s))) * (s₁ : F₁.K) := by
        have h5 : F₁.map (f₁ a) = F₁.map (f₁ s) * θ₁ (a₀ : F₀.K) := by
          rw [← hθ₁, ← hθ₁, ← hsa, map_mul]
        rw [hθ₁] at hs₁'
        have h6 : F₁.map (f₁ (t ^ m * s) * α - f₁ a) =
            F₁.map (f₁ s) * (F₁.map (f₁ t ^ m * α) - θ₁ (a₀ : F₀.K)) := by
          rw [map_sub, h5]
          simp only [map_mul, map_pow]
          ring
        rw [h6, hs₁']
        simp only [map_mul, map_pow]
        ring
      rw [← F₁.val_map, h4, map_mul, F₁.val_map]
      exact mul_le_of_le_one_right' ((Valuation.mem_valuationSubring_iff _ _).1 s₁.2)
    · have h4 : F₂.map (f₂ (t ^ m * s) * β - f₂ a) =
          F₂.map (f₂ (t ^ n * (t ^ m * s))) * (s₂ : F₂.K) := by
        have h5 : F₂.map (f₂ a) = F₂.map (f₂ s) * θ₂ (a₀ : F₀.K) := by
          rw [← hθ₂, ← hθ₂, ← hsa, map_mul]
        rw [hθ₂] at hs₂'
        have h6 : F₂.map (f₂ (t ^ m * s) * β - f₂ a) =
            F₂.map (f₂ s) * (F₂.map (f₂ t ^ m * β) - θ₂ (a₀ : F₀.K)) := by
          rw [map_sub, h5]
          simp only [map_mul, map_pow]
          ring
        rw [h6, hs₂']
        simp only [map_mul, map_pow]
        ring
      rw [← F₂.val_map, h4, map_mul, F₂.val_map]
      exact mul_le_of_le_one_right' ((Valuation.mem_valuationSubring_iff _ _).1 s₂.2)

end

end MathlibExt.AlgebraicGeometry.PerfectoidVDescent
