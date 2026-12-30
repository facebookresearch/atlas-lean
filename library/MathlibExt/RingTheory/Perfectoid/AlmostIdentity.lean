/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Perturbations of a multiple of the identity

Let `L` be a ring complete for a non-zero-divisor `w` which is the image of an element of `K`. An
additive `K`-linear endomorphism `ψ` of `L` congruent to multiplication by `w` modulo `w ^ 2`
becomes multiplication by `w` after composition with an additive `K`-linear endomorphism.
A linear functional extends to localizations at `w`.
-/

public section

namespace MathlibExt.RingTheory.Perfectoid.AlmostIdentity.Internal

variable {K L : Type*} [CommRing K] [CommRing L] (h : K →+* L)

/-- Under these hypotheses, some `K`-linear `v` satisfies `v (ψ y) = h c * y` for all `y`. -/
theorem exists_correction {c : K} (hreg : ∀ y, h c * y = 0 → y = 0)
    [IsAdicComplete (Ideal.span {h c}) L] (ψ : L →+ L) (hψ : ∀ r y, ψ (h r * y) = h r * ψ y)
    (hc : ∀ y, h c ^ 2 ∣ ψ y - h c * y) :
    ∃ v : L →+ L, (∀ r y, v (h r * y) = h r * v y) ∧ ∀ y, v (ψ y) = h c * y := by
  set w := h c with hw
  have hcancel : ∀ x y, w * x = w * y → x = y := fun x y hxy ↦
    sub_eq_zero.mp (hreg _ (by rw [mul_sub, hxy, sub_self]))
  choose η hη using hc
  have hψη : ∀ y, ψ y = w * (y + w * η y) := fun y ↦ by linear_combination hη y
  have hηadd : ∀ y z, η (y + z) = η y + η z := by
    intro y z
    apply hcancel
    apply hcancel
    have h1 := map_add ψ y z
    rw [hψη, hψη, hψη] at h1
    linear_combination h1
  have hηmul : ∀ r y, η (h r * y) = h r * η y := by
    intro r y
    apply hcancel
    apply hcancel
    have h1 := hψ r y
    rw [hψη, hψη] at h1
    linear_combination h1
  have hηneg : ∀ y z, η (y - z) = η y - η z := by
    intro y z
    have h1 := hηadd (y - z) z
    rw [sub_add_cancel] at h1
    rw [h1, add_sub_cancel_right]
  have hηpow : ∀ (n : ℕ) (y z : L), w ^ n ∣ y - z → w ^ n ∣ η y - η z := by
    rintro n y z ⟨x, hx⟩
    rw [← hηneg, hx, hw, ← map_pow, hηmul]
    exact dvd_mul_right _ _
  let u : L →+ L :=
    { toFun := fun y ↦ y + w * η y
      map_zero' := by
        have h1 : η 0 = 0 := by simpa using hηneg 0 0
        rw [h1, mul_zero, add_zero]
      map_add' := fun y z ↦ by rw [hηadd]; ring }
  have hu : ∀ y, u y = y + w * η y := fun _ ↦ rfl
  have hsep : ∀ y : L, (∀ n, w ^ n ∣ y) → y = 0 := fun y hy ↦
    IsHausdorff.haus (I := Ideal.span {w}) (M := L) inferInstance y fun n ↦ by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      exact hy n
  have hinj : Function.Injective u := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    rw [hu] at hy
    refine hsep y fun n ↦ ?_
    induction n with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      have h1 := hηpow n y 0 (by rwa [sub_zero])
      have h0 : η 0 = 0 := by simpa using hηneg 0 0
      rw [h0, sub_zero] at h1
      have h2 : y = w * -η y := by linear_combination hy
      rw [h2, pow_succ']
      exact mul_dvd_mul_left _ ((dvd_neg).mpr h1)
  have hsurj : Function.Surjective u := by
    intro z
    let s : ℕ → L := fun n ↦ (fun y ↦ z - w * η y)^[n] z
    have hs : ∀ n, s (n + 1) = z - w * η (s n) := fun n ↦ Function.iterate_succ_apply' _ _ _
    have hstep : ∀ n, w ^ n ∣ s (n + 1) - s n := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact one_dvd _
      | succ n ih =>
        have h1 := hηpow n _ _ ih
        have h2 : s (n + 1 + 1) - s (n + 1) = w * -(η (s (n + 1)) - η (s n)) := by
          rw [hs (n + 1), hs n]; ring
        rw [h2, pow_succ']
        exact mul_dvd_mul_left _ ((dvd_neg).mpr h1)
    have hstep' : ∀ {m n}, m ≤ n → w ^ m ∣ s n - s m := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n hmn ih =>
        have h1 : s (n + 1) - s m = (s (n + 1) - s n) + (s n - s m) := by ring
        rw [h1]
        exact dvd_add ((pow_dvd_pow _ hmn).trans (hstep n)) ih
    obtain ⟨y, hy⟩ := IsPrecomplete.prec (I := Ideal.span {w}) (M := L) inferInstance (f := s) (by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton, dvd_sub_comm]
      exact hstep' hmn)
    refine ⟨y, sub_eq_zero.mp (hsep _ fun n ↦ ?_)⟩
    have h1 := hy n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, dvd_sub_comm] at h1
    have h2 := hηpow n _ _ h1
    have h3 : u y - z = (y - s n) + w * (η y - η (s n)) - (s (n + 1) - s n) := by
      rw [hu, hs n]; ring
    rw [h3]
    exact dvd_sub (dvd_add h1 (h2.mul_left _)) (hstep n)
  let e : L ≃+ L := AddEquiv.ofBijective u ⟨hinj, hsurj⟩
  have he : ∀ y, e.symm (u y) = y := fun y ↦ e.symm_apply_apply y
  have hsymm : ∀ r y, e.symm (h r * y) = h r * e.symm y := by
    intro r y
    obtain ⟨x, rfl⟩ := hsurj y
    have h1 : h r * u x = u (h r * x) := by rw [hu, hu, hηmul]; ring
    rw [h1, he, he]
  refine ⟨e.symm.toAddMonoidHom, hsymm, fun y ↦ ?_⟩
  change e.symm (ψ y) = _
  rw [hψη, ← hu, hw, hsymm, he]

/-- A `K`-linear map `L → K` extends to a linear map of the localizations at `h c` and `c`. -/
theorem exists_extension {K' L' : Type*} [CommRing K'] [CommRing L'] [Algebra K' L']
    (j : K →+* K') (i : L →+* L') (hcomm : ∀ r, algebraMap K' L' (j r) = i (h r)) {c : K}
    (hjc : IsUnit (j c)) (hi : Function.Injective i)
    (hj : ∀ x : K', ∃ (n : ℕ) (r : K), j c ^ n * x = j r)
    (hi' : ∀ x : L', ∃ (n : ℕ) (y : L), i (h c) ^ n * x = i y)
    (lam : L →+ K) (hlam : ∀ r y, lam (h r * y) = r * lam y) :
    ∃ lam' : L' →ₗ[K'] K', ∀ y, lam' (i y) = j (lam y) := by
  obtain ⟨u, hu⟩ := hjc
  choose n y hy using hi'
  have key : ∀ (x : L') (m : ℕ) (z : L), i (h c) ^ m * x = i z →
      ((u⁻¹ : K'ˣ) : K') ^ n x * j (lam (y x)) = ((u⁻¹ : K'ˣ) : K') ^ m * j (lam z) := by
    intro x m z hz
    have h1 : h (c ^ m) * y x = h (c ^ n x) * z := by
      apply hi
      rw [map_mul, map_mul, ← hy, ← hz, map_pow, map_pow, map_pow, map_pow]
      ring
    have h2 := congrArg lam h1
    rw [hlam, hlam] at h2
    have h3 := congrArg j h2
    rw [map_mul, map_mul, map_pow, map_pow, ← hu] at h3
    have h4 : ∀ k : ℕ, ((u⁻¹ : K'ˣ) : K') ^ k * (u : K') ^ k = 1 := fun k ↦ by
      rw [← mul_pow, Units.inv_mul, one_pow]
    calc ((u⁻¹ : K'ˣ) : K') ^ n x * j (lam (y x))
        = ((u⁻¹ : K'ˣ) : K') ^ n x * (((u⁻¹ : K'ˣ) : K') ^ m * (u : K') ^ m) *
            j (lam (y x)) := by rw [h4, mul_one]
      _ = ((u⁻¹ : K'ˣ) : K') ^ n x * ((u⁻¹ : K'ˣ) : K') ^ m *
            ((u : K') ^ m * j (lam (y x))) := by ring
      _ = (((u⁻¹ : K'ˣ) : K') ^ n x * (u : K') ^ n x) * ((u⁻¹ : K'ˣ) : K') ^ m * j (lam z) := by
          rw [h3]; ring
      _ = _ := by rw [h4, one_mul]
  refine ⟨
    { toFun := fun x ↦ ((u⁻¹ : K'ˣ) : K') ^ n x * j (lam (y x))
      map_add' := fun x x' ↦ ?_
      map_smul' := fun a x ↦ ?_ }, fun z ↦ ?_⟩
  · rw [key (x + x') (n x + n x') (h (c ^ n x') * y x + h (c ^ n x) * y x') (by
      rw [map_add, map_mul, map_mul, ← hy, ← hy, map_pow, map_pow, map_pow, map_pow]
      ring), map_add, hlam, hlam, map_add, map_mul, map_mul, map_pow, map_pow, ← hu, pow_add]
    have h4 : ∀ k : ℕ, ((u⁻¹ : K'ˣ) : K') ^ k * (u : K') ^ k = 1 := fun k ↦ by
      rw [← mul_pow, Units.inv_mul, one_pow]
    linear_combination (((u⁻¹ : K'ˣ) : K') ^ n x * j (lam (y x))) * h4 (n x') +
      (((u⁻¹ : K'ˣ) : K') ^ n x' * j (lam (y x'))) * h4 (n x)
  · obtain ⟨m, r, hr⟩ := hj a
    rw [key (a • x) (m + n x) (h r * y x) (by
      rw [map_mul, ← hcomm r, ← hr, map_mul, map_pow, hcomm, ← hy, Algebra.smul_def]
      ring), hlam, map_mul, ← hr, ← hu, pow_add, RingHom.id_apply, smul_eq_mul]
    have h4 : ((u⁻¹ : K'ˣ) : K') ^ m * (u : K') ^ m = 1 := by
      rw [← mul_pow, Units.inv_mul, one_pow]
    linear_combination (((u⁻¹ : K'ˣ) : K') ^ n x * a * j (lam (y x))) * h4
  · change ((u⁻¹ : K'ˣ) : K') ^ n (i z) * j (lam (y (i z))) = _
    rw [key (i z) 0 z (by rw [pow_zero, one_mul]), pow_zero, one_mul]

end MathlibExt.RingTheory.Perfectoid.AlmostIdentity.Internal
