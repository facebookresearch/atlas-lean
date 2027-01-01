/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DirectSummandPerfectoidDefs

/-!
# Integral elements over an integral perfectoid ring after inverting `p`

For a perfectoid ring `C` with chosen `p`-power roots `a` of `p`, multiplication by any `a k` sends
each element of `C[1/p]` integral over `C` into the image of `C` (`almost_normal`).
-/

open scoped nonZeroDivisors

namespace DirectSummandAux.Internal.AlmostPurity

variable {C D : Type*} [CommRing C] [CommRing D] [Algebra C D]

/-- A single power of `t` clears the image of an entire finite module in the localization. -/
private theorem clear_denominators {M : Type*} [AddCommGroup M] [Module C M] [Module.Finite C M]
    (t : C) [IsLocalization.Away t D] (l : M →ₗ[C] D) :
    ∃ m : ℕ, ∀ y : M, t ^ m • l y ∈ LinearMap.range (Algebra.linearMap C D) := by
  classical
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := C) (M := M)
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers t) (fun i => l (b i))
  refine ⟨m, fun y => ?_⟩
  have hy : y ∈ Submodule.span C (Set.range b) := hb ▸ Submodule.mem_top
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).mp hy
  rw [map_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, smul_comm]
  exact Submodule.smul_mem _ _ (hm i)

private theorem root_closed (p : ℕ) (a : ℕ → C) (h : Perfectoid p a)
    [IsLocalization.Away (p : C) D] (x : D) (hx : ∃ c : C, algebraMap C D c = x ^ p) :
    ∃ c : C, algebraMap C D c = x := by
  let j := algebraMap C D
  have hj : Function.Injective j := IsLocalization.injective D
    (Submonoid.powers_le.mpr h.regular.mem_nonZeroDivisors)
  have ha : a 1 ^ p = (p : C) := (h.roots.succ 0).trans h.roots.zero
  have hu : IsUnit (j (a 1)) := by
    have hunit := IsLocalization.Away.algebraMap_isUnit (S := D) (p : C)
    by_cases hp : p = 0
    · have hu0 : IsUnit (0 : D) := by simpa [hp] using hunit
      exact isUnit_of_dvd_unit (dvd_zero _) hu0
    apply (isUnit_pow_iff hp).mp
    rw [← map_pow, ha]
    exact hunit
  obtain ⟨b, hb⟩ := hx
  have aux (n : ℕ) (y : C) (hy : j y = j (a 1) ^ n * x) : ∃ c : C, j c = x := by
    induction n generalizing y with
    | zero => exact ⟨y, by simpa using hy⟩
    | succ n ih =>
      have he : y ^ p = (p : C) ^ (n + 1) * b := by
        apply hj
        rw [map_pow, hy, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, ← map_pow, ha,
          map_mul, map_pow, hb]
      have hd : (p : C) ∣ y ^ p := by
        rw [he, pow_succ']
        exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
      obtain ⟨z, hz⟩ := h.ker y hd
      apply ih z
      apply hu.mul_left_cancel
      rw [← map_mul, ← hz, hy, pow_succ', mul_assoc]
  obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj (p : C) x
  apply aux (p * n) y
  rw [pow_mul, ← map_pow, ha, mul_comm]
  exact hy.symm

/-- Each `a k` multiplies the elements of `C[1/p]` integral over `C` into the image of `C`. -/
public theorem almost_normal (p : ℕ) (hp : p.Prime) (a : ℕ → C) (h : Perfectoid p a)
    [IsLocalization.Away (p : C) D] (x : D) (hx : IsIntegral C x) (k : ℕ) :
    ∃ c : C, algebraMap C D c = algebraMap C D (a k) * x := by
  let T := Algebra.adjoin C ({x} : Set D)
  have : Module.Finite C T := Algebra.finite_adjoin_simple_of_isIntegral hx
  obtain ⟨m, hm⟩ := clear_denominators (p : C) T.val.toLinearMap
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt m hp.one_lt
  have ha (i : ℕ) : a i ^ (p ^ i) = (p : C) := by
    induction i with
    | zero => simpa using h.roots.zero
    | succ i ih => rw [pow_succ', pow_mul, h.roots.succ, ih]
  let y := algebraMap C D (a k) * x
  have step (n : ℕ) (hy : ∃ c : C, algebraMap C D c = y ^ (p ^ n)) :
      ∃ c : C, algebraMap C D c = y := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [pow_succ, pow_mul] at hy
      exact ih (root_closed p a h _ hy)
  apply step (k + r)
  have hmem : x ^ (p ^ (k + r)) ∈ T := T.pow_mem (Algebra.subset_adjoin rfl) _
  obtain ⟨c, hc⟩ := hm ⟨_, hmem⟩
  change algebraMap C D c = (p : C) ^ m • x ^ (p ^ (k + r)) at hc
  obtain ⟨d, hd⟩ := pow_dvd_pow (p : C) hr.le
  refine ⟨d * c, ?_⟩
  rw [map_mul, hc, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_comm d, ← hd]
  change _ = (algebraMap C D (a k) * x) ^ (p ^ (k + r))
  rw [mul_pow, ← map_pow, pow_add, pow_mul (a k), ha]

end DirectSummandAux.Internal.AlmostPurity
