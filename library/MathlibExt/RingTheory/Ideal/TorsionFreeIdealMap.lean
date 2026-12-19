/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Maps from ideals into torsion-free modules

Let `R` be a domain, `M` a torsion-free `R`-module and `I` an ideal of `R`. If a linear map
`φ : I → M` sends each `x ∈ I` to a multiple `x • m_x` of `x`, then one `m` works for all `x`:
`φ x = x • m`. For `s, t ∈ I` with `s ≠ 0`, linearity gives `s • φ t = t • φ s = s • (t • m_s)`, and
torsion-freeness cancels `s`.
-/

@[expose] public section

namespace Ideal

/-- A linear map from an ideal of a domain to a torsion-free module that sends each `x` to a
multiple of `x` is multiplication by a single element. -/
theorem exists_forall_apply_eq_smul_of_isTorsionFree
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [IsDomain R] [Module.IsTorsionFree R M]
    (I : Ideal R) (φ : I →ₗ[R] M)
    (hφ : ∀ x : I, ∃ m : M, φ x = (x : R) • m) :
    ∃ m : M, ∀ x : I, φ x = (x : R) • m := by
  classical
  by_cases hI : ∃ s : I, s ≠ 0
  · obtain ⟨s, hs⟩ := hI
    obtain ⟨m, hm⟩ := hφ s
    refine ⟨m, ?_⟩
    intro t
    have hsval : (s : R) ≠ 0 := by
      intro h
      apply hs
      apply Subtype.ext
      simpa using h
    have hrel :
        (s : R) • φ t = (s : R) • ((t : R) • m) := by
      calc
        (s : R) • φ t = φ ((s : R) • t) :=
          (φ.map_smul (s : R) t).symm
        _ = φ ((t : R) • s) := by
          apply congrArg φ
          apply Subtype.ext
          simp [mul_comm]
        _ = (t : R) • φ s := φ.map_smul (t : R) s
        _ = (t : R) • ((s : R) • m) := by rw [hm]
        _ = ((t : R) * (s : R)) • m :=
          (mul_smul (t : R) (s : R) m).symm
        _ = ((s : R) * (t : R)) • m := by
          rw [mul_comm (t : R) (s : R)]
        _ = (s : R) • ((t : R) • m) :=
          mul_smul (s : R) (t : R) m
    have hzero :
        (s : R) • (φ t - (t : R) • m) = 0 := by
      rw [smul_sub, hrel, sub_self]
    have hdiff : φ t - (t : R) • m = 0 :=
      (smul_eq_zero.1 hzero).resolve_left hsval
    exact sub_eq_zero.mp hdiff
  · refine ⟨0, ?_⟩
    intro x
    have hx : x = 0 := by
      by_contra hx
      exact hI ⟨x, hx⟩
    subst x
    simp

end Ideal
