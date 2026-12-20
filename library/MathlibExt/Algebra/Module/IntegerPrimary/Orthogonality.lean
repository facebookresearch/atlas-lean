/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.Powers

/-!
# Orthogonality of actual native integer primary supports

Each element has its own finite power witnesses. Native coprimality of those
powers supplies the original Bezout identity and forces an intersection element
to vanish. The same argument forces cross-support original ring-linear maps to
vanish, without a finite bound on the module or a supplied decomposition.
-/

@[expose] public noncomputable section

namespace Submodule

universe u v w

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- Two actual original coprime primary witnesses force their common element to vanish. -/
theorem integerPrimaryOverRing_coprime_zero (p q : ℤ) (h : IsCoprime p q) (x : M)
    (hp : x ∈ integerPrimaryOverRing R M p) (hq : x ∈ integerPrimaryOverRing R M q) : x = 0 := by
  obtain ⟨r, hr⟩ := (integerPrimaryOverRing_mem_iff R M p x).1 hp
  obtain ⟨s, hs⟩ := (integerPrimaryOverRing_mem_iff R M q x).1 hq
  have H : IsCoprime (p ^ r) (q ^ s) := h.pow
  obtain ⟨a, b, hab⟩ := H
  have K := congrArg (fun n : ℤ => n • x) hab
  simpa only [add_zsmul, mul_smul, hr, hs, smul_zero, zero_add, one_zsmul] using K.symm

/-- Original coprimality makes the native primary supports disjoint as ring submodules. -/
theorem integerPrimaryOverRing_disjoint (p q : ℤ) (h : IsCoprime p q) :
    Disjoint (integerPrimaryOverRing R M p) (integerPrimaryOverRing R M q) :=
  disjoint_def.2 (fun x hp hq => integerPrimaryOverRing_coprime_zero R M p q h x hp hq)

/-- The original primary supports have zero intersection as ring submodules. -/
theorem integerPrimaryOverRing_inf (p q : ℤ) (h : IsCoprime p q) :
    integerPrimaryOverRing R M p ⊓ integerPrimaryOverRing R M q = ⊥ :=
  (integerPrimaryOverRing_disjoint R M p q h).eq_bot

/-- An original coefficient map between distinct coprime primary supports vanishes. -/
theorem integerPrimaryOverRing_cross_map_zero {N : Type w} [AddCommGroup N] [Module R N]
    (p q : ℤ) (h : IsCoprime p q)
    (u : integerPrimaryOverRing R M p →ₗ[R] integerPrimaryOverRing R N q) : u = 0 := by
  ext x
  obtain ⟨r, hr⟩ := integerPrimaryOverRing_exists_power R M p x
  have hp : (u x : N) ∈ integerPrimaryOverRing R N p := by
    apply (integerPrimaryOverRing_mem_iff R N p (u x)).2
    refine ⟨r, ?_⟩
    have H : p ^ r • x = 0 := Subtype.ext hr
    have K := u.toAddMonoidHom.map_zsmul (p ^ r) x
    rw [H, map_zero] at K
    exact congrArg Subtype.val K.symm
  exact integerPrimaryOverRing_coprime_zero R N p q h (u x) hp (u x).property

/-- Original coefficient restriction detects zero by its finite native support witnesses. -/
theorem integerPrimaryOverRingMap_cross_zero {N : Type w} [AddCommGroup N] [Module R N]
    (p q : ℤ) (h : IsCoprime p q) (u : M →ₗ[R] N)
    (hq : ∀ x ∈ integerPrimaryOverRing R M p, u x ∈ integerPrimaryOverRing R N q) :
    integerPrimaryOverRingMap R p u = 0 := by
  rw [integerPrimaryOverRingMap_eq_zero_iff]
  intro x hx
  exact integerPrimaryOverRing_coprime_zero R N p q h (u x)
    (integerPrimaryOverRing_map_mem R p u x hx) (hq x hx)

end Submodule
