/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.Global
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.Tower

/-!
# Vanishing of `ℓ`-adic cohomology above twice the dimension

For a proper scheme `X` smooth of relative dimension `d` over an algebraically closed field `k`
and a prime `ℓ` different from the characteristic of `k`, `H^n(X, ℤ_ℓ) = 0` for `n > 2d`.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.MathlibExt.AlgebraicGeometry.EllAdicCohomology

variable (ℓ : ℕ) [Fact ℓ.Prime]

-- `terminalObj S` is terminal.
def isTerminal_terminalObj (S : Scheme.{u}) : IsTerminal (terminalObj S) :=
  IsTerminal.ofUniqueHom (fun U ↦ MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial)
    fun U f ↦ by
      apply (toScheme S).map_injective
      exact (Over.w ((ProEt.forget S).map f)).symm.trans (Category.comp_id _) |>.symm.trans rfl

theorem subsingleton_modCohomology (k : Type u) [Field k] [IsAlgClosed k]
    (X : Over (Spec (.of k))) (d n : ℕ)
    [IsProper X.hom] [SmoothOfRelativeDimension d X.hom]
    (hℓ : ℓ ≠ ringChar k) (hn : 2 * d < n) :
    Subsingleton (ModCohomology ℓ X.left n) := by
  have hℓ' : (ℓ : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k (ringChar k)]
    intro h
    rcases (Nat.dvd_prime (Fact.out : ℓ.Prime)).1 h with h1 | h1
    · have h2 := ringChar.Nat.cast_ringChar (R := k)
      rw [h1, Nat.cast_one] at h2
      exact one_ne_zero h2
    · exact hℓ h1.symm
  have hG : Good X (terminalObj X.left) := by
    refine ⟨inferInstanceAs (Etale (𝟙 X.left)), ?_⟩
    have : CompactSpace (Spec (.of k)) := inferInstance
    have h1 := X.hom.isProperMap.isCompact_preimage (isCompact_univ (X := Spec (.of k)))
    rw [Set.preimage_univ] at h1
    exact ⟨h1⟩
  exact subsingleton_sheafH (ProEt.topology X.left) (isTerminal_terminalObj X.left) _ n
    fun x ↦ eq_zero_of_two_mul_lt d hℓ' hG hn x

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing

namespace WantedExt.AlgebraicGeometry.EllAdicCohomologyWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.MathlibExt.AlgebraicGeometry.EllAdicCohomology
open _root_.MathlibExt.AlgebraicGeometry.ProEtaleVanishing

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Let $\ell$ be a prime, $k$ an algebraically closed field of characteristic different from
$\ell$, and $X$ a proper $k$-scheme that is smooth of relative dimension $d$. Then
$H^n(X, \mathbb{Z}_\ell) = 0$ for every $n > 2d$. -/
theorem integralVanish
    (k : Type u) [Field k] [IsAlgClosed k]
    (X : Over (Spec (.of k))) (d n : ℕ)
    [IsProper X.hom] [SmoothOfRelativeDimension d X.hom]
    (hℓ : ℓ ≠ ringChar k) (hn : 2 * d < n) :
    Subsingleton (X.left.EllAdicCohomology ℓ n) := by
  have := subsingleton_modCohomology ℓ k X d n hℓ hn
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  choose f hf using exists_nsmul_eq ℓ X.left n
  exact eq_zero_of_tower ℓ X.left n (fun i ↦ f^[i] x) fun i ↦ by
    rw [Function.iterate_succ_apply', hf]

end WantedExt.AlgebraicGeometry.EllAdicCohomologyWanted
