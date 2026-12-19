/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Reduced norm and equivalence of lattices in a rational quaternion algebra

For `ℤ`-submodules of a rational quaternion algebra `ℍ[ℚ,a,b]`, where the reduced norm of `x` is
`(x * star x).re`: the reduced norm of a submodule, the nonnegative generator of the `ℤ`-submodule
of `ℚ` spanned by the reduced norms of its elements (for integer norms, their greatest common
divisor), and the relation `J = I γ` for an invertible `γ`, under which two left ideals of an order
are equivalent.

## References

* [D. Kohel, K. Lauter, C. Petit and J.-P. Tignol, *On the quaternion ℓ-isogeny path problem*
  (§2.2 and §2.4)][kohel2014quaternion]
-/

@[expose] public section

open scoped Quaternion

namespace QuaternionAlgebra

variable {a b : ℚ}

/-- The reduced norm of a `ℤ`-submodule `I` of `ℍ[ℚ,a,b]`: the nonnegative rational `q` such that
the reduced norms `nrd(x) = x x̄` of the elements `x ∈ I` span `q ℤ` as a `ℤ`-submodule of `ℚ`.
Here `x̄` is quaternion conjugation, so that
`nrd(x₀ + x₁ i + x₂ j + x₃ k) = x₀² - a x₁² - b x₂² + a b x₃²`. When these reduced norms are
integers, `q` is their greatest common divisor `gcd {nrd(x) : x ∈ I}`
(`exists_leftIdealNorm_eq_gcd`). It is `0` when every element of `I` has reduced norm `0`, for
example when `I = 0`, and, by this definition's convention, when the span is not of the form
`q ℤ`.

For an integral left ideal `I` of a maximal order of `B_{p,∞}`, a left ideal contained in the
order, the source defines its reduced norm as `gcd {nrd(α) : α ∈ I}`; allowing any `ℤ`-submodule
of any rational quaternion algebra, with a rational value, is this definition's convention.

Source: [D. Kohel, K. Lauter, C. Petit and J.-P. Tignol, *On the quaternion ℓ-isogeny path
problem*, arXiv:1406.0981v1 (2014), §2.2, p. 3 (the reduced norm of an element) and §2.4, p. 5
(the reduced norm of a left ideal of a maximal order as the gcd of the reduced norms of its
elements)][kohel2014quaternion]; refereed version: LMS J. Comput. Math. 17A (2014)
(not read; unverified). -/
noncomputable def leftIdealNorm (I : Submodule ℤ ℍ[ℚ,a,b]) : ℚ :=
  open Classical in
  if h : (Submodule.span ℤ ((fun x : ℍ[ℚ,a,b] => (x * star x).re) '' I)).IsPrincipal then
    |@Submodule.IsPrincipal.generator ℤ ℚ _ _ _ _ h|
  else 0

/-- If the reduced norms `nrd(x) = x x̄` of the elements `x` of a `ℤ`-submodule `I` of
`ℍ[ℚ,a,b]` span `q ℤ` as a `ℤ`-submodule of `ℚ`, for a rational `q ≥ 0`, then the reduced norm
`leftIdealNorm I` of `I` is `q`. -/
theorem leftIdealNorm_eq_of_span_eq {I : Submodule ℤ ℍ[ℚ,a,b]} {q : ℚ} (hq : 0 ≤ q)
    (h : Submodule.span ℤ ((fun x : ℍ[ℚ,a,b] => (x * star x).re) '' I) = ℤ ∙ q) :
    leftIdealNorm I = q := by
  have hp : (Submodule.span ℤ ((fun x : ℍ[ℚ,a,b] => (x * star x).re) '' I)).IsPrincipal :=
    ⟨⟨q, h⟩⟩
  simp only [leftIdealNorm, hp, ↓reduceDIte]
  obtain ⟨u, hu⟩ := Submodule.span_singleton_eq_span_singleton.1
    ((@Submodule.IsPrincipal.span_singleton_generator ℤ ℚ _ _ _ _ hp).trans h)
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [one_smul] at hu
    subst hu
    exact abs_of_nonneg hq
  · simp only [Units.neg_smul, one_smul] at hu
    subst hu
    exact abs_of_nonpos (neg_nonneg.1 hq)

/-- If every element `x` of a `ℤ`-submodule `I` of `ℍ[ℚ,a,b]` has an integer reduced norm
`nrd(x) = x x̄`, then `leftIdealNorm I` is the greatest common divisor of these reduced norms:
a natural number `n` that divides every `nrd(x)` with `x ∈ I` and that every common natural
divisor of them divides. -/
theorem exists_leftIdealNorm_eq_gcd {I : Submodule ℤ ℍ[ℚ,a,b]}
    (h : ∀ x ∈ I, ∃ m : ℤ, (x * star x).re = m) :
    ∃ n : ℕ, leftIdealNorm I = n ∧ (∀ x ∈ I, ∃ m : ℤ, (x * star x).re = n * m) ∧
      ∀ d : ℕ, (∀ x ∈ I, ∃ m : ℤ, (x * star x).re = d * m) → d ∣ n := by
  set S : Set ℤ := {m | ∃ x ∈ I, (x * star x).re = m}
  have himg : (fun x : ℍ[ℚ,a,b] => (x * star x).re) '' I = Algebra.linearMap ℤ ℚ '' S := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨m, hm⟩ := h x hx
      exact ⟨m, ⟨x, hx, hm⟩, by simp [hm]⟩
    · rintro ⟨m, ⟨x, hx, hm⟩, rfl⟩
      exact ⟨x, hx, by simp [hm]⟩
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Submodule.span ℤ S)).principal
  have hdvd : ∀ m ∈ S, (g.natAbs : ℤ) ∣ m := fun m hm => by
    have hm' : m ∈ ℤ ∙ g := hg ▸ Submodule.subset_span hm
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hm'
    exact Int.natAbs_dvd.2 (Dvd.intro_left k (smul_eq_mul k g).symm)
  have hspan : Submodule.span ℤ ((fun x : ℍ[ℚ,a,b] => (x * star x).re) '' I) =
      ℤ ∙ ((g.natAbs : ℤ) : ℚ) := by
    rw [himg, Submodule.span_image, hg, Submodule.map_span, Set.image_singleton]
    rcases Int.natAbs_eq g with hg' | hg'
    · rw [← hg']; simp
    · conv_lhs => rw [hg']
      exact Submodule.span_singleton_eq_span_singleton.2 ⟨-1, by simp⟩
  refine ⟨g.natAbs, ?_, fun x hx => ?_, fun d hd => ?_⟩
  · simpa using leftIdealNorm_eq_of_span_eq (by positivity) hspan
  · obtain ⟨m, hm⟩ := h x hx
    obtain ⟨c, rfl⟩ := hdvd m ⟨x, hx, hm⟩
    exact ⟨c, by rw [hm, Int.cast_mul, Int.cast_natCast]⟩
  · have hle : Submodule.span ℤ S ≤ ℤ ∙ (d : ℤ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, hm'⟩
      obtain ⟨m, hm⟩ := hd x hx
      refine Submodule.mem_span_singleton.2 ⟨m, ?_⟩
      have : ((m * d : ℤ) : ℚ) = _ := (by push_cast; rw [hm]; ring : _ = (x * star x).re).trans hm'
      rw [smul_eq_mul]; exact_mod_cast this
    obtain ⟨k, hk⟩ :=
      Submodule.mem_span_singleton.1 (hle (hg ▸ Submodule.mem_span_singleton_self g))
    exact Int.natCast_dvd.1 (Dvd.intro_left k (by rw [← hk, smul_eq_mul]))

/-- Two `ℤ`-submodules `I` and `J` of `ℍ[ℚ,a,b]` are related when `J = I γ = {α γ | α ∈ I}` for
some invertible `γ` of `ℍ[ℚ,a,b]`.

For integral left ideals `I` and `J` of a maximal order of `B_{p,∞}`, left ideals contained in the
order, this is the equivalence of the source, which calls such `I` and `J` isomorphic, through the
map `α ↦ α γ`; allowing any `ℤ`-submodules of any rational quaternion algebra is this definition's
convention.

Source: [D. Kohel, K. Lauter, C. Petit and J.-P. Tignol, *On the quaternion ℓ-isogeny path
problem*, arXiv:1406.0981v1 (2014), §2.4, p. 5 (homomorphisms α ↦ α γ of left ideals, for
invertible γ, and isomorphisms when J = I γ)][kohel2014quaternion]; refereed version:
LMS J. Comput. Math. 17A (2014) (not read; unverified). -/
def LeftIdealEquivalent (I J : Submodule ℤ ℍ[ℚ,a,b]) : Prop :=
  ∃ γ : ℍ[ℚ,a,b], IsUnit γ ∧ J = I.map (LinearMap.mulRight ℤ γ)

end QuaternionAlgebra
