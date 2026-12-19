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
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import MathlibExt.Algebra.Quaternion.LeftIdeal
public import MathlibExt.Algebra.Quaternion.Order

/-!
# Reduced norm and equivalence of lattices in a rational quaternion algebra

For `ℤ`-submodules of a rational quaternion algebra `ℍ[ℚ,a,b]`, where the reduced norm of `x` is
`(x * star x).re`: the reduced norm of a submodule, the nonnegative generator of the `ℤ`-submodule
of `ℚ` spanned by the reduced norms of its elements, and `0` when that span is not cyclic; and the
relation `J = I γ` for an invertible `γ`, under which two left ideals of an order are equivalent.

When every element has an integer reduced norm, the reduced norm of the submodule is their greatest
common divisor (`exists_leftIdealNorm_eq_gcd`). Elements of an order have integer reduced norms
(`IsOrder.exists_int_re_mul_star`), so for a nonzero submodule of an order in a definite algebra
(`a < 0` and `b < 0`), in particular for an integral left ideal of a maximal order of an algebra
ramified exactly at a prime and at infinity, the reduced norm is a positive integer, the greatest
common divisor of the reduced norms of the elements (`exists_leftIdealNorm_eq_gcd_of_le_isOrder`,
`exists_leftIdealNorm_eq_gcd_of_isLeftIdeal`).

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
order, the source defines its reduced norm as `gcd {nrd(α) : α ∈ I}`, and this definition gives
that positive integer (`exists_leftIdealNorm_eq_gcd_of_isLeftIdeal`); allowing any `ℤ`-submodule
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

open Polynomial in
/-- Every element `x` of an order `Λ` of `ℍ[ℚ,a,b]` (a finitely generated `ℤ`-submodule containing
`1`, closed under multiplication and spanning the algebra over `ℚ`) has an integer reduced norm
`nrd(x) = x x̄`. -/
theorem IsOrder.exists_int_re_mul_star {Λ : Submodule ℤ ℍ[ℚ,a,b]} (hΛ : IsOrder Λ)
    {x : ℍ[ℚ,a,b]} (hx : x ∈ Λ) : ∃ m : ℤ, (x * star x).re = m := by
  let S : Subalgebra ℤ ℍ[ℚ,a,b] :=
    { carrier := Λ
      mul_mem' := fun hx hy => hΛ.mul_mem hx hy
      one_mem' := hΛ.one_mem
      add_mem' := fun hx hy => Λ.add_mem hx hy
      zero_mem' := Λ.zero_mem
      algebraMap_mem' := fun n => by
        simpa [Algebra.algebraMap_eq_smul_one] using Λ.smul_mem n hΛ.one_mem }
  have hint : IsIntegral ℤ x := IsIntegral.of_mem_of_fg S hΛ.fg x hx
  by_cases hs : x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0
  · have hxr : x = ((x.re : ℚ) : ℍ[ℚ,a,b]) := by
      ext <;> simp [hs.1, hs.2.1, hs.2.2]
    let f : ℚ →ₐ[ℤ] ℍ[ℚ,a,b] := (Algebra.ofId ℚ ℍ[ℚ,a,b]).restrictScalars ℤ
    have hf : Function.Injective f := fun r s h => QuaternionAlgebra.coe_injective h
    have hr : IsIntegral ℤ x.re := (isIntegral_algHom_iff f hf).1 (by
      have : f x.re = x := hxr.symm
      rw [this]; exact hint)
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 hr
    refine ⟨k ^ 2, ?_⟩
    rw [hxr]
    simp only [re_mul, re_star, imI_star, imJ_star, imK_star, re_coe, imI_coe, imJ_coe, imK_coe]
    rw [← hk]
    simp [sq]
  · obtain ⟨p, hpm, hp⟩ := hint
    set t : ℚ := 2 * x.re
    set n : ℚ := (x * star x).re
    have hq : x * x - t • x + n • (1 : ℍ[ℚ,a,b]) = 0 := by
      ext <;> simp [t, n] <;> ring
    set q : ℚ[X] := X ^ 2 - C t * X + C n with hqdef
    have hqdeg : q.natDegree = 2 := by
      rw [hqdef]; compute_degree!
    have hqm : q.Monic := by
      rw [hqdef]; monicity!
    have hqx : aeval x q = 0 := by
      rw [hqdef]
      simp only [map_add, map_sub, map_mul, aeval_X_pow, aeval_X, aeval_C]
      rw [← hq, sq, Algebra.smul_def, Algebra.smul_def, mul_one]
    set g := p.map (algebraMap ℤ ℚ) with hgdef
    have hgx : aeval x g = 0 := by
      rw [hgdef, aeval_map_algebraMap, aeval_def]; exact hp
    have hdvd : q ∣ g := by
      have hr := modByMonic_add_div g q
      have hrx : aeval x (g %ₘ q) = 0 := by
        have := congrArg (aeval x) hr
        rwa [map_add, map_mul, hqx, zero_mul, add_zero, hgx] at this
      have hdeg : (g %ₘ q).natDegree ≤ 1 := by
        have := natDegree_modByMonic_lt g hqm (fun h => by simp [h] at hqdeg)
        omega
      obtain ⟨c1, c0, hc⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
      rw [hc] at hrx
      simp only [map_add, map_mul, aeval_X, aeval_C] at hrx
      have hcomp := fun (f : ℍ[ℚ,a,b] → ℚ) => congrArg f hrx
      have h1 := hcomp QuaternionAlgebra.imI
      have h2 := hcomp QuaternionAlgebra.imJ
      have h3 := hcomp QuaternionAlgebra.imK
      have h0 := hcomp QuaternionAlgebra.re
      simp only [algebraMap_eq, re_add, re_mul, mul_zero, zero_mul, add_zero, sub_zero, re_zero,
        imI_add, imI_mul, imI_zero, mul_eq_zero, imJ_add, imJ_mul, imJ_zero, imK_add, imK_mul,
        imK_zero] at h0 h1 h2 h3
      have hc1 : c1 = 0 := by
        by_contra hc1
        exact hs ⟨(h1.resolve_left hc1), (h2.resolve_left hc1), (h3.resolve_left hc1)⟩
      have hc0 : c0 = 0 := by simpa [hc1] using h0
      exact (modByMonic_eq_zero_iff_dvd hqm).1 (by rw [hc, hc1, hc0]; simp)
    obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := ℚ) hpm hdvd
    rw [hqm.leadingCoeff, C_1, mul_one] at hg'
    refine ⟨g'.coeff 0, ?_⟩
    have := congrArg (fun r : ℚ[X] => r.coeff 0) hg'
    simp only [coeff_map, hqdef] at this
    have h0 : (X ^ 2 - C t * X + C n : ℚ[X]).coeff 0 = n := by simp
    rw [h0, eq_intCast] at this
    exact this.symm

/-- In a definite algebra, `a < 0` and `b < 0`, a nonzero `x` has a positive reduced norm. -/
private theorem re_mul_star_pos (ha : a < 0) (hb : b < 0) {x : ℍ[ℚ,a,b]} (hx : x ≠ 0) :
    0 < (x * star x).re := by
  have he : (x * star x).re =
      x.re ^ 2 + (-a) * x.imI ^ 2 + (-b) * x.imJ ^ 2 + (a * b) * x.imK ^ 2 := by
    simp; ring
  rw [he]
  have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
  by_contra h
  replace h := not_lt.1 h
  have t1 : 0 ≤ x.re ^ 2 := sq_nonneg _
  have t2 : 0 ≤ (-a) * x.imI ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have t3 : 0 ≤ (-b) * x.imJ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have t4 : 0 ≤ (a * b) * x.imK ^ 2 := mul_nonneg hab.le (sq_nonneg _)
  have e1 : x.re = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
  have e2 : x.imI = 0 := (pow_eq_zero_iff two_ne_zero).1
    ((mul_eq_zero.1 (show (-a) * x.imI ^ 2 = 0 by linarith)).resolve_left (by linarith))
  have e3 : x.imJ = 0 := (pow_eq_zero_iff two_ne_zero).1
    ((mul_eq_zero.1 (show (-b) * x.imJ ^ 2 = 0 by linarith)).resolve_left (by linarith))
  have e4 : x.imK = 0 := (pow_eq_zero_iff two_ne_zero).1
    ((mul_eq_zero.1 (show (a * b) * x.imK ^ 2 = 0 by linarith)).resolve_left hab.ne')
  exact hx (by ext <;> simp [e1, e2, e3, e4])

/-- Let `ℍ[ℚ,a,b]` be definite, `a < 0` and `b < 0`, let `Λ` be an order of it and let `I ≠ 0` be a
`ℤ`-submodule contained in `Λ`. Then `leftIdealNorm I` is a positive integer `n`, the greatest
common divisor of the reduced norms `nrd(x) = x x̄` of the elements of `I`: `n` divides every
`nrd(x)` with `x ∈ I`, and every common natural divisor of them divides `n`. -/
theorem exists_leftIdealNorm_eq_gcd_of_le_isOrder (ha : a < 0) (hb : b < 0)
    {Λ I : Submodule ℤ ℍ[ℚ,a,b]} (hΛ : IsOrder Λ) (hIΛ : I ≤ Λ) (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ leftIdealNorm I = n ∧ (∀ x ∈ I, ∃ m : ℤ, (x * star x).re = n * m) ∧
      ∀ d : ℕ, (∀ x ∈ I, ∃ m : ℤ, (x * star x).re = d * m) → d ∣ n := by
  obtain ⟨n, hn, hdiv, hgcd⟩ :=
    exists_leftIdealNorm_eq_gcd fun x hx => hΛ.exists_int_re_mul_star (hIΛ hx)
  refine ⟨n, Nat.pos_of_ne_zero fun h0 => ?_, hn, hdiv, hgcd⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨m, hm⟩ := hdiv x hx
  have hpos := re_mul_star_pos ha hb hx0
  rw [hm, h0] at hpos
  simp at hpos

/-- **Reduced norm of an integral left ideal.** Let `ℍ[ℚ,a,b]` be definite (`a < 0` and `b < 0`)
and ramified at exactly the primes dividing `p` (for a prime `p`, the algebra `B_{p,∞}` ramified
exactly at `p` and at infinity), let `Λ` be a maximal order of it, and let `I`
be an integral left ideal of `Λ`: a left ideal of `Λ` (a full `ℤ`-lattice with `Λ I ⊆ I`)
contained in `Λ`. Then `leftIdealNorm I` is a positive integer `n`, the greatest common divisor
`gcd {nrd(α) : α ∈ I}` of the reduced norms `nrd(α) = α ᾱ` of the elements of `I`: `n` divides
every `nrd(α)` with `α ∈ I`, and every common natural divisor of them divides `n`. The proof uses
only that `a < 0`, `b < 0`, that `Λ` is an order and that `I ⊆ Λ` is nonzero
(`exists_leftIdealNorm_eq_gcd_of_le_isOrder`). That the reduced norms are integers and that `n`
is positive are derived here.

Source: [D. Kohel, K. Lauter, C. Petit and J.-P. Tignol, *On the quaternion ℓ-isogeny path
problem*, arXiv:1406.0981v1 (2014), §2.4, p. 5 (the reduced norm of a left ideal of a maximal
order as the gcd of the reduced norms of its elements)][kohel2014quaternion]; refereed version:
LMS J. Comput. Math. 17A (2014) (not read; unverified). -/
theorem exists_leftIdealNorm_eq_gcd_of_isLeftIdeal {p : ℕ}
    (hab : IsDefiniteRamifiedExactlyAt a b p) {Λ I : Submodule ℤ ℍ[ℚ,a,b]}
    (hΛ : IsMaximalOrder Λ) (hI : IsLeftIdeal Λ I) (hIΛ : I ≤ Λ) :
    ∃ n : ℕ, 0 < n ∧ leftIdealNorm I = n ∧ (∀ x ∈ I, ∃ m : ℤ, (x * star x).re = n * m) ∧
      ∀ d : ℕ, (∀ x ∈ I, ∃ m : ℤ, (x * star x).re = d * m) → d ∣ n := by
  refine exists_leftIdealNorm_eq_gcd_of_le_isOrder hab.neg_left hab.neg_right hΛ.isOrder hIΛ ?_
  rintro rfl
  have h := hI.2.1
  rw [Submodule.bot_coe, Submodule.span_zero_singleton] at h
  exact bot_ne_top h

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
