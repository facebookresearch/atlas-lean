/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nullstellensatz
import MathlibExt.RingTheory.MvPolynomial.FiniteBasisPresentation

/-!
# Finite fibers of homogeneous polynomial maps

Source: [AIM-LOGIC-0148] Question 36 (Jarden), AIM Problem Lists,
Workshop: Extensions of Hilbert's tenth problem,
`aim-logic-notes.json` notes[147],
https://aimath.org/WWN/hilberts10th/hilberts10th.pdf
UnsolvedMath record `AIM-LOGIC-0148`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Clause list (every item appears in the formal text below):
- (C1) `m : ℕ`: number of variables `x₁, …, xₘ`; quantifier domain `Fin m → Complex`.
- (C2) `n : ℕ`: number of polynomials / equations; index domain `Fin n`.
- (C3) `d : ℕ`: common homogeneous degree.
- (C4) `f : Fin n → MvPolynomial (Fin m) Complex`: the tuple `f₁, …, fₙ ∈ ℂ[x₁, …, xₘ]`.
- (C5) homogeneity: `∀ i, (f i).IsHomogeneous d`.
- (C6) isolated common zero, exactly `{0}`:
  `∀ x, (∀ i, eval x (f i) = 0) ↔ x = 0`.
- (C7) `b : Fin n → Complex`: arbitrary values `b₁, …, bₙ ∈ ℂ`.
- (C8) fiber variety `V(f₁(x⃗) = b₁, …, fₙ(x⃗) = bₙ)`:
  `{x : Fin m → Complex | ∀ i, eval x (f i) = b i}`.
- (C9) claim: that fiber is finite for every `b`: `Set.Finite` of the fiber.
-/

@[expose] public section

namespace MathlibExt.Algebra.JardenFiniteFiberClaimWanted

/-- Finite fibers of an isolated homogeneous system ([AIM-LOGIC-0148],
Question 36 (Jarden), AIM Problem Lists, Workshop: Extensions of
Hilbert's tenth problem, `aim-logic-notes.json` notes[147]):
`f₁, …, fₙ ∈ ℂ[x₁, …, xₘ]` homogeneous of degree `d` whose only common
zero is `(0, …, 0)` have `V(f₁(x⃗) = b₁, …, fₙ(x⃗) = bₙ)` finite for all
`b₁, …, bₙ ∈ ℂ`. -/
def conjecture : Prop :=
  ∀ (m n d : ℕ) (f : Fin n → MvPolynomial (Fin m) Complex),
    (∀ i, (f i).IsHomogeneous d) →
    (∀ x : Fin m → Complex, (∀ i, MvPolynomial.eval x (f i) = 0) ↔ x = 0) →
    ∀ (b : Fin n → Complex),
      Set.Finite {x : Fin m → Complex | ∀ i, MvPolynomial.eval x (f i) = b i}

open MvPolynomial

private lemma exists_pow_vars_le {K σ ι : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    (f : ι → MvPolynomial σ K) (hz : ∀ x, (∀ i, eval x (f i) = 0) → x = 0) :
    ∃ N : ℕ, idealOfVars σ K ^ N ≤ Ideal.span (Set.range f) := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (fg_idealOfVars σ K)
  rw [idealOfVars, Ideal.span_le, ← vanishingIdeal_zeroLocus_eq_radical (K := K)]
  rintro _ ⟨j, rfl⟩ x hx
  have hx0 := hz x fun i => hx (f i) (Ideal.subset_span (Set.mem_range_self i))
  simp [hx0]

-- In the quotient, a generator of positive degree becomes a scalar. Thus the surviving
-- terms of the degree-k component of g * f come from terms of g of degree strictly below k.
private lemma component_mul_mem {K σ A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (q : MvPolynomial σ K →ₐ[K] A) (V : Submodule K A) {k d : ℕ} (hd : 0 < d)
    (ih : ∀ l < k, ∀ p : MvPolynomial σ K, p.IsHomogeneous l → q p ∈ V)
    {f : MvPolynomial σ K} (hf : f.IsHomogeneous d) {b : K} (hb : q f = algebraMap K A b)
    (g : MvPolynomial σ K) : q (homogeneousComponent k (g * f)) ∈ V := by
  induction g using MvPolynomial.induction_on' with
  | add p r hp hr => simpa only [add_mul, map_add] using V.add_mem hp hr
  | monomial e c =>
    have he := isHomogeneous_monomial (d := e) c rfl
    rw [homogeneousComponent_of_mem (he.mul hf)]
    split_ifs with h
    · rw [map_mul, hb, ← Algebra.commutes, ← Algebra.smul_def]
      exact V.smul_mem _ (ih e.degree (by omega) _ he)
    · rw [map_zero]
      exact V.zero_mem

private lemma finite_of_scalar_images {K σ ι A : Type*} [CommSemiring K] [Semiring A]
    [Algebra K A] [Finite σ] {N d : ℕ} (hd : 0 < d) (f : ι → MvPolynomial σ K)
    (hf : ∀ i, (f i).IsHomogeneous d) (hN : idealOfVars σ K ^ N ≤ Ideal.span (Set.range f))
    (q : MvPolynomial σ K →ₐ[K] A) (hq : Function.Surjective q)
    (b : ι → K) (hb : ∀ i, q (f i) = algebraMap K A (b i)) : Module.Finite K A := by
  let L := q.toLinearMap.comp (restrictTotalDegree σ K N).subtype
  have bounded (k : ℕ) : ∀ p : MvPolynomial σ K, p.IsHomogeneous k → q p ∈ LinearMap.range L := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp
      by_cases hk : k ≤ N
      · exact ⟨⟨p, (mem_restrictTotalDegree σ N p).2 (hp.totalDegree_le.trans hk)⟩, rfl⟩
      · have hmem := hN ((mem_pow_idealOfVars_iff' N p).2 fun e he => hp.coeff_eq_zero (by omega))
        obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
        rw [← homogeneousComponent_eq_self hp, ← hc, Finsupp.sum, map_sum, map_sum]
        exact (LinearMap.range L).sum_mem fun i _ => by
          rw [smul_eq_mul]
          exact component_mul_mem q _ hd ih (hf i) (hb i) (c i)
  apply Module.Finite.of_surjective L
  intro a
  obtain ⟨p, rfl⟩ := hq a
  change q p ∈ LinearMap.range L
  rw [← sum_homogeneousComponent p, map_sum]
  exact (LinearMap.range L).sum_mem fun k _ => bounded k _ (homogeneousComponent_isHomogeneous k p)

/--
Resolved true: Resolved true by the source's own solution: the AIM list (Extensions of Hilbert's
tenth problem, Question 36, Jarden) notes that an infinite fiber would make the projective
closure of the homogenized system positive-dimensional, so it would meet the hyperplane at
infinity in a nonzero common zero of the f_i. Source: AIM Problem Lists, Extensions of Hilbert's
tenth problem (hilberts10th.pdf), Question 36 (Jarden) and its Solution paragraph,
https://aimath.org/WWN/hilberts10th/hilberts10th.pdf. Moved from
`OpenConjectures/Algebra/JardenFiniteFiberClaim`.
-/
public theorem conjecture_holds : conjecture := by
  intro m n d f hf hz b
  by_cases hd : d = 0
  · subst d
    apply (Set.finite_singleton (0 : Fin m → ℂ)).subset
    intro x _
    apply (hz x).mp
    intro i
    simpa only [zero_smul, pow_zero, one_mul, (hz 0).mpr rfl i] using
      ((hf i).eval_smul 0 x).symm
  obtain ⟨N, hN⟩ := exists_pow_vars_le f fun x => (hz x).mp
  let F (i : Fin n) := f i - C (b i)
  let I := Ideal.span (Set.range F)
  let A := MvPolynomial (Fin m) ℂ ⧸ I
  let q := Ideal.Quotient.mkₐ ℂ I
  have hb (i : Fin n) : q (f i) = algebraMap ℂ A (b i) := by
    have hi : q (f i - C (b i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self (f := F) i))
    exact sub_eq_zero.mp ((map_sub q _ _).symm.trans hi)
  let : Module.Finite ℂ A := finite_of_scalar_images (Nat.pos_of_ne_zero hd) f hf hN q
    (Ideal.Quotient.mkₐ_surjective ℂ I) b hb
  have h := Finite.of_equiv (A →ₐ[ℂ] ℂ)
    (algHomEquivOfQuotient (equations := F) (AlgEquiv.refl : A ≃ₐ[ℂ] A) ℂ)
  change Finite {x : Fin m → ℂ // ∀ i, eval x (f i) = b i}
  simpa only [IsSolution, F, map_sub, aeval_C, Algebra.algebraMap_self_apply, sub_eq_zero,
    aeval_eq_eval] using h

end MathlibExt.Algebra.JardenFiniteFiberClaimWanted
