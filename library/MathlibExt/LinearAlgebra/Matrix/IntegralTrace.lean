/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import MathlibExt.LinearAlgebra.Eigenspace.CharpolyPowTrace

/-!
# Traces of integral matrices over a field

Let `O` be a subring of a field which is integrally closed in that field, and let `M` be a square
matrix over the field annihilated by a monic polynomial with coefficients in `O`. Then the trace of
`M` lies in `O`, and the trace of `M ^ p` differs from the `p`-th power of the trace of `M` by `p`
times an element of `O`, for every prime `p`.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.Matrix.IntegralTrace.Internal

/-- In a commutative ring, a sum of `p`-th powers is congruent to the `p`-th power of the sum
modulo `p`, for every prime `p`. -/
private theorem dvd_sum_pow_sub_sum_pow {A : Type*} [CommRing A] (p : ℕ) [hp : Fact p.Prime]
    (s : Multiset A) : (p : A) ∣ (s.map (· ^ p)).sum - s.sum ^ p := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  rcases subsingleton_or_nontrivial (A ⧸ Ideal.span {(p : A)}) with h | h
  · exact Subsingleton.elim _ _
  · have h0 : (p : A ⧸ Ideal.span {(p : A)}) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : A)})),
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    have : CharP (A ⧸ Ideal.span {(p : A)}) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h0
    rw [map_sub, map_pow, map_multiset_sum, map_multiset_sum, multiset_sum_pow_char,
      Multiset.map_map, Multiset.map_map, sub_eq_zero]
    simp

variable {K : Type*} [Field K] (O : Subring K) [IsIntegrallyClosedIn O K]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- For `O` integrally closed in `K`, `M` integral: `tr M ∈ O`, `tr (M ^ p) - (tr M) ^ p ∈ p O`. -/
theorem trace_mem_and_exists (p : ℕ) [hp : Fact p.Prime] (M : Matrix n n K)
    {q : Polynomial O} (hq : q.Monic) (h : Polynomial.aeval M q = 0) :
    M.trace ∈ O ∧ ∃ g ∈ O, (M ^ p).trace - M.trace ^ p = p * g := by
  let E := AlgebraicClosure K
  let T : (n → K) →ₗ[K] (n → K) := Matrix.toLin' M
  let s := ((T.charpoly).map (algebraMap K E)).roots
  have htr : ∀ k : ℕ, (s.map (· ^ k)).sum = algebraMap K E (M ^ k).trace := by
    intro k
    have h1 := LinearMap.sum_roots_charpoly_map_pow_eq_trace_pow E T k
    rw [h1, ← Matrix.toLin'_pow, Matrix.trace_toLin'_eq]
  -- the roots of the characteristic polynomial are integral
  let f : K →ₐ[O] E := IsScalarTower.toAlgHom O K E
  have h3 : Polynomial.aeval (f.mapMatrix M) (q.map (algebraMap O E)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, h, map_zero]
  have hint : ∀ z ∈ s, IsIntegral O z := by
    intro z hz
    have hz1 : ((f.mapMatrix M).charpoly).IsRoot z := by
      have h1 := (Polynomial.mem_roots'.mp hz).2
      have h2 : T.charpoly = M.charpoly := Matrix.charpoly_toLin' M
      rwa [h2, ← Matrix.charpoly_map] at h1
    rw [← Matrix.mem_spectrum_iff_isRoot_charpoly] at hz1
    have h2 := spectrum.subset_polynomial_aeval (𝕜 := E) (f.mapMatrix M)
      (q.map (algebraMap O E)) ⟨z, hz1, rfl⟩
    rw [h3] at h2
    have : Nontrivial (Matrix n n E) := by
      by_contra hne
      rw [not_nontrivial_iff_subsingleton] at hne
      exact h2 (isUnit_of_subsingleton _)
    rw [spectrum.zero_eq, Set.mem_singleton_iff] at h2
    exact ⟨q, hq, (Polynomial.eval_map _ _).symm.trans h2⟩
  let O' := integralClosure O E
  obtain ⟨t, ht⟩ : ∃ t : Multiset O', t.map (Subtype.val) = s :=
    ⟨s.attach.map fun z ↦ ⟨z.1, hint z.1 z.2⟩, by
      rw [Multiset.map_map]
      exact Multiset.attach_map_val s⟩
  have hdesc : ∀ x : K, IsIntegral O (algebraMap K E x) → x ∈ O := by
    intro x hx
    have hx' : IsIntegral O x := isIntegral_algebraMap_iff.mp hx
    obtain ⟨y, hy⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := O) (A := K)).mp hx'
    rw [← hy]
    exact y.2
  have hsum1 : algebraMap K E M.trace = ((t.sum : O') : E) := by
    have h1 := htr 1
    simp only [pow_one, Multiset.map_id'] at h1
    rw [← h1, ← ht]
    exact (map_multiset_sum O'.val t).symm
  have hsump : algebraMap K E (M ^ p).trace = (((t.map (· ^ p)).sum : O') : E) := by
    rw [← htr p, ← ht, Multiset.map_map]
    refine Eq.trans ?_ (map_multiset_sum O'.val _).symm
    rw [Multiset.map_map]
    rfl
  refine ⟨hdesc _ (by rw [hsum1]; exact t.sum.2), ?_⟩
  obtain ⟨g', hg'⟩ := dvd_sum_pow_sub_sum_pow p t
  have hdiff : algebraMap K E ((M ^ p).trace - M.trace ^ p) = p * (g' : E) := by
    rw [map_sub, map_pow, hsump, hsum1]
    have := congrArg (Subtype.val : O' → E) hg'
    simpa using this
  by_cases hp0 : (p : K) = 0
  · refine ⟨0, O.zero_mem, ?_⟩
    apply (algebraMap K E).injective
    rw [hdiff, ← map_natCast (algebraMap K E), hp0, map_zero, zero_mul, zero_mul, map_zero]
  · refine ⟨((M ^ p).trace - M.trace ^ p) / p, hdesc _ ?_, by field_simp⟩
    have h1 : algebraMap K E (((M ^ p).trace - M.trace ^ p) / p) = g' := by
      have hp0' : (p : E) ≠ 0 := by
        rw [← map_natCast (algebraMap K E)]
        exact (map_ne_zero _).mpr hp0
      rw [map_div₀, hdiff, map_natCast]
      field_simp
    rw [h1]
    exact g'.2

end MathlibExt.LinearAlgebra.Matrix.IntegralTrace.Internal
