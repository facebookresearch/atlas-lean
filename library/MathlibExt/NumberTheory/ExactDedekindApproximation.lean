/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic

/-!
# Exact finite-place approximation in a Dedekind domain

Translate the desired shells to balls around shifted targets, and clear one denominator.
Apply the ideal Chinese remainder theorem simultaneously at the specified places and at
all the other primes of the denominator. At the latter places the residue to match is zero.

## References

* Pete L. Clark, *Quadratic Forms over Global Fields*, §2.1, Theorem 10, p. 5,
  <https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf>.
-/

namespace MathlibExt.NumberTheory

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped nonZeroDivisors

/-- **Exact orders at finitely many primes with no denominators elsewhere.**
In the fraction field of a Dedekind domain, prescribe an integer order for the difference
from a specified target at each prime in a finite set. One fraction realizes all orders
and is integral at every other prime. The multiplicative valuation uses the negative
of the additive order in its exponent.

Source: Pete L. Clark, *Quadratic Forms over Global Fields*, §2.1, Theorem 10, p. 5,
<https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf>. -/
public theorem exact_dedekind_approximation {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (x : HeightOneSpectrum R → K) (n : HeightOneSpectrum R → ℤ) :
    ∃ y : K, (∀ v ∈ S, v.valuation K (y-x v) = exp (-n v)) ∧ ∀ v ∉ S, v.valuation K y ≤ 1 := by
  classical
  choose z hz using fun v : HeightOneSpectrum R ↦ (v.valuation_surjective (K := K)) (exp (-n v))
  let t (v : HeightOneSpectrum R) := x v+z v
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) (S.image t)
  let D := algebraMap R K d.val
  have dn : D≠0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.prop
  have witness (v : S) : ∃ r : R, algebraMap R K r=D*t v := by
    obtain ⟨r,e⟩ := hd (t v) (Finset.mem_image_of_mem t v.prop)
    exact ⟨r,by simpa [D,Algebra.smul_def] using e⟩
  choose r hr using witness
  let T := S ∪ (Support.finite (R := R) D⁻¹).toFinset
  let target (v : HeightOneSpectrum R) := if h : v∈S then r ⟨v,h⟩ else 0
  let bound (v : HeightOneSpectrum R) := (v.valuation K D)*(if v∈S then exp (-n v) else 1)
  have bn (v : HeightOneSpectrum R) : bound v ≠ 0 := by
    dsimp [bound]; apply mul_ne_zero ((Valuation.ne_zero_iff _).mpr dn); split <;> simp
  choose k hk using fun v ↦ WithZero.exists_exp_neg_natCast_lt (bn v)
  obtain ⟨a,ha⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (fun v ↦ v.asIdeal) k
    (fun v _ ↦ v.prime) (fun _ _ _ _ ne eq ↦ ne (HeightOneSpectrum.ext eq)) (fun v ↦ target v)
  let y := algebraMap R K a / D
  have near (v : HeightOneSpectrum R) (hv : v∈T) :=
    ((intValuation_le_pow_iff_mem v _ _).mpr (ha v hv)).trans_lt (hk v)
  refine ⟨y,?_,?_⟩
  · intro v hv
    have H := near v (Finset.mem_union_left _ hv)
    change v.intValuation (a-target v) < bound v at H
    rw [← valuation_of_algebraMap (K := K)] at H
    change v.valuation K (algebraMap R K (a-target v)) < _ at H
    rw [map_sub,show target v=r ⟨v,hv⟩ by simp [target,hv],hr] at H
    have e : algebraMap R K a-D*t v=D*(y-t v) := by dsimp only [y]; field_simp
    rw [e,map_mul] at H; simp only [bound,hv,ite_true] at H
    have close := lt_of_mul_lt_mul_left H zero_le
    have sum : y-x v=(y-t v)+z v := by dsimp [t]; abel
    rw [sum,v.valuation K |>.map_add_eq_of_lt_right ((hz v).symm ▸ close),hz]
  · intro v hv
    change v.valuation K (algebraMap R K a / D) ≤ 1
    rw [map_div₀,div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr dn))]
    by_cases ht : v∈T
    · have H := near v ht
      simpa [bound,target,hv,← valuation_of_algebraMap (K := K)] using H.le
    · have notbad : v ∉ Support R D⁻¹ := fun h ↦
        ht (Finset.mem_union_right _ ((Support.finite (R := R) D⁻¹).mem_toFinset.mpr h))
      have ok : v.valuation K D⁻¹≤1 := le_of_not_gt notbad
      rw [map_inv₀,inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr dn))] at ok
      rw [valuation_of_algebraMap]; exact (intValuation_le_one v _).trans ok

end MathlibExt.NumberTheory
