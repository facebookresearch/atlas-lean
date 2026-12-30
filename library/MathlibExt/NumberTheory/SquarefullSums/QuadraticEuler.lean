/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.IdealFactors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A finite Euler bound for ideals in an imaginary quadratic field

An exponent vector for each ideal suffices for an upper bound. The same
factor can occur twice, so the local bound always has a square.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset NumberField

private theorem sum_le_geometric_product {M ι : Type*} [CommMonoid M] [Fintype ι]
    (s : Finset M) (g : ι → M) (w : M →* ℝ) (hs : ∀ x ∈ s, x ∈ Submonoid.closure (Set.range g))
    (h0 : ∀ i, 0 ≤ w (g i)) (h1 : ∀ i, w (g i) < 1) :
    ∑ x ∈ s, w x ≤ ∏ i, (1 - w (g i))⁻¹ := by
  classical
  choose! a ha using fun x hx => Submonoid.mem_closure_range_iff_of_fintype.mp (hs x hx)
  let t (i : ι) := s.image fun x => a x i
  have hi : Set.InjOn a (s : Set M) := by
    intro x hx y hy he
    rw [ha x hx, he, ← ha y hy]
  calc
    _ ≤ ∑ b ∈ Fintype.piFinset t, ∏ i, w (g i) ^ b i := by
      apply sum_le_sum_of_injOn a hi
      · intro b hb
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
        exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx
      · intro x hx
        exact le_of_eq (by conv => lhs; rw [ha x hx, map_prod]; simp only [map_pow])
      · exact fun b _ _ => prod_nonneg fun i _ => pow_nonneg (h0 i) _
    _ = ∏ i, ∑ n ∈ t i, w (g i) ^ n := (prod_univ_sum t fun i n => w (g i) ^ n).symm
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => pow_nonneg (h0 i) _)
      exact fun i _ => sum_le_hasSum _ (fun n _ => pow_nonneg (h0 i) n)
        (hasSum_geometric_of_lt_one (h0 i) (h1 i))

namespace Imaginary

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

private def normWeight (K : Type) [Field K] [NumberField K] (r : ℝ) :
    Ideal (𝓞 K) →* ℝ where
  toFun I := (Ideal.absNorm I : ℝ) ^ (-r)
  map_one' := by simp
  map_mul' I J := by
    rw [map_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

include E in
/-- For p prime and the quadratic field `E` of discriminant −4p, sum the
negative r-th powers of norms over any finite set of nonzero ideals of norm
at most T. For r positive, two geometric factors per rational prime suffice. -/
theorem euler_bound {r : ℝ} (hr : 0 < r) (T : ℕ) (s : Finset (Ideal (𝓞 K)))
    (hs : ∀ I ∈ s, I ≠ 0 ∧ Ideal.absNorm I ≤ T) :
    ∑ I ∈ s, (Ideal.absNorm I : ℝ) ^ (-r) ≤
      ∏ q ∈ Nat.primesLE T, ((1 - (localNorm p q : ℝ) ^ (-r))⁻¹) ^ 2 := by
  let g (i : Nat.primesLE T × Bool) := E.factor i.1 i.2
  have hn (i : Nat.primesLE T × Bool) :
      normWeight K r (g i) = (localNorm p i.1 : ℝ) ^ (-r) := by
    change (Ideal.absNorm (E.factor _ _) : ℝ) ^ (-r) = _
    rw [E.norm_factor (Nat.prime_of_mem_primesLE i.1.property)]
  have hgen (I) (hi : I ∈ s) : I ∈ Submonoid.closure (Set.range g) := by
    refine E.factor_induction I (hs I hi).1 (one_mem _) (fun _ _ => mul_mem) ?_
    intro q hq hd b
    have hp : 0 < Ideal.absNorm I :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hs I hi).1)
    have hqT : q ∈ Nat.primesLE T := Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hp hd).trans (hs I hi).2, hq⟩
    exact Submonoid.subset_closure ⟨(⟨q, hqT⟩, b), rfl⟩
  have h1 (i : Nat.primesLE T × Bool) : normWeight K r (g i) < 1 := by
    rw [hn]
    apply Real.rpow_lt_one_of_one_lt_of_neg _ (neg_neg_of_pos hr)
    exact_mod_cast ((Nat.prime_of_mem_primesLE i.1.property).one_lt.trans_le (le_localNorm p _))
  refine (sum_le_geometric_product s g (normWeight K r) hgen
    (fun i => by rw [hn]; positivity) h1).trans_eq ?_
  simp only [hn, Fintype.prod_prod_type, Fintype.prod_bool, ← sq]
  exact prod_coe_sort (Nat.primesLE T) (fun q => ((1 - (localNorm p q : ℝ) ^ (-r))⁻¹) ^ 2)

end Imaginary

end MathlibExt.NumberTheory.SquarefullSums
