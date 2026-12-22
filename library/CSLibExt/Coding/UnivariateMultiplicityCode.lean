/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.HasseDeriv

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-!
# Univariate multiplicity codes

The code is the range of `encode`: at each point the encoder records a block consisting of the
ordinary iterated derivatives of orders `0 ≤ j < s`. Over a prime field with the degree cutoff
at most the characteristic, when two distinct polynomials agree in a block, their difference has
root multiplicity at least the block size at that point. Counting roots with multiplicity proves
injectivity and the rate `R = k / (s * n)` when `k ≤ s * n`, and the relative block-distance bound
`1 - k / (s * n)` without requiring `k ≤ s * n`; all three assume distinct evaluation points and
`k ≤ p`, and the rate and distance statements also assume `0 < s` and `0 < n`. In the injective
regime `k ≤ s * n`, the distance bound reads `1 - R`.

## References

* Swastik Kopparty, "List-Decoding Multiplicity Codes", *Theory of Computing* 11 (5), 2015,
  pp. 149–182, Definitions 2.1, 2.2 and 2.4 and Lemmas 2.3 and 2.5, pp. 156–157.
  https://theoryofcomputing.org/articles/v011a005/
  The source uses Hasse derivatives on the whole field in the univariate case; here we use
  ordinary derivatives at a selected set of points of a prime field, with a degree cutoff that
  lets factorial scaling preserve vanishing.
* Swastik Kopparty, Shubhangi Saraf, and Sergey Yekhanin, "High-Rate Codes with Sublinear-Time
  Decoding", *Journal of the ACM* 61 (5), 2014, Article 28, which introduced multiplicity codes
  and is credited by Kopparty's Definition 2.4 and Lemma 2.5. https://doi.org/10.1145/2629416
-/

namespace Cslib.CodingTheory.UnivariateMultiplicity

open Polynomial Finset

variable {p n k s : ℕ} [Fact p.Prime]

/-- **Univariate multiplicity code.** Over the prime field $\mathbb{F}_p$, the order-$s$ encoder
maps the polynomials of degree less than $k$ linearly into $(\mathbb{F}_p^s)^n$. For the points
$\alpha_i$ it sends $f$ to the blocks $(f^{(j)}(\alpha_i))_{0 \le j < s}$, where $f^{(j)}$ is the
$j$-fold ordinary derivative and $f^{(0)}=f$. The code is the range of this map. No distinctness
or size condition is needed to define the encoder, and a zero length or order gives empty words
or blocks, respectively. See Kopparty, *List-Decoding Multiplicity Codes*, Definition 2.4,
p. 157, for the Hasse-derivative construction on the whole field. -/
noncomputable def encode (α : Fin n → ZMod p) (k s : ℕ) :
    degreeLT (ZMod p) k →ₗ[ZMod p] (Fin n → Fin s → ZMod p) :=
  LinearMap.domRestrict (LinearMap.pi fun i ↦ LinearMap.pi fun j : Fin s ↦
    (LinearMap.proj i).comp ((ReedSolomon.encodeLin α).comp (j.val.factorial • hasseDeriv j.val)))
    (degreeLT (ZMod p) k)

/-- **Coordinate of the multiplicity encoder.** For any points in the prime field
$\mathbb{F}_p$ and any polynomial of degree less than $k$, entry $j$ of block $i$ in the
order-$s$ encoding is the ordinary $j$-fold derivative evaluated at $\alpha_i$. -/
theorem encode_apply (α : Fin n → ZMod p) (f : degreeLT (ZMod p) k) (i : Fin n) (j : Fin s) :
    encode α k s f i j = ((derivative^[j.val]) (f : (ZMod p)[X])).eval (α i) := by
  unfold encode
  simp only [LinearMap.domRestrict_apply, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, factorial_smul_hasseDeriv, ReedSolomon.encodeLin, LinearMap.coe_mk,
    AddHom.coe_mk, ReedSolomon.encode]

private theorem le_rootMultiplicity_of_encode_block_eq_zero (α : Fin n → ZMod p)
    (hkp : k ≤ p) {f : degreeLT (ZMod p) k} (hf : (f : (ZMod p)[X]) ≠ 0) {i : Fin n}
    (hi : encode α k s f i = 0) : s ≤ (f : (ZMod p)[X]).rootMultiplicity (α i) := by
  by_contra! hs
  let j := (f : (ZMod p)[X]).rootMultiplicity (α i)
  have hjdeg : j ≤ (f : (ZMod p)[X]).natDegree := by
    change (f : (ZMod p)[X]).rootMultiplicity (α i) ≤ _
    rw [← count_roots]
    exact (Multiset.count_le_card _ _).trans (card_roots' _)
  have hfdeg := (natDegree_lt_iff_degree_lt hf).mpr (mem_degreeLT.mp f.property)
  have hjp : j < p := (hjdeg.trans_lt hfdeg).trans_le hkp
  have hfac : (j.factorial : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial, not_le]
  have h := congrFun hi (⟨j, hs⟩ : Fin s)
  rw [encode_apply, Pi.zero_apply] at h
  change (derivative^[j] (f : (ZMod p)[X])).eval (α i) = 0 at h
  rw [eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul] at h
  exact eval_divByMonic_pow_rootMultiplicity_ne_zero _ hf ((mul_eq_zero.mp h).resolve_left hfac)

private theorem mul_card_zero_blocks_le_natDegree {α : Fin n → ZMod p}
    (hα : Function.Injective α) (hkp : k ≤ p) {f : degreeLT (ZMod p) k}
    (hf : (f : (ZMod p)[X]) ≠ 0) :
    s * #{i | encode α k s f i = 0} ≤ (f : (ZMod p)[X]).natDegree := by
  classical
  let I : Finset (Fin n) := {i | encode α k s f i = 0}
  let A := I.image α
  let roots := (f : (ZMod p)[X]).roots
  calc
    s * I.card = ∑ _a ∈ A, s := by simp [A, Finset.card_image_of_injective _ hα, Nat.mul_comm]
    _ ≤ ∑ a ∈ A, roots.count a := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      rw [count_roots]
      exact le_rootMultiplicity_of_encode_block_eq_zero α hkp hf (Finset.mem_filter.mp hi).2
    _ ≤ ∑ a ∈ A ∪ roots.toFinset, roots.count a :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = roots.card := Multiset.sum_count_eq_card fun a ha ↦
      Finset.mem_union_right A (Multiset.mem_toFinset.mpr ha)
    _ ≤ (f : (ZMod p)[X]).natDegree := card_roots' _

/-- **Injectivity of the multiplicity encoder.** Over a prime field of size $p$, if the $n$
points are distinct and $k \le p$ and $k \le sn$, the order-$s$ encoder is injective on
polynomials of degree less than $k$. -/
theorem encode_injective {α : Fin n → ZMod p} (hα : Function.Injective α)
    (hkp : k ≤ p) (hk : k ≤ s * n) : Function.Injective (encode α k s) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro f h
  by_contra hf
  have hf' : (f : (ZMod p)[X]) ≠ 0 := by
    intro he
    exact hf (Subtype.ext he)
  have hdeg := (natDegree_lt_iff_degree_lt hf').mpr (mem_degreeLT.mp f.property)
  have hcount := mul_card_zero_blocks_le_natDegree (s := s) hα hkp hf'
  classical
  rw [h] at hcount
  simp only [Pi.zero_apply, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hcount
  exact (not_lt_of_ge (hk.trans hcount)) hdeg

/-- **Rate of the univariate multiplicity code.** Over a prime field of size $p$, if the $n$
points are distinct, $n,s>0$, $k\le p$ and $k\le sn$, the dimension of the image divided by
its scalar length $sn$ is $k/(sn)$. -/
theorem rate_encode {α : Fin n → ZMod p} (hα : Function.Injective α)
    (hkp : k ≤ p) (hk : k ≤ s * n) (_hs : 0 < s) (_hn : 0 < n) :
    (Module.finrank (ZMod p) (LinearMap.range (encode α k s)) : ℝ) / ((s : ℝ) * n) =
      (k : ℝ) / ((s : ℝ) * n) := by
  rw [LinearMap.finrank_range_of_inj (encode_injective hα hkp hk),
    (degreeLTEquiv (ZMod p) k).finrank_eq, Module.finrank_fin_fun]

/-- **Relative block-distance bound for univariate multiplicity codes.** Over a prime field
of size $p$, if the $n$ points are distinct, $n,s>0$, and $k\le p$, any two distinct
polynomials of degree less than $k$ give codewords whose fraction of differing blocks is at
least $1-k/(sn)$. A block counts once regardless of how many of its entries differ. -/
theorem le_relative_hammingDist_encode {α : Fin n → ZMod p} (hα : Function.Injective α)
    (hkp : k ≤ p) (hs : 0 < s) (hn : 0 < n)
    {f g : degreeLT (ZMod p) k} (hfg : f ≠ g) :
    1 - (k : ℝ) / ((s : ℝ) * n) ≤
      (hammingDist (encode α k s f) (encode α k s g) : ℝ) / n := by
  classical
  have hne : ((f - g : degreeLT (ZMod p) k) : (ZMod p)[X]) ≠ 0 := by
    intro he
    exact sub_ne_zero.mpr hfg (Subtype.ext he)
  have hdeg := (natDegree_lt_iff_degree_lt hne).mpr (mem_degreeLT.mp (f - g).property)
  let z := encode α k s (f - g)
  have hcount : s * #{i | z i = 0} < k :=
    (mul_card_zero_blocks_le_natDegree (s := s) hα hkp hne).trans_lt hdeg
  have hsum : #{i | z i = 0} + hammingNorm z = n := by
    simpa only [hammingNorm, ne_eq, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ z i = 0)
  have hdist : hammingDist (encode α k s f) (encode α k s g) = hammingNorm z := by
    rw [hammingDist_comm]
    simpa only [z, map_sub, sub_eq_neg_add] using
      hammingDist_eq_hammingNorm (encode α k s g) (encode α k s f)
  have hcount' : (s : ℝ) * (#{i | z i = 0} : ℝ) ≤ k := by exact_mod_cast hcount.le
  have hsum' : (#{i | z i = 0} : ℝ) + hammingNorm z = n := by exact_mod_cast hsum
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hdist, le_div_iff₀ hn']
  apply (le_of_mul_le_mul_left ?_ hs')
  calc
    (s : ℝ) * ((1 - (k : ℝ) / ((s : ℝ) * n)) * n) = (s : ℝ) * n - k := by
      field_simp
    _ ≤ (s : ℝ) * hammingNorm z := by linarith only [hcount', congrArg ((s : ℝ) * ·) hsum']

end Cslib.CodingTheory.UnivariateMultiplicity
