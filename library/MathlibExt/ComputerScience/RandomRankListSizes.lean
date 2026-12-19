/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
The swap reindexing arguments in `mean_le_of_sum_le` and `product_mean_le` are adapted
from facebookresearch/atlas-lean, revision dac6e010f33abbdf3a4b76b6eca7d2f72ba6eaaf,
MathlibExt/Probability/Statistics/PermutationMoments.lean, whose relevant declarations
`removePositions`, `expect_at`, and `twoPositions` are private.
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the Apache License 2.0.
The source file does not list individual authors.
-/

/-!
# List sizes from random vertex ranks

The degree-capped list size has a uniform bound on its total, its mean at a vertex,
and its product mean at distinct vertices. The proof bounds a rank envelope by the
harmonic sum and averages over permutations of distinct positions.

Source: Sepehr Assadi and Helia Yazdanyar, *Simple Sublinear Algorithms for
(Delta+1) Vertex Coloring via Asymmetric Palette Sparsification*, SOSA 2025;
TheoretiCS 5 (2026), Article 3, arXiv:2502.17629, Lemma 3.2 (List sizes).
-/

@[expose] public section

namespace SimpleGraph.AsymmetricPaletteSparsification

open scoped BigOperators

/-- The degree-capped list size of vertex `v`: `min(deg(v) + 1, ⌈40 n ln(n) / r⌉)`, where `n` is
the number of vertices, `deg(v)` is the degree of `v` in `G`, and `r = (π v).val + 1` is the
one-based rank of `v`. -/
noncomputable def listSize {n : ℕ} (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact min (G.degree v + 1)
    ⌈40 * (n : ℝ) * Real.log (n : ℝ) / ((π v).val + 1 : ℕ)⌉₊

private noncomputable def envelope (n : ℕ) (i : Fin n) : ℝ :=
  1 + 40 * (n : ℝ) * Real.log (n : ℝ) / (i.val + 1 : ℕ)

private theorem listSize_le_envelope {n : ℕ} (hlog : 0 ≤ Real.log (n : ℝ))
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) (v : Fin n) :
    (listSize G π v : ℝ) ≤ envelope n (π v) := by
  classical
  have hnonneg : 0 ≤ 40 * (n : ℝ) * Real.log (n : ℝ) /
      ((π v).val + 1 : ℕ) := by
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) hlog) (by positivity)
  calc
    (listSize G π v : ℝ) ≤
        (⌈40 * (n : ℝ) * Real.log (n : ℝ) / ((π v).val + 1 : ℕ)⌉₊ : ℝ) := by
      unfold listSize
      exact_mod_cast min_le_right (G.degree v + 1) _
    _ ≤ envelope n (π v) := by
      simpa only [envelope, add_comm] using (Nat.ceil_lt_add_one hnonneg).le

private theorem envelope_nonneg {n : ℕ} (hlog : 0 ≤ Real.log (n : ℝ))
    (i : Fin n) : 0 ≤ envelope n i := by
  exact add_nonneg zero_le_one (div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) hlog) (by positivity))

private theorem sum_envelope_le {n : ℕ} (hlog : 1 ≤ Real.log (n : ℝ)) :
    (∑ i : Fin n, envelope n i) ≤ 81 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hL : 0 ≤ Real.log (n : ℝ) := by linarith
  have hh : (∑ i : Fin n, (((i.val + 1 : ℕ) : ℝ))⁻¹) = (harmonic n : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (((i + 1 : ℕ) : ℝ))⁻¹)]
    simp [harmonic, Rat.cast_sum]
  have hs : (∑ i : Fin n, envelope n i) =
      (n : ℝ) + 40 * (n : ℝ) * Real.log (n : ℝ) * (harmonic n : ℝ) := by
    simp only [envelope, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, div_eq_mul_inv, ← Finset.mul_sum, hh]
  rw [hs]
  calc
    _ ≤ (n : ℝ) + 40 * (n : ℝ) * Real.log (n : ℝ) *
        (1 + Real.log (n : ℝ)) := by
      have hc : 0 ≤ 40 * (n : ℝ) * Real.log (n : ℝ) := by positivity
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) hc)
    _ = (n : ℝ) * (1 + 40 * Real.log (n : ℝ) * (1 + Real.log (n : ℝ))) := by ring
    _ ≤ (n : ℝ) * (81 * Real.log (n : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hn
      nlinarith [mul_nonneg hL (sub_nonneg.mpr hlog)]
    _ = _ := by ring

private theorem mean_le_of_sum_le {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ)
    (b : ℝ) (hs : ∑ i, f i ≤ (n : ℝ) * b) (v : Fin n) :
    (𝔼 π : Equiv.Perm (Fin n), f (π v)) ≤ b := by
  classical
  have hsym (w : Fin n) :
      (𝔼 π : Equiv.Perm (Fin n), f (π w)) = 𝔼 π : Equiv.Perm (Fin n), f (π v) := by
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap v w))
    intro π
    simp [Equiv.Perm.mul_apply]
  have heq : (n : ℝ) * (𝔼 π : Equiv.Perm (Fin n), f (π v)) = ∑ i, f i := by
    calc
      _ = ∑ w : Fin n, 𝔼 π : Equiv.Perm (Fin n), f (π w) := by simp [hsym]
      _ = 𝔼 π : Equiv.Perm (Fin n), ∑ w, f (π w) :=
        (Finset.expect_sum_comm ..).symm
      _ = ∑ i, f i := by simp [Equiv.sum_comp]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  nlinarith [heq.le.trans hs]

private theorem product_mean_le {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (b : ℝ) (hb : 0 ≤ b)
    (hs : ∑ i, f i ≤ (n : ℝ) * b) (u v : Fin n) (huv : u ≠ v) :
    (𝔼 π : Equiv.Perm (Fin n), f (π u) * f (π v)) ≤ 2 * b ^ 2 := by
  classical
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsym (w : Fin n) (hw : w ≠ u) :
      (𝔼 π : Equiv.Perm (Fin n), f (π u) * f (π w)) =
        𝔼 π : Equiv.Perm (Fin n), f (π u) * f (π v) := by
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap v w))
    intro π
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huv hw.symm]
  have heq : ((n : ℝ) - 1) *
      (𝔼 π : Equiv.Perm (Fin n), f (π u) * f (π v)) =
      𝔼 π : Equiv.Perm (Fin n), f (π u) * ∑ w ∈ Finset.univ.erase u, f (π w) := by
    calc
      _ = ∑ w ∈ Finset.univ.erase u,
          𝔼 π : Equiv.Perm (Fin n), f (π u) * f (π w) := by
        rw [Finset.sum_congr rfl (fun w hw => hsym w (Finset.mem_erase.mp hw).1)]
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n),
          Nat.cast_one]
      _ = 𝔼 π : Equiv.Perm (Fin n),
          ∑ w ∈ Finset.univ.erase u, f (π u) * f (π w) :=
        (Finset.expect_sum_comm ..).symm
      _ = _ := by simp only [Finset.mul_sum]
  have hbound : ((n : ℝ) - 1) *
      (𝔼 π : Equiv.Perm (Fin n), f (π u) * f (π v)) ≤ (n : ℝ) * b ^ 2 := by
    rw [heq]
    calc
      _ ≤ 𝔼 π : Equiv.Perm (Fin n), f (π u) * ((n : ℝ) * b) := by
        apply Finset.expect_le_expect
        intro π _
        apply mul_le_mul_of_nonneg_left _ (hf (π u))
        calc
          _ ≤ ∑ w : Fin n, f (π w) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by
              intro w _ _
              exact hf (π w))
          _ = ∑ i, f i := Equiv.sum_comp π f
          _ ≤ _ := hs
      _ = (𝔼 π : Equiv.Perm (Fin n), f (π u)) * ((n : ℝ) * b) :=
        (Finset.expect_mul ..).symm
      _ ≤ b * ((n : ℝ) * b) := by
        apply mul_le_mul_of_nonneg_right
          (mean_le_of_sum_le (by omega) f b hs u)
        positivity
      _ = _ := by ring
  have hp : 0 ≤ 𝔼 π : Equiv.Perm (Fin n), f (π u) * f (π v) :=
    Finset.expect_nonneg (fun π _ => mul_nonneg (hf (π u)) (hf (π v)))
  nlinarith [mul_nonneg (by linarith : 0 ≤ (n : ℝ) - 2)
    (by positivity : 0 ≤ b ^ 2)]

/-- **List sizes from a uniformly random rank.** For an `n`-vertex graph, let
`ℓ(v) = min(deg(v) + 1, ⌈40 n ln(n) / π(v)⌉)`, where `π` is a uniformly random
bijection to the ranks `1, …, n`. The total list size is `O(n log² n)` for every
bijection, every vertex has expected list size `O(log² n)`, and every distinct
pair has expected product of list sizes `O(log⁴ n)`.

Vertices are labelled by `Fin n`, and the one-based rank is `(π v).val + 1`.
The notation `𝔼 π` is Mathlib's uniform average over all permutations. Both
factors in the product use the same permutation. A positive constant and an
eventual-size threshold are chosen uniformly before the graph, vertices, and
permutation; the threshold is at least two, as an explicit asymptotic convention.

Source: Sepehr Assadi and Helia Yazdanyar, *Simple Sublinear Algorithms for
(Delta+1) Vertex Coloring via Asymmetric Palette Sparsification*, SOSA 2025;
TheoretiCS 5 (2026), Article 3, arXiv:2502.17629, Lemma 3.2 (List sizes). -/
public theorem listSize_bounds :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ (n : ℕ), N ≤ n → ∀ (G : SimpleGraph (Fin n)),
        (∀ π : Equiv.Perm (Fin n),
          (∑ v : Fin n, (listSize G π v : ℝ)) ≤ C * (n : ℝ) * Real.log (n : ℝ) ^ 2) ∧
        (∀ v : Fin n,
          (𝔼 π : Equiv.Perm (Fin n), (listSize G π v : ℝ)) ≤
            C * Real.log (n : ℝ) ^ 2) ∧
        (∀ u v : Fin n, u ≠ v →
          (𝔼 π : Equiv.Perm (Fin n),
            (listSize G π u : ℝ) * (listSize G π v : ℝ)) ≤
              C * Real.log (n : ℝ) ^ 4)
    := by
  classical
  refine ⟨13122, by norm_num, ⌈Real.exp 1⌉₊ + 2, by omega, ?_⟩
  intro n hn G
  have hn2 : 2 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlog : 1 ≤ Real.log (n : ℝ) := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < (n : ℝ))).mpr
    exact (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast (by omega : ⌈Real.exp 1⌉₊ ≤ n))
  have hL : 0 ≤ Real.log (n : ℝ) := by linarith
  have hs : (∑ i : Fin n, envelope n i) ≤
      (n : ℝ) * (81 * Real.log (n : ℝ) ^ 2) := by
    simpa only [mul_assoc, mul_comm 81 (n : ℝ)] using sum_envelope_le hlog
  have hb : 0 ≤ 81 * Real.log (n : ℝ) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro π
    calc
      _ ≤ ∑ v : Fin n, envelope n (π v) :=
        Finset.sum_le_sum (fun v _ => listSize_le_envelope hL G π v)
      _ = ∑ i : Fin n, envelope n i := Equiv.sum_comp π (envelope n)
      _ ≤ 81 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := sum_envelope_le hlog
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (Real.log (n : ℝ)))]
  · intro v
    calc
      _ ≤ 𝔼 π : Equiv.Perm (Fin n), envelope n (π v) :=
        Finset.expect_le_expect (fun π _ => listSize_le_envelope hL G π v)
      _ ≤ 81 * Real.log (n : ℝ) ^ 2 := mean_le_of_sum_le (by omega) (envelope n) _ hs v
      _ ≤ _ := by nlinarith [sq_nonneg (Real.log (n : ℝ))]
  · intro u v huv
    calc
      _ ≤ 𝔼 π : Equiv.Perm (Fin n), envelope n (π u) * envelope n (π v) := by
        apply Finset.expect_le_expect
        intro π _
        exact mul_le_mul (listSize_le_envelope hL G π u) (listSize_le_envelope hL G π v)
          (Nat.cast_nonneg _) (envelope_nonneg hL (π u))
      _ ≤ 2 * (81 * Real.log (n : ℝ) ^ 2) ^ 2 :=
        product_mean_le hn2 (envelope n) (envelope_nonneg hL) _ hb hs u v huv
      _ = _ := by ring

/-! ### Lower tail conditional on the exact rank -/

open Finset

variable {n : ℕ}

private noncomputable def tilt (r j : Fin n) : ℝ := if j < r then 1 / 2 else 1

-- Use unnormalized masses throughout: normalization by the exact-rank fiber cancels at the end.
private noncomputable def mass (v r : Fin n) (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : ℝ :=
  if π v = r then ∏ i ∈ S, tilt r (π i) else 0

private noncomputable def hit (v r : Fin n) (S : Finset (Fin n)) (w : Fin n)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  if π w < r then mass v r S π else 0

private theorem mass_nonneg (v r : Fin n) (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    0 ≤ mass v r S π := by
  unfold mass; split
  · apply prod_nonneg; intro i _; unfold tilt; split <;> norm_num
  · exact le_rfl

-- Swapping a hit out of a previously tilted site can only increase the mass. Thus an
-- unexposed site carries at least as much hit mass as any other site, even after tilting.
private theorem swap_hit_le (v r : Fin n) (S : Finset (Fin n)) {u : Fin n} (hu : u ∉ S)
    (huv : u ≠ v) (w : Fin n) :
    (∑ π : Equiv.Perm (Fin n), hit v r S w π) ≤ ∑ π : Equiv.Perm (Fin n), hit v r S u π := by
  classical
  by_cases hwv : w = v
  · subst w
    apply sum_le_sum; intro π _
    have zero : hit v r S v π = 0 := by
      by_cases h : π v = r <;> simp [hit, mass, h]
    rw [zero]; unfold hit; split
    · exact mass_nonneg ..
    · exact le_rfl
  let e := Equiv.mulRight (Equiv.swap u w)
  rw [← Equiv.sum_comp e (hit v r S u)]
  apply sum_le_sum; intro π _
  have ev : e π v = π v := by simp [e, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne huv.symm (Ne.symm hwv)]
  have eu : e π u = π w := by simp [e, Equiv.Perm.mul_apply]
  simp only [hit, eu, mass, ev]
  by_cases early : π w < r <;> simp only [early, ↓reduceIte, le_refl]
  by_cases rank : π v = r <;> simp only [rank, ↓reduceIte, le_refl]
  apply prod_le_prod₀
  · intro i _; unfold tilt; split <;> norm_num
  · intro i hi
    by_cases eq : i = w
    · subst i; simp only [tilt, early, ↓reduceIte]; split <;> norm_num
    · have iu : i ≠ u := fun h ↦ hu (h ▸ hi)
      simp [e, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne iu eq]

private theorem sum_hit (v r : Fin n) (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    (∑ w : Fin n, hit v r S w π) = (r.val : ℝ) * mass v r S π := by
  change (∑ w : Fin n, if π w < r then mass v r S π else 0) = _
  rw [Equiv.sum_comp π (fun j ↦ if j < r then mass v r S π else 0), ← sum_filter]
  have h : univ.filter (fun j : Fin n ↦ j < r) = Iio r := by ext; simp
  rw [h, sum_const, nsmul_eq_mul]; simp

private theorem insert_mass (v r : Fin n) {S : Finset (Fin n)} {u : Fin n} (hu : u ∉ S)
    (huv : u ≠ v) :
    (∑ π : Equiv.Perm (Fin n), mass v r (insert u S) π) ≤
      (1 - r.val / (2 * (n : ℝ))) * ∑ π : Equiv.Perm (Fin n), mass v r S π := by
  classical
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt v.isLt
  have bnd : (r.val : ℝ) * (∑ π, mass v r S π) ≤ (n : ℝ) * ∑ π, hit v r S u π := by
    calc
      _ = ∑ π, ∑ w : Fin n, hit v r S w π := by simp_rw [sum_hit, ← mul_sum]
      _ = ∑ w : Fin n, ∑ π, hit v r S w π := sum_comm
      _ ≤ ∑ _w : Fin n, ∑ π, hit v r S u π := sum_le_sum fun w _ ↦ swap_hit_le v r S hu huv w
      _ = _ := by simp
  have one (π : Equiv.Perm (Fin n)) :
      mass v r (insert u S) π = mass v r S π - hit v r S u π / 2 := by
    by_cases h : π v = r <;> by_cases early : π u < r <;>
      simp [mass, hit, h, prod_insert hu, tilt, early]; ring
  simp_rw [one]; rw [sum_sub_distrib, ← sum_div]
  field_simp [hn.ne']; linarith

private theorem total_mass (v r : Fin n) (S : Finset (Fin n)) (hv : v ∉ S) :
    (∑ π : Equiv.Perm (Fin n), mass v r S π) ≤
      ((univ.filter fun π : Equiv.Perm (Fin n) ↦ π v = r).card : ℝ) *
        (1 - r.val / (2 * (n : ℝ))) ^ S.card := by
  classical
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt r.isLt
  have hq : 0 ≤ 1 - r.val / (2 * (n : ℝ)) := by
    have hr : (r.val : ℝ) < n := by exact_mod_cast r.isLt
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert u S hu ih =>
    rw [card_insert_of_notMem hu, pow_succ]
    have notIn : v ≠ u ∧ v ∉ S := by simpa using hv
    calc
      _ ≤ _ := insert_mass v r hu notIn.1.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih notIn.2) hq
      _ = _ := by ring

/-- **A lower-tail bound for a subset preceding a vertex of specified rank.**
Choose a permutation of $n$ vertices uniformly, and condition on the distinguished vertex
having zero-based rank $r$. For any set of $d$ other vertices and real threshold $b$, the
conditional probability that fewer than $b$ precede it is at most $\exp(b\log 2-rd/(2n))$.
The rank events for the $d$ vertices need not be independent.

Source: Assadi and Yazdanyar, [Claim 3.3 and proof, p. 7](https://arxiv.org/pdf/2502.17629v4#page=7),
use a hypergeometric lower tail conditional on a vertex's exact rank. The explicit exponential
tilt inequality for arbitrary subsets and thresholds is derived here. -/
theorem conditional_predecessor_tail (v r : Fin n) (S : Finset (Fin n)) (hv : v ∉ S) (b : ℝ) :
    ((univ.filter fun π : Equiv.Perm (Fin n) ↦ π v = r ∧
      ((S.filter fun i ↦ π i < r).card : ℝ) < b).card : ℝ) /
      ((univ.filter fun π : Equiv.Perm (Fin n) ↦ π v = r).card : ℝ) ≤
        Real.exp (b * Real.log 2 - r.val * S.card / (2 * (n : ℝ))) := by
  classical
  let D := univ.filter fun π : Equiv.Perm (Fin n) ↦ π v = r
  have posD : 0 < (D.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show D.Nonempty from ⟨Equiv.swap v r, by simp [D]⟩)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt r.isLt
  have posq : 0 ≤ 1 - r.val / (2 * (n : ℝ)) := by
    have hr : (r.val : ℝ) < n := by exact_mod_cast r.isLt
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
  let bad (π : Equiv.Perm (Fin n)) := π v = r ∧ ((S.filter fun i ↦ π i < r).card : ℝ) < b
  have single (π : Equiv.Perm (Fin n)) :
      (if bad π then (1 : ℝ) else 0) ≤ Real.exp (b * Real.log 2) * mass v r S π := by
    by_cases h : bad π
    · rw [ite_eq_left h, mass, ite_eq_left h.1]
      have half : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
      simp only [tilt, prod_ite, prod_const, one_pow, mul_one, half, ← Real.exp_nat_mul,
        ← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2.le) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    · rw [ite_eq_right h]; exact mul_nonneg (Real.exp_pos _).le (mass_nonneg ..)
  have raw := sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin n)))) (fun π _ ↦ single π)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at raw
  have qle : 1 - r.val / (2 * (n : ℝ)) ≤ Real.exp (-(r.val / (2 * (n : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(r.val / (2 * (n : ℝ))))]
  apply (div_le_iff₀ posD).mpr
  calc
    _ ≤ _ := raw
    _ ≤ _ := mul_le_mul_of_nonneg_left (total_mass v r S hv) (Real.exp_pos _).le
    _ ≤ Real.exp (b * Real.log 2) * (D.card * Real.exp (-(r.val / (2 * (n : ℝ)))) ^ S.card) := by
      gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add, mul_comm (D.card : ℝ)]
      congr 2; ring

private theorem exponent_le {n d r : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hdn : d + 1 ≤ n) (hrn : r + 1 ≤ n) (hlog : 1 ≤ Real.log n)
    (h : 40 * n * Real.log n / (d + 1) < r + 1) :
    d * (r + 1) / (2 * n) * Real.log 2 - r * d / (2 * n) ≤ Real.log n * (-2.4) := by
  have hh := (div_lt_iff₀ (show 0 < d + 1 by linarith)).mp h
  have hd' : 9 ≤ d := by nlinarith [mul_le_mul_of_nonneg_right hrn (by linarith : 0 ≤ d + 1),
    mul_le_mul_of_nonneg_left hlog hn.le]
  have hr' : 9 ≤ r := by nlinarith [mul_le_mul_of_nonneg_left hdn (by linarith : 0 ≤ r + 1),
    mul_le_mul_of_nonneg_left hlog hn.le]
  have hprod : 32 * n * Real.log n ≤ d * (r + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (4 / 5 : ℝ) * (d + 1) ≤ d)
      (by linarith : 0 ≤ r + 1)]
  have hsmall : (r + 1) * Real.log 2 - r ≤ -(r + 1) / 5 := by
    have bound : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    nlinarith [mul_le_mul_of_nonneg_left bound (by linarith : 0 ≤ r + 1)]
  rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hsmall hd, mul_nonneg hn.le (by linarith : 0 ≤ Real.log n)]

end SimpleGraph.AsymmetricPaletteSparsification

namespace SimpleGraph

open Classical in
/-- **An explicit threshold for the conditional back-degree tail.**
Suppose a vertex of degree $d$ in a simple graph on $n\ge4$ vertices has one-based
rank $j>40n\log(n)/(d+1)$ in a uniform permutation of the vertices. Conditional on that
exact rank, the probability that fewer than $dj/(2n)$ neighbors precede the vertex is at most
$n^{-2.4}$.

Source: Assadi and Yazdanyar, [TheoretiCS 5 (2026), Claim 3.3 and its proof, p. 7](https://arxiv.org/pdf/2502.17629v4#page=7),
for the conditional estimate; the explicit threshold $n\ge4$ and the swap-based proof are
obtained here. -/
theorem backDegree_tail_of_four_le (n : ℕ) (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v r : Fin n)
    (hrank : 40 * (n : ℝ) * Real.log n / ((G.degree v : ℝ) + 1) < (r : ℝ) + 1) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π v = r ∧
      (((G.neighborFinset v).filter fun u ↦ π u < π v).card : ℝ) <
        (G.degree v : ℝ) * ((r : ℝ) + 1) / (2 * n)).card : ℝ) /
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π v = r).card : ℝ) ≤
        (n : ℝ) ^ (-(2.4 : ℝ)) := by
  classical
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hlog : 1 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hnpos).mpr
    (by linarith [Real.exp_one_lt_d9])
  let S := G.neighborFinset v
  have hcard : S.card = G.degree v := G.card_neighborFinset_eq_degree v
  let b := (G.degree v : ℝ) * ((r.val : ℝ) + 1) / (2 * n)
  have eq : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π v = r ∧
      ((S.filter fun u ↦ π u < π v).card : ℝ) < b) =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π v = r ∧
        ((S.filter fun u ↦ π u < r).card : ℝ) < b := by
    apply Finset.filter_congr; intro π _; exact and_congr_right fun hr ↦ by rw [hr]
  rw [eq]
  apply (AsymmetricPaletteSparsification.conditional_predecessor_tail v r S (by simp [S]) b).trans
  rw [Real.rpow_def_of_pos hnpos, Real.exp_le_exp, hcard]
  have hd := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at hd
  exact AsymmetricPaletteSparsification.exponent_le hnpos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hd) (by exact_mod_cast r.isLt) hlog hrank

-- The two proof-binder names belong to the unchanged wanted type. The proof uses both
-- hypotheses via `backDegree_tail_of_four_le`; the proposition does not depend on their names.
set_option linter.unusedVariables false in
open Classical in
/-- **Concentration of the number of later-processed neighbors under a random order.**
For all sufficiently large `n`, uniformly over simple graphs on `n` vertices, vertices `v`, and
ranks `r + 1 > 40 n log n / (degree v + 1)`, the conditional probability that fewer than
`degree v * (r + 1) / (2 n)` neighbors have smaller rank, given `π v = r`, is at most
`n ^ (-2.4)` for a uniformly random permutation `π`.

Vertices are represented by `Fin n`, which covers every finite graph up to relabeling;
decidable adjacency supplies the finite-degree API. The paper's one-based rank is
`(π v : ℝ) + 1`. The ratio counts permutations satisfying both the exact-rank condition and
the lower-tail event, divided by those satisfying the exact-rank condition. Its denominator
is positive because a permutation sending `v` to `r` exists. Processing in decreasing rank
order makes neighbors with smaller rank later processed.

Source: S. Assadi and H. Yazdanyar, *Simple Sublinear Algorithms for (Delta+1) Vertex Coloring
via Asymmetric Palette Sparsification*, SOSA (2025); TheoretiCS 5 (2026), Article 3,
Claim 1 and Proof 3.4, arXiv:2502.17629. -/
theorem laterProcessedNeighborsConcentration :
    ∃ n₀ : ℕ, ∀ (n : ℕ) (hn : n₀ ≤ n),
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v r : Fin n)
        (hrank : 40 * (n : ℝ) * Real.log (n : ℝ) / ((G.degree v : ℝ) + 1) < (r : ℝ) + 1),
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            π v = r ∧
              (((G.neighborFinset v).filter fun u => π u < π v).card : ℝ) <
                (G.degree v : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ))).card : ℝ) /
            ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v = r).card : ℝ) ≤
              (n : ℝ) ^ (-(2.4 : ℝ)) :=
  ⟨4, backDegree_tail_of_four_le⟩

end SimpleGraph

end
