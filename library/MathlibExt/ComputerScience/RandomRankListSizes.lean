/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

end SimpleGraph.AsymmetricPaletteSparsification

end
