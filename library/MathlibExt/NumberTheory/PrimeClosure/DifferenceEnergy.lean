/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.FourCorners
import Mathlib.Tactic

/-!
# Differences across two cyclic moduli

For `N > 0` reduce the larger modulus `3N` to `N` before taking differences. The second moment
is a sum of products of autocorrelations. Each shift modulo `N` occurs three times in this
sum.
-/

open Finset

namespace MathlibExt.NumberTheory.PrimeClosure

variable {N : ℕ} [NeZero N]

private def reduce (N : ℕ) := ZMod.castHom (dvd_mul_left N 3) (ZMod N)

private theorem reduce_sum (f : ZMod N → ℝ) :
    ∑ d : ZMod (3 * N), f (reduce N d) = 3 * ∑ y, f y := by
  have h₁ (d : ZMod (3 * N)) : ∑ y, f (reduce N d + y) = ∑ y, f y :=
    Equiv.sum_comp (Equiv.addLeft (reduce N d)) f
  have h₂ (y : ZMod N) :
      ∑ d : ZMod (3 * N), f (reduce N d + y) = ∑ d : ZMod (3 * N), f (reduce N d) := by
    refine Fintype.sum_equiv (Equiv.addRight (y.val : ZMod (3 * N))) _ _ fun d => ?_
    simp [map_add]
  have he := sum_comm (s := univ) (t := univ)
    (f := fun (d : ZMod (3 * N)) (y : ZMod N) => f (reduce N d + y))
  simp only [h₁, h₂, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat] at he
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne N : (N : ℝ) ≠ 0)
    (he.symm.trans (by ring))

private noncomputable def mult (m : ZMod (3 * N) → ℝ) (h : ZMod N → ℝ) (z : ZMod N) :=
  ∑ t, m t * h (reduce N t - 1 - z)

private theorem total (m : ZMod (3 * N) → ℝ) (h : ZMod N → ℝ) :
    ∑ z, mult m h z = (∑ t, m t) * ∑ x, h x := by
  unfold mult
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum]
  exact congrArg (m t * ·) (Equiv.sum_comp (Equiv.subLeft (reduce N t - 1)) h)

private theorem moment (m : ZMod (3 * N) → ℝ) (h : ZMod N → ℝ) :
    ∑ z, mult m h z ^ 2 = ∑ d, corr m d * corr h (reduce N d) := by
  let F (z : ZMod N) (t : ZMod (3 * N)) := m t * h (reduce N t - 1 - z)
  have ht (t d : ZMod (3 * N)) : ∑ z, F z t * F z (t + d) =
      m t * m (t + d) * corr h (reduce N d) := by
    rw [corr, mul_sum]
    refine Fintype.sum_equiv (Equiv.subLeft (reduce N t - 1)) _ _ fun z => ?_
    simp only [F, map_add, Equiv.subLeft_apply]
    rw [show reduce N t + reduce N d - 1 - z = reduce N t - 1 - z + reduce N d by abel]
    ring
  have hh (t : ZMod (3 * N)) : ∑ z, ∑ u, F z t * F z u =
      ∑ d, m t * m (t + d) * corr h (reduce N d) := by
    rw [sum_comm]
    symm
    exact Fintype.sum_equiv (Equiv.addLeft t) _ _ (fun d => (ht t d).symm)
  have he (z : ZMod N) : mult m h z ^ 2 = ∑ t, ∑ u, F z t * F z u := by
    rw [mult, sq, sum_mul_sum]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [hh]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by unfold corr; rw [sum_mul]

/-- For `N > 0`, suppose the two weights at moduli `3N` and `N`
have energy at most twice the cube of their respective moduli.
If every difference `t - 1 - x` reduced modulo `N` with both weights
nonzero belongs to `B`, the square of the product of their total
masses is at most `60 |B| N³`. -/
public theorem difference_energy (m : ZMod (3 * N) → ℝ) (h : ZMod N → ℝ)
    (hm : ∑ d, corr m d ^ 2 ≤ 2 * ((3 * N : ℕ) : ℝ) ^ 3)
    (hh : ∑ d, corr h d ^ 2 ≤ 2 * (N : ℝ) ^ 3) (B : Finset (ZMod N))
    (hb : ∀ t x, m t ≠ 0 → h x ≠ 0 → (t.val : ZMod N) - 1 - x ∈ B) :
    ((∑ t, m t) * ∑ x, h x) ^ 2 ≤ B.card * (60 * (N : ℝ) ^ 3) := by
  have he : ∑ z ∈ B, mult m h z = (∑ t, m t) * ∑ x, h x := by
    rw [← total]
    refine sum_subset (subset_univ _) fun z _ hz => sum_eq_zero fun t _ => ?_
    by_contra ha
    obtain ⟨ht, hx⟩ := mul_ne_zero_iff.mp ha
    have hu := hb _ _ ht hx
    rw [show reduce N t = (t.val : ZMod N) by rw [reduce, ZMod.castHom_apply, ZMod.cast_eq_val],
      sub_sub_cancel] at hu
    exact hz hu
  have hs : (∑ z ∈ B, mult m h z) ^ 2 ≤ B.card * ∑ z ∈ B, mult m h z ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) (mult m h)
  rw [← he]
  refine hs.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_)
    (by positivity))
  rw [moment]
  have ht (d : ZMod (3 * N)) (_ : d ∈ univ) : corr m d * corr h (reduce N d) ≤
      corr m d ^ 2 + corr h (reduce N d) ^ 2 := by
    nlinarith [sq_nonneg (corr m d - corr h (reduce N d))]
  refine (sum_le_sum ht).trans ?_
  rw [sum_add_distrib, reduce_sum (fun x => corr h x ^ 2)]
  push_cast at hm
  linarith

end MathlibExt.NumberTheory.PrimeClosure
