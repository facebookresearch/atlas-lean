/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.CentralAtom
public import MathlibExt.GraphTheory.RamseyInducedSizes.RichDiversity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Degree collisions under random restriction

The difference of two degrees is an integer-weight sample sum. A positive sampling fraction
and a linear number of disagreements imply a square-root bound on the probability of equality,
without a hypothesis on the vertices' original degrees.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Suppose `0 < m ≤ U.card/2`, with `m ≥ η * U.card`, and the neighbourhoods of `u` and `v`
disagree on at least `η * U.card` vertices of `U` for `η > 0`. The fraction of `m`-subsets of
`U` into which `u` and `v` have the same degree is at most `20 / (η * √U.card)`, in counts. -/
public theorem degree_collision_bound {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (u v : V) {m : ℕ} {η : ℝ} (hη : 0 < η) (hm : 0 < m)
    (hhalf : 2 * m ≤ U.card) (hmlo : η * U.card ≤ m)
    (hdiv : η * U.card ≤ (disagreements G U {u} {v}).card) :
    η * Real.sqrt U.card * (((U.powersetCard m).filter fun x =>
      (x.filter (G.Adj u)).card = (x.filter (G.Adj v)).card).card : ℝ) ≤
        20 * (U.powersetCard m).card := by
  let w (i : V) : ℤ := (if G.Adj u i then 1 else 0) - (if G.Adj v i then 1 else 0)
  have hw (i : V) : |w i| ≤ 1 := by
    dsimp only [w]
    split <;> split <;> norm_num
  have hsupp : (U.filter fun i => w i ≠ 0) = disagreements G U {u} {v} := by
    ext i
    by_cases hu : G.Adj i u <;> by_cases hv : G.Adj i v <;>
      simp [disagreements, w, filter_singleton, G.adj_comm (v := i), hu, hv]
  have hsum (x : Finset V) : ∑ i ∈ x, w i = ((x.filter (G.Adj u)).card : ℤ) -
      (x.filter (G.Adj v)).card := by simp only [w, sum_sub_distrib, sum_boole]
  have hH : ((U.powersetCard m).filter fun x => ∑ i ∈ x, w i = 0) =
      ((U.powersetCard m).filter fun x => (x.filter (G.Adj u)).card = (x.filter (G.Adj v)).card) :=
    filter_congr fun x _ => by simp only [hsum, sub_eq_zero, Nat.cast_inj]
  have hmn : m < U.card := by omega
  have hmain := central_atom_bound U w hm hmn (by decide : (1 : ℤ) ≤ 1) (fun i _ => hw i) 0
  dsimp only at hmain
  rw [hsupp, hH] at hmain
  simp only [abs_zero, Int.cast_zero, mul_zero, sub_zero, Int.cast_one, mul_one] at hmain
  let n : ℝ := U.card
  have hn : 0 < n := Nat.cast_pos.mpr (hm.trans hmn)
  have hn1 : 1 < n := by dsimp only [n]; exact_mod_cast (by omega : 1 < U.card)
  have hq : η ≤ pairSplitRate U.card m := by
    change η ≤ 2 * m * (n - m) / (n * (n-1))
    apply (le_div_iff₀ (mul_pos hn (by linarith))).mpr
    have hh : (2 : ℝ) * m ≤ n := by dsimp only [n]; exact_mod_cast hhalf
    have hηm : η*n ≤ m := hmlo
    nlinarith only [mul_le_mul_of_nonneg_right hηm (by linarith : 0 ≤ n-1),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr hh), Nat.cast_nonneg (α := ℝ) m]
  let r := min m (disagreements G U {u} {v}).card
  have hr : η * n ≤ r := by
    change η * n ≤ ((min m (disagreements G U {u} {v}).card : ℕ) : ℝ)
    rw [Nat.cast_min]
    exact le_min hmlo hdiv
  have hroot : η * Real.sqrt n / 2 ≤ Real.sqrt ((r : ℝ) / 4 * pairSplitRate U.card m) := by
    apply (Real.le_sqrt (by positivity) (mul_nonneg (by positivity) (hη.le.trans hq))).mpr
    rw [div_pow, mul_pow, Real.sq_sqrt hn.le]
    have hprod := mul_le_mul hr hq hη.le (Nat.cast_nonneg (α := ℝ) r)
    linarith only [hprod]
  let H := (U.powersetCard m).filter fun x => (x.filter (G.Adj u)).card = (x.filter (G.Adj v)).card
  have hb := mul_le_mul_of_nonneg_right hroot (Nat.cast_nonneg (α := ℝ) H.card)
  linarith only [hb, hmain]

end MathlibExt.GraphTheory.RamseyInducedSizes
