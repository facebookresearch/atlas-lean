/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat
import CSLibExt.Combinatorics.RandomThreeSat.Internal.Certificate
import CSLibExt.Combinatorics.RandomThreeSat.Internal.Sparse
import CSLibExt.Combinatorics.RandomThreeSat.Internal.Slab
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

public section

/-!
# A lower cutoff for random 3-SAT

The bound of Hajiaghayi and Sorkin and of Kaporis, Kirousis and Lalas is formalized here.
The method of tracking positive and negative degrees is inspired by Hajiaghayi and Sorkin
(2003, §5). The comparison below works directly at density `3.52`.

* `Internal.Certificate` checks forty joined intervals of polynomial bounds for variables with
  between 1 and 16 occurrences of each sign. `Internal.Profile` turns them into an upper envelope
  for all mixed degrees, with an explicit exponential bound when either count exceeds 16.
* `Internal.Slab` proves the backward comparison across one such interval, and
  `Internal.Frame` chains the intervals. A reserve assignment handles one collision, and a
  fourth-moment estimate bounds the remaining risk.
* `Internal.Sparse` bounds failure in the residual matching by counting trails. It needs no
  sharp threshold theorem and no assertion about the success of an external algorithm.

Conditioning independent occurrences on proper triples and deleting surplus clauses then
transfers the result to `satProb` at every smaller density.
-/

namespace MathlibExt.Combinatorics.RandomThreeSatWanted

open CSLibExt.Combinatorics.RandomThreeSat Filter Topology Internal Internal.Rates

private theorem satisfiable_init {n m : ℕ} {F : Formula n (m + 1)} (hF : Satisfiable F) :
    Satisfiable (Fin.init F) := by
  obtain ⟨a, ha⟩ := hF
  exact ⟨a, fun j => ha j.castSucc⟩

private theorem card_satisfiable_succ_le (n m : ℕ) :
    Fintype.card { F : Formula n (m + 1) // Satisfiable F } ≤
      Fintype.card { F : Formula n m // Satisfiable F } * Fintype.card (Clause n) := by
  rw [← Fintype.card_prod]
  refine Fintype.card_le_of_injective
    (fun F => (⟨Fin.init F.1, satisfiable_init F.2⟩, F.1 (Fin.last m))) fun F G h => ?_
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  apply Subtype.ext
  rw [← Fin.snoc_init_self F.1, ← Fin.snoc_init_self G.1, h.1, h.2]

private theorem satProb_succ_le (n m : ℕ) : satProb n (m + 1) ≤ satProb n m := by
  have hcard : Fintype.card (Formula n (m + 1)) =
      Fintype.card (Formula n m) * Fintype.card (Clause n) := by
    simp only [Formula, Fintype.card_fun, Fintype.card_fin, pow_succ]
  rcases Nat.eq_zero_or_pos (Fintype.card (Formula n m) * Fintype.card (Clause n)) with h0 | hpos
  · rw [satProb, hcard, h0, Nat.cast_zero, div_zero, satProb]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hm : 0 < Fintype.card (Formula n m) := Nat.pos_of_mul_pos_right hpos
    have hc : 0 < Fintype.card (Clause n) := Nat.pos_of_mul_pos_left hpos
    rw [satProb, satProb, hcard, Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have h := card_satisfiable_succ_le n m
    calc (Fintype.card { F : Formula n (m + 1) // Satisfiable F } : ℝ) *
          (Fintype.card (Formula n m) : ℝ)
        ≤ ((Fintype.card { F : Formula n m // Satisfiable F } * Fintype.card (Clause n) : ℕ) : ℝ) *
          (Fintype.card (Formula n m) : ℝ) := by gcongr
      _ = (Fintype.card { F : Formula n m // Satisfiable F } : ℝ) *
          ((Fintype.card (Formula n m) : ℝ) * (Fintype.card (Clause n) : ℝ)) := by
        push_cast; ring

private theorem satProb_antitone (n : ℕ) : Antitone (satProb n) :=
  antitone_nat_of_succ_le (satProb_succ_le n)

private theorem safe_step (s : Slab) (hs : Good s) (h : Safe 2 (point s 1)) :
    Safe 2 (point s 0) := safe_of_barrier hs.smooth.hasBarrier h

private theorem badSlots_of_path {s : Slab} (h₀ : checkStart s = true) (hp : Rates.Path s) :
    Tendsto (fun n : ℕ => badSlots n ⌊(352 / 100 : ℝ) * n⌋₊) atTop (𝓝 0) := by
  have hlast (t : Slab) (ht : Good t) (hf : Final t) : Safe 2 (point t 1) :=
    safe_of_subcritical (by norm_num) sparse_two (subcritical_end ht hf)
  exact Occupancy.tendsto_badSlots (by norm_num : (1 : ℝ) ≤ 2)
    (uniform_of_start h₀ (safe_of_path hlast safe_step hp))

private theorem satProb_of_path {s : Slab} (h₀ : checkStart s = true) (hp : Rates.Path s) :
    Tendsto (fun n : ℕ => satProb n ⌊(352 / 100 : ℝ) * n⌋₊) atTop (𝓝 1) :=
  tendsto_of_slots (badSlots_of_path h₀ hp)

/-- **Hajiaghayi–Sorkin lower bound for random 3-SAT.** The number $3.52$ is a lower threshold
cutoff for random 3-SAT: for every real $r < 3.52$, the probability that a uniformly random
formula with $\lfloor r n \rfloor$ clauses on $n$ variables (no clauses when $r < 0$) is
satisfiable tends to $1$ as $n \to \infty$.

Source: Hajiaghayi and Sorkin, *The satisfiability threshold of
random 3-SAT is at least 3.52* (2003), and Kaporis, Kirousis, and Lalas
(2003), catalogue lower bound `3.52`. -/
theorem hajiaghayiSorkinLowerBound_wanted :
    IsLowerCutoff (352 / 100 : ℝ) := by
  intro r hr
  obtain ⟨s, h₀, hp⟩ := exists_path
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (satProb_of_path h₀ hp)
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ => satProb_le_one)
  exact Eventually.of_forall fun n => satProb_antitone n
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg n)))

end MathlibExt.Combinatorics.RandomThreeSatWanted
