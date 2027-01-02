/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.FirstExitProbability
public import MathlibExt.Probability.PercolationLocality.TwoPoint
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-! # Finite susceptibility from uniformly subunit finite-set flux -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory Filter
open scoped NNReal Topology

variable {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (p : ℝ≥0) (hp : p ≤ 1)

private theorem row_bound (F : Finset (Sym2 V)) (L S : Finset V) {o : V} (ho : o ∈ S) {M : ℝ}
    (hM : ∀ u, ∑ y ∈ L, windowProb G p hp F u y ≤ M) :
    ∑ y ∈ L, windowProb G p hp F o y ≤ S.card + boundaryFlux G p hp o S * M := by
  classical
  let w (e : V × V) := windowProb G p hp S.sym2 o e.1 * p
  let B := boundaryPairs G S
  have hnn (e : V × V) : 0 ≤ w e := mul_nonneg measureReal_nonneg p.2
  have inside : (∑ y ∈ L, if y ∈ S then (1 : ℝ) else 0) ≤ S.card := by
    rw [← Finset.sum_filter]
    simpa using (show (((L.filter (· ∈ S)).card : ℕ) : ℝ) ≤ S.card from
      Nat.cast_le.mpr (Finset.card_le_card (fun z hz => (Finset.mem_filter.mp hz).2)))
  calc _ ≤ ∑ y ∈ L, ((if y ∈ S then (1 : ℝ) else 0) +
          ∑ e ∈ B, w e * windowProb G p hp F e.2 y) := by
         apply Finset.sum_le_sum
         intro y _
         by_cases hy : y ∈ S
         · rw [ite_eq_left hy]
           exact (show windowProb G p hp F o y ≤ 1 from measureReal_le_one).trans
             (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ =>
               mul_nonneg (hnn e) measureReal_nonneg))
         · rw [ite_eq_right hy, zero_add]
           exact first_exit_windowProb G p hp F S ho hy
       _ = (∑ y ∈ L, if y ∈ S then (1 : ℝ) else 0) +
           ∑ e ∈ B, w e * ∑ y ∈ L, windowProb G p hp F e.2 y := by
             rw [Finset.sum_add_distrib, Finset.sum_comm (s := L) (t := B)]
             simp only [Finset.mul_sum]
       _ ≤ _ := by
         unfold boundaryFlux
         rw [Finset.sum_mul]
         exact add_le_add inside (Finset.sum_le_sum fun e _ =>
           mul_le_mul_of_nonneg_left (hM e.2) (hnn e))

/-- **A uniform susceptibility certificate.** In countable locally finite bond percolation,
suppose every vertex lies in a finite set of size at most $C$ whose flux from that vertex
is at most $q<1$. Then the two-point function from every vertex is summable. No polynomial
volume growth assumption is required.

Source: Local proof for the first-exit argument for finite susceptibility; see [H. Duminil-Copin
and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation
and the Ising model* (§1.4, Lemma 1.5)][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
theorem summable_twoPoint_of_uniform_flux {C : ℕ} {q : ℝ} (hq : q < 1)
    (hcert : ∀ u, ∃ S : Finset V, u ∈ S ∧ S.card ≤ C ∧ boundaryFlux G p hp u S ≤ q) (o : V) :
    Summable (twoPoint G p hp o) := by
  classical
  have inhabitedVertices : Nonempty V := ⟨o⟩
  apply summable_of_sum_le (fun y => measureReal_nonneg) (c := (C : ℝ) / (1 - q))
  intro L
  have hlim := tendsto_finsetSum L (fun y _ => tendsto_window G p hp o y)
  apply le_of_tendsto hlim (Eventually.of_forall fun F => ?_)
  let row u := ∑ y ∈ L, windowProb G p hp F u y
  let M := ⨆ u, row u
  have hbounded : BddAbove (Set.range row) := by
    refine ⟨(L.card : ℝ), Set.forall_mem_range.mpr (fun u => ?_)⟩
    calc row u ≤ ∑ _y ∈ L, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => measureReal_le_one)
         _ = _ := by simp
  have hrow (u : V) : row u ≤ M := le_ciSup hbounded u
  have hnonneg : 0 ≤ M := (Finset.sum_nonneg (fun y (_ : y ∈ L) =>
    show 0 ≤ windowProb G p hp F o y from measureReal_nonneg)).trans (hrow o)
  have hM : M ≤ C + q * M := by
    apply ciSup_le
    intro u
    obtain ⟨S, hu, hC, hflux⟩ := hcert u
    exact (row_bound G p hp F L S hu hrow).trans <|
      add_le_add (Nat.cast_le.mpr hC) (mul_le_mul_of_nonneg_right hflux hnonneg)
  exact (hrow o).trans ((le_div_iff₀ (sub_pos.mpr hq)).mpr (by linarith))

end MathlibExt.Probability.PercolationLocality
