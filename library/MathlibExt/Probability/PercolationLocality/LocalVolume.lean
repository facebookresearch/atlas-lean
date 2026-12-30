/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.LocalBalls
public import MathlibExt.Probability.PercolationLocality.SpectralVolume

/-! # Ball volumes and degrees under rooted local convergence -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted Filter

variable {V : ℕ → Type*} {W : Type*} {Gs : ∀ n, SimpleGraph (V n)} {G : SimpleGraph W}

/-- **Local convergence fixes ball volumes.** At each fixed radius $r$, eventually all pairs of
centres in the approximating and limiting graphs have equal ball cardinalities. Here the balls
use the natural-valued graph distance, including its zero value off the component.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem eventually_ball_volume_eq (hloc : ConvergesLocally Gs G) (r : ℕ) :
    ∀ᶠ n in atTop, ∀ (x : V n) (o : W),
      ({y | (Gs n).dist x y ≤ r} : Set (V n)).ncard = ({y | G.dist o y ≤ r} : Set W).ncard := by
  obtain ⟨N, hN⟩ := hloc r
  filter_upwards [eventually_ge_atTop N] with n hn x o
  obtain ⟨e, _⟩ := hN n hn x o
  simp only [← Nat.card_coe_set_eq]
  exact Nat.card_congr e.toEquiv

private theorem one_ball_volume {X : Type*} (H : SimpleGraph X) [H.LocallyFinite]
    (hc : H.Connected) (x : X) : ({y | H.dist x y ≤ 1} : Set X).ncard = H.degree x + 1 := by
  classical
  rw [← coe_closedWalkBall H hc, Set.ncard_coe_finset]
  simp [closedWalkBall, Finset.card_insert_of_notMem]

/-- **Local convergence fixes degrees.** In a sequence of connected locally finite graphs
converging locally to a connected locally finite graph, eventually the degrees $\deg(o_n)$ and
$\deg(o)$ at any two centres in the approximating and limiting graphs agree.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem eventually_degree_eq [∀ n, (Gs n).LocallyFinite] [G.LocallyFinite]
    (hloc : ConvergesLocally Gs G) (hconn : ∀ n, (Gs n).Connected) (hc : G.Connected) :
    ∀ᶠ n in atTop, ∀ (x : V n) (o : W), (Gs n).degree x = G.degree o := by
  filter_upwards [eventually_ball_volume_eq hloc 1] with n hn x o
  have h := hn x o
  rw [one_ball_volume _ (hconn n), one_ball_volume _ hc] at h
  exact Nat.add_right_cancel h

end MathlibExt.Probability.PercolationLocality
