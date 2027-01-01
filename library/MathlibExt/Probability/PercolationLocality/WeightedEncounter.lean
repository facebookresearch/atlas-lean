/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.TerminalWeights
public import MathlibExt.Probability.PercolationLocality.EncounterPacking
public import MathlibExt.Probability.PercolationLocality.ModularRatio

/-! # Weighted terminal count for encounters with three high branches -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- **High encounter.** The ambient radius-$r$ ball about $x$ is internally connected in
$J$, and deleting it separates three terminals of the component of $x$, all of weight at
least $a$ relative to $x$. No height restriction is placed on the intervening paths.

Source: Local definition for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def HighEncounter (J : SimpleGraph V) (D : V → V → ℝ) (r : ℕ) (a : ℝ) (x : V) : Prop :=
  let B := (closedWalkBall G x r : Set V)
  ConnectedPatch J B x ∧ ∃ T : Finset V, (∀ z ∈ T, J.Reachable x z ∧ a ≤ D x z) ∧
    ThreeTerminalBranches J B T

omit [DecidableEq V] in
private theorem branches_mono {J : SimpleGraph V} {B : Set V} {S T : Finset V}
    (h : S ⊆ T) (he : ThreeTerminalBranches J B S) : ThreeTerminalBranches J B T := by
  obtain ⟨x,hx,y,hy,z,hz,rest⟩ := he
  exact ⟨x,h hx,y,h hy,z,h hz,rest⟩

/-- **Weighted terminal inequality.** In one finite component of $J$, give vertex $x$
weight $D(o,x)$. If weights are positive and multiplicative, the total weight of the
high encounter centers times their required height ratio is at most the total component
weight times a bound for the size of a doubled ball.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem high_encounter_weight_le (J : SimpleGraph V) (D : V → V → ℝ) (r N : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hD : ∀ x z, 0 ≤ D x z) (hm : ∀ x y z, D x y * D y z = D x z)
    (o : V) (K E : Finset V) (hK : ∀ z, z ∈ K ↔ J.Reachable o z) (hE : E ⊆ K)
    (hN : ∀ x ∈ E, (closedWalkBall G x (r + r)).card ≤ N)
    (he : ∀ x ∈ E, HighEncounter G J D r a x) :
    a * ∑ x ∈ E, D o x ≤ N * ∑ z ∈ K, D o z := by
  classical
  rw [Finset.mul_sum]
  apply finite_tail_sum_le E K _ _ (fun x _ => mul_nonneg ha (hD o x)) (fun z _ => hD o z)
  intro t _
  let X := E.filter fun x => t ≤ a * D o x
  let T := K.filter fun z => t ≤ D o z
  change X.card ≤ N * T.card
  rw [Nat.mul_comm]
  apply all_encounter_count G J X T r N (fun x hx => hN x (Finset.mem_filter.mp hx).1)
  · exact fun x hx => (he x (Finset.mem_filter.mp hx).1).1
  · intro x hx z hz
    exact ((hK z).mp (Finset.mem_filter.mp hz).1).symm.trans
      ((hK x).mp (hE (Finset.mem_filter.mp hx).1))
  · intro x hx
    obtain ⟨hxE,hweight⟩ := Finset.mem_filter.mp hx
    obtain ⟨S,hS,hcut⟩ := (he x hxE).2
    refine branches_mono (S := S) ?_ hcut
    intro z hz
    obtain ⟨hr,hw⟩ := hS z hz
    refine Finset.mem_filter.mpr ⟨(hK _).mpr (((hK _).mp (hE hxE)).trans hr), ?_⟩
    exact hweight.trans ((mul_le_mul_of_nonneg_right hw (hD o x)).trans_eq
      ((mul_comm _ _).trans (hm o x z)))

end MathlibExt.Probability.PercolationLocality
