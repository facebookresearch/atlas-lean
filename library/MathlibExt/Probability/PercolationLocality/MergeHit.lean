/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.PathOpening
public import MathlibExt.Probability.PercolationLocality.CarrierObservable

/-! # Merging endpoint clusters by inserting a bond -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation SimpleGraph StatMech

variable {V : Type*} (G : SimpleGraph V)

/-- **Endpoint cluster after insertion.** Forcing an edge $\{x,y\}$ of the graph open makes its
endpoint's component precisely the union of its two previous endpoint components, finite or
infinite.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem gcluster_insert [DecidableEq V] {x y : V} (hxy : G.Adj x y) (ω : Sym2 V → Bool) :
    gcluster G (setOpen s(x, y) ω) x = gcluster G ω x ∪ gcluster G ω y := by
  let H := openSubgraph G ω
  let J := openSubgraph G (setOpen s(x, y) ω)
  have hH : H ≤ J := by
    intro u v h
    refine ⟨⟨?_, h.1.2⟩, h.2⟩
    change setOpen s(x, y) ω s(u, v) = true
    by_cases he : s(u, v) = s(x, y)
    · rw [he]; exact setOpen_self _ _
    · exact (setOpen_of_ne he ω).trans h.1.1
  have hnew (u v : V) (h : J.Adj u v) : H.Adj u v ∨ s(u, v) = s(x, y) := by
    by_cases he : s(u, v) = s(x, y)
    · exact Or.inr he
    · exact Or.inl ⟨⟨(setOpen_of_ne he ω).symm.trans h.1.1, h.1.2⟩, h.2⟩
  have hj : J.Adj x y := ⟨⟨setOpen_self _ _, hxy.ne⟩, hxy⟩
  ext z
  exact ⟨fun hw => (reach_after_open hnew hw).elim Or.inl id,
    fun hw => hw.elim (fun h => h.mono hH) (fun h => hj.reachable.trans (h.mono hH))⟩

/-- **Field hit on a finite set.** A set of $n$ bonds meets an independent green field with
one-bond probability $1-e^{-h}$ with probability $1-e^{-hn}$.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def hitFactor (h : ℝ) (n : ℕ) : ℝ := 1 - Real.exp (-h * n)

/-- **Merging hit factors.** For $h\ge0$, the excess of the two separate hit weights over
the weight of their union is at least the product of the hit weights, also for overlapping
finite bond sets.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem hitFactor_merge {h : ℝ} (hh : 0 ≤ h) {n m k : ℕ} (hk : k ≤ n + m) :
    hitFactor h n * hitFactor h m + hitFactor h k ≤ hitFactor h n + hitFactor h m := by
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Nat.cast_le.mpr hk : (k : ℝ) ≤ (n + m : ℕ))
    (neg_nonpos.mpr hh))
  rw [Nat.cast_add, mul_add, Real.exp_add] at he
  unfold hitFactor
  linarith

/-- **Total incident hit weight.** Sum the finite-cluster green-field hit probabilities at the
endpoints of an unordered edge $e$, counting a shared cluster only once and infinite clusters
with zero weight.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def pairHit [G.LocallyFinite] (h : ℝ) (x y : V) (ω : Sym2 V → Bool) : ℝ := by
  classical
  let hit (v : V) := hitFactor h (touching G (finiteCarrier G v ω)).card
  exact hit x + (if y ∈ gcluster G ω x then 0 else hit y)

/-- **Finite hit weight on a given component.** If the root's open component has vertex set
$K$, its carrier in the finite hit statistic is exactly $K$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem finiteCarrier_eq {u : V} {K : Finset V} {ω : Sym2 V → Bool}
    (h : gcluster G ω u = (K : Set V)) : finiteCarrier G u ω = K := by
  have hf : (gcluster G ω u).Finite := h ▸ K.finite_toSet
  rw [show finiteCarrier G u ω = hf.toFinset from dite_eq_left hf]
  exact Finset.coe_inj.mp (hf.coe_toFinset.trans h)

private theorem touching_union [G.LocallyFinite] [DecidableEq V] (A B : Finset V) :
    touching G (A ∪ B) = touching G A ∪ touching G B := by
  ext e
  simp only [mem_touching, Finset.mem_union]
  grind

/-- **Charge lost on joining two distinct finite clusters.** Inserting an edge between finite
clusters reduces the incident hit weight at the inserted edge $e$ by at least the product of
their two hit factors. This is a deterministic assertion for each configuration, not an
independence assumption.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem finite_merge_hit [G.LocallyFinite] [DecidableEq V] {h : ℝ} (hh : 0 ≤ h) {x y : V}
    (hxy : G.Adj x y) {ω : Sym2 V → Bool} {K L : Finset V} (hx : gcluster G ω x = (K : Set V))
    (hy : gcluster G ω y = (L : Set V)) (hd : y ∉ gcluster G ω x) :
    hitFactor h (touching G K).card * hitFactor h (touching G L).card +
      pairHit G h x y (setOpen s(x, y) ω) ≤ pairHit G h x y ω := by
  classical
  have hadj : (openSubgraph G (setOpen s(x, y) ω)).Adj x y := ⟨⟨setOpen_self _ _, hxy.ne⟩, hxy⟩
  have hnew : gcluster G (setOpen s(x, y) ω) x = ((K ∪ L : Finset V) : Set V) := by
    rw [gcluster_insert G hxy, hx, hy, Finset.coe_union]
  simp only [pairHit, ite_eq_left (show y ∈ gcluster G (setOpen s(x, y) ω) x from hadj.reachable),
    ite_eq_right hd, finiteCarrier_eq G hx, finiteCarrier_eq G hy, finiteCarrier_eq G hnew,
    add_zero, touching_union]
  exact hitFactor_merge hh (Finset.card_union_le ..)

attribute [inherit_doc hitFactor] hitFactor.eq_1
attribute [inherit_doc pairHit] pairHit.eq_1

end MathlibExt.Probability.PercolationLocality
