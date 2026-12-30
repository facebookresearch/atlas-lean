/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.HeavyClusters
public import MathlibExt.Probability.PercolationLocality.MarkedAutomorphisms
public import MathlibExt.Probability.PercolationLocality.CarrierObservable

/-! # Root independence of unrestricted modular-height crossings -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation Filter Topology
open scoped NNReal ENNReal

variable {V : Type*} (G : SimpleGraph V) (D : V → V → ℝ)

/-- **Unrestricted weight crossing.** The open component of $o$ contains a vertex with weight
from $o$ at least $a$, without any constraint on the heights along the connecting path.

Source: Local definition for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def unrestrictedHit (o : V) (a : ℝ) : Set (Sym2 V → Bool) :=
  {ω | ∃ y, a ≤ D o y ∧ y ∈ gcluster G ω o}

private theorem hit_iso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (D' : W → W → ℝ) (o : V)
    (hd : ∀ z, D' (e o) (e z) = D o z) (q : ℝ) (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliProductMeasure p hp).real (unrestrictedHit G D o q) =
      (bernoulliProductMeasure p hp).real (unrestrictedHit H D' (e o) q) := by
  let E : Sym2 V ≃ Sym2 W := {
    toFun := Sym2.map e
    invFun := Sym2.map e.symm
    left_inv := by rintro ⟨a,b⟩; simp
    right_inv := by rintro ⟨a,b⟩; simp }
  rw [bernoulli_relabel_real E]
  congr 1
  ext ω
  constructor
  · rintro ⟨z, hz, hw⟩; exact ⟨e z, (hd z).symm ▸ hz, hw.map (openBondIso e ω).toHom⟩
  · rintro ⟨z, hz, hw⟩
    obtain ⟨a, rfl⟩ := e.surjective z
    exact ⟨a, (hd a) ▸ hz, (SimpleGraph.Iso.reachable_iff (φ := openBondIso e ω)).mp hw⟩

/-- **Root independence of the unrestricted height tail.** In a transitive marked graph, using
the modular weight measured separately from each root gives the same probability at all roots for
a common weight threshold $a$.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem modular_hit_root_eq {A : Type*} (m : V → V → A) (ht : MarkTransitive G m) (o v : V)
    (a : ℝ) (p : ℝ≥0) (hp : p ≤ 1) : let W := modularRatio (markedAut G m)
    (bernoulliProductMeasure p hp).real (unrestrictedHit G W o a) =
      (bernoulliProductMeasure p hp).real (unrestrictedHit G W v a) := by
  let Γ := markedAut G m
  let W := modularRatio Γ (V := V)
  obtain ⟨g,hg⟩ := exists_markedAut_smul G m ht o v
  exact hg ▸ hit_iso G W (markedAutIso G m g) W o (modularRatio_smul Γ g o) a p hp

attribute [inherit_doc unrestrictedHit] unrestrictedHit.eq_1

end MathlibExt.Probability.PercolationLocality
