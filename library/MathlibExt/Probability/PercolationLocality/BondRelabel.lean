/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.TwoPoint
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! # Relabelling Bernoulli configurations and the two-point function -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation StatMech MeasureTheory SimpleGraph
open scoped NNReal

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- **Change of bond coordinates.** Pulling configurations back along an equivalence of index
sets preserves the homogeneous Bernoulli law $\mathbb P_p$, even for the outer measure of
arbitrary events.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem bernoulli_relabel_real {I J : Type*} (e : I ≃ J) (p : ℝ≥0) (hp : p ≤ 1)
    (A : Set (ConfigSpace I)) : (bernoulliProductMeasure (E := I) p hp).real A =
      (bernoulliProductMeasure (E := J) p hp).real ((fun ω i => ω (e i)) ⁻¹' A) := by
  let f := MeasurableEquiv.piCongrLeft (fun _ : I => Bool) e.symm
  have hc : (f : ConfigSpace J → ConfigSpace I) = (fun ω i => ω (e i)) := by
    funext ω i
    change (Equiv.piCongrLeft (fun _ : I => Bool) e.symm) ω i = ω (e i)
    simpa only [Equiv.symm_apply_apply] using
      Equiv.piCongrLeft_apply_apply (fun _ : I => Bool) e.symm ω (e i)
  have hmap : (bernoulliProductMeasure (E := J) p hp).map f = bernoulliProductMeasure p hp :=
    Measure.infinitePi_map_piCongrLeft (fun _ : I => StatMech.bernoulliMeasure p hp) e.symm
  rw [Measure.real, ← hmap, f.map_apply, hc]; rfl

/-- **Mapping an open subgraph.** A graph isomorphism $f$ identifies the open subgraph of a
pulled-back bond configuration with the open subgraph of the original configuration.

Source: Local definition for the two-point estimate on growing graphs; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def openBondIso (e : G ≃g H) (ω : Sym2 W → Bool) :
    openSubgraph G (fun i => ω (i.map e)) ≃g openSubgraph H ω where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    simp [openSubgraph, inf_adj, fromEdgeSet_adj, e.map_adj_iff]

/-- **Isomorphism invariance of connectivity.** In isomorphic graphs the connection probabilities
of corresponding vertex pairs agree at the same density $p$.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem twoPoint_iso (e : G ≃g H) (p : ℝ≥0) (hp : p ≤ 1) (x y : V) :
    twoPoint G p hp x y = twoPoint H p hp (e x) (e y) := by
  let E : Sym2 V ≃ Sym2 W := {
    toFun := Sym2.map e
    invFun := Sym2.map e.symm
    left_inv := by rintro ⟨a,b⟩; simp
    right_inv := by rintro ⟨a,b⟩; simp }
  change (bernoulliProductMeasure (E := Sym2 V) p hp).real _ =
    (bernoulliProductMeasure (E := Sym2 W) p hp).real _
  rw [bernoulli_relabel_real E]
  congr 1
  ext ω
  exact (SimpleGraph.Iso.reachable_iff (φ := openBondIso e ω) (u := x) (v := y)).symm

/-- **Two-point symmetry.** The probability of an open connection satisfies
$\tau_p(x,y)=\tau_p(y,x)$.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem twoPoint_comm (G : SimpleGraph V) (p : ℝ≥0) (hp : p ≤ 1) (x y : V) :
    twoPoint G p hp x y = twoPoint G p hp y x := by
  apply congrArg ((gbernoulliLaw (V := V) (p : ℝ) p.2 hp).real)
  ext ω
  exact ⟨fun h => h.symm, fun h => h.symm⟩

end MathlibExt.Probability.PercolationLocality
