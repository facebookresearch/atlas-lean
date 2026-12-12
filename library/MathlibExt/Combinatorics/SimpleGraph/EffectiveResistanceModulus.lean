/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.DartLaplacian
public import MathlibExt.Combinatorics.EndpointMapMultigraph.EffectiveResistance
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Effective resistance and the modulus of paths on a finite simple graph

Give every edge of a finite simple graph `G` unit resistance. The effective conductance
`C_eff(a, b)` and the effective resistance `R_eff(a, b) = 1 / C_eff(a, b)` are those of
`MathlibExt.Combinatorics.EndpointMapMultigraph` for the multigraph of the darts of `G`, with
conductance `1 / 2` on each dart (two opposite darts per edge), whose Laplacian is the graph
Laplacian `G.lapMatrix ℝ` (`EndpointMapMultigraph.laplacian_dart_eq_lapMatrix`). For `a ≠ b`
the effective conductance is the minimum energy `∑_{uv ∈ E} (U u - U v)²` of a function `U` with
`U a = 0` and `U b = 1` (the capacity of the source), and, by
`EndpointMapMultigraph.effectiveResistance_eq_sub_of_laplacian_mulVec`, the effective resistance
is the potential difference `u a - u b` of any potential `u` with `L u = δ_a - δ_b`.

The *modulus* `Mod(a, b)` of the family of paths from `a` to `b` is the infimum of the energy
`∑_e ρ(e)²` over the densities `ρ ≥ 0` on the edges such that every path from `a` to `b` has
`ρ`-length (the sum of `ρ` over its edges) at least `1`. The source takes the family of connected
subgraphs containing `a` and `b`; for nonnegative `ρ` this has the same admissible densities as
the family of simple paths used here.

Values of the infima follow Lean's convention `sInf ∅ = 0`. For `a = b` no function `U` has
`U a = 0` and `U a = 1`, and no density is admissible because the one-vertex path has `ρ`-length
`0`, so `C_eff(a, a) = Mod(a, a) = 0` (the source's modulus of a family containing a constant curve
is infinite). For `a` and `b` in different components the family of paths is empty, every density
is admissible and `Mod(a, b) = 0`.

## Main definitions

* `SimpleGraph.effectiveConductance`, `SimpleGraph.effectiveResistance`: the effective
  conductance and resistance of a finite simple graph with unit resistances, as abbreviations for
  those of its dart multigraph;
* `SimpleGraph.modulus`: the modulus of the family of paths from `a` to `b`.

## Main results

* `SimpleGraph.effectiveResistance_self`, `SimpleGraph.effectiveConductance_comm`,
  `SimpleGraph.effectiveResistance_comm`: `R_eff(a, a) = 0` and the symmetry of `C_eff` and
  `R_eff`;
* `SimpleGraph.modulus_self`: `Mod(a, a) = 0`.

## References

* J. Ericson, P. Poggi-Corradini and H. Zhang, *Effective resistance on graphs and the
  Epidemic quasimetric*, Involve 7 (2014) 97–124, doi:10.2140/involve.2014.7.97
  (arXiv:1210.1460), Sections 5 and 6.
-/

@[expose] public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Effective conductance** `C_eff(a, b)` of a finite simple graph with unit resistances: the
effective conductance of the multigraph of its darts with conductance `1 / 2` on each dart, that
is the minimum of `∑_{uv ∈ E} (U u - U v)²` over the functions `U` with `U a = 0` and `U b = 1`
(`0` for `a = b`). -/
noncomputable abbrev effectiveConductance (a b : V) : ℝ :=
  EndpointMapMultigraph.effectiveConductance (fun d : G.Dart => d.fst) (fun d => d.snd)
    (fun _ => (1 / 2 : ℝ)) a b

/-- **Effective resistance** `R_eff(a, b) = 1 / C_eff(a, b)` of a finite simple graph with unit
resistances, the effective resistance of the multigraph of its darts with conductance `1 / 2` on
each dart. For `a ≠ b` in the same component it is the potential difference `u a - u b` of any
`u` with `G.lapMatrix ℝ *ᵥ u = Pi.single a 1 - Pi.single b 1`. By Lean's convention `0⁻¹ = 0` it
is read as `0` when `C_eff(a, b) = 0`, that is for `a = b` and for `a` and `b` in different
components (`EndpointMapMultigraph.effectiveResistance`). -/
noncomputable abbrev effectiveResistance (a b : V) : ℝ :=
  EndpointMapMultigraph.effectiveResistance (fun d : G.Dart => d.fst) (fun d => d.snd)
    (fun _ => (1 / 2 : ℝ)) a b

/-- **Modulus** `Mod(a, b)` of the family of paths from `a` to `b`: the infimum of the energy
`∑_e ρ(e)²` of the densities `ρ ≥ 0` on the edges for which every path from `a` to `b` has
`ρ`-length at least `1`. The `ρ`-length of a path is the sum of `ρ` over its edges. The infimum is
`0` when no density is admissible (`a = b`) and when every density is (`a`, `b` in different
components).

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 6.2 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
noncomputable def modulus (a b : V) : ℝ :=
  sInf ((fun ρ : Sym2 V → ℝ => ∑ e ∈ G.edgeFinset, ρ e ^ 2) ''
    {ρ : Sym2 V → ℝ | (∀ e ∈ G.edgeSet, 0 ≤ ρ e) ∧
      ∀ p : G.Path a b, 1 ≤ (p.1.edges.map ρ).sum})

/-- The effective conductance of a vertex with itself is `0`: no function has `U a = 0` and
`U a = 1`. -/
theorem effectiveConductance_self (a : V) : G.effectiveConductance a a = 0 := by
  have h : {q | ∃ x : V → ℝ, x a = 0 ∧ x a = 1 ∧ q = x ⬝ᵥ
      (EndpointMapMultigraph.laplacian (fun d : G.Dart => d.fst) (fun d => d.snd)
        (fun _ => (1 / 2 : ℝ)) *ᵥ x)} = ∅ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, h0, h1, -⟩
    exact zero_ne_one (h0.symm.trans h1)
  unfold SimpleGraph.effectiveConductance EndpointMapMultigraph.effectiveConductance
  rw [h, Real.sInf_empty]

/-- The effective resistance of a vertex with itself is `0`. -/
theorem effectiveResistance_self (a : V) : G.effectiveResistance a a = 0 := by
  have h := G.effectiveConductance_self a
  unfold SimpleGraph.effectiveConductance at h
  unfold SimpleGraph.effectiveResistance EndpointMapMultigraph.effectiveResistance
  rw [h, _root_.inv_zero]

/-- **The effective conductance is symmetric**: `x ↦ 1 - x` exchanges the admissible functions
for `(a, b)` and `(b, a)` and preserves the energy. -/
theorem effectiveConductance_comm (a b : V) :
    G.effectiveConductance a b = G.effectiveConductance b a := by
  have key : ∀ a b : V, {q | ∃ x : V → ℝ, x a = 0 ∧ x b = 1 ∧ q = x ⬝ᵥ
      (EndpointMapMultigraph.laplacian (fun d : G.Dart => d.fst) (fun d => d.snd)
        (fun _ => (1 / 2 : ℝ)) *ᵥ x)} ⊆ {q | ∃ x : V → ℝ, x b = 0 ∧ x a = 1 ∧ q = x ⬝ᵥ
      (EndpointMapMultigraph.laplacian (fun d : G.Dart => d.fst) (fun d => d.snd)
        (fun _ => (1 / 2 : ℝ)) *ᵥ x)} := by
    rintro a b q ⟨x, ha, hb, rfl⟩
    refine ⟨fun v => 1 - x v, by simp [hb], by simp [ha], ?_⟩
    rw [EndpointMapMultigraph.dotProduct_mulVec_laplacian,
      EndpointMapMultigraph.dotProduct_mulVec_laplacian]
    exact Finset.sum_congr rfl fun e _ => by ring
  unfold SimpleGraph.effectiveConductance EndpointMapMultigraph.effectiveConductance
  rw [Set.Subset.antisymm (key a b) (key b a)]

/-- **The effective resistance is symmetric.** -/
theorem effectiveResistance_comm (a b : V) :
    G.effectiveResistance a b = G.effectiveResistance b a := by
  have h := G.effectiveConductance_comm a b
  unfold SimpleGraph.effectiveConductance at h
  unfold SimpleGraph.effectiveResistance EndpointMapMultigraph.effectiveResistance
  rw [h]

omit [DecidableEq V] in
/-- The modulus of a vertex with itself is `0`: no density is admissible, because the path with
no edge has `ρ`-length `0`. -/
theorem modulus_self (a : V) : G.modulus a a = 0 := by
  have h : {ρ : Sym2 V → ℝ | (∀ e ∈ G.edgeSet, 0 ≤ ρ e) ∧
      ∀ p : G.Path a a, 1 ≤ (p.1.edges.map ρ).sum} = ∅ := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h
    have := h ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩
    simp at this
    linarith
  rw [modulus, h, Set.image_empty, Real.sInf_empty]

end SimpleGraph
