/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.FluxIsomorphism
import MathlibExt.Probability.PercolationLocality.WindowEscape
public import MathlibExt.Probability.Percolation.SurfaceReassembly

/-! # Comparing finite-window probabilities under induced graph embeddings -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory SimpleGraph
open scoped NNReal

/-- **Restriction to an embedded set of Bernoulli coordinates.** Pullback along an injection of
index sets sends the larger Bernoulli product law to the smaller product law at the same density
$p$.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem bernoulli_precomp_map {I J : Type*} (i : I ↪ J) (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliProductMeasure (E := J) p hp).map (fun ω j => ω (i j)) =
      bernoulliProductMeasure (E := I) p hp := by
  let e := Equiv.ofInjective i i.injective
  let s := Set.range i
  let f := MeasurableEquiv.piCongrLeft (fun _ : I => Bool) e.symm
  have h (ω : s → Bool) (j : I) : f ω j = ω (e j) := by
    change (Equiv.piCongrLeft (fun _ : I => Bool) e.symm) ω j = ω (e j)
    simpa only [Equiv.symm_apply_apply] using
      Equiv.piCongrLeft_apply_apply (fun _ : I => Bool) e.symm ω (e j)
  have heq : (fun (ω : J → Bool) j => ω (i j)) = f ∘ s.domRestrict := by
    funext ω j
    exact (h (s.domRestrict ω) j).symm
  rw [heq, ← Measure.map_map f.measurable (by fun_prop)]
  unfold bernoulliProductMeasure
  rw [Measure.infinitePi_map_restrict']
  exact Measure.infinitePi_map_piCongrLeft (fun _ : I => StatMech.bernoulliMeasure p hp) e.symm

private theorem window_rel {V : Type*} {G : SimpleGraph V} {S : Finset V} {ω : Sym2 V → Bool}
    {x y : V} : (windowGraph G S.sym2 ω).Adj x y ↔
      G.Adj x y ∧ ω s(x,y) = true ∧ x ∈ S ∧ y ∈ S := by
  change s(x,y) ∈ (windowGraph G S.sym2 ω).edgeSet ↔ _
  rw [mem_window_edges, Finset.mk_mem_sym2_iff]
  rfl

private theorem window_preimage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (S : Finset V) (x y : V) :
    (fun (ω : Sym2 W → Bool) i => ω (f.toEmbedding.sym2Map i)) ⁻¹'
        windowConnection G S.sym2 x y =
          windowConnection H (S.map f.toEmbedding).sym2 (f x) (f y) := by
  classical
  ext ω
  let X := windowGraph G S.sym2 (fun i => ω (f.toEmbedding.sym2Map i))
  let T := S.map f.toEmbedding
  let Y := windowGraph H T.sym2 ω
  have hs (v : V) : f v ∈ T ↔ v ∈ S := Finset.mem_map' _
  have hy (a b : V) : Y.Adj (f a) (f b) ↔ X.Adj a b := by
    rw [show Y = windowGraph H T.sym2 ω from rfl, window_rel, window_rel, f.map_rel_iff, hs, hs]
    rfl
  let fwd : X →g Y := ⟨f, fun h => (hy _ _).mpr h⟩
  let inhabitant : Nonempty V := ⟨x⟩
  let l := Function.invFun f
  have hl : Function.LeftInverse l f := Function.leftInverse_invFun f.injective
  let back : Y →g X := ⟨l, by
    intro u v huv
    obtain ⟨_, _, hu, hv⟩ := window_rel.mp huv
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hv
    change X.Adj (l (f u)) (l (f v))
    rw [hl, hl]
    exact (hy u v).mp huv⟩
  change X.Reachable x y ↔ Y.Reachable (f x) (f y)
  constructor
  · exact fun h => h.map fwd
  · intro h
    have hh : X.Reachable (l (f x)) (l (f y)) := h.map back
    rwa [hl, hl] at hh

/-- **Embedded finite-window law.** For an induced graph embedding out of a countable graph,
connection inside a finite vertex set $S$ has the same probability as connection inside its
image. The ambient target graph need not be isomorphic to the source.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem inside_windowProb_embed {V W : Type*} [Countable V] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (p : ℝ≥0) (hp : p ≤ 1) (S : Finset V) (x y : V) :
    windowProb G p hp S.sym2 x y =
      windowProb H p hp (S.map f.toEmbedding).sym2 (f x) (f y) := by
  let A := windowConnection G S.sym2 x y
  have hm : MeasurableSet A := StatMech.Percolation.measurableSet_of_dependsOn
    (ih_indicator_dependsOn_of_event (windowConnection_dependsOn G S.sym2 x y))
  change (bernoulliProductMeasure (E := Sym2 V) p hp).real A = _
  rw [Measure.real, ← bernoulli_precomp_map f.toEmbedding.sym2Map p hp,
    Measure.map_apply (by fun_prop) hm]
  exact congrArg (fun t => ((bernoulliProductMeasure (E := Sym2 W) p hp) t).toReal)
    (window_preimage f S x y)

end MathlibExt.Probability.PercolationLocality
