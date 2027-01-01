/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.EmbeddedWindow
public import MathlibExt.Probability.PercolationLocality.LocalVolume
public import MathlibExt.Probability.PercolationLocality.BallRestriction

/-! # Local transport of finite flux certificates -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open scoped NNReal

/-- **Flux under an interior embedding.** An induced embedding preserves the flux at a finite set
$S$ if every neighbour of every image vertex of the set lies in the embedding's range.

Source: Local proof for the finite-set flux criterion; see [H. Duminil-Copin and V. Tassion, *A
new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*
(§1.1, equations (1.1)–(1.2))][DuminilCopinTassion2016Sharpness] for the surrounding result. -/
theorem boundaryFlux_embed {V W : Type*} [Countable V] {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (f : G ↪g H) (p : ℝ≥0) (hp : p ≤ 1) (o : V) (S : Finset V)
    (hfull : ∀ x ∈ S, ∀ z, H.Adj (f x) z → ∃ y, f y = z) :
    boundaryFlux G p hp o S = boundaryFlux H p hp (f o) (S.map f.toEmbedding) := by
  classical
  let T := S.map f.toEmbedding
  have hmem (z : V) : f z ∈ T ↔ z ∈ S := Finset.mem_map' _
  apply Finset.sum_bij (fun e _ => (f e.1, f e.2))
  · intro e he
    obtain ⟨hx, ha, hy⟩ := mem_boundaryPairs.mp he
    exact mem_boundaryPairs.mpr ⟨(hmem _).mpr hx, f.map_rel_iff.mpr ha, mt (hmem _).mp hy⟩
  · intro a _ b _ he
    exact Prod.ext (f.injective (congrArg Prod.fst he)) (f.injective (congrArg Prod.snd he))
  · rintro ⟨x, y⟩ h
    obtain ⟨hx, hxy, hy⟩ := mem_boundaryPairs.mp h
    obtain ⟨x, hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨z, rfl⟩ := hfull x hx' y hxy
    exact ⟨(x, z), mem_boundaryPairs.mpr ⟨hx', f.map_rel_iff.mp hxy, mt (hmem _).mpr hy⟩, rfl⟩
  · intro e _
    exact congrArg (· * (p : ℝ)) (inside_windowProb_embed f p hp S o e.1)

private theorem ball_finite {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hc : G.Connected)
    (o : V) (r : ℕ) : Finite {x // G.dist o x ≤ r} := by
  classical
  have hh := (closedWalkBall G o r).finite_toSet
  rw [coe_closedWalkBall G hc] at hh
  exact hh.to_subtype

private theorem ball_inner_flux {V : Type*} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    (hc : G.Connected) (o : V) (r : ℕ) [(ball G o (r + 1)).LocallyFinite]
    (p : ℝ≥0) (hp : p ≤ 1) (S : Finset {x // G.dist o x ≤ r + 1}) (hS : ∀ x ∈ S, G.dist o x ≤ r) :
    boundaryFlux (ball G o (r + 1)) p hp ⟨o, by simp⟩ S =
      boundaryFlux G p hp o (S.map (Function.Embedding.subtype _)) := by
  let f : ball G o (r + 1) ↪g G := SimpleGraph.Embedding.induce {z | G.dist o z ≤ r + 1}
  have hfull (x) (hx : x ∈ S) (z : V) (hz : G.Adj (f x) z) : ∃ y, f y = z := by
    have hs : G.dist o x.val + G.dist x.val z ≤ r + 1 :=
      Nat.add_le_add (hS x hx) (G.dist_le hz.toWalk)
    exact ⟨⟨z, hc.dist_triangle.trans hs⟩, rfl⟩
  exact boundaryFlux_embed f p hp ⟨o, by simp⟩ S hfull

/-- **A finite flux certificate transports across a rooted ball isomorphism.** For a finite set
$S$ containing the root in a countable connected locally finite graph, take any radius $r$
containing $S$. If another such graph agrees to radius $r+1$, it has a finite set containing
its root with exactly the same flux at the same bond density.

Source: Local proof for the finite-set flux criterion; see [H. Duminil-Copin and V. Tassion, *A
new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*
(§1.1, equations (1.1)–(1.2))][DuminilCopinTassion2016Sharpness] for the surrounding result. -/
theorem transfer_flux_certificate {V W : Type*} [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (hc : G.Connected) (hd : H.Connected) (p : ℝ≥0) (hp : p ≤ 1) {u : V} {v : W} {r : ℕ}
    (S : Finset V) (hu : u ∈ S) (hS : ∀ x ∈ S, G.dist u x ≤ r)
    (e : ball G u (r + 1) ≃g ball H v (r + 1)) (he : (e ⟨u, by simp⟩ : W) = v) :
    ∃ T : Finset W, v ∈ T ∧ boundaryFlux H p hp v T = boundaryFlux G p hp u S := by
  classical
  let finG := ball_finite hc u (r + 1)
  let finH := ball_finite hd v (r + 1)
  let lfG : (ball G u (r + 1)).LocallyFinite := fun _ => Fintype.ofFinite _
  let lfH : (ball H v (r + 1)).LocallyFinite := fun _ => Fintype.ofFinite _
  let U := S.subtype (fun x => G.dist u x ≤ r + 1)
  let W' := U.map e.toEquiv.toEmbedding
  let T := W'.map (Function.Embedding.subtype _)
  have hsU (z) (hz : z ∈ U) : G.dist u z.val ≤ r := hS _ (Finset.mem_subtype.mp hz)
  have hT (z) (hz : z ∈ W') : H.dist v z.val ≤ r := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    exact (image_dist hc hd e he x).trans_le (hsU x hx)
  have hroot : e ⟨u, by simp⟩ = ⟨v, by simp⟩ := Subtype.ext he
  have hUroot : (⟨u, by simp⟩ : {x // G.dist u x ≤ r + 1}) ∈ U := Finset.mem_subtype.mpr hu
  have hWroot := Finset.mem_map_of_mem e.toEquiv.toEmbedding hUroot
  have hv : (⟨v, by simp⟩ : {x // H.dist v x ≤ r + 1}) ∈ W' := hroot ▸ hWroot
  refine ⟨T, Finset.mem_map_of_mem _ hv, ?_⟩
  rw [← ball_inner_flux hd v r p hp W' hT, ← hroot, ← boundaryFlux_iso e p hp ⟨u, by simp⟩ U,
    ball_inner_flux hc u r p hp U hsU,
    Finset.subtype_map_of_mem (fun x hx => (hS x hx).trans (Nat.le_succ _))]

end MathlibExt.Probability.PercolationLocality
