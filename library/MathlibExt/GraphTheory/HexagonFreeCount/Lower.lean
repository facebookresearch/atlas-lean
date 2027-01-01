/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HexagonFreeCount.Blowup
public import MathlibExt.GraphTheory.HexagonFreeCount.Lift
public import MathlibExt.GraphTheory.HexagonFreeCount.Twist
public import MathlibExt.GraphTheory.HexagonFreeCount.PolarityCount
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

/-!
# A labelled hexagon-free graph count

An affine polarity graph over a field of order $q=2^{2m+1}$ has $(q^4-q^2)/2$ edges. Independent
partial matchings on pairs of blocks of size 16 give a lower bound at $16q^3$ vertices.
-/

@[expose] public section
open Finset SimpleGraph

namespace MathlibExt.GraphTheory.HexagonFreeCount.BlockMatching

open Classical in
/-- **Counting labelled matching blowups.** For a finite linearly ordered base graph without
triangles or hexagons, with $v$ vertices and $e$ edges, the number of labelled hexagon-free graphs
on $vk$ vertices is at least the number of block matchings of size-$k$ blocks raised to the power
$e$. -/
theorem count_lifts {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (k N : ℕ) (hN : Fintype.card (V × Fin k) = N) (h₃ : (cycleGraph 3).Free G)
    (h₆ : (cycleGraph 6).Free G) :
    Fintype.card (Code k) ^ G.edgeFinset.card ≤
      (univ.filter fun H : SimpleGraph (Fin N) => (cycleGraph 6).Free H).card := by
  classical
  let e := Fintype.equivFinOfCardEq hN
  let T := univ.filter fun H : SimpleGraph (Fin N) => (cycleGraph 6).Free H
  let assign (D : OrEdge G → Code k) : T := ⟨(liftGraph G D).map e, by
    apply mem_filter.mpr
    refine ⟨mem_univ _, (free_congr_right (.map e _)).mp ?_⟩
    exact free_lift (projection G D) (fun _ _ _ => locally_injective G D) h₃ h₆⟩
  have inj : Function.Injective assign := fun _ _ h =>
    injective_lift G (SimpleGraph.map_injective e.toEmbedding (congrArg Subtype.val h))
  have h := Fintype.card_le_of_injective _ inj
  simpa only [Fintype.card_fun, Fintype.card_congr (orientEquiv G), card_edgeSet,
    Fintype.card_coe, T] using h

open Classical in
/-- **Lower bound for labelled hexagon-free graphs.** For $q=2^{2m+1}$ there are at least
$6199668952527617^{(q^4-q^2)/2}$ hexagon-free graphs on a fixed labelled vertex set of size
$16q^3$. -/
theorem affine_lower (m : ℕ) : let q := 2 ^ (2*m+1);
    6199668952527617 ^ ((q^4-q^2)/2) ≤
      (univ.filter fun H : SimpleGraph (Fin (16*q^3)) => (cycleGraph 6).Free H).card := by
  classical
  dsimp only
  let K := AffinePolarity.Fld m
  let instK : Fintype K := Fintype.ofFinite _
  let V := AffinePolarity.Point K
  let e := Fintype.equivFin V
  let ordV : LinearOrder V := LinearOrder.lift' e e.injective
  let θ := AffinePolarity.twist m
  let G := AffinePolarity.graph θ
  have hc : Fintype.card K = 2 ^ (2*m+1) := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 _ (by omega)
  have he := AffinePolarity.edge_count θ
  rw [hc] at he
  have hn : Fintype.card (V × Fin 16) = 16 * (2 ^ (2*m+1)) ^ 3 := by
    simp only [V, AffinePolarity.Point, Fintype.card_prod, Fintype.card_fin, hc]
    ring
  have h := count_lifts G 16 _ hn (AffinePolarity.free_three θ (AffinePolarity.twist_twist m))
    (AffinePolarity.free_six θ (AffinePolarity.twist_twist m))
  rw [count_sixteen] at h
  convert h using 2
  change _ = (AffinePolarity.graph θ).edgeFinset.card
  omega

end MathlibExt.GraphTheory.HexagonFreeCount.BlockMatching
