/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# A planar path as a single graph over a regular coordinate

Rolle's theorem rules out multiple parameters with the same first coordinate. Local inverses
therefore agree with the single inverse on its image; the derivative of the graph function
is the ratio of the coordinate velocities.
-/

public section

open Set Filter Function
open scoped Topology

namespace RegularCoordinateGraph

variable {a b : ℝ} {X Y : ℝ → ℝ}

private theorem coord_inj (hX : ContinuousOn X (Ioo a b))
    (hn : ∀ t ∈ Ioo a b, deriv X t ≠ 0) : InjOn X (Ioo a b) := by
  have H {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y)
      (he : X x = X y) : False := by
    have hsub : Icc x y ⊆ Ioo a b := Icc_subset_Ioo hx.1 hy.2
    obtain ⟨t, ht, h⟩ := exists_deriv_eq_zero hxy (hX.mono hsub) he
    exact hn t (hsub (Ioo_subset_Icc_self ht)) h
  intro x hx y hy he
  exact (lt_trichotomy x y).elim (fun h => (H hx hy h he).elim) (fun h =>
    h.elim id (fun h => (H hy hx h he.symm).elim))

/-- **Global inverse for a regular real coordinate on an open interval.**
Suppose $X$ is $C^1$ on $(a,b)$ and $X'(t)\ne0$ throughout that interval. Then $X$ is injective
there, and its image is an open interval (possibly empty or unbounded). At every $X(t)$ in that
image the inverse parameter function has derivative $1/X'(t)$. Values outside the open image
do not affect that derivative.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Theorem 8.5.1,
p. 51, gives the local inverse and its derivative. Exercise 8.5.6, p. 58, asks for a global
graph of a planar curve. The inverse of its first coordinate on the entire image and the
derivative formula there are derived here.
-/
theorem inverse_coordinate_on_interval (hX : ContDiffOn ℝ 1 X (Ioo a b))
    (hn : ∀ t ∈ Ioo a b, deriv X t ≠ 0) :
    InjOn X (Ioo a b) ∧ IsOpen (X '' Ioo a b) ∧ (X '' Ioo a b).OrdConnected ∧
    ∀ t ∈ Ioo a b, HasDerivAt (invFunOn X (Ioo a b)) (deriv X t)⁻¹ (X t) := by
  have hin := coord_inj hX.continuousOn hn
  have H {t : ℝ} (ht : t ∈ Ioo a b) := ((hX t ht).contDiffAt
    (isOpen_Ioo.mem_nhds ht)).hasStrictDerivAt_deriv one_ne_zero
  refine ⟨hin, isOpen_iff_mem_nhds.mpr ?_,
    (isPreconnected_Ioo.image X hX.continuousOn).ordConnected,
    fun t ht => (H ht).to_local_left_inverse (hn t ht) ?_ |>.hasDerivAt⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [← (H ht).map_nhds_eq (hn t ht)]
    exact image_mem_map (isOpen_Ioo.mem_nhds ht)
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz using hin.leftInvOn_invFunOn hz

/-- **Slope of the global graph parameterized by a regular coordinate.**
Let $X,Y$ be $C^1$ on $(a,b)$ and $X'$ nowhere zero there. On $X((a,b))$ define
$G(s)=Y(X^{-1}(s))$ using the inverse on $(a,b)$. The graph function is differentiable at every
$X(t)$ for $a<t<b$, with derivative $Y'(t)/X'(t)$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.5, Exercise 8.5.6, p. 58. The slope formula is derived here from the global graph description. -/
theorem hasDerivAt_graph_at_coordinate (hX : ContDiffOn ℝ 1 X (Ioo a b))
    (hY : ContDiffOn ℝ 1 Y (Ioo a b)) (hn : ∀ t ∈ Ioo a b, deriv X t ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo a b) : HasDerivAt (Y ∘ invFunOn X (Ioo a b)) (deriv Y t / deriv X t) (X t) := by
  obtain ⟨hin, -, -, hd⟩ := inverse_coordinate_on_interval hX hn
  have h := ((hY t ht).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero
  have hy : HasDerivAt Y (deriv Y t) (invFunOn X (Ioo a b) (X t)) := by
    rw [hin.leftInvOn_invFunOn ht]; exact h.hasDerivAt
  simpa only [div_eq_mul_inv] using hy.comp (X t) (hd t ht)

/-- **A regular first coordinate makes the whole planar curve a graph.**
Let $t\mapsto(X(t),Y(t))$ be a $C^1$ planar curve on $(a,b)$ with $X'(t)\ne0$ for all
$a<t<b$. There is an open interval $I$ and a $C^1$ function $G$ on $I$ such that $(x,y)$ lies
on the curve exactly when $x\in I$ and $y=G(x)$. The interval need not have finite endpoints;
for an empty parameter interval its image is empty.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.5, Exercise 8.5.6, p. 58, for a parameter interval $(a,b)$ with $a<b$. The coordinate functions
express the components of the source's planar map; the case of an empty parameter interval is
proved here. -/
theorem exists_contDiff_graph_of_regular_coordinate (hX : ContDiffOn ℝ 1 X (Ioo a b))
    (hY : ContDiffOn ℝ 1 Y (Ioo a b)) (hn : ∀ t ∈ Ioo a b, deriv X t ≠ 0) :
    ∃ (I : Set ℝ) (G : ℝ → ℝ), IsOpen I ∧ I.OrdConnected ∧ ContDiffOn ℝ 1 G I ∧
      ∀ x y, (x,y) ∈ (fun t => (X t,Y t)) '' Ioo a b ↔ x ∈ I ∧ y = G x := by
  let I := X '' Ioo a b
  let u := invFunOn X (Ioo a b)
  obtain ⟨hin, ho, hI, hd⟩ := inverse_coordinate_on_interval hX hn
  have hu : MapsTo u I (Ioo a b) := by
    rintro _ ⟨t,ht,rfl⟩; simpa only [u, hin.leftInvOn_invFunOn ht] using ht
  have huc : ContinuousOn u I := by
    rintro _ ⟨t,ht,rfl⟩; exact (hd t ht).continuousAt.continuousWithinAt
  have hG (s) (hs : s ∈ I) : HasDerivAt (Y ∘ u) (deriv Y (u s) / deriv X (u s)) s := by
    obtain ⟨t,ht,rfl⟩ := hs
    simpa only [u, hin.leftInvOn_invFunOn ht] using hasDerivAt_graph_at_coordinate hX hY hn ht
  refine ⟨I, Y ∘ u, ho, hI, (contDiffOn_one_iff_derivWithin ho.uniqueDiffOn).mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun s hs => (hG s hs).differentiableAt.differentiableWithinAt
  · apply ContinuousOn.congr (f := fun s => deriv Y (u s) / deriv X (u s))
    · exact ((hY.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp huc hu).div
        ((hX.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp huc hu) (fun s hs => hn _ (hu hs))
    · exact fun s hs => (hG s hs).hasDerivWithinAt.derivWithin (ho.uniqueDiffOn s hs)
  · intro x y
    constructor
    · rintro ⟨t,ht,he⟩; cases he
      exact ⟨mem_image_of_mem _ ht, (congrArg Y (hin.leftInvOn_invFunOn ht)).symm⟩
    · rintro ⟨⟨t,ht,rfl⟩,rfl⟩
      exact ⟨t, ht, Prod.ext rfl (congrArg Y (hin.leftInvOn_invFunOn ht)).symm⟩

end RegularCoordinateGraph
