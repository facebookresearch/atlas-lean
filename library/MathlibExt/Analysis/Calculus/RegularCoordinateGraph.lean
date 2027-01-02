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

Rolle's theorem rules out multiple parameters with the same first coordinate. A nonzero derivative
already makes the coordinate differentiable, so no separate regularity of the first coordinate is
needed for the inverse and its derivative: the image is open because no parameter is an extremum,
the inverse is monotone and hence continuous, and the derivative of the graph function is the
ratio of the coordinate velocities.
-/

public section

open Set Filter Function
open scoped Topology

namespace RegularCoordinateGraph

variable {a b : ℝ} {X Y : ℝ → ℝ}

private theorem coord_inj (hn : ∀ t ∈ Ioo a b, deriv X t ≠ 0) : InjOn X (Ioo a b) := by
  have hX : ContinuousOn X (Ioo a b) := fun t ht =>
    (differentiableAt_of_deriv_ne_zero (hn t ht)).continuousAt.continuousWithinAt
  have H {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y)
      (he : X x = X y) : False := by
    have hsub : Icc x y ⊆ Ioo a b := Icc_subset_Ioo hx.1 hy.2
    obtain ⟨t, ht, h⟩ := exists_deriv_eq_zero hxy (hX.mono hsub) he
    exact hn t (hsub (Ioo_subset_Icc_self ht)) h
  intro x hx y hy he
  exact (lt_trichotomy x y).elim (fun h => (H hx hy h he).elim) (fun h =>
    h.elim id (fun h => (H hy hx h he.symm).elim))

/-- **Global inverse for a regular real coordinate on an open interval.**
Suppose $X'(t)$ exists and is nonzero throughout $(a,b)$ (no continuity of $X'$ is assumed). Then
$X$ is injective there, and its image is an open interval (possibly empty or unbounded). At every
$X(t)$ in that image the inverse parameter function has derivative $1/X'(t)$. Values outside the
open image do not affect that derivative.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Theorem 8.5.1,
p. 51, gives the local inverse and its derivative for a $C^1$ map; for $X$ that is $C^1$ on
$(a,b)$ this statement is that special case, made global. Exercise 8.5.6, p. 58, asks for a
global graph of a planar curve. The inverse of its first coordinate on the entire image and the
derivative formula there, without the $C^1$ assumption, are derived here.
-/
theorem inverse_coordinate_on_interval (hn : ∀ t ∈ Ioo a b, deriv X t ≠ 0) :
    InjOn X (Ioo a b) ∧ IsOpen (X '' Ioo a b) ∧ (X '' Ioo a b).OrdConnected ∧
    ∀ t ∈ Ioo a b, HasDerivAt (invFunOn X (Ioo a b)) (deriv X t)⁻¹ (X t) := by
  have hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ X t := fun t ht =>
    differentiableAt_of_deriv_ne_zero (hn t ht)
  have hc : ContinuousOn X (Ioo a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hin := coord_inj hn
  have hI : (X '' Ioo a b).OrdConnected := (isPreconnected_Ioo.image X hc).ordConnected
  -- No parameter is an extremum (Fermat), so every image point has image points on both sides.
  have ho : IsOpen (X '' Ioo a b) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t, ht, rfl⟩
    have hup : ∃ s ∈ Ioo a b, X t < X s := by
      by_contra h; push Not at h
      exact hn t ht (IsMaxOn.isLocalMax (isMaxOn_iff.mpr h) (isOpen_Ioo.mem_nhds ht)).deriv_eq_zero
    have hdown : ∃ s ∈ Ioo a b, X s < X t := by
      by_contra h; push Not at h
      exact hn t ht (IsMinOn.isLocalMin (isMinOn_iff.mpr h) (isOpen_Ioo.mem_nhds ht)).deriv_eq_zero
    obtain ⟨s1, hs1, h1⟩ := hup
    obtain ⟨s2, hs2, h2⟩ := hdown
    exact mem_of_superset (Ioo_mem_nhds h2 h1)
      (Ioo_subset_Icc_self.trans (hI.out ⟨s2, hs2, rfl⟩ ⟨s1, hs1, rfl⟩))
  refine ⟨hin, ho, hI, fun t ht => ?_⟩
  have hab : a < b := ht.1.trans ht.2
  set g := invFunOn X (Ioo a b)
  have hgX : ∀ s ∈ Ioo a b, g (X s) = s := fun s hs => hin.leftInvOn_invFunOn hs
  have hXg : ∀ y ∈ X '' Ioo a b, X (g y) = y := fun y hy => invFunOn_eq hy
  have hgmaps : ∀ y ∈ X '' Ioo a b, g y ∈ Ioo a b := by
    rintro _ ⟨s, hs, rfl⟩; rw [hgX s hs]; exact hs
  have himg : g '' (X '' Ioo a b) = Ioo a b := by
    ext s; constructor
    · rintro ⟨y, hy, rfl⟩; exact hgmaps y hy
    · intro hs; exact ⟨X s, ⟨s, hs, rfl⟩, hgX s hs⟩
  have hmem : X '' Ioo a b ∈ 𝓝 (X t) := ho.mem_nhds ⟨t, ht, rfl⟩
  -- The inverse is monotone (or antitone) with a neighbourhood as image, hence continuous.
  have hcont : ContinuousAt g (X t) := by
    rcases hc.strictMonoOn_of_injOn_Ioo hab hin with hm | hm
    · apply continuousAt_of_monotoneOn_of_image_mem_nhds (s := X '' Ioo a b) _ hmem
      · rw [himg, hgX t ht]; exact isOpen_Ioo.mem_nhds ht
      · intro y1 hy1 y2 hy2 hle
        by_contra h; push Not at h
        have := hm (hgmaps y2 hy2) (hgmaps y1 hy1) h
        rw [hXg y1 hy1, hXg y2 hy2] at this; linarith
    · have : ContinuousAt (fun y => -g y) (X t) := by
        apply continuousAt_of_monotoneOn_of_image_mem_nhds (s := X '' Ioo a b) _ hmem
        · have : (fun y => -g y) '' (X '' Ioo a b) = Neg.neg '' Ioo a b := by
            calc _ = Neg.neg '' (g '' (X '' Ioo a b)) := (image_image Neg.neg g _).symm
              _ = _ := by rw [himg]
          rw [this, hgX t ht, image_neg_Ioo]
          exact isOpen_Ioo.mem_nhds ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩
        · intro y1 hy1 y2 hy2 hle
          simp only [neg_le_neg_iff]
          by_contra h; push Not at h
          have := hm (hgmaps y1 hy1) (hgmaps y2 hy2) h
          rw [hXg y1 hy1, hXg y2 hy2] at this; linarith
      simpa using this.neg
  have hD : HasDerivAt X (deriv X t) (g (X t)) := by rw [hgX t ht]; exact (hd t ht).hasDerivAt
  exact HasDerivAt.of_local_left_inverse hcont hD (hn t ht)
    (by filter_upwards [hmem] with y hy using hXg y hy)

/-- **Slope of the global graph parameterized by a regular coordinate.**
Let $Y$ be differentiable on $(a,b)$ and let $X'$ exist and be nonzero throughout $(a,b)$. On
$X((a,b))$ define $G(s)=Y(X^{-1}(s))$ using the inverse on $(a,b)$. The graph function is
differentiable at every $X(t)$ for $a<t<b$, with derivative $Y'(t)/X'(t)$. The $C^1$ setting of
the source is a special case.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.5, Exercise 8.5.6, p. 58, for $C^1$ coordinates. The slope formula is derived here from the
global graph description. -/
theorem hasDerivAt_graph_at_coordinate
    (hY : DifferentiableOn ℝ Y (Ioo a b)) (hn : ∀ t ∈ Ioo a b, deriv X t ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo a b) : HasDerivAt (Y ∘ invFunOn X (Ioo a b)) (deriv Y t / deriv X t) (X t) := by
  obtain ⟨hin, -, -, hd⟩ := inverse_coordinate_on_interval hn
  have h := (hY t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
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
  obtain ⟨hin, ho, hI, hd⟩ := inverse_coordinate_on_interval hn
  have hu : MapsTo u I (Ioo a b) := by
    rintro _ ⟨t,ht,rfl⟩; simpa only [u, hin.leftInvOn_invFunOn ht] using ht
  have huc : ContinuousOn u I := by
    rintro _ ⟨t,ht,rfl⟩; exact (hd t ht).continuousAt.continuousWithinAt
  have hG (s) (hs : s ∈ I) : HasDerivAt (Y ∘ u) (deriv Y (u s) / deriv X (u s)) s := by
    obtain ⟨t,ht,rfl⟩ := hs
    simpa only [u, hin.leftInvOn_invFunOn ht] using
      hasDerivAt_graph_at_coordinate (hY.differentiableOn one_ne_zero) hn ht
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
