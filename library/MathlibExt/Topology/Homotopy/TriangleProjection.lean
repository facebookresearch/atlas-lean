/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.Semicontinuity.Basic
public import MathlibExt.Topology.Homotopy.SerreFibration
import Mathlib.Tactic.FinCases

/-!
# The projection of a triangle onto an edge

A point with barycentric weights $(u,v,w)$ projects to $v+cw$, where the base edge has
endpoints 0 and 1 and the third vertex projects to $c$. The vertical coordinate $w$ runs
in an interval of varying height. A lift clamps its initial vertical coordinate against
the new height rather than dividing by the height of the initial fiber.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.3,
  Exercise 9, p. 419. Page numbers here are those of that edition.
-/

public noncomputable section
open Set Topology Filter Function Convexity Bundle
open scoped unitInterval
namespace Topology

/-- **An interval family of varying height.** Over a base point $b$ take the closed
interval $[0,h(b)]$ with $h(b)\in[0,1]$. The total space is the subspace of the product
consisting of those pairs, whether or not $h$ is continuous.

Source: This interval-family model is defined here for the projection problem posed as
Exercise 9 in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.3, p. 419. -/
abbrev IntervalFamily {B : Type*} (h : B → I) := {z : B × I // z.2 ≤ h z.1}

namespace IntervalFamily
variable {B : Type*} [TopologicalSpace B] (h : B → I)

/-- **Projection of a variable-height interval family.** Send $(b,y)$ to $b$.

Source: This projection is defined here for the problem posed as Exercise 9 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.3, p. 419. -/
@[expose] def proj : C(IntervalFamily h, B) :=
  ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩

/-- **Lifting a family through a continuous interval height.** Given a homotopy $H$ in
the base and an initial lift $g$, there is a continuous lift with initial value $g$. Its
vertical coordinate at $(t,x)$ is the minimum of the initial vertical coordinate and
$h(H(t,x))$. In particular a return to the initial base point restores the initial value.
The parameter space is arbitrary.

Source: This regular family lift is derived here for the fibration example posed as
Exercise 9 in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.3, p. 419. -/
theorem exists_lift {X : Type*} [TopologicalSpace X] (hc : Continuous h)
    (g : C(X, IntervalFamily h))
    (H : C(I × X, B)) (hg : ∀ x, proj h (g x) = H (0, x)) :
    ∃ L : C(I × X, IntervalFamily h), (∀ x, L (0, x) = g x) ∧
      (∀ z, proj h (L z) = H z) ∧ (∀ z, (L z).val.2 = min (g z.2).val.2 (h (H z))) ∧
      (∀ z, H z = H (0, z.2) → L z = g z.2) := by
  let L : C(I × X, IntervalFamily h) :=
    ⟨fun z ↦ ⟨(H z, min (g z.2).val.2 (h (H z))), min_le_right ..⟩,
    (H.continuous.prodMk (((continuous_subtype_val.comp (g.continuous.comp continuous_snd)).snd).min
      (hc.comp H.continuous))).subtype_mk _⟩
  have back (z : I × X) (hz : H z = H (0, z.2)) : L z = g z.2 := by
    have eq := hz.trans (hg z.2).symm
    apply Subtype.ext; exact Prod.ext eq (min_eq_left (eq.symm ▸ (g z.2).property))
  exact ⟨L, fun x ↦ back (0, x) rfl, fun _ ↦ rfl, fun _ ↦ rfl, back⟩

private def clip (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r
private theorem clip_val (s : I) : clip s.val = s := Set.projIcc_val zero_le_one s

-- Lifting in both directions from b supplies a section through the top of its fiber.
-- Clipped unit-speed paths avoid dividing by b or 1-b at the endpoints.
private theorem section_top {h : I → I} (hp : (proj h).IsSerreFibration) (b : I) :
    ∃ s : C(I, IntervalFamily h), (∀ t, proj h (s t) = t) ∧ (s b).val.2 = h b := by
  let top : IntervalFamily h := ⟨(b, h b), le_rfl⟩
  let minus : C(I, I) := ⟨fun t ↦ clip (b.val - t.val),
    continuous_projIcc.comp (continuous_const.sub continuous_subtype_val)⟩
  let plus : C(I, I) := ⟨fun t ↦ clip (b.val + t.val),
    continuous_projIcc.comp (continuous_const.add continuous_subtype_val)⟩
  obtain ⟨l, hl, pl⟩ := hp.exists_path_lift minus top (by
    change clip (b.val - 0) = b; rw [sub_zero, clip_val])
  obtain ⟨r, hr, pr⟩ := hp.exists_path_lift plus top (by
    change clip (b.val + 0) = b; rw [add_zero, clip_val])
  let s (t : I) := if t ≤ b then l (clip (b.val - t.val)) else r (clip (t.val - b.val))
  have cz : clip 0 = 0 := clip_val 0
  have cs : Continuous s := Continuous.if_le (l.continuous.comp minus.continuous)
    (r.continuous.comp (continuous_projIcc.comp (continuous_subtype_val.sub continuous_const)))
    continuous_id continuous_const (by intro x e; change x = b at e; subst x; simp [cz, hl, hr])
  refine ⟨⟨s, cs⟩, ?_, ?_⟩
  · intro t; dsimp [s]; split_ifs with ht
    · rw [pl]; change clip (b.val - (clip (b.val - t.val)).val) = t
      have m : b.val - t.val ∈ I := ⟨sub_nonneg.mpr ht, by linarith [t.2.1, b.2.2]⟩
      rw [show clip _ = ⟨_, m⟩ from clip_val ⟨_, m⟩]; change clip (b.val - (b.val - t.val)) = t
      rw [sub_sub_cancel, clip_val]
    · rw [pr]; change clip (b.val + (clip (t.val - b.val)).val) = t
      have m : t.val - b.val ∈ I := ⟨sub_nonneg.mpr (le_of_not_ge ht), by linarith [t.2.2, b.2.1]⟩
      rw [show clip _ = ⟨_, m⟩ from clip_val ⟨_, m⟩]; change clip (b.val + (t.val - b.val)) = t
      rw [show b.val + (t.val - b.val) = t.val by ring, clip_val]
  · change (s b).val.2 = _; simp [s, cz, hl, top]

/-- **A closed interval family is a Serre fibration exactly for continuous height.**
Let $h:[0,1]\to[0,1]$ and suppose $\{(b,y):0\le y\le h(b)\}$ is closed in the unit square.
The projection $(b,y)\mapsto b$ has disk homotopy lifting if and only if $h$ is continuous.

Source: The variable-height criterion is derived here in connection with the triangle
problem posed as Exercise 9 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.3, p. 419. -/
theorem isSerreFibration_iff {h : I → I} (hclosed : IsClosed {z : I × I | z.2 ≤ h z.1}) :
    (proj h).IsSerreFibration ↔ Continuous h := by
  constructor
  · intro hp; apply continuous_iff_lower_upperSemicontinuous.mpr
    refine ⟨?_, upperSemicontinuous_iff_IsClosed_hypograph.mpr hclosed⟩
    intro b y hy; obtain ⟨s, hs, ht⟩ := section_top hp b
    have cm := (continuous_subtype_val.comp s.continuous).snd
    have ev : ∀ᶠ t in 𝓝 b, y < (s t).val.2 := cm.continuousAt (isOpen_Ioi.mem_nhds (ht ▸ hy))
    filter_upwards [ev] with t hyt
    have v := (s t).property; change _ ≤ h (proj h (s t)) at v
    rw [hs t] at v; exact hyt.trans_le v
  · intro hc n g H hg; obtain ⟨L, hL, pL, _⟩ := exists_lift h hc g H (fun x ↦ (hg x).symm)
    exact ⟨L, hL, pL⟩

-- A chart carrying one singleton fiber has singleton fibers throughout its base set.
private theorem fiber_unique (b : B) (hz : h b = 0) : Subsingleton (proj h ⁻¹' {b}) := by
  constructor; intro z w; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · exact (show z.val.val.1 = b from z.2).trans (show w.val.val.1 = b from w.2).symm
  · have end0 (q : proj h ⁻¹' {b}) : q.val.val.2 = 0 := by
      apply le_antisymm _ bot_le; have eq : q.val.val.1 = b := q.2
      have bound := q.val.2; rwa [eq, hz] at bound
    exact (end0 z).trans (end0 w).symm

/-- **A product chart around a collapsed interval fiber forces nearby fibers to collapse.**
For a family of subintervals $[0,h(b)]$, if a local product chart contains a point of
height zero, the height is zero throughout its base set. This does not assume that the
height is continuous or prescribe the chart's model fiber.

Source: This obstruction to local triviality is derived here for the triangle projection
posed as Exercise 9 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.3, p. 419. -/
theorem height_zero_on_chart {F : Type*} [TopologicalSpace F] (e : Trivialization F (proj h))
    {b : B} (hb : b ∈ e.baseSet) (hz : h b = 0) : ∀ t ∈ e.baseSet, h t = 0 := by
  have := fiber_unique h b hz
  have : Subsingleton F := (e.preimageSingletonHomeomorph hb).toEquiv.subsingleton_congr.mp ‹_›
  intro t ht; have : Subsingleton (proj h ⁻¹' {t}) :=
    (e.preimageSingletonHomeomorph ht).toEquiv.subsingleton_congr.mpr ‹_›
  let a : proj h ⁻¹' {t} := ⟨⟨(t, h t), le_rfl⟩, rfl⟩
  let z : proj h ⁻¹' {t} := ⟨⟨(t, 0), bot_le⟩, rfl⟩
  exact congrArg (fun p : proj h ⁻¹' {t} ↦ p.val.val.2) (Subsingleton.elim a z)

end IntervalFamily

namespace TriangleProjection

private abbrev Triangle := StdSimplex ℝ (Fin 3)
private theorem sum3 (p : Triangle) : p.weights 0 + p.weights 1 + p.weights 2 = 1 := by
  simpa only [Fin.sum_univ_three] using p.total_of_fintype

/-- **Affine projection from the standard triangle to its bottom edge.** In barycentric
coordinates $(u,v,w)$ the projection has edge coordinate $v+cw$, where $0\le c\le1$ is
the chosen image of the third vertex.

Source: The fibration problem for a linear triangle projection is posed as Exercise 9 in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §4.3, p. 419. The parameterized barycentric formula is specified here. -/
@[expose] def project (c : I) : C(StdSimplex ℝ (Fin 3), I) where
  toFun p := ⟨p.weights 1 + c.val * p.weights 2,
    add_nonneg (p.weights_nonneg _) (mul_nonneg c.2.1 (p.weights_nonneg _)),
    by have e := sum3 p; have := p.weights_nonneg 0
       nlinarith [mul_le_mul_of_nonneg_right c.2.2 (p.weights_nonneg 2)]⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- **The triangle projection is the affine map prescribed at the three vertices.** In
real edge coordinates the three vertex values are $0,1,c$, in that order. Every affine
functional with those vertex values coincides with the projection.

Source: This characterization specifies the affine map in the problem posed as Exercise 9
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.3, p. 419. -/
theorem affine_eq_project (c : I)
    (f : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin 3)) ℝ) (hf₀ : f (.single 0) = 0)
    (hf₁ : f (.single 1) = 1) (hf₂ : f (.single 2) = c.val) (p : StdSimplex ℝ (Fin 3)) :
    f p = (project c p).val := by
  obtain ⟨a, rfl⟩ := StdSimplex.affineMapMk_surjective f
  simp only [StdSimplex.affineMapMk_single] at hf₀ hf₁ hf₂
  rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype, Fin.sum_univ_three, hf₀, hf₁, hf₂]
  change _ = p.weights 1 + c.val * p.weights 2; simp [smul_eq_mul, mul_comm]

-- A zero coefficient puts no constraint on the third coordinate other than w ≤ 1.
private def cap (a t : ℝ) := if a = 0 then 1 else t / a
private theorem cap_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : 0 ≤ cap a t := by
  unfold cap; split_ifs <;> positivity
private theorem le_cap {a t w : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hw : w ≤ 1) :
    w ≤ cap a t ↔ a * w ≤ t := by
  unfold cap; split_ifs with eq
  · simp [eq, hw, ht]
  · rw [le_div_iff₀ (lt_of_le_of_ne ha (Ne.symm eq)), mul_comm]

/-- **Height of a triangle fiber.** For an edge coordinate $t$, the height is the greatest
$w\in[0,1]$ satisfying $cw\le t$ and $(1-c)w\le1-t$, namely $\min(1,t/c,(1-t)/(1-c))$
where a ratio with zero denominator is read as $1$. It is continuous in $t$, including
when the third vertex projects to either endpoint of the base edge.

Source: The height formula is derived here for the triangle problem posed as Exercise 9
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.3, p. 419. -/
def height (c : I) : C(I, I) where
  toFun t := ⟨min 1 (min (cap c t) (cap (1 - c) (1 - t))),
    le_min zero_le_one (le_min (cap_nonneg c.2.1 t.2.1)
      (cap_nonneg (sub_nonneg.mpr c.2.2) (sub_nonneg.mpr t.2.2))), min_le_left ..⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have con (a : ℝ) : Continuous (cap a) := by
      change Continuous (fun t : ℝ ↦ if a = 0 then 1 else t / a)
      by_cases ha : a = 0
      · simp only [ite_eq_left ha]; exact continuous_const
      · simp only [ite_eq_right ha]; exact continuous_id.div_const a
    exact continuous_const.min (((con _).comp continuous_subtype_val).min
      ((con _).comp (continuous_const.sub continuous_subtype_val)))

/-- **Which vertical coordinates occur over a given point of the edge?** A proposed weight
$w\in[0,1]$ occurs over $t$ exactly when $cw\le t$ and $(1-c)w\le 1-t$, including when
$c$ is an endpoint.

Source: This fiber-coordinate test is derived here for the problem posed as Exercise 9 in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §4.3, p. 419. -/
theorem le_height_iff (c t w : I) : w ≤ height c t ↔
    c.val * w.val ≤ t.val ∧ (1 - c.val) * w.val ≤ 1 - t.val := by
  change w.val ≤ min 1 _ ↔ _; rw [le_min_iff, and_iff_right w.2.2, le_min_iff,
    le_cap c.2.1 t.2.1 w.2.2, le_cap (sub_nonneg.mpr c.2.2) (sub_nonneg.mpr t.2.2) w.2.2]

private def bary (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (sum : u + v + w = 1) : Triangle where
  weights := Finsupp.equivFunOnFinite.symm ![u, v, w]
  nonneg i := by fin_cases i <;> first | exact hu | exact hv | exact hw
  total := by simp [Finsupp.sum_fintype, Fin.sum_univ_three, sum]

private def fromRoof (c : I) (p : IntervalFamily (height c)) : Triangle :=
  let t := p.val.1.val
  let w := p.val.2.val
  let b := (le_height_iff ..).mp p.2
  bary (1 - t - (1 - c.val) * w) (t - c.val * w) w
    (by linarith [b.2]) (by linarith [b.1]) p.val.2.2.1 (by ring)

private def toRoof (c : I) (p : Triangle) : IntervalFamily (height c) :=
  ⟨(project c p, ⟨p.weights 2, p.weights_nonneg _, p.weights_apply_le_one _⟩),
    (le_height_iff ..).mpr (by
      change _ ≤ p.weights 1 + c.val * p.weights 2 ∧ _ ≤ 1 - (p.weights 1 + c.val * p.weights 2)
      constructor <;> nlinarith [p.weights_nonneg 0, p.weights_nonneg 1, sum3 p])⟩

/-- **The triangle as an interval family over its projected edge.** For each choice $c$
of the third vertex's image, the standard two-simplex is homeomorphic over the base to
the family of closed intervals of the specified height. The two coordinates of the map
are the projected edge coordinate and the third barycentric weight.

Source: This homeomorphism is derived here for the projection problem posed as Exercise 9
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.3, p. 419. -/
def model (c : I) : StdSimplex ℝ (Fin 3) ≃ₜ IntervalFamily (height c) := by
  let e : Triangle ≃ IntervalFamily (height c) :=
    { toFun := toRoof c
      invFun := fromRoof c
      left_inv := by
        intro p; apply StdSimplex.ext; ext i
        fin_cases i <;> simp [fromRoof, toRoof, bary, project]; linarith [sum3 p]
      right_inv := by
        rintro ⟨⟨t, w⟩, hp⟩; apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext; simp [toRoof, fromRoof, bary, project]
        · rfl }
  have con : Continuous e := by
    change Continuous (toRoof c); apply Continuous.subtype_mk
    apply Continuous.prodMk (project c).continuous
    apply Continuous.subtype_mk; exact StdSimplex.continuous_weights_apply ℝ 2
  exact (isHomeomorph_iff_continuous_bijective.mpr ⟨con, e.bijective⟩).homeomorph e

theorem model_apply (c : I) (p : StdSimplex ℝ (Fin 3)) :
    (model c p).val.1 = project c p ∧ ((model c p).val.2 : ℝ) = p.weights 2 := by
  exact ⟨rfl, rfl⟩

/-- **Every affine triangle-to-edge projection has regular homotopy lifting.** Fix the
endpoints of the base edge and send the third vertex to any chosen $c\in[0,1]$. For an
arbitrary parameter space, every homotopy starting at the projection of an initial family
lifts. Its third weight is the smaller of the initial third weight and the new fiber height.
Whenever a base point returns to its starting position the lift has its initial value.

Source: The fibration assertion is posed as Exercise 9 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.3, p. 419. The return-to-start property and uniform treatment of $c$ are given here. -/
theorem exists_regularLift (c : I) {X : Type*} [TopologicalSpace X]
    (g : C(X, StdSimplex ℝ (Fin 3))) (H : C(I × X, I)) (hg : ∀ x, project c (g x) = H (0, x)) :
    ∃ L : C(I × X, StdSimplex ℝ (Fin 3)), (∀ x, L (0, x) = g x) ∧
      (∀ z, project c (L z) = H z) ∧ (∀ z, H z = H (0, z.2) → L z = g z.2) ∧
      (∀ z, (L z).weights 2 = min ((g z.2).weights 2) (height c (H z)).val) := by
  let e := model c
  obtain ⟨K, hK, pK, hvert, back⟩ := IntervalFamily.exists_lift (height c) (height c).continuous
    ((ContinuousMap.ofClass e).comp g) H (fun x ↦ (model_apply c (g x)).1.trans (hg x))
  refine ⟨(ContinuousMap.ofClass e.symm).comp K, fun x ↦ ?_, fun z ↦ ?_, fun z hz ↦ ?_, fun z ↦ ?_⟩
  · change e.symm (K (0, x)) = _; rw [hK]; exact e.symm_apply_apply _
  · change project c (e.symm (K z)) = _
    rw [← (model_apply c _).1]; change (e (e.symm (K z))).val.1 = _
    rw [e.apply_symm_apply]; exact pK z
  · change e.symm (K z) = _; rw [back z hz]; exact e.symm_apply_apply _
  · change (e.symm (K z)).weights 2 = _
    rw [← (model_apply c _).2]; change ((e (e.symm (K z))).val.2 : ℝ) = _
    rw [e.apply_symm_apply, hvert]
    change min ((model c (g z.2)).val.2 : ℝ) _ = _
    rw [(model_apply c _).2]

/-- **The bottom edge of the triangle as a path.** A time $t$ parametrizes the point
with barycentric weights $(1-t,t,0)$ on the edge opposite the third vertex.

Source: The edge parametrization is given here for the projection posed
as Exercise 9 in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.3, p. 419. -/
def edge : C(I, StdSimplex ℝ (Fin 3)) :=
  ⟨fun t ↦ StdSimplex.duple 0 1 (unitInterval.nonneg (unitInterval.symm t))
    (unitInterval.nonneg t) (by simp), StdSimplex.continuous_duple ..⟩

theorem edge_weights (t : I) : (edge t).weights 0 = 1 - t.val ∧
    (edge t).weights 1 = t.val ∧ (edge t).weights 2 = 0 := by
  simp [edge, StdSimplex.duple, unitInterval.coe_symm_eq]

/-- **The projected base edge is fixed pointwise.** Projecting the point with barycentric
weights $(1-t,t,0)$ back to its edge coordinate gives $t$ for every choice $c$ of the third
vertex's image.

Source: This formula is derived here for the projection posed as Exercise 9 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.3, p. 419. -/
@[simp] theorem project_edge (c t : I) : project c (edge t) = t := by
  apply Subtype.ext; change (edge t).weights 1 + c.val * (edge t).weights 2 = t.val
  rw [(edge_weights t).2.1, (edge_weights t).2.2]; ring

private theorem exists_collapsed (c : I) : ∃ b, height c b = 0 := by
  by_cases hz : c = 0
  · subst c; refine ⟨1, Subtype.ext ?_⟩
    have h := ((le_height_iff 0 1 _).mp le_rfl).2
    change ((height 0 1 : I) : ℝ) = 0
    change (1 - (0 : ℝ)) * _ ≤ 1 - (1 : ℝ) at h; norm_num at h
    exact le_antisymm h (height 0 1).2.1
  · refine ⟨0, Subtype.ext ?_⟩
    have h := ((le_height_iff c 0 _).mp le_rfl).1
    have pos : 0 < c.val := lt_of_le_of_ne c.2.1 (Ne.symm (unitInterval.coe_ne_zero.mpr hz))
    change _ ≤ (0 : ℝ) at h; exact le_antisymm (nonpos_of_mul_nonpos_right h pos) (height c 0).2.1

-- On the segment in the triangle from the base point b to the third vertex, the third
-- barycentric weight is precisely the time parameter, so its height is already positive at t>0.
private theorem along (b c t : I) : t ≤ height c (Icc.convexComb b c t) := by
  rw [le_height_iff]; simp only [Icc.coe_convexComb]; constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) b.2.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr b.2.2)]

/-- **At a collapsed triangle fiber there is no local bundle chart.** If the affine
triangle-to-edge projection has a singleton fiber over $b$, equivalently its height there
is zero, no product chart around $b$ exists with any model fiber, even a singleton.

Source: Failure of the bundle property is posed as part of Exercise 9 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.3, p. 419. The obstruction at every height-zero point is derived here. -/
theorem not_mem_baseSet {c b : I} (hb : height c b = 0) {F : Type*} [TopologicalSpace F]
    (chart : Trivialization F (project c)) : b ∉ chart.baseSet := by
  intro hm
  let e := model c
  have eq : project c ∘ e.symm = IntervalFamily.proj (height c) := by
    funext z; rw [Function.comp_apply, ← (model_apply c _).1]
    change (e (e.symm z)).val.1 = _; rw [e.apply_symm_apply]; rfl
  have obtainChart : ∃ q : Trivialization F (IntervalFamily.proj (height c)), b ∈ q.baseSet := by
    rw [← eq]; exact ⟨chart.compHomeomorph e.symm, hm⟩
  obtain ⟨q, hq⟩ := obtainChart
  have openU : (Icc.convexComb b c) ⁻¹' q.baseSet ∈ 𝓝 0 :=
    (Icc.continuous_convexComb b c).continuousAt.preimage_mem_nhds
      (q.open_baseSet.mem_nhds (by simpa using hq))
  have cl : (0 : I) ∈ closure (Ioi (0 : I)) := by
    rw [closure_Ioi' ⟨1, zero_lt_one⟩]; exact le_rfl
  obtain ⟨t, htU, hpos⟩ := mem_closure_iff_nhds.mp cl _ openU
  have z := IntervalFamily.height_zero_on_chart (height c) q hq hb _ htU
  exact (not_le_of_gt hpos) (z ▸ along b c t)

universe u

/-- **The triangle projected onto an edge is a fibration but not a fiber bundle.** For
any placement of the third vertex on the base edge, the projection of the standard two-simplex
has homotopy lifting for every parameter space. For any proposed model fiber there is a point
of the edge over which no local trivialization with that model exists.

Source: Posed as Exercise 9 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.3, p. 419, with the all-space fibration convention of §4.2, p. 375. -/
theorem fibration_not_bundle (c : I) (F : Type*) [TopologicalSpace F] :
    (∀ (X : Type u) [TopologicalSpace X] (g : C(X, StdSimplex ℝ (Fin 3))) (H : C(I × X, I)),
      (∀ x, project c (g x) = H (0, x)) → ∃ L : C(I × X, StdSimplex ℝ (Fin 3)),
        (∀ x, L (0, x) = g x) ∧ ∀ z, project c (L z) = H z) ∧
    ∃ b : I, ∀ e : Trivialization F (project c), b ∉ e.baseSet := by
  refine ⟨fun X _ g H hg ↦ ?_, ?_⟩
  · obtain ⟨L, hL, pL, _⟩ := exists_regularLift c g H hg
    exact ⟨L, hL, pL⟩
  · obtain ⟨b, hb⟩ := exists_collapsed c; exact ⟨b, fun e ↦ not_mem_baseSet hb e⟩

end TriangleProjection
end Topology
