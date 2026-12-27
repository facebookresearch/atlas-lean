/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Module

/-!
# Rigidity of a singleton horizontal section

If a convex set crosses a height where its section consists of a single point, it lies on
one affine line. If a higher section contains distinct points, the singleton height is instead
a supporting level. For normed spaces, intermediate section diameters obey a quantitative bound.
-/

public section

open Set Metric

namespace SingletonConvexSections

variable {E : Type*}

private abbrev fiber (K : Set (E × ℝ)) (t : ℝ) := {x : E | (x, t) ∈ K}

section Algebra

variable [AddCommGroup E] [Module ℝ E] {K : Set (E × ℝ)}

private theorem interpolate (hc : Convex ℝ K) {x y : E} {l u h : ℝ} (hx : (x, l) ∈ K)
    (hy : (y, u) ∈ K) (hl : l < h) (hu : h < u) :
    ((1 - (h - l) / (u - l)) • x + ((h - l) / (u - l)) • y, h) ∈ K := by
  let a := (h - l) / (u - l)
  have hd := sub_pos.mpr (hl.trans hu)
  have ha : 0 < a := div_pos (sub_pos.mpr hl) hd
  have hb : a < 1 := (div_lt_one hd).mpr (by linarith)
  have H := hc hx hy (sub_nonneg.mpr hb.le) ha.le (sub_add_cancel 1 a)
  change ((1 - a) • x + a • y, (1 - a) * l + a * u) ∈ K at H
  have hh : (1 - a) * l + a * u = h := by dsimp [a]; field_simp; ring
  rwa [hh] at H

private noncomputable abbrev slope (c x : E) (h t : ℝ) := (t - h)⁻¹ • (x - c)

private theorem chord (hc : Convex ℝ K) {c x y : E} {l h u : ℝ}
    (hs : ∀ x, (x, h) ∈ K → x = c) (hx : (x, l) ∈ K) (hy : (y, u) ∈ K)
    (hl : l < h) (hu : h < u) : slope c x h l = slope c y h u := by
  let a := (h - l) / (u - l)
  have he : (1 - a) • x + a • y = c := hs _ (interpolate hc hx hy hl hu)
  have hx' : x - c = (-a) • (y - x) := by rw [← he]; module
  have hy' : y - c = (1 - a) • (y - x) := by rw [← he]; module
  unfold slope; rw [hx', hy', smul_smul, smul_smul]
  congr 1; dsimp [a]; field_simp [sub_ne_zero.mpr hl.ne, sub_ne_zero.mpr hu.ne',
    sub_ne_zero.mpr (hl.trans hu).ne']; ring

/-- **A convex set crossing a singleton section lies on a unique transverse line.**
Let $K\subseteq E\times\mathbb R$ be convex in a real vector space. Suppose its section at
height $h$ consists only of $c$, and $K$ has a point below and a point above $h$. There is a
unique $v\in E$ such that $K$ is exactly the graph $x=c+(t-h)v$ over the set of heights $t$
attained by $K$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.18, p. 19, poses a one-sidedness problem in the plane. The affine-line classification for
an arbitrary real vector space, including uniqueness of its slope, is derived here. -/
theorem existsUnique_affine_graph (hc : Convex ℝ K) {h : ℝ} {c : E}
    (hs : {x : E | (x, h) ∈ K} = {c}) {x y : E} {l u : ℝ}
    (hx : (x, l) ∈ K) (hy : (y, u) ∈ K) (hl : l < h) (hu : h < u) :
    ∃! v : E, K = {p | p.2 ∈ Prod.snd '' K ∧ p.1 = c + (p.2 - h) • v} := by
  have H (z) (hz : (z, h) ∈ K) : z = c := by
    change z ∈ ({c} : Set E); rw [← hs]; exact hz
  let v := slope c y h u
  have hbase : slope c x h l = v := chord hc H hx hy hl hu
  have form {z : E} {t : ℝ} (hz : (z, t) ∈ K) : z = c + (t - h) • v := by
    rcases lt_trichotomy t h with ht | rfl | ht
    · have he := chord hc H hz hy ht hu
      change slope c z h t = v at he
      rw [← he, slope, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr ht.ne), one_smul]; abel
    · simpa using H z hz
    · have he := (chord hc H hx hz hl ht).symm.trans hbase
      rw [← he, slope, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr ht.ne'), one_smul]; abel
  refine ⟨v, ?_, fun w hw => ?_⟩
  · ext ⟨z, t⟩; constructor
    · exact fun hz => ⟨⟨(z, t), hz, rfl⟩, form hz⟩
    · rintro ⟨⟨⟨z', t'⟩, hz', rfl⟩, he⟩
      change z = c + (t'-h) • v at he
      rwa [he.trans (form hz').symm]
  · have H' : y = c + (u - h) • w := ((hw ▸ hy) : (y, u) ∈ {p | p.2 ∈ Prod.snd '' K ∧
      p.1 = c + (p.2 - h) • w}).2
    apply smul_right_injective E (sub_ne_zero.mpr hu.ne')
    exact add_left_cancel (H'.symm.trans (form hy))

/-- **A wider upper section makes the singleton level a supporting level.**
Let $K\subseteq E\times\mathbb R$ be convex, with section $\{c\}$ at height $h$. If there are
two distinct horizontal positions at some height $u>h$, then every point of $K$ has height at
least $h$, and every point other than $(c,h)$ has height strictly greater than $h$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.1, Exercise 8.1.18, p. 19, with $c=h=0$ and the points $(0,1),(1,1)$ in the plane. The
arbitrary real vector space, levels, and strict conclusion off the singleton are derived here. -/
theorem supporting_level (hc : Convex ℝ K) {h u : ℝ} {c x y : E}
    (hs : {z : E | (z, h) ∈ K} = {c}) (hu : h < u)
    (hx : (x, u) ∈ K) (hy : (y, u) ∈ K) (hne : x ≠ y) :
    ∀ p ∈ K, h ≤ p.2 ∧ (p ≠ (c, h) → h < p.2) := by
  rintro ⟨z, t⟩ hz
  have ht : h ≤ t := by
    by_contra! hlow
    obtain ⟨v, he, -⟩ := existsUnique_affine_graph hc hs hz hx hlow hu
    exact hne (((he ▸ hx) : (x, u) ∈ {p | p.2 ∈ Prod.snd '' K ∧ p.1 = c + (p.2 - h) • v}).2.trans
      ((he ▸ hy) : (y, u) ∈ {p | p.2 ∈ Prod.snd '' K ∧ p.1 = c + (p.2 - h) • v}).2.symm)
  refine ⟨ht, fun hn => ht.lt_of_ne ?_⟩
  rintro rfl
  have he : z = c := by
    change z ∈ ({c} : Set E); rw [← hs]; exact hz
  exact hn (congrArg (fun a : E => (a, h)) he)

end Algebra

/-- **An intermediate section bounds the width of every higher section.**
In a convex subset $K$ of $E\times\mathbb R$ for a real normed space $E$, let $K_t$ be its
horizontal section at height $t$. If $l<h<u$, $K_l$ is nonempty, and $K_h$ is bounded, then
$K_u$ is bounded and $\frac{h-l}{u-l}\operatorname{diam} K_u\le\operatorname{diam} K_h$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.18, p. 19, poses the singleton-section problem. This quantitative bound in real normed
spaces is derived here. -/
theorem diameter_comparison [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set (E × ℝ)}
    (hc : Convex ℝ K) {l h u : ℝ} {x : E} (hx : (x, l) ∈ K) (hl : l < h) (hu : h < u)
    (hb : Bornology.IsBounded {z : E | (z, h) ∈ K}) :
    Bornology.IsBounded {z : E | (z, u) ∈ K} ∧
      (h - l) / (u - l) * diam {z : E | (z, u) ∈ K} ≤ diam {z : E | (z, h) ∈ K} := by
  let a := (h - l) / (u - l)
  have ha : 0 < a := div_pos (sub_pos.mpr hl) (sub_pos.mpr (hl.trans hu))
  have bound (y) (hy : y ∈ fiber K u) (z) (hz : z ∈ fiber K u) :
      dist y z ≤ diam (fiber K h) / a := by
    have H := dist_le_diam_of_mem hb (interpolate hc hx hy hl hu) (interpolate hc hx hz hl hu)
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg ha.le] at H
    exact (le_div_iff₀ ha).mpr (by simpa [mul_comm] using H)
  refine ⟨isBounded_iff.mpr ⟨_, fun _ hy _ hz => bound _ hy _ hz⟩, ?_⟩
  change a * diam (fiber K u) ≤ diam (fiber K h)
  rw [mul_comm, ← le_div_iff₀ ha]
  exact diam_le_of_forall_dist_le (div_nonneg diam_nonneg ha.le) bound

end SingletonConvexSections
