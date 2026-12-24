/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Semicontinuity.Michael
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-! # Uniform approximation by continuous functions of an observation -/

public section

open Set Filter Metric
open scoped Topology

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]

private lemma interval_selection {Z : Type*} [TopologicalSpace Z] [NormalSpace Z]
    [ParacompactSpace Z] {a b : Z → ℝ} (ha : UpperSemicontinuous a) (hb : LowerSemicontinuous b)
    (hab : ∀ y, a y ≤ b y) : ∃ g : C(Z, ℝ), ∀ y, g y ∈ Icc (a y) (b y) := by
  let F (y : Z) := Icc (a y) (b y)
  have hc : LowerHemicontinuous F := by
    apply lowerHemicontinuous_iff.mpr; intro y; apply lowerHemicontinuousAt_iff.mpr
    rintro U hU ⟨t, ht, hmem⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t hmem
    have hleft : a y < t + ε := lt_add_of_le_of_pos ht.1 hε
    have hright : t - ε < b y := by linarith [ht.2]
    filter_upwards [ha y _ hleft, hb y _ hright] with y' h₁ h₂
    let v := min (max t (a y')) (b y')
    refine ⟨v, ⟨le_min (le_max_right ..) (hab _), min_le_right ..⟩, hball ?_⟩
    rw [mem_ball, Real.dist_eq, abs_lt]; dsimp only [v]
    constructor
    · apply lt_sub_iff_add_lt.mpr
      apply lt_min <;> linarith [le_max_left t (a y')]
    · apply sub_lt_iff_lt_add.mpr
      exact (min_le_left ..).trans_lt (max_lt (by linarith) (by linarith))
  obtain ⟨g, hg, hg'⟩ := hc.exists_continuous_selection (fun y => nonempty_Icc.mpr (hab y))
    (fun _ => convex_Icc ..) (fun _ => isClosed_Icc)
  exact ⟨⟨g, hg⟩, hg'⟩

/-- **Continuous selection of bounds along the fibers of a compact map.** Let $p:X\to Y$ be a
continuous surjection from a compact space to a Hausdorff space, and let $l,u:X\to\mathbb R$
be continuous. There is a continuous $g:Y\to\mathbb R$ satisfying $l(x)\le g(p(x))\le u(x)$
for every $x$ if and only if $l(x)\le u(x')$ whenever $p(x)=p(x')$.

Source: proved here. -/
theorem exists_between_comp_iff_fiber (p : C(X, Y)) (hp : Function.Surjective p)
    (l u : C(X, ℝ)) : (∃ g : C(Y, ℝ), ∀ x, l x ≤ g (p x) ∧ g (p x) ≤ u x) ↔
      ∀ x x', p x = p x' → l x ≤ u x' := by
  constructor
  · rintro ⟨g, hg⟩ x x' he; exact ((hg x).1.trans_eq (congrArg g he)).trans (hg x').2
  · intro h
    let : CompactSpace Y := ⟨by simpa [hp.range_eq] using isCompact_range p.continuous⟩
    let K (y : Y) : Set X := p ⁻¹' {y}
    have hK y : IsCompact (K y) := (isClosed_singleton.preimage p.continuous).isCompact
    have hn y : (K y).Nonempty := hp y
    choose A hA hmax using fun y => (hK y).exists_isMaxOn (hn y) l.continuous.continuousOn
    choose B hB hmin using fun y => (hK y).exists_isMinOn (hn y) u.continuous.continuousOn
    have ha : UpperSemicontinuous (fun y => l (A y)) := by
      apply upperSemicontinuous_iff_isClosed_preimage.mpr; intro c
      have he : (fun y => l (A y)) ⁻¹' Ici c = p '' (l ⁻¹' Ici c) := by
        ext y; constructor
        · intro hy; exact ⟨A y, hy, hA y⟩
        · rintro ⟨x, hx, rfl⟩; exact le_trans hx (hmax _ (show x ∈ K (p x) from rfl))
      rw [he]; exact p.continuous.isClosedMap _ (isClosed_Ici.preimage l.continuous)
    have hb : LowerSemicontinuous (fun y => u (B y)) := by
      apply lowerSemicontinuous_iff_isClosed_preimage.mpr; intro c
      have he : (fun y => u (B y)) ⁻¹' Iic c = p '' (u ⁻¹' Iic c) := by
        ext y; constructor
        · intro hy; exact ⟨B y, hy, hB y⟩
        · rintro ⟨x, hx, rfl⟩; exact (hmin _ (show x ∈ K (p x) from rfl)).trans hx
      rw [he]; exact p.continuous.isClosedMap _ (isClosed_Iic.preimage u.continuous)
    have hab (y : Y) := h (A y) (B y) ((show p (A y) = y from hA y).trans (hB y).symm)
    obtain ⟨g, hg⟩ := interval_selection ha hb hab
    exact ⟨g, fun x => ⟨(hmax _ (show x ∈ K (p x) from rfl)).trans (hg _).1,
      (hg _).2.trans (hmin _ (show x ∈ K (p x) from rfl))⟩⟩

/-- **Attained best uniform error for approximation through a compact map.** Let $p:X\to Y$ be
a continuous surjection from a nonempty compact space to a Hausdorff space. Let
$f:X\to\mathbb R$ be continuous. There are $a,b$ in the same fiber for which $M=|f(a)-f(b)|$
is maximal among all same-fiber differences. There is a continuous $g:Y\to\mathbb R$ with
$\|f-g\circ p\|_\infty=M/2$, and every continuous $h:Y\to\mathbb R$ has error at least $M/2$.

Source: proved here. -/
theorem exists_best_comp_half_fiber_oscillation [Nonempty X] (p : C(X, Y))
    (hp : Function.Surjective p) (f : C(X, ℝ)) :
    ∃ a b : X, p a = p b ∧ (∀ x y, p x = p y → |f x - f y| ≤ |f a - f b|) ∧
      ∃ g : C(Y, ℝ), ‖f - g.comp p‖ = |f a - f b| / 2 ∧
        ∀ h : C(Y, ℝ), |f a - f b| / 2 ≤ ‖f - h.comp p‖ := by
  classical
  let K := {z : X × X | p z.1 = p z.2}
  have hk : IsCompact K := (isClosed_eq (p.continuous.comp continuous_fst)
    (p.continuous.comp continuous_snd)).isCompact
  obtain ⟨a₀⟩ := ‹Nonempty X›
  obtain ⟨⟨a,b⟩, hab, hM⟩ := hk.exists_isMaxOn (f := fun z => |f z.1 - f z.2|)
    (show K.Nonempty from ⟨(a₀,a₀), rfl⟩) (by fun_prop)
  let e := |f a - f b| / 2
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hu (x y : X) (hxy : p x = p y) : |f x - f y| ≤ |f a - f b| := hM (show (x,y) ∈ K from hxy)
  have lower (h : C(Y, ℝ)) : e ≤ ‖f - h.comp p‖ := by
    have ha : |f a - h (p a)| ≤ ‖f - h.comp p‖ := (f - h.comp p).norm_coe_le_norm a
    have hb : |h (p a) - f b| ≤ ‖f - h.comp p‖ := by
      rw [show p a = p b from hab, abs_sub_comm]; exact (f - h.comp p).norm_coe_le_norm b
    dsimp [e]; linarith [abs_sub_le (f a) (h (p a)) (f b)]
  let l : C(X, ℝ) := f - ContinuousMap.const X e
  let u : C(X, ℝ) := f + ContinuousMap.const X e
  obtain ⟨g, hg⟩ := (exists_between_comp_iff_fiber p hp l u).mpr (fun x y hxy => by
    change f x - e ≤ f y + e; dsimp only [e]; linarith [le_abs_self (f x - f y), hu x y hxy])
  refine ⟨a, b, hab, hu, g, le_antisymm ((norm_le _ he).mpr fun x => ?_) (lower g), lower⟩
  change |f x - g (p x)| ≤ e
  obtain ⟨h₁, h₂⟩ := hg x
  change f x - e ≤ g (p x) at h₁; change g (p x) ≤ f x + e at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ContinuousMap
