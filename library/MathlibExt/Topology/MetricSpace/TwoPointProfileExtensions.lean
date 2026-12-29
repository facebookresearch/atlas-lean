/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

/-!
# Two-point extensions from distance profiles

When two new points have prescribed distances to every old point, only one distance is
missing. Triangles through the old points bound it on both sides. The resulting interval
is nonempty and bounded whenever the base is nonempty and both profiles are admissible, even
when the base space is unbounded. In a pseudometric extension the labels stay distinct, but one may
have distance zero to an old label or to the other new label.
-/

public section

open Set Filter Topology

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- **Admissible distance profile of a new point.**
A function $p:X\to\mathbb R$ satisfies the triangle inequalities for the distances from
one new point if $|p(x)-p(y)|\le d(x,y)\le p(x)+p(y)$ for all old points $x,y$.
In particular its values are nonnegative, by taking $x=y$.

Source: defined here. -/
@[expose] def IsExtensionProfile (p : X → ℝ) : Prop :=
  ∀ x y, |p x - p y| ≤ dist x y ∧ dist x y ≤ p x + p y

/-- **Attainable distances between two new labeled points.**
Prescribe functions $p,q:X\to\mathbb R$. Keep all distances of $X$ unchanged and add
two labels with distances $p(x)$ and $q(x)$ to each $x$. This set consists of the real
distances between those labels in all such pseudometric extensions. Distinct labels may
have distance zero.

Source: defined here. -/
@[expose] def twoPointExtensionDistances (p q : X → ℝ) : Set ℝ :=
  {r | ∃ m : PseudoMetricSpace (X ⊕ Bool),
    (∀ x y, m.dist (.inl x) (.inl y) = dist x y) ∧
    (∀ x, m.dist (.inl x) (.inr false) = p x ∧ m.dist (.inl x) (.inr true) = q x) ∧
    m.dist (.inr false) (.inr true) = r}

private lemma nonneg {p : X → ℝ} (hp : IsExtensionProfile p) (x : X) : 0 ≤ p x := by
  have H := (hp x x).2; rw [dist_self] at H; linarith

private lemma cross {p q : X → ℝ} (hp : IsExtensionProfile p) (hq : IsExtensionProfile q)
    (x y : X) : |p x - q x| ≤ p y + q y := by
  apply abs_sub_le_iff.mpr
  have A := (abs_sub_le_iff.mp (hp x y).1).1; have B := (abs_sub_le_iff.mp (hq x y).1).1
  exact ⟨by linarith only [A,(hq x y).2], by linarith only [B,(hp x y).2]⟩

private def joined {Y : Type*} [PseudoMetricSpace Y] (v : Y → X → ℝ) : X ⊕ Y → X ⊕ Y → ℝ
  | .inl x,.inl y => dist x y
  | .inr x,.inr y => dist x y
  | .inl x,.inr y | .inr y,.inl x => v y x

@[instance_reducible] private def amalgam {Y : Type*} [PseudoMetricSpace Y] (v : Y → X → ℝ)
    (hx : ∀ y, IsExtensionProfile (v y)) (hy : ∀ x, IsExtensionProfile (fun y ↦ v y x)) :
    PseudoMetricSpace (X ⊕ Y) where
  dist := joined v
  dist_self := by rintro (x | x) <;> exact dist_self x
  dist_comm := by rintro (x | x) (y | y) <;> first | rfl | exact dist_comm _ _
  dist_triangle := by
    rintro (x | x) (y | y) (z | z) <;> simp only [joined]
    · exact dist_triangle ..
    · linarith only [(abs_sub_le_iff.mp ((hx z) x y).1).1]
    · exact ((hx y) x z).2
    · linarith only [(abs_sub_le_iff.mp ((hy x) y z).1).2]
    · linarith only [(abs_sub_le_iff.mp ((hx x) y z).1).2]
    · exact ((hy y) x z).2
    · linarith only [(abs_sub_le_iff.mp ((hy z) x y).1).1]
    · exact dist_triangle ..

private lemma realize {p q : X → ℝ} (hp : IsExtensionProfile p) (hq : IsExtensionProfile q)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, |p x - q x| ≤ r ∧ r ≤ p x + q x) :
    r ∈ twoPointExtensionDistances p q := by
  let b (i : Bool) : ℝ := if i then r else 0
  let _ : PseudoMetricSpace Bool := PseudoMetricSpace.induced b inferInstance
  let v (i : Bool) := if i then q else p
  have d (i j : Bool) : dist i j = |b i - b j| := rfl
  have H (x : X) : IsExtensionProfile (fun y ↦ v y x) := by
    intro i j; cases i <;> cases j
    · simpa [d,b,v] using add_nonneg (nonneg hp x) (nonneg hp x)
    · simpa [d,b,v,abs_of_nonneg hr] using h x
    · simpa [d,b,v,abs_of_nonneg hr,abs_sub_comm (q x) (p x),add_comm (q x) (p x)] using h x
    · simpa [d,b,v] using add_nonneg (nonneg hq x) (nonneg hq x)
  refine ⟨amalgam v (fun i ↦ by cases i <;> first | exact hp | exact hq) H,
    fun _ _ ↦ rfl,fun _ ↦ ⟨rfl,rfl⟩,?_⟩
  change |b false - b true| = r; simp [b,abs_of_nonneg hr]

private lemma necessary {p q : X → ℝ} {r : ℝ} (hr : r ∈ twoPointExtensionDistances p q) (x : X) :
    |p x - q x| ≤ r ∧ r ≤ p x + q x := by
  obtain ⟨m,_,h,rfl⟩ := hr
  let _ := m
  have A := abs_dist_sub_le (.inr false : X ⊕ Bool) (.inr true) (.inl x)
  have B := dist_triangle (.inr false : X ⊕ Bool) (.inl x) (.inr true)
  rw [m.dist_comm (.inr false) (.inl x),m.dist_comm (.inr true) (.inl x)] at A
  rw [m.dist_comm (.inr false) (.inl x)] at B
  exact ⟨by simpa only [← (h x).1,← (h x).2] using A, by simpa only [← (h x).1,← (h x).2] using B⟩

private lemma gap_bdd [Nonempty X] {p q : X → ℝ} (hp : IsExtensionProfile p)
    (hq : IsExtensionProfile q) : BddAbove (range fun x ↦ |p x - q x|) := by
  obtain ⟨o⟩ := ‹Nonempty X›; refine ⟨p o + q o,?_⟩; rintro _ ⟨x,rfl⟩; exact cross hp hq x o

private lemma sum_bdd {p q : X → ℝ} (hp : IsExtensionProfile p) (hq : IsExtensionProfile q) :
    BddBelow (range fun x ↦ p x + q x) :=
  ⟨0,fun _ ⟨x,e⟩ ↦ e ▸ add_nonneg (nonneg hp x) (nonneg hq x)⟩

/-- **All distances compatible with two one-point extensions form a closed interval.**
Over a nonempty pseudometric space let $p,q$ be admissible distance profiles. The
possible distances between the two new labels are exactly the closed interval from
$\sup_x |p(x)-q(x)|$ to $\inf_x(p(x)+q(x))$. This interval is nonempty; neither
extremum over the old points needs to be reached there.

Source: proved here. -/
theorem twoPointExtensionDistances_eq_Icc [Nonempty X] {p q : X → ℝ}
    (hp : IsExtensionProfile p) (hq : IsExtensionProfile q) :
    twoPointExtensionDistances p q = Icc (⨆ x, |p x - q x|) (⨅ x, p x + q x) ∧
      (twoPointExtensionDistances p q).Nonempty := by
  have hd := gap_bdd hp hq; have hs := sum_bdd hp hq
  have H : (⨆ x, |p x - q x|) ≤ ⨅ x, p x + q x := ciSup_le (fun x ↦ le_ciInf (cross hp hq x))
  have he : twoPointExtensionDistances p q = Icc (⨆ x, |p x - q x|) (⨅ x, p x + q x) := by
    ext r
    rw [mem_Icc,ciSup_le_iff hd,le_ciInf_iff hs]
    constructor
    · intro h; exact ⟨fun x ↦ (necessary h x).1,fun x ↦ (necessary h x).2⟩
    · rintro ⟨h₁,h₂⟩; obtain ⟨o⟩ := ‹Nonempty X›
      exact realize hp hq ((abs_nonneg _).trans (h₁ o)) (fun x ↦ ⟨h₁ x,h₂ x⟩)
  exact ⟨he,he ▸ nonempty_Icc.mpr H⟩

private lemma profile_bdd {p : X → ℝ} (hp : IsExtensionProfile p) : BddBelow (range p) :=
  ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ nonneg hp x⟩

/-- **An admissible profile forces every new distance exactly when its infimum is zero.**
Over a nonempty pseudometric space, fix an admissible profile $p$. Exactly one separation is
possible for each admissible second profile $q$, including $q=p$, if and only if
$\inf_x p(x)=0$. If the infimum is positive, the pair $p,p$ already allows different separations.

Source: proved here. -/
theorem unique_extension_distances_iff [Nonempty X] {p : X → ℝ} (hp : IsExtensionProfile p) :
    (∀ q, IsExtensionProfile q → (twoPointExtensionDistances p q).Subsingleton) ↔
      (⨅ x, p x) = 0 := by
  have lb := le_ciInf (nonneg hp)
  constructor
  · intro h
    have h₀ : 0 ∈ twoPointExtensionDistances p p :=
      realize hp hp le_rfl (fun x ↦ by simp [add_nonneg (nonneg hp x) (nonneg hp x)])
    have hm : (⨅ x, p x) ∈ twoPointExtensionDistances p p := by
      apply realize hp hp lb; intro x
      exact ⟨by simpa only [sub_self,abs_zero] using lb,
        (ciInf_le (profile_bdd hp) x).trans (le_add_of_nonneg_right (nonneg hp x))⟩
    exact h p hp hm h₀
  · intro hinf q _ r hr s hs
    have le {r s : ℝ} (hr : r ∈ twoPointExtensionDistances p q)
        (hs : s ∈ twoPointExtensionDistances p q) : r ≤ s := by
      by_contra! h
      obtain ⟨x,hx⟩ := exists_lt_of_ciInf_lt (f := p) (b := (r-s)/2) (by rw [hinf]; linarith)
      have h₁ := (necessary hr x).2
      have h₂ := (abs_sub_le_iff.mp (necessary hs x).1).2
      linarith
    exact le_antisymm (le hr hs) (le hs hr)

/-- **On a complete space the profiles forcing every distance come from old points.**
For an admissible profile on a nonempty complete pseudometric space, the distance to
every second admissible profile is uniquely determined if and only if the first profile
is $x\mapsto d(x,a)$ for some point $a$ in the base space.

Source: proved here. -/
theorem unique_extension_distances_iff_represented [Nonempty X] [CompleteSpace X] {p : X → ℝ}
    (hp : IsExtensionProfile p) :
    (∀ q, IsExtensionProfile q → (twoPointExtensionDistances p q).Subsingleton) ↔
      ∃ a, ∀ x, p x = dist x a := by
  rw [unique_extension_distances_iff hp]
  constructor
  · intro h
    obtain ⟨v,_,hv,hm⟩ := exists_seq_tendsto_sInf (range_nonempty p) (profile_bdd hp)
    choose u hu using hm
    change Tendsto v atTop (𝓝 (⨅ x, p x)) at hv; rw [h] at hv
    have hc : CauchySeq u := by
      apply Metric.cauchySeq_iff.mpr; intro ε hε
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.eventually_lt_const (half_pos hε))
      refine ⟨N,fun m hm n hn ↦ (hp (u m) (u n)).2.trans_lt ?_⟩
      rw [hu,hu]; linarith [hN m hm,hN n hn]
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨a,fun x ↦ ?_⟩
    have hd := (tendsto_const_nhds (x := x)).dist ha
    have H₁ := le_of_tendsto_of_tendsto' hd (hv.const_add (p x)) (fun n ↦ by
      simpa only [← hu] using (hp x (u n)).2)
    have H₂ := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := p x)).sub hv) hd (fun n ↦ by
      simpa only [← hu] using (abs_sub_le_iff.mp (hp x (u n)).1).1)
    simpa using le_antisymm (by simpa using H₂) (by simpa using H₁)
  · rintro ⟨a,ha⟩
    exact le_antisymm ((ciInf_le (profile_bdd hp) a).trans (by rw [ha,dist_self]))
      (le_ciInf (nonneg hp))

/-- **Exactly the strictly positive new distances give genuine metric extensions.**
Over a nonempty metric space, two admissible profiles $p,q$ and a proposed distance $r$
are realized by a metric on the disjoint union with two new labels exactly when both
profiles are pointwise positive, $r>0$, and $r$ belongs to the closed interval from
$\sup_x|p(x)-q(x)|$ to $\inf_x(p(x)+q(x))$. No uniform separation from zero is required.

Source: proved here. -/
theorem exists_metric_twoPoint_extension_iff {Y : Type*} [MetricSpace Y] [Nonempty Y]
    {p q : Y → ℝ} (hp : IsExtensionProfile p) (hq : IsExtensionProfile q) (r : ℝ) :
    (∃ m : MetricSpace (Y ⊕ Bool), (∀ x y, m.dist (.inl x) (.inl y) = dist x y) ∧
      (∀ x, m.dist (.inl x) (.inr false) = p x ∧ m.dist (.inl x) (.inr true) = q x) ∧
      m.dist (.inr false) (.inr true) = r) ↔
      (∀ x, 0 < p x ∧ 0 < q x) ∧ 0 < r ∧ r ∈ Icc (⨆ x, |p x - q x|) (⨅ x, p x + q x) := by
  rw [← (twoPointExtensionDistances_eq_Icc hp hq).1]
  constructor
  · rintro ⟨m,old,profiles,rfl⟩
    let _ := m
    refine ⟨fun x ↦ ?_,dist_pos.mpr (by simp : (Sum.inr false : Y ⊕ Bool) ≠ .inr true),
      m.toPseudoMetricSpace,old,profiles,rfl⟩
    rw [← (profiles x).1,← (profiles x).2]
    exact ⟨dist_pos.mpr (by simp),dist_pos.mpr (by simp)⟩
  · rintro ⟨hpos,hr,m,old,profiles,hm⟩
    let _ := m
    have positive (x : Y) (i : Bool) : 0 < m.dist (.inl x) (.inr i) := by
      cases i
      · rw [(profiles x).1]; exact (hpos x).1
      · rw [(profiles x).2]; exact (hpos x).2
    have sep (a b : Y ⊕ Bool) (h : dist a b = 0) : a = b := by
      cases a with
      | inl x =>
        cases b with
        | inl y => exact congrArg Sum.inl (dist_eq_zero.mp ((old x y).symm.trans h))
        | inr j => exact ((positive x j).ne' h).elim
      | inr i =>
        cases b with
        | inl y => rw [m.dist_comm] at h; exact ((positive y i).ne' h).elim
        | inr j =>
          cases i <;> cases j
          · rfl
          · exact (hr.ne' (hm.symm.trans h)).elim
          · rw [m.dist_comm] at h; exact (hr.ne' (hm.symm.trans h)).elim
          · rfl
    exact ⟨{m with eq_of_dist_eq_zero := fun {a b} ↦ sep a b},old,profiles,hm⟩

end Metric
