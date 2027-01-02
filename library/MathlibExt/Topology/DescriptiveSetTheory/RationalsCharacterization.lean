/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Instances.Rat
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Tactic.Linarith
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

section

/-!
# Sierpinski's characterization of the rationals
-/

noncomputable section

open Set Filter

namespace MathlibExt.Topology.DescriptiveSetTheory.RationalsCharacterizationWanted

/-- A nonempty open set in a perfect T1 pseudometric space is infinite. -/
private theorem infinite_of_nonempty_open {Z : Type*} [PseudoMetricSpace Z] [T1Space Z]
    [PerfectSpace Z] {U : Set Z} (hne : U.Nonempty) (hU : IsOpen U) : U.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨x, hxU⟩ := hne
  have hfin' : (U \ {x}).Finite := hfin.subset Set.sdiff_subset
  have hclosed : IsClosed (U \ {x}) := hfin'.isClosed
  have hsingle : ({x} : Set Z) = U ∩ (U \ {x})ᶜ := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_sdiff]
    constructor
    · intro h
      subst h
      exact ⟨hxU, fun h => h.2 rfl⟩
    · intro h
      by_contra hne'
      exact h.2 ⟨h.1, hne'⟩
  have hopen : IsOpen ({x} : Set Z) := by
    rw [hsingle]
    exact hU.inter (isOpen_compl_iff.mpr hclosed)
  have hbot : nhdsWithin x {x}ᶜ = ⊥ := by
    have hle : nhdsWithin x {x}ᶜ ≤ principal ({x} : Set Z) ⊓ principal ({x} : Set Z)ᶜ :=
      inf_le_inf (le_principal_iff.mpr (hopen.mem_nhds rfl)) le_rfl
    rw [inf_principal, Set.inter_compl_self, principal_empty] at hle
    exact le_bot_iff.mp hle
  exact Filter.not_neBot.mpr hbot (PerfectSpace.not_isolated x)

/-- A nonempty clopen set in a perfect T1 pseudometric space is infinite. -/
private theorem infinite_of_nonempty_clopen {Z : Type*} [PseudoMetricSpace Z] [T1Space Z]
    [PerfectSpace Z] {U : Set Z} (hne : U.Nonempty) (hU : IsClopen U) : U.Infinite :=
  infinite_of_nonempty_open hne hU.isOpen

/-- Singletons in ℝ are nowhere dense. -/
private theorem nowhereDense_singleton_real {d : ℝ} : IsNowhereDense ({d} : Set ℝ) := by
  have := PerfectSpace.not_isolated d
  change interior (closure {d}) = ∅
  rw [isClosed_singleton.closure_eq]
  exact interior_singleton d

/-- There are arbitrarily small positive radii avoiding all distances from a point
in a countable pseudometric space. -/
private theorem exists_radius_avoid {Z : Type*} [PseudoMetricSpace Z] [Countable Z]
    (x : Z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∀ y : Z, dist y x ≠ r := by
  by_contra hnone
  have hnone' : ∀ r : ℝ, 0 < r → r < δ → ∃ y : Z, dist y x = r := by
    intro r hr hrd
    by_contra hc
    rw [not_exists] at hc
    exact hnone ⟨r, hr, hrd, hc⟩
  have hsub : Set.Ioo (0 : ℝ) δ ⊆ Set.range (fun y : Z => dist y x) := by
    intro r hr
    rw [Set.mem_Ioo] at hr
    obtain ⟨y, hy⟩ := hnone' r hr.1 hr.2
    exact Set.mem_range.mpr ⟨y, hy⟩
  have hmeagre : IsMeagre (Set.range (fun y : Z => dist y x)) := by
    rw [← Set.iUnion_singleton_eq_range]
    apply isMeagre_iUnion
    intro y
    apply IsNowhereDense.isMeagre
    show IsNowhereDense ({dist y x} : Set ℝ)
    exact nowhereDense_singleton_real
  exact not_isMeagre_of_isOpen isOpen_Ioo (nonempty_Ioo.mpr hδ)
    (IsMeagre.mono hsub hmeagre)

/-- Every neighborhood of a point in a countable T2 pseudometric space contains an
arbitrarily small clopen ball around the point. -/
private theorem exists_clopen_ball {Z : Type*} [PseudoMetricSpace Z]
    [Countable Z] (x : Z) {U : Set Z} (hxU : x ∈ U) (hU : IsOpen U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ Metric.ball x r ⊆ U ∧ IsClopen (Metric.ball x r) := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  have hδ : (0 : ℝ) < min r₀ ε := lt_min hr₀ hε
  obtain ⟨r, hrpos, hrdelta, havoid⟩ := exists_radius_avoid (Z := Z) x hδ
  have hrε : r < ε := lt_of_lt_of_le hrdelta (min_le_right _ _)
  have hrr₀ : r ≤ r₀ := le_of_lt (lt_of_lt_of_le hrdelta (min_le_left _ _))
  refine ⟨r, hrpos, hrε, (Metric.ball_subset_ball hrr₀).trans hball₀, ?_⟩
  have hcb : Metric.closedBall x r = Metric.ball x r := by
    ext y
    rw [Metric.mem_closedBall, Metric.mem_ball]
    constructor
    · intro h
      rcases le_iff_lt_or_eq.mp h with h' | h'
      · exact h'
      · exact absurd h' (havoid y)
    · intro h
      exact le_of_lt h
  refine ⟨?_, Metric.isOpen_ball⟩
  rw [← hcb]
  exact Metric.isClosed_closedBall

/-- The rationals have no isolated points. -/
private theorem perfectSpace_rat : PerfectSpace ℚ := by
  refine ⟨preperfect_iff_nhds.mpr ?_⟩
  intro x _ U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hxy : (x : ℝ) < (x : ℝ) + ε := lt_add_of_pos_right (x : ℝ) hε
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hxy
  have hdist : dist r x < ε := by
    have hpos : (0 : ℝ) < (r : ℝ) - (x : ℝ) := sub_pos.mpr hr1
    have hlt : (r : ℝ) - (x : ℝ) < ε := by linarith
    have heq : dist r x = (r : ℝ) - (x : ℝ) := by
      rw [Rat.dist_eq, abs_of_pos hpos]
    rw [heq]
    exact hlt
  have hmem : r ∈ U := hball (Metric.mem_ball.mpr hdist)
  have hne : r ≠ x := by
    intro hcon
    have hcast : (r : ℝ) = (x : ℝ) := by rw [hcon]
    rw [hcast] at hr1
    exact lt_irrefl _ hr1
  exact ⟨r, ⟨hmem, mem_univ r⟩, hne⟩

/-- A block pairs corresponding clopen sets with optional matched points. -/
private structure Block (X Y : Type*) where
  UX : Set X
  UY : Set Y
  pt : Option (X × Y)
  bound : ℕ

/-- Good states as sets: finite covering partitions into blocks. -/
private def IsGoodS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (s : Set (Block X Y)) : Prop :=
  s.Finite ∧
  (∀ b ∈ s, IsClopen b.UX ∧ IsClopen b.UY ∧ b.UX.Nonempty ∧ b.UY.Nonempty) ∧
  (∀ b ∈ s, ∀ p q, b.pt = some (p, q) → p ∈ b.UX ∧ q ∈ b.UY) ∧
  (∀ b1 ∈ s, ∀ b2 ∈ s, b1 ≠ b2 → Disjoint b1.UX b2.UX ∧ Disjoint b1.UY b2.UY) ∧
  ((∀ x, ∃ b ∈ s, x ∈ b.UX) ∧ (∀ y, ∃ b ∈ s, y ∈ b.UY)) ∧
  (∀ b ∈ s, ∀ p q n, b.pt = some (p, q) → b.bound = n →
    b.UX ⊆ Metric.ball p (1 / ((n + 1 : ℕ) : ℝ)) ∧
    b.UY ⊆ Metric.ball q (1 / ((n + 1 : ℕ) : ℝ)))

/-- The initial single-block set-state is good. -/
private theorem initial_goodS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Nonempty X] [Nonempty Y] :
    IsGoodS ({⟨Set.univ, Set.univ, none, 0⟩} : Set (Block X Y)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.finite_singleton _
  · intro b hb
    rw [Set.mem_singleton_iff.mp hb]
    exact ⟨isClopen_univ, isClopen_univ, univ_nonempty, univ_nonempty⟩
  · intro b hb p q hpt
    rw [Set.mem_singleton_iff.mp hb] at hpt
    exact absurd hpt.symm (Option.some_ne_none _)
  · intro b1 hb1 b2 hb2 hne
    have h1 : b1 = ⟨Set.univ, Set.univ, none, 0⟩ := Set.mem_singleton_iff.mp hb1
    have h2 : b2 = ⟨Set.univ, Set.univ, none, 0⟩ := Set.mem_singleton_iff.mp hb2
    have hcon : b1 = b2 := by rw [h1, h2]
    exact absurd hcon hne
  · constructor
    · intro x
      exact ⟨⟨Set.univ, Set.univ, none, 0⟩, Set.mem_singleton_iff.mpr rfl,
        mem_univ x⟩
    · intro y
      exact ⟨⟨Set.univ, Set.univ, none, 0⟩, Set.mem_singleton_iff.mpr rfl,
        mem_univ y⟩
  · intro b hb p q n hpt _
    rw [Set.mem_singleton_iff.mp hb] at hpt
    exact absurd hpt.symm (Option.some_ne_none _)

/-- Each point lies in a unique X-block of a good set-state. -/
private theorem unique_block_XS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {s : Set (Block X Y)}
    (hgood : IsGoodS s) {x : X} {b1 b2 : Block X Y} (h1 : b1 ∈ s)
    (hx1 : x ∈ b1.UX) (h2 : b2 ∈ s) (hx2 : x ∈ b2.UX) : b1 = b2 := by
  by_contra hne
  obtain ⟨_, _, _, hdisj, _, _⟩ := hgood
  obtain ⟨hdisjX, _⟩ := hdisj b1 h1 b2 h2 hne
  have hnot : x ∉ b2.UX := Set.disjoint_left.mp hdisjX hx1
  exact hnot hx2

/-- Each point lies in a unique Y-block of a good set-state. -/
private theorem unique_block_YS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {s : Set (Block X Y)}
    (hgood : IsGoodS s) {y : Y} {b1 b2 : Block X Y} (h1 : b1 ∈ s)
    (hy1 : y ∈ b1.UY) (h2 : b2 ∈ s) (hy2 : y ∈ b2.UY) : b1 = b2 := by
  by_contra hne
  obtain ⟨_, _, _, hdisj, _, _⟩ := hgood
  obtain ⟨_, hdisjY⟩ := hdisj b1 h1 b2 h2 hne
  have hnot : y ∉ b2.UY := Set.disjoint_left.mp hdisjY hy1
  exact hnot hy2

/-- Matched X-points have unique images in a good set-state. -/
private theorem matched_unique_XS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {s : Set (Block X Y)}
    (hgood : IsGoodS s) {x : X} {t1 t2 : Y} {b1 b2 : Block X Y} (h1 : b1 ∈ s)
    (hpt1 : b1.pt = some (x, t1)) (h2 : b2 ∈ s) (hpt2 : b2.pt = some (x, t2)) :
    t1 = t2 := by
  have hpts := hgood.2.2.1
  obtain ⟨hx1, _⟩ := hpts b1 h1 x t1 hpt1
  obtain ⟨hx2, _⟩ := hpts b2 h2 x t2 hpt2
  have hbeq : b1 = b2 := unique_block_XS hgood h1 hx1 h2 hx2
  have hpt_eq : (x, t1) = (x, t2) := by
    have h1eq : b1.pt = some (x, t1) := hpt1
    have h2eq : b2.pt = some (x, t2) := hpt2
    rw [hbeq] at h1eq
    have hsome : some (x, t1) = some (x, t2) := h1eq.symm.trans h2eq
    exact Option.some_inj.mp hsome
  exact congrArg Prod.snd hpt_eq

/-- Matched Y-points have unique preimages in a good set-state. -/
private theorem matched_unique_YS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {s : Set (Block X Y)}
    (hgood : IsGoodS s) {y : Y} {s1 s2 : X} {b1 b2 : Block X Y} (h1 : b1 ∈ s)
    (hpt1 : b1.pt = some (s1, y)) (h2 : b2 ∈ s) (hpt2 : b2.pt = some (s2, y)) :
    s1 = s2 := by
  have hpts := hgood.2.2.1
  obtain ⟨_, hy1⟩ := hpts b1 h1 s1 y hpt1
  obtain ⟨_, hy2⟩ := hpts b2 h2 s2 y hpt2
  have hbeq : b1 = b2 := unique_block_YS hgood h1 hy1 h2 hy2
  have hpt_eq : (s1, y) = (s2, y) := by
    have h1eq : b1.pt = some (s1, y) := hpt1
    have h2eq : b2.pt = some (s2, y) := hpt2
    rw [hbeq] at h1eq
    have hsome : some (s1, y) = some (s2, y) := h1eq.symm.trans h2eq
    exact Option.some_inj.mp hsome
  exact congrArg Prod.fst hpt_eq

/-- Replacing a block by a covering family preserves goodness. -/
private theorem isGood_replaceS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {s : Set (Block X Y)}
    (hgood : IsGoodS s) {b : Block X Y} (hb : b ∈ s) {t : Set (Block X Y)}
    (hfin_t : t.Finite)
    (hclopen_t : ∀ c ∈ t, IsClopen c.UX ∧ IsClopen c.UY ∧ c.UX.Nonempty ∧ c.UY.Nonempty)
    (hpts_t : ∀ c ∈ t, ∀ p q, c.pt = some (p, q) → p ∈ c.UX ∧ q ∈ c.UY)
    (hdisj_t : ∀ c1 ∈ t, ∀ c2 ∈ t, c1 ≠ c2 → Disjoint c1.UX c2.UX ∧ Disjoint c1.UY c2.UY)
    (hsub_t : ∀ c ∈ t, c.UX ⊆ b.UX ∧ c.UY ⊆ b.UY)
    (hcoverX_t : ∀ x ∈ b.UX, ∃ c ∈ t, x ∈ c.UX)
    (hcoverY_t : ∀ y ∈ b.UY, ∃ c ∈ t, y ∈ c.UY)
    (hrad_t : ∀ c ∈ t, ∀ p q n, c.pt = some (p, q) → c.bound = n →
      c.UX ⊆ Metric.ball p (1 / ((n + 1 : ℕ) : ℝ)) ∧
      c.UY ⊆ Metric.ball q (1 / ((n + 1 : ℕ) : ℝ))) :
    IsGoodS (t ∪ (s \ {b})) ∧
    (∀ c' ∈ t ∪ (s \ {b}), ∃ c ∈ s, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hfin_t.union hgood.1.sdiff
    · intro c hc
      rw [Set.mem_union] at hc
      rcases hc with hct | hcold
      · exact hclopen_t c hct
      · have hcs : c ∈ s := (Set.mem_sdiff _).mp hcold |>.1
        exact hgood.2.1 c hcs
    · intro c hc p q hpt
      rw [Set.mem_union] at hc
      rcases hc with hct | hcold
      · exact hpts_t c hct p q hpt
      · have hcs : c ∈ s := (Set.mem_sdiff _).mp hcold |>.1
        exact hgood.2.2.1 c hcs p q hpt
    · intro b1 hb1 b2 hb2 hne
      rw [Set.mem_union] at hb1 hb2
      rcases hb1 with h1t | h1old
      · rcases hb2 with h2t | h2old
        · exact hdisj_t b1 h1t b2 h2t hne
        · have h2s : b2 ∈ s := (Set.mem_sdiff _).mp h2old |>.1
          have h2ns : ¬b2 ∈ ({b} : Set (Block X Y)) :=
            (Set.mem_sdiff _).mp h2old |>.2
          have h2neb : b2 ≠ b := fun heq =>
            h2ns (Set.mem_singleton_iff.mpr heq)
          have hne_b2 : b ≠ b2 := Ne.symm h2neb
          obtain ⟨hdX, hdY⟩ := hgood.2.2.2.1 b hb b2 h2s hne_b2
          obtain ⟨hsX, hsY⟩ := hsub_t b1 h1t
          exact ⟨hdX.mono hsX Subset.rfl, hdY.mono hsY Subset.rfl⟩
      · rcases hb2 with h2t | h2old
        · have h1s : b1 ∈ s := (Set.mem_sdiff _).mp h1old |>.1
          have h1ns : ¬b1 ∈ ({b} : Set (Block X Y)) :=
            (Set.mem_sdiff _).mp h1old |>.2
          have h1neb : b1 ≠ b := fun heq =>
            h1ns (Set.mem_singleton_iff.mpr heq)
          obtain ⟨hdX, hdY⟩ := hgood.2.2.2.1 b1 h1s b hb h1neb
          obtain ⟨hsX, hsY⟩ := hsub_t b2 h2t
          exact ⟨hdX.mono Subset.rfl hsX, hdY.mono Subset.rfl hsY⟩
        · have h1s : b1 ∈ s := (Set.mem_sdiff _).mp h1old |>.1
          have h2s : b2 ∈ s := (Set.mem_sdiff _).mp h2old |>.1
          exact hgood.2.2.2.1 b1 h1s b2 h2s hne
    · constructor
      · intro x
        have hcoverX := hgood.2.2.2.2.1.1
        obtain ⟨c, hc, hxc⟩ := hcoverX x
        by_cases heq : c = b
        · rw [heq] at hxc
          obtain ⟨c', hc't, hxc'⟩ := hcoverX_t x hxc
          exact ⟨c', Set.mem_union_left _ hc't, hxc'⟩
        · have hcsdiff : c ∈ s \ {b} :=
            (Set.mem_sdiff _).mpr ⟨hc, fun hmem => heq (Set.mem_singleton_iff.mp hmem)⟩
          exact ⟨c, Set.mem_union_right _ hcsdiff, hxc⟩
      · intro y
        have hcoverY := hgood.2.2.2.2.1.2
        obtain ⟨c, hc, hyc⟩ := hcoverY y
        by_cases heq : c = b
        · rw [heq] at hyc
          obtain ⟨c', hc't, hyc'⟩ := hcoverY_t y hyc
          exact ⟨c', Set.mem_union_left _ hc't, hyc'⟩
        · have hcsdiff : c ∈ s \ {b} :=
            (Set.mem_sdiff _).mpr ⟨hc, fun hmem => heq (Set.mem_singleton_iff.mp hmem)⟩
          exact ⟨c, Set.mem_union_right _ hcsdiff, hyc⟩
    · intro c hc p q n hpt hbound
      rw [Set.mem_union] at hc
      rcases hc with hct | hcold
      · exact hrad_t c hct p q n hpt hbound
      · have hcs : c ∈ s := (Set.mem_sdiff _).mp hcold |>.1
        exact hgood.2.2.2.2.2 c hcs p q n hpt hbound
  · intro c' hc'
    rw [Set.mem_union] at hc'
    rcases hc' with hct | hcold
    · exact ⟨b, hb, hsub_t c' hct⟩
    · have hcs : c' ∈ s := (Set.mem_sdiff _).mp hcold |>.1
      exact ⟨c', hcs, Subset.rfl, Subset.rfl⟩

/-- Let `b` be a block of a good family `s`, and let `Bx ⊆ b.UX` and `By ⊆ b.UY` be clopen sets
with `x0 ∈ Bx` and `y0 ∈ By` that lie in the balls of radius `1 / (N + 1)` about `x0` and `y0`,
such that the rest of `b`, `b.UX \ Bx` and `b.UY \ By`, is nonempty on both sides. Replacing `b` by
the block with sides `Bx` and `By`, point `(x0, y0)` and bound `N`, and the block with sides
`b.UX \ Bx` and `b.UY \ By`, no point and bound `0`, keeps the family good and refines it. -/
private theorem isGood_replaceS_split {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {s : Set (Block X Y)}
    (hgood : IsGoodS s) {b : Block X Y} (hb : b ∈ s) {Bx : Set X} {By : Set Y}
    {x0 : X} {y0 : Y} {N : ℕ} (hBx_cl : IsClopen Bx) (hBy_cl : IsClopen By)
    (hxBx : x0 ∈ Bx) (hyBy : y0 ∈ By) (hBxW : Bx ⊆ b.UX) (hByW : By ⊆ b.UY)
    (hLX_ne : (b.UX \ Bx).Nonempty) (hLY_ne : (b.UY \ By).Nonempty)
    (hBx_ball : Bx ⊆ Metric.ball x0 (1 / ((N + 1 : ℕ) : ℝ)))
    (hBy_ball : By ⊆ Metric.ball y0 (1 / ((N + 1 : ℕ) : ℝ))) :
    IsGoodS (({⟨Bx, By, some (x0, y0), N⟩, ⟨b.UX \ Bx, b.UY \ By, none, 0⟩} :
        Set (Block X Y)) ∪ (s \ {b})) ∧
      ∀ c' ∈ ({⟨Bx, By, some (x0, y0), N⟩, ⟨b.UX \ Bx, b.UY \ By, none, 0⟩} :
        Set (Block X Y)) ∪ (s \ {b}), ∃ c ∈ s, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY := by
  set LX : Set X := b.UX \ Bx with hLX
  set LY : Set Y := b.UY \ By with hLY
  have hLX_cl : IsClopen LX := (hgood.2.1 b hb).1.diff hBx_cl
  have hLY_cl : IsClopen LY := (hgood.2.1 b hb).2.1.diff hBy_cl
  set c1 : Block X Y := ⟨Bx, By, some (x0, y0), N⟩ with hc1
  set c2 : Block X Y := ⟨LX, LY, none, 0⟩ with hc2
  set t : Set (Block X Y) := {c1, c2} with ht
  have hfin_t : t.Finite := by
    rw [ht]
    exact (Set.finite_singleton c2).insert c1
  have hclopen_t : ∀ c ∈ t,
      IsClopen c.UX ∧ IsClopen c.UY ∧ c.UX.Nonempty ∧ c.UY.Nonempty := by
    intro c hc
    rw [ht, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · rw [hc1]
      exact ⟨hBx_cl, hBy_cl, ⟨x0, hxBx⟩, ⟨y0, hyBy⟩⟩
    · rw [hc2]
      exact ⟨hLX_cl, hLY_cl, hLX_ne, hLY_ne⟩
  have hpts_t : ∀ c ∈ t, ∀ p q, c.pt = some (p, q) → p ∈ c.UX ∧ q ∈ c.UY := by
    intro c hc p q hpt
    rw [ht, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · rw [hc1] at hpt
      have hpair : (x0, y0) = (p, q) := Option.some_inj.mp hpt
      rw [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      rw [hc1]
      exact ⟨hxBx, hyBy⟩
    · rw [hc2] at hpt
      exact absurd hpt.symm (Option.some_ne_none _)
  have hdisj_t : ∀ c1' ∈ t, ∀ c2' ∈ t, c1' ≠ c2' →
      Disjoint c1'.UX c2'.UX ∧ Disjoint c1'.UY c2'.UY := by
    intro c1' hc1' c2' hc2' hne
    rw [ht, Set.mem_insert_iff, Set.mem_singleton_iff] at hc1' hc2'
    rcases hc1' with rfl | rfl <;> rcases hc2' with rfl | rfl
    · exact absurd rfl hne
    · rw [hc1, hc2]
      have hX : Disjoint Bx LX := by
        rw [hLX]
        exact Set.disjoint_left.mpr fun a ha1 ha2 =>
          (Set.mem_sdiff _).mp ha2 |>.2 ha1
      have hY : Disjoint By LY := by
        rw [hLY]
        exact Set.disjoint_left.mpr fun a ha1 ha2 =>
          (Set.mem_sdiff _).mp ha2 |>.2 ha1
      exact ⟨hX, hY⟩
    · rw [hc1, hc2]
      have hX : Disjoint LX Bx := by
        rw [hLX]
        exact Set.disjoint_left.mpr fun a ha1 ha2 =>
          (Set.mem_sdiff _).mp ha1 |>.2 ha2
      have hY : Disjoint LY By := by
        rw [hLY]
        exact Set.disjoint_left.mpr fun a ha1 ha2 =>
          (Set.mem_sdiff _).mp ha1 |>.2 ha2
      exact ⟨hX, hY⟩
    · exact absurd rfl hne
  have hsub_t : ∀ c ∈ t, c.UX ⊆ b.UX ∧ c.UY ⊆ b.UY := by
    intro c hc
    rw [ht, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · rw [hc1]
      exact ⟨hBxW, hByW⟩
    · rw [hc2, hLX, hLY]
      exact ⟨Set.sdiff_subset, Set.sdiff_subset⟩
  have hcoverX_t : ∀ x ∈ b.UX, ∃ c ∈ t, x ∈ c.UX := by
    intro x hx
    by_cases hxBx : x ∈ Bx
    · exact ⟨c1, Set.mem_insert c1 _, by rw [hc1]; exact hxBx⟩
    · have hxLX : x ∈ LX := (Set.mem_sdiff _).mpr ⟨hx, hxBx⟩
      have hc2t : c2 ∈ t := by
        rw [ht]
        exact Set.mem_insert_of_mem _
          (Set.mem_singleton_iff.mpr rfl)
      exact ⟨c2, hc2t, by rw [hc2]; exact hxLX⟩
  have hcoverY_t : ∀ y ∈ b.UY, ∃ c ∈ t, y ∈ c.UY := by
    intro y hy
    by_cases hyBy : y ∈ By
    · exact ⟨c1, Set.mem_insert c1 _, by rw [hc1]; exact hyBy⟩
    · have hyLY : y ∈ LY := (Set.mem_sdiff _).mpr ⟨hy, hyBy⟩
      have hc2t : c2 ∈ t := by
        rw [ht]
        exact Set.mem_insert_of_mem _
          (Set.mem_singleton_iff.mpr rfl)
      exact ⟨c2, hc2t, by rw [hc2]; exact hyLY⟩
  have hrad_t : ∀ c ∈ t, ∀ p q n, c.pt = some (p, q) → c.bound = n →
      c.UX ⊆ Metric.ball p (1 / ((n + 1 : ℕ) : ℝ)) ∧
      c.UY ⊆ Metric.ball q (1 / ((n + 1 : ℕ) : ℝ)) := by
    intro c hc p q n hpt hbound
    rw [ht, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · rw [hc1] at hpt hbound ⊢
      simp only at hbound
      subst hbound
      have hpair : (x0, y0) = (p, q) := Option.some_inj.mp hpt
      rw [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      exact ⟨hBx_ball, hBy_ball⟩
    · rw [hc2] at hpt
      exact absurd hpt.symm (Option.some_ne_none _)
  exact isGood_replaceS hgood hb hfin_t hclopen_t hpts_t hdisj_t hsub_t hcoverX_t hcoverY_t
    hrad_t

/-- Swap X and Y sides of a block. -/
private def Block.swap {X Y : Type*} (b : Block X Y) : Block Y X :=
  ⟨b.UY, b.UX, b.pt.map Prod.swap, b.bound⟩

/-- The matched pair of a swapped block is the swapped pair. -/
private theorem Block.swap_pt {X Y : Type*} (b : Block X Y) (p : Y) (q : X) :
    (Block.swap b).pt = some (p, q) ↔ b.pt = some (q, p) := by
  cases hb : b.pt with
  | none =>
    constructor
    · intro h
      have h2 : b.pt.map Prod.swap = some (p, q) := h
      rw [hb, Option.map_none] at h2
      exact absurd h2.symm (Option.some_ne_none _)
    · intro h
      exact absurd h.symm (Option.some_ne_none _)
  | some v =>
    obtain ⟨a, c⟩ := v
    constructor
    · intro h
      have h2 : b.pt.map Prod.swap = some (p, q) := h
      rw [hb, Option.map_some] at h2
      have h3 : (c, a) = (p, q) := Option.some_inj.mp h2
      rw [Prod.mk.injEq] at h3
      obtain ⟨hcap, hacq⟩ := h3
      rw [hacq, hcap]
    · intro h
      have h3 : (a, c) = (q, p) := Option.some_inj.mp h
      rw [Prod.mk.injEq] at h3
      obtain ⟨haq, hcp⟩ := h3
      change b.pt.map Prod.swap = some (p, q)
      rw [hb, Option.map_some, Prod.swap_prod_mk, haq, hcp]

/-- Swapping twice is the identity. -/
private theorem Block.swap_swap {X Y : Type*} (b : Block X Y) :
    Block.swap (Block.swap b) = b := by
  cases b with
  | mk UX UY pt bound =>
    cases pt with
    | none => rfl
    | some v =>
      obtain ⟨a, c⟩ := v
      rfl

/-- Goodness is preserved under swapping sides. -/
private theorem isGoodS_swap {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {s : Set (Block X Y)} (hgood : IsGoodS s) : IsGoodS (Block.swap '' s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hgood.1.image _
  · intro c' hc'
    obtain ⟨c, hcs, rfl⟩ := (Set.mem_image _ _ _).mp hc'
    obtain ⟨hX, hY, hXn, hYn⟩ := hgood.2.1 c hcs
    exact ⟨hY, hX, hYn, hXn⟩
  · intro c' hc' p q hpt
    obtain ⟨c, hcs, rfl⟩ := (Set.mem_image _ _ _).mp hc'
    have hptc : c.pt = some (q, p) := (Block.swap_pt c p q).mp hpt
    obtain ⟨hq, hp⟩ := hgood.2.2.1 c hcs q p hptc
    exact ⟨hp, hq⟩
  · intro b1 hb1 b2 hb2 hne
    obtain ⟨d1, hd1, rfl⟩ := (Set.mem_image _ _ _).mp hb1
    obtain ⟨d2, hd2, rfl⟩ := (Set.mem_image _ _ _).mp hb2
    have hne' : d1 ≠ d2 := fun heq => hne (by rw [heq])
    obtain ⟨hdX, hdY⟩ := hgood.2.2.2.1 d1 hd1 d2 hd2 hne'
    exact ⟨hdY, hdX⟩
  · constructor
    · intro y
      obtain ⟨c, hc, hyc⟩ := hgood.2.2.2.2.1.2 y
      exact ⟨Block.swap c, Set.mem_image_of_mem _ hc, hyc⟩
    · intro x
      obtain ⟨c, hc, hxc⟩ := hgood.2.2.2.2.1.1 x
      exact ⟨Block.swap c, Set.mem_image_of_mem _ hc, hxc⟩
  · intro c' hc' p q n hpt hbound
    obtain ⟨c, hcs, rfl⟩ := (Set.mem_image _ _ _).mp hc'
    have hptc : c.pt = some (q, p) := (Block.swap_pt c p q).mp hpt
    have hboundc : c.bound = n := hbound
    obtain ⟨hX, hY⟩ := hgood.2.2.2.2.2 c hcs q p n hptc hboundc
    exact ⟨hY, hX⟩

/-- If each replacement is unmatched or has bound `N`, every new matched block has bound `N`. -/
private theorem new_match_bound_of_replace {X Y : Type*}
    {s u : Set (Block X Y)} {b : Block X Y} {N : ℕ}
    (hu : ∀ c ∈ u, c.pt = none ∨ c.bound = N) :
    ∀ c ∈ u ∪ (s \ {b}), ∀ p q, c.pt = some (p, q) → c ∈ s ∨ c.bound = N := by
  rintro c (hc | hc) p q hpt
  · exact Or.inr ((hu c hc).resolve_left (by simp [hpt]))
  · exact Or.inl hc.1

/-- Swapping a refinement of the swapped blocks gives a refinement of the original blocks. -/
private theorem refine_of_swap {X Y : Type*} {s : Set (Block X Y)} {t : Set (Block Y X)}
    (href : ∀ d ∈ t, ∃ c ∈ Block.swap '' s, d.UX ⊆ c.UX ∧ d.UY ⊆ c.UY) :
    ∀ d ∈ Block.swap '' t, ∃ c ∈ s, d.UX ⊆ c.UX ∧ d.UY ⊆ c.UY := by
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨_, ⟨c, hc, rfl⟩, hY, hX⟩ := href d hd
  exact ⟨c, hc, hX, hY⟩

/-- Matches that persist on the swapped side still persist after swapping back. -/
private theorem persist_of_swap {X Y : Type*} {s : Set (Block X Y)} {t : Set (Block Y X)}
    (hper : ∀ b ∈ Block.swap '' s, ∀ p q, b.pt = some (p, q) → ∃ d ∈ t, d.pt = some (p, q)) :
    ∀ b ∈ s, ∀ p q, b.pt = some (p, q) → ∃ d ∈ Block.swap '' t, d.pt = some (p, q) := by
  intro b hb p q hpt
  obtain ⟨d, hd, hdpt⟩ := hper _ (Set.mem_image_of_mem _ hb) q p ((b.swap_pt q p).mpr hpt)
  exact ⟨d.swap, Set.mem_image_of_mem _ hd, (d.swap_pt p q).mpr hdpt⟩

/-- Swapping back preserves the bound on newly matched blocks. -/
private theorem new_match_bound_of_swap {X Y : Type*}
    {s : Set (Block X Y)} {t : Set (Block Y X)} {N : ℕ}
    (hbnd : ∀ d ∈ t, ∀ p q, d.pt = some (p, q) → d ∈ Block.swap '' s ∨ d.bound = N) :
    ∀ d ∈ Block.swap '' t, ∀ p q, d.pt = some (p, q) → d ∈ s ∨ d.bound = N := by
  rintro _ ⟨d, hd, rfl⟩ p q hpt
  rcases hbnd d hd q p ((d.swap_pt p q).mp hpt) with ⟨c, hc, rfl⟩ | h
  · exact Or.inl (by rw [Block.swap_swap]; exact hc)
  · exact Or.inr h

/-- Two successive block refinements refine the original blocks. -/
private theorem refine_trans {X Y : Type*} {s s₁ s₂ : Set (Block X Y)}
    (h₁ : ∀ d ∈ s₁, ∃ c ∈ s, d.UX ⊆ c.UX ∧ d.UY ⊆ c.UY)
    (h₂ : ∀ d ∈ s₂, ∃ c ∈ s₁, d.UX ⊆ c.UX ∧ d.UY ⊆ c.UY) :
    ∀ d ∈ s₂, ∃ c ∈ s, d.UX ⊆ c.UX ∧ d.UY ⊆ c.UY := by
  intro d hd
  obtain ⟨e, he, hX, hY⟩ := h₂ d hd
  obtain ⟨c, hc, hX', hY'⟩ := h₁ e he
  exact ⟨c, hc, hX.trans hX', hY.trans hY'⟩

/-- Matches persist through two successive match-preserving steps. -/
private theorem persist_trans {X Y : Type*} {s s₁ s₂ : Set (Block X Y)}
    (h₁ : ∀ b ∈ s, ∀ p q, b.pt = some (p, q) → ∃ d ∈ s₁, d.pt = some (p, q))
    (h₂ : ∀ b ∈ s₁, ∀ p q, b.pt = some (p, q) → ∃ d ∈ s₂, d.pt = some (p, q)) :
    ∀ b ∈ s, ∀ p q, b.pt = some (p, q) → ∃ d ∈ s₂, d.pt = some (p, q) := by
  intro b hb p q hpt
  obtain ⟨d, hd, hdpt⟩ := h₁ b hb p q hpt
  exact h₂ d hd p q hdpt

/-- If both steps assign bound `N` to each new matched block, so does their composition. -/
private theorem new_match_bound_trans {X Y : Type*} {s s₁ s₂ : Set (Block X Y)} {N : ℕ}
    (h₁ : ∀ b ∈ s₁, ∀ p q, b.pt = some (p, q) → b ∈ s ∨ b.bound = N)
    (h₂ : ∀ b ∈ s₂, ∀ p q, b.pt = some (p, q) → b ∈ s₁ ∨ b.bound = N) :
    ∀ b ∈ s₂, ∀ p q, b.pt = some (p, q) → b ∈ s ∨ b.bound = N := by
  intro b hb p q hpt
  exact (h₂ b hb p q hpt).elim (fun h => h₁ b h p q hpt) Or.inr

/-- Let `X` and `Y` be countable T1 pseudometric spaces, `Y` without isolated points. Let `b` be a
block of a good family `s`, unmatched or matched at `(x, y)`, with `x ∈ b.UX` and `y ∈ b.UY`, and
let `z ∈ b.UX` with `z ≠ x`. For each `N : ℕ`, splitting `b` gives a good family that refines `s`
and keeps every match of `s`. It has a block matched at `(x, y)` with bound `N` and an unmatched
block whose `X`-side contains `z`, and each of its matched blocks is in `s` or has bound `N`. -/
private theorem exists_splitS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [T1Space X] [T1Space Y]
    [Countable X] [Countable Y] [PerfectSpace Y]
    {s : Set (Block X Y)} (hgood : IsGoodS s) {b : Block X Y} (hb : b ∈ s) {x z : X} {y : Y}
    (hbpt : b.pt = none ∨ b.pt = some (x, y)) (hx : x ∈ b.UX) (hy : y ∈ b.UY)
    (hz : z ∈ b.UX) (hzx : z ≠ x) (N : ℕ) :
    ∃ s' : Set (Block X Y), IsGoodS s' ∧
      (∀ c' ∈ s', ∃ c ∈ s, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY) ∧
      (∀ b ∈ s, ∀ p q, b.pt = some (p, q) → ∃ b' ∈ s', b'.pt = some (p, q)) ∧
      (∃ b' ∈ s', b'.pt = some (x, y) ∧ b'.bound = N) ∧
      (∃ b' ∈ s', b'.pt = none ∧ z ∈ b'.UX) ∧
      (∀ b' ∈ s', ∀ p q, b'.pt = some (p, q) → b' ∈ s ∨ b'.bound = N) := by
  obtain ⟨hXcl, hYcl, _, hYne⟩ := hgood.2.1 b hb
  obtain ⟨w, hw, hwy⟩ := (infinite_of_nonempty_clopen hYne hYcl).nontrivial.exists_ne y
  have hε : (0 : ℝ) < 1 / ((N + 1 : ℕ) : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr N.succ_pos)
  obtain ⟨rx, hrx, hrxε, hrxU, hrxcl⟩ := exists_clopen_ball x (U := b.UX ∩ {z}ᶜ) ⟨hx, hzx.symm⟩
    (hXcl.isOpen.inter isOpen_compl_singleton) hε
  obtain ⟨ry, hry, hryε, hryU, hrycl⟩ := exists_clopen_ball y (U := b.UY ∩ {w}ᶜ) ⟨hy, hwy.symm⟩
    (hYcl.isOpen.inter isOpen_compl_singleton) hε
  have hzr : z ∈ b.UX \ Metric.ball x rx := ⟨hz, fun h => (hrxU h).2 rfl⟩
  obtain ⟨hgood', href⟩ := isGood_replaceS_split hgood hb hrxcl hrycl
    (Metric.mem_ball_self hrx) (Metric.mem_ball_self hry) (fun _ h => (hrxU h).1)
    (fun _ h => (hryU h).1) ⟨z, hzr⟩ ⟨w, hw, fun h => (hryU h).2 rfl⟩
    (Metric.ball_subset_ball hrxε.le) (Metric.ball_subset_ball hryε.le)
  refine ⟨_, hgood', href, fun c hc p q hpt => ?_, ⟨_, .inl (.inl rfl), rfl, rfl⟩,
    ⟨_, .inl (.inr rfl), rfl, hzr⟩, new_match_bound_of_replace (by simp)⟩
  by_cases hcb : c = b
  · subst hcb
    exact ⟨_, .inl (.inl rfl), (hbpt.resolve_left (by simp [hpt])).symm.trans hpt⟩
  · exact ⟨c, .inr ⟨hc, hcb⟩, hpt⟩

/-- Refinement composes across stages. -/
private theorem refine_le_of_step {X Y : Type*} (S : ℕ → Set (Block X Y))
    (href : ∀ k, ∀ c' ∈ S (k + 1), ∃ c ∈ S k, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY) :
    ∀ j k, j ≤ k → ∀ c' ∈ S k, ∃ c ∈ S j, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY := by
  intro j k
  induction k with
  | zero =>
    intro hjk c' hc'
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨c', hc', Subset.rfl, Subset.rfl⟩
  | succ k IH =>
    intro hjk c' hc'
    rcases lt_or_eq_of_le hjk with hlt | heq
    · have hle : j ≤ k := by omega
      exact refine_trans (IH hle) (href k) c' hc'
    · subst heq
      exact ⟨c', hc', Subset.rfl, Subset.rfl⟩

/-- Persistence composes across stages. -/
private theorem persist_le_of_step {X Y : Type*} (S : ℕ → Set (Block X Y))
    (hper : ∀ k, ∀ b ∈ S k, ∀ p q, b.pt = some (p, q) →
      ∃ b' ∈ S (k + 1), b'.pt = some (p, q)) :
    ∀ j k, j ≤ k → ∀ b ∈ S j, ∀ p q, b.pt = some (p, q) →
      ∃ b' ∈ S k, b'.pt = some (p, q) := by
  intro j k
  induction k with
  | zero =>
    intro hjk b hb p q hpt
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨b, hb, hpt⟩
  | succ k IH =>
    intro hjk b hb p q hpt
    rcases lt_or_eq_of_le hjk with hlt | heq
    · have hle : j ≤ k := by omega
      exact persist_trans (IH hle) (hper k) b hb p q hpt
    · subst heq
      exact ⟨b, hb, hpt⟩

/-- A match with bound `N` persists with bound `N` across a step with bound `N`. -/
private theorem bound_preserveXS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {s s' : Set (Block X Y)} {N : ℕ}
    (hgood : IsGoodS s)
    (hper : ∀ b ∈ s, ∀ p q, b.pt = some (p, q) → ∃ b' ∈ s', b'.pt = some (p, q))
    (hbnd : ∀ b' ∈ s', ∀ p q, b'.pt = some (p, q) → b' ∈ s ∨ b'.bound = N)
    {x : X} {y : Y} {b : Block X Y} (hb : b ∈ s)
    (hpt : b.pt = some (x, y)) (hbN : b.bound = N) :
    ∃ b' ∈ s', b'.pt = some (x, y) ∧ b'.bound = N := by
  obtain ⟨b', hb', hpt'⟩ := hper b hb x y hpt
  rcases hbnd b' hb' x y hpt' with hmem | hbound
  · have hx : x ∈ b.UX := (hgood.2.2.1 b hb x y hpt).1
    have hx' : x ∈ b'.UX := (hgood.2.2.1 b' hmem x y hpt').1
    have heq : b' = b := unique_block_XS hgood hmem hx' hb hx
    rw [heq] at hb' hpt'
    exact ⟨b, hb', hpt', hbN⟩
  · exact ⟨b', hb', hpt', hbound⟩

/-- Shrink step: match `xstar` with bound `N`, re-splitting if already matched. -/
private theorem exists_shrinkXS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [T2Space X] [T2Space Y]
    [Countable X] [Countable Y] [PerfectSpace X] [PerfectSpace Y]
    {s : Set (Block X Y)} (hgood : IsGoodS s) (xstar : X) (N : ℕ) :
    ∃ s' : Set (Block X Y), IsGoodS s' ∧
      (∀ c' ∈ s', ∃ c ∈ s, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY) ∧
      (∀ b ∈ s, ∀ p q, b.pt = some (p, q) → ∃ b' ∈ s', b'.pt = some (p, q)) ∧
      (∃ t, ∃ b' ∈ s', b'.pt = some (xstar, t) ∧ b'.bound = N) ∧
      (∀ b' ∈ s', ∀ p q, b'.pt = some (p, q) → b' ∈ s ∨ b'.bound = N) := by
  obtain ⟨b, hb, hxb⟩ := hgood.2.2.2.2.1.1 xstar
  -- Splitting off a match at another point leaves `xstar` in an unmatched block.
  wlog hbpt : b.pt = none ∨ ∃ y, b.pt = some (xstar, y) generalizing s b with key
  · rw [not_or, not_exists] at hbpt
    obtain ⟨⟨p, q⟩, hpt⟩ := Option.ne_none_iff_exists'.mp hbpt.1
    obtain ⟨hp, hq⟩ := hgood.2.2.1 b hb p q hpt
    obtain ⟨s₁, hgood₁, href₁, hper₁, -, ⟨b₁, hb₁, hpt₁, hxb₁⟩, hbnd₁⟩ :=
      exists_splitS hgood hb (.inr hpt) hp hq hxb (fun h => hbpt.2 q (h ▸ hpt)) N
    obtain ⟨s₂, hgood₂, href₂, hper₂, hmatch₂, hbnd₂⟩ := key hgood₁ b₁ hb₁ hxb₁ (.inl hpt₁)
    exact ⟨s₂, hgood₂, refine_trans href₁ href₂, persist_trans hper₁ hper₂, hmatch₂,
      new_match_bound_trans hbnd₁ hbnd₂⟩
  · obtain ⟨hXcl, -, hXne, hYne⟩ := hgood.2.1 b hb
    obtain ⟨y, hy, hpt⟩ : ∃ y ∈ b.UY, b.pt = none ∨ b.pt = some (xstar, y) := by
      rcases hbpt with h | ⟨y, h⟩
      · exact hYne.imp fun y hy => ⟨hy, .inl h⟩
      · exact ⟨y, (hgood.2.2.1 b hb _ _ h).2, .inr h⟩
    obtain ⟨z, hz, hzx⟩ := (infinite_of_nonempty_clopen hXne hXcl).nontrivial.exists_ne xstar
    obtain ⟨s', hgood', href, hper, hmatch, -, hbnd⟩ :=
      exists_splitS hgood hb hpt hxb hy hz hzx N
    exact ⟨s', hgood', href, hper, ⟨y, hmatch⟩, hbnd⟩

/-- Shrink step on the `Y` side, via the `X` step on swapped blocks. -/
private theorem exists_shrinkYS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [T2Space X] [T2Space Y]
    [Countable X] [Countable Y] [PerfectSpace X] [PerfectSpace Y]
    {s : Set (Block X Y)} (hgood : IsGoodS s) (ystar : Y) (N : ℕ) :
    ∃ s' : Set (Block X Y), IsGoodS s' ∧
      (∀ c' ∈ s', ∃ c ∈ s, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY) ∧
      (∀ b ∈ s, ∀ p q, b.pt = some (p, q) → ∃ b' ∈ s', b'.pt = some (p, q)) ∧
      (∃ s_, ∃ b' ∈ s', b'.pt = some (s_, ystar) ∧ b'.bound = N) ∧
      (∀ b' ∈ s', ∀ p q, b'.pt = some (p, q) → b' ∈ s ∨ b'.bound = N) := by
  have hgoodSwap : IsGoodS (Block.swap '' s) := isGoodS_swap hgood
  obtain ⟨t', hgood', href', hper', hmatch', hbnd'⟩ :=
    exists_shrinkXS hgoodSwap ystar N
  obtain ⟨s_, d', hd', hpt', hbN'⟩ := hmatch'
  exact ⟨Block.swap '' t', isGoodS_swap hgood', refine_of_swap href', persist_of_swap hper',
    ⟨s_, Block.swap d', Set.mem_image_of_mem _ hd',
      (Block.swap_pt d' s_ ystar).mpr hpt', hbN'⟩,
    new_match_bound_of_swap hbnd'⟩

/-- Shrink a list of `X`-points with a common bound. -/
private theorem exists_shrink_listXS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [T2Space X] [T2Space Y]
    [Countable X] [Countable Y] [PerfectSpace X] [PerfectSpace Y]
    {s : Set (Block X Y)} (hgood : IsGoodS s) (L : List X) (N : ℕ) :
    ∃ s' : Set (Block X Y), IsGoodS s' ∧
      (∀ c' ∈ s', ∃ c ∈ s, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY) ∧
      (∀ b ∈ s, ∀ p q, b.pt = some (p, q) → ∃ b' ∈ s', b'.pt = some (p, q)) ∧
      (∀ x ∈ L, ∃ y, ∃ b' ∈ s', b'.pt = some (x, y) ∧ b'.bound = N) ∧
      (∀ b' ∈ s', ∀ p q, b'.pt = some (p, q) → b' ∈ s ∨ b'.bound = N) := by
  induction L generalizing s with
  | nil =>
    refine ⟨s, hgood, ?_, ?_, ?_, ?_⟩
    · intro c' hc'
      exact ⟨c', hc', Subset.rfl, Subset.rfl⟩
    · intro b hb p q hpt
      exact ⟨b, hb, hpt⟩
    · intro x hx
      simp only [List.mem_nil_iff] at hx
    · intro b' hb' _ _ _
      exact Or.inl hb'
  | cons x xs IH =>
    obtain ⟨s1, hgood1, href1, hper1, hmatch1, hbnd1⟩ := IH hgood
    obtain ⟨s2, hgood2, href2, hper2, hmatch2, hbnd2⟩ :=
      exists_shrinkXS hgood1 x N
    obtain ⟨y0, b0, hb0, hpt0, hbN0⟩ := hmatch2
    refine ⟨s2, hgood2, refine_trans href1 href2, persist_trans hper1 hper2, ?_,
      new_match_bound_trans hbnd1 hbnd2⟩
    intro y hy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hmem
    · exact ⟨y0, b0, hb0, hpt0, hbN0⟩
    · obtain ⟨t, b1, hb1, hpt1, hbN1⟩ := hmatch1 y hmem
      exact ⟨t, bound_preserveXS hgood1 hper2 hbnd2 hb1 hpt1 hbN1⟩

/-- Shrink a list of `Y`-points with a common bound. -/
private theorem exists_shrink_listYS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [T2Space X] [T2Space Y]
    [Countable X] [Countable Y] [PerfectSpace X] [PerfectSpace Y]
    {s : Set (Block X Y)} (hgood : IsGoodS s) (L : List Y) (N : ℕ) :
    ∃ s' : Set (Block X Y), IsGoodS s' ∧
      (∀ c' ∈ s', ∃ c ∈ s, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY) ∧
      (∀ b ∈ s, ∀ p q, b.pt = some (p, q) → ∃ b' ∈ s', b'.pt = some (p, q)) ∧
      (∀ y ∈ L, ∃ x, ∃ b' ∈ s', b'.pt = some (x, y) ∧ b'.bound = N) ∧
      (∀ b' ∈ s', ∀ p q, b'.pt = some (p, q) → b' ∈ s ∨ b'.bound = N) := by
  induction L generalizing s with
  | nil =>
    refine ⟨s, hgood, ?_, ?_, ?_, ?_⟩
    · intro c' hc'
      exact ⟨c', hc', Subset.rfl, Subset.rfl⟩
    · intro b hb p q hpt
      exact ⟨b, hb, hpt⟩
    · intro y hy
      simp only [List.mem_nil_iff] at hy
    · intro b' hb' _ _ _
      exact Or.inl hb'
  | cons y ys IH =>
    obtain ⟨s1, hgood1, href1, hper1, hmatch1, hbnd1⟩ := IH hgood
    obtain ⟨s2, hgood2, href2, hper2, hmatch2, hbnd2⟩ :=
      exists_shrinkYS hgood1 y N
    obtain ⟨x0, b0, hb0, hpt0, hbN0⟩ := hmatch2
    refine ⟨s2, hgood2, refine_trans href1 href2, persist_trans hper1 hper2, ?_,
      new_match_bound_trans hbnd1 hbnd2⟩
    intro z hz
    rw [List.mem_cons] at hz
    rcases hz with rfl | hmem
    · exact ⟨x0, b0, hb0, hpt0, hbN0⟩
    · obtain ⟨s_, b1, hb1, hpt1, hbN1⟩ := hmatch1 z hmem
      exact ⟨s_, bound_preserveXS hgood1 hper2 hbnd2 hb1 hpt1 hbN1⟩

/-- One full stage: match the first `N+1` points on each side with bound `N`. -/
private theorem exists_stageXS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [T2Space X] [T2Space Y]
    [Countable X] [Countable Y] [PerfectSpace X] [PerfectSpace Y]
    (eX : ℕ → X) (eY : ℕ → Y)
    {s : Set (Block X Y)} (hgood : IsGoodS s) (N : ℕ) :
    ∃ s' : Set (Block X Y), IsGoodS s' ∧
      (∀ c' ∈ s', ∃ c ∈ s, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY) ∧
      (∀ b ∈ s, ∀ p q, b.pt = some (p, q) → ∃ b' ∈ s', b'.pt = some (p, q)) ∧
      (∀ i ≤ N, ∃ y, ∃ b' ∈ s', b'.pt = some (eX i, y) ∧ b'.bound = N) ∧
      (∀ j ≤ N, ∃ x, ∃ b' ∈ s', b'.pt = some (x, eY j) ∧ b'.bound = N) ∧
      (∀ b' ∈ s', ∀ p q, b'.pt = some (p, q) → b' ∈ s ∨ b'.bound = N) := by
  have hLXmem : ∀ i ≤ N, eX i ∈ (List.range (N + 1)).map eX := by
    intro i hi
    rw [List.mem_map]
    exact ⟨i, List.mem_range.mpr (by omega), rfl⟩
  have hLYmem : ∀ j ≤ N, eY j ∈ (List.range (N + 1)).map eY := by
    intro j hj
    rw [List.mem_map]
    exact ⟨j, List.mem_range.mpr (by omega), rfl⟩
  obtain ⟨s1, hgood1, href1, hper1, hmatch1, hbnd1⟩ :=
    exists_shrink_listXS hgood ((List.range (N + 1)).map eX) N
  obtain ⟨s2, hgood2, href2, hper2, hmatch2, hbnd2⟩ :=
    exists_shrink_listYS hgood1 ((List.range (N + 1)).map eY) N
  refine ⟨s2, hgood2, refine_trans href1 href2, persist_trans hper1 hper2, ?_, ?_,
    new_match_bound_trans hbnd1 hbnd2⟩
  · intro i hi
    obtain ⟨t, b1, hb1, hpt1, hbN1⟩ := hmatch1 (eX i) (hLXmem i hi)
    exact ⟨t, bound_preserveXS hgood1 hper2 hbnd2 hb1 hpt1 hbN1⟩
  · intro j hj
    exact hmatch2 (eY j) (hLYmem j hj)

/-- The back-and-forth sequence exists with all stage invariants. -/
private theorem exists_backforth_sequence {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [T2Space X] [T2Space Y]
    [Countable X] [Countable Y] [PerfectSpace X] [PerfectSpace Y]
    [Nonempty X] [Nonempty Y] (eX : ℕ → X) (eY : ℕ → Y) :
    ∃ S : ℕ → Set (Block X Y),
      S 0 = ({⟨Set.univ, Set.univ, none, 0⟩} : Set (Block X Y)) ∧
      (∀ n, IsGoodS (S n)) ∧
      (∀ n, ∀ c' ∈ S (n + 1), ∃ c ∈ S n, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY) ∧
      (∀ n, ∀ b ∈ S n, ∀ p q, b.pt = some (p, q) →
        ∃ b' ∈ S (n + 1), b'.pt = some (p, q)) ∧
      (∀ n, ∀ i ≤ n, ∃ y, ∃ b' ∈ S (n + 1),
        b'.pt = some (eX i, y) ∧ b'.bound = n) ∧
      (∀ n, ∀ j ≤ n, ∃ x, ∃ b' ∈ S (n + 1),
        b'.pt = some (x, eY j) ∧ b'.bound = n) := by
  have hstep : ∀ s : Set (Block X Y), ∀ N : ℕ, ∃ s' : Set (Block X Y),
      (IsGoodS s → IsGoodS s' ∧
        (∀ c' ∈ s', ∃ c ∈ s, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY) ∧
        (∀ b ∈ s, ∀ p q, b.pt = some (p, q) → ∃ b' ∈ s', b'.pt = some (p, q)) ∧
        (∀ i ≤ N, ∃ y, ∃ b' ∈ s', b'.pt = some (eX i, y) ∧ b'.bound = N) ∧
        (∀ j ≤ N, ∃ x, ∃ b' ∈ s', b'.pt = some (x, eY j) ∧ b'.bound = N)) := by
    intro s N
    by_cases hgood : IsGoodS s
    · obtain ⟨s', hgood', href', hper', hmatchX', hmatchY', _⟩ :=
        exists_stageXS eX eY hgood N
      exact ⟨s', fun _ => ⟨hgood', href', hper', hmatchX', hmatchY'⟩⟩
    · exact ⟨s, fun h => absurd h hgood⟩
  choose next hnext using hstep
  let S : ℕ → Set (Block X Y) :=
    Nat.rec ({⟨Set.univ, Set.univ, none, 0⟩} : Set (Block X Y))
      (fun n IH => next IH n)
  have hS0 : S 0 = ({⟨Set.univ, Set.univ, none, 0⟩} : Set (Block X Y)) := rfl
  have hSsucc : ∀ n, S (n + 1) = next (S n) n := fun n => rfl
  have hgoodS : ∀ n, IsGoodS (S n) := by
    intro n
    induction n with
    | zero =>
      rw [hS0]
      exact initial_goodS
    | succ n IH =>
      rw [hSsucc n]
      exact ((hnext (S n) n) IH).1
  refine ⟨S, hS0, hgoodS, ?_, ?_, ?_, ?_⟩
  · intro n c' hc'
    rw [hSsucc n] at hc'
    obtain ⟨_, href, _, _, _⟩ := (hnext (S n) n) (hgoodS n)
    exact href c' hc'
  · intro n b hb p q hpt
    rw [hSsucc n]
    obtain ⟨_, _, hper, _, _⟩ := (hnext (S n) n) (hgoodS n)
    exact hper b hb p q hpt
  · intro n i hi
    rw [hSsucc n]
    obtain ⟨_, _, _, hmatchX, _⟩ := (hnext (S n) n) (hgoodS n)
    exact hmatchX i hi
  · intro n j hj
    rw [hSsucc n]
    obtain ⟨_, _, _, _, hmatchY⟩ := (hnext (S n) n) (hgoodS n)
    exact hmatchY j hj

/-- Matches for a fixed `X`-point agree across stages. -/
private theorem match_unique_acrossXS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : ℕ → Set (Block X Y)} (hgoodS : ∀ n, IsGoodS (S n))
    (hperS : ∀ n, ∀ b ∈ S n, ∀ p q, b.pt = some (p, q) →
      ∃ b' ∈ S (n + 1), b'.pt = some (p, q))
    {x : X} {t1 t2 : Y} {n1 n2 : ℕ} {b1 b2 : Block X Y}
    (h1 : b1 ∈ S n1) (hpt1 : b1.pt = some (x, t1))
    (h2 : b2 ∈ S n2) (hpt2 : b2.pt = some (x, t2)) : t1 = t2 := by
  have hle1 : n1 ≤ Nat.max n1 n2 := Nat.le_max_left n1 n2
  have hle2 : n2 ≤ Nat.max n1 n2 := Nat.le_max_right n1 n2
  obtain ⟨b1', hb1', hpt1'⟩ :=
    persist_le_of_step S hperS n1 (Nat.max n1 n2) hle1 b1 h1 x t1 hpt1
  obtain ⟨b2', hb2', hpt2'⟩ :=
    persist_le_of_step S hperS n2 (Nat.max n1 n2) hle2 b2 h2 x t2 hpt2
  exact matched_unique_XS (hgoodS (Nat.max n1 n2)) hb1' hpt1' hb2' hpt2'

/-- Matches for a fixed `Y`-point agree across stages. -/
private theorem match_unique_acrossYS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : ℕ → Set (Block X Y)} (hgoodS : ∀ n, IsGoodS (S n))
    (hperS : ∀ n, ∀ b ∈ S n, ∀ p q, b.pt = some (p, q) →
      ∃ b' ∈ S (n + 1), b'.pt = some (p, q))
    {y : Y} {s1 s2 : X} {n1 n2 : ℕ} {b1 b2 : Block X Y}
    (h1 : b1 ∈ S n1) (hpt1 : b1.pt = some (s1, y))
    (h2 : b2 ∈ S n2) (hpt2 : b2.pt = some (s2, y)) : s1 = s2 := by
  have hle1 : n1 ≤ Nat.max n1 n2 := Nat.le_max_left n1 n2
  have hle2 : n2 ≤ Nat.max n1 n2 := Nat.le_max_right n1 n2
  obtain ⟨b1', hb1', hpt1'⟩ :=
    persist_le_of_step S hperS n1 (Nat.max n1 n2) hle1 b1 h1 s1 y hpt1
  obtain ⟨b2', hb2', hpt2'⟩ :=
    persist_le_of_step S hperS n2 (Nat.max n1 n2) hle2 b2 h2 s2 y hpt2
  exact matched_unique_YS (hgoodS (Nat.max n1 n2)) hb1' hpt1' hb2' hpt2'

/-- A matched `Y`-point lies in the `Y`-side of any `X`-block containing its `X`-point. -/
private theorem match_memXS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : ℕ → Set (Block X Y)} (hgoodS : ∀ n, IsGoodS (S n))
    (hrefS : ∀ n, ∀ c' ∈ S (n + 1), ∃ c ∈ S n, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY)
    (hperS : ∀ n, ∀ b ∈ S n, ∀ p q, b.pt = some (p, q) →
      ∃ b' ∈ S (n + 1), b'.pt = some (p, q))
    {k j : ℕ} {b b0 : Block X Y} (hb : b ∈ S k) {x' : X} (hx' : x' ∈ b.UX)
    (hb0 : b0 ∈ S j) {y' : Y} (hpt0 : b0.pt = some (x', y')) : y' ∈ b.UY := by
  have hleKk : k ≤ Nat.max k j := Nat.le_max_left k j
  have hleKj : j ≤ Nat.max k j := Nat.le_max_right k j
  obtain ⟨b1, hb1, hpt1⟩ :=
    persist_le_of_step S hperS j (Nat.max k j) hleKj b0 hb0 x' y' hpt0
  obtain ⟨c, hc, hX, hY⟩ :=
    refine_le_of_step S hrefS k (Nat.max k j) hleKk b1 hb1
  have hx1 : x' ∈ b1.UX := (hgoodS (Nat.max k j)).2.2.1 b1 hb1 x' y' hpt1 |>.1
  have hxc : x' ∈ c.UX := hX hx1
  have hceq : c = b := unique_block_XS (hgoodS k) hc hxc hb hx'
  have hy1 : y' ∈ b1.UY := (hgoodS (Nat.max k j)).2.2.1 b1 hb1 x' y' hpt1 |>.2
  have hy : y' ∈ c.UY := hY hy1
  rw [hceq] at hy
  exact hy

/-- A matched `X`-point lies in the `X`-side of any `Y`-block containing its `Y`-point. -/
private theorem match_memYS {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : ℕ → Set (Block X Y)} (hgoodS : ∀ n, IsGoodS (S n))
    (hrefS : ∀ n, ∀ c' ∈ S (n + 1), ∃ c ∈ S n, c'.UX ⊆ c.UX ∧ c'.UY ⊆ c.UY)
    (hperS : ∀ n, ∀ b ∈ S n, ∀ p q, b.pt = some (p, q) →
      ∃ b' ∈ S (n + 1), b'.pt = some (p, q))
    {k j : ℕ} {b b0 : Block X Y} (hb : b ∈ S k) {y' : Y} (hy' : y' ∈ b.UY)
    (hb0 : b0 ∈ S j) {x' : X} (hpt0 : b0.pt = some (x', y')) : x' ∈ b.UX := by
  have hleKk : k ≤ Nat.max k j := Nat.le_max_left k j
  have hleKj : j ≤ Nat.max k j := Nat.le_max_right k j
  obtain ⟨b1, hb1, hpt1⟩ :=
    persist_le_of_step S hperS j (Nat.max k j) hleKj b0 hb0 x' y' hpt0
  obtain ⟨c, hc, hX, hY⟩ :=
    refine_le_of_step S hrefS k (Nat.max k j) hleKk b1 hb1
  have hy1 : y' ∈ b1.UY := (hgoodS (Nat.max k j)).2.2.1 b1 hb1 x' y' hpt1 |>.2
  have hyc : y' ∈ c.UY := hY hy1
  have hceq : c = b := unique_block_YS (hgoodS k) hc hyc hb hy'
  have hx1 : x' ∈ b1.UX := (hgoodS (Nat.max k j)).2.2.1 b1 hb1 x' y' hpt1 |>.1
  have hx : x' ∈ c.UX := hX hx1
  rw [hceq] at hx
  exact hx

/-- For every `ε > 0` and every `m`, some `N ≥ m` has `1 / (N + 1) < ε`. -/
private theorem exists_ge_one_div_lt {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ N : ℕ, m ≤ N ∧ 1 / ((N + 1 : ℕ) : ℝ) < ε := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    ((eventually_ge_atTop m).and
      ((tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 ε hε)).exists

/--
Every nonempty countable metrizable space with no isolated points is homeomorphic to Q.
Source: W. Sierpinski, Sur une propriete topologique, Fund. Math. 1 (1920), 11-16, DOI
10.4064/FM-1-1-11-16.

Proves `Wanted` entry `sierpinski_rationals_characterization`.
-/
theorem sierpinski_rationals_characterization
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [PerfectSpace X] [Countable X] [Nonempty X] :
    Nonempty (X ≃ₜ ℚ) := by
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have : PerfectSpace ℚ := perfectSpace_rat
  obtain ⟨eX, heX⟩ := exists_surjective_nat X
  obtain ⟨eY, heY⟩ := exists_surjective_nat ℚ
  obtain ⟨S, hS0, hgoodS, hrefS, hperS, hmatchXS, hmatchYS⟩ :=
    exists_backforth_sequence (X := X) (Y := ℚ) eX eY
  have hXex : ∀ x : X, ∃ y : ℚ, ∃ n, ∃ b ∈ S n, b.pt = some (x, y) := by
    intro x
    obtain ⟨m, hm⟩ := heX x
    obtain ⟨y, b', hb', hpt', _⟩ := hmatchXS m m le_rfl
    rw [hm] at hpt'
    exact ⟨y, m + 1, b', hb', hpt'⟩
  have hYex : ∀ y : ℚ, ∃ x : X, ∃ n, ∃ b ∈ S n, b.pt = some (x, y) := by
    intro y
    obtain ⟨m, hm⟩ := heY y
    obtain ⟨x, b', hb', hpt', _⟩ := hmatchYS m m le_rfl
    rw [hm] at hpt'
    exact ⟨x, m + 1, b', hb', hpt'⟩
  have hXuniq : ∀ x y1 y2, (∃ n1, ∃ b1 ∈ S n1, b1.pt = some (x, y1)) →
      (∃ n2, ∃ b2 ∈ S n2, b2.pt = some (x, y2)) → y1 = y2 := by
    intro x y1 y2 h1 h2
    obtain ⟨n1, b1, hb1, hpt1⟩ := h1
    obtain ⟨n2, b2, hb2, hpt2⟩ := h2
    exact match_unique_acrossXS hgoodS hperS hb1 hpt1 hb2 hpt2
  have hYuniq : ∀ y x1 x2, (∃ n1, ∃ b1 ∈ S n1, b1.pt = some (x1, y)) →
      (∃ n2, ∃ b2 ∈ S n2, b2.pt = some (x2, y)) → x1 = x2 := by
    intro y x1 x2 h1 h2
    obtain ⟨n1, b1, hb1, hpt1⟩ := h1
    obtain ⟨n2, b2, hb2, hpt2⟩ := h2
    exact match_unique_acrossYS hgoodS hperS hb1 hpt1 hb2 hpt2
  choose f hf using hXex
  choose g hg using hYex
  have hgf : ∀ x, g (f x) = x := by
    intro x
    obtain ⟨n1, b1, hb1, hpt1⟩ := hf x
    obtain ⟨n2, b2, hb2, hpt2⟩ := hg (f x)
    exact (match_unique_acrossYS hgoodS hperS hb1 hpt1 hb2 hpt2).symm
  have hfg : ∀ y, f (g y) = y := by
    intro y
    obtain ⟨n1, b1, hb1, hpt1⟩ := hg y
    obtain ⟨n2, b2, hb2, hpt2⟩ := hf (g y)
    exact (match_unique_acrossXS hgoodS hperS hb1 hpt1 hb2 hpt2).symm
  have hcont_f : Continuous f := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨m, hm⟩ := heX x
    obtain ⟨N, hmN, hNε⟩ := exists_ge_one_div_lt hε m
    obtain ⟨y0, b, hb, hpt, hbN⟩ := hmatchXS N m hmN
    rw [hm] at hpt
    have hy0 : y0 = f x :=
      hXuniq x y0 (f x) ⟨N + 1, b, hb, hpt⟩ (hf x)
    subst hy0
    have hbound := (hgoodS (N + 1)).2.2.2.2.2 b hb x (f x) N hpt hbN
    obtain ⟨hXball, hYball⟩ := hbound
    have hopen : IsOpen b.UX := ((hgoodS (N + 1)).2.1 b hb).1.isOpen
    have hxU : x ∈ b.UX := ((hgoodS (N + 1)).2.2.1 b hb x (f x) hpt).1
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hxU)
    refine ⟨δ, hδpos, ?_⟩
    intro x' hx'
    have hx'U : x' ∈ b.UX := hδsub (Metric.mem_ball.mpr hx')
    obtain ⟨j, b0, hb0, hpt0⟩ := hf x'
    have hy' : f x' ∈ b.UY := match_memXS hgoodS hrefS hperS hb hx'U hb0 hpt0
    have hmem : f x' ∈ Metric.ball (f x) (1 / ((N + 1 : ℕ) : ℝ)) := hYball hy'
    have hdist : dist (f x') (f x) < 1 / ((N + 1 : ℕ) : ℝ) :=
      Metric.mem_ball.mp hmem
    exact lt_trans hdist hNε
  have hcont_g : Continuous g := by
    rw [Metric.continuous_iff]
    intro y ε hε
    obtain ⟨m, hm⟩ := heY y
    obtain ⟨N, hmN, hNε⟩ := exists_ge_one_div_lt hε m
    obtain ⟨x0, b, hb, hpt, hbN⟩ := hmatchYS N m hmN
    rw [hm] at hpt
    have hx0 : x0 = g y :=
      hYuniq y x0 (g y) ⟨N + 1, b, hb, hpt⟩ (hg y)
    subst hx0
    have hbound := (hgoodS (N + 1)).2.2.2.2.2 b hb (g y) y N hpt hbN
    obtain ⟨hXball, hYball⟩ := hbound
    have hopen : IsOpen b.UY := ((hgoodS (N + 1)).2.1 b hb).2.1.isOpen
    have hyU : y ∈ b.UY := ((hgoodS (N + 1)).2.2.1 b hb (g y) y hpt).2
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hyU)
    refine ⟨δ, hδpos, ?_⟩
    intro y' hy'
    have hy'U : y' ∈ b.UY := hδsub (Metric.mem_ball.mpr hy')
    obtain ⟨j, b0, hb0, hpt0⟩ := hg y'
    have hx' : g y' ∈ b.UX := match_memYS hgoodS hrefS hperS hb hy'U hb0 hpt0
    have hmem : g y' ∈ Metric.ball (g y) (1 / ((N + 1 : ℕ) : ℝ)) := hXball hx'
    have hdist : dist (g y') (g y) < 1 / ((N + 1 : ℕ) : ℝ) :=
      Metric.mem_ball.mp hmem
    exact lt_trans hdist hNε
  let e : X ≃ ℚ := ⟨f, g, hgf, hfg⟩
  exact ⟨⟨e, hcont_f, hcont_g⟩⟩

end MathlibExt.Topology.DescriptiveSetTheory.RationalsCharacterizationWanted
end
end
