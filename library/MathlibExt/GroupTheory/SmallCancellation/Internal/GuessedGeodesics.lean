/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SmallCancellation.Internal.ConeOff
public import MathlibExt.GroupTheory.SmallCancellation.Internal.QuasiConvex

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.SmallCancellation.Internal.ConeWalks

/-!
# Guessed geodesics of the cone-off

This file defines guessed geodesics between base points of the cone-off (`GSpace.gu`), with a
parameter `L`. For the bounds below, the axes satisfy `GSpace.AxGeo` and
`L = dep δ Q i₀ = 4 Q + 18 δ + 2 + 2 ^ i₀`. The file proves that every vertex of the guessed
geodesic from `x` to `y` is within `12 · 2 ^ i₀` of the one from `x` to `w` or of the one from `w`
to `y`, for every base point `w` (`GSpace.gu_thin`), and within `13 · 2 ^ i₀ (m + 1) + 7` of every
path from `x` to `y` of length at most `2 ^ m` (`GSpace.gu_log`).

## References

* B. H. Bowditch, *Intersection numbers and the hyperbolicity of the curve complex*, J. reine angew.
  Math. 598 (2006)
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

namespace GSpace
variable {δ : ℕ} (S : GSpace Γ δ)
variable {S} {Y : Set S.V} {Q : ℕ}

/-- Axes are nonempty. -/
theorem axes_ne {x₀ : S.V} {Rel : Set Γ} {Y : Set S.V} (hY : Y ∈ S.axes x₀ Rel) : Y.Nonempty := by
  obtain ⟨g, R, -, rfl⟩ := hY
  exact (Set.range_nonempty _).image _

/-- The hypotheses on the axes: they are `Q`-quasi-convex, two points that are both within
`9 Q + 46 δ + 5` of each of two different axes are within `B` of each other, and `i₀` is a level
with `1 ≤ i₀ < r₀` and `16 (B + 5 (4 Q + 20 δ + 2) + 2) ≤ 2 ^ i₀`. -/
structure AxGeo (S : GSpace Γ δ) (x₀ : S.V) (Rel : Set Γ) (r₀ Q B i₀ : ℕ) : Prop where
  one : 1 ≤ i₀
  le : i₀ < r₀
  qc : ∀ Y ∈ S.axes x₀ Rel, S.QConvex Y Q
  ov : ∀ Y ∈ S.axes x₀ Rel, ∀ Y' ∈ S.axes x₀ Rel, Y ≠ Y' → ∀ p q : S.V,
    (∃ y ∈ Y, S.d p y ≤ 9 * Q + 46 * δ + 5) → (∃ y ∈ Y, S.d q y ≤ 9 * Q + 46 * δ + 5) →
    (∃ y ∈ Y', S.d p y ≤ 9 * Q + 46 * δ + 5) → (∃ y ∈ Y', S.d q y ≤ 9 * Q + 46 * δ + 5) →
    S.d p q ≤ B
  big : 16 * (B + 5 * (4 * Q + 20 * δ + 2) + 2) ≤ 2 ^ i₀

/-- The guessed geodesic between base points `x` and `y`, as a predicate on raw vertices. A base
point `q` must be between `x` and `y`, with projection to each axis within `L` of that of `x` or
`y`. A raw cone point `(Y, y', i)` must have `i ≥ i₀`, `y'` within `2 ^ i` of the projection of `x`
or `y` on `Y`, and `2 ^ i` at most `8` times the distance between these projections. Apices are
excluded. That `Y` is an axis, `y' ∈ Y` and `1 ≤ i ≤ r₀` is checked by `CVvalid`, not `gu`. -/
def gu (S : GSpace Γ δ) (x₀ : S.V) (Rel : Set Γ) (i₀ L : ℕ) (x y : S.V) : S.CVraw → Prop
  | .base q => S.d x q + S.d q y = S.d x y ∧ ∀ Y ∈ S.axes x₀ Rel,
      S.d (S.pr Y q) (S.pr Y x) ≤ L ∨ S.d (S.pr Y q) (S.pr Y y) ≤ L
  | .cone Y y' i => i₀ ≤ i ∧ 2 ^ i ≤ 8 * S.d (S.pr Y x) (S.pr Y y) ∧
      (S.d (S.pr Y x) y' ≤ 2 ^ i ∨ S.d (S.pr Y y) y' ≤ 2 ^ i)
  | .apex _ => False

/-- The guessed geodesic does not depend on the order of its ends. -/
theorem gu_symm {x₀ : S.V} {Rel : Set Γ} {i₀ L : ℕ} {x y : S.V} {v : S.CVraw}
    (h : S.gu x₀ Rel i₀ L x y v) : S.gu x₀ Rel i₀ L y x v := by
  cases v with
  | base q =>
    refine ⟨?_, fun Y hY => (h.2 Y hY).symm⟩
    have := h.1
    have := S.d_comm x q; have := S.d_comm q y; have := S.d_comm x y
    omega
  | cone Y y' i =>
    refine ⟨h.1, ?_, h.2.2.symm⟩
    rw [S.d_comm]; exact h.2.1
  | apex _ => exact h

section Guess
variable {x₀ : S.V} {Rel : Set Γ} {r₀ B i₀ : ℕ}

/-- The number `L` used in the guessed geodesics. -/
abbrev dep (δ Q i₀ : ℕ) : ℕ := 4 * Q + 18 * δ + 2 + 2 ^ i₀

/-- For axes as in `AxGeo`, a point `q` between `x` and `w` is within `7 · 2 ^ i₀` of the guessed
geodesic from `x` to `w`, or its projection to some axis is farther than `5 · 2 ^ i₀` from the
projections of `x` and of `w`. -/
theorem gu_near (G : AxGeo S x₀ Rel r₀ Q B i₀) (x w q : S.V)
    (hq : S.d x q + S.d q w = S.d x w) :
    (∃ v : {v // S.CVvalid x₀ Rel r₀ v}, S.gu x₀ Rel i₀ (dep δ Q i₀) x w v.1 ∧
      (S.coneGraph x₀ Rel r₀).dist ⟨.base q, trivial⟩ v ≤ 7 * 2 ^ i₀) ∨
    ∃ Y ∈ S.axes x₀ Rel, 5 * 2 ^ i₀ < S.d (S.pr Y q) (S.pr Y x) ∧
      5 * 2 ^ i₀ < S.d (S.pr Y q) (S.pr Y w) := by
  have hr₀ : 1 ≤ r₀ := by have := G.one; have := G.le; omega
  have hbig := G.big
  have hi : i₀ < 2 ^ i₀ := Nat.lt_two_pow_self
  have hdep : dep δ Q i₀ = 4 * Q + 18 * δ + 2 + 2 ^ i₀ := rfl
  by_cases hL : S.gu x₀ Rel i₀ (dep δ Q i₀) x w (.base q)
  · left; exact ⟨⟨.base q, trivial⟩, hL, by rw [SimpleGraph.dist_self]; omega⟩
  · have : ∃ Y ∈ S.axes x₀ Rel, dep δ Q i₀ < S.d (S.pr Y q) (S.pr Y x) ∧
        dep δ Q i₀ < S.d (S.pr Y q) (S.pr Y w) := by
      by_contra hno
      push Not at hno
      apply hL
      refine ⟨hq, fun Y hY => ?_⟩
      by_cases h : S.d (S.pr Y q) (S.pr Y x) ≤ dep δ Q i₀
      · exact Or.inl h
      · exact Or.inr (hno Y hY (by omega))
    obtain ⟨Y, hY, h1, h2⟩ := this
    have hne := axes_ne hY
    obtain ⟨d1, d2⟩ := pr_deep hne (G.qc Y hY) x w q hq (by omega) (by omega)
    by_cases h3 : 5 * 2 ^ i₀ < S.d (S.pr Y q) (S.pr Y x)
    · by_cases h4 : 5 * 2 ^ i₀ < S.d (S.pr Y q) (S.pr Y w)
      · right; exact ⟨Y, hY, h3, h4⟩
      · left
        have hv : S.CVvalid x₀ Rel r₀ (.cone Y (S.pr Y w) i₀) := ⟨hY, pr_mem hne w, G.one, G.le.le⟩
        refine ⟨⟨_, hv⟩, ⟨le_rfl, by omega, Or.inr (by rw [S.d_self]; omega)⟩, ?_⟩
        have := cd_cone_base hr₀ hv q
        rw [SimpleGraph.dist_comm] at this
        have t := S.d_tri (S.pr Y w) (S.pr Y q) q
        have c1 := S.d_comm (S.pr Y w) (S.pr Y q)
        have c2 := S.d_comm (S.pr Y q) q
        omega
    · left
      have hv : S.CVvalid x₀ Rel r₀ (.cone Y (S.pr Y x) i₀) := ⟨hY, pr_mem hne x, G.one, G.le.le⟩
      refine ⟨⟨_, hv⟩, ⟨le_rfl, by omega, Or.inl (by rw [S.d_self]; omega)⟩, ?_⟩
      have := cd_cone_base hr₀ hv q
      rw [SimpleGraph.dist_comm] at this
      have t := S.d_tri (S.pr Y x) (S.pr Y q) q
      have c1 := S.d_comm (S.pr Y x) (S.pr Y q)
      have c2 := S.d_comm (S.pr Y q) q
      omega

/-- For axes as in `AxGeo`, if the projections of `x` and `w` to an axis are at distance at least
`2 ^ i₀ / 16`, the projection of `x` is within `8 · 2 ^ i₀` of the guessed geodesic from `x` to
`w`. -/
private theorem gu_pr (G : AxGeo S x₀ Rel r₀ Q B i₀) (x w : S.V) {Y : Set S.V}
    (hY : Y ∈ S.axes x₀ Rel) (hfar : 2 ^ i₀ ≤ 16 * S.d (S.pr Y x) (S.pr Y w)) :
    ∃ v : {v // S.CVvalid x₀ Rel r₀ v}, S.gu x₀ Rel i₀ (dep δ Q i₀) x w v.1 ∧
      (S.coneGraph x₀ Rel r₀).dist ⟨.base (S.pr Y x), trivial⟩ v ≤ 8 * 2 ^ i₀ := by
  have hr₀ : 1 ≤ r₀ := by have := G.one; have := G.le; omega
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have hbig := G.big
  have hne := axes_ne hY
  have hf := pr_formula hne (G.qc Y hY) x w (by omega)
  obtain ⟨q, hq1, hq2, hq3⟩ := pr_near hne (G.qc Y hY) x w (by omega) (by omega)
  rcases gu_near G x w q hq1 with ⟨v, hv, hd⟩ | ⟨Y', hY', h1, h2⟩
  · refine ⟨v, hv, ?_⟩
    have t := hc.dist_triangle (u := (⟨.base (S.pr Y x), trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
      (v := ⟨.base q, trivial⟩) (w := v)
    have h := cd_base (x₀ := x₀) (Rel := Rel) hr₀ (S.pr Y x) q
    have c := S.d_comm (S.pr Y x) q
    omega
  · exfalso
    have hne' := axes_ne hY'
    by_cases hYY : Y' = Y
    · subst hYY
      have t1 := S.d_tri (S.pr Y' q) q (S.pr Y' x)
      have m := pr_min hne' q _ (pr_mem hne' x)
      have c2 := S.d_comm (S.pr Y' q) q
      omega
    · -- both axes run along the geodesic from `q` to `w`
      have c1 := S.d_comm (S.pr Y w) w
      have c2 := S.d_comm (S.pr Y' w) w
      have c3 := S.d_comm w q
      have m := pr_min hne q _ (pr_mem hne x)
      have t1 := S.d_tri (S.pr Y x) q (S.pr Y q)
      have t2 := S.d_tri (S.pr Y x) (S.pr Y q) (S.pr Y w)
      have c4 := S.d_comm (S.pr Y x) q
      have c5 := S.d_comm (S.pr Y w) (S.pr Y q)
      have c6 := S.d_comm (S.pr Y' w) (S.pr Y' q)
      have hfY : 4 * Q + 18 * δ + 2 + B + 1 + (4 * Q + 20 * δ + 2) < S.d (S.pr Y w) (S.pr Y q) := by
        omega
      have hfY' : 4 * Q + 18 * δ + 2 + B + 1 + (4 * Q + 20 * δ + 2) <
          S.d (S.pr Y' w) (S.pr Y' q) := by omega
      obtain ⟨d1, -⟩ := pr_deep hne' (G.qc Y' hY') x w q hq1 (by omega) (by omega)
      have e2 := pr_formula hne (G.qc Y hY) w q (by omega)
      have e3 := pr_formula hne' (G.qc Y' hY') w q (by omega)
      obtain ⟨q₂, hq₂1, hq₂2, hq₂3⟩ := pr_near hne (G.qc Y hY) w q (by omega) (by omega)
      obtain ⟨q₃, hq₃1, hq₃2, hq₃3⟩ := pr_near hne' (G.qc Y' hY') w q (by omega) (by omega)
      have c7 := S.d_comm q₂ q
      have c8 := S.d_comm q₃ q
      obtain ⟨m₂, hm₂1, hm₂2⟩ := S.d_geod q q₂ (B + 1) (by omega)
      obtain ⟨m₃, hm₃1, hm₃2⟩ := S.d_geod q q₃ (B + 1) (by omega)
      obtain ⟨y₂, hy₂, hy₂'⟩ := between_near (G.qc Y hY) q m₂ q₂ (S.pr Y x) (S.pr Y w)
        (4 * Q + 20 * δ + 2) (pr_mem hne x) (pr_mem hne w) (by omega) hq₂3 (by omega)
      obtain ⟨y₃, hy₃, hy₃'⟩ := between_near (G.qc Y' hY') q m₃ q₃ (S.pr Y' q) (S.pr Y' w)
        (4 * Q + 20 * δ + 2) (pr_mem hne' q) (pr_mem hne' w) (by omega) hq₃3 (by omega)
      -- the two points at distance `B + 1` from `q` are close
      have f := S.hyp m₂ m₃ q w
      have c9 := S.d_comm m₂ q
      have c10 := S.d_comm m₃ q
      have t3 := S.d_tri m₂ q₂ w
      have t4 := S.d_tri m₃ q₃ w
      have c11 := S.d_comm q₂ w
      have c12 := S.d_comm q₃ w
      have hclose : S.d m₂ m₃ ≤ 2 * δ := by
        simp only [max_def] at f
        split_ifs at f <;> omega
      have t5 := S.d_tri m₂ m₃ y₃
      have := G.ov Y hY Y' hY' (Ne.symm hYY) q m₂ ⟨S.pr Y x, pr_mem hne x, by omega⟩
        ⟨y₂, hy₂, by omega⟩ ⟨S.pr Y' q, pr_mem hne' q, by omega⟩ ⟨y₃, hy₃, by omega⟩
      omega

/-- **Guessed geodesics form thin triangles**: for axes as in `AxGeo`, every vertex of the guessed
geodesic from `x` to `y` is within `12 · 2 ^ i₀` of the guessed geodesic from `x` to `w` or from `w`
to `y`. -/
theorem gu_thin (G : AxGeo S x₀ Rel r₀ Q B i₀) (x y w : S.V) (v : {v // S.CVvalid x₀ Rel r₀ v})
    (hv : S.gu x₀ Rel i₀ (dep δ Q i₀) x y v.1) :
    ∃ v' : {v // S.CVvalid x₀ Rel r₀ v}, (S.gu x₀ Rel i₀ (dep δ Q i₀) x w v'.1 ∨
      S.gu x₀ Rel i₀ (dep δ Q i₀) w y v'.1) ∧
      (S.coneGraph x₀ Rel r₀).dist v v' ≤ 12 * 2 ^ i₀ := by
  have hr₀ : 1 ≤ r₀ := by have := G.one; have := G.le; omega
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have hbig := G.big
  have hone := G.one
  have hi : i₀ < 2 ^ i₀ := Nat.lt_two_pow_self
  have hdep : dep δ Q i₀ = 4 * Q + 18 * δ + 2 + 2 ^ i₀ := rfl
  -- it is enough to treat the half of `x`
  have half : ∀ x y : S.V, S.gu x₀ Rel i₀ (dep δ Q i₀) x y v.1 →
      (match v.1 with
        | .base q => 2 * S.d x q + S.d y w ≤ S.d x y + S.d x w
        | .cone Y y' i => S.d (S.pr Y x) y' ≤ 2 ^ i
        | .apex _ => True) →
      ∃ v' : {v // S.CVvalid x₀ Rel r₀ v}, (S.gu x₀ Rel i₀ (dep δ Q i₀) x w v'.1 ∨
        S.gu x₀ Rel i₀ (dep δ Q i₀) w y v'.1) ∧
        (S.coneGraph x₀ Rel r₀).dist v v' ≤ 12 * 2 ^ i₀ := by
    clear hv
    intro x y hv hside
    obtain ⟨vr, hval⟩ := v
    cases vr with
    | apex _ => exact hv.elim
    | base q =>
      change 2 * S.d x q + S.d y w ≤ S.d x y + S.d x w at hside
      obtain ⟨hq, hdeep⟩ := hv
      have tr := S.d_tri x w y
      have c0 := S.d_comm w y
      obtain ⟨q', hq'1, hq'2⟩ := S.d_geod x w (S.d x q) (by omega)
      have hqq := S.tripod_thin x y w q q' (S.d x q) hq (by omega) rfl hq'1 hside
      rcases gu_near G x w q' (by omega) with ⟨v, hv, hd⟩ | ⟨Y, hY, h1, h2⟩
      · refine ⟨v, Or.inl hv, ?_⟩
        have t := hc.dist_triangle (u := (⟨.base q, hval⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
          (v := ⟨.base q', trivial⟩) (w := v)
        have h := cd_base (x₀ := x₀) (Rel := Rel) hr₀ q q'
        omega
      · -- `q'` is very deep: `y` leaves the axis near `q`
        have hne := axes_ne hY
        obtain ⟨d1, -⟩ := pr_deep hne (G.qc Y hY) x w q' (by omega) (by omega) (by omega)
        have l1 := pr_lip hne (G.qc Y hY) q q'
        have t1 := S.d_tri (S.pr Y q') (S.pr Y q) (S.pr Y x)
        have t2 := S.d_tri (S.pr Y q') (S.pr Y q) (S.pr Y y)
        have t3 := S.d_tri (S.pr Y q') (S.pr Y y) (S.pr Y w)
        have c1 := S.d_comm (S.pr Y q') (S.pr Y q)
        have c2 := S.d_comm (S.pr Y w) (S.pr Y y)
        have hy : S.d (S.pr Y q) (S.pr Y y) ≤ dep δ Q i₀ := by
          rcases hdeep Y hY with h | h
          · omega
          · exact h
        have hv' : S.CVvalid x₀ Rel r₀ (.cone Y (S.pr Y y) i₀) :=
          ⟨hY, pr_mem hne y, G.one, G.le.le⟩
        refine ⟨⟨_, hv'⟩, Or.inr ⟨le_rfl, by omega, Or.inr (by rw [S.d_self]; omega)⟩, ?_⟩
        have h := cd_cone_base hr₀ hv' q
        rw [SimpleGraph.dist_comm] at h
        have t4 := S.d_tri (S.pr Y y) (S.pr Y q) q
        have m := pr_min hne q _ (pr_mem hne q')
        have t5 := S.d_tri q q' (S.pr Y q')
        have c3 := S.d_comm (S.pr Y y) (S.pr Y q)
        have c4 := S.d_comm (S.pr Y q) q
        omega
    | cone Y y' i =>
      change S.d (S.pr Y x) y' ≤ 2 ^ i at hside
      obtain ⟨hi₀, hab, -⟩ := hv
      have hY := hval.1
      have hne := axes_ne hY
      have hir := hval.2.2.2
      have tri := S.d_tri (S.pr Y x) (S.pr Y w) (S.pr Y y)
      have hpow : 2 ^ i₀ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi₀
      by_cases hcase : 2 ^ i ≤ 16 * S.d (S.pr Y x) (S.pr Y w)
      · -- compare with the guessed geodesic from `x` to `w`
        rcases Nat.eq_or_lt_of_le hi₀ with h | h
        · subst h
          obtain ⟨v', hv', hd⟩ := gu_pr G x w hY hcase
          refine ⟨v', Or.inl hv', ?_⟩
          have h1 := cd_cone_base hr₀ hval (S.pr Y x)
          have t := hc.dist_triangle
            (u := (⟨.cone Y y' i₀, hval⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
            (v := ⟨.base (S.pr Y x), trivial⟩) (w := v')
          have c := S.d_comm y' (S.pr Y x)
          omega
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          have hv' : S.CVvalid x₀ Rel r₀ (.cone Y (S.pr Y x) j) :=
            ⟨hY, pr_mem hne x, by omega, by omega⟩
          have hv'' : S.CVvalid x₀ Rel r₀ (.cone Y (S.pr Y x) (j + 1)) :=
            ⟨hY, pr_mem hne x, by omega, by omega⟩
          refine ⟨⟨_, hv'⟩, Or.inl ⟨by omega, by rw [pow_succ] at hcase; omega,
            Or.inl (by rw [S.d_self]; omega)⟩, ?_⟩
          have h1 := cd_cone_cone hr₀ hval hv'' 0 (by rw [S.d_comm]; exact hside)
          have h2 := S.cone_up hr₀ Y (S.pr Y x) j hv' (j + 1) hv'' (by omega)
          rw [SimpleGraph.dist_comm] at h2
          have t := hc.dist_triangle
            (u := (⟨.cone Y y' (j + 1), hval⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
            (v := ⟨_, hv''⟩) (w := ⟨_, hv'⟩)
          omega
      · -- compare with the guessed geodesic from `w` to `y`
        have hcb : 2 ^ i ≤ 16 * S.d (S.pr Y w) (S.pr Y y) := by omega
        have hy'c : S.d y' (S.pr Y w) ≤ 2 ^ (i + 1) := by
          have t := S.d_tri y' (S.pr Y x) (S.pr Y w)
          have c := S.d_comm y' (S.pr Y x)
          rw [pow_succ]; omega
        rcases Nat.eq_or_lt_of_le hi₀ with h | h
        · subst h
          obtain ⟨v', hv', hd⟩ := gu_pr G w y hY hcb
          refine ⟨v', Or.inr hv', ?_⟩
          have h1 := cd_cone_base hr₀ hval (S.pr Y w)
          have t := hc.dist_triangle
            (u := (⟨.cone Y y' i₀, hval⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
            (v := ⟨.base (S.pr Y w), trivial⟩) (w := v')
          rw [pow_succ] at hy'c
          omega
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          have hv' : S.CVvalid x₀ Rel r₀ (.cone Y (S.pr Y w) j) :=
            ⟨hY, pr_mem hne w, by omega, by omega⟩
          have hv'' : S.CVvalid x₀ Rel r₀ (.cone Y (S.pr Y w) (j + 1)) :=
            ⟨hY, pr_mem hne w, by omega, by omega⟩
          refine ⟨⟨_, hv'⟩, Or.inr ⟨by omega, by rw [pow_succ] at hcb; omega,
            Or.inl (by rw [S.d_self]; omega)⟩, ?_⟩
          have h1 := cd_cone_cone hr₀ hval hv'' 1 hy'c
          have h2 := S.cone_up hr₀ Y (S.pr Y w) j hv' (j + 1) hv'' (by omega)
          rw [SimpleGraph.dist_comm] at h2
          have t := hc.dist_triangle
            (u := (⟨.cone Y y' (j + 1), hval⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
            (v := ⟨_, hv''⟩) (w := ⟨_, hv'⟩)
          omega
  -- choose the side
  have side : (match v.1 with
        | .base q => 2 * S.d x q + S.d y w ≤ S.d x y + S.d x w
        | .cone Y y' i => S.d (S.pr Y x) y' ≤ 2 ^ i
        | .apex _ => True) ∨ (match v.1 with
        | .base q => 2 * S.d y q + S.d x w ≤ S.d y x + S.d y w
        | .cone Y y' i => S.d (S.pr Y y) y' ≤ 2 ^ i
        | .apex _ => True) := by
    obtain ⟨vr, hval⟩ := v
    cases vr with
    | apex _ => exact Or.inl trivial
    | base q =>
      have := hv.1
      have := S.d_comm q y
      have := S.d_comm x y
      change _ ≤ _ ∨ _ ≤ _
      omega
    | cone Y y' i => exact hv.2.2
  rcases side with h | h
  · exact half x y hv h
  · obtain ⟨v', hv', hd⟩ := half y x (gu_symm hv) h
    exact ⟨v', hv'.symm.imp gu_symm gu_symm, hd⟩

end Guess

end GSpace

namespace GSpace
variable {δ : ℕ} {S : GSpace Γ δ} {x₀ : S.V} {Rel : Set Γ} {r₀ Q B i₀ : ℕ}

/-- For a walk from a vertex of level at most `i` that reaches level `i`, there is a walk that is
not longer, from the same vertex to a vertex of level `i`, through vertices of the given walk of
level at most `i`. -/
private theorem first_level (i : ℕ) {a b : {v // S.CVvalid x₀ Rel r₀ v}}
    (q : (S.coneGraph x₀ Rel r₀).Walk a b) (ha : S.lvl r₀ a.1 ≤ i)
    (hr : ∃ v ∈ q.support, i ≤ S.lvl r₀ v.1) :
    ∃ (v : {v // S.CVvalid x₀ Rel r₀ v}) (q₁ : (S.coneGraph x₀ Rel r₀).Walk a v),
      v ∈ q.support ∧ S.lvl r₀ v.1 = i ∧ (∀ w ∈ q₁.support, w ∈ q.support ∧ S.lvl r₀ w.1 ≤ i) ∧
      q₁.length ≤ q.length := by
  induction q with
  | nil =>
    rename_i a
    obtain ⟨v, hv, hvi⟩ := hr
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    subst hv
    exact ⟨v, .nil, by simp, by omega, by simp; omega, by simp⟩
  | cons h p ih =>
    rename_i a b c
    by_cases hai : S.lvl r₀ a.1 = i
    · exact ⟨a, .nil, by simp, hai, by simp; omega, by simp⟩
    · obtain ⟨v, hv, hvi⟩ := hr
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      have hv' : v ∈ p.support := by
        rcases hv with rfl | hv
        · omega
        · exact hv
      have := S.lvl_adj h
      obtain ⟨w, q₁, h1, h2, h3, h4⟩ := ih (by omega) ⟨v, hv', hvi⟩
      refine ⟨w, .cons h q₁, by simp [h1], h2, ?_, by simp; omega⟩
      intro u hu
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ⟨by simp, ha⟩
      · exact ⟨by simp [(h3 u hu).1], (h3 u hu).2⟩

/-- For `r₀ ≥ 1`, a walk of length at most `2 ^ m` without base points, from the cone point above
`u` at level `1` to the one above `w`, passes within `3 m + 7` of every point `(Y, y', i)` of the
cone with `2 ^ i ≤ 8 d(u, w)` and `d(u, y') ≤ 2 ^ i`. -/
private theorem exc_cone (hr₀ : 1 ≤ r₀) {Y : Set S.V} {u w : S.V}
    (hu : S.CVvalid x₀ Rel r₀ (.cone Y u 1)) (hw : S.CVvalid x₀ Rel r₀ (.cone Y w 1))
    (q : (S.coneGraph x₀ Rel r₀).Walk ⟨.cone Y u 1, hu⟩ ⟨.cone Y w 1, hw⟩)
    (hl : ∀ v ∈ q.support, 1 ≤ S.lvl r₀ v.1) (m : ℕ) (hm : q.length ≤ 2 ^ m) (i : ℕ) (y' : S.V)
    (hv : S.CVvalid x₀ Rel r₀ (.cone Y y' i)) (h1 : 2 ^ i ≤ 8 * S.d u w)
    (h2 : S.d u y' ≤ 2 ^ i) :
    ∃ v ∈ q.support, (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y' i, hv⟩ v ≤ 3 * m + 7 := by
  classical
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have hi1 := hv.2.2.1
  have hir := hv.2.2.2
  have c1 := S.d_comm y' u
  by_cases hreach : ∃ v ∈ q.support, i ≤ S.lvl r₀ v.1
  · -- the walk reaches level `i`
    obtain ⟨v, q₁, hvq, hvi, hq₁, hlen⟩ := first_level i q (by change 1 ≤ i; exact hi1) hreach
    refine ⟨v, hvq, ?_⟩
    have hcone := S.coneOf_walk q₁ (fun w hw => hl w (hq₁ w hw).1)
    have hfeet := S.foot_walk_le i q₁ (fun w hw => ⟨hl w (hq₁ w hw).1, (hq₁ w hw).2, by
      obtain ⟨wr, hwv⟩ := w
      cases wr with
      | base _ => exact fun h => h
      | cone _ _ _ => exact fun h => h
      | apex _ =>
        have := (hq₁ _ hw).2
        change r₀ + 1 ≤ i at this
        omega⟩)
    obtain ⟨vr, hvv⟩ := v
    cases vr with
    | base _ => change 0 = i at hvi; omega
    | apex _ => change r₀ + 1 = i at hvi; omega
    | cone Y' y'' j =>
      change j = i at hvi
      subst hvi
      simp only [coneOf, Option.some.injEq] at hcone
      subst hcone
      change S.d u y'' ≤ 2 ^ j * q₁.length at hfeet
      have t := S.d_tri y' u y''
      have h3 : 2 ^ j * q₁.length ≤ 2 ^ j * 2 ^ m := Nat.mul_le_mul_left _ (by omega)
      have h4 : 2 ^ j ≤ 2 ^ j * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
      have := cd_cone_cone hr₀ hv hvv (m + 1) (by
        rw [show j + (m + 1) = j + m + 1 by ring, pow_succ, pow_add]; omega)
      omega
  · -- the walk stays below level `i`: use its highest vertex
    push Not at hreach
    obtain ⟨v, hvq, hvmax⟩ := Finset.exists_max_image q.support.toFinset (fun v => S.lvl r₀ v.1)
      ⟨_, List.mem_toFinset.2 q.start_mem_support⟩
    rw [List.mem_toFinset] at hvq
    have hmax : ∀ w ∈ q.support, S.lvl r₀ w.1 ≤ S.lvl r₀ v.1 := fun w hw =>
      hvmax w (List.mem_toFinset.2 hw)
    have hnap : ∀ w ∈ q.support, ¬ S.isApex w.1 := by
      intro w hw
      have := hreach w hw
      obtain ⟨wr, hwv⟩ := w
      cases wr with
      | base _ => exact fun h => h
      | cone _ _ _ => exact fun h => h
      | apex _ => change r₀ + 1 < i at this; omega
    refine ⟨v, hvq, ?_⟩
    have hcone := S.coneOf_walk (q.takeUntil v hvq)
      (fun w hw => hl w (q.support_takeUntil_subset_support hvq hw))
    have hf1 := S.foot_walk_le (S.lvl r₀ v.1) q (fun w hw => ⟨hl w hw, hmax w hw, hnap w hw⟩)
    have hf2 := S.foot_walk_le (S.lvl r₀ v.1) (q.takeUntil v hvq) (fun w hw =>
      have hw' := q.support_takeUntil_subset_support hvq hw
      ⟨hl w hw', hmax w hw', hnap w hw'⟩)
    have hlen : (q.takeUntil v hvq).length ≤ q.length := by
      have := congrArg SimpleGraph.Walk.length (q.take_spec hvq)
      rw [SimpleGraph.Walk.length_append] at this; omega
    have hvl := hreach v hvq
    have hv1 := hl v hvq
    obtain ⟨vr, hvv⟩ := v
    cases vr with
    | base _ => change 1 ≤ 0 at hv1; omega
    | apex _ => exact absurd trivial (hnap _ hvq)
    | cone Y' y'' J =>
      simp only [coneOf, Option.some.injEq] at hcone
      subst hcone
      change J < i at hvl
      change S.d u w ≤ 2 ^ J * q.length at hf1
      change S.d u y'' ≤ 2 ^ J * _ at hf2
      have h3 : 2 ^ J * q.length ≤ 2 ^ J * 2 ^ m := Nat.mul_le_mul_left _ hm
      have h3' : 2 ^ J * (q.takeUntil _ hvq).length ≤ 2 ^ J * 2 ^ m :=
        Nat.mul_le_mul_left _ (by omega)
      have hJi : i ≤ J + m + 3 := by
        apply (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1
        rw [pow_add, pow_add]; omega
      have hv' : S.CVvalid x₀ Rel r₀ (.cone Y y'' i) := ⟨hv.1, hvv.2.1, hi1, hir⟩
      have h5 := S.cone_up hr₀ Y y'' J hvv i hv' (by omega)
      rw [SimpleGraph.dist_comm] at h5
      have t := S.d_tri y' u y''
      have h6 : 2 ^ J * 2 ^ m ≤ 2 ^ i * 2 ^ m :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h4 : 2 ^ i ≤ 2 ^ i * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
      have h7 := cd_cone_cone hr₀ hv hv' (m + 1) (by
        rw [show i + (m + 1) = i + m + 1 by ring, pow_succ, pow_add]; omega)
      have tr := hc.dist_triangle (u := (⟨.cone Y y' i, hv⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
        (v := ⟨_, hv'⟩) (w := ⟨.cone Y y'' J, hvv⟩)
      omega

/-- For axes as in `AxGeo`, the projections of two points of an axis on another axis are within
`B + 2 (4 Q + 20 δ + 2)` of each other. -/
theorem pr_axis (G : AxGeo S x₀ Rel r₀ Q B i₀) {Y Y' : Set S.V} (hY : Y ∈ S.axes x₀ Rel)
    (hY' : Y' ∈ S.axes x₀ Rel) (hne : Y ≠ Y') {e e' : S.V} (he : e ∈ Y') (he' : e' ∈ Y') :
    S.d (S.pr Y e) (S.pr Y e') ≤ B + 2 * (4 * Q + 20 * δ + 2) := by
  by_contra hcon
  push Not at hcon
  have hn := axes_ne hY
  have f1 := pr_formula hn (G.qc Y hY) e e' (by omega)
  have c1 := S.d_comm (S.pr Y e) (S.pr Y e')
  have c2 := S.d_comm e e'
  have c3 := S.d_comm (S.pr Y e') e'
  obtain ⟨q₁, h1, h2, h3⟩ := pr_near hn (G.qc Y hY) e e' (by omega) (by omega)
  obtain ⟨q₂, h4, h5, h6⟩ := pr_near hn (G.qc Y hY) e' e (by omega) (by omega)
  obtain ⟨y₁, hy₁, hy₁'⟩ := G.qc Y' hY' e he e' he' q₁ h1
  obtain ⟨y₂, hy₂, hy₂'⟩ := G.qc Y' hY' e' he' e he q₂ h4
  have := G.ov Y hY Y' hY' hne q₁ q₂ ⟨_, pr_mem hn e, by omega⟩ ⟨_, pr_mem hn e', by omega⟩
    ⟨y₁, hy₁, by omega⟩ ⟨y₂, hy₂, by omega⟩
  have t1 := S.d_tri (S.pr Y e) q₁ (S.pr Y e')
  have t2 := S.d_tri q₁ q₂ (S.pr Y e')
  have c4 := S.d_comm (S.pr Y e) q₁
  omega

/-- For axes as in `AxGeo`, every vertex of the guessed geodesic between two points `u`, `w` of an
axis is within `3 m + 7 + 2 · 2 ^ i₀` of every walk without base points, of length at most `2 ^ m`,
from the cone point above `u` at level `1` to the one above `w` in the cone of this axis. -/
private theorem gu_exc (G : AxGeo S x₀ Rel r₀ Q B i₀) {Y : Set S.V} {u w : S.V}
    (hu : S.CVvalid x₀ Rel r₀ (.cone Y u 1)) (hw : S.CVvalid x₀ Rel r₀ (.cone Y w 1))
    (q : (S.coneGraph x₀ Rel r₀).Walk ⟨.cone Y u 1, hu⟩ ⟨.cone Y w 1, hw⟩)
    (hl : ∀ v ∈ q.support, 1 ≤ S.lvl r₀ v.1) (m : ℕ) (hm : q.length ≤ 2 ^ m)
    (v : {v // S.CVvalid x₀ Rel r₀ v}) (hv : S.gu x₀ Rel i₀ (dep δ Q i₀) u w v.1) :
    ∃ v' ∈ q.support, (S.coneGraph x₀ Rel r₀).dist v v' ≤ 3 * m + 7 + 2 * 2 ^ i₀ := by
  have hr₀ : 1 ≤ r₀ := by have := G.one; have := G.le; omega
  have hbig := G.big
  have hdep : dep δ Q i₀ = 4 * Q + 18 * δ + 2 + 2 ^ i₀ := rfl
  have hY := hu.1
  have hn := axes_ne hY
  have hu0 := pr_self (Y := Y) u hu.2.1
  have hw0 := pr_self (Y := Y) w hw.2.1
  obtain ⟨vr, hvv⟩ := v
  cases vr with
  | apex _ => exact hv.elim
  | base z =>
    obtain ⟨hz, hdeep⟩ := hv
    obtain ⟨y, hy, hzy⟩ := G.qc Y hY u hu.2.1 w hw.2.1 z hz
    have m1 := pr_min hn z y hy
    have c1 := S.d_comm (S.pr Y z) z
    rcases hdeep Y hY with h | h
    · refine ⟨_, q.start_mem_support, ?_⟩
      have h1 := cd_cone_base hr₀ hu z
      rw [SimpleGraph.dist_comm] at h1
      have t1 := S.d_tri u (S.pr Y u) z
      have t2 := S.d_tri (S.pr Y u) (S.pr Y z) z
      have c2 := S.d_comm (S.pr Y u) (S.pr Y z)
      omega
    · refine ⟨_, q.end_mem_support, ?_⟩
      have h1 := cd_cone_base hr₀ hw z
      rw [SimpleGraph.dist_comm] at h1
      have t1 := S.d_tri w (S.pr Y w) z
      have t2 := S.d_tri (S.pr Y w) (S.pr Y z) z
      have c2 := S.d_comm (S.pr Y w) (S.pr Y z)
      omega
  | cone Y' y' i =>
    obtain ⟨hi₀, hab, hside⟩ := hv
    have hpow : 2 ^ i₀ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi₀
    by_cases hYY : Y' = Y
    · subst hYY
      have t1 := S.d_tri (S.pr Y' u) u (S.pr Y' w)
      have t2 := S.d_tri u w (S.pr Y' w)
      have c1 := S.d_comm (S.pr Y' u) u
      have c2 := S.d_comm u w
      rcases hside with h | h
      · have t3 := S.d_tri u (S.pr Y' u) y'
        obtain ⟨v', hv', hd⟩ := exc_cone hr₀ hu hw q hl m hm i y' hvv (by omega) (by omega)
        exact ⟨v', hv', by omega⟩
      · have t3 := S.d_tri w (S.pr Y' w) y'
        obtain ⟨v', hv', hd⟩ := exc_cone hr₀ hw hu q.reverse (fun v hv => hl v (by
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv)) m
          (by rwa [SimpleGraph.Walk.length_reverse]) i y' hvv (by omega) (by omega)
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv'
        exact ⟨v', hv', by omega⟩
    · exfalso
      have := pr_axis G hvv.1 hY hYY hu.2.1 hw.2.1
      omega

/-- **Decomposition of a path into pieces**: for axes as in `AxGeo` and a path of length at most
`2 ^ m` in the cone-off between base points `x` and `y`, there is a sequence of base points from `x`
to `y`, with no more steps than the path, such that every vertex of the guessed geodesic between two
consecutive points is within `3 m + 7 + 2 · 2 ^ i₀` of the path. -/
private theorem base_chain (G : AxGeo S x₀ Rel r₀ Q B i₀) (m : ℕ) :
    ∀ (ℓ : ℕ), ℓ ≤ 2 ^ m → ∀ (x y : S.V)
    (p : (S.coneGraph x₀ Rel r₀).Walk ⟨.base x, trivial⟩ ⟨.base y, trivial⟩), p.length = ℓ →
    ∃ (k : ℕ) (e : ℕ → S.V), k ≤ ℓ ∧ e 0 = x ∧ e k = y ∧ ∀ j, j < k →
      ∀ v : {v // S.CVvalid x₀ Rel r₀ v}, S.gu x₀ Rel i₀ (dep δ Q i₀) (e j) (e (j + 1)) v.1 →
        ∃ v' ∈ p.support, (S.coneGraph x₀ Rel r₀).dist v v' ≤ 3 * m + 7 + 2 * 2 ^ i₀ := by
  have hr₀ : 1 ≤ r₀ := by have := G.one; have := G.le; omega
  have hbig := G.big
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro hℓ x y p hp
    cases p with
    | nil => exact ⟨0, fun _ => x, by omega, rfl, rfl, by omega⟩
    | cons h p' =>
      rename_i b
      rw [SimpleGraph.Walk.length_cons] at hp
      by_cases hb : 1 ≤ S.lvl r₀ b.1
      · -- an excursion
        obtain ⟨c, w, q₁, q₂, h1, h2, h3, h4, h5⟩ := first_base p' rfl hb
        obtain ⟨k, e, hk, he0, hek, hpc⟩ := ih q₂.length (by omega) (by omega) w y q₂ rfl
        obtain ⟨Y, hbY⟩ := adj_base h hb
        obtain ⟨Y', hcY⟩ := adj_base h1.symm (h2 _ q₁.end_mem_support)
        have hco := S.coneOf_walk q₁ h2
        obtain ⟨br, hbv⟩ := b
        obtain ⟨cr, hcv⟩ := c
        change br = _ at hbY
        change cr = _ at hcY
        subst hbY hcY
        simp only [coneOf, Option.some.injEq] at hco
        subst hco
        refine ⟨k + 1, fun j => if j = 0 then x else e (j - 1), by omega, by simp, by simp [hek],
          ?_⟩
        intro j hj v hv
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          simp only [ite_true] at hv
          have hv' : S.gu x₀ Rel i₀ (dep δ Q i₀) x w v.1 := by simpa [he0] using hv
          obtain ⟨v', hv'1, hv'2⟩ := gu_exc G hbv hcv q₁ h2 m (by omega) v hv'
          exact ⟨v', by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (h4 hv'1),
            hv'2⟩
        · have hj0 : j ≠ 0 := by omega
          have hv' : S.gu x₀ Rel i₀ (dep δ Q i₀) (e (j - 1)) (e (j - 1 + 1)) v.1 := by
            have e1 : (if j = 0 then x else e (j - 1)) = e (j - 1) := by simp [hj0]
            have e2 : (if j + 1 = 0 then x else e (j + 1 - 1)) = e (j - 1 + 1) := by
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
              congr 1; omega
            beta_reduce at hv
            rwa [e1, e2] at hv
          obtain ⟨v', hv'1, hv'2⟩ := hpc (j - 1) (by omega) v hv'
          exact ⟨v', by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (h5 hv'1),
            hv'2⟩
      · -- an edge between base points
        obtain ⟨br, hbv⟩ := b
        cases br with
        | cone _ _ i => exact absurd hbv.2.2.1 hb
        | apex _ => exact absurd (by change 1 ≤ r₀ + 1; omega) hb
        | base w =>
          have hxw : S.d x w ≤ 1 := by
            obtain ⟨-, h⟩ := h
            rcases h with h | h
            · exact h
            · rw [S.d_comm]; exact h
          obtain ⟨k, e, hk, he0, hek, hpc⟩ := ih p'.length (by omega) (by omega) w y p' rfl
          refine ⟨k + 1, fun j => if j = 0 then x else e (j - 1), by omega, by simp,
            by simp [hek], ?_⟩
          intro j hj v hv
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · subst h0
            have hv' : S.gu x₀ Rel i₀ (dep δ Q i₀) x w v.1 := by simpa [he0] using hv
            refine ⟨_, SimpleGraph.Walk.start_mem_support _, ?_⟩
            obtain ⟨vr, hvv⟩ := v
            cases vr with
            | apex _ => exact hv'.elim
            | base z =>
              have h1 := hv'.1
              have h2 := cd_base (x₀ := x₀) (Rel := Rel) hr₀ z x
              have c := S.d_comm x z
              omega
            | cone Y y' i =>
              exfalso
              have hpow : 2 ^ i₀ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hv'.1
              have h1 := hv'.2.1
              have h2 := pr_lip (axes_ne hvv.1) (G.qc Y hvv.1) x w
              omega
          · have hj0 : j ≠ 0 := by omega
            have hv' : S.gu x₀ Rel i₀ (dep δ Q i₀) (e (j - 1)) (e (j - 1 + 1)) v.1 := by
              have e1 : (if j = 0 then x else e (j - 1)) = e (j - 1) := by simp [hj0]
              have e2 : (if j + 1 = 0 then x else e (j + 1 - 1)) = e (j - 1 + 1) := by
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
                congr 1; omega
              beta_reduce at hv
              rwa [e1, e2] at hv
            obtain ⟨v', hv'1, hv'2⟩ := hpc (j - 1) (by omega) v hv'
            exact ⟨v', by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hv'1,
              hv'2⟩

/-- **Bisection**: let the axes be as in `AxGeo`. If every vertex of the guessed geodesic between
consecutive points of a chain of at least one and at most `2 ^ m` steps is within `c` of a set, then
every vertex of the guessed geodesic between the ends of the chain is within `12 · 2 ^ i₀ m + c` of
this set. -/
private theorem gu_chain (G : AxGeo S x₀ Rel r₀ Q B i₀) (e : ℕ → S.V)
    (P : {v // S.CVvalid x₀ Rel r₀ v} → Prop) (c : ℕ) : ∀ m a k, 1 ≤ k → k ≤ 2 ^ m →
    (∀ j, a ≤ j → j < a + k → ∀ v : {v // S.CVvalid x₀ Rel r₀ v},
      S.gu x₀ Rel i₀ (dep δ Q i₀) (e j) (e (j + 1)) v.1 →
        ∃ v', P v' ∧ (S.coneGraph x₀ Rel r₀).dist v v' ≤ c) →
    ∀ v : {v // S.CVvalid x₀ Rel r₀ v}, S.gu x₀ Rel i₀ (dep δ Q i₀) (e a) (e (a + k)) v.1 →
      ∃ v', P v' ∧ (S.coneGraph x₀ Rel r₀).dist v v' ≤ 12 * 2 ^ i₀ * m + c := by
  have hr₀ : 1 ≤ r₀ := by have := G.one; have := G.le; omega
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  intro m
  induction m with
  | zero =>
    intro a k h1 h2 hP v hv
    have hk : k = 1 := by simp at h2; omega
    subst hk
    obtain ⟨v', hv', hd⟩ := hP a le_rfl (by omega) v hv
    exact ⟨v', hv', by omega⟩
  | succ m ih =>
    intro a k h1 h2 hP v hv
    by_cases hk : k = 1
    · subst hk
      obtain ⟨v', hv', hd⟩ := hP a le_rfl (by omega) v hv
      exact ⟨v', hv', by omega⟩
    · rw [pow_succ] at h2
      obtain ⟨w, hw, hdw⟩ := gu_thin G (e a) (e (a + k)) (e (a + k / 2)) v hv
      have e1 : 12 * 2 ^ i₀ * (m + 1) = 12 * 2 ^ i₀ * m + 12 * 2 ^ i₀ := by ring
      rcases hw with hw | hw
      · obtain ⟨v', hv', hd⟩ := ih a (k / 2) (by omega) (by omega)
          (fun j h3 h4 => hP j h3 (by omega)) w hw
        have t := hc.dist_triangle (u := v) (v := w) (w := v')
        exact ⟨v', hv', by omega⟩
      · obtain ⟨v', hv', hd⟩ := ih (a + k / 2) (k - k / 2) (by omega) (by omega)
          (fun j h3 h4 => hP j (by omega) (by omega)) w (by
            rwa [show a + k / 2 + (k - k / 2) = a + k by omega])
        have t := hc.dist_triangle (u := v) (v := w) (w := v')
        exact ⟨v', hv', by omega⟩

/-- **Guessed geodesics are logarithmically close to paths**: for axes as in `AxGeo`, every vertex
of the guessed geodesic from `x` to `y` is within `13 · 2 ^ i₀ (m + 1) + 7` of every path from `x`
to `y` of length at most `2 ^ m` in the cone-off. -/
theorem gu_log (G : AxGeo S x₀ Rel r₀ Q B i₀) (x y : S.V)
    (p : (S.coneGraph x₀ Rel r₀).Walk ⟨.base x, trivial⟩ ⟨.base y, trivial⟩) (m : ℕ)
    (hm : p.length ≤ 2 ^ m) (v : {v // S.CVvalid x₀ Rel r₀ v})
    (hv : S.gu x₀ Rel i₀ (dep δ Q i₀) x y v.1) :
    ∃ v' ∈ p.support, (S.coneGraph x₀ Rel r₀).dist v v' ≤ 13 * 2 ^ i₀ * (m + 1) + 7 := by
  have hr₀ : 1 ≤ r₀ := by have := G.one; have := G.le; omega
  have hbig := G.big
  obtain ⟨k, e, hk, he0, hek, hpc⟩ := base_chain G m p.length hm x y p rfl
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    rw [he0] at hek
    subst hek
    refine ⟨_, p.start_mem_support, ?_⟩
    obtain ⟨vr, hvv⟩ := v
    cases vr with
    | apex _ => exact hv.elim
    | base z =>
      have h1 := hv.1
      rw [S.d_self] at h1
      have h2 := cd_base (x₀ := x₀) (Rel := Rel) hr₀ z x
      have c := S.d_comm x z
      omega
    | cone Y y' i =>
      exfalso
      have h1 := hv.2.1
      rw [S.d_self] at h1
      have : 0 < 2 ^ i := by positivity
      omega
  · have hv' : S.gu x₀ Rel i₀ (dep δ Q i₀) (e 0) (e (0 + k)) v.1 := by
      rwa [he0, Nat.zero_add, hek]
    obtain ⟨v', hv'1, hv'2⟩ := gu_chain G e (fun v => v ∈ p.support) _ m 0 k (by omega) (by omega)
      (fun j _ hj => hpc j (by omega)) v hv'
    refine ⟨v', hv'1, ?_⟩
    have e1 : 13 * 2 ^ i₀ * (m + 1) = 12 * 2 ^ i₀ * m + 2 ^ i₀ * m + 13 * 2 ^ i₀ := by ring
    have e2 : 3 * m ≤ 2 ^ i₀ * m := Nat.mul_le_mul_right _ (by omega)
    omega

end GSpace

end MathlibExt.GroupTheory.SmallCancellation.Internal
