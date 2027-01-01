/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SmallCancellation.Internal.ConeWalks
public import MathlibExt.GroupTheory.SmallCancellation.Internal.GuessedGeodesics

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Guessed geodesics are close to geodesics

For guessed geodesics between base points with `L = dep δ Q i₀`, under the hypotheses
`GSpace.AxGeo`, and for a number `μ` such that `104 · 2 ^ i₀ m + 520 · 2 ^ i₀ + 8 r₀ + 40 ≤ 2 ^ m`
for every `m ≥ μ`, this file proves that every vertex of a guessed geodesic of the cone-off is
within `13 · 2 ^ i₀ (μ + 4)` of every geodesic with the same ends (`GSpace.gu_geod`). For
`i₀ + 3 ≤ r₀`, it proves the four-point condition for the base points of the cone-off, with the
constant `delB i₀ μ`, which depends only on `i₀` and `μ` (`GSpace.four_base`).

## References

* B. H. Bowditch, *Intersection numbers and the hyperbolicity of the curve complex*, J. reine angew.
  Math. 598 (2006)
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

namespace GSpace
variable {δ : ℕ} {S : GSpace Γ δ} {x₀ : S.V} {Rel : Set Γ} {r₀ Q B i₀ : ℕ}

/-- For axes as in `AxGeo` and a point `q` between `x` and `w`, there is at most one axis on which
the projection of `q` is farther than `4 · 2 ^ i₀` from the projections of both `x` and `w`. -/
private theorem deep_unique (G : AxGeo S x₀ Rel r₀ Q B i₀) (x w q : S.V)
    (hq : S.d x q + S.d q w = S.d x w) {Y Y' : Set S.V} (hY : Y ∈ S.axes x₀ Rel)
    (hY' : Y' ∈ S.axes x₀ Rel) (h1 : 4 * 2 ^ i₀ < S.d (S.pr Y q) (S.pr Y x))
    (h2 : 4 * 2 ^ i₀ < S.d (S.pr Y q) (S.pr Y w)) (h1' : 4 * 2 ^ i₀ < S.d (S.pr Y' q) (S.pr Y' x))
    (h2' : 4 * 2 ^ i₀ < S.d (S.pr Y' q) (S.pr Y' w)) : Y = Y' := by
  by_contra hYY
  have hbig := G.big
  have hne := axes_ne hY
  have hne' := axes_ne hY'
  have c1 := S.d_comm (S.pr Y w) w
  have c2 := S.d_comm (S.pr Y' w) w
  have c3 := S.d_comm w q
  have c5 := S.d_comm (S.pr Y w) (S.pr Y q)
  have c6 := S.d_comm (S.pr Y' w) (S.pr Y' q)
  obtain ⟨d0, -⟩ := pr_deep hne (G.qc Y hY) x w q hq (by omega) (by omega)
  obtain ⟨d1, -⟩ := pr_deep hne' (G.qc Y' hY') x w q hq (by omega) (by omega)
  have e2 := pr_formula hne (G.qc Y hY) w q (by omega)
  have e3 := pr_formula hne' (G.qc Y' hY') w q (by omega)
  obtain ⟨q₂, hq₂1, hq₂2, hq₂3⟩ := pr_near hne (G.qc Y hY) w q (by omega) (by omega)
  obtain ⟨q₃, hq₃1, hq₃2, hq₃3⟩ := pr_near hne' (G.qc Y' hY') w q (by omega) (by omega)
  have c7 := S.d_comm q₂ q
  have c8 := S.d_comm q₃ q
  obtain ⟨m₂, hm₂1, hm₂2⟩ := S.d_geod q q₂ (B + 1) (by omega)
  obtain ⟨m₃, hm₃1, hm₃2⟩ := S.d_geod q q₃ (B + 1) (by omega)
  obtain ⟨y₂, hy₂, hy₂'⟩ := between_near (G.qc Y hY) q m₂ q₂ (S.pr Y q) (S.pr Y w)
    (4 * Q + 20 * δ + 2) (pr_mem hne q) (pr_mem hne w) (by omega) hq₂3 (by omega)
  obtain ⟨y₃, hy₃, hy₃'⟩ := between_near (G.qc Y' hY') q m₃ q₃ (S.pr Y' q) (S.pr Y' w)
    (4 * Q + 20 * δ + 2) (pr_mem hne' q) (pr_mem hne' w) (by omega) hq₃3 (by omega)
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
  have := G.ov Y hY Y' hY' hYY q m₂ ⟨S.pr Y q, pr_mem hne q, by omega⟩
    ⟨y₂, hy₂, by omega⟩ ⟨S.pr Y' q, pr_mem hne' q, by omega⟩ ⟨y₃, hy₃, by omega⟩
  omega

/-- For every positive natural number `m`, some `i : ℕ` satisfies `m ≤ 2 ^ i < 2 m`. -/
private theorem pow_between (m : ℕ) (hm : 1 ≤ m) : ∃ i, m ≤ 2 ^ i ∧ 2 ^ i < 2 * m := by
  classical
  have hex : ∃ i, m ≤ 2 ^ i := ⟨m, Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; omega
  · have := Nat.find_min hex (Nat.sub_lt h Nat.one_pos)
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    rw [hj] at this ⊢
    rw [Nat.add_sub_cancel] at this
    rw [pow_succ]; omega

/-- For `r₀ ≥ 1`, two points at level `r₀` of one cone are at distance at most `2`. -/
private theorem cd_top (hr₀ : 1 ≤ r₀) {Y : Set S.V} {y y' : S.V}
    (h : S.CVvalid x₀ Rel r₀ (.cone Y y r₀)) (h' : S.CVvalid x₀ Rel r₀ (.cone Y y' r₀)) :
    (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y r₀, h⟩ ⟨.cone Y y' r₀, h'⟩ ≤ 2 := by
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have hY : S.CVvalid x₀ Rel r₀ (.apex Y) := h.1
  have h1 := S.apex_cone_dist hr₀ Y y r₀ h hY
  have h2 := S.apex_cone_dist hr₀ Y y' r₀ h' hY
  rw [SimpleGraph.dist_comm] at h1
  have tr := hc.dist_triangle (u := (⟨.cone Y y r₀, h⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
    (v := ⟨.apex Y, hY⟩) (w := ⟨.cone Y y' r₀, h'⟩)
  omega

/-- The vertex `v` is attached to `q` relative to `x` and `y`. If the projection of `q` to every
axis is within `5 · 2 ^ i₀` of that of `x` or of `y`, this means that `v` is within `7 · 2 ^ i₀` of
`q`. Otherwise `v` lies over an axis on which this fails: with `m` the smaller of the distances from
the projection of `q` to those of `x` and `y`, it is above the projection of `q` at a level `i` with
`m ≤ 2 ^ i < 2 m`, or, if `m > 2 ^ r₀`, above the projection of `x` at level `r₀`. -/
private def AttV (S : GSpace Γ δ) (x₀ : S.V) (Rel : Set Γ) (r₀ i₀ : ℕ) (x y q : S.V)
    (v : {v // S.CVvalid x₀ Rel r₀ v}) : Prop :=
  ((∀ Y ∈ S.axes x₀ Rel, S.d (S.pr Y q) (S.pr Y x) ≤ 5 * 2 ^ i₀ ∨
      S.d (S.pr Y q) (S.pr Y y) ≤ 5 * 2 ^ i₀) ∧
    (S.coneGraph x₀ Rel r₀).dist ⟨.base q, trivial⟩ v ≤ 7 * 2 ^ i₀) ∨
  ∃ Y ∈ S.axes x₀ Rel, 5 * 2 ^ i₀ < S.d (S.pr Y q) (S.pr Y x) ∧
    5 * 2 ^ i₀ < S.d (S.pr Y q) (S.pr Y y) ∧
    ((∃ i, v.1 = .cone Y (S.pr Y q) i ∧
        min (S.d (S.pr Y q) (S.pr Y x)) (S.d (S.pr Y q) (S.pr Y y)) ≤ 2 ^ i ∧
        2 ^ i < 2 * min (S.d (S.pr Y q) (S.pr Y x)) (S.d (S.pr Y q) (S.pr Y y))) ∨
      (v.1 = .cone Y (S.pr Y x) r₀ ∧
        2 ^ r₀ < min (S.d (S.pr Y q) (S.pr Y x)) (S.d (S.pr Y q) (S.pr Y y))))

private theorem exists_attV (G : AxGeo S x₀ Rel r₀ Q B i₀) (x y q : S.V)
    (hq : S.d x q + S.d q y = S.d x y) :
    ∃ v : {v // S.CVvalid x₀ Rel r₀ v}, S.gu x₀ Rel i₀ (dep δ Q i₀) x y v.1 ∧
      S.AttV x₀ Rel r₀ i₀ x y q v := by
  have hbig := G.big
  have h1 := G.one
  have hle := G.le
  by_cases hd : ∃ Y ∈ S.axes x₀ Rel, 5 * 2 ^ i₀ < S.d (S.pr Y q) (S.pr Y x) ∧
      5 * 2 ^ i₀ < S.d (S.pr Y q) (S.pr Y y)
  · obtain ⟨Y, hY, h2, h3⟩ := hd
    have hne := axes_ne hY
    obtain ⟨-, hs⟩ := pr_deep hne (G.qc Y hY) x y q hq (by omega) (by omega)
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = min (S.d (S.pr Y q) (S.pr Y x)) (S.d (S.pr Y q) (S.pr Y y)) :=
      ⟨_, rfl⟩
    have hμ1 : μ ≤ S.d (S.pr Y q) (S.pr Y x) := hμ ▸ min_le_left _ _
    have hμ2 : μ ≤ S.d (S.pr Y q) (S.pr Y y) := hμ ▸ min_le_right _ _
    have hμ3 : 5 * 2 ^ i₀ < μ := hμ ▸ lt_min h2 h3
    have c1 := S.d_comm (S.pr Y q) (S.pr Y x)
    have c2 := S.d_comm (S.pr Y q) (S.pr Y y)
    have hpos : 0 < 2 ^ r₀ := by positivity
    by_cases hcap : 2 ^ r₀ < μ
    · have hv : S.CVvalid x₀ Rel r₀ (.cone Y (S.pr Y x) r₀) := ⟨hY, pr_mem hne x, by omega, le_rfl⟩
      exact ⟨⟨_, hv⟩, ⟨by omega, by omega, Or.inl (by rw [S.d_self]; omega)⟩,
        Or.inr ⟨Y, hY, h2, h3, Or.inr ⟨rfl, hμ ▸ hcap⟩⟩⟩
    · obtain ⟨i, hi1, hi2⟩ := pow_between μ (by omega)
      have hir : i ≤ r₀ := by
        have : 2 ^ i < 2 ^ (r₀ + 1) := by rw [pow_succ]; omega
        have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
        omega
      have hi₀ : i₀ ≤ i := by
        have : 2 ^ i₀ ≤ 2 ^ i := by omega
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
      have hv : S.CVvalid x₀ Rel r₀ (.cone Y (S.pr Y q) i) := ⟨hY, pr_mem hne q, by omega, hir⟩
      refine ⟨⟨_, hv⟩, ⟨hi₀, by omega, ?_⟩, Or.inr ⟨Y, hY, h2, h3, Or.inl ⟨i, rfl, by omega,
        by omega⟩⟩⟩
      rcases min_choice (S.d (S.pr Y q) (S.pr Y x)) (S.d (S.pr Y q) (S.pr Y y)) with h | h
      · left; omega
      · right; omega
  · have hd' : ∀ Y ∈ S.axes x₀ Rel, S.d (S.pr Y q) (S.pr Y x) ≤ 5 * 2 ^ i₀ ∨
        S.d (S.pr Y q) (S.pr Y y) ≤ 5 * 2 ^ i₀ := by
      intro Y hY
      by_contra hno
      push Not at hno
      exact hd ⟨Y, hY, hno⟩
    rcases gu_near G x y q hq with ⟨v, hv, hdv⟩ | hbad
    · exact ⟨v, hv, Or.inl ⟨hd', hdv⟩⟩
    · exact absurd hbad hd

/-- For axes as in `AxGeo` and `i₀ + 3 ≤ r₀`, vertices attached to two points between `x` and `y` at
distance at most `2 δ + 1` are within `16 · 2 ^ i₀` of each other. -/
private theorem attV_step (G : AxGeo S x₀ Rel r₀ Q B i₀) (h3 : i₀ + 3 ≤ r₀) (x y q q' : S.V)
    (hq : S.d x q + S.d q y = S.d x y) (hq' : S.d x q' + S.d q' y = S.d x y)
    (hqq : S.d q q' ≤ 2 * δ + 1) (v v' : {v // S.CVvalid x₀ Rel r₀ v})
    (hv : S.AttV x₀ Rel r₀ i₀ x y q v) (hv' : S.AttV x₀ Rel r₀ i₀ x y q' v') :
    (S.coneGraph x₀ Rel r₀).dist v v' ≤ 16 * 2 ^ i₀ := by
  have hr₀ : 1 ≤ r₀ := by omega
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have hbig := G.big
  have hi : i₀ < 2 ^ i₀ := Nat.lt_two_pow_self
  have h8 : 2 ^ (i₀ + 3) ≤ 2 ^ r₀ := Nat.pow_le_pow_right (by norm_num) h3
  rw [pow_add] at h8
  -- a shallow point next to a deep one
  have mixed : ∀ (q q' : S.V) (v v' : {v // S.CVvalid x₀ Rel r₀ v}),
      S.d x q' + S.d q' y = S.d x y → S.d q q' ≤ 2 * δ + 1 →
      (∀ Y ∈ S.axes x₀ Rel, S.d (S.pr Y q) (S.pr Y x) ≤ 5 * 2 ^ i₀ ∨
        S.d (S.pr Y q) (S.pr Y y) ≤ 5 * 2 ^ i₀) →
      (S.coneGraph x₀ Rel r₀).dist ⟨.base q, trivial⟩ v ≤ 7 * 2 ^ i₀ →
      ∀ Y ∈ S.axes x₀ Rel, 5 * 2 ^ i₀ < S.d (S.pr Y q') (S.pr Y x) →
      5 * 2 ^ i₀ < S.d (S.pr Y q') (S.pr Y y) →
      ((∃ i, v'.1 = .cone Y (S.pr Y q') i ∧
        min (S.d (S.pr Y q') (S.pr Y x)) (S.d (S.pr Y q') (S.pr Y y)) ≤ 2 ^ i ∧
        2 ^ i < 2 * min (S.d (S.pr Y q') (S.pr Y x)) (S.d (S.pr Y q') (S.pr Y y))) ∨
      (v'.1 = .cone Y (S.pr Y x) r₀ ∧
        2 ^ r₀ < min (S.d (S.pr Y q') (S.pr Y x)) (S.d (S.pr Y q') (S.pr Y y)))) →
      (S.coneGraph x₀ Rel r₀).dist v v' ≤ 16 * 2 ^ i₀ := by
    intro q q' v v' hq' hqq hsh hdv Y hY h1 h2 hform
    have hne := axes_ne hY
    have l := pr_lip hne (G.qc Y hY) q q'
    have t1 := S.d_tri (S.pr Y q') (S.pr Y q) (S.pr Y x)
    have t2 := S.d_tri (S.pr Y q') (S.pr Y q) (S.pr Y y)
    have c1 := S.d_comm (S.pr Y q') (S.pr Y q)
    have hμ : min (S.d (S.pr Y q') (S.pr Y x)) (S.d (S.pr Y q') (S.pr Y y)) ≤ 6 * 2 ^ i₀ := by
      rcases hsh Y hY with h | h
      · exact le_trans (min_le_left _ _) (by omega)
      · exact le_trans (min_le_right _ _) (by omega)
    obtain ⟨d1, -⟩ := pr_deep hne (G.qc Y hY) x y q' hq' (by omega) (by omega)
    rcases hform with ⟨i, hv'e, -, hi2⟩ | ⟨-, hcap⟩
    · have hi4 : i < i₀ + 4 := by
        apply (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
        rw [pow_add]; omega
      obtain ⟨vr, hvv⟩ := v'
      change vr = _ at hv'e
      subst hv'e
      have e1 := cd_cone_base hr₀ hvv q'
      rw [SimpleGraph.dist_comm] at e1
      have e2 := cd_base (x₀ := x₀) (Rel := Rel) hr₀ q q'
      have c2 := S.d_comm (S.pr Y q') q'
      have tr := hc.dist_triangle (u := v) (v := ⟨.base q, trivial⟩) (w := ⟨.base q', trivial⟩)
      have tr2 := hc.dist_triangle (u := v) (v := ⟨.base q', trivial⟩) (w := ⟨_, hvv⟩)
      have e3 : (S.coneGraph x₀ Rel r₀).dist v ⟨.base q, trivial⟩ =
          (S.coneGraph x₀ Rel r₀).dist ⟨.base q, trivial⟩ v := SimpleGraph.dist_comm
      omega
    · omega
  have hqq' : S.d q' q ≤ 2 * δ + 1 := by rw [S.d_comm]; exact hqq
  rcases hv with ⟨hsh, hdv⟩ | ⟨Y, hY, h1, h2, hform⟩
  · rcases hv' with ⟨hsh', hdv'⟩ | ⟨Y', hY', h1', h2', hform'⟩
    · have e2 := cd_base (x₀ := x₀) (Rel := Rel) hr₀ q q'
      have tr := hc.dist_triangle (u := v) (v := ⟨.base q, trivial⟩) (w := ⟨.base q', trivial⟩)
      have tr2 := hc.dist_triangle (u := v) (v := ⟨.base q', trivial⟩) (w := v')
      have e3 : (S.coneGraph x₀ Rel r₀).dist v ⟨.base q, trivial⟩ =
          (S.coneGraph x₀ Rel r₀).dist ⟨.base q, trivial⟩ v := SimpleGraph.dist_comm
      omega
    · exact mixed q q' v v' hq' hqq hsh hdv Y' hY' h1' h2' hform'
  · rcases hv' with ⟨hsh', hdv'⟩ | ⟨Y', hY', h1', h2', hform'⟩
    · rw [SimpleGraph.dist_comm]
      exact mixed q' q v' v hq hqq' hsh' hdv' Y hY h1 h2 hform
    · -- both deep: the same axis
      have hne := axes_ne hY
      have l := pr_lip hne (G.qc Y hY) q q'
      have c1 := S.d_comm (S.pr Y q') (S.pr Y q)
      have t1 := S.d_tri (S.pr Y q) (S.pr Y q') (S.pr Y x)
      have t2 := S.d_tri (S.pr Y q) (S.pr Y q') (S.pr Y y)
      have t3 := S.d_tri (S.pr Y q') (S.pr Y q) (S.pr Y x)
      have t4 := S.d_tri (S.pr Y q') (S.pr Y q) (S.pr Y y)
      have hYY := deep_unique G x y q' hq' hY hY' (by omega) (by omega) (by omega) (by omega)
      subst hYY
      obtain ⟨μ, hμ⟩ : ∃ μ, μ = min (S.d (S.pr Y q) (S.pr Y x)) (S.d (S.pr Y q) (S.pr Y y)) :=
        ⟨_, rfl⟩
      obtain ⟨μ', hμ'⟩ : ∃ μ', μ' = min (S.d (S.pr Y q') (S.pr Y x))
        (S.d (S.pr Y q') (S.pr Y y)) := ⟨_, rfl⟩
      have m1 : μ ≤ μ' + 2 ^ i₀ := by omega
      have m2 : μ' ≤ μ + 2 ^ i₀ := by omega
      have m3 : 5 * 2 ^ i₀ < μ := by omega
      have m4 : 5 * 2 ^ i₀ < μ' := by omega
      rw [← hμ] at hform
      rw [← hμ'] at hform'
      obtain ⟨vr, hvv⟩ := v
      obtain ⟨vr', hvv'⟩ := v'
      have key : ∀ i i' : ℕ, μ ≤ 2 ^ i → 2 ^ i' < 2 * μ' → i' ≤ i + 1 := by
        intro i i' h1 h2
        have : 2 ^ i' < 2 ^ (i + 2) := by rw [pow_add]; omega
        have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
        omega
      have key' : ∀ i i' : ℕ, μ' ≤ 2 ^ i' → 2 ^ i < 2 * μ → i ≤ i' + 1 := by
        intro i i' h1 h2
        have : 2 ^ i < 2 ^ (i' + 2) := by rw [pow_add]; omega
        have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
        omega
      rcases hform with ⟨i, hve, hi1, hi2⟩ | ⟨hve, hcap⟩
      · rcases hform' with ⟨i', hve', hi1', hi2'⟩ | ⟨hve', hcap'⟩
        · change vr = _ at hve
          change vr' = _ at hve'
          subst hve hve'
          have k1 := key i i' hi1 hi2'
          have k2 := key' i i' hi1' hi2
          have hpp : S.d (S.pr Y q) (S.pr Y q') ≤ 2 ^ i := by omega
          have hpp' : S.d (S.pr Y q) (S.pr Y q') ≤ 2 ^ i' := by omega
          rcases Nat.le_total i i' with h | h
          · have hw : S.CVvalid x₀ Rel r₀ (.cone Y (S.pr Y q) i') :=
              ⟨hvv.1, hvv.2.1, hvv'.2.2.1, hvv'.2.2.2⟩
            have u1 := S.cone_up hr₀ Y (S.pr Y q) i hvv i' hw h
            have u2 := cd_cone_cone hr₀ hw hvv' 0 hpp'
            have tr := hc.dist_triangle (u := (⟨_, hvv⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
              (v := ⟨_, hw⟩) (w := ⟨_, hvv'⟩)
            omega
          · have hw : S.CVvalid x₀ Rel r₀ (.cone Y (S.pr Y q') i) :=
              ⟨hvv.1, hvv'.2.1, hvv.2.2.1, hvv.2.2.2⟩
            have u1 := S.cone_up hr₀ Y (S.pr Y q') i' hvv' i hw h
            rw [SimpleGraph.dist_comm] at u1
            have u2 := cd_cone_cone hr₀ hvv hw 0 hpp
            have tr := hc.dist_triangle (u := (⟨_, hvv⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
              (v := ⟨_, hw⟩) (w := ⟨_, hvv'⟩)
            omega
        · change vr = _ at hve
          change vr' = _ at hve'
          subst hve hve'
          have hir : i = r₀ := by
            have h1 := hvv.2.2.2
            have : 2 ^ r₀ < 2 ^ (i + 1) := by rw [pow_succ]; omega
            have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
            omega
          subst hir
          have := cd_top hr₀ hvv hvv'
          omega
      · rcases hform' with ⟨i', hve', hi1', hi2'⟩ | ⟨hve', hcap'⟩
        · change vr = _ at hve
          change vr' = _ at hve'
          subst hve hve'
          have hir : i' = r₀ := by
            have h1 := hvv'.2.2.2
            have : 2 ^ r₀ < 2 ^ (i' + 1) := by rw [pow_succ]; omega
            have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
            omega
          subst hir
          have := cd_top hr₀ hvv hvv'
          omega
        · change vr = _ at hve
          change vr' = _ at hve'
          subst hve hve'
          have := cd_top hr₀ hvv hvv'
          omega

/-- **A chain near the two ends**: for axes as in `AxGeo` and `i₀ + 3 ≤ r₀`, the guessed geodesic
from `x` to `y` contains a sequence of vertices with steps of at most `16 · 2 ^ i₀`, whose first and
last vertices are within `8 · 2 ^ i₀` of `x` and of `y`, respectively. -/
private theorem gu_conn (G : AxGeo S x₀ Rel r₀ Q B i₀) (h3 : i₀ + 3 ≤ r₀) (x y : S.V) :
    ∃ (n : ℕ) (v : ℕ → {v // S.CVvalid x₀ Rel r₀ v}),
      (∀ t ≤ n, S.gu x₀ Rel i₀ (dep δ Q i₀) x y (v t).1) ∧
      (S.coneGraph x₀ Rel r₀).dist ⟨.base x, trivial⟩ (v 0) ≤ 8 * 2 ^ i₀ ∧
      (S.coneGraph x₀ Rel r₀).dist ⟨.base y, trivial⟩ (v n) ≤ 8 * 2 ^ i₀ ∧
      ∀ t < n, (S.coneGraph x₀ Rel r₀).dist (v t) (v (t + 1)) ≤ 16 * 2 ^ i₀ := by
  have hr₀ : 1 ≤ r₀ := by omega
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have hbig := G.big
  have hex : ∀ t, ∃ q, t ≤ S.d x y → S.d x q = t ∧ S.d q y = S.d x y - t := by
    intro t
    by_cases h : t ≤ S.d x y
    · obtain ⟨q, h1, h2⟩ := S.d_geod x y t h; exact ⟨q, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨x, fun h' => absurd h' h⟩
  choose q hq using hex
  have hexv : ∀ t, ∃ v : {v // S.CVvalid x₀ Rel r₀ v}, t ≤ S.d x y →
      S.gu x₀ Rel i₀ (dep δ Q i₀) x y v.1 ∧ S.AttV x₀ Rel r₀ i₀ x y (q t) v := by
    intro t
    by_cases h : t ≤ S.d x y
    · obtain ⟨h1, h2⟩ := hq t h
      obtain ⟨v, hv⟩ := exists_attV G x y (q t) (by omega)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨⟨.base x, trivial⟩, fun h' => absurd h' h⟩
  choose v hv using hexv
  -- shallow at the ends
  have ends : ∀ t, t ≤ S.d x y → ∀ e : S.V, S.d (q t) e = 0 → (e = x ∨ e = y) →
      (S.coneGraph x₀ Rel r₀).dist ⟨.base e, trivial⟩ (v t) ≤ 8 * 2 ^ i₀ := by
    intro t ht e he hexy
    rcases (hv t ht).2 with ⟨-, hd⟩ | ⟨Y, hY, h1, h2, -⟩
    · have e1 := cd_base (x₀ := x₀) (Rel := Rel) hr₀ e (q t)
      have c := S.d_comm e (q t)
      have tr := hc.dist_triangle (u := (⟨.base e, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
        (v := ⟨.base (q t), trivial⟩) (w := v t)
      omega
    · exfalso
      have l := pr_lip (axes_ne hY) (G.qc Y hY) (q t) e
      rcases hexy with rfl | rfl <;> omega
  refine ⟨S.d x y, v, fun t ht => (hv t ht).1, ?_, ?_, ?_⟩
  · have := (hq 0 (Nat.zero_le _)).1
    exact ends 0 (Nat.zero_le _) x (by rw [S.d_comm]; exact this) (Or.inl rfl)
  · have := (hq _ le_rfl).2
    exact ends _ le_rfl y (by omega) (Or.inr rfl)
  · intro t ht
    obtain ⟨h1, h2⟩ := hq t (by omega)
    obtain ⟨h1', h2'⟩ := hq (t + 1) ht
    have f := S.hyp (q t) (q (t + 1)) x y
    have c1 := S.d_comm (q t) x
    have c2 := S.d_comm (q (t + 1)) x
    refine attV_step G h3 x y (q t) (q (t + 1)) (by omega) (by omega) ?_ _ _ (hv t (by omega)).2
      (hv (t + 1) ht).2
    simp only [max_def] at f
    split_ifs at f <;> omega

/-- Any two vertices of a geodesic are joined by a walk along it. -/
private theorem GeoSeq.walk {g : ℕ → {v // S.CVvalid x₀ Rel r₀ v}} {ℓ : ℕ}
    (hg : S.GeoSeq x₀ Rel r₀ g ℓ)
    (s : ℕ) : ∀ k, s + k ≤ ℓ → ∃ p : (S.coneGraph x₀ Rel r₀).Walk (g s) (g (s + k)),
      p.length = k ∧ ∀ v ∈ p.support, ∃ j, s ≤ j ∧ j ≤ s + k ∧ v = g j := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨.nil, rfl, fun v hv => ⟨s, le_rfl, le_rfl, by simpa using hv⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨p, hp, hps⟩ := ih (by omega)
    have hadj : (S.coneGraph x₀ Rel r₀).Adj (g (s + k)) (g (s + k + 1)) := by
      apply SimpleGraph.dist_eq_one_iff_adj.1
      rw [hg (s + k) (s + k + 1) (by omega) (by omega)]; omega
    refine ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat, hp], ?_⟩
    intro v hv
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · obtain ⟨j, h1, h2, h3⟩ := hps v hv
      exact ⟨j, h1, by omega, h3⟩
    · exact ⟨s + k + 1, by omega, by omega, rfl⟩

/-- For `r₀ ≥ 1`, every part of length `2 r₀ + 2` of a geodesic of the cone-off contains a base
point. -/
private theorem GeoSeq.base_dense (hr₀ : 1 ≤ r₀) {g : ℕ → {v // S.CVvalid x₀ Rel r₀ v}} {ℓ : ℕ}
    (hg : S.GeoSeq x₀ Rel r₀ g ℓ) (s : ℕ) (hs : s + (2 * r₀ + 2) ≤ ℓ) :
    ∃ j, s ≤ j ∧ j ≤ s + (2 * r₀ + 2) ∧ ∃ a, g j = ⟨.base a, trivial⟩ := by
  by_contra hno
  push Not at hno
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have hl : ∀ j, s ≤ j → j ≤ s + (2 * r₀ + 2) → 1 ≤ S.lvl r₀ (g j).1 := by
    intro j h1 h2
    have h3 := hno j h1 h2
    rcases hgj : g j with ⟨vr, hv⟩
    cases vr with
    | base a => exact absurd hgj (h3 a)
    | cone _ _ i => exact hv.2.2.1
    | apex _ => change 1 ≤ r₀ + 1; omega
  obtain ⟨p, hp, hps⟩ := hg.walk s _ hs
  have hco := S.coneOf_walk p (fun w hw => by
    obtain ⟨j, h1, h2, rfl⟩ := hps w hw; exact hl j h1 h2)
  -- both ends are close to the apex
  have hap : ∀ v : {v // S.CVvalid x₀ Rel r₀ v}, 1 ≤ S.lvl r₀ v.1 → ∀ Y, S.coneOf v.1 = some Y →
      ∃ hY : S.CVvalid x₀ Rel r₀ (.apex Y),
        (S.coneGraph x₀ Rel r₀).dist ⟨.apex Y, hY⟩ v ≤ r₀ := by
    rintro ⟨vr, hv⟩ h1 Y hY
    cases vr with
    | base _ => change 1 ≤ 0 at h1; omega
    | cone Y' y i =>
      simp only [coneOf, Option.some.injEq] at hY
      subst hY
      refine ⟨hv.1, ?_⟩
      rw [S.apex_cone_dist hr₀ Y' y i hv hv.1]
      have := hv.2.2.1; omega
    | apex Y' =>
      simp only [coneOf, Option.some.injEq] at hY
      subst hY
      exact ⟨hv, by rw [SimpleGraph.dist_self]; omega⟩
  have hsome : ∃ Y, S.coneOf (g s).1 = some Y := by
    have := hl s le_rfl (by omega)
    rcases hgs : g s with ⟨vr, hv⟩
    rw [hgs] at this
    cases vr with
    | base _ => change 1 ≤ 0 at this; omega
    | cone Y _ _ => exact ⟨Y, rfl⟩
    | apex Y => exact ⟨Y, rfl⟩
  obtain ⟨Y, hY⟩ := hsome
  obtain ⟨hY1, d1⟩ := hap _ (hl s le_rfl (by omega)) Y hY
  obtain ⟨hY2, d2⟩ := hap _ (hl _ (by omega) le_rfl) Y (hco ▸ hY)
  have d3 := hg s (s + (2 * r₀ + 2)) (by omega) hs
  rw [SimpleGraph.dist_comm] at d1
  have t := hc.dist_triangle (u := g s) (v := ⟨.apex Y, hY1⟩) (w := g (s + (2 * r₀ + 2)))
  omega

/-- For `r₀ ≥ 1`, every vertex of the guessed geodesic from `a` to `a` is within `1` of `a`. -/
private theorem gu_self (hr₀ : 1 ≤ r₀) {L : ℕ} (a : S.V) (v : {v // S.CVvalid x₀ Rel r₀ v})
    (hv : S.gu x₀ Rel i₀ L a a v.1) :
    (S.coneGraph x₀ Rel r₀).dist v ⟨.base a, trivial⟩ ≤ 1 := by
  obtain ⟨vr, hvv⟩ := v
  cases vr with
  | apex _ => exact hv.elim
  | base z =>
    have h1 := hv.1
    rw [S.d_self] at h1
    have h2 := cd_base (x₀ := x₀) (Rel := Rel) hr₀ z a
    have c := S.d_comm a z
    omega
  | cone Y y' i =>
    exfalso
    have h1 := hv.2.1
    rw [S.d_self] at h1
    have : 0 < 2 ^ i := by positivity
    omega

/-- **Guessed geodesics are uniformly close to geodesics**: for axes as in `AxGeo`, if
`104 · 2 ^ i₀ m + 520 · 2 ^ i₀ + 8 r₀ + 40 ≤ 2 ^ m` for every `m ≥ μ`, then every vertex of the
guessed geodesic from `x` to `y` is within `13 · 2 ^ i₀ (μ + 4)` of every geodesic from `x` to `y`
in the cone-off. -/
theorem gu_geod (G : AxGeo S x₀ Rel r₀ Q B i₀) (μ : ℕ)
    (hμ : ∀ m, μ ≤ m → 104 * 2 ^ i₀ * m + 520 * 2 ^ i₀ + 8 * r₀ + 40 ≤ 2 ^ m)
    {g : ℕ → {v // S.CVvalid x₀ Rel r₀ v}} {ℓ : ℕ} (hg : S.GeoSeq x₀ Rel r₀ g ℓ) {x y : S.V}
    (h0 : g 0 = ⟨.base x, trivial⟩) (hℓ : g ℓ = ⟨.base y, trivial⟩)
    (v : {v // S.CVvalid x₀ Rel r₀ v}) (hv : S.gu x₀ Rel i₀ (dep δ Q i₀) x y v.1) :
    ∃ j ≤ ℓ, (S.coneGraph x₀ Rel r₀).dist v (g j) ≤ 13 * 2 ^ i₀ * (μ + 4) := by
  classical
  have hr₀ : 1 ≤ r₀ := by have := G.one; have := G.le; omega
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have hI : 1 ≤ 2 ^ i₀ := Nat.one_le_two_pow
  let P : ℕ → Prop := fun M => ∀ s t, s ≤ t → t ≤ ℓ → ∀ a b : S.V, g s = ⟨.base a, trivial⟩ →
    g t = ⟨.base b, trivial⟩ → ∀ v : {v // S.CVvalid x₀ Rel r₀ v},
      S.gu x₀ Rel i₀ (dep δ Q i₀) a b v.1 →
        ∃ j, s ≤ j ∧ j ≤ t ∧ (S.coneGraph x₀ Rel r₀).dist v (g j) ≤ M
  -- the logarithmic bound on a piece of the geodesic
  have hlog : ∀ s t, s ≤ t → t ≤ ℓ → ∀ m, t - s ≤ 2 ^ m → ∀ a b : S.V, g s = ⟨.base a, trivial⟩ →
      g t = ⟨.base b, trivial⟩ → ∀ v : {v // S.CVvalid x₀ Rel r₀ v},
        S.gu x₀ Rel i₀ (dep δ Q i₀) a b v.1 → ∃ j, s ≤ j ∧ j ≤ t ∧
          (S.coneGraph x₀ Rel r₀).dist v (g j) ≤ 13 * 2 ^ i₀ * (m + 1) + 7 := by
    intro s t hst ht m hm a b ha hb v hv
    obtain ⟨p, hp, hps⟩ := hg.walk s (t - s) (by omega)
    have e : s + (t - s) = t := by omega
    obtain ⟨v', hv', hd⟩ := gu_log G a b (p.copy ha (by rw [e]; exact hb)) m
      (by rw [SimpleGraph.Walk.length_copy]; omega) v hv
    rw [SimpleGraph.Walk.support_copy] at hv'
    obtain ⟨j, h1, h2, rfl⟩ := hps v' hv'
    exact ⟨j, h1, by omega, hd⟩
  have hex : ∃ M, P M := ⟨13 * 2 ^ i₀ * (ℓ + 1) + 7, fun s t hst ht a b ha hb v hv =>
    hlog s t hst ht ℓ (by have := @Nat.lt_two_pow_self ℓ; omega) a b ha hb v hv⟩
  suffices hM : Nat.find hex ≤ 13 * 2 ^ i₀ * (μ + 4) by
    obtain ⟨j, -, hj, hd⟩ := Nat.find_spec hex 0 ℓ (Nat.zero_le _) le_rfl x y h0 hℓ v hv
    exact ⟨j, hj, by omega⟩
  by_contra hbig
  push Not at hbig
  obtain ⟨M, hMdef⟩ : ∃ M, M = Nat.find hex := ⟨_, rfl⟩
  have hPM : P M := hMdef ▸ Nat.find_spec hex
  rw [← hMdef] at hbig
  have hMI : 52 * 2 ^ i₀ < M := by
    have : 13 * 2 ^ i₀ * (μ + 4) = 13 * 2 ^ i₀ * μ + 52 * 2 ^ i₀ := by ring
    omega
  have hnot : ¬ P (M - 1) := Nat.find_min hex (by omega)
  simp only [P] at hnot
  push Not at hnot
  obtain ⟨s, t, hst, ht, a, b, ha, hb, v, hv, hfar⟩ := hnot
  obtain ⟨j₀, hj1, hj2, hd0⟩ := hPM s t hst ht a b ha hb v hv
  -- a base point before `j₀`
  obtain ⟨s', hs1, hs2, a', ha', hs3, hs4⟩ : ∃ s', s ≤ s' ∧ s' ≤ j₀ ∧ ∃ a',
      g s' = ⟨.base a', trivial⟩ ∧
      (s' = s ∨ 2 * M + 24 * 2 ^ i₀ < j₀ - s') ∧ j₀ - s' ≤ 2 * M + 24 * 2 ^ i₀ + 2 * r₀ + 3 := by
    by_cases h : j₀ - s ≤ 2 * M + 24 * 2 ^ i₀ + 2 * r₀ + 3
    · exact ⟨s, le_rfl, hj1, a, ha, Or.inl rfl, h⟩
    · obtain ⟨j, h1, h2, a', ha'⟩ := hg.base_dense hr₀ (j₀ - (2 * M + 24 * 2 ^ i₀ + 2 * r₀ + 3))
        (by omega)
      exact ⟨j, by omega, by omega, a', ha', Or.inr (by omega), by omega⟩
  -- a base point after `j₀`
  obtain ⟨t', ht1, ht2, b', hb', ht3, ht4⟩ : ∃ t', j₀ ≤ t' ∧ t' ≤ t ∧ ∃ b',
      g t' = ⟨.base b', trivial⟩ ∧
      (t' = t ∨ 2 * M + 24 * 2 ^ i₀ < t' - j₀) ∧ t' - j₀ ≤ 2 * M + 24 * 2 ^ i₀ + 2 * r₀ + 3 := by
    by_cases h : t - j₀ ≤ 2 * M + 24 * 2 ^ i₀ + 2 * r₀ + 3
    · exact ⟨t, hj2, le_rfl, b, hb, Or.inl rfl, h⟩
    · obtain ⟨j, h1, h2, b', hb'⟩ := hg.base_dense hr₀ (j₀ + (2 * M + 24 * 2 ^ i₀ + 1))
        (by omega)
      exact ⟨j, by omega, by omega, b', hb', Or.inr (by omega), by omega⟩
  -- split at `a'`
  obtain ⟨v₁, hv₁, hd1⟩ := gu_thin G a b a' v hv
  have c01 : (S.coneGraph x₀ Rel r₀).dist v₁ v = (S.coneGraph x₀ Rel r₀).dist v v₁ :=
    SimpleGraph.dist_comm
  rcases hv₁ with hv₁ | hv₁
  · obtain ⟨j, h1, h2, h3⟩ := hPM s s' hs1 (by omega) a a' ha ha' v₁ hv₁
    have d1 := hg j j₀ (by omega) (by omega)
    have c1 : (S.coneGraph x₀ Rel r₀).dist (g j) v₁ = (S.coneGraph x₀ Rel r₀).dist v₁ (g j) :=
      SimpleGraph.dist_comm
    have t1 := hc.dist_triangle (u := g j) (v := v₁) (w := g j₀)
    have t2 := hc.dist_triangle (u := v₁) (v := v) (w := g j₀)
    have hss : s' = s := by rcases hs3 with h | h <;> omega
    rw [hss, ha] at ha'
    have haa : a = a' := by
      have := congrArg Subtype.val ha'
      injection this
    subst haa
    have h4 := gu_self hr₀ a v₁ hv₁
    have h5 := hfar s le_rfl hst
    rw [ha] at h5
    have t3 := hc.dist_triangle (u := v) (v := v₁)
      (w := (⟨.base a, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
    omega
  · -- split at `b'`
    obtain ⟨v₂, hv₂, hd2⟩ := gu_thin G a' b b' v₁ hv₁
    have c02 : (S.coneGraph x₀ Rel r₀).dist v₂ v₁ = (S.coneGraph x₀ Rel r₀).dist v₁ v₂ :=
      SimpleGraph.dist_comm
    rcases hv₂ with hv₂ | hv₂
    · -- the middle piece: the logarithmic bound
      obtain ⟨m₀, hm1, hm2⟩ := pow_between (2 * (2 * M + 24 * 2 ^ i₀ + 2 * r₀ + 3)) (by omega)
      obtain ⟨j, h1, h2, h3⟩ := hlog s' t' (by omega) (by omega) m₀ (by omega) a' b' ha' hb' v₂ hv₂
      have h4 := hfar j (by omega) (by omega)
      have t1 := hc.dist_triangle (u := v) (v := v₁) (w := g j)
      have t2 := hc.dist_triangle (u := v₁) (v := v₂) (w := g j)
      have e1 : 13 * 2 ^ i₀ * (m₀ + 1) = 13 * 2 ^ i₀ * m₀ + 13 * 2 ^ i₀ := by ring
      have hMm : M ≤ 13 * 2 ^ i₀ * m₀ + 37 * 2 ^ i₀ + 7 := by omega
      have hμm : μ ≤ m₀ := by
        by_contra hlt
        push Not at hlt
        have : 13 * 2 ^ i₀ * (m₀ + 4) ≤ 13 * 2 ^ i₀ * (μ + 4) := Nat.mul_le_mul_left _ (by omega)
        have e2 : 13 * 2 ^ i₀ * (m₀ + 4) = 13 * 2 ^ i₀ * m₀ + 52 * 2 ^ i₀ := by ring
        omega
      have h5 := hμ m₀ hμm
      have e3 : 104 * 2 ^ i₀ * m₀ = 8 * (13 * 2 ^ i₀ * m₀) := by ring
      omega
    · obtain ⟨j, h1, h2, h3⟩ := hPM t' t ht2 ht b' b hb' hb v₂ hv₂
      have d1 := hg j₀ j (by omega) (by omega)
      have t1 := hc.dist_triangle (u := g j₀) (v := v₂) (w := g j)
      have t2 := hc.dist_triangle (u := g j₀) (v := v₁) (w := v₂)
      have t3 := hc.dist_triangle (u := g j₀) (v := v) (w := v₁)
      have c1 : (S.coneGraph x₀ Rel r₀).dist (g j₀) v = (S.coneGraph x₀ Rel r₀).dist v (g j₀) :=
        SimpleGraph.dist_comm
      have htt : t' = t := by rcases ht3 with h | h <;> omega
      rw [htt, hb] at hb'
      have hbb : b = b' := by
        have := congrArg Subtype.val hb'
        injection this
      subst hbb
      have h4 := gu_self hr₀ b v₂ hv₂
      have h5 := hfar t hst le_rfl
      rw [hb] at h5
      have t4 := hc.dist_triangle (u := v) (v := v₁)
        (w := (⟨.base b, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
      have t5 := hc.dist_triangle (u := v₁) (v := v₂)
        (w := (⟨.base b, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
      omega

/-- The bound of `gu_geod` for the distance from guessed geodesics to geodesics. -/
abbrev errM (i₀ μ : ℕ) : ℕ := 13 * 2 ^ i₀ * (μ + 4)

/-- **Geodesics are uniformly close to guessed geodesics**: under the hypotheses of `gu_geod`, and
for `i₀ + 3 ≤ r₀`, every vertex of a geodesic between two base points is within
`3 errM i₀ μ + 16 · 2 ^ i₀` of the guessed geodesic between them. -/
private theorem geod_gu (G : AxGeo S x₀ Rel r₀ Q B i₀) (h3 : i₀ + 3 ≤ r₀) (μ : ℕ)
    (hμ : ∀ m, μ ≤ m → 104 * 2 ^ i₀ * m + 520 * 2 ^ i₀ + 8 * r₀ + 40 ≤ 2 ^ m)
    {g : ℕ → {v // S.CVvalid x₀ Rel r₀ v}} {ℓ : ℕ} (hg : S.GeoSeq x₀ Rel r₀ g ℓ) {x y : S.V}
    (h0 : g 0 = ⟨.base x, trivial⟩) (hℓ : g ℓ = ⟨.base y, trivial⟩) (j : ℕ) (hj : j ≤ ℓ) :
    ∃ v : {v // S.CVvalid x₀ Rel r₀ v}, S.gu x₀ Rel i₀ (dep δ Q i₀) x y v.1 ∧
      (S.coneGraph x₀ Rel r₀).dist (g j) v ≤ 3 * errM i₀ μ + 16 * 2 ^ i₀ := by
  classical
  have hr₀ : 1 ≤ r₀ := by omega
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  obtain ⟨n, v, hv, hv0, hvn, hstep⟩ := gu_conn G h3 x y
  have hex : ∀ t, ∃ k, t ≤ n → k ≤ ℓ ∧ (S.coneGraph x₀ Rel r₀).dist (v t) (g k) ≤ errM i₀ μ := by
    intro t
    by_cases h : t ≤ n
    · obtain ⟨k, hk, hd⟩ := gu_geod G μ hμ hg h0 hℓ (v t) (hv t h)
      exact ⟨k, fun _ => ⟨hk, hd⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose k hk using hex
  have dist_g : ∀ a b, a ≤ ℓ → b ≤ ℓ → b ≤ a + (S.coneGraph x₀ Rel r₀).dist (g a) (g b) ∧
      a ≤ b + (S.coneGraph x₀ Rel r₀).dist (g a) (g b) := by
    intro a b ha hb
    rcases Nat.le_total a b with h | h
    · rw [hg a b h hb]; omega
    · rw [SimpleGraph.dist_comm, hg b a h ha]; omega
  -- it is enough to find `t` with `k t` close to `j`
  suffices h : ∃ t ≤ n, k t ≤ j + (2 * errM i₀ μ + 16 * 2 ^ i₀) ∧
      j ≤ k t + (2 * errM i₀ μ + 16 * 2 ^ i₀) by
    obtain ⟨t, ht, h1, h2⟩ := h
    obtain ⟨h4, h5⟩ := hk t ht
    refine ⟨v t, hv t ht, ?_⟩
    have tr := hc.dist_triangle (u := g j) (v := g (k t)) (w := v t)
    have c : (S.coneGraph x₀ Rel r₀).dist (g (k t)) (v t) =
        (S.coneGraph x₀ Rel r₀).dist (v t) (g (k t)) := SimpleGraph.dist_comm
    have d : (S.coneGraph x₀ Rel r₀).dist (g j) (g (k t)) ≤ 2 * errM i₀ μ + 16 * 2 ^ i₀ := by
      rcases Nat.le_total j (k t) with h | h
      · rw [hg j (k t) h h4]; omega
      · rw [SimpleGraph.dist_comm, hg (k t) j h hj]; omega
    omega
  -- the first `t` with `j ≤ k t`
  obtain ⟨hk0, hd0⟩ := hk 0 (Nat.zero_le _)
  obtain ⟨hkn, hdn⟩ := hk n le_rfl
  have hk0' : k 0 ≤ errM i₀ μ + 8 * 2 ^ i₀ := by
    have h1 := (dist_g 0 (k 0) (Nat.zero_le _) hk0).1
    have tr := hc.dist_triangle (u := g 0) (v := v 0) (w := g (k 0))
    rw [h0] at h1 tr
    omega
  have hkn' : ℓ ≤ k n + (errM i₀ μ + 8 * 2 ^ i₀) := by
    have h1 := (dist_g ℓ (k n) le_rfl hkn).2
    have tr := hc.dist_triangle (u := g ℓ) (v := v n) (w := g (k n))
    rw [hℓ] at h1 tr
    omega
  by_cases hjn : j ≤ k n
  · let P : ℕ → Prop := fun t => t ≤ n ∧ j ≤ k t
    have hP : ∃ t, P t := ⟨n, le_rfl, hjn⟩
    obtain ⟨t, ht⟩ : ∃ t, t = Nat.find hP := ⟨_, rfl⟩
    obtain ⟨h1, h2⟩ : P t := ht ▸ Nat.find_spec hP
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; exact ⟨0, Nat.zero_le _, by omega, by omega⟩
    · have h4 : ¬ P (t - 1) := Nat.find_min hP (by omega)
      have h5 : k (t - 1) < j := by
        by_contra hcon
        exact h4 ⟨by omega, by omega⟩
      obtain ⟨h6, h7⟩ := hk (t - 1) (by omega)
      obtain ⟨h8, h9⟩ := hk t h1
      have h10 := hstep (t - 1) (by omega)
      rw [show t - 1 + 1 = t by omega] at h10
      have h11 := (dist_g (k (t - 1)) (k t) h6 h8).1
      have tr := hc.dist_triangle (u := g (k (t - 1))) (v := v (t - 1)) (w := g (k t))
      have tr2 := hc.dist_triangle (u := v (t - 1)) (v := v t) (w := g (k t))
      have c : (S.coneGraph x₀ Rel r₀).dist (g (k (t - 1))) (v (t - 1)) =
        (S.coneGraph x₀ Rel r₀).dist (v (t - 1)) (g (k (t - 1))) := SimpleGraph.dist_comm
      exact ⟨t, h1, by omega, by omega⟩
  · exact ⟨n, le_rfl, by omega, by omega⟩

/-- The constant of the four-point condition on base points. -/
abbrev delB (i₀ μ : ℕ) : ℕ := 8 * errM i₀ μ + 57 * 2 ^ i₀

/-- **Slim triangles on base points**: under the hypotheses of `gu_geod`, and for `i₀ + 3 ≤ r₀`,
every vertex of a geodesic from `x` to `y` has excess at most `2 (4 errM i₀ μ + 28 · 2 ^ i₀)` over
the geodesics from `x` to `w` or from `w` to `y`. -/
private theorem slim_base (G : AxGeo S x₀ Rel r₀ Q B i₀) (h3 : i₀ + 3 ≤ r₀) (μ : ℕ)
    (hμ : ∀ m, μ ≤ m → 104 * 2 ^ i₀ * m + 520 * 2 ^ i₀ + 8 * r₀ + 40 ≤ 2 ^ m)
    (x y w : S.V) {g : ℕ → {v // S.CVvalid x₀ Rel r₀ v}} {ℓ : ℕ} (hg : S.GeoSeq x₀ Rel r₀ g ℓ)
    (h0 : g 0 = ⟨.base x, trivial⟩) (hℓ : g ℓ = ⟨.base y, trivial⟩) (j : ℕ) (hj : j ≤ ℓ) :
    ((S.coneGraph x₀ Rel r₀).dist ⟨.base x, trivial⟩ (g j) +
      (S.coneGraph x₀ Rel r₀).dist (g j) ⟨.base w, trivial⟩ ≤
        (S.coneGraph x₀ Rel r₀).dist ⟨.base x, trivial⟩ ⟨.base w, trivial⟩ +
          2 * (4 * errM i₀ μ + 28 * 2 ^ i₀)) ∨
    ((S.coneGraph x₀ Rel r₀).dist ⟨.base w, trivial⟩ (g j) +
      (S.coneGraph x₀ Rel r₀).dist (g j) ⟨.base y, trivial⟩ ≤
        (S.coneGraph x₀ Rel r₀).dist ⟨.base w, trivial⟩ ⟨.base y, trivial⟩ +
          2 * (4 * errM i₀ μ + 28 * 2 ^ i₀)) := by
  have hr₀ : 1 ≤ r₀ := by omega
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  obtain ⟨v, hv, hd⟩ := geod_gu G h3 μ hμ hg h0 hℓ j hj
  obtain ⟨v', hv', hd'⟩ := gu_thin G x y w v hv
  -- a point of the guessed geodesic from `a` to `b` is almost between `a` and `b`
  have btw : ∀ a b : S.V, S.gu x₀ Rel i₀ (dep δ Q i₀) a b v'.1 →
      (S.coneGraph x₀ Rel r₀).dist ⟨.base a, trivial⟩ (g j) +
        (S.coneGraph x₀ Rel r₀).dist (g j) ⟨.base b, trivial⟩ ≤
      (S.coneGraph x₀ Rel r₀).dist ⟨.base a, trivial⟩ ⟨.base b, trivial⟩ +
        2 * (4 * errM i₀ μ + 28 * 2 ^ i₀) := by
    intro a b hab
    obtain ⟨g', hg', h0', hℓ'⟩ := S.exists_geoSeq hr₀ (⟨.base a, trivial⟩ :
      {v // S.CVvalid x₀ Rel r₀ v}) ⟨.base b, trivial⟩
    obtain ⟨k, hk, hdk⟩ := gu_geod G μ hμ hg' h0' hℓ' v' hab
    have d1 := hg' 0 k (Nat.zero_le _) hk
    have d2 := hg' k _ hk le_rfl
    rw [h0'] at d1
    rw [hℓ'] at d2
    have t1 := hc.dist_triangle (u := g j) (v := v) (w := g' k)
    have t2 := hc.dist_triangle (u := v) (v := v') (w := g' k)
    have t3 := hc.dist_triangle (u := (⟨.base a, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
      (v := g' k) (w := g j)
    have t4 := hc.dist_triangle (u := g j) (v := g' k)
      (w := (⟨.base b, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
    have c : (S.coneGraph x₀ Rel r₀).dist (g' k) (g j) =
      (S.coneGraph x₀ Rel r₀).dist (g j) (g' k) := SimpleGraph.dist_comm
    change (S.coneGraph x₀ Rel r₀).dist v' (g' k) ≤ errM i₀ μ at hdk
    omega
  rcases hv' with h | h
  · exact Or.inl (btw x w h)
  · exact Or.inr (btw w y h)

/-- **The four-point condition for base points** of the cone-off holds with constant `delB i₀ μ`,
for axes as in `AxGeo`, if `i₀ + 3 ≤ r₀` and `μ` is as in `gu_geod`. -/
theorem four_base (G : AxGeo S x₀ Rel r₀ Q B i₀) (h3 : i₀ + 3 ≤ r₀) (μ : ℕ)
    (hμ : ∀ m, μ ≤ m → 104 * 2 ^ i₀ * m + 520 * 2 ^ i₀ + 8 * r₀ + 40 ≤ 2 ^ m) (x y z w : S.V) :
    (S.coneGraph x₀ Rel r₀).dist ⟨.base x, trivial⟩ ⟨.base y, trivial⟩ +
      (S.coneGraph x₀ Rel r₀).dist ⟨.base z, trivial⟩ ⟨.base w, trivial⟩ ≤
    max ((S.coneGraph x₀ Rel r₀).dist ⟨.base x, trivial⟩ ⟨.base z, trivial⟩ +
        (S.coneGraph x₀ Rel r₀).dist ⟨.base y, trivial⟩ ⟨.base w, trivial⟩)
      ((S.coneGraph x₀ Rel r₀).dist ⟨.base x, trivial⟩ ⟨.base w, trivial⟩ +
        (S.coneGraph x₀ Rel r₀).dist ⟨.base y, trivial⟩ ⟨.base z, trivial⟩) +
      2 * delB i₀ μ := by
  classical
  have hr₀ : 1 ≤ r₀ := by omega
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have hI : 1 ≤ 2 ^ i₀ := Nat.one_le_two_pow
  obtain ⟨ℓ, hℓd⟩ : ∃ ℓ, ℓ = (S.coneGraph x₀ Rel r₀).dist
    (⟨.base x, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}) ⟨.base y, trivial⟩ := ⟨_, rfl⟩
  obtain ⟨g, hg, h0, hℓ⟩ := S.exists_geoSeq hr₀ (⟨.base x, trivial⟩ :
    {v // S.CVvalid x₀ Rel r₀ v}) ⟨.base y, trivial⟩
  rw [← hℓd] at hg hℓ
  have dcomm : ∀ a b : {v // S.CVvalid x₀ Rel r₀ v},
      (S.coneGraph x₀ Rel r₀).dist a b = (S.coneGraph x₀ Rel r₀).dist b a :=
    fun a b => SimpleGraph.dist_comm
  -- a point of the geodesic almost between `x, w` and almost between `w, y`
  let P : ℕ → Prop := fun j => (S.coneGraph x₀ Rel r₀).dist ⟨.base x, trivial⟩ (g j) +
      (S.coneGraph x₀ Rel r₀).dist (g j) ⟨.base w, trivial⟩ ≤
        (S.coneGraph x₀ Rel r₀).dist ⟨.base x, trivial⟩ ⟨.base w, trivial⟩ +
          2 * (4 * errM i₀ μ + 28 * 2 ^ i₀)
  have P0 : P 0 := by simp only [P]; rw [h0, SimpleGraph.dist_self]; omega
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.findGreatest P ℓ := ⟨_, rfl⟩
  have hPj : P j := hj ▸ Nat.findGreatest_spec (Nat.zero_le _) P0
  have hjℓ : j ≤ ℓ := hj ▸ Nat.findGreatest_le _
  have hside : (S.coneGraph x₀ Rel r₀).dist ⟨.base w, trivial⟩ (g j) +
      (S.coneGraph x₀ Rel r₀).dist (g j) ⟨.base y, trivial⟩ ≤
        (S.coneGraph x₀ Rel r₀).dist ⟨.base w, trivial⟩ ⟨.base y, trivial⟩ +
          2 * (4 * errM i₀ μ + 28 * 2 ^ i₀) + 2 := by
    rcases Nat.eq_or_lt_of_le hjℓ with h | h
    · rw [h, hℓ, SimpleGraph.dist_self]; omega
    · have hn : ¬ P (j + 1) := by
        rw [hj]; exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by omega)
      have := (slim_base G h3 μ hμ x y w hg h0 hℓ (j + 1) (by omega)).resolve_left hn
      have d := hg j (j + 1) (by omega) (by omega)
      have t1 := hc.dist_triangle (u := (⟨.base w, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
        (v := g (j + 1)) (w := g j)
      have t2 := hc.dist_triangle (u := g j) (v := g (j + 1))
        (w := (⟨.base y, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
      have c := dcomm (g (j + 1)) (g j)
      omega
  have d1 := hg 0 j (Nat.zero_le _) hjℓ
  have d2 := hg j ℓ hjℓ le_rfl
  rw [h0] at d1
  rw [hℓ] at d2
  simp only [P] at hPj
  have c1 := dcomm (⟨.base w, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}) (g j)
  have c2 := dcomm (⟨.base w, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}) ⟨.base y, trivial⟩
  have c3 := dcomm (⟨.base z, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}) ⟨.base y, trivial⟩
  have c4 := dcomm (⟨.base z, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}) (g j)
  have t := hc.dist_triangle (u := (⟨.base z, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
    (v := g j) (w := ⟨.base w, trivial⟩)
  have hdel : delB i₀ μ = 8 * errM i₀ μ + 57 * 2 ^ i₀ := rfl
  rcases slim_base G h3 μ hμ x y z hg h0 hℓ j hjℓ with h | h
  · refine le_trans ?_ (Nat.add_le_add_right (le_max_left _ _) _)
    omega
  · refine le_trans ?_ (Nat.add_le_add_right (le_max_right _ _) _)
    omega

end GSpace

end MathlibExt.GroupTheory.SmallCancellation.Internal
