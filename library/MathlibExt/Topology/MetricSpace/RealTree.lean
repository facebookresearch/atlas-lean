/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import MathlibExt.Topology.MetricSpace.GeodesicSpace
public import MathlibExt.Topology.MetricSpace.GromovHyperbolic
import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Medians, gates and fixed points in real trees

We use the geodesic, zero-hyperbolic characterization of real trees. Neither completeness
nor local compactness is required.
-/

open Set

namespace Metric

variable {X : Type*} [MetricSpace X]

/-- In a `0`-hyperbolic space, two points `p q` at the same distance `t` from `w` whose Gromov
products with a point `y` at `w` are at least `t` coincide. -/
private theorem eq_of_le_gromovProduct (h0 : IsDeltaHyperbolic X 0) {w y p q : X} {t : ℝ}
    (hp : dist w p = t) (hq : dist w q = t) (hpy : t ≤ gromovProduct w p y)
    (hqy : t ≤ gromovProduct w q y) : p = q := by
  have h := h0.four_point w p y q
  rw [gromovProduct_comm w y q] at h
  have hpq : t ≤ gromovProduct w p q := by
    have := le_min hpy hqy
    linarith
  rw [gromovProduct_eq, hp, hq] at hpq
  exact dist_le_zero.1 (by linarith)

/-- **Gromov products at a point between.** If `z` lies between `x` and `y`, then
`(z ∣ y)_x = d(x, z)`. -/
private theorem gromovProduct_eq_of_dist_add_dist_eq {x y z : X}
    (h : dist x z + dist z y = dist x y) : gromovProduct x z y = dist x z := by
  rw [gromovProduct_eq]
  linarith

/-- **Points between two points are determined by their distance.** In a `0`-hyperbolic space,
two points `z z'` between `x` and `y` with `d(x, z) = d(x, z')` coincide. -/
private theorem eq_of_dist_add_dist_eq (h0 : IsDeltaHyperbolic X 0) {x y z z' : X}
    (hz : dist x z + dist z y = dist x y) (hz' : dist x z' + dist z' y = dist x y)
    (h : dist x z = dist x z') : z = z' :=
  eq_of_le_gromovProduct h0 rfl h.symm (gromovProduct_eq_of_dist_add_dist_eq hz).ge
    (by rw [gromovProduct_eq_of_dist_add_dist_eq hz', h])

/-- **Gromov products along a segment.** In a `0`-hyperbolic space, if `z` lies between `x` and
`y` and `d(x, z) ≤ (y ∣ w)_x`, then `(z ∣ w)_x = d(x, z)`. -/
private theorem gromovProduct_eq_of_dist_le (h0 : IsDeltaHyperbolic X 0) {x y z w : X}
    (hz : dist x z + dist z y = dist x y) (hzw : dist x z ≤ gromovProduct x y w) :
    gromovProduct x z w = dist x z := by
  refine le_antisymm (gromovProduct_le_dist_left x z w) ?_
  have h := h0.four_point x z y w
  rw [gromovProduct_eq_of_dist_add_dist_eq hz] at h
  have := le_min le_rfl hzw
  linarith

namespace IsDeltaHyperbolic

/-- **Medians.** Three points `x y z` of a real tree (a geodesic 0-hyperbolic metric space)
have a median: a point `c` between each two of them, at distance `(y ∣ z)_x` from `x`. -/
public theorem exists_median (hT : IsDeltaHyperbolic X 0) (hgeo : IsGeodesicSpace X)
    (x y z : X) :
    ∃ c, dist x c = gromovProduct x y z ∧ dist x c + dist c y = dist x y ∧
      dist x c + dist c z = dist x z ∧ dist y c + dist c z = dist y z := by
  obtain ⟨c, hc, hy⟩ := hgeo.exists_dist_eq_dist_eq x y (gromovProduct_nonneg x y z)
    (gromovProduct_le_dist_left x y z)
  have hcy : dist x c + dist c y = dist x y := by rw [hc, hy]; ring
  have hcz : gromovProduct x c z = dist x c :=
    gromovProduct_eq_of_dist_le hT hcy (by rw [hc])
  refine ⟨c, hc, hcy, ?_, ?_⟩
  · rw [gromovProduct_eq] at hcz
    linarith
  · rw [gromovProduct_eq] at hcz hc
    rw [dist_comm y c]
    linarith

end IsDeltaHyperbolic

/-! ### Gates and fixed points -/

/-- **Convex subsets.** A subset `C` of a metric space is convex if it contains every point
between two of its points. -/
@[expose] public def IsConvexSubtree (C : Set X) : Prop :=
  ∀ ⦃y z w : X⦄, y ∈ C → z ∈ C → dist y w + dist w z = dist y z → w ∈ C

/-- Betweenness passes to a point between the first endpoint and an intermediate point. -/
private theorem dist_add_dist_eq_trans {x m p c : X} (hm : dist x m + dist m p = dist x p)
    (hp : dist x p + dist p c = dist x c) : dist x m + dist m c = dist x c := by
  have h1 := dist_triangle x m c
  have h2 := dist_triangle m p c
  linarith

/-- **Concatenation in `0`-hyperbolic spaces.** If `(u ∣ q)_p = 0`, `(p ∣ c)_q = 0` and
`p ≠ q`, then `d(u, c) = d(u, p) + d(p, q) + d(q, c)`. -/
private theorem dist_eq_of_concat (h0 : IsDeltaHyperbolic X 0) {u p q c : X}
    (h1 : gromovProduct p u q = 0) (h2 : gromovProduct q p c = 0) (hpq : 0 < dist p q) :
    dist u c = dist u p + dist p q + dist q c := by
  have hpc : dist p c = dist p q + dist q c := by
    rw [gromovProduct_eq, dist_comm q p] at h2
    linarith
  have h := h0.four_point p u c q
  have hcq : gromovProduct p c q = dist p q := by
    rw [gromovProduct_eq, hpc, dist_comm c q]
    ring
  rw [h1, hcq] at h
  have huc : gromovProduct p u c = 0 := by
    have := gromovProduct_nonneg p u c
    rcases min_le_iff.1 (by linarith : min (gromovProduct p u c) (dist p q) ≤ 0) with h' | h'
    · linarith
    · linarith
  rw [gromovProduct_eq] at huc h1
  rw [dist_comm u p]
  linarith

namespace IsDeltaHyperbolic

/-- **Gates.** In a real tree (a geodesic 0-hyperbolic metric space), every point `x` has a
gate `p` in a nonempty closed convex set `C`: a point `p ∈ C` between `x` and every point
of `C`. -/
public theorem exists_gate (hT : IsDeltaHyperbolic X 0) (hgeo : IsGeodesicSpace X)
    {C : Set X} (hC : IsClosed C)
    (hcv : IsConvexSubtree C) (hne : C.Nonempty) (x : X) :
    ∃ p ∈ C, ∀ c ∈ C, dist x p + dist p c = dist x c := by
  obtain ⟨c₀, hc₀⟩ := hne
  obtain ⟨γ, hγ0, hγD, hγ⟩ := hgeo x c₀
  set D := dist x c₀ with hD
  have hcont : ContinuousOn γ (Icc 0 D) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => ?_).continuousOn
    rw [hγ s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq]
  have hSc : IsClosed (Icc 0 D ∩ γ ⁻¹' C) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc hC
  have hDS : D ∈ Icc 0 D ∩ γ ⁻¹' C :=
    ⟨⟨dist_nonneg, le_rfl⟩, by rw [Set.mem_preimage, hγD]; exact hc₀⟩
  have ht₀ := hSc.csInf_mem ⟨D, hDS⟩ ⟨0, fun t ht => ht.1.1⟩
  set t₀ := sInf (Icc 0 D ∩ γ ⁻¹' C)
  have hseg : IsGeodesicSegment γ x c₀ := ⟨hγ0, hγD, hγ⟩
  have hxp : dist x (γ t₀) = t₀ := hseg.dist_left ht₀.1.1 ht₀.1.2
  have hpc₀ : dist x (γ t₀) + dist (γ t₀) c₀ = D := by
    rw [hxp, hseg.dist_right ht₀.1.1 ht₀.1.2]
    ring
  refine ⟨γ t₀, ht₀.2, fun c hc => ?_⟩
  obtain ⟨m, -, hmx, hmc, hmp⟩ := hT.exists_median hgeo x (γ t₀) c
  have hmC : m ∈ C := hcv ht₀.2 hc (by rw [dist_comm (γ t₀) m] at hmp ⊢; linarith)
  have hmx0 : dist x m + dist m c₀ = D := dist_add_dist_eq_trans hmx hpc₀
  have hdm : dist x m ≤ t₀ := by
    rw [← hxp]
    linarith [dist_nonneg (x := m) (y := γ t₀)]
  have hmeq : m = γ (dist x m) := by
    have hmem : dist x m ∈ Icc 0 D := ⟨dist_nonneg, hdm.trans ht₀.1.2⟩
    refine eq_of_dist_add_dist_eq hT hmx0 ?_ (hseg.dist_left hmem.1 hmem.2).symm
    rw [hseg.dist_left hmem.1 hmem.2, hseg.dist_right hmem.1 hmem.2]
    ring
  have hle : t₀ ≤ dist x m := by
    refine csInf_le ⟨0, fun t ht => ht.1.1⟩ ⟨⟨dist_nonneg, hdm.trans ht₀.1.2⟩, ?_⟩
    rw [Set.mem_preimage, ← hmeq]
    exact hmC
  have hmp0 : dist m (γ t₀) = 0 := by linarith
  rw [dist_eq_zero.1 hmp0] at hmc
  exact hmc

variable {H : Type*} [Group H] [MulAction H X] [IsIsometricSMul H X]

/-- For a group acting by isometries on a `0`-hyperbolic metric space, the fixed set of
each group element contains every point between any two of its points. -/
public theorem isConvexSubtree_fixedPoints (hT : IsDeltaHyperbolic X 0) (g : H) :
    IsConvexSubtree {x : X | g • x = x} := by
  intro y z w hy hz hw
  refine eq_of_dist_add_dist_eq hT (x := y) (y := z) ?_ hw ?_
  · simp only [Set.mem_ofPred_eq] at hy hz
    rw [← hy, ← hz, dist_smul, dist_smul, dist_smul]
    exact hw
  · simp only [Set.mem_ofPred_eq] at hy
    rw [← hy, dist_smul, hy]

/-- **Gates and isometries.** For an isometry `g` of a real tree, if `p` is a gate of `x` in the
fixed set of `g`, then `p` lies between `x` and `g • x` and is equidistant from them. -/
private theorem dist_smul_eq_of_gate (hT : IsDeltaHyperbolic X 0) (hgeo : IsGeodesicSpace X)
    {g : H} {x p : X} (hp : g • p = p)
    (hgate : ∀ c, g • c = c → dist x p + dist p c = dist x c) :
    dist x p + dist p (g • x) = dist x (g • x) ∧ dist p (g • x) = dist x p := by
  have hpgx : dist p (g • x) = dist x p := by
    rw [← hp, dist_smul, hp, dist_comm]
  obtain ⟨m, hpm, hmp, hmgx, -⟩ := hT.exists_median hgeo p x (g • x)
  -- `g • m` lies between `p` and `g • x` at the same distance from `p` as `m`
  have hgm : g • m = m := by
    refine eq_of_dist_add_dist_eq hT (x := p) (y := g • x) ?_ hmgx ?_
    · rw [← hp, dist_smul, dist_smul, dist_smul]
      exact hmp
    · rw [← hp, dist_smul, hp]
  have h1 := hgate m hgm
  rw [dist_comm p x] at hmp
  have hm0 : dist p m = 0 := by
    rw [dist_comm p m] at h1
    have := dist_comm x m
    have := dist_comm m p
    linarith [dist_nonneg (x := p) (y := m)]
  rw [hpm, gromovProduct_eq] at hm0
  refine ⟨?_, hpgx⟩
  rw [dist_comm p x] at hm0
  linarith

/-- For a group acting by isometries on a real tree (a geodesic 0-hyperbolic metric space),
if `g` fixes some point, then `d(x, g² • x) ≤ d(x, g • x)` for every point `x`. -/
public theorem dist_sq_le_of_exists_fixed (hT : IsDeltaHyperbolic X 0)
    (hgeo : IsGeodesicSpace X)
    {g : H} (hfix : ∃ y : X, g • y = y)
    (x : X) : dist x ((g ^ 2) • x) ≤ dist x (g • x) := by
  obtain ⟨p, hp, hgate⟩ := hT.exists_gate hgeo
    (isClosed_fixedPoints (isometry_smul X g).continuous)
    (hT.isConvexSubtree_fixedPoints g) hfix x
  have hp' : g • p = p := hp
  obtain ⟨h1, h2⟩ := hT.dist_smul_eq_of_gate hgeo (g := g) hp' fun c hc => hgate c hc
  have hg2 : (g ^ 2) • x = g • g • x := by rw [pow_two, mul_smul]
  have h3 : dist p ((g ^ 2) • x) = dist x p := by
    rw [hg2, ← hp', dist_smul, hp', ← hp', dist_smul, hp', dist_comm]
  have := dist_triangle x p ((g ^ 2) • x)
  linarith

/-- **Products of elliptic isometries with disjoint fixed sets.** If `a` and `b` fix points of a
real tree but no common point, then `a * b` fixes no point. -/
private theorem not_exists_fixed_mul (hT : IsDeltaHyperbolic X 0)
    (hgeo : IsGeodesicSpace X)
    {a b : H} (ha : ∃ y : X, a • y = y)
    (hb : ∃ y : X, b • y = y) (hdisj : ∀ y : X, a • y = y → b • y ≠ y) :
    ¬ ∃ y : X, (a * b) • y = y := by
  intro hab
  obtain ⟨y₀, hy₀⟩ := hb
  obtain ⟨p, hp, hpg⟩ := hT.exists_gate hgeo
    (isClosed_fixedPoints (isometry_smul X a).continuous)
    (hT.isConvexSubtree_fixedPoints a) ha y₀
  obtain ⟨q, hq, hqg⟩ := hT.exists_gate hgeo
    (isClosed_fixedPoints (isometry_smul X b).continuous)
    (hT.isConvexSubtree_fixedPoints b) ⟨y₀, hy₀⟩ p
  have hp' : a • p = p := hp
  have hq' : b • q = q := hq
  have hD : 0 < dist p q := dist_pos.2 fun h => hdisj p hp' (h ▸ hq')
  -- `p` is the gate of `q` in the fixed set of `a`
  have hpq : ∀ c, a • c = c → dist q p + dist p c = dist q c := by
    obtain ⟨p', hp'', hp'g⟩ := hT.exists_gate hgeo
      (isClosed_fixedPoints (isometry_smul X a).continuous)
      (hT.isConvexSubtree_fixedPoints a) ha q
    have e1 := hpg p' hp''
    have e2 := hqg y₀ hy₀
    have e3 := hp'g p hp
    have e4 := dist_triangle y₀ q p'
    have hpp : p' = p := by
      rw [← dist_eq_zero]
      have := dist_comm y₀ p; have := dist_comm q y₀; have := dist_comm p' p
      have := dist_comm q p; have := dist_comm p q
      linarith [dist_nonneg (x := p) (y := p')]
    rw [← hpp]
    exact hp'g
  -- the gromov product form of a point between
  have gp : ∀ {u v w : X}, dist u v + dist v w = dist u w → gromovProduct v u w = 0 := by
    intro u v w h
    rw [gromovProduct_eq, dist_comm v u]
    linarith
  -- step A: `q`, `p`, `a q`
  obtain ⟨hA1, hA2⟩ := hT.dist_smul_eq_of_gate hgeo (g := a) hp' fun c hc => hpq c hc
  -- step B: `q` is the gate of `a q` in the fixed set of `b`
  have hB : ∀ c, b • c = c → dist (a • q) q + dist q c = dist (a • q) c := by
    intro c hc
    have hcat := dist_eq_of_concat hT (u := a • q) (p := p) (q := q) (c := c)
      (by rw [gromovProduct_comm]; exact gp hA1) (gp (hqg c hc)) hD
    have : dist (a • q) q = dist (a • q) p + dist p q := by
      rw [dist_comm (a • q) q, ← hA1, dist_comm (a • q) p, dist_comm q p]; ring
    rw [hcat, this]
  obtain ⟨hC1, hC2⟩ := hT.dist_smul_eq_of_gate hgeo (g := b) (x := a • q) hq'
    fun c hc => hB c hc
  -- step D: `p` is the gate of `b a q` in the fixed set of `a`
  have hqp_aq : gromovProduct q p (a • q) = dist q p := by
    rw [gromovProduct_eq]
    linarith
  have hD' : 0 < dist q p := by rw [dist_comm]; exact hD
  have hbaq_p : gromovProduct q (b • a • q) p = 0 := by
    have h4 := hT.four_point q (b • a • q) p (a • q)
    have h5 : gromovProduct q (b • a • q) (a • q) = 0 := by
      rw [gromovProduct_comm]; exact gp hC1
    rw [h5, hqp_aq] at h4
    have := gromovProduct_nonneg q (b • a • q) p
    rcases min_le_iff.1 (by linarith :
      min (gromovProduct q (b • a • q) p) (dist q p) ≤ 0) with h' | h' <;> linarith
  have hE0 : ∀ c, a • c = c →
      dist (b • a • q) p + dist p c = dist (b • a • q) c := by
    intro c hc
    have hcat := dist_eq_of_concat hT (u := b • a • q) (p := q) (q := p) (c := c) hbaq_p
      (gp (hpq c hc)) hD'
    have : dist (b • a • q) p = dist (b • a • q) q + dist q p := by
      have := dist_eq_of_concat hT (u := b • a • q) (p := q) (q := p) (c := p) hbaq_p
        (by rw [gromovProduct_eq, dist_self, dist_comm q p]; ring) hD'
      rw [this, dist_self, add_zero]
    rw [hcat, this]
  obtain ⟨hE1, hE2⟩ := hT.dist_smul_eq_of_gate hgeo (g := a) (x := b • a • q) hp'
    fun c hc => hE0 c hc
  -- distances
  have dA : dist q (a • q) = 2 * dist p q := by rw [← hA1, hA2, dist_comm q p]; ring
  have dC : dist q (b • a • q) = 2 * dist p q := by
    rw [hC2, dist_comm (a • q) q, dA]
  have dBp : dist (b • a • q) p = 3 * dist p q := by
    have := dist_eq_of_concat hT (u := b • a • q) (p := q) (q := p) (c := p) hbaq_p
      (by rw [gromovProduct_eq, dist_self, dist_comm q p]; ring) hD'
    rw [this, dist_self, add_zero, dist_comm, dC, dist_comm q p]; ring
  -- `d(q, a b a q) = 4 d(p, q)`
  have hq_baq : gromovProduct p q (b • a • q) = dist p q := by
    rw [gromovProduct_eq, dist_comm p (b • a • q), dBp, dC]; ring
  have hfin : gromovProduct p (a • b • a • q) q = 0 := by
    have h4 := hT.four_point p (a • b • a • q) q (b • a • q)
    have h5 : gromovProduct p (a • b • a • q) (b • a • q) = 0 := by
      rw [gromovProduct_comm]; exact gp hE1
    rw [h5, hq_baq] at h4
    have := gromovProduct_nonneg p (a • b • a • q) q
    rcases min_le_iff.1 (by linarith :
      min (gromovProduct p (a • b • a • q) q) (dist p q) ≤ 0) with h' | h' <;> linarith
  have dF : dist q (a • b • a • q) = 4 * dist p q := by
    rw [gromovProduct_eq] at hfin
    have : dist p (a • b • a • q) = 3 * dist p q := by rw [hE2, dBp]
    rw [dist_comm p (a • b • a • q)] at this
    rw [dist_comm p (a • b • a • q)] at hfin
    rw [dist_comm q (a • b • a • q)]
    linarith
  -- contradiction with ellipticity of `a * b`
  have key := hT.dist_sq_le_of_exists_fixed hgeo hab q
  have e1 : ((a * b) ^ 2) • q = a • b • a • q := by
    rw [pow_two, mul_smul, mul_smul, mul_smul, hq']
  have e2 : (a * b) • q = a • q := by rw [mul_smul, hq']
  rw [e1, e2, dF, dA] at key
  linarith

/-- **Helly's property for three convex subsets of a real tree.** -/
private theorem inter_inter_nonempty (hT : IsDeltaHyperbolic X 0) (hgeo : IsGeodesicSpace X)
    {A B C : Set X} (hA : IsConvexSubtree A)
    (hB : IsConvexSubtree B) (hC : IsConvexSubtree C) (hAB : (A ∩ B).Nonempty)
    (hBC : (B ∩ C).Nonempty) (hAC : (A ∩ C).Nonempty) : (A ∩ B ∩ C).Nonempty := by
  obtain ⟨x, hxB, hxC⟩ := hBC
  obtain ⟨y, hyA, hyC⟩ := hAC
  obtain ⟨z, hzA, hzB⟩ := hAB
  obtain ⟨m, -, hxy, hxz, hyz⟩ := hT.exists_median hgeo x y z
  exact ⟨m, ⟨hA hyA hzA hyz, hB hxB hzB hxz⟩, hC hxC hyC hxy⟩

private theorem isConvexSubtree_inter {A B : Set X} (hA : IsConvexSubtree A)
    (hB : IsConvexSubtree B) :
    IsConvexSubtree (A ∩ B) :=
  fun _ _ _ hy hz hw => ⟨hA hy.1 hz.1 hw, hB hy.2 hz.2 hw⟩

/-- **Helly's property for convex subsets of a real tree.** Finitely many pairwise intersecting
convex subsets of a real tree have a common point. -/
private theorem biInter_nonempty (hT : IsDeltaHyperbolic X 0) (hgeo : IsGeodesicSpace X)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (C : ι → Set X) (hc : ∀ i ∈ s, IsConvexSubtree (C i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, (C i ∩ C j).Nonempty) : (⋂ i ∈ s, C i).Nonempty := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨x, hx, -⟩ := hpair a (Finset.mem_insert_self a ∅) a (Finset.mem_insert_self a ∅)
      exact ⟨x, by simpa using hx⟩
    · have key := ih hne (fun i => C a ∩ C i)
        (fun i hi => isConvexSubtree_inter (hc a (Finset.mem_insert_self a s))
          (hc i (Finset.mem_insert_of_mem hi)))
        (fun i hi j hj => by
          obtain ⟨x, ⟨⟨h1, h2⟩, h3⟩⟩ := hT.inter_inter_nonempty hgeo
            (hc a (Finset.mem_insert_self a s)) (hc i (Finset.mem_insert_of_mem hi))
            (hc j (Finset.mem_insert_of_mem hj))
            (hpair a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi))
            (hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
            (hpair a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj))
          exact ⟨x, ⟨h1, h2⟩, ⟨h1, h3⟩⟩)
      obtain ⟨x, hx⟩ := key
      simp only [Set.mem_iInter] at hx
      obtain ⟨i₀, hi₀⟩ := hne
      refine ⟨x, ?_⟩
      simp only [Finset.mem_insert, Set.mem_iInter]
      rintro i (rfl | hi)
      · exact (hx i₀ hi₀).1
      · exact (hx i hi).2

/-- **Serre’s fixed point lemma.** Let a group act by isometries on a real tree (a geodesic
0-hyperbolic metric space). For a finite nonempty family `s` of group elements, if each `s i`
and each product `s i * s j` fixes some point (possibly different for each element or product),
one point is fixed by every `s i`. -/
public theorem exists_forall_fixed (hT : IsDeltaHyperbolic X 0) (hgeo : IsGeodesicSpace X)
    {κ : Type*} [Finite κ] [Nonempty κ]
    (s : κ → H) (h1 : ∀ i, ∃ y : X, s i • y = y) (h2 : ∀ i j, ∃ y : X, (s i * s j) • y = y) :
    ∃ y : X, ∀ i, s i • y = y := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨y, hy⟩ := hT.biInter_nonempty hgeo Finset.univ Finset.univ_nonempty
    (fun i => {x : X | s i • x = x}) (fun i _ => hT.isConvexSubtree_fixedPoints (s i))
    (fun i _ j _ => by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty] at hcon
      exact hT.not_exists_fixed_mul hgeo (h1 i) (h1 j)
        (fun y hi hj => (Set.eq_empty_iff_forall_notMem.1 hcon y) ⟨hi, hj⟩) (h2 i j))
  simp only [Set.mem_iInter, Finset.mem_univ, true_implies] at hy
  exact ⟨y, hy⟩

end IsDeltaHyperbolic

end Metric
