/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import MathlibExt.GroupTheory.HyperbolicGroup
public import MathlibExt.Topology.MetricSpace.RealTree
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import MathlibExt.GroupTheory.GroupGrowthGenerators
import MathlibExt.GroupTheory.HyperbolicGroup.Internal.Segments

/-!
# Limit trees of divergent sequences of homomorphisms

`Group.Generators.exists_limitTree` gives an isometric action on a real tree with
bounds on tripod stabilizers and on commutators of elements almost fixing a segment.

## References

* M. Bestvina, *Degenerations of the hyperbolic space*, Duke Math. J. 56 (1988).
* F. Paulin, *Topologie de Gromov équivariante, structures hyperboliques et arbres réels*,
  Invent. Math. 94 (1988).
-/

universe u v

open Filter Set Topology Metric Metric.Hyperbolic.Internal Group.Generators.Internal
open scoped NNReal commutatorElement

namespace Group

section StableKernel

variable {G H : Type*} [Group G] [Group H]

/-- **Stable kernel.** For a sequence of homomorphisms `φ k : G →* H` and an ultrafilter `ω` on
`ℕ`, the stable kernel is the subgroup of the `g ∈ G` with `φ k g = 1` for `ω`-almost every
`k`. -/
@[expose] public def stableKernel (ω : Ultrafilter ℕ) (φ : ℕ → G →* H) : Subgroup G where
  carrier := {g | ∀ᶠ k in ω, φ k g = 1}
  one_mem' := Eventually.of_forall fun k => map_one (φ k)
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb] with k h1 h2
    simp only [map_mul, h1, h2, mul_one]
  inv_mem' {a} ha := by
    filter_upwards [ha] with k h
    simp only [map_inv, h, inv_one]

/-- Membership in the stable kernel means vanishing almost everywhere. -/
private theorem mem_stableKernel {ω : Ultrafilter ℕ} {φ : ℕ → G →* H} {g : G} :
    g ∈ stableKernel ω φ ↔ ∀ᶠ k in ω, φ k g = 1 :=
  Iff.rfl

/-- For groups `G, H`, an ultrafilter `ω` on `ℕ` and homomorphisms `φ k : G →* H`,
the subgroup of elements killed `ω`-almost everywhere is normal in `G`. -/
public instance instNormalStableKernel (ω : Ultrafilter ℕ) (φ : ℕ → G →* H) :
    (stableKernel ω φ).Normal :=
  ⟨fun n hn g => mem_stableKernel.2 (by
    filter_upwards [mem_stableKernel.1 hn] with k h
    simp only [map_mul, map_inv, h, mul_one, mul_inv_cancel])⟩

/-- **Finitely many commutators modulo a normal subgroup.** Let `S` be a subgroup and `K` a normal
subgroup of `G`. If among any `N + 1` commutators of elements of `S` two agree modulo `K`, then
the image of `S` in `G ⧸ K` has finite commutator subgroup (by Schur's theorem in Mathlib). -/
private theorem finite_commutator_map_of_forall (K : Subgroup G) [K.Normal] (S : Subgroup G) (N : ℕ)
    (h : ∀ g h : Fin (N + 1) → G, (∀ j, g j ∈ S) → (∀ j, h j ∈ S) →
      ∃ i j, i ≠ j ∧ ⁅g i, h i⁆⁻¹ * ⁅g j, h j⁆ ∈ K) :
    Finite (_root_.commutator (S.map (QuotientGroup.mk' K))) := by
  set Q := S.map (QuotientGroup.mk' K)
  suffices hfin : (commutatorSet Q).Finite by
    have : Finite (commutatorSet Q) := hfin.to_subtype
    infer_instance
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
  let e : Fin (N + 1) ≃ t := (t.equivFinOfCardEq hcard).symm
  have hmem : ∀ j, ∃ x y : Q, ⁅x, y⁆ = ((e j : t) : Q) := fun j =>
    ht (Finset.mem_coe.2 (e j).2)
  choose x y hxy using hmem
  have hlift : ∀ q : Q, ∃ g ∈ S, QuotientGroup.mk' K g = q := fun q => by
    obtain ⟨g, hg, hgq⟩ := Subgroup.mem_map.1 q.2
    exact ⟨g, hg, hgq⟩
  choose gx hgxS hgx using fun j => hlift (x j)
  choose gy hgyS hgy using fun j => hlift (y j)
  obtain ⟨i, j, hij, hK⟩ := h gx gy hgxS hgyS
  apply hij
  apply e.injective
  apply Subtype.ext
  rw [← hxy i, ← hxy j]
  apply Subtype.ext
  have hc : ∀ k, ((⁅x k, y k⁆ : Q) : G ⧸ K) = QuotientGroup.mk' K ⁅gx k, gy k⁆ := fun k => by
    rw [map_commutatorElement, hgx k, hgy k]
    exact map_commutatorElement Q.subtype (x k) (y k)
  rw [hc i, hc j, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply]
  exact QuotientGroup.eq.2 hK

end StableKernel

end Group

/-! ### Tripods in hyperbolic spaces -/

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- **Two of three Gromov products are small.** In a `δ`-hyperbolic space,
`min ((p ∣ a)_o, (p ∣ b)_o) ≤ (a ∣ b)_o + δ`. -/
private theorem IsDeltaHyperbolic.min_gromovProduct_le (h : IsDeltaHyperbolic X δ) (o p a b : X) :
    min (gromovProduct o p a) (gromovProduct o p b) ≤ gromovProduct o a b + δ := by
  have := h.four_point o a p b
  rw [gromovProduct_comm o a p] at this
  linarith

/-- The key estimate for one leg of a tripod moved by an isometry. -/
private theorem IsDeltaHyperbolic.dist_ge_of_good_leg (h : IsDeltaHyperbolic X δ) {η : ℝ} {o x : X}
    {f : X → X} (hf : Isometry f) (h1 : gromovProduct o (f o) x ≤ η + δ)
    (h2 : gromovProduct (f o) o (f x) ≤ η + δ) (hs : 2 * η + 3 * δ < dist o (f o)) :
    2 * dist o x + dist o (f o) - 4 * η - 6 * δ ≤ dist x (f x) := by
  have hfox : dist (f o) (f x) = dist o x := hf.dist_eq o x
  -- `d(o, f x) ≥ d(o, x) + s - 2 (η + δ)`
  have e1 : dist o x + dist o (f o) - 2 * (η + δ) ≤ dist o (f x) := by
    rw [gromovProduct_eq, hfox, dist_comm (f o) o] at h2
    linarith
  -- `(f x ∣ f o)_o ≥ s - η - δ`
  have e2 : dist o (f o) - η - δ ≤ gromovProduct o (f x) (f o) := by
    rw [gromovProduct_eq, dist_comm (f x) (f o), hfox]
    linarith
  have e3 := h.four_point o x (f x) (f o)
  rw [gromovProduct_comm o x (f o)] at e3
  have e4 : gromovProduct o x (f x) ≤ η + 2 * δ := by
    by_contra hc
    push Not at hc
    have : η + 2 * δ < min (gromovProduct o x (f x)) (gromovProduct o (f x) (f o)) :=
      lt_min hc (by linarith)
    linarith
  rw [gromovProduct_eq] at e4
  linarith

/-- **Isometries almost fixing a tripod almost fix its centre.** Let `X` be `δ`-hyperbolic, let
`o` be an `η`-centre of `a, b, c` with `d(o, a), d(o, b), d(o, c) ≥ L`, and let `f` be an
isometry moving `a`, `b` and `c` by at most `ε ≤ 2 L`. Then `d(o, f o) ≤ 4 η + 6 δ`. -/
private theorem IsDeltaHyperbolic.dist_le_of_tripod (h : IsDeltaHyperbolic X δ) {η ε L : ℝ}
    {o a b c : X} (hab : gromovProduct o a b ≤ η) (hbc : gromovProduct o b c ≤ η)
    (hac : gromovProduct o a c ≤ η) (ha : L ≤ dist o a) (hb : L ≤ dist o b)
    (hc : L ≤ dist o c) (hε : ε ≤ 2 * L) {f : X → X} (hf : Isometry f)
    (hfa : dist a (f a) ≤ ε) (hfb : dist b (f b) ≤ ε) (hfc : dist c (f c) ≤ ε) :
    dist o (f o) ≤ 4 * η + 6 * δ := by
  have hη : 0 ≤ η := (gromovProduct_nonneg o a b).trans hab
  have hδ : 0 ≤ δ := h.nonneg
  by_contra hcon
  push Not at hcon
  have hs : 2 * η + 3 * δ < dist o (f o) := by linarith
  -- at least two legs are good at `o` and at least two are good at `f o`
  have m1 := h.min_gromovProduct_le o (f o) a b
  have m2 := h.min_gromovProduct_le o (f o) b c
  have m3 := h.min_gromovProduct_le o (f o) a c
  have n1 := h.min_gromovProduct_le (f o) o (f a) (f b)
  have n2 := h.min_gromovProduct_le (f o) o (f b) (f c)
  have n3 := h.min_gromovProduct_le (f o) o (f a) (f c)
  have iso : ∀ x y : X, gromovProduct (f o) (f x) (f y) = gromovProduct o x y := by
    intro x y
    simp only [gromovProduct_eq, hf.dist_eq]
  rw [iso] at n1 n2 n3
  have leg : ∀ x : X, L ≤ dist o x → dist x (f x) ≤ ε →
      gromovProduct o (f o) x ≤ η + δ → gromovProduct (f o) o (f x) ≤ η + δ → False := by
    intro x hx hfx g1 g2
    have := h.dist_ge_of_good_leg hf g1 g2 hs
    linarith
  have m1' : min (gromovProduct o (f o) a) (gromovProduct o (f o) b) ≤ η + δ := by linarith
  have m2' : min (gromovProduct o (f o) b) (gromovProduct o (f o) c) ≤ η + δ := by linarith
  have m3' : min (gromovProduct o (f o) a) (gromovProduct o (f o) c) ≤ η + δ := by linarith
  have n1' : min (gromovProduct (f o) o (f a)) (gromovProduct (f o) o (f b)) ≤ η + δ := by
    linarith
  have n2' : min (gromovProduct (f o) o (f b)) (gromovProduct (f o) o (f c)) ≤ η + δ := by
    linarith
  have n3' : min (gromovProduct (f o) o (f a)) (gromovProduct (f o) o (f c)) ≤ η + δ := by
    linarith
  rcases min_le_iff.1 m1' with ga | gb <;>
  rcases min_le_iff.1 m2' with gb' | gc <;>
  rcases min_le_iff.1 m3' with ga' | gc' <;>
  rcases min_le_iff.1 n1' with ka | kb <;>
  rcases min_le_iff.1 n2' with kb' | kc <;>
  rcases min_le_iff.1 n3' with ka' | kc' <;>
  first
    | exact leg a ha hfa ‹_› ‹_›
    | exact leg b hb hfb ‹_› ‹_›
    | exact leg c hc hfc ‹_› ‹_›

/-- **Centres from points between.** In a `δ`-hyperbolic space, let `m` lie between `a` and `b`
with `(b ∣ c)_a - 1 ≤ d(a, m) ≤ (b ∣ c)_a`. Then `(a ∣ c)_m ≤ δ` and `(b ∣ c)_m ≤ δ + 1`, and
`(a ∣ b)_m = 0`. -/
private theorem IsDeltaHyperbolic.gromovProduct_le_of_between (h : IsDeltaHyperbolic X δ)
    {a b c m : X}
    (hm : dist a m + dist m b = dist a b) (h1 : gromovProduct a b c - 1 ≤ dist a m)
    (h2 : dist a m ≤ gromovProduct a b c) :
    gromovProduct m a b = 0 ∧ gromovProduct m a c ≤ δ ∧ gromovProduct m b c ≤ δ + 1 := by
  -- `(m ∣ c)_a ≥ d(a, m) - δ`
  have hmb : gromovProduct a m b = dist a m := by
    rw [gromovProduct_eq]; linarith
  have e := h.four_point a m b c
  rw [hmb] at e
  have e' : dist a m - δ ≤ gromovProduct a m c := by
    have : min (dist a m) (gromovProduct a b c) = dist a m := min_eq_left h2
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [gromovProduct_eq, dist_comm m a]; linarith
  · rw [gromovProduct_eq] at e' ⊢
    rw [dist_comm m a]
    linarith
  · rw [gromovProduct_eq] at e' h1 ⊢
    linarith

/-- **Uniqueness of centres in `0`-hyperbolic spaces.** In a `0`-hyperbolic space, two points `o`
and `m` that are `0`-centres of `a, b, c` are at distance `0`. -/
private theorem eq_of_isCentre_zero (h : IsDeltaHyperbolic X 0) {a b c o m : X}
    (hab : gromovProduct o a b = 0) (hbc : gromovProduct o b c = 0)
    (hac : gromovProduct o a c = 0) (hab' : gromovProduct m a b = 0)
    (hbc' : gromovProduct m b c = 0) (hac' : gromovProduct m a c = 0) : dist o m = 0 := by
  have m1 := h.min_gromovProduct_le o m a b
  have m2 := h.min_gromovProduct_le o m b c
  have m3 := h.min_gromovProduct_le o m a c
  have n1 := h.min_gromovProduct_le m o a b
  have n2 := h.min_gromovProduct_le m o b c
  have n3 := h.min_gromovProduct_le m o a c
  have leg : ∀ x : X, gromovProduct o m x ≤ 0 → gromovProduct m o x ≤ 0 → dist o m = 0 := by
    intro x g1 g2
    rw [gromovProduct_eq] at g1 g2
    have := dist_nonneg (x := o) (y := m)
    rw [dist_comm m o] at g2
    linarith
  have m1' : min (gromovProduct o m a) (gromovProduct o m b) ≤ 0 := by linarith
  have m2' : min (gromovProduct o m b) (gromovProduct o m c) ≤ 0 := by linarith
  have m3' : min (gromovProduct o m a) (gromovProduct o m c) ≤ 0 := by linarith
  have n1' : min (gromovProduct m o a) (gromovProduct m o b) ≤ 0 := by linarith
  have n2' : min (gromovProduct m o b) (gromovProduct m o c) ≤ 0 := by linarith
  have n3' : min (gromovProduct m o a) (gromovProduct m o c) ≤ 0 := by linarith
  rcases min_le_iff.1 m1' with ga | gb <;>
  rcases min_le_iff.1 m2' with gb' | gc <;>
  rcases min_le_iff.1 m3' with ga' | gc' <;>
  rcases min_le_iff.1 n1' with ka | kb <;>
  rcases min_le_iff.1 n2' with kb' | kc <;>
  rcases min_le_iff.1 n3' with ka' | kc' <;>
  first
    | exact leg a ‹_› ‹_›
    | exact leg b ‹_› ‹_›
    | exact leg c ‹_› ‹_›

end Metric

namespace Group.Generators

/-! ### Limits along an ultrafilter -/

/-- **Bounded sequences converge along an ultrafilter.** -/
private theorem exists_tendsto_of_eventually_abs_le {ω : Ultrafilter ℕ} {a : ℕ → ℝ} {M : ℝ}
    (h : ∀ᶠ k in ω, |a k| ≤ M) : ∃ x, Tendsto a ω (𝓝 x) := by
  have hmem : Icc (-M) M ∈ ω.map a := by
    rw [Ultrafilter.mem_map]
    exact Ultrafilter.mem_coe.1 (h.mono fun k hk => abs_le.1 hk)
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (ω.map a) hmem
  exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩

/-! ### Rescaled sequences -/

variable {X : Type*} [PseudoMetricSpace X]

/-- **Rescaled sequences.** For an ultrafilter `ω` on `ℕ`, scales `μ k ≥ 0` and base points
`o k ∈ X`, the sequences `p` in `X` with `dist (p k) (o k) ≤ M μ k` for `ω`-almost every `k`,
for some `M`. -/
@[ext]
private structure ConeSeq (ω : Ultrafilter ℕ) (μ : ℕ → ℝ≥0) (o : ℕ → X) where
  /-- The underlying sequence. -/
  seq : ℕ → X
  /-- The sequence stays at distance `O(μ k)` from the base points. -/
  bdd : ∃ M : ℝ, ∀ᶠ k in ω, dist (seq k) (o k) ≤ M * μ k

namespace ConeSeq

variable {ω : Ultrafilter ℕ} {μ : ℕ → ℝ≥0} {o : ℕ → X}

private theorem exists_eventually_abs_le (p q : ConeSeq ω μ o) :
    ∃ M : ℝ, ∀ᶠ k in ω, |dist (p.seq k) (q.seq k) / μ k| ≤ M := by
  obtain ⟨Mp, hp⟩ := p.bdd
  obtain ⟨Mq, hq⟩ := q.bdd
  refine ⟨max (Mp + Mq) 0, ?_⟩
  filter_upwards [hp, hq] with k hpk hqk
  have hμ : (0 : ℝ) ≤ μ k := (μ k).coe_nonneg
  rw [abs_of_nonneg (div_nonneg dist_nonneg hμ)]
  rcases hμ.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact le_max_right _ _
  · rw [div_le_iff₀ hpos]
    calc dist (p.seq k) (q.seq k) ≤ dist (p.seq k) (o k) + dist (q.seq k) (o k) :=
          dist_triangle_right _ _ _
      _ ≤ Mp * μ k + Mq * μ k := add_le_add hpk hqk
      _ = (Mp + Mq) * μ k := by ring
      _ ≤ max (Mp + Mq) 0 * μ k := mul_le_mul_of_nonneg_right (le_max_left _ _) hμ

/-- The rescaled distance of two sequences along `ω`. -/
private noncomputable def coneDist (p q : ConeSeq ω μ o) : ℝ :=
  limUnder (ω : Filter ℕ) fun k => dist (p.seq k) (q.seq k) / μ k

private theorem tendsto_coneDist (p q : ConeSeq ω μ o) :
    Tendsto (fun k => dist (p.seq k) (q.seq k) / μ k) ω (𝓝 (coneDist p q)) := by
  obtain ⟨M, hM⟩ := exists_eventually_abs_le p q
  exact tendsto_nhds_limUnder (exists_tendsto_of_eventually_abs_le hM)

/-- The rescaled distance makes these sequences a pseudometric space. -/
private noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (ConeSeq ω μ o) where
  dist := coneDist
  dist_self p := by
    refine tendsto_nhds_unique (tendsto_coneDist p p) ?_
    simp
  dist_comm p q := by
    unfold coneDist
    congr 1
    funext k
    rw [dist_comm]
  dist_triangle p q r := by
    refine le_of_tendsto_of_tendsto (tendsto_coneDist p r)
      ((tendsto_coneDist p q).add (tendsto_coneDist q r)) (Eventually.of_forall fun k => ?_)
    change dist (p.seq k) (r.seq k) / μ k ≤
      dist (p.seq k) (q.seq k) / μ k + dist (q.seq k) (r.seq k) / μ k
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (μ k).coe_nonneg

private theorem tendsto_dist (p q : ConeSeq ω μ o) :
    Tendsto (fun k => dist (p.seq k) (q.seq k) / μ k) ω (𝓝 (dist p q)) := by
  rw [show dist p q = coneDist p q from rfl]
  exact tendsto_coneDist p q

private theorem dist_eq_of_tendsto {p q : ConeSeq ω μ o} {d : ℝ}
    (h : Tendsto (fun k => dist (p.seq k) (q.seq k) / μ k) ω (𝓝 d)) : dist p q = d :=
  tendsto_nhds_unique (tendsto_dist p q) h

private theorem tendsto_gromovProduct (w x y : ConeSeq ω μ o) :
    Tendsto (fun k => gromovProduct (w.seq k) (x.seq k) (y.seq k) / μ k) ω
      (𝓝 (gromovProduct w x y)) := by
  have := (((tendsto_dist w x).add (tendsto_dist w y)).sub (tendsto_dist x y)).div_const 2
  rw [gromovProduct_eq]
  refine this.congr fun k => ?_
  simp only [gromovProduct_eq]
  ring

/-- **Rescaled limits of a hyperbolic space are `0`-hyperbolic.** If `X` is `δ`-hyperbolic and
`μ k → ∞` along `ω`, the rescaled sequences form a `0`-hyperbolic pseudometric space. -/
private theorem isDeltaHyperbolic_zero {δ : ℝ} (hX : IsDeltaHyperbolic X δ)
    (hμ : Tendsto (fun k => (μ k : ℝ)) ω atTop) : IsDeltaHyperbolic (ConeSeq ω μ o) 0 := by
  refine ⟨le_rfl, fun w x y z => ?_⟩
  have hδ : Tendsto (fun k => δ / μ k) ω (𝓝 0) := tendsto_const_nhds.div_atTop hμ
  refine le_of_tendsto_of_tendsto
    (((tendsto_gromovProduct w x y).min (tendsto_gromovProduct w y z)).sub hδ)
    (tendsto_gromovProduct w x z) ?_
  filter_upwards [hμ.eventually_gt_atTop 0] with k hk
  rw [min_div_div_right hk.le, ← sub_div]
  exact div_le_div_of_nonneg_right (hX.four_point _ _ _ _) hk.le

private theorem tendsto_floor_div {t : ℝ} (ht : 0 ≤ t) (hμ : Tendsto (fun k => (μ k : ℝ)) ω atTop) :
    Tendsto (fun k => (⌊t * μ k⌋₊ : ℝ) / μ k) ω (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht).comp hμ

/-- **The metric quotient of the rescaled limit is geodesic.** If `X` has unit chains and
`μ k → ∞` along `ω`, the metric quotient of the rescaled sequences is a geodesic space. -/
private theorem isGeodesicSpace (hX : HasUnitChains X) (hμ : Tendsto (fun k => (μ k : ℝ)) ω atTop) :
    IsGeodesicSpace (SeparationQuotient (ConeSeq ω μ o)) := by
  intro P Q
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk P
  obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk Q
  choose n c hc0 hcn hcd using fun k => hX (p.seq k) (q.seq k)
  have hn : ∀ k, (n k : ℝ) = dist (p.seq k) (q.seq k) := fun k => by
    rw [← hc0 k, ← hcn k, hcd k 0 (Nat.zero_le _) (n k) le_rfl]
    simp
  obtain ⟨Mp, hMp⟩ := p.bdd
  obtain ⟨Mq, hMq⟩ := q.bdd
  let f : ℕ → ℝ → ℕ := fun k t => min ⌊t * μ k⌋₊ (n k)
  have hf : ∀ k t, f k t ≤ n k := fun k t => min_le_right _ _
  let r : ℝ → ConeSeq ω μ o := fun t => ⟨fun k => c k (f k t), by
    refine ⟨2 * Mp + Mq, ?_⟩
    filter_upwards [hMp, hMq] with k h1 h2
    have e1 : dist (c k (f k t)) (c k 0) = f k t := by
      rw [hcd k _ (hf k t) 0 (Nat.zero_le _)]; simp
    have e2 : dist (p.seq k) (q.seq k) ≤ (Mp + Mq) * μ k := by
      calc dist (p.seq k) (q.seq k) ≤ dist (p.seq k) (o k) + dist (q.seq k) (o k) :=
            dist_triangle_right _ _ _
        _ ≤ Mp * μ k + Mq * μ k := add_le_add h1 h2
        _ = (Mp + Mq) * μ k := by ring
    have e3 : (f k t : ℝ) ≤ n k := by exact_mod_cast hf k t
    calc dist (c k (f k t)) (o k) ≤ dist (c k (f k t)) (c k 0) + dist (c k 0) (o k) :=
          dist_triangle _ _ _
      _ = f k t + dist (p.seq k) (o k) := by rw [e1, hc0]
      _ ≤ (Mp + Mq) * μ k + Mp * μ k := by rw [← hn k] at e2; linarith
      _ = (2 * Mp + Mq) * μ k := by ring⟩
  set D := dist p q with hD
  have hlim : ∀ t, 0 ≤ t → Tendsto (fun k => (f k t : ℝ) / μ k) ω (𝓝 (min t D)) := by
    intro t ht
    have h1 := (tendsto_floor_div ht hμ).min (tendsto_dist p q)
    refine h1.congr' ?_
    filter_upwards [hμ.eventually_gt_atTop 0] with k hk
    simp only [f, Nat.cast_min, hn k]
    rw [min_div_div_right hk.le]
  have hdist : ∀ s t, 0 ≤ s → 0 ≤ t →
      dist (r s) (r t) = |min s D - min t D| := by
    intro s t hs ht
    refine dist_eq_of_tendsto (((hlim s hs).sub (hlim t ht)).abs.congr' ?_)
    filter_upwards [hμ.eventually_gt_atTop 0] with k hk
    change |(f k s : ℝ) / μ k - (f k t : ℝ) / μ k| = dist (c k (f k s)) (c k (f k t)) / μ k
    rw [hcd k _ (hf k s) _ (hf k t), ← sub_div, abs_div, abs_of_pos hk]
  refine ⟨fun t => SeparationQuotient.mk (r t), ?_, ?_, ?_⟩
  · change SeparationQuotient.mk (r 0) = SeparationQuotient.mk p
    congr 1
    ext k
    change c k (min ⌊0 * μ k⌋₊ (n k)) = p.seq k
    simp [hc0]
  · rw [SeparationQuotient.dist_mk, ← hD, SeparationQuotient.mk_eq_mk,
      Metric.inseparable_iff]
    have hq : dist (r D) q = |min D D - D| := by
      refine dist_eq_of_tendsto (((hlim D dist_nonneg).sub (tendsto_dist p q)).abs.congr' ?_)
      filter_upwards [hμ.eventually_gt_atTop 0] with k hk
      change |(f k D : ℝ) / μ k - dist (p.seq k) (q.seq k) / μ k| =
        dist (c k (f k D)) (q.seq k) / μ k
      rw [← hn k, ← hcn k, hcd k _ (hf k D) _ le_rfl, ← sub_div, abs_div, abs_of_pos hk]
    rw [hq, min_self, sub_self, abs_zero]
  · intro s hs t ht
    rw [SeparationQuotient.dist_mk] at hs ht ⊢
    rw [hdist s t hs.1 ht.1, min_eq_left hs.2, min_eq_left ht.2]

end ConeSeq

/-- **Limits of `0`-hyperbolic pseudometric spaces.** The metric quotient of a `0`-hyperbolic
pseudometric space is `0`-hyperbolic. -/
private theorem isDeltaHyperbolic_separationQuotient {Y : Type*} [PseudoMetricSpace Y] {δ : ℝ}
    (h : IsDeltaHyperbolic Y δ) : IsDeltaHyperbolic (SeparationQuotient Y) δ := by
  refine ⟨h.1, fun w x y z => ?_⟩
  obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk w
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  obtain ⟨z, rfl⟩ := SeparationQuotient.surjective_mk z
  simpa only [gromovProduct_eq, SeparationQuotient.dist_mk] using h.four_point w x y z

/-- Gromov products in the metric quotient are those of representatives. -/
private theorem gromovProduct_mk {Y : Type*} [PseudoMetricSpace Y] (w x y : Y) :
    gromovProduct (SeparationQuotient.mk w) (SeparationQuotient.mk x)
      (SeparationQuotient.mk y) = gromovProduct w x y := by
  simp only [gromovProduct_eq, SeparationQuotient.dist_mk]

/-! ### Actions on the limit -/

variable {Γ : Type u} {G : Type v} [Group Γ] [Group G]

section Action

variable [MulAction Γ X] [IsIsometricSMul Γ X]

/-- **Linearly growing orbits of the base points.** Every `g ∈ G` moves the base points by
`O(μ k)` along `ω` under the homomorphisms `φ k`. -/
private def OrbitBounded (ω : Ultrafilter ℕ) (μ : ℕ → ℝ≥0) (o : ℕ → X) (φ : ℕ → G →* Γ) : Prop :=
  ∀ g : G, ∃ C : ℝ, ∀ᶠ k in ω, dist (φ k g • o k) (o k) ≤ C * μ k

/-- The rescaled sequences, with `G` acting through `φ`. -/
private def LimitSeq (ω : Ultrafilter ℕ) (μ : ℕ → ℝ≥0) (o : ℕ → X) (_φ : ℕ → G →* Γ) : Type _ :=
  ConeSeq ω μ o

namespace LimitSeq

variable {ω : Ultrafilter ℕ} {μ : ℕ → ℝ≥0} {o : ℕ → X} {φ : ℕ → G →* Γ}

/-- The rescaled distance of the underlying sequences. -/
private noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (LimitSeq ω μ o φ) :=
  inferInstanceAs (PseudoMetricSpace (ConeSeq ω μ o))

/-- The underlying sequence. -/
private def seq (p : LimitSeq ω μ o φ) : ℕ → X := ConeSeq.seq p

omit [MulAction Γ X] [IsIsometricSMul Γ X] in
private theorem tendsto_dist (p q : LimitSeq ω μ o φ) :
    Tendsto (fun k => dist (p.seq k) (q.seq k) / μ k) ω (𝓝 (dist p q)) :=
  ConeSeq.tendsto_dist (μ := μ) (o := o) p q

omit [MulAction Γ X] [IsIsometricSMul Γ X] in
private theorem dist_eq_of_tendsto {p q : LimitSeq ω μ o φ} {d : ℝ}
    (h : Tendsto (fun k => dist (p.seq k) (q.seq k) / μ k) ω (𝓝 d)) : dist p q = d :=
  tendsto_nhds_unique (tendsto_dist p q) h

omit [MulAction Γ X] [IsIsometricSMul Γ X] in
private theorem tendsto_gromovProduct (w x y : LimitSeq ω μ o φ) :
    Tendsto (fun k => gromovProduct (w.seq k) (x.seq k) (y.seq k) / μ k) ω
      (𝓝 (gromovProduct w x y)) :=
  ConeSeq.tendsto_gromovProduct (μ := μ) (o := o) w x y

variable [hφ : Fact (OrbitBounded ω μ o φ)]

/-- An element of `G` acts on a sequence termwise through the homomorphisms `φ k`. -/
private noncomputable instance instSMul : SMul G (LimitSeq ω μ o φ) where
  smul g p := (⟨fun k => φ k g • ConeSeq.seq p k, by
    obtain ⟨M, hM⟩ := ConeSeq.bdd p
    obtain ⟨C, hC⟩ := hφ.out g
    refine ⟨M + C, ?_⟩
    filter_upwards [hM, hC] with k h1 h2
    calc dist (φ k g • ConeSeq.seq p k) (o k)
        ≤ dist (φ k g • ConeSeq.seq p k) (φ k g • o k) + dist (φ k g • o k) (o k) :=
          dist_triangle _ _ _
      _ = dist (ConeSeq.seq p k) (o k) + dist (φ k g • o k) (o k) := by rw [dist_smul]
      _ ≤ M * μ k + C * μ k := add_le_add h1 h2
      _ = (M + C) * μ k := by ring⟩ : ConeSeq ω μ o)

private theorem smul_seq (g : G) (p : LimitSeq ω μ o φ) (k : ℕ) :
    (g • p).seq k = φ k g • p.seq k := rfl

/-- Acting termwise through the homomorphisms `φ k` is a group action. -/
private noncomputable instance instMulAction : MulAction G (LimitSeq ω μ o φ) where
  one_smul p := ConeSeq.ext <| funext fun k =>
    show φ k 1 • ConeSeq.seq p k = ConeSeq.seq p k by rw [map_one, one_smul]
  mul_smul g h p := ConeSeq.ext <| funext fun k =>
    show φ k (g * h) • ConeSeq.seq p k = φ k g • (φ k h • ConeSeq.seq p k) by
      rw [map_mul, mul_smul]

private theorem dist_smul_smul (g : G) (p q : LimitSeq ω μ o φ) : dist (g • p)
    (g • q) = dist p q := by
  refine dist_eq_of_tendsto ((tendsto_dist p q).congr fun k => ?_)
  change dist (p.seq k) (q.seq k) / μ k = dist (φ k g • p.seq k) (φ k g • q.seq k) / μ k
  rw [dist_smul]

/-- The action preserves the rescaled distance. -/
private instance instIsIsometricSMul : IsIsometricSMul G (LimitSeq ω μ o φ) :=
  ⟨fun g => Isometry.of_dist_eq fun p q => dist_smul_smul g p q⟩

/-- The induced action on the separation quotient is isometric. -/
private instance instIsIsometricSMulQuotient :
    IsIsometricSMul G (SeparationQuotient (LimitSeq ω μ o φ)) :=
  ⟨fun g => Isometry.of_dist_eq fun t₁ t₂ => by
    obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk t₁
    obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk t₂
    rw [← SeparationQuotient.mk_smul, ← SeparationQuotient.mk_smul, SeparationQuotient.dist_mk,
      SeparationQuotient.dist_mk, dist_smul_smul]⟩

/-- **The stable kernel acts trivially on the limit.** -/
private theorem dist_smul_eq_zero_of_mem_stableKernel {g : G} (hg : g ∈ stableKernel ω φ)
    (p : LimitSeq ω μ o φ) : dist (g • p) p = 0 := by
  refine dist_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [mem_stableKernel.1 hg] with k hk
  change 0 = dist (φ k g • p.seq k) (p.seq k) / μ k
  rw [hk, one_smul, dist_self, zero_div]

/-- **No global fixed point.** If, for `ω`-almost every `k`, every point of `X` is moved at
least `μ k > 0` by some `φ k (s i)`, then every point of the limit is moved at least `1` by some
`s i`. -/
private theorem exists_one_le_dist_smul {κ : Type*} [Finite κ] {s : κ → G}
    (hmin : ∀ᶠ k in ω, ∀ x : X, ∃ i, (μ k : ℝ) ≤ dist x (φ k (s i) • x))
    (hμ : ∀ᶠ k in ω, (0 : ℝ) < μ k) (p : LimitSeq ω μ o φ) :
    ∃ i, 1 ≤ dist p (s i • p) := by
  have h1 : ∀ᶠ k in ω, ∃ i, 1 ≤ dist (p.seq k) ((s i • p).seq k) / μ k := by
    filter_upwards [hmin, hμ] with k hk hpos
    obtain ⟨i, hi⟩ := hk (p.seq k)
    exact ⟨i, by rw [le_div_iff₀ hpos, one_mul, smul_seq]; exact hi⟩
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 h1
  exact ⟨i, ge_of_tendsto (tendsto_dist p (s i • p)) hi⟩

/-- **Tripod stabilisers are finite.** Let `X` be `δ`-hyperbolic with unit chains, `μ k → ∞`
along `ω`, and suppose that for every `x : X` at most `N` elements of `Γ` move `x` by at most
`10 δ + 4`. If `z` is a centre of a nondegenerate tripod with ends `a, b, c` in the metric
quotient of the limit, then among any `N + 1` elements of `G` fixing `a`, `b` and `c`, two agree
modulo the stable kernel. -/
private theorem exists_ne_mem_stableKernel_of_tripod {δ : ℝ} (hX : IsDeltaHyperbolic X δ)
    (hch : HasUnitChains X) (hμ : Tendsto (fun k => (μ k : ℝ)) ω atTop) {N : ℕ}
    (hN : ∀ (x : X) (F : Finset Γ), (∀ γ ∈ F, dist x (γ • x) ≤ 10 * δ + 4) → F.card ≤ N)
    {a b c z : SeparationQuotient (LimitSeq ω μ o φ)}
    (hab : gromovProduct z a b = 0) (hbc : gromovProduct z b c = 0)
    (hac : gromovProduct z a c = 0) (ha : 0 < dist z a) (hb : 0 < dist z b)
    (hc : 0 < dist z c) (g : Fin (N + 1) → G)
    (hg : ∀ j, g j • a = a ∧ g j • b = b ∧ g j • c = c) :
    ∃ i j, i ≠ j ∧ (g i)⁻¹ * g j ∈ stableKernel ω φ := by
  obtain ⟨pa, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨pb, rfl⟩ := SeparationQuotient.surjective_mk b
  obtain ⟨pc, rfl⟩ := SeparationQuotient.surjective_mk c
  obtain ⟨pz, rfl⟩ := SeparationQuotient.surjective_mk z
  have hδ : 0 ≤ δ := hX.nonneg
  -- centres of the approximating triangles
  choose n ch hch0 hchn hchd using fun k => hch (pa.seq k) (pb.seq k)
  have hn : ∀ k, (n k : ℝ) = dist (pa.seq k) (pb.seq k) := fun k => by
    rw [← hch0 k, ← hchn k, hchd k 0 (Nat.zero_le _) (n k) le_rfl]
    simp
  let t : ℕ → ℕ := fun k => ⌊gromovProduct (pa.seq k) (pb.seq k) (pc.seq k)⌋₊
  have htle : ∀ k, (t k : ℝ) ≤ gromovProduct (pa.seq k) (pb.seq k) (pc.seq k) := fun k =>
    Nat.floor_le (gromovProduct_nonneg _ _ _)
  have htge : ∀ k, gromovProduct (pa.seq k) (pb.seq k) (pc.seq k) - 1 ≤ t k := fun k => by
    have := Nat.lt_floor_add_one (gromovProduct (pa.seq k) (pb.seq k) (pc.seq k))
    change gromovProduct (pa.seq k) (pb.seq k) (pc.seq k) - 1 ≤
      (⌊gromovProduct (pa.seq k) (pb.seq k) (pc.seq k)⌋₊ : ℝ)
    linarith
  have ht : ∀ k, t k ≤ n k := fun k => by
    have h1 := gromovProduct_le_dist_left (pa.seq k) (pb.seq k) (pc.seq k)
    have : (t k : ℝ) ≤ n k := (htle k).trans (h1.trans (hn k).ge)
    exact_mod_cast this
  let mseq : ℕ → X := fun k => ch k (t k)
  have hma : ∀ k, dist (pa.seq k) (mseq k) = t k := fun k => by
    change dist (pa.seq k) (ch k (t k)) = t k
    rw [← hch0 k, hchd k 0 (Nat.zero_le _) (t k) (ht k)]
    simp
  have hmb : ∀ k, dist (mseq k) (pb.seq k) = n k - t k := fun k => by
    change dist (ch k (t k)) (pb.seq k) = n k - t k
    rw [← hchn k, hchd k (t k) (ht k) (n k) le_rfl, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast ht k))]
  have hbetween : ∀ k, dist (pa.seq k) (mseq k) + dist (mseq k) (pb.seq k) =
      dist (pa.seq k) (pb.seq k) := fun k => by
    rw [hma, hmb, ← hn]
    ring
  have hcentre : ∀ k, gromovProduct (mseq k) (pa.seq k) (pb.seq k) = 0 ∧
      gromovProduct (mseq k) (pa.seq k) (pc.seq k) ≤ δ ∧
      gromovProduct (mseq k) (pb.seq k) (pc.seq k) ≤ δ + 1 := fun k =>
    hX.gromovProduct_le_of_between (hbetween k) (by rw [hma]; exact htge k)
      (by rw [hma]; exact htle k)
  -- the centres form a point of the limit
  let pm : LimitSeq ω μ o φ := (⟨mseq, by
    obtain ⟨Ma, hMa⟩ := ConeSeq.bdd pa
    obtain ⟨Mb, hMb⟩ := ConeSeq.bdd pb
    refine ⟨2 * Ma + Mb, ?_⟩
    filter_upwards [hMa, hMb] with k h1 h2
    have e1 : dist (pa.seq k) (pb.seq k) ≤ (Ma + Mb) * μ k := by
      calc dist (pa.seq k) (pb.seq k) ≤ dist (pa.seq k) (o k) + dist (pb.seq k) (o k) :=
            dist_triangle_right _ _ _
        _ ≤ Ma * μ k + Mb * μ k := add_le_add h1 h2
        _ = (Ma + Mb) * μ k := by ring
    have e2 : dist (mseq k) (pa.seq k) ≤ dist (pa.seq k) (pb.seq k) := by
      rw [dist_comm, ← hbetween k]
      linarith [dist_nonneg (x := mseq k) (y := pb.seq k)]
    calc dist (mseq k) (o k) ≤ dist (mseq k) (pa.seq k) + dist (pa.seq k) (o k) :=
          dist_triangle _ _ _
      _ ≤ (Ma + Mb) * μ k + Ma * μ k := add_le_add (e2.trans e1) h1
      _ = (2 * Ma + Mb) * μ k := by ring⟩ : ConeSeq ω μ o)
  have hpm : ∀ k, pm.seq k = mseq k := fun k => rfl
  -- its Gromov products with the ends vanish
  have hzero : ∀ (x y : LimitSeq ω μ o φ) (C : ℝ),
      (∀ k, gromovProduct (mseq k) (x.seq k) (y.seq k) ≤ C) → gromovProduct pm x y = 0 := by
    intro x y C hC
    refine tendsto_nhds_unique (tendsto_gromovProduct pm x y) ?_
    refine squeeze_zero (fun k => div_nonneg (gromovProduct_nonneg _ _ _) (μ k).coe_nonneg)
      (fun k => div_le_div_of_nonneg_right (hC k) (μ k).coe_nonneg)
      (tendsto_const_nhds.div_atTop hμ)
  have g1 := hzero pa pb 0 fun k => (hcentre k).1.le
  have g2 := hzero pa pc δ fun k => (hcentre k).2.1
  have g3 := hzero pb pc (δ + 1) fun k => (hcentre k).2.2
  have hL0 : IsDeltaHyperbolic (LimitSeq ω μ o φ) 0 := ConeSeq.isDeltaHyperbolic_zero hX hμ
  have hzm : dist (SeparationQuotient.mk pz) (SeparationQuotient.mk pm) = 0 :=
    eq_of_isCentre_zero (isDeltaHyperbolic_separationQuotient hL0) hab hbc hac
      (by rw [gromovProduct_mk]; exact g1) (by rw [gromovProduct_mk]; exact g3)
      (by rw [gromovProduct_mk]; exact g2)
  rw [SeparationQuotient.dist_mk] at hzm ha hb hc
  -- the legs from the centres are long
  set lam := min (min (dist pz pa) (dist pz pb)) (dist pz pc) with hlam
  have hlam0 : 0 < lam := lt_min (lt_min ha hb) hc
  have leg : ∀ x : LimitSeq ω μ o φ, lam ≤ dist pz x →
      ∀ᶠ k in ω, lam / 2 * μ k ≤ dist (mseq k) (x.seq k) := by
    intro x hx
    have hmx : lam / 2 < dist pm x := by
      have := dist_triangle pz pm x
      linarith
    filter_upwards [(tendsto_dist pm x).eventually (lt_mem_nhds hmx),
      hμ.eventually_gt_atTop 0] with k hk hk0
    rw [lt_div_iff₀ hk0] at hk
    exact hk.le
  have hla := leg pa (by rw [hlam]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hlb := leg pb (by rw [hlam]; exact (min_le_left _ _).trans (min_le_right _ _))
  have hlc := leg pc (by rw [hlam]; exact min_le_right _ _)
  -- the elements `g j` move the ends by `o(μ k)`
  have small : ∀ (x : LimitSeq ω μ o φ) (h : G), h • SeparationQuotient.mk x =
      SeparationQuotient.mk x → ∀ᶠ k in ω, dist (x.seq k) (φ k h • x.seq k) ≤ lam * μ k := by
    intro x h hx
    have h0 : dist x (h • x) = 0 := by
      rw [← SeparationQuotient.dist_mk, SeparationQuotient.mk_smul, hx, dist_self]
    filter_upwards [(tendsto_dist x (h • x)).eventually (gt_mem_nhds (h0 ▸ hlam0)),
      hμ.eventually_gt_atTop 0] with k hk hk0
    rw [div_lt_iff₀ hk0] at hk
    exact hk.le
  have hmoves : ∀ᶠ k in ω, ∀ j, dist (mseq k) (φ k (g j) • mseq k) ≤ 10 * δ + 4 := by
    have hall : ∀ᶠ k in ω, ∀ j, dist (pa.seq k) (φ k (g j) • pa.seq k) ≤ lam * μ k ∧
        dist (pb.seq k) (φ k (g j) • pb.seq k) ≤ lam * μ k ∧
        dist (pc.seq k) (φ k (g j) • pc.seq k) ≤ lam * μ k :=
      eventually_all.2 fun j => ((small pa (g j) (hg j).1).and
        ((small pb (g j) (hg j).2.1).and (small pc (g j) (hg j).2.2)))
    filter_upwards [hall, hla, hlb, hlc] with k hk h1 h2 h3 j
    have := hX.dist_le_of_tripod (η := δ + 1) (ε := lam * μ k) (L := lam / 2 * μ k)
      (by rw [(hcentre k).1]; linarith) (hcentre k).2.2 (by linarith [(hcentre k).2.1])
      h1 h2 h3 (by linarith) (isometry_smul X (φ k (g j))) (hk j).1 (hk j).2.1 (hk j).2.2
    linarith
  have hpair : ∀ᶠ k in ω, ∃ i j : Fin (N + 1), i ≠ j ∧ φ k (g i) = φ k (g j) := by
    filter_upwards [hmoves] with k hk
    classical
    have hcard := hN (mseq k) (Finset.univ.image fun j => φ k (g j)) (by
      intro γ hγ
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hγ
      exact hk j)
    obtain ⟨i, -, j, -, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.univ) (t := Finset.univ.image fun j => φ k (g j))
      (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
      (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact ⟨i, j, hij, he⟩
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 hpair
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 hi
  obtain ⟨k₀, hk₀, -⟩ := hj.exists
  refine ⟨i, j, hk₀, mem_stableKernel.2 ?_⟩
  filter_upwards [hj] with k hk
  rw [map_mul, map_inv, hk.2, inv_mul_cancel]

/-- **Arc stabilisers have boundedly many commutators.** Let `X` be `δ`-hyperbolic with unit
chains, `μ k → ∞` along `ω`, and suppose that for every `x : X` at most `N` elements of `Γ` move
`x` by at most `100 δ`. Let `a ≠ b` be points of the metric quotient of the limit. Then among any
`N + 1` commutators `g j h j (g j)⁻¹ (h j)⁻¹` of elements of `G` moving each of `a` and `b` by
less than a hundredth of their distance, two agree modulo the stable kernel. -/
private theorem exists_ne_mem_stableKernel_of_arc {δ : ℝ} (hX : IsDeltaHyperbolic X δ)
    (hch : HasUnitChains X) (hμ : Tendsto (fun k => (μ k : ℝ)) ω atTop) {N : ℕ}
    (hN : ∀ (x : X) (F : Finset Γ), (∀ γ ∈ F, dist x (γ • x) ≤ 100 * δ) → F.card ≤ N)
    {a b : SeparationQuotient (LimitSeq ω μ o φ)} (hab : 0 < dist a b)
    (g h : Fin (N + 1) → G)
    (hg : ∀ j, dist a (g j • a) < dist a b / 100 ∧ dist b (g j • b) < dist a b / 100)
    (hh : ∀ j, dist a (h j • a) < dist a b / 100 ∧ dist b (h j • b) < dist a b / 100) :
    ∃ i j, i ≠ j ∧ (g i * h i * (g i)⁻¹ * (h i)⁻¹)⁻¹ * (g j * h j * (g j)⁻¹ * (h j)⁻¹) ∈
      stableKernel ω φ := by
  obtain ⟨pa, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨pb, rfl⟩ := SeparationQuotient.surjective_mk b
  rw [SeparationQuotient.dist_mk] at hab
  have hδ : 0 ≤ δ := hX.nonneg
  set lam := dist pa pb with hlam
  choose n ch hch0 hchn hchd using fun k => hch (pa.seq k) (pb.seq k)
  have hn : ∀ k, (n k : ℝ) = dist (pa.seq k) (pb.seq k) := fun k => by
    rw [← hch0 k, ← hchn k, hchd k 0 (Nat.zero_le _) (n k) le_rfl]
    simp
  have hd : ∀ k i, i ≤ n k → dist (pa.seq k) (ch k i) = i := fun k i hi => by
    rw [← hch0 k, hchd k 0 (Nat.zero_le _) i hi]
    simp
  have hd' : ∀ k i, i ≤ n k → dist (ch k i) (pb.seq k) = n k - i := fun k i hi => by
    rw [← hchn k, hchd k i hi (n k) le_rfl, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hi))]
  -- eventually the segment is long and the elements move its ends by little
  have hlong : ∀ᶠ k in ω, lam / 2 * μ k ≤ n k := by
    filter_upwards [(tendsto_dist pa pb).eventually (lt_mem_nhds (by linarith : lam / 2 < lam)),
      hμ.eventually_gt_atTop 0] with k hk hk0
    rw [lt_div_iff₀ hk0] at hk
    rw [hn]
    exact hk.le
  have small : ∀ (x : LimitSeq ω μ o φ) (u : G),
      dist (SeparationQuotient.mk x) (u • SeparationQuotient.mk x) < lam / 100 →
      ∀ᶠ k in ω, dist (x.seq k) (φ k u • x.seq k) ≤ lam / 100 * μ k := by
    intro x u hx
    rw [← SeparationQuotient.mk_smul, SeparationQuotient.dist_mk] at hx
    filter_upwards [(tendsto_dist x (u • x)).eventually (gt_mem_nhds hx),
      hμ.eventually_gt_atTop 0] with k hk hk0
    rw [div_lt_iff₀ hk0] at hk
    exact hk.le
  have hbig : ∀ᶠ k in ω, 100 * (20 * δ + 2) < lam * μ k := by
    exact (hμ.const_mul_atTop hab).eventually_gt_atTop _
  have hmoves : ∀ᶠ k in ω, ∀ j, dist ((n k / 4 : ℕ) |> ch k)
      (φ k (g j * h j * (g j)⁻¹ * (h j)⁻¹) • ((n k / 4 : ℕ) |> ch k)) ≤ 100 * δ := by
    have hall : ∀ᶠ k in ω, ∀ j, (dist (pa.seq k) (φ k (g j) • pa.seq k) ≤ lam / 100 * μ k ∧
        dist (pb.seq k) (φ k (g j) • pb.seq k) ≤ lam / 100 * μ k) ∧
        (dist (pa.seq k) (φ k (h j) • pa.seq k) ≤ lam / 100 * μ k ∧
        dist (pb.seq k) (φ k (h j) • pb.seq k) ≤ lam / 100 * μ k) :=
      eventually_all.2 fun j => ((small pa (g j) (hg j).1).and (small pb (g j) (hg j).2)).and
        ((small pa (h j) (hh j).1).and (small pb (h j) (hh j).2))
    filter_upwards [hall, hlong, hbig, hμ.eventually_gt_atTop 0] with k hk hlk hbk hk0 j
    set ε := lam / 100 * μ k
    have hm4 : (n k / 4 : ℕ) ≤ n k := Nat.div_le_self _ _
    have hz4 : (3 * n k / 4 : ℕ) ≤ n k := by omega
    have c1 : ((n k / 4 : ℕ) : ℝ) ≥ n k / 4 - 1 := by
      have := Nat.div_add_mod (n k) 4
      have := Nat.mod_lt (n k) (by norm_num : 4 > 0)
      have : (n k : ℝ) = 4 * ((n k / 4 : ℕ) : ℝ) + ((n k % 4 : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      have : ((n k % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega)
      linarith
    have c2 : ((3 * n k / 4 : ℕ) : ℝ) ≤ 3 * n k / 4 := by
      have := Nat.div_mul_le_self (3 * n k) 4
      have : (((3 * n k / 4 : ℕ) * 4 : ℕ) : ℝ) ≤ ((3 * n k : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    have c3 : ((3 * n k / 4 : ℕ) : ℝ) ≥ 3 * n k / 4 - 1 := by
      have := Nat.div_add_mod (3 * n k) 4
      have := Nat.mod_lt (3 * n k) (by norm_num : 4 > 0)
      have : ((3 * n k : ℕ) : ℝ) = 4 * ((3 * n k / 4 : ℕ) : ℝ) + ((3 * n k % 4 : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      have : ((3 * n k % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega)
      push_cast at *
      linarith
    have c4 : ((n k / 4 : ℕ) : ℝ) ≤ n k / 4 := by
      have := Nat.div_mul_le_self (n k) 4
      have : (((n k / 4 : ℕ) * 4 : ℕ) : ℝ) ≤ (n k : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    have := dist_commutator_smul_le hX (φ k (g j)) (φ k (h j)) (p := pa.seq k) (q := pb.seq k)
      (m := ch k (n k / 4)) (z := ch k (3 * n k / 4)) (ε := ε) (hk j).1.1 (hk j).1.2 (hk j).2.1
      (hk j).2.2 (by rw [hd k _ hm4, hd' k _ hm4, hn]; ring)
      (by rw [hd k _ hz4, hd' k _ hz4, hn]; ring)
      (by rw [hd k _ hm4]; simp only [ε]; nlinarith)
      (by rw [hd' k _ hz4]; simp only [ε]; nlinarith)
      (by rw [hd k _ hz4, hd k _ hm4]; simp only [ε]; nlinarith)
    simpa only [map_mul, map_inv] using this
  have hpair : ∀ᶠ k in ω, ∃ i j : Fin (N + 1), i ≠ j ∧
      φ k (g i * h i * (g i)⁻¹ * (h i)⁻¹) = φ k (g j * h j * (g j)⁻¹ * (h j)⁻¹) := by
    filter_upwards [hmoves] with k hk
    classical
    have hcard := hN (ch k (n k / 4)) (Finset.univ.image fun j =>
      φ k (g j * h j * (g j)⁻¹ * (h j)⁻¹)) (by
        intro γ hγ
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hγ
        exact hk j)
    obtain ⟨i, -, j, -, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.univ)
      (t := Finset.univ.image fun j => φ k (g j * h j * (g j)⁻¹ * (h j)⁻¹))
      (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
      (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact ⟨i, j, hij, he⟩
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 hpair
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 hi
  obtain ⟨k₀, hk₀, -⟩ := hj.exists
  refine ⟨i, j, hk₀, mem_stableKernel.2 ?_⟩
  filter_upwards [hj] with k hk
  rw [map_mul, map_inv, hk.2, inv_mul_cancel]

end LimitSeq

end Action

/-! ### The limit tree of a divergent sequence -/

section Divergent

variable {κ : Type*} {ι : Type*} (P : Group.Generators Γ ι) (s : κ → G)

/-- For groups `G` and `Γ`, a generating family `P` of `Γ`, a family `s` in `G` and a
homomorphism `ψ : G →* Γ`, the infimum in `ℕ` of the uniform bounds on the word lengths
of `x⁻¹ * ψ (s i) * x` attainable with one `x : Γ`. This is zero if `s` is empty or if
there is no such bound. -/
@[expose] public noncomputable def minDisp (ψ : G →* Γ) : ℕ :=
  sInf {m | ∃ x : Γ, ∀ i, P.wordLength (x⁻¹ * ψ (s i) * x) ≤ m}

private theorem exists_minDisp [Finite κ] (ψ : G →* Γ) :
    ∃ x : Γ, ∀ i, P.wordLength (x⁻¹ * ψ (s i) * x) ≤ minDisp P s ψ := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => P.wordLength ((1 : Γ)⁻¹ * ψ (s i) * 1)).bddAbove
  exact Nat.sInf_mem (s := {m | ∃ x : Γ, ∀ i, P.wordLength (x⁻¹ * ψ (s i) * x) ≤ m})
    ⟨M, 1, fun i => hM ⟨i, rfl⟩⟩

/-- Bound the minimum displacement using a given basepoint. -/
private theorem exists_minDisp_le [Nonempty κ] (ψ : G →* Γ) (x : Γ) :
    ∃ i, minDisp P s ψ ≤ P.wordLength (x⁻¹ * ψ (s i) * x) := by
  by_contra h
  push Not at h
  rcases Nat.eq_zero_or_pos (minDisp P s ψ) with h0 | hpos
  · obtain ⟨i⟩ := ‹Nonempty κ›
    have := h i
    omega
  · have hle : minDisp P s ψ ≤ minDisp P s ψ - 1 :=
      Nat.sInf_le (s := {m | ∃ x : Γ, ∀ i, P.wordLength (x⁻¹ * ψ (s i) * x) ≤ m})
        ⟨x, fun i => by have := h i; omega⟩
    omega

/-- **Bestvina–Paulin limit tree.** Let `s` and `P` be finite generating families of groups
`G` and `Γ`, respectively, with the word metric of `P` `δ`-hyperbolic. Let `ω` be an
ultrafilter on `ℕ` and `φ k : G →* Γ` a sequence. Suppose that for each natural `R`, for
`ω`-almost every `k`, every conjugate of `φ k` sends some `s i` to word length greater
than `R`. Write `K` for the subgroup killed `ω`-almost everywhere.

There is an isometric action of `G` on a geodesic, zero-hyperbolic metric space `T` on which
`K` acts trivially. At every point some `s i` moves that point, some element has no fixed
point, and at some point all `s i` have displacement at most one. There are representatives
`r x k` in `Γ` for which the word length of `(r x k)⁻¹ * φ k g * r y k` divided by the
minimum simultaneous displacement of the generator images tends along `ω` to `d(x, g • y)`
for all `x, y, g` (division by zero gives zero).

Modulo `K` there is a uniform finite bound on the number of elements fixing all three ends
of a tripod with positive legs, and another on the number of commutator values `[g,h]` for
any fixed pair of distinct points when both `g` and `h` move each point by less than a
hundredth of the distance between them. For each such pair of points the image in `G ⧸ K`
of its pointwise stabilizer has finite commutator subgroup.

Source: Bestvina, *Degenerations of the hyperbolic space*, Duke Math. J. 56 (1988), and
Paulin, *Topologie de Gromov équivariante, structures hyperboliques et arbres réels*,
Invent. Math. 94 (1988), for the limit tree construction; this form is formalized here. -/
public theorem exists_limitTree [Finite κ] [Finite ι] {δ : ℝ}
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hs : Subgroup.closure (range s) = ⊤) (ω : Ultrafilter ℕ) (φ : ℕ → G →* Γ)
    (hdiv : ∀ R : ℕ, ∀ᶠ k in ω, ∀ c : Γ, ∃ i, R < P.wordLength (c * φ k (s i) * c⁻¹)) :
    ∃ (T : Type u) (_ : MetricSpace T) (_ : MulAction G T),
      IsGeodesicSpace T ∧ IsDeltaHyperbolic T 0 ∧ (∀ g : G, Isometry fun t : T => g • t) ∧
      (∀ g ∈ stableKernel ω φ, ∀ t : T, g • t = t) ∧ (∀ t : T, ∃ i, s i • t ≠ t) ∧
      (∃ g : G, ∀ t : T, g • t ≠ t) ∧ (∃ t : T, ∀ i, dist t (s i • t) ≤ 1) ∧
      (∃ r : T → ℕ → Γ, ∀ x y : T, ∀ g : G,
        Tendsto (fun k => (P.wordLength ((r x k)⁻¹ * φ k g * r y k) : ℝ) / minDisp P s (φ k)) ω
          (𝓝 (dist x (g • y)))) ∧
      (∃ N : ℕ, ∀ a b c z : T, gromovProduct z a b = 0 → gromovProduct z b c = 0 →
        gromovProduct z a c = 0 → 0 < dist z a → 0 < dist z b → 0 < dist z c →
        ∀ g : Fin (N + 1) → G, (∀ j, g j • a = a ∧ g j • b = b ∧ g j • c = c) →
        ∃ i j, i ≠ j ∧ (g i)⁻¹ * g j ∈ stableKernel ω φ) ∧
      (∃ N : ℕ, ∀ a b : T, 0 < dist a b → ∀ g h : Fin (N + 1) → G,
        (∀ j, dist a (g j • a) < dist a b / 100 ∧ dist b (g j • b) < dist a b / 100) →
        (∀ j, dist a (h j • a) < dist a b / 100 ∧ dist b (h j • b) < dist a b / 100) →
        ∃ i j, i ≠ j ∧ (g i * h i * (g i)⁻¹ * (h i)⁻¹)⁻¹ * (g j * h j * (g j)⁻¹ * (h j)⁻¹) ∈
          stableKernel ω φ) ∧
      ∀ a b : T, 0 < dist a b → Finite (_root_.commutator
        ((MulAction.stabilizer G a ⊓ MulAction.stabilizer G b).map
          (QuotientGroup.mk' (stableKernel ω φ)))) := by
  classical
  let _ := P.normedGroup
  have hne : Nonempty κ := by
    obtain ⟨k, hk⟩ := (hdiv 0).exists
    obtain ⟨i, -⟩ := hk 1
    exact ⟨i⟩
  let μN : ℕ → ℕ := fun k => minDisp P s (φ k)
  let o : ℕ → Γ := fun k => (exists_minDisp P s (φ k)).choose
  have ho : ∀ k i, P.wordLength ((o k)⁻¹ * φ k (s i) * o k) ≤ μN k := fun k =>
    (exists_minDisp P s (φ k)).choose_spec
  let μ : ℕ → ℝ≥0 := fun k => (μN k : ℝ≥0)
  have hμc : ∀ k, (μ k : ℝ) = μN k := fun k => by simp [μ]
  have hdistx : ∀ a x : Γ, dist x (a • x) = P.wordLength (x⁻¹ * a * x) := by
    intro a x
    rw [smul_eq_mul, dist_eq_norm_inv_mul, ← mul_assoc]
    rfl
  have hμN : Tendsto μN ω atTop := by
    refine tendsto_atTop.2 fun R => ?_
    filter_upwards [hdiv R] with k hk
    obtain ⟨i, hi⟩ := hk (o k)⁻¹
    rw [inv_inv] at hi
    exact (hi.trans_le (ho k i)).le
  have hμ : Tendsto (fun k => (μ k : ℝ)) ω atTop := by
    simp only [hμc]
    exact tendsto_natCast_atTop_atTop.comp hμN
  have hφ : OrbitBounded ω μ o φ := by
    intro g
    have hg : g ∈ Subgroup.closure (range s) := hs ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨1, Eventually.of_forall fun k => ?_⟩
      rw [dist_comm, hdistx, hμc, one_mul]
      exact_mod_cast ho k i
    | one => exact ⟨0, Eventually.of_forall fun k => by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨Cx, hCx⟩ := hx
      obtain ⟨Cy, hCy⟩ := hy
      refine ⟨Cx + Cy, ?_⟩
      filter_upwards [hCx, hCy] with k h1 h2
      calc dist (φ k (x * y) • o k) (o k)
          ≤ dist (φ k x • φ k y • o k) (φ k x • o k) + dist (φ k x • o k) (o k) := by
            rw [map_mul, mul_smul]; exact dist_triangle _ _ _
        _ = dist (φ k y • o k) (o k) + dist (φ k x • o k) (o k) := by rw [dist_smul]
        _ ≤ Cy * μ k + Cx * μ k := add_le_add h2 h1
        _ = (Cx + Cy) * μ k := by ring
    | inv x _ hx =>
      obtain ⟨C, hC⟩ := hx
      refine ⟨C, ?_⟩
      filter_upwards [hC] with k h
      calc dist (φ k x⁻¹ • o k) (o k) = dist (φ k x • φ k x⁻¹ • o k) (φ k x • o k) :=
            (dist_smul _ _ _).symm
        _ = dist (o k) (φ k x • o k) := by
            rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
        _ = dist (φ k x • o k) (o k) := dist_comm _ _
        _ ≤ C * μ k := h
  have : Fact (OrbitBounded ω μ o φ) := ⟨hφ⟩
  have hgeo : IsGeodesicSpace (SeparationQuotient (LimitSeq ω μ o φ)) :=
    ConeSeq.isGeodesicSpace (hasUnitChains P) hμ
  have hhyp : IsDeltaHyperbolic (SeparationQuotient (LimitSeq ω μ o φ)) 0 :=
    isDeltaHyperbolic_separationQuotient (ConeSeq.isDeltaHyperbolic_zero hP hμ)
  have hmove : ∀ t : SeparationQuotient (LimitSeq ω μ o φ), ∃ i, s i • t ≠ t := by
    intro t
    obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk t
    have hmin : ∀ᶠ k in ω, ∀ x : Γ, ∃ i, (μ k : ℝ) ≤ dist x (φ k (s i) • x) :=
      Eventually.of_forall fun k x => by
        obtain ⟨i, hi⟩ := exists_minDisp_le P s (φ k) x
        exact ⟨i, by rw [hdistx, hμc]; exact_mod_cast hi⟩
    have hpos : ∀ᶠ k in ω, (0 : ℝ) < μ k := hμ.eventually_gt_atTop 0
    obtain ⟨i, hi⟩ := LimitSeq.exists_one_le_dist_smul hmin hpos p
    refine ⟨i, fun h => ?_⟩
    rw [← SeparationQuotient.mk_smul, SeparationQuotient.mk_eq_mk, Metric.inseparable_iff,
      dist_comm] at h
    linarith
  have hball : ∀ R : ℝ, ∃ N : ℕ, ∀ (x : Γ) (F : Finset Γ),
      (∀ γ ∈ F, dist x (γ • x) ≤ R) → F.card ≤ N := by
    intro R
    have hfin : {g : Γ | P.wordLength g ≤ ⌊R⌋₊}.Finite :=
      Set.finite_coe_iff.mp (P.finite_wordLength_le _)
    let B := hfin.toFinset
    refine ⟨B.card, fun x F hF => ?_⟩
    calc F.card = (F.image fun γ => x⁻¹ * γ * x).card :=
          (Finset.card_image_of_injective _ fun γ γ' h => by simpa using h).symm
      _ ≤ B.card := Finset.card_le_card fun y hy => by
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hy
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          have := hF γ hγ
          rw [hdistx] at this
          exact Nat.le_floor this
  refine ⟨SeparationQuotient (LimitSeq ω μ o φ), inferInstance, inferInstance, hgeo, hhyp, ?_,
    ?_, hmove, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    refine Isometry.of_dist_eq fun t₁ t₂ => ?_
    obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk t₁
    obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk t₂
    rw [← SeparationQuotient.mk_smul, ← SeparationQuotient.mk_smul, SeparationQuotient.dist_mk,
      SeparationQuotient.dist_mk, LimitSeq.dist_smul_smul]
  · intro g hg t
    obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk t
    rw [← SeparationQuotient.mk_smul, SeparationQuotient.mk_eq_mk, Metric.inseparable_iff]
    exact LimitSeq.dist_smul_eq_zero_of_mem_stableKernel hg p
  · by_contra hcon
    push Not at hcon
    obtain ⟨t, ht⟩ := hhyp.exists_forall_fixed (H := G) hgeo s
      (fun i => hcon (s i)) (fun i j => hcon (s i * s j))
    obtain ⟨i, hi⟩ := hmove t
    exact hi (ht i)
  · let p : LimitSeq ω μ o φ := (⟨o, 0, Eventually.of_forall fun k => by simp⟩ : ConeSeq ω μ o)
    refine ⟨SeparationQuotient.mk p, fun i => ?_⟩
    rw [← SeparationQuotient.mk_smul, SeparationQuotient.dist_mk]
    refine le_of_tendsto (LimitSeq.tendsto_dist p (s i • p)) ?_
    filter_upwards [hμ.eventually_gt_atTop 0] with k hk
    change dist (o k) (φ k (s i) • o k) / (μ k : ℝ) ≤ 1
    rw [div_le_iff₀ hk, one_mul, hdistx, hμc]
    exact_mod_cast ho k i
  · choose r hr using fun t : SeparationQuotient (LimitSeq ω μ o φ) =>
      SeparationQuotient.surjective_mk t
    refine ⟨fun x => (r x).seq, fun x y g => ?_⟩
    have hd : dist x (g • y) = dist (r x) (g • r y) := by
      rw [← SeparationQuotient.dist_mk (r x) (g • r y), SeparationQuotient.mk_smul, hr, hr]
    rw [hd]
    refine (LimitSeq.tendsto_dist (r x) (g • r y)).congr fun k => ?_
    simp only [LimitSeq.smul_seq, smul_eq_mul, dist_eq_norm_inv_mul, ← mul_assoc, hμc]
    rfl
  · obtain ⟨N, hN⟩ := hball (10 * δ + 4)
    exact ⟨N, fun a b c z hab hbc hac ha hb hc g hg =>
      LimitSeq.exists_ne_mem_stableKernel_of_tripod hP (hasUnitChains P) hμ hN hab hbc hac ha hb
        hc g hg⟩
  · obtain ⟨N, hN⟩ := hball (100 * δ)
    exact ⟨N, fun a b hab g h hg hh =>
      LimitSeq.exists_ne_mem_stableKernel_of_arc hP (hasUnitChains P) hμ hN hab g h hg hh⟩
  · intro a b hab
    obtain ⟨N, hN⟩ := hball (100 * δ)
    refine finite_commutator_map_of_forall _ _ N fun g h hg hh => ?_
    have aux : ∀ u : G, u • a = a → u • b = b →
        dist a (u • a) < dist a b / 100 ∧ dist b (u • b) < dist a b / 100 := by
      intro u ha hb
      rw [ha, hb, dist_self, dist_self]
      exact ⟨by positivity, by positivity⟩
    obtain ⟨i, j, hij, hK⟩ := LimitSeq.exists_ne_mem_stableKernel_of_arc hP (hasUnitChains P) hμ
      hN hab g h (fun j => aux _ (hg j).1 (hg j).2) (fun j => aux _ (hh j).1 (hh j).2)
    exact ⟨i, j, hij, by simpa only [commutatorElement_def] using hK⟩

end Divergent

end Group.Generators
