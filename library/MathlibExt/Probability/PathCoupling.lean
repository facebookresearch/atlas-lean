/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.MetricSpace.Basic
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.ProbabilityMassFunction.Marginal

import Mathlib.Tactic.Choose
import MathlibExt.Probability.ProbabilityMassFunction.ExpectationBind
import MathlibExt.Probability.TotalVariationCoupling

@[expose] public section

/-! # Path coupling

If a one-step coupling contracts the expected distance by `β` for
*adjacent* pairs, then the total variation between the chains after
`t` steps is at most `β^t * dist x y / δ`, where `δ` is the least
nonzero distance in the space.

Adjacency is an abstract relation `Adj`, and `Path Adj dist x y` is
the path data joining `x` to `y`: either `x = y`, or one adjacent
step from `x` to some `y'` followed by a path from `y'` to `y`,
with the distance adding over the step. A coupling for an arbitrary
pair is built by gluing the adjacent couplings along such a path
(`glueCoupling`, the finite gluing lemma), so the only coupling the
user has to provide is the adjacent one. The global-coupling
iteration is the `coupling_tv` lemma.

Total variation is the `MarkovMixing.tvDist` of the two mass
functions, via the namespaced PMF bridge `tvDist` below.

Source: Levin and Peres, Markov Chains and Mixing Times (2017),
Chapter 14.
-/

open Finset
open scoped ENNReal

namespace MathlibExt.Probability.PathCoupling

/-- Total variation distance between two PMFs on a finite type:
`MarkovMixing.tvDist` of their real-valued mass functions. -/
noncomputable def tvDist {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  MathlibExt.Probability.MarkovMixing.tvDist (fun a => (p a).toReal)
    (fun a => (q a).toReal)

/-- The distribution of a Markov chain after `t` steps started from
`x`, where `K` is the one-step kernel. -/
noncomputable def chainDist {α : Type*} (K : α → PMF α) (x : α) : ℕ → PMF α
  | 0 => PMF.pure x
  | t + 1 => (chainDist K x t).bind K

/-- Path data joining two points: either the points coincide, or one
adjacent step followed by a path from the step's endpoint, with the
distance adding over the step. -/
inductive Path {α : Type*} (Adj : α → α → Prop) (d : α → α → ℝ) :
    α → α → Prop
  | refl (x : α) : Path Adj d x x
  | step {x y z : α} (h : Adj x y) (hd : d x z = d x y + d y z)
      (hpath : Path Adj d y z) : Path Adj d x z

-- A projection that intertwines the one-step kernels also intertwines their iterates.
private theorem chainDist_map {α γ : Type*} (K : α → PMF α) (L : γ → PMF γ)
    (f : α → γ) (hf : ∀ a, (K a).map f = L (f a)) (x : α) (t : ℕ) :
    (chainDist K x t).map f = chainDist L (f x) t := by
  induction t with
  | zero => rw [chainDist, chainDist, PMF.pure_map]
  | succ t ih =>
      simp only [chainDist, PMF.map_bind, hf, ← ih, PMF.bind_map, Function.comp_def]

private theorem chainDist_expected_dist_le {α : Type*} [PseudoMetricSpace α]
    [Fintype α] (C : α → α → PMF (α × α)) {β : ℝ}
    (hcontract : ∀ x y, ∑ z, (C x y z).toReal * dist z.1 z.2 ≤
      β * dist x y) (x y : α) (t : ℕ) :
    ∑ z, (chainDist (Function.uncurry C) (x, y) t z).toReal * dist z.1 z.2 ≤
      β ^ t * dist x y := by
  by_cases hβ0 : 0 ≤ β
  · let _ : MeasurableSpace (α × α) := ⊤
    rw [← PMF.expect_eq_sum _ (fun z : α × α => dist z.1 z.2)]
    induction t with
    | zero =>
        rw [chainDist, PMF.expect, PMF.toMeasure_pure, MeasureTheory.integral_dirac,
          pow_zero, one_mul]
    | succ t ih =>
        rw [chainDist, PMF.expect_bind, pow_succ', mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hβ0)
        rw [← PMF.expect_const_mul]
        refine PMF.expect_le_expect fun z => ?_
        rw [PMF.expect_eq_sum]
        exact hcontract z.1 z.2
  · have hneg : β < 0 := lt_of_not_ge hβ0
    have hdist0 : ∀ a b : α, dist a b = 0 := by
      intro a b
      have hsum : 0 ≤ ∑ z, (C a b z).toReal * dist z.1 z.2 :=
        Finset.sum_nonneg fun z _ =>
          mul_nonneg ENNReal.toReal_nonneg dist_nonneg
      have hle : 0 ≤ β * dist a b := le_trans hsum (hcontract a b)
      have hle' : dist a b ≤ 0 := nonpos_of_mul_nonneg_right hle hneg
      exact le_antisymm hle' dist_nonneg
    simp [hdist0]

-- Both fibres have total mass μ₂(b), so cancellation is valid even when that mass is zero.
private theorem glue_sums {α : Type*} [Fintype α]
    {J1 J2 : PMF (α × α)} {μ2 : PMF α}
    (h1 : J1.map Prod.snd = μ2) (h2 : J2.map Prod.fst = μ2) (b : α) :
    (∀ a, ∑ c, J1 (a, b) * J2 (b, c) / μ2 b = J1 (a, b)) ∧
    (∀ c, ∑ a, J1 (a, b) * J2 (b, c) / μ2 b = J2 (b, c)) := by
  have hcol : ∑ a, J1 (a, b) = μ2 b := by rw [← PMF.map_snd_apply, h1]
  have hrow : ∑ c, J2 (b, c) = μ2 b := by rw [← PMF.map_fst_apply, h2]
  have cancel {m : ℝ≥0∞} (hm : m ≤ μ2 b) : m * μ2 b / μ2 b = m :=
    ENNReal.mul_div_cancel_right' (fun h => nonpos_iff_eq_zero.mp (hm.trans_eq h))
      (fun h => (μ2.apply_ne_top b h).elim)
  constructor
  · intro a
    rw [← ENNReal.sum_div, ← Finset.mul_sum, hrow]
    apply cancel
    rw [← hcol]
    exact Finset.single_le_sum (f := fun i => J1 (i, b)) (fun _ _ => zero_le) (mem_univ a)
  · intro c
    rw [← ENNReal.sum_div, ← Finset.sum_mul, hcol, mul_comm]
    apply cancel
    rw [← hrow]
    exact Finset.single_le_sum (f := fun i => J2 (b, i)) (fun _ _ => zero_le) (mem_univ c)

/-- Gluing two couplings along their common middle marginal: if `J1`
couples `μ1` with `μ2` and `J2` couples `μ2` with `μ3`, the glued
coupling couples `μ1` with `μ3`. Its mass at `(a, c)` is the
conditional sum `∑ b, J1 (a, b) * J2 (b, c) / μ2 b`. -/
private noncomputable def glueCoupling {α : Type*} [Fintype α]
    (J1 J2 : PMF (α × α)) (μ2 : PMF α)
    (h1 : J1.map Prod.snd = μ2) (h2 : J2.map Prod.fst = μ2) : PMF (α × α) :=
  PMF.ofFintype (fun p => ∑ b, J1 (p.1, b) * J2 (b, p.2) / μ2 b) (by
    calc ∑ p : α × α, ∑ b, J1 (p.1, b) * J2 (b, p.2) / μ2 b
        = ∑ a, ∑ c, ∑ b, J1 (a, b) * J2 (b, c) / μ2 b :=
          Fintype.sum_prod_type _
      _ = ∑ a, ∑ b, J1 (a, b) :=
          Finset.sum_congr rfl fun a _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => (glue_sums h1 h2 b).1 a
      _ = ∑ p : α × α, J1 p := (Fintype.sum_prod_type _).symm
      _ = 1 := by simpa only [tsum_fintype] using J1.tsum_coe)

/-- The first marginal of a glued coupling is the first marginal of
the first coupling. -/
private theorem glueCoupling_map_fst {α : Type*} [Fintype α]
    {J1 J2 : PMF (α × α)} {μ2 : PMF α}
    (h1 : J1.map Prod.snd = μ2) (h2 : J2.map Prod.fst = μ2) :
    (glueCoupling J1 J2 μ2 h1 h2).map Prod.fst = J1.map Prod.fst := by
  ext a
  rw [PMF.map_fst_apply, PMF.map_fst_apply]
  change (∑ c, ∑ b, J1 (a, b) * J2 (b, c) / μ2 b) = ∑ b, J1 (a, b)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => (glue_sums h1 h2 b).1 a

/-- The second marginal of a glued coupling is the second marginal
of the second coupling. -/
private theorem glueCoupling_map_snd {α : Type*} [Fintype α]
    {J1 J2 : PMF (α × α)} {μ2 : PMF α}
    (h1 : J1.map Prod.snd = μ2) (h2 : J2.map Prod.fst = μ2) :
    (glueCoupling J1 J2 μ2 h1 h2).map Prod.snd = J2.map Prod.snd := by
  ext c
  rw [PMF.map_snd_apply, PMF.map_snd_apply]
  change (∑ a, ∑ b, J1 (a, b) * J2 (b, c) / μ2 b) = ∑ b, J2 (b, c)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => (glue_sums h1 h2 b).2 c

/-- The expected distance under a glued coupling is at most the sum
of the expected distances under the two couplings, by the triangle
inequality. -/
private theorem glueCoupling_dist_le {α : Type*} [PseudoMetricSpace α]
    [Fintype α] {J1 J2 : PMF (α × α)} {μ2 : PMF α}
    (h1 : J1.map Prod.snd = μ2) (h2 : J2.map Prod.fst = μ2) :
    ∑ z, ((glueCoupling J1 J2 μ2 h1 h2) z).toReal * dist z.1 z.2 ≤
      (∑ z, (J1 z).toReal * dist z.1 z.2)
        + (∑ z, (J2 z).toReal * dist z.1 z.2) := by
  let w (a b c : α) := J1 (a, b) * J2 (b, c) / μ2 b
  -- Sum out any one coordinate before converting the marginal to a real mass.
  have collapse (f : α → ℝ≥0∞) {m : ℝ≥0∞} (hs : ∑ i, f i = m) (hm : m ≠ ∞) (d : ℝ) :
      ∑ i, (f i).toReal * d = m.toReal * d := by
    subst m
    rw [← Finset.sum_mul, ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hm)]
  calc
    _ = ∑ a, ∑ c, ∑ b, (w a b c).toReal * dist a c := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        exact (collapse (fun b => w a b c) rfl
          ((glueCoupling J1 J2 μ2 h1 h2).apply_ne_top (a, c)) _).symm
    _ ≤ ∑ a, ∑ c, ∑ b, (w a b c).toReal * (dist a b + dist b c) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (dist_triangle a b c) ENNReal.toReal_nonneg
    _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ =>
            collapse (w a b) ((glue_sums h1 h2 b).1 a) (J1.apply_ne_top _) _
        · rw [Finset.sum_comm, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ =>
            collapse (fun a => w a b c) ((glue_sums h1 h2 b).2 c) (J2.apply_ne_top _) _

/-- A coupling for an arbitrary pair, built by gluing the adjacent
couplings along a `Path`: the diagonal coupling at the base, and the
glued coupling at a step, with the expected distance adding over the
step by the path's distance hypothesis. -/
private theorem coupling_of_path {α : Type*} [PseudoMetricSpace α]
    [Fintype α] (K : α → PMF α) (Adj : α → α → Prop)
    (Cadj : ∀ x y, Adj x y → PMF (α × α))
    (hCadj_fst : ∀ x y (h : Adj x y), (Cadj x y h).map Prod.fst = K x)
    (hCadj_snd : ∀ x y (h : Adj x y), (Cadj x y h).map Prod.snd = K y)
    {β : ℝ}
    (hcontract_adj : ∀ x y (h : Adj x y),
      ∑ z, ((Cadj x y h) z).toReal * dist z.1 z.2 ≤ β * dist x y)
    {x z : α} (hpath : Path Adj dist x z) :
    ∃ J : PMF (α × α), J.map Prod.fst = K x ∧ J.map Prod.snd = K z ∧
      (∑ w, (J w).toReal * dist w.1 w.2) ≤ β * dist x z := by
  induction hpath with
  | refl x =>
      let _ : MeasurableSpace α := ⊤
      refine ⟨(K x).map (fun a => (a, a)), ?_, ?_, ?_⟩
      · rw [PMF.map_comp]; exact PMF.map_id _
      · rw [PMF.map_comp]; exact PMF.map_id _
      · rw [← PMF.expect_eq_sum _ (fun z : α × α => dist z.1 z.2), PMF.expect_map]
        simp [Function.comp_def, PMF.expect_const]
  | step h hd hpath ih =>
      obtain ⟨J2, h2fst, h2snd, h2dist⟩ := ih
      refine ⟨glueCoupling (Cadj _ _ h) J2 (K _) (hCadj_snd _ _ h) h2fst,
        ?_, ?_, ?_⟩
      · rw [glueCoupling_map_fst (hCadj_snd _ _ h) h2fst, hCadj_fst _ _ h]
      · rw [glueCoupling_map_snd (hCadj_snd _ _ h) h2fst, h2snd]
      · calc ∑ w, ((glueCoupling (Cadj _ _ h) J2 (K _)
              (hCadj_snd _ _ h) h2fst) w).toReal * dist w.1 w.2
            ≤ (∑ w, ((Cadj _ _ h) w).toReal * dist w.1 w.2)
              + (∑ w, (J2 w).toReal * dist w.1 w.2) :=
            glueCoupling_dist_le (hCadj_snd _ _ h) h2fst
        _ ≤ β * dist _ _ + β * dist _ _ :=
            add_le_add (hcontract_adj _ _ h) h2dist
        _ = β * dist _ _ := by rw [hd, mul_add]

/-- Coupling bound from a contraction assumed for every pair: the
iterated coupling contracts the expected distance, and the coupling
inequality turns that into a total-variation bound. The bound `β ≤ 1`
expresses contraction but is not needed to iterate the estimate. -/
private theorem coupling_tv {α : Type*} [PseudoMetricSpace α] [Fintype α]
    (K : α → PMF α) (C : α → α → PMF (α × α))
    (hC_fst : ∀ x y, (C x y).map Prod.fst = K x)
    (hC_snd : ∀ x y, (C x y).map Prod.snd = K y)
    {β δ : ℝ} (_hβ : β ≤ 1) (hδ : 0 < δ)
    (hdist : ∀ x y : α, x ≠ y → δ ≤ dist x y)
    (hcontract : ∀ x y, ∑ z, (C x y z).toReal * dist z.1 z.2 ≤
      β * dist x y)
    (x y : α) (t : ℕ) :
    tvDist (chainDist K x t) (chainDist K y t) ≤ β ^ t * dist x y / δ := by
  let _ : MeasurableSpace α := ⊤
  let J := chainDist (Function.uncurry C) (x, y) t
  have hJ : TotalVariationCoupling.IsCoupling (chainDist K x t) (chainDist K y t) J :=
    ⟨chainDist_map (Function.uncurry C) K Prod.fst (fun z => hC_fst z.1 z.2) (x, y) t,
     chainDist_map (Function.uncurry C) K Prod.snd (fun z => hC_snd z.1 z.2) (x, y) t⟩
  refine (TotalVariationCoupling.tvDist_le_prob_ne hJ).trans ?_
  rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun z _ =>
    ne_top_of_le_ne_top (J.apply_ne_top z) (Set.indicator_le_self _ _ z),
    le_div_iff₀ hδ, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun z _ => ?_) (chainDist_expected_dist_le C hcontract x y t)
  by_cases h : z.1 = z.2
  · simp [h]
  · rw [Set.indicator_of_mem (show z ∈ {z : α × α | z.1 ≠ z.2} from h)]
    exact mul_le_mul_of_nonneg_left (hdist z.1 z.2 h) ENNReal.toReal_nonneg

/-- Path coupling bound: suppose `Cadj x y` is a one-step coupling
of `K x` and `K y` for every *adjacent* pair `x y`, and the coupled
distance contracts in expectation by `β ≤ 1` on adjacent pairs.
On a finite metric space whose nonzero distances are at least
`δ > 0`, and where every two points are joined by a `Path` (adjacent
steps with additive distance), the chains started at `x`, `y`
satisfy `tvDist ≤ β^t * dist x y / δ` after `t` steps. The
all-pairs coupling is obtained by gluing the adjacent couplings
along the path, then iterating it. -/
theorem path_coupling_tv {α : Type*} [PseudoMetricSpace α] [Fintype α]
    (K : α → PMF α)
    (Adj : α → α → Prop)
    (Cadj : ∀ x y, Adj x y → PMF (α × α))
    (hCadj_fst : ∀ x y (h : Adj x y), (Cadj x y h).map Prod.fst = K x)
    (hCadj_snd : ∀ x y (h : Adj x y), (Cadj x y h).map Prod.snd = K y)
    {β δ : ℝ} (hβ : β ≤ 1) (hδ : 0 < δ)
    (hdist : ∀ x y : α, x ≠ y → δ ≤ dist x y)
    (hcontract_adj : ∀ x y (h : Adj x y),
      ∑ z, ((Cadj x y h) z).toReal * dist z.1 z.2 ≤ β * dist x y)
    (hpath : ∀ x y, Path Adj dist x y)
    (x y : α) (t : ℕ) :
    tvDist (chainDist K x t) (chainDist K y t) ≤ β ^ t * dist x y / δ := by
  choose C hC_fst hC_snd hC_contract using
    fun x y => coupling_of_path K Adj Cadj hCadj_fst hCadj_snd
      hcontract_adj (hpath x y)
  exact coupling_tv K C hC_fst hC_snd hβ hδ hdist hC_contract x y t

end MathlibExt.Probability.PathCoupling
