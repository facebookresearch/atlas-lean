/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # A strictly inclusion-increasing coordinate on nonempty compacta -/

public noncomputable section

open Set Metric Topology TopologicalSpace

namespace VietorisGrowth

variable {X : Type*} [MetricSpace X]
local notation "K(" X ")" => NonemptyCompacts X

private lemma separate_size {A B : K(X)} (h : A < B) : ∃ f : C(K(X), ℝ), Monotone f ∧
    (∀ K, f K ∈ Icc 0 1) ∧ (∀ x, f {x} = 0) ∧ f A < f B := by
  obtain ⟨p, hp⟩ := A.nonempty
  obtain ⟨q, hq, miss⟩ := Set.exists_of_ssubset (show (A : Set X) ⊂ B from h)
  let r := min 1 (infDist q A / 3)
  have pos : 0 < r := lt_min zero_lt_one (div_pos ((A.isCompact.isClosed.notMem_iff_infDist_pos
    A.nonempty).mp miss) (by norm_num))
  let v (s : X) (K : K(X)) := max 0 (r - infDist s K)
  have cv (s : X) : Continuous (v s) := continuous_const.max
    (continuous_const.sub (NonemptyCompacts.lipschitz_infDist_const s).continuous)
  have mono (s : X) : Monotone (v s) := fun K L kl ↦ max_le_max_left _ <|
    sub_le_sub_left (infDist_le_infDist_of_subset kl K.nonempty) _
  -- A singleton cannot hit both probe balls, while B hits both centers.
  let f : C(K(X), ℝ) := ⟨fun K ↦ min (v p K) (v q K), (cv p).min (cv q)⟩
  have d : 2 * r ≤ dist p q := by
    have m : r ≤ infDist q A / 3 := min_le_right ..
    have l := infDist_le_dist_of_mem (x := q) hp; rw [dist_comm] at l; linarith
  refine ⟨f, fun _ _ l ↦ min_le_min (mono p l) (mono q l), fun K ↦ ?_, fun x ↦ ?_, ?_⟩
  · refine ⟨le_min (le_max_left ..) (le_max_left ..),(min_le_left ..).trans (max_le zero_le_one ?_)⟩
    exact (sub_le_self _ infDist_nonneg).trans (min_le_left ..)
  · change min (max 0 (r - infDist p (({x} : K(X)) : Set X))) (max 0 (r - infDist q _)) = 0
    simp only [NonemptyCompacts.coe_singleton, infDist_singleton]
    have tri := dist_triangle p x q; rw [dist_comm x q] at tri; grind
  · change min (v p A) (v q A) < min (v p B) (v q B)
    have dr : r ≤ infDist q A / 3 := min_le_right ..
    have low : v q A = 0 := max_eq_left (by linarith)
    have high {s : X} (hs : s ∈ B) : v s B = r := by simp [v, infDist_zero_of_mem hs, pos.le]
    rw [low, high (h.le hp), high hq, min_self]; exact (min_le_right ..).trans_lt pos

/-- **A continuous Whitney size for nonempty compact sets.**

For any separable family of nonempty compacta in a metric space, there is a continuous
nonnegative real function on the entire Hausdorff hyperspace that vanishes on singletons
and is strictly increasing under proper inclusion within the prescribed family.

Source: Existence of a Whitney map for compact metric hyperspaces is classical. The
bounded-probe construction here gives the stated separable metric formulation. For
hyperspace and order-arc conventions see F. Corona-Vázquez, R. A. Quiñones-Estrella,
J. Sánchez-Martínez and H. Villanueva, [*Hyperspaces $C(p,X)$ of finite graphs*](https://arxiv.org/pdf/1905.00564v1),
§2, p. 4; that passage defines order arcs and is not the source of this size construction. -/
theorem whitney_size (D : Set K(X)) (sd : IsSeparable D) :
    ∃ w : C(K(X), ℝ), StrictMonoOn w D ∧ (∀ K, 0 ≤ w K) ∧ ∀ x, w {x} = 0 := by
  classical
  -- Separate all comparable pairs in the chosen family with countably many probes.
  let I := {p : K(X) × K(X) | p ∈ D ×ˢ D ∧ p.1 < p.2}
  let := ((sd.prod sd).mono (show I ⊆ D ×ˢ D from fun _ h ↦ h.1)).separableSpace
  have lind : IsLindelof I := isLindelof_iff_lindelofSpace.mpr inferInstance
  by_cases empty : I = ∅
  · exact ⟨0, fun {a} ha {b} hb lt ↦ (empty ▸ (show (a, b) ∈ I from ⟨⟨ha, hb⟩, lt⟩)).elim,
      fun _ ↦ le_rfl, fun _ ↦ rfl⟩
  have : Nonempty I := (nonempty_iff_ne_empty.mpr empty).to_subtype
  choose f mono bound single sep using fun i : I ↦ separate_size i.prop.2
  let O (i : I) := {p : K(X) × K(X) | f i p.1 < f i p.2}
  obtain ⟨g, cov⟩ := lind.indexed_countable_subcover O
    (fun i ↦ isOpen_lt ((f i).continuous.comp continuous_fst)
      ((f i).continuous.comp continuous_snd))
    (fun p h ↦ mem_iUnion.mpr ⟨⟨p, h⟩, sep ⟨p, h⟩⟩)
  let c (n : ℕ) := ((1:ℝ)/2)^n
  let z (n : ℕ) (K : K(X)) := c n * f (g n) K
  have pos (n) : 0 < c n := by dsimp [c]; positivity
  have nn (n K) : 0 ≤ z n K := mul_nonneg (pos n).le (bound _ K).1
  have dom (n K) : ‖z n K‖ ≤ c n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (nn ..)]
    exact mul_le_of_le_one_right (pos n).le (bound _ K).2
  have cont := continuous_tsum (fun n ↦ (f (g n)).continuous.const_mul (c n))
    summable_geometric_two dom
  refine ⟨⟨fun K ↦ ∑' n, z n K, cont⟩,
    fun {A} ha {B} hb h ↦ ?_, fun K ↦ tsum_nonneg (fun n ↦ nn n K), fun x ↦ ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp (cov (show (A, B) ∈ I from ⟨⟨ha, hb⟩, h⟩))
    exact (summable_geometric_two.of_norm_bounded (fun n ↦ dom n B)).tsum_lt_tsum_of_nonneg
      (fun n ↦ nn n A) (fun n ↦ mul_le_mul_of_nonneg_left (mono _ h.le) (pos n).le)
      (mul_lt_mul_of_pos_left (show f (g j) A < f (g j) B from hj) (pos j))
  · change ∑' n, c n * f (g n) {x} = 0; simp [single]

end VietorisGrowth
