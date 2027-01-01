/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.Forms
public import Mathlib.Data.Finset.Powerset
import MathlibExt.Topology.Homotopy.BorsukUlam
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Simultaneous bisection by a form

Sum the product of the positive parts of the values on each strict
majority subset. This continuous function is positive exactly when
a strict majority of the values are positive. Equality at antipodal
coefficient vectors therefore rules out a strict majority of either sign.
The sample index retains multiplicity even at coincident locations.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "V" => (Fin 4 → ℝ)
local notation "Poly" => MvPolynomial (Fin 4) ℝ
local notation "E" n => EuclideanSpace ℝ (Fin n)

attribute [local instance] finite_forms

variable {α ι : Type}

private noncomputable def score (S : Finset α) (f : α → ℝ) : ℝ :=
  ∑ T ∈ S.powerset.filter (fun T => S.card < 2 * T.card), ∏ x ∈ T, max (f x) 0

private theorem score_pos (S : Finset α) (f : α → ℝ) :
    0 < score S f ↔
      ∃ T ⊆ S, S.card < 2 * T.card ∧ ∀ x ∈ T, 0 < f x := by
  unfold score
  rw [Finset.sum_pos_iff_of_nonneg (fun T _ => Finset.prod_nonneg fun _ _ => le_max_right _ _)]
  constructor
  · rintro ⟨T, ht, hp⟩
    obtain ⟨hs, h⟩ := Finset.mem_filter.mp ht
    refine ⟨T, Finset.mem_powerset.mp hs, h, ?_⟩
    intro x hx
    by_contra! he
    exact hp.ne' (Finset.prod_eq_zero hx (max_eq_right he))
  · rintro ⟨T, ht, h, hp⟩
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht, h⟩,
      Finset.prod_pos fun x hx => (hp x hx).trans_le (le_max_left _ _)⟩

private theorem half {S T : Finset α} {f : α → ℝ}
    (he : score S f = score S (-f)) (ht : T ⊆ S) (hp : ∀ x ∈ T, 0 < f x) :
    2 * T.card ≤ S.card := by
  classical
  by_contra! h
  have hs := (score_pos S f).mpr ⟨T, ht, h, hp⟩
  rw [he, score_pos] at hs
  obtain ⟨U, hu, h', hn⟩ := hs
  have hd : Disjoint T U := Finset.disjoint_left.mpr fun {x} hx hx' =>
    (not_lt_of_ge (neg_nonpos.mpr (hp x hx).le)) (hn x hx')
  have hc := Finset.card_le_card (Finset.union_subset ht hu)
  rw [Finset.card_union_of_disjoint hd] at hc
  omega

/-- For finite samples indexed by a finite type smaller than the dimension
of degree-`d` real forms in four variables, some nonzero such form has
at most half of each sample on each strict side. Sample elements are
counted separately even when their locations agree. This uses
`MathlibExt.Topology.Homotopy.BorsukUlamWanted.borsukUlam`. -/
public theorem bisect [Fintype ι] (S : ι → Finset α) (x : α → V) (d : ℕ)
    (hd : Fintype.card ι < Module.finrank ℝ (Forms 4 d)) :
    ∃ F : Poly, F.IsHomogeneous d ∧ F ≠ 0 ∧ ∀ i, ∀ T ⊆ S i,
      ((∀ a ∈ T, 0 < MvPolynomial.eval (x a) F) ∨
        (∀ a ∈ T, MvPolynomial.eval (x a) F < 0)) → 2 * T.card ≤ (S i).card := by
  let n := Fintype.card ι
  have h : Module.finrank ℝ (E (n + 1)) ≤ Module.finrank ℝ (Forms 4 d) := by
    rw [finrank_euclideanSpace_fin]
    exact hd
  obtain ⟨L, hl⟩ := finrank_le_iff_exists_linearMap.mp h
  let P := (MvPolynomial.homogeneousSubmodule (Fin 4) ℝ d).subtype.comp L
  let f (a : α) := (MvPolynomial.aeval (R := ℝ) (x a)).toLinearMap.comp P
  let B := Metric.sphere (0 : E (n + 1)) 1
  let e := Fintype.equivFin ι
  let g (v : B) : E n := WithLp.toLp 2 fun j => score (S (e.symm j)) (fun a => f a v.val)
  have hg : Continuous g := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    apply continuous_pi
    intro j
    apply continuous_finsetSum
    intro T _
    apply continuous_finsetProd
    intro a _
    exact ((f a).continuous_of_finiteDimensional.comp continuous_subtype_val).max continuous_const
  obtain ⟨v, hv⟩ := MathlibExt.Topology.Homotopy.BorsukUlamWanted.borsukUlam g hg
  refine ⟨P v, (L v).property, ?_, ?_⟩
  · intro hz
    have h0 : v.val = 0 := hl ((Subtype.ext hz : L v = 0).trans (map_zero L).symm)
    have h1 := Metric.mem_sphere.mp v.property
    rw [h0, dist_self] at h1
    exact zero_ne_one h1
  intro i T ht hs
  let w := fun a => MvPolynomial.eval (x a) (P v)
  have he : score (S i) w = score (S i) (-w) := by
    have hh := congrArg (fun z : E n => z (e i)) hv
    change score (S (e.symm (e i))) (fun a => f a v.val) =
      score (S (e.symm (e i))) (fun a => f a (-v.val)) at hh
    simp only [e.symm_apply_apply, map_neg] at hh
    exact hh
  rcases hs with hp | hn
  · exact half he ht hp
  · apply half (f := -w) (by rw [neg_neg, he]) ht
    exact fun a ha => neg_pos.mpr (hn a ha)

end MathlibExt.Geometry.MotionIncidences
