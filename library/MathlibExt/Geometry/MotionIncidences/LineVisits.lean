/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.SignCells
public import MathlibExt.Geometry.MotionIncidences.Along
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Choose

/-!
# Sign cells visited by a line

Between consecutive real roots of the restricted product, every factor
has constant sign. For each strict sign pattern choose one parameter
and count the distinct roots below it. These counts distinguish patterns.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "V" => (Fin 4 → ℝ)
local notation "Poly" => MvPolynomial (Fin 4) ℝ

variable {fs : List Poly} {u v : V} {a b : ℝ} {d : ℕ}

private theorem constant_sign (ha : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, MvPolynomial.eval (u + t • v) fs.prod ≠ 0) :
    pattern fs (u + a • v) = pattern fs (u + b • v) := by
  induction fs with
  | nil => rfl
  | cons F fs ih =>
    simp only [List.prod_cons, map_mul, mul_ne_zero_iff] at h
    have hc : Continuous fun t : ℝ => MvPolynomial.eval (u + t • v) F := by
      exact F.continuous_eval.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hn : (0 : ℝ) ∉ (fun t : ℝ => MvPolynomial.eval (u + t • v) F) '' Set.Icc a b :=
      fun ⟨t, ht, he⟩ => (h t ht).1 he
    have he : 0 < MvPolynomial.eval (u + a • v) F ↔ 0 < MvPolynomial.eval (u + b • v) F := by
      constructor
      · exact fun hp => lt_of_not_ge fun he =>
          hn (intermediate_value_Icc' ha hc.continuousOn ⟨he, hp.le⟩)
      · exact fun hp => lt_of_not_ge fun he =>
          hn (intermediate_value_Icc ha hc.continuousOn ⟨he, hp.le⟩)
    exact congrArg₂ List.cons (decide_eq_decide.mpr he) (ih fun t ht => (h t ht).2)

private theorem same_count {R : Finset ℝ} (ha : a ≤ b)
    (hp : ∀ t : ℝ, MvPolynomial.eval (u + t • v) fs.prod = 0 → t ∈ R)
    (hb : MvPolynomial.eval (u + b • v) fs.prod ≠ 0)
    (hc : (R.filter (· < a)).card =
      (R.filter (· < b)).card) :
    pattern fs (u + a • v) = pattern fs (u + b • v) := by
  apply constant_sign ha
  intro t ht hz
  have ht' := lt_of_le_of_ne ht.2 (by rintro rfl; contradiction)
  have hm := hp t hz
  apply hc.not_lt
  apply Finset.card_lt_card
  refine ⟨fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
    lt_of_lt_of_le (Finset.mem_filter.mp h).2 ha⟩, ?_⟩
  exact fun h => (not_lt_of_ge ht.1)
    (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hm, ht'⟩))).2

/-- The line meets the affine chart at a vector of the indicated sign
pattern where the product does not vanish. -/
@[expose] public def Visits (fs : List Poly) (s : List Bool) (L : Line) : Prop :=
  ∃ x ∈ L.val, x 3 = 1 ∧ MvPolynomial.eval x fs.prod ≠ 0 ∧ pattern fs x = s

/-- A line visits at most `d+1` strict sign patterns from any finite
list of distinct patterns if the product is homogeneous of degree `d`. -/
public theorem visits_le (h : fs.prod.IsHomogeneous d) (L : Line) (B : Finset (List Bool))
    (hs : ∀ s ∈ B, Visits fs s L) : B.card ≤ d + 1 := by
  classical
  by_cases hn : B.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨s, hs'⟩ := hn
  obtain ⟨u, hu, hu₃, hn, _⟩ := hs s hs'
  obtain ⟨v, _, _, hv⟩ := chart hu hu₃
  obtain ⟨R, hr, hp⟩ := affine_roots h u v (fun e => hn (by simpa using e 0))
  have ht (s) (hs' : s ∈ B) : ∃ t : ℝ, MvPolynomial.eval (u + t • v) fs.prod ≠ 0 ∧
      pattern fs (u + t • v) = s := by
    obtain ⟨x, hx, h₃, hx', he⟩ := hs s hs'
    obtain ⟨t, rfl⟩ := hv x hx h₃
    exact ⟨t, hx', he⟩
  choose! t ht he using ht
  let f (s) := (R.filter (· < t s)).card
  rw [← Finset.card_range (d + 1)]
  apply Finset.card_le_card_of_injOn f
  · intro s _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hr))
  intro i hi j hj hij
  refine (he i hi).symm.trans (Eq.trans ?_ (he j hj))
  rcases le_total (t i) (t j) with hle | hle
  · exact same_count hle hp (ht j hj) hij
  · exact (same_count hle hp (ht i hi) hij.symm).symm

/-- Across any finite family of strict sign patterns, the sum of line
counts from `S` is at most `(d+1)|S|` for a product homogeneous of degree `d`. -/
public theorem occupancy (h : fs.prod.IsHomogeneous d) (S : Finset Line)
    (B : Finset (List Bool)) :
    ∑ s ∈ B, (traceOn S {L | Visits fs s L}).card ≤ (d + 1) * S.card := by
  classical
  have hv (L : Line) (_ : L ∈ S) : (traceOn B {s | Visits fs s L}).card ≤ d + 1 :=
    visits_le h L _ fun s hs => (mem_traceOn.mp hs).2
  have he : ∑ s ∈ B, (traceOn S {L | Visits fs s L}).card =
      ∑ L ∈ S, (traceOn B {s | Visits fs s L}).card := by
    simp only [traceOn, Finset.card_filter, Set.mem_ofPred_eq]
    rw [Finset.sum_comm]
  rw [he, mul_comm]
  exact Finset.sum_le_card_nsmul _ _ _ hv

end MathlibExt.Geometry.MotionIncidences
