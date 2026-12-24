/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.SingleLinkage
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Least symmetric distortion of an ultrametric fit

Replacing a metric on a fixed labeled set by an ultrametric allows no movement or deletion
of points. For a symmetric factor $K$, compare each original distance to the single-linkage
chain distance times $K^2$. On $n+1$ points, at most $n$ edges are needed in a simple chain.
-/

public section

open Set SimpleGraph

namespace MathlibExt.Topology.TDA

variable {X : Type*}

/-- **Ultrametric fitting on the same points with a symmetric factor.**
A factor $K\ge1$ is feasible for a distance table $d$ if there is a genuine ultrametric
$u$ on the same set of points such that $d(x,y)\le K u(x,y)$ and $u(x,y)\le K d(x,y)$
for every pair. The factor is not the product of the two one-sided constants.

Source: defined here. -/
@[expose] def HasUltrametricFit (d : X → X → ℝ) (K : ℝ) : Prop :=
  1 ≤ K ∧ ∃ U : MetricSpace X, @IsUltrametricDist X U.toDist ∧
    ∀ x y, d x y ≤ K * U.dist x y ∧ U.dist x y ≤ K * d x y

private lemma fit_lower [d₀ : MetricSpace X] {K : ℝ} (h : HasUltrametricFit d₀.dist K)
    (x y : X) : d₀.dist x y ≤ K ^ 2 * slDist d₀.dist x y := by
  obtain ⟨hK, U, hu, hf⟩ := h
  have hpos : 0 < K := zero_lt_one.trans_le hK
  have h := le_slDist (d := d₀.dist) (u := fun x y ↦ U.dist x y / K)
    (fun a b ↦ (div_le_iff₀ hpos).mpr (by simpa only [mul_comm K] using (hf a b).2))
    (fun a ↦ by rw [U.dist_self, zero_div]) (fun a b ↦ by rw [U.dist_comm a b])
    (fun a b c ↦ by
      rw [max_div_div_right hpos.le]
      exact div_le_div_of_nonneg_right (hu.dist_triangle_max a b c) hpos.le) x y
  have H := (div_le_iff₀ hpos).mp h
  calc d₀.dist x y ≤ K * U.dist x y := (hf x y).1
    _ ≤ K * (slDist d₀.dist x y * K) := mul_le_mul_of_nonneg_left H hpos.le
    _ = _ := by ring

@[instance_reducible] private noncomputable def fittedMetric [MetricSpace X] (K : ℝ) (hK : 0 < K)
    (h : ∀ x y : X, dist x y ≤ K ^ 2 * slDist dist x y) : MetricSpace X where
  dist x y := K * slDist dist x y
  dist_self x := by rw [slDist_self, mul_zero]
  dist_comm x y := by rw [slDist_comm dist x y]
  dist_triangle x y z := by
    apply mul_le_mul_of_nonneg_left _ hK.le |>.trans_eq (mul_add K _ _)
    exact (slDist_le_max dist x y z).trans (max_le (le_add_of_nonneg_right (slDist_nonneg ..))
      (le_add_of_nonneg_left (slDist_nonneg ..)))
  eq_of_dist_eq_zero := by
    intro x y H
    have hz := (mul_eq_zero.mp H).resolve_left hK.ne'
    have ht := h x y; rw [hz, mul_zero] at ht
    exact dist_le_zero.mp ht

/-- **Single-linkage test for the existence of an ultrametric fit.**
For a metric $d$ let $u_*(x,y)$ be the infimum over chains from $x$ to $y$ of their
largest edge length. A symmetric factor $K$ is feasible for an ultrametric on the same
points exactly when $K\ge1$ and $d(x,y)\le K^2 u_*(x,y)$ for every pair. There is no
finiteness assumption; in particular the test detects when chains collapse two points.

Source: proved here. -/
theorem hasUltrametricFit_iff_slDist [d₀ : MetricSpace X] (K : ℝ) :
    HasUltrametricFit (dist : X → X → ℝ) K ↔
      1 ≤ K ∧ ∀ x y : X, dist x y ≤ K ^ 2 * slDist dist x y := by
  constructor
  · intro h; exact ⟨h.1, fit_lower h⟩
  · rintro ⟨hk, h⟩
    have hK := zero_lt_one.trans_le hk
    let U := fittedMetric K hK h
    have ht (x y z : X) : U.dist x z ≤ max (U.dist x y) (U.dist y z) := by
      change K * slDist d₀.dist x z ≤ max (K * slDist d₀.dist x y) (K * slDist d₀.dist y z)
      rw [← mul_max_of_nonneg _ _ hK.le]
      exact mul_le_mul_of_nonneg_left (slDist_le_max ..) hK.le
    refine ⟨hk, U, @IsUltrametricDist.mk X U.toDist ht, fun x y ↦ ⟨?_, ?_⟩⟩
    · change d₀.dist x y ≤ K * (K * slDist d₀.dist x y)
      simpa only [sq, mul_assoc] using h x y
    · change K * slDist d₀.dist x y ≤ K * d₀.dist x y
      exact mul_le_mul_of_nonneg_left (slDist_le (@dist_nonneg X d₀.toPseudoMetricSpace x y)) hK.le

/-- **Least symmetric ultrametric distortion, including infinite metric spaces.**
Suppose the single-linkage distance $u_*$ is positive between distinct points and the
ratios $d(x,y)/u_*(x,y)$ there are bounded above. The least feasible symmetric factor
is the square root of the supremum of those ratios together with $1$. This factor is
attained even when no pair realizes the supremum; adjoining $1$ covers singleton and
empty spaces as well.

Source: proved here. -/
theorem isLeast_ultrametric_fit_factor [MetricSpace X]
    (hsep : ∀ x y : X, x ≠ y → 0 < slDist dist x y) :
    let R := insert (1 : ℝ) {r | ∃ x y : X, x ≠ y ∧ r = dist x y / slDist dist x y}
    BddAbove R → IsLeast {K | HasUltrametricFit (dist : X → X → ℝ) K} (Real.sqrt (sSup R)) := by
  intro R hR
  have hone : (1 : ℝ) ∈ R := Or.inl rfl
  have h₁ := le_csSup hR hone
  have hs := Real.sq_sqrt (zero_le_one.trans h₁)
  have hk : 1 ≤ Real.sqrt (sSup R) := by simpa using Real.sqrt_le_sqrt h₁
  constructor
  · apply (hasUltrametricFit_iff_slDist _).mpr
    refine ⟨hk, fun x y ↦ ?_⟩
    rcases eq_or_ne x y with rfl | hxy
    · simp [slDist_self]
    · have hm : dist x y / slDist dist x y ∈ R := Or.inr ⟨x,y,hxy,rfl⟩
      rw [hs]; exact (div_le_iff₀ (hsep x y hxy)).mp (le_csSup hR hm)
  · intro K h
    obtain ⟨hK, hd⟩ := (hasUltrametricFit_iff_slDist _).mp h
    apply Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hK, csSup_le ⟨1, hone⟩ ?_⟩
    rintro r (rfl | ⟨x,y,hxy,rfl⟩)
    · nlinarith [sq_nonneg (K-1)]
    · exact (div_le_iff₀ (hsep x y hxy)).mpr (hd x y)

private lemma walk_bound [PseudoMetricSpace X] {r : ℝ} {x y : X} (w : (ripsGraph r).Walk x y) :
    dist x y ≤ (w.length : ℝ) * r := by
  induction w with
  | nil => simp
  | @cons x y z h w ih =>
    rw [Walk.length_cons, Nat.cast_add_one, add_mul, one_mul]
    exact (dist_triangle x y z).trans (by linarith only [(ripsGraph_adj.mp h).2, ih])

/-- **A symmetric ultrametric fit within the square root of the number of gaps.**
Every metric on $n+1$ points with $n\ge1$ admits an ultrametric on the same points
with both multiplicative comparison factors at most $\sqrt n$.

Source: proved here. -/
theorem hasUltrametricFit_sqrt_card_sub_one [MetricSpace X] [Fintype X] {n : ℕ}
    (hn : 1 ≤ n) (hcard : Fintype.card X = n + 1) :
    HasUltrametricFit (dist : X → X → ℝ) (Real.sqrt n) := by
  apply (hasUltrametricFit_iff_slDist _).mpr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by simpa using Real.sqrt_le_sqrt hn', fun x y ↦ ?_⟩
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  let r := slDist dist x y
  have hr := slDist_nonneg dist x y
  have hxy : SLEquiv dist r x y := (slEquiv_iff_slDist_le hr).mpr le_rfl
  obtain ⟨w, hw⟩ := (slEquiv_dist_iff_reachable.mp hxy).exists_isPath
  have hlen := hw.length_lt; rw [hcard] at hlen
  have hw' : (w.length : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hlen
  exact (walk_bound w).trans (mul_le_mul_of_nonneg_right hw' hr)

private abbrev lineTable {n : ℕ} (i j : Fin (n + 1)) : ℝ := |(i.val : ℝ) - j.val|

private lemma unit_chain (n : ℕ) (k : ℕ) (hk : k ≤ n) :
    SLEquiv (lineTable (n := n)) 1 0 ⟨k, by omega⟩ := by
  induction k with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    apply Relation.EqvGen.trans _ (⟨k, by omega⟩ : Fin (n + 1)) _ (ih (by omega))
    apply Relation.EqvGen.rel
    change |(k : ℝ) - (k+1 : ℕ)| ≤ 1
    simp

/-- **Equally spaced points attain the worst symmetric ultrametric factor.**
On the $n+1$ points $0,1,\ldots,n$ with their ordinary distance, where $n\ge1$, a genuine
ultrametric on the same labels can approximate every pair in both multiplicative directions
with factor $K$ exactly when $K\ge\sqrt n$.

Source: proved here. -/
theorem hasUltrametricFit_integer_segment_iff {n : ℕ} (hn : 1 ≤ n) (K : ℝ) :
    HasUltrametricFit (fun i j : Fin (n + 1) ↦ |(i.val : ℝ) - j.val|) K ↔ Real.sqrt n ≤ K := by
  let _ : MetricSpace (Fin (n + 1)) := MetricSpace.induced (fun i ↦ (i.val : ℝ))
    (fun _ _ h ↦ Fin.ext (Nat.cast_injective h)) inferInstance
  change HasUltrametricFit (dist : Fin (n + 1) → Fin (n + 1) → ℝ) K ↔ _
  have hl : slDist dist (0 : Fin (n + 1)) (Fin.last n) ≤ 1 :=
    csInf_le (slDist_set_bddBelow _ _ _) ⟨zero_le_one, unit_chain n n le_rfl⟩
  constructor
  · intro h
    have hk : 0 ≤ K := zero_le_one.trans h.1
    have H := (fit_lower h 0 (Fin.last n)).trans (mul_le_mul_of_nonneg_left hl (sq_nonneg K))
    apply Real.sqrt_le_iff.mpr ⟨hk, ?_⟩
    change |((0 : Fin (n + 1)).val : ℝ) - (Fin.last n).val| ≤ K^2 * 1 at H
    simpa using H
  · intro hk
    obtain ⟨hs, U, hu, hf⟩ := hasUltrametricFit_sqrt_card_sub_one (X := Fin (n + 1)) hn
      (Fintype.card_fin _)
    refine ⟨hs.trans hk, U, hu, fun x y ↦ ⟨?_, ?_⟩⟩
    · exact (hf x y).1.trans
        (mul_le_mul_of_nonneg_right hk (@dist_nonneg _ U.toPseudoMetricSpace _ _))
    · exact (hf x y).2.trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))

end MathlibExt.Topology.TDA
