/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.OuterScore
public import MathlibExt.GraphTheory.RamseyInducedSizes.AugmentationValues
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# All balanced augmentation values lie near the outer score

A single window covers the entire set of augmentations at one index. Its width accounts for
the internal edges of the whole petal union, not only those within the separate petals.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- If each petal in `M` has at most `k` vertices and degree into `W` within `R` of `a`, and
the petals are disjoint from one another and from `W ∪ U`, every balanced augmentation value
lies within `(zk)² + zR + B` of `outerScore + e(U) + target`. -/
public theorem outer_values_window {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W U : Finset (Fin n)) (M : Finset (Finset (Fin n))) {k z : ℕ} {a R target B : ℝ}
    (hWU : Disjoint W U) (hM : (M : Set (Finset (Fin n))).Pairwise Disjoint)
    (hp : ∀ x ∈ M, x.card ≤ k ∧ Disjoint x (W ∪ U) ∧ |(entries G.Adj x W : ℝ) - a| ≤ R)
    {v : ℕ} (hv : v ∈ augmentationValues G W U M z target B) :
    |(v : ℝ) - (outerScore G W U 1 z a + edgesIn G U + target)| ≤
      ((z : ℝ) * k) ^ 2 + z * R + B := by
  classical
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hv
  obtain ⟨hTM,hbal⟩ := mem_filter.mp hT
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hTM
  let V := T.biUnion id
  have hd : Disjoint V (W ∪ U) := (disjoint_biUnion_left ..).mpr (fun x hx => (hp x (hsub hx)).2.1)
  have he := edgesIn_union G (W ∪ U) V hd.symm
  have hs ⦃i j⦄ : G.Adj i j → G.Adj j i := G.adj_symm
  rw [edgesIn_union G W U hWU, entries_union_left G.Adj hWU,entries_swap G.Adj hs W V,
    entries_swap G.Adj hs U V] at he
  have hsize : V.card ≤ z*k := by
    simpa only [hc] using petal_union_card_le T k (fun x hx => (hp x (hsub hx)).1)
  have hcount := (twice_edgesIn G V).trans_le (Rel.card_interedges_le_mul G.Adj V V)
  have hbound : (edgesIn G V : ℝ) ≤ ((z : ℝ)*k)^2 := by
    have hnat : edgesIn G V ≤ (z*k)^2 := (by omega : edgesIn G V ≤ 2*edgesIn G V).trans
      (hcount.trans (by simpa only [sq] using Nat.mul_le_mul hsize hsize))
    exact_mod_cast hnat
  have hW : |(entries G.Adj V W : ℝ) - z*a| ≤ z*R := by
    have hsum := entries_petal_union G T W (fun _ hx _ hy => hM (hsub hx) (hsub hy))
    change entries G.Adj V W = _ at hsum
    have hz : (entries G.Adj V W : ℝ) - z*a = ∑ x ∈ T, ((entries G.Adj x W : ℝ)-a) := by
      rw [hsum,Nat.cast_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hc]
    rw [hz]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _x ∈ T, R := sum_le_sum fun x hx => (hp x (hsub hx)).2.2
      _ = _ := by rw [sum_const,nsmul_eq_mul,hc]
  change |(entries G.Adj V U : ℝ)-target| ≤ B at hbal
  have he' := congrArg (Nat.cast : ℕ → ℝ) he
  simp only [Nat.cast_add] at he'
  change |(edgesIn G (W ∪ U ∪ V) : ℝ) - _| ≤ _
  dsimp only [outerScore]
  apply abs_le.mpr
  obtain ⟨h₁,h₂⟩ := abs_le.mp hW
  obtain ⟨h₃,h₄⟩ := abs_le.mp hbal
  constructor <;> linarith only [he',h₁,h₂,h₃,h₄,hbound,Nat.cast_nonneg (α := ℝ) (edgesIn G V),
    sq_nonneg ((z : ℝ)*k)]

end MathlibExt.GraphTheory.RamseyInducedSizes
