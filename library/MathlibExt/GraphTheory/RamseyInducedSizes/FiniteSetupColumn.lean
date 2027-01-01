/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.RandomAugmentation
public import MathlibExt.GraphTheory.RamseyInducedSizes.OuterColumn
import MathlibExt.GraphTheory.RamseyInducedSizes.EnergyCluster
import Mathlib.Tactic.Linarith

/-!
# Combining the two graph lemmas at finite scales

The square-root-width energy window is split into a constant number of smaller bins. This
makes the augmentation theorem applicable while retaining a common smooth reference for the
outer packing. The deletion size and the number of petals are kept explicit.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset Filter

open Classical in
/-- The per-deletion-size conclusion of the augmentation theorem, specialized to petal bound 65. -/
@[expose] public noncomputable def AugmentsAt (m : ℕ) (δ ξ γ B : ℝ) : Prop :=
  ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (W U : Finset (Fin n))
    (M : Finset (Finset (Fin n))) (d s : ℕ) (w : ℝ), Disjoint W U → 3 * m ≤ U.card →
    2 * ⌈Real.sqrt m⌉₊ * (65 ^ 2 + 1) ≤ M.card → (M : Set (Finset (Fin n))).Pairwise Disjoint →
    (∀ x ∈ M, Disjoint x (W ∪ U) ∧ x.card ≤ 65 ∧ entries G.Adj x U = d ∧
      |(entries G.Adj x W : ℝ) - w| ≤ ξ * Real.sqrt m) →
    (M : Set (Finset (Fin n))).Pairwise (fun x y => δ * U.card ≤ (disagreements G U x y).card) →
    (s : ℝ) ≤ ξ * Real.sqrt m →
    (U.powersetCard m).card ≤ 4 * ((U.powersetCard m).filter fun D =>
      γ * (s + 1 : ℕ) * Real.sqrt m ≤ (augmentationValues G W (U \ D) M (s + 1)
        ((s + 1 : ℕ) * (d - (m : ℝ) / U.card * d)) (B * m)).card).card

/-- For every positive separation fraction, compatible augmentation constants work uniformly
at every sufficiently large deletion size. -/
public theorem eventually_augments {δ : ℝ} (hd : 0 < δ) :
    ∃ ξ > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ m : ℕ in atTop, AugmentsAt m δ ξ γ B :=
  random_augmentation 65 (by decide) δ hd

/-- The finite scale conditions for an outer walk with `n` ambient vertices, deletion size `m`,
`z` augmentation petals, and `q` bins. Under these conditions the graph estimates give the
linear yield per row `b n` and the density `η√n` of preliminary centres. -/
public structure ColumnScales (n m z q : ℕ) (η ξ b γ : ℝ) : Prop where
  /-- Nonempty augmentation. -/
  petals_pos : 0 < z
  /-- Fits the inner augmentation size limit. -/
  fit : (z : ℝ) ≤ ξ * Real.sqrt m
  /-- Sufficiently few added vertices for the outer windows. -/
  upper : (z : ℝ) ≤ Real.sqrt n
  /-- Cost of the endpoint degree correction. -/
  endpoint : 65 * (z : ℝ) ≤ 68 * η * Real.sqrt n
  /-- Enough centres to apply the sampling argument. -/
  many : 1010 ≤ η * Real.sqrt n
  /-- Cumulative error budget. -/
  error : 24000 * Real.sqrt m ≤ η * Real.sqrt n
  /-- A narrow bin can be selected in a square-root-width interval. -/
  bins : 520 * Real.sqrt n < q * (ξ * Real.sqrt m)
  /-- A constant fraction of the matching suffices for the first exposure. -/
  population : (2 * q * (2 * ⌈Real.sqrt m⌉₊ * (65 ^ 2 + 1)) : ℕ) ≤ (n : ℝ) ^ (3 / 4 : ℝ)
  /-- Number of values at one successful time. -/
  labels : b * n ≤ γ * z * Real.sqrt m

/-- A discrepancy setup in a graph, with reservoir `U`, common endpoint petal degrees, and
pairwise separation `δ|U|`, gives a large column of order `t + (|U|-m) + kz`. The scale conditions
are independent of the graph and of the endpoint degrees. -/
public theorem finite_setup_column {n k z t m q d₁ d₂ d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (L H U : Finset (Fin n)) (M : Finset (Finset (Fin n))) {η δ ξ γ B b : ℝ}
    (hn : 0 < n) (hm : 0 < m) (ht : 0 < t) (hL : L.card = t) (hH : H.card = t)
    (hLH : Disjoint L H) (hLU : Disjoint L U) (hHU : Disjoint H U) (hk : k ≤ 65)
    (hU : 3 * m ≤ U.card) (hξ : 0 < ξ) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hs : ColumnScales n m z q η ξ b γ) (haug : AugmentsAt m δ ξ γ B)
    (hbig : (n : ℝ) ^ (3 / 4 : ℝ) ≤ M.card) (hpair : (M : Set (Finset (Fin n))).Pairwise Disjoint)
    (hpet : ∀ x ∈ M, Disjoint x (L ∪ H ∪ U) ∧ x.card = k ∧ entries G.Adj x L = d₁ ∧
      entries G.Adj x H = d₂ ∧ entries G.Adj x U = d)
    (hsep : (M : Set (Finset (Fin n))).Pairwise
      (fun x y => δ * U.card ≤ (disagreements G U x y).card))
    (hgap : let α := 1 - (m : ℝ) / U.card
      136 * η * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (edgesIn G H + α * entries G.Adj H U) -
        (edgesIn G L + α * entries G.Adj L U)) :
    columnRate η b B * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (edgeColumn G (t + (U.card - m) + k * z)).card := by
  classical
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hzr := Real.sqrt_pos.mpr hnr
  have hNE : M.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((Real.rpow_pos_of_pos hnr _).trans_le hbig))
  obtain ⟨W,a,hW₀,hW₁,ha₀,ha₁,hwalk,hstep⟩ := outer_energy_walk G L H M hL hH ht hLH hNE
    (fun x hx => ⟨(hpet x hx).2.1.le,(hpet x hx).2.2.1,(hpet x hx).2.2.2.1⟩)
  have htn : t ≤ n := hL ▸ (by simpa only [Fintype.card_fin] using card_le_univ L)
  let R := 260 * Real.sqrt n
  have hr : 0 < ξ * Real.sqrt m := mul_pos hξ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
  have hchoices (i : ℕ) : ∃ T : Finset (Finset (Fin n)), ∃ w : ℝ, i ≤ t → T ⊆ M ∧
      2 * ⌈Real.sqrt m⌉₊ * (65 ^ 2 + 1) ≤ T.card ∧ ∀ x ∈ T,
        |(entries G.Adj x (W i) : ℝ) - w| ≤ ξ * Real.sqrt m ∧
        |(entries G.Adj x (W i) : ℝ) - a i| ≤ R := by
    by_cases hi : i ≤ t
    · have h := (hwalk i hi).2.2
      have henergy : ∑ x ∈ M, ((entries G.Adj x (W i) : ℝ) - a i)^2 ≤ M.card*R^2/4 := by
        apply h.trans
        dsimp only [R]
        rw [mul_pow (260 : ℝ),Real.sq_sqrt hnr.le]
        have hk' : (k : ℝ) ^ 2 ≤ 65 ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hk) 2
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr htn) hk'
          (sq_nonneg _) hnr.le) (Nat.cast_nonneg (α := ℝ) M.card)]
      obtain ⟨T,hT,w,hc,hprop⟩ := energy_cluster M _ (show 0 < R by dsimp only [R]; positivity) hr
        (q := q) (by dsimp only [R]; linarith only [hs.bins]) henergy
      have hq : 0 < q := by by_contra! hq; have hh := hs.bins; rw [Nat.eq_zero_of_le_zero hq] at hh;
                            simp only [Nat.cast_zero,zero_mul] at hh; linarith only [hh,hzr]
      have hbase := ((Nat.cast_le (α := ℝ)).mp (hs.population.trans hbig)).trans hc
      refine ⟨T,w,fun _ => ⟨hT,Nat.le_of_mul_le_mul_left hbase (by omega),hprop⟩⟩
    · exact ⟨∅,0,fun hh => (hi hh).elim⟩
  choose T w hT using hchoices
  let target := (z : ℝ) * (d - (m : ℝ)/U.card*d)
  have hWdis (i : ℕ) (hi : i ≤ t) := (disjoint_union_left.mpr ⟨hLU,hHU⟩).mono_left (hwalk i hi).1
  have hout (i : ℕ) (hi : i ≤ t) (x : Finset (Fin n)) (hx : x ∈ T i) :=
    (hpet x ((hT i hi).1 hx)).1.mono_right (union_subset_union (hwalk i hi).1 Subset.rfl)
  apply column_of_augmented_walk G U W T a target hB hb hn hm (by omega) htn hk hs.upper hs.many
    hs.error (fun i hi => ⟨(hwalk i hi).2.1,hWdis i hi,
      fun _ hx _ hy => hpair ((hT i hi).1 hx) ((hT i hi).1 hy),fun x hx =>
      ⟨(hpet x ((hT i hi).1 hx)).2.1,hout i hi x hx,((hT i hi).2.2 x hx).2⟩⟩)
    (fun i hi => ⟨(hstep i hi).1.trans (by exact_mod_cast hk), (hstep i hi).2⟩)
  · intro i hi
    have hzc : z-1+1 = z := by have h := hs.petals_pos; omega
    have hf : ((z-1 : ℕ) : ℝ) ≤ ξ*Real.sqrt m := (Nat.cast_le.mpr (Nat.sub_le ..)).trans hs.fit
    have h := haug n G (W i) U (T i) d (z-1) (w i) (hWdis i hi) hU (hT i hi).2.1
      (fun _ hx _ hy => hpair ((hT i hi).1 hx) ((hT i hi).1 hy))
      (fun x hx => ⟨hout i hi x hx,((hpet x ((hT i hi).1 hx)).2.1).trans_le hk,
        (hpet x ((hT i hi).1 hx)).2.2.2.2,((hT i hi).2.2 x hx).1⟩)
      (fun _ hx _ hy => hsep ((hT i hi).1 hx) ((hT i hi).1 hy)) hf
    rw [hzc] at h
    apply h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro D hD
    exact mem_filter.mpr ⟨(mem_filter.mp hD).1,hs.labels.trans (mem_filter.mp hD).2⟩
  · obtain ⟨x,hx⟩ := hNE
    have hd₁ : (d₁ : ℝ) ≤ 65*n := by
      rw [← (hpet x hx).2.2.1]
      exact_mod_cast (Rel.card_interedges_le_mul G.Adj x L).trans (Nat.mul_le_mul
        ((hpet x hx).2.1.trans_le hk) (hL ▸ htn))
    have hpen := mul_le_mul_of_nonneg_right hs.endpoint hnr.le
    have hpen' := mul_le_mul_of_nonneg_left hd₁ (Nat.cast_nonneg (α := ℝ) z)
    have hnp : (n : ℝ) ^ (3/2 : ℝ) = n * Real.sqrt n := by
      rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,Real.rpow_add hnr,Real.rpow_one,Real.sqrt_eq_rpow]
    dsimp only [outerScore]
    rw [hW₀,hW₁,ha₀,ha₁]
    dsimp only at hgap
    rw [hnp] at hgap
    linarith only [hgap,hpen,hpen',mul_nonneg (Nat.cast_nonneg (α := ℝ) z) (Nat.cast_nonneg d₂)]

end MathlibExt.GraphTheory.RamseyInducedSizes
