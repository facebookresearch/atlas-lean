/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.PotentialLaw
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.Algebra.Monoid

/-! # Multi-buyer selection of the support top and the split of `∆` (Algorithms 2 and 3)

Algorithm 2 of Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763) picks, for a step `∆ > 0`, the
support top `ū = max {p ∈ [v, u] : Ψ(p) ≥ ∆}` of the total potential `Ψ = ∑ Ψ_i`, and
Algorithm 3 splits `∆` among the buyers. Here each `Ψ_i` is a nonincreasing function on `ℝ`
that vanishes above `u` (for an actual buyer, its potential clamped at its monopoly price;
`BuyerPotential`).

* `selectTotal`: `ū = sup {p ∈ [v, u] : ∆ ≤ Ψ(p)}`.
* `Function.leftLim f x` and `Function.rightLim f x`: the one-sided limits of an antitone
  function.
* `jumpSet s Ψ ū`: the buyers whose potential jumps down at `ū`
  (`Function.rightLim < Function.leftLim`). For actual
  buyers these are the buyers with an atom at `ū` (the set `W` of Algorithm 3).
* `multiBuyer_selection`: `v ≤ ū ≤ u`; `Ψ ≥ ∆` on `[v, ū)` and `Ψ < ∆` above `ū`; the total
  potential at the threshold is bracketed by the one-sided limits,
  `∑ Function.rightLim Ψ_i ū ≤ ∆ ≤ ∑ Function.leftLim Ψ_i ū`; and there are shares
  `∆_i ∈ [Function.rightLim Ψ_i ū, Function.leftLim Ψ_i ū]` with
  `∑ ∆_i = ∆`, `∆_i ≤ Ψ_i(q)` for `q < ū` (the selection invariant), `Ψ_i(p) ≤ ∆_i` for `p > ū`,
  and `∆_i = Ψ_i(ū)` for every buyer outside the jump set.

For a buyer in the jump set, `Ψ_i(ū) ≤ ∆_i` can fail (test `JQDiscreteContinuumMultiBuyer`).
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

variable {ι : Type*}

/-- For a finite set `s` and reals `a i ≤ b i` (`i ∈ s`) with `∑ i ∈ s, a i ≤ D ≤ ∑ i ∈ s, b i`,
there are reals `d i` with `a i ≤ d i ≤ b i` for every `i ∈ s` and `∑ i ∈ s, d i = D`. -/
theorem exists_split_between (s : Finset ι) {a b : ι → ℝ} {D : ℝ}
    (hab : ∀ i ∈ s, a i ≤ b i) (hlow : ∑ i ∈ s, a i ≤ D) (hhigh : D ≤ ∑ i ∈ s, b i) :
    ∃ d : ι → ℝ, (∀ i ∈ s, a i ≤ d i ∧ d i ≤ b i) ∧ ∑ i ∈ s, d i = D := by
  have hAB : ∑ i ∈ s, a i ≤ ∑ i ∈ s, b i := Finset.sum_le_sum hab
  by_cases hEq : ∑ i ∈ s, b i - ∑ i ∈ s, a i = 0
  · exact ⟨a, fun i hi => ⟨le_rfl, hab i hi⟩, by linarith⟩
  · have hpos : 0 < ∑ i ∈ s, b i - ∑ i ∈ s, a i := lt_of_le_of_ne (by linarith) (Ne.symm hEq)
    set t := (D - ∑ i ∈ s, a i) / (∑ i ∈ s, b i - ∑ i ∈ s, a i) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hpos]; linarith
    refine ⟨fun i => a i + t * (b i - a i), fun i hi => ⟨?_, ?_⟩, ?_⟩
    · change a i ≤ a i + t * (b i - a i)
      have := mul_nonneg ht0 (sub_nonneg.2 (hab i hi)); linarith
    · change a i + t * (b i - a i) ≤ b i
      have := mul_le_of_le_one_left (sub_nonneg.2 (hab i hi)) ht1; linarith
    · change ∑ i ∈ s, (a i + t * (b i - a i)) = D
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ht,
        div_mul_cancel₀ _ hpos.ne']
      ring

/-- `selectTotal s Ψ D v u` is the supremum of the set of `p ∈ [v, u]` with `D ≤ ∑ i ∈ s, Ψ i p`
(`sSup`, so `0` when that set is empty). -/
noncomputable def selectTotal (s : Finset ι) (Ψ : ι → ℝ → ℝ) (D v u : ℝ) : ℝ :=
  sSup {p ∈ Icc v u | D ≤ ∑ i ∈ s, Ψ i p}

/-- The subset `{i ∈ s | Function.rightLim (Ψ i) x < Function.leftLim (Ψ i) x}` of buyers
whose potential jumps down at `x`. -/
noncomputable def jumpSet (s : Finset ι) (Ψ : ι → ℝ → ℝ) (x : ℝ) : Finset ι :=
  s.filter fun i => Function.rightLim (Ψ i) x < Function.leftLim (Ψ i) x

/-- For a finite set `s`, antitone functions `Ψ i : ℝ → ℝ` (`i ∈ s`) vanishing on `(u, ∞)`,
reals `D > 0` and `v ≤ u` with `D ≤ ∑ i ∈ s, Ψ i v`: putting `ub = selectTotal s Ψ D v u`, `v ≤
ub ≤ u`, `D ≤ ∑ i ∈ s, Ψ i p` on `[v, ub)`, `∑ i ∈ s, Ψ i p < D` on `(ub, ∞)`, `∑ i ∈ s,
Function.rightLim (Ψ i) ub ≤ D ≤ ∑ i ∈ s, Function.leftLim (Ψ i) ub`, and there exist shares `d
: ι → ℝ` with `Function.rightLim (Ψ i) ub ≤ d i ≤ Function.leftLim (Ψ i) ub`, `∑ i ∈ s, d i =
D`, `d i ≤ Ψ i q` for `q < ub`, `Ψ i p ≤ d i` for `p > ub`, and `d i = Ψ i ub` for `i ∉ jumpSet
s Ψ ub`. -/
theorem multiBuyer_selection (s : Finset ι) {Ψ : ι → ℝ → ℝ} {D v u : ℝ}
    (hanti : ∀ i ∈ s, Antitone (Ψ i)) (hzero : ∀ i ∈ s, ∀ p, u < p → Ψ i p = 0)
    (hD0 : 0 < D) (hvu : v ≤ u) (hDv : D ≤ ∑ i ∈ s, Ψ i v) :
    let ub := selectTotal s Ψ D v u
    v ≤ ub ∧ ub ≤ u ∧
      (∀ p ∈ Ico v ub, D ≤ ∑ i ∈ s, Ψ i p) ∧ (∀ p, ub < p → ∑ i ∈ s, Ψ i p < D) ∧
      ∑ i ∈ s, Function.rightLim (Ψ i) ub ≤ D ∧ D ≤ ∑ i ∈ s, Function.leftLim (Ψ i) ub ∧
      ∃ d : ι → ℝ, (∀ i ∈ s, Function.rightLim (Ψ i) ub ≤ d i ∧ d i ≤ Function.leftLim (Ψ i) ub) ∧
        ∑ i ∈ s, d i = D ∧
        (∀ i ∈ s, ∀ q, q < ub → d i ≤ Ψ i q) ∧ (∀ i ∈ s, ∀ p, ub < p → Ψ i p ≤ d i) ∧
        (∀ i ∈ s, i ∉ jumpSet s Ψ ub → d i = Ψ i ub) := by
  intro ub
  set S := {p ∈ Icc v u | D ≤ ∑ i ∈ s, Ψ i p} with hS
  have hvS : v ∈ S := ⟨⟨le_rfl, hvu⟩, hDv⟩
  have hbdd : BddAbove S := ⟨u, fun p hp => hp.1.2⟩
  have hne : S.Nonempty := ⟨v, hvS⟩
  have htot : Antitone fun p => ∑ i ∈ s, Ψ i p := fun x y hxy =>
    Finset.sum_le_sum fun i hi => hanti i hi hxy
  have hvub : v ≤ ub := le_csSup hbdd hvS
  have hubu : ub ≤ u := csSup_le hne fun p hp => hp.1.2
  have hbelow : ∀ p ∈ Ico v ub, D ≤ ∑ i ∈ s, Ψ i p := by
    intro p hp
    obtain ⟨q, hqS, hpq⟩ := exists_lt_of_lt_csSup hne hp.2
    exact hqS.2.trans (htot hpq.le)
  have habove : ∀ p, ub < p → ∑ i ∈ s, Ψ i p < D := by
    intro p hp
    by_contra hge
    push Not at hge
    rcases le_or_gt p u with hpu | hpu
    · exact absurd (le_csSup hbdd ⟨⟨hvub.trans hp.le, hpu⟩, hge⟩) (not_le.2 hp)
    · rw [Finset.sum_eq_zero fun i hi => hzero i hi p hpu] at hge
      linarith
  -- the right limits
  have hR : ∑ i ∈ s, Function.rightLim (Ψ i) ub ≤ D := by
    have ht : Tendsto (fun p => ∑ i ∈ s, Ψ i p) (𝓝[>] ub)
        (𝓝 (∑ i ∈ s, Function.rightLim (Ψ i) ub)) :=
      tendsto_finsetSum s fun i hi => (hanti i hi).tendsto_rightLim ub
    exact le_of_tendsto ht (by
      filter_upwards [self_mem_nhdsWithin] with p hp using (habove p hp).le)
  -- the left limits
  have hL : D ≤ ∑ i ∈ s, Function.leftLim (Ψ i) ub := by
    rcases eq_or_lt_of_le hvub with hveq | hvlt
    · calc D ≤ ∑ i ∈ s, Ψ i v := hDv
        _ ≤ ∑ i ∈ s, Function.leftLim (Ψ i) ub := Finset.sum_le_sum fun i hi => by
            rw [hveq]; exact (hanti i hi).le_leftLim le_rfl
    · have ht : Tendsto (fun p => ∑ i ∈ s, Ψ i p) (𝓝[<] ub)
          (𝓝 (∑ i ∈ s, Function.leftLim (Ψ i) ub)) :=
        tendsto_finsetSum s fun i hi => (hanti i hi).tendsto_leftLim ub
      exact ge_of_tendsto ht (by
        filter_upwards [Ioo_mem_nhdsLT hvlt] with p hp using hbelow p ⟨hp.1.le, hp.2⟩)
  have hab : ∀ i ∈ s, Function.rightLim (Ψ i) ub ≤ Function.leftLim (Ψ i) ub := fun i hi =>
    (hanti i hi).rightLim_le_leftLim le_rfl
  obtain ⟨d, hd, hsum⟩ := exists_split_between s hab hR hL
  refine ⟨hvub, hubu, hbelow, habove, hR, hL, d, hd, hsum, fun i hi q hq =>
    (hd i hi).2.trans ((hanti i hi).leftLim_le hq), fun i hi p hp =>
    ((hanti i hi).le_rightLim hp).trans (hd i hi).1, fun i hi hj => ?_⟩
  have hnot : ¬ Function.rightLim (Ψ i) ub < Function.leftLim (Ψ i) ub := fun h =>
    hj (by unfold jumpSet; exact Finset.mem_filter.2 ⟨hi, h⟩)
  push Not at hnot
  have h1 := (hanti i hi).rightLim_le (le_refl ub)
  have h2 := (hanti i hi).le_leftLim (le_refl ub)
  have h3 := (hd i hi).1
  have h4 := (hd i hi).2
  linarith

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
