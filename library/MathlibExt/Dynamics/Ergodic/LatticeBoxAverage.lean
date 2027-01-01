/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Order.Group.Lattice

import Mathlib.Tactic

/-!
# Pointwise convergence of weighted box averages for ergodic actions of `ℤ ^ d`

For an ergodic measure-preserving action of `ℤ ^ d` on a probability space, the weighted averages
of an integrable function over the boxes `[0, N) ^ d` converge almost everywhere. The weights are
bounded, vary by at most `C / N` between neighbouring lattice points for `N ≥ 1`, and have box
means that converge as `N → ∞`.

## Main results

* `mul_measureReal_boxMax_le`: the maximal inequality for averages over boxes.
* `ergodicVAdd_of_forall_preimage_eq`: ergodicity from the strictly invariant sets.
* `ae_tendsto_boxAvg`: the pointwise convergence theorem.
-/

@[expose] public section

namespace MathlibExt.Dynamics.Ergodic.LatticeBoxAverage

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

/-- The box `y + [0, N) ^ d` of `ℤ ^ d`, as a finite set. -/
def box (y : Fin d → ℤ) (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (y i) (y i + N)

namespace Internal

/-- A point `z` lies in `y + [0, N) ^ d` exactly when `y i ≤ z i < y i + N` for every `i`. -/
theorem mem_box {y z : Fin d → ℤ} {N : ℕ} : z ∈ box y N ↔ ∀ i, y i ≤ z i ∧ z i < y i + N := by
  simp [box]

/-- The box `y + [0, N) ^ d` has `N ^ d` points. -/
theorem card_box (y : Fin d → ℤ) (N : ℕ) : (box y N).card = N ^ d := by
  simp [box, Fintype.card_piFinset]

end Internal

open Internal

section Boxes

private theorem sum_box_add (y : Fin d → ℤ) (N : ℕ) {M : Type*} [AddCommMonoid M]
    (F : (Fin d → ℤ) → M) : ∑ x ∈ box 0 N, F (x + y) = ∑ z ∈ box y N, F z := by
  refine Finset.sum_nbij' (fun x => x + y) (fun z => z - y) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_box] at hx ⊢
    intro i
    have := hx i
    simp only [Pi.zero_apply, Pi.add_apply] at this ⊢
    omega
  · intro z hz
    rw [mem_box] at hz ⊢
    intro i
    have := hz i
    simp only [Pi.zero_apply, Pi.sub_apply] at this ⊢
    omega
  · intro x _; simp
  · intro z _; simp
  · intro x _; rfl

-- Covering inequality for boxes. If each point `y` of a set of points of `[0, L) ^ d` is the corner
-- of a box of side at most `n` on which the sum of a nonnegative function exceeds `l` times the
-- volume, then `l` times the number of these points is at most `3 ^ d` times the sum of the
-- function over `[0, L + n) ^ d`.
private theorem card_mul_le_sum {F : (Fin d → ℤ) → ℝ} (hF : ∀ z, 0 ≤ F z) {l : ℝ} (hl : 0 ≤ l)
    (n L : ℕ) {A : Finset (Fin d → ℤ)} (hA : A ⊆ box 0 L)
    (hAn : ∀ y ∈ A, ∃ N, 1 ≤ N ∧ N ≤ n ∧ l * (N : ℝ) ^ d ≤ ∑ z ∈ box y N, F z) :
    l * A.card ≤ 3 ^ d * ∑ z ∈ box 0 (L + n), F z := by
  classical
  choose! N hN1 hNn hNs using hAn
  obtain ⟨u, huA, hdis, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun y : Fin d → ℤ => (box y (N y) : Set (Fin d → ℤ))) (A : Set (Fin d → ℤ))
    (fun y => (N y : ℝ)) 2 (by norm_num) (fun _ _ => Nat.cast_nonneg _) n
    (fun y hy => Nat.cast_le.2 (hNn y hy)) (fun y hy => ⟨y, by
      have := hN1 y hy
      simp only [Finset.mem_coe, mem_box]
      intro i
      omega⟩)
  have hufin : u.Finite := A.finite_toSet.subset huA
  set U : Finset (Fin d → ℤ) := hufin.toFinset
  have hU : ∀ y, y ∈ U ↔ y ∈ u := fun y => hufin.mem_toFinset
  have hUA : ∀ y ∈ U, y ∈ A := fun y hy => huA ((hU y).1 hy)
  -- the enlarged boxes cover
  have hcover : A ⊆ U.biUnion fun b => box (fun i => b i - 2 * N b) (3 * N b) := by
    intro y hy
    obtain ⟨b, hb, ⟨z, hz⟩, hle⟩ := hcov y hy
    have hle' : N y ≤ 2 * N b := by exact_mod_cast hle
    refine Finset.mem_biUnion.2 ⟨b, (hU b).2 hb, mem_box.2 fun i => ?_⟩
    have h1 := mem_box.1 (Finset.mem_coe.1 hz.1) i
    have h2 := mem_box.1 (Finset.mem_coe.1 hz.2) i
    push_cast
    omega
  have hcard : (A.card : ℝ) ≤ ∑ b ∈ U, 3 ^ d * (N b : ℝ) ^ d := by
    have h1 : A.card ≤ ∑ b ∈ U, (3 * N b) ^ d := by
      refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
      exact Finset.sum_le_sum fun b _ => (card_box _ _).le
    calc (A.card : ℝ) ≤ ((∑ b ∈ U, (3 * N b) ^ d : ℕ) : ℝ) := Nat.cast_le.2 h1
      _ = ∑ b ∈ U, 3 ^ d * (N b : ℝ) ^ d := by
          push_cast
          exact Finset.sum_congr rfl fun b _ => mul_pow _ _ _
  have hdisj : (U : Set (Fin d → ℤ)).PairwiseDisjoint fun b => box b (N b) := by
    intro b hb c hc hbc
    have := hdis ((hU b).1 hb) ((hU c).1 hc) hbc
    exact Finset.disjoint_coe.1 this
  have hsub : (U.biUnion fun b => box b (N b)) ⊆ box 0 (L + n) := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.1 hz
    have h1 := mem_box.1 (hA (hUA b hb))
    have h2 := mem_box.1 hzb
    have h3 := hNn b (hUA b hb)
    rw [mem_box]
    intro i
    have h4 := h1 i
    have h5 := h2 i
    simp only [Pi.zero_apply] at h4 ⊢
    push_cast
    omega
  calc l * A.card ≤ l * ∑ b ∈ U, 3 ^ d * (N b : ℝ) ^ d := mul_le_mul_of_nonneg_left hcard hl
    _ = 3 ^ d * ∑ b ∈ U, l * (N b : ℝ) ^ d := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ 3 ^ d * ∑ b ∈ U, ∑ z ∈ box b (N b), F z := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb => hNs b (hUA b hb))
          (by positivity)
    _ = 3 ^ d * ∑ z ∈ U.biUnion fun b => box b (N b), F z := by rw [Finset.sum_biUnion hdisj]
    _ ≤ 3 ^ d * ∑ z ∈ box 0 (L + n), F z :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hF z)
          (by positivity)

private theorem abs_sum_sub_sum_le {K : (Fin d → ℤ) → ℝ} {C : ℝ} (hK : ∀ z, |K z| ≤ C) (i : Fin d)
    {N : ℕ} (hN : 1 ≤ N) :
    |∑ z ∈ box 0 N, K z - ∑ z ∈ box (Pi.single i 1) N, K z| ≤
      2 * C * ((N : ℝ) ^ d - ((N - 1 : ℕ) : ℝ) ^ d) := by
  classical
  set D : Finset (Fin d → ℤ) := box 1 (N - 1)
  have key : ∀ y : Fin d → ℤ, D ⊆ box y N →
      |∑ z ∈ box y N, K z - ∑ z ∈ D, K z| ≤ C * ((N : ℝ) ^ d - ((N - 1 : ℕ) : ℝ) ^ d) := by
    intro y hD
    rw [← Finset.sum_sdiff hD, add_sub_cancel_right]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ => hK z).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hD, card_box, card_box,
      Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le N 1) d), mul_comm]
    push_cast
    exact le_rfl
  have h1 := key 0 fun z hz => by
    rw [mem_box] at hz ⊢
    intro j
    have := hz j
    simp only [Pi.one_apply, Pi.zero_apply] at this ⊢
    omega
  have h2 := key (Pi.single i 1) fun z hz => by
    rw [mem_box] at hz ⊢
    intro j
    have := hz j
    simp only [Pi.one_apply] at this
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same]
      omega
    · simp only [Pi.single_eq_of_ne hj]
      omega
  have h3 := abs_sub_le (∑ z ∈ box 0 N, K z) (∑ z ∈ D, K z) (∑ z ∈ box (Pi.single i 1) N, K z)
  rw [abs_sub_comm (∑ z ∈ D, K z)] at h3
  linarith

end Boxes

/-- A measure-preserving action of a countable additive group on a probability space is ergodic
when every measurable set that is invariant under all the elements of the group has measure `0` or
`1`. -/
theorem ergodicVAdd_of_forall_preimage_eq {G Ω : Type*} [AddGroup G] [Countable G] [AddAction G Ω]
    [MeasurableSpace Ω] [MeasurableConstVAdd G Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure G Ω μ] (h : ∀ s : Set Ω, MeasurableSet s →
      (∀ z : G, (z +ᵥ ·) ⁻¹' s = s) → μ s = 0 ∨ μ s = 1) : ErgodicVAdd G Ω μ where
  aeconst_of_forall_preimage_vadd_ae_eq := by
    intro s hs hinv
    set s' := ⋂ z : G, (z +ᵥ ·) ⁻¹' s
    have hs' : MeasurableSet s' := MeasurableSet.iInter fun z => measurable_const_vadd z hs
    have hs'inv : ∀ w : G, (w +ᵥ ·) ⁻¹' s' = s' := by
      intro w
      ext ω
      simp only [s', mem_preimage, mem_iInter, ← add_vadd]
      exact ⟨fun h z => by simpa using h (z - w), fun h z => h (z + w)⟩
    have hae : ∀ᵐ ω ∂μ, (ω ∈ s' ↔ ω ∈ s) := by
      filter_upwards [ae_all_iff.2 fun z => (hinv z).mem_iff] with ω hω
      simp only [s', mem_iInter]
      exact ⟨fun h => (hω 0).1 (h 0), fun h z => (hω z).2 h⟩
    rw [eventuallyEmptyOrUniv_iff]
    rcases h s' hs' hs'inv with h0 | h1
    · right
      filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 h0] with ω h2 h3
      exact fun h => h3 (h2.2 h)
    · left
      filter_upwards [hae, (prob_compl_eq_zero_iff hs').2 h1] with ω h3 h4
      exact h3.1 h4

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [AddAction (Fin d → ℤ) Ω]
  [MeasurableConstVAdd (Fin d → ℤ) Ω]

/-- Points `ω` at which the sum of `h (x +ᵥ ω)` over `x ∈ [0, N) ^ d` exceeds `l N ^ d` for some
`N` with `1 ≤ N ≤ n`. -/
def boxMax (d : ℕ) [AddAction (Fin d → ℤ) Ω] (h : Ω → ℝ) (n : ℕ) (l : ℝ) : Set Ω :=
  {ω | ∃ N, 1 ≤ N ∧ N ≤ n ∧ l * (N : ℝ) ^ d < ∑ x ∈ box (0 : Fin d → ℤ) N, h (x +ᵥ ω)}

private theorem integrable_vadd [VAddInvariantMeasure (Fin d → ℤ) Ω μ] {h : Ω → ℝ}
    (hh : Integrable h μ) (z : Fin d → ℤ) : Integrable (fun ω => h (z +ᵥ ω)) μ :=
  (measurePreserving_vadd z μ).integrable_comp_of_integrable hh

section Maximal

private theorem measurableSet_boxMax {h : Ω → ℝ} (hh : Measurable h) (n : ℕ)
    (l : ℝ) : MeasurableSet (boxMax d h n l) := by
  have h1 : boxMax d h n l = ⋃ N ∈ Finset.Icc 1 n,
      {ω | l * (N : ℝ) ^ d < ∑ x ∈ box (0 : Fin d → ℤ) N, h (x +ᵥ ω)} := by
    ext ω
    simp [boxMax, and_assoc]
  rw [h1]
  refine Finset.measurableSet_biUnion _ fun N _ => measurableSet_lt measurable_const ?_
  exact Finset.measurable_fun_sum _ fun x _ => hh.comp (measurable_const_vadd x)

/-- **Maximal inequality for averages over boxes.** For a measure-preserving action of `ℤ ^ d` on
a probability space, a measurable integrable function `h ≥ 0`, a natural number `n` and `l ≥ 0`,
`l` times the measure of the set of points at which the average of `h` along the box `[0, N) ^ d`
exceeds `l` for some `N` with `1 ≤ N ≤ n` is at most `3 ^ d` times the integral of `h`. -/
theorem mul_measureReal_boxMax_le [IsProbabilityMeasure μ] [VAddInvariantMeasure (Fin d → ℤ) Ω μ]
    {h : Ω → ℝ} (hh : Measurable h) (hh0 : ∀ ω, 0 ≤ h ω) (hhi : Integrable h μ) (n : ℕ) {l : ℝ}
    (hl : 0 ≤ l) :
    l * μ.real (boxMax d h n l) ≤ 3 ^ d * ∫ ω, h ω ∂μ := by
  classical
  set E := boxMax d h n l
  have hE : MeasurableSet E := measurableSet_boxMax hh n l
  have hind : ∀ y : Fin d → ℤ, Integrable (fun ω => E.indicator (fun _ => (1 : ℝ)) (y +ᵥ ω)) μ :=
    integrable_vadd ((integrable_const (1 : ℝ)).indicator hE)
  have hindv : ∀ y : Fin d → ℤ, ∫ ω, E.indicator (fun _ => (1 : ℝ)) (y +ᵥ ω) ∂μ = μ.real E := by
    intro y
    rw [integral_vadd_eq_self (μ := μ), integral_indicator_const _ hE]
    simp
  -- inequality on a large box
  have hL : ∀ L : ℕ, l * ((L : ℝ) ^ d * μ.real E) ≤
      3 ^ d * (((L + n : ℕ) : ℝ) ^ d * ∫ ω, h ω ∂μ) := by
    intro L
    have hpt : ∀ ω, l * ∑ y ∈ box (0 : Fin d → ℤ) L, E.indicator (fun _ => (1 : ℝ)) (y +ᵥ ω) ≤
        3 ^ d * ∑ z ∈ box (0 : Fin d → ℤ) (L + n), h (z +ᵥ ω) := by
      intro ω
      have h1 : ∑ y ∈ box (0 : Fin d → ℤ) L, E.indicator (fun _ => (1 : ℝ)) (y +ᵥ ω) =
          (((box (0 : Fin d → ℤ) L).filter fun y => y +ᵥ ω ∈ E).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        exact Finset.sum_congr rfl fun y _ => by rw [Set.indicator_apply]
      rw [h1]
      refine card_mul_le_sum (fun z => hh0 _) hl n L (Finset.filter_subset _ _) fun y hy => ?_
      obtain ⟨N, hN1, hNn, hN⟩ := (Finset.mem_filter.1 hy).2
      refine ⟨N, hN1, hNn, hN.le.trans (le_of_eq ?_)⟩
      simp only [← add_vadd]
      exact sum_box_add y N fun z => h (z +ᵥ ω)
    have h2 := integral_mono ((integrable_finsetSum _ fun y _ => hind y).const_mul l)
      ((integrable_finsetSum _ fun z _ => integrable_vadd hhi z).const_mul (3 ^ d)) hpt
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun y _ => hind y,
      integral_finsetSum _ fun z _ => integrable_vadd hhi z] at h2
    simp only [hindv, integral_vadd_eq_self (μ := μ), Finset.sum_const, card_box,
      nsmul_eq_mul] at h2
    push_cast at h2 ⊢
    exact h2
  -- passage to the limit
  have hlim : Tendsto (fun L : ℕ => 3 ^ d * ((1 + (n : ℝ) / ((L + 1 : ℕ) : ℝ)) ^ d *
      ∫ ω, h ω ∂μ)) atTop (𝓝 (3 ^ d * ((1 + 0) ^ d * ∫ ω, h ω ∂μ))) := by
    have h1 : Tendsto (fun L : ℕ => (n : ℝ) / ((L + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).comp (tendsto_add_atTop_nat 1)
    exact (((h1.const_add 1).pow d).mul_const _).const_mul _
  rw [add_zero, one_pow, one_mul] at hlim
  refine ge_of_tendsto' hlim fun L => ?_
  have hpos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  have h3 := hL (L + 1)
  have h4 : 1 + (n : ℝ) / ((L + 1 : ℕ) : ℝ) = ((L + 1 + n : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) := by
    field_simp
    push_cast
    ring
  have hpd : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) ^ d := by positivity
  rw [h4, div_pow, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hpd]
  linarith

end Maximal

/-- Weights `W N x` bounded by `C`, with `|W N (x + e_i) - W N x| ≤ C / N` for `N ≥ 1` and each unit
vector `e_i`, whose averages over the boxes `[0, N) ^ d` converge to `c` as `N → ∞`. -/
structure IsSlowWeight (W : ℕ → (Fin d → ℤ) → ℝ) (C c : ℝ) : Prop where
  /-- The weights are bounded by `C`. -/
  bound : ∀ N x, |W N x| ≤ C
  /-- For `N ≥ 1`, the weights vary by at most `C / N` between neighbouring points. -/
  slow : ∀ N, 1 ≤ N → ∀ x i, |W N (x + Pi.single i 1) - W N x| ≤ C / N
  /-- The averages of the weights over the boxes `[0, N) ^ d` converge to `c`. -/
  mean : Tendsto (fun N : ℕ => (∑ x ∈ box 0 N, W N x) / (N : ℝ) ^ d) atTop (𝓝 c)

/-- Weighted average `N ^ (-d) ∑ W N x * f (x +ᵥ ω)` over `x ∈ [0, N) ^ d`. -/
noncomputable def boxAvg (W : ℕ → (Fin d → ℤ) → ℝ) (f : Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (∑ x ∈ box 0 N, W N x * f (x +ᵥ ω)) / (N : ℝ) ^ d

section HasBoxLimit

variable {W : ℕ → (Fin d → ℤ) → ℝ} {C c : ℝ}

/-- Measurable integrable functions `g` whose weighted averages `boxAvg W g N` converge to
`c * ∫ g ∂μ` almost everywhere. -/
private def HasBoxLimit (μ : Measure Ω) (W : ℕ → (Fin d → ℤ) → ℝ) (c : ℝ) (g : Ω → ℝ) : Prop :=
  Measurable g ∧ Integrable g μ ∧
    ∀ᵐ ω ∂μ, Tendsto (fun N => boxAvg W g N ω) atTop (𝓝 (c * ∫ ω, g ω ∂μ))

omit [MeasurableConstVAdd (Fin d → ℤ) Ω] in
private theorem HasBoxLimit.lin {g g' : Ω → ℝ} (hg : HasBoxLimit μ W c g)
    (hg' : HasBoxLimit μ W c g') (α β : ℝ) :
    HasBoxLimit μ W c fun ω => α * g ω + β * g' ω := by
  refine ⟨(hg.1.const_mul α).add (hg'.1.const_mul β),
    (hg.2.1.const_mul α).add (hg'.2.1.const_mul β), ?_⟩
  filter_upwards [hg.2.2, hg'.2.2] with ω h1 h2
  have h3 := (h1.const_mul α).add (h2.const_mul β)
  have e1 : α * (c * ∫ ω, g ω ∂μ) + β * (c * ∫ ω, g' ω ∂μ) =
      c * ∫ ω, (α * g ω + β * g' ω) ∂μ := by
    rw [integral_add (hg.2.1.const_mul α) (hg'.2.1.const_mul β), integral_const_mul,
      integral_const_mul]
    ring
  rw [e1] at h3
  refine h3.congr fun N => ?_
  simp only [boxAvg, mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

omit [MeasurableConstVAdd (Fin d → ℤ) Ω] in
private theorem hasBoxLimit_const [IsProbabilityMeasure μ] (hW : IsSlowWeight W C c) (c₀ : ℝ) :
    HasBoxLimit μ W c fun _ => c₀ := by
  refine ⟨measurable_const, integrable_const _, Eventually.of_forall fun ω => ?_⟩
  have h1 := hW.mean.mul_const c₀
  simp only [integral_const, probReal_univ, one_smul]
  refine h1.congr fun N => ?_
  rw [boxAvg, div_mul_eq_mul_div, Finset.sum_mul]

private theorem hasBoxLimit_coboundary [IsProbabilityMeasure μ] [ErgodicVAdd (Fin d → ℤ) Ω μ]
    (hW : IsSlowWeight W C c) {h : Ω → ℝ} (hh : Measurable h) {M : ℝ} (hM : ∀ ω, |h ω| ≤ M)
    (i : Fin d) : HasBoxLimit μ W c fun ω => h ω - h ((Pi.single i 1 : Fin d → ℤ) +ᵥ ω) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hW.bound 0 0)
  have hhi : Integrable h μ :=
    Integrable.of_bound hh.aestronglyMeasurable M (Eventually.of_forall hM)
  have hhT := hh.comp (measurePreserving_vadd (Pi.single i 1 : Fin d → ℤ) μ).measurable
  refine ⟨hh.sub hhT, hhi.sub (integrable_vadd hhi _), Eventually.of_forall fun ω => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ω)
  rw [integral_sub hhi (integrable_vadd hhi _), integral_vadd_eq_self (μ := μ), sub_self, mul_zero]
  -- explicit bound
  have hbound : ∀ N : ℕ, 1 ≤ N →
      |boxAvg W (fun ω => h ω - h ((Pi.single i 1 : Fin d → ℤ) +ᵥ ω)) N ω| ≤
        C * M / N + 2 * (C * M) * (1 - (1 - 1 / (N : ℝ)) ^ d) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hNd : (0 : ℝ) < (N : ℝ) ^ d := by positivity
    set K : (Fin d → ℤ) → ℝ := fun x => W N (x - Pi.single i 1) * h (x +ᵥ ω)
    have hK : ∀ x, |K x| ≤ C * M := fun x => by
      rw [abs_mul]; exact mul_le_mul (hW.bound _ _) (hM _) (abs_nonneg _) hC
    have e1 : ∑ x ∈ box 0 N, W N x * (h (x +ᵥ ω) - h ((Pi.single i 1 : Fin d → ℤ) +ᵥ (x +ᵥ ω))) =
        ∑ x ∈ box 0 N, (W N x - W N (x - Pi.single i 1)) * h (x +ᵥ ω) +
          (∑ x ∈ box 0 N, K x - ∑ x ∈ box (Pi.single i 1) N, K x) := by
      rw [← sum_box_add (Pi.single i 1) N K, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [K, ← add_vadd, add_sub_cancel_right]
      rw [add_comm (Pi.single i 1) x]
      ring
    have h1 : |∑ x ∈ box 0 N, (W N x - W N (x - Pi.single i 1)) * h (x +ᵥ ω)| ≤
        (N : ℝ) ^ d * (C * M / N) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => C * M / N) fun x _ => ?_).trans (le_of_eq ?_)
      · rw [abs_mul]
        have h2 := hW.slow N hN (x - Pi.single i 1) i
        rw [sub_add_cancel] at h2
        refine (mul_le_mul h2 (hM _) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
        ring
      · rw [Finset.sum_const, card_box, nsmul_eq_mul]
        push_cast
        ring
    have h2 := abs_sum_sub_sum_le hK i hN
    have h3 : ((N - 1 : ℕ) : ℝ) ^ d = (N : ℝ) ^ d * (1 - 1 / (N : ℝ)) ^ d := by
      rw [← mul_pow, Nat.cast_sub hN]
      congr 1
      field_simp
      simp
    rw [boxAvg, abs_div, abs_of_pos hNd, div_le_iff₀ hNd, e1]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [h3]
    ring
  have hlim : Tendsto (fun N : ℕ => C * M / N + 2 * (C * M) * (1 - (1 - 1 / (N : ℝ)) ^ d)) atTop
      (𝓝 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (C * M)
    have h2 := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    have h3 := h1.add ((((h2.const_sub 1).pow d).const_sub 1).const_mul (2 * (C * M)))
    simpa using h3
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact hbound N hN

end HasBoxLimit

section Density

variable [IsProbabilityMeasure μ] [ErgodicVAdd (Fin d → ℤ) Ω μ]

-- A measurable function that is almost everywhere invariant under the generators of an ergodic
-- action of `ℤ ^ d` is almost everywhere constant.
omit [IsProbabilityMeasure μ] in
private theorem ae_eq_const_of_forall_single {v : Ω → ℝ} (hv : Measurable v)
    (hinv : ∀ i : Fin d, (fun ω => v ((Pi.single i 1 : Fin d → ℤ) +ᵥ ω)) =ᵐ[μ] v) :
    ∃ c₀ : ℝ, v =ᵐ[μ] fun _ => c₀ := by
  -- invariance under the whole group
  let H : AddSubgroup (Fin d → ℤ) :=
    { carrier := {z | (fun ω => v (z +ᵥ ω)) =ᵐ[μ] v}
      zero_mem' := by
        change (fun ω => v ((0 : Fin d → ℤ) +ᵥ ω)) =ᵐ[μ] v
        simp only [zero_vadd]
        exact EventuallyEq.rfl
      add_mem' := by
        intro z w hz hw
        have h1 : (fun ω => v (z +ᵥ (w +ᵥ ω))) =ᵐ[μ] fun ω => v (w +ᵥ ω) :=
          (measurePreserving_vadd w μ).quasiMeasurePreserving.ae_eq_comp hz
        change (fun ω => v ((z + w) +ᵥ ω)) =ᵐ[μ] v
        simp only [add_vadd]
        exact h1.trans hw
      neg_mem' := by
        intro z hz
        have h1 : (fun ω => v (z +ᵥ (-z +ᵥ ω))) =ᵐ[μ] fun ω => v (-z +ᵥ ω) :=
          (measurePreserving_vadd (-z) μ).quasiMeasurePreserving.ae_eq_comp hz
        simp only [vadd_neg_vadd] at h1
        exact h1.symm }
  have hall : ∀ z : Fin d → ℤ, (fun ω => v (z +ᵥ ω)) =ᵐ[μ] v := by
    intro z
    have h1 : z ∈ H := by
      rw [← Finset.univ_sum_single z]
      refine H.sum_mem fun i _ => ?_
      have h2 : (Pi.single i (z i) : Fin d → ℤ) = z i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h2]
      exact H.zsmul_mem (hinv i) _
    exact h1
  refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  exact eventuallyEmptyOrUniv_iff.1
    (aeconst_of_forall_preimage_vadd_ae_eq (Fin d → ℤ) (μ := μ) (hv hU).nullMeasurableSet
      fun z => ((hall z).mono fun ω hω => by simp only [mem_preimage, hω]).set_eq)

-- Constants and coboundaries of bounded functions span a dense subspace of `L²`.
private theorem exists_hasBoxLimit_close {W : ℕ → (Fin d → ℤ) → ℝ} {C c : ℝ}
    (hW : IsSlowWeight W C c) (x : Lp ℝ 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, HasBoxLimit μ W c g ∧ MemLp g 2 μ ∧ eLpNorm (fun ω => x ω - g ω) 2 μ <
      ENNReal.ofReal ε := by
  let U : Fin d → Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := fun i =>
    Lp.compMeasurePreservingₗᵢ ℝ ((Pi.single i 1 : Fin d → ℤ) +ᵥ ·)
      (measurePreserving_vadd (Pi.single i 1 : Fin d → ℤ) μ)
  have hU : ∀ i (y : Lp ℝ 2 μ), U i y =ᵐ[μ] fun ω => y ((Pi.single i 1 : Fin d → ℤ) +ᵥ ω) :=
    fun i y => Lp.coeFn_compMeasurePreserving y (measurePreserving_vadd _ μ)
  -- the subspace of functions with a good representative
  let V : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {y | ∃ g, HasBoxLimit μ W c g ∧ y =ᵐ[μ] g}
      zero_mem' := ⟨fun _ => 0, hasBoxLimit_const hW 0, Lp.coeFn_zero ℝ 2 μ⟩
      add_mem' := by
        rintro y y' ⟨g, hg, hy⟩ ⟨g', hg', hy'⟩
        refine ⟨_, hg.lin hg' 1 1, ?_⟩
        filter_upwards [Lp.coeFn_add y y', hy, hy'] with ω h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3]
        ring
      smul_mem' := by
        rintro r y ⟨g, hg, hy⟩
        refine ⟨_, hg.lin hg r 0, ?_⟩
        filter_upwards [Lp.coeFn_smul r y, hy] with ω h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]
        ring }
  have hVo : Vᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    -- orthogonality to coboundaries of all square integrable functions
    have h1 : ∀ i (y : Lp ℝ 2 μ), inner ℝ (y - U i y) v = 0 := by
      intro i
      have hcl : IsClosed {y : Lp ℝ 2 μ | inner ℝ (y - U i y) v = 0} :=
        isClosed_eq ((continuous_id.sub (U i).continuous).inner continuous_const) continuous_const
      refine fun y => (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ) (p := 2) (by simp)).induction_on
        y hcl fun s => ?_
      refine hv _ ⟨_, hasBoxLimit_coboundary hW (h := Lp.simpleFunc.toSimpleFunc s)
        (Lp.simpleFunc.toSimpleFunc s).measurable
        (M := (Lp.simpleFunc.toSimpleFunc s).exists_forall_norm_le.choose)
        (Lp.simpleFunc.toSimpleFunc s).exists_forall_norm_le.choose_spec i, ?_⟩
      have h2 := Lp.simpleFunc.toSimpleFunc_eq_toFun s
      have h3 := (measurePreserving_vadd (Pi.single i 1 : Fin d → ℤ)
        μ).quasiMeasurePreserving.ae_eq_comp h2
      filter_upwards [Lp.coeFn_sub (s : Lp ℝ 2 μ) (U i s), hU i s, h2, h3] with ω e1 e2 e3 e4
      simp only [Function.comp_apply] at e4
      rw [e1, Pi.sub_apply, e2, e3, e4]
    -- invariance
    have h2 : ∀ i, U i v = v := by
      intro i
      have h3 := h1 i v
      rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq] at h3
      have h4 := norm_sub_sq_real (U i v) v
      rw [← h3, (U i).norm_map] at h4
      have h5 : ‖U i v - v‖ ^ 2 = 0 := by rw [h4]; ring
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5))
    have hvm : Measurable v := (Lp.stronglyMeasurable v).measurable
    obtain ⟨c₀, hc₀⟩ := ae_eq_const_of_forall_single hvm fun i => by
      have h3 := hU i v
      rw [h2 i] at h3
      exact h3.symm
    -- orthogonality to constants
    have h6 : inner ℝ ((memLp_const (1 : ℝ)).toLp (fun _ : Ω => (1 : ℝ)) : Lp ℝ 2 μ) v = 0 :=
      hv _ ⟨fun _ => 1, hasBoxLimit_const hW 1, MemLp.coeFn_toLp _⟩
    rw [L2.inner_def] at h6
    have h7 : ∫ ω, inner ℝ (((memLp_const (1 : ℝ)).toLp (fun _ : Ω => (1 : ℝ)) : Lp ℝ 2 μ) ω)
        (v ω) ∂μ = c₀ := by
      have h8 : (fun ω => inner ℝ (((memLp_const (1 : ℝ)).toLp (fun _ : Ω => (1 : ℝ)) :
          Lp ℝ 2 μ) ω) (v ω)) =ᵐ[μ] fun _ => c₀ := by
        filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := μ) (p := 2) (1 : ℝ)), hc₀]
          with ω h9 h10
        rw [h9, h10]
        simp
      rw [integral_congr_ae h8]
      simp
    rw [h7] at h6
    rw [h6] at hc₀
    exact (Lp.eq_zero_iff_ae_eq_zero).2 hc₀
  have hVd : V.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.2 hVo
  have hx : x ∈ closure (V : Set (Lp ℝ 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe, hVd]
    trivial
  obtain ⟨y, ⟨g, hg, hyg⟩, hxy⟩ := Metric.mem_closure_iff.1 hx ε hε
  have hgL : MemLp g 2 μ := (memLp_congr_ae hyg).1 (Lp.memLp y)
  refine ⟨g, hg, hgL, ?_⟩
  have h1 : (fun ω => x ω - g ω) =ᵐ[μ] ⇑(x - y) := by
    filter_upwards [Lp.coeFn_sub x y, hyg] with ω h2 h3
    rw [h2, Pi.sub_apply, h3]
  rw [eLpNorm_congr_ae h1]
  rw [dist_eq_norm, Lp.norm_def] at hxy
  rwa [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (x - y)), ENNReal.ofReal_lt_ofReal_iff hε]

end Density

/-- **Pointwise convergence of weighted box averages.** Consider an ergodic measure-preserving
action of `ℤ ^ d` on a probability space, and weights `W N x` with `|W N x| ≤ C` and, for `N ≥ 1`
and each unit vector `e_i`, `|W N (x + e_i) - W N x| ≤ C / N`, whose averages over the boxes
`[0, N) ^ d` converge to `c`. For every measurable integrable real function `f`, the weighted
averages `N ^ (-d) ∑ W N x * f (x +ᵥ ω)` over `x ∈ [0, N) ^ d` converge to `c * ∫ f ∂μ` for almost
every `ω`. -/
theorem ae_tendsto_boxAvg [IsProbabilityMeasure μ] [ErgodicVAdd (Fin d → ℤ) Ω μ]
    {W : ℕ → (Fin d → ℤ) → ℝ} {C c : ℝ} (hW : IsSlowWeight W C c) {f : Ω → ℝ} (hf : Measurable f)
    (hfi : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => boxAvg W f N ω) atTop (𝓝 (c * ∫ ω, f ω ∂μ)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hW.bound 0 0)
  -- approximation in mean by good functions
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ g, HasBoxLimit μ W c g ∧ ∫ ω, |f ω - g ω| ∂μ ≤ ε := by
    intro ε hε
    obtain ⟨s, hs, hsL⟩ := (memLp_one_iff_integrable.2 hfi).exists_simpleFunc_eLpNorm_sub_lt
      (by simp) (ε := ENNReal.ofReal (ε / 2)) (by simpa using hε)
    obtain ⟨M, hM⟩ := s.exists_forall_norm_le
    have hs2 : MemLp s 2 μ := MemLp.of_bound s.measurable.aestronglyMeasurable M
      (Eventually.of_forall hM)
    obtain ⟨g, hg, hgL, hgs⟩ := exists_hasBoxLimit_close hW (hs2.toLp s) (half_pos hε)
    refine ⟨g, hg, ?_⟩
    have h1 : eLpNorm (fun ω => s ω - g ω) 1 μ < ENNReal.ofReal (ε / 2) := by
      refine lt_of_le_of_lt (eLpNorm_le_eLpNorm_of_exponent_le (q := 2) (by norm_num)) ?_
      refine lt_of_le_of_lt (le_of_eq (eLpNorm_congr_ae ?_)) hgs
      filter_upwards [hs2.coeFn_toLp] with ω h2
      rw [h2]
    have h2 : eLpNorm (fun ω => f ω - g ω) 1 μ ≤ ENNReal.ofReal ε := by
      have e : (fun ω => f ω - g ω) = (f - ⇑s) + fun ω => s ω - g ω := by
        funext ω; simp
      rw [e]
      refine (eLpNorm_add_le le_rfl).trans ?_
      refine (add_le_add hs.le h1.le).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have h4 : AEStronglyMeasurable (fun ω => f ω - g ω) μ := (hf.sub hg.1).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm h4] at h2
    have h3 := ofReal_integral_norm_eq_lintegral_eNorm (hfi.sub hg.2.1)
    simp only [Pi.sub_apply] at h3
    rw [← h3] at h2
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 h2
  -- eventual closeness at a fixed scale
  have hscale : ∀ η : ℝ, 0 < η → ∀ᵐ ω ∂μ, ∀ᶠ N in atTop,
      |boxAvg W f N ω - c * ∫ ω, f ω ∂μ| ≤ η := by
    intro η hη
    rw [ae_iff]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε' hε' _ => ?_) zero_le
    rw [zero_add]
    have hε'' : (0 : ℝ) < ε' := hε'
    set l : ℝ := η / (4 * (C + 1))
    have hl : 0 < l := by positivity
    set ε : ℝ := min (η / (4 * (|c| + 1))) (ε' * l / 3 ^ d)
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    obtain ⟨g, hg, hfg⟩ := happrox ε hε
    set h : Ω → ℝ := fun ω => |f ω - g ω|
    have hhm : Measurable h := (hf.sub hg.1).abs
    have hh0 : ∀ ω, 0 ≤ h ω := fun ω => abs_nonneg _
    have hhi : Integrable h μ := (hfi.sub hg.2.1).abs
    -- the exceptional set of the maximal function
    set U : Set Ω := ⋃ n, boxMax d h n l
    have hU : μ U ≤ ε' := by
      have hmono : Monotone fun n => boxMax d h n l := fun n n' hnn ω ⟨N, h1, h2, h3⟩ =>
        ⟨N, h1, h2.trans hnn, h3⟩
      rw [hmono.measure_iUnion]
      refine iSup_le fun n => ?_
      have h1 := mul_measureReal_boxMax_le (d := d) hhm hh0 hhi n hl.le
      have h2 : μ.real (boxMax d h n l) ≤ ε' := by
        have h3 : 3 ^ d * ∫ ω, h ω ∂μ ≤ ε' * l := by
          have h4 : ∫ ω, h ω ∂μ ≤ ε' * l / 3 ^ d := hfg.trans (min_le_right _ _)
          rwa [le_div_iff₀ (by positivity), mul_comm] at h4
        have h5 : l * μ.real (boxMax d h n l) ≤ l * ε' := by linarith
        exact le_of_mul_le_mul_left h5 hl
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (boxMax d h n l)),
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal h2
    refine le_trans (measure_mono_ae ?_) hU
    filter_upwards [hg.2.2] with ω hω hbad
    by_contra hωU
    refine hbad ?_
    have hmax : ∀ N : ℕ, 1 ≤ N → ∑ x ∈ box (0 : Fin d → ℤ) N, h (x +ᵥ ω) ≤ l * (N : ℝ) ^ d := by
      intro N hN
      by_contra hcon
      exact hωU (mem_iUnion.2 ⟨N, N, hN, le_rfl, not_le.1 hcon⟩)
    have h1 := (Metric.tendsto_atTop.1 hω) (η / 4) (by positivity)
    obtain ⟨n₀, hn₀⟩ := h1
    filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1] with N hN1 hN2
    have hNd : (0 : ℝ) < (N : ℝ) ^ d := by
      have : (0 : ℝ) < N := Nat.cast_pos.2 hN2
      positivity
    have h2 := (hn₀ N hN1).le
    rw [Real.dist_eq] at h2
    have h3 : |boxAvg W f N ω - boxAvg W g N ω| ≤ η / 4 := by
      have e : boxAvg W f N ω - boxAvg W g N ω =
          (∑ x ∈ box 0 N, W N x * (f (x +ᵥ ω) - g (x +ᵥ ω))) / (N : ℝ) ^ d := by
        simp only [boxAvg, ← sub_div, ← Finset.sum_sub_distrib, mul_sub]
      rw [e, abs_div, abs_of_pos hNd, div_le_iff₀ hNd]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ x ∈ box 0 N, |W N x * (f (x +ᵥ ω) - g (x +ᵥ ω))|
          ≤ ∑ x ∈ box 0 N, C * h (x +ᵥ ω) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hW.bound N x) (abs_nonneg _)
        _ = C * ∑ x ∈ box (0 : Fin d → ℤ) N, h (x +ᵥ ω) := by rw [Finset.mul_sum]
        _ ≤ C * (l * (N : ℝ) ^ d) := mul_le_mul_of_nonneg_left (hmax N hN2) hC
        _ ≤ η / 4 * (N : ℝ) ^ d := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ hNd.le
            have e2 : C * l = η / 4 * (C / (C + 1)) := by simp only [l]; field_simp
            rw [e2]
            exact mul_le_of_le_one_right (by positivity)
              ((div_le_one (by positivity)).2 (by linarith))
    have h4 : |c * ∫ ω, g ω ∂μ - c * ∫ ω, f ω ∂μ| ≤ η / 4 := by
      rw [← mul_sub, ← integral_sub hg.2.1 hfi, abs_mul]
      have h5 : |∫ ω, (g ω - f ω) ∂μ| ≤ η / (4 * (|c| + 1)) := by
        refine abs_integral_le_integral_abs.trans (le_trans (le_of_eq ?_)
          (hfg.trans (min_le_left _ _)))
        exact integral_congr_ae (Eventually.of_forall fun ω => abs_sub_comm _ _)
      refine (mul_le_mul_of_nonneg_left h5 (abs_nonneg c)).trans ?_
      have e2 : |c| * (η / (4 * (|c| + 1))) = η / 4 * (|c| / (|c| + 1)) := by field_simp
      rw [e2]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have h6 := abs_sub_le (boxAvg W f N ω) (boxAvg W g N ω) (c * ∫ ω, f ω ∂μ)
    have h7 := abs_sub_le (boxAvg W g N ω) (c * ∫ ω, g ω ∂μ) (c * ∫ ω, f ω ∂μ)
    linarith
  have hall := ae_all_iff.2 fun m : ℕ => hscale (1 / ((m : ℝ) + 1)) (by positivity)
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨n₀, hn₀⟩ := (hω m).exists_forall_of_atTop
  exact ⟨n₀, fun N hN => by rw [Real.dist_eq]; exact (hn₀ N hN.le).trans_lt hm⟩

end MathlibExt.Dynamics.Ergodic.LatticeBoxAverage
