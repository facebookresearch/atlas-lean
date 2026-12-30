/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak.Exploration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superharmonic functions of the epidemic with its matching revealed

`growthPot` is the potential of the early phase. It is modelled on an auxiliary branching process of
transmission attempts (`transSlope`), but the proofs use only its formula: it is superharmonic for
`revealGen` under the conditions of `revealGen_growthPot_le`. `devPot` is a potential for the upward
deviations of a functional that decreases on average at a given relative rate per pairing of an
infective half-edge; it is superharmonic for `revealGen` under the conditions of
`revealGen_devPot_le`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak

open Finset
open scoped Topology

/-! ### The transmission attempts of an infective vertex -/

/-- For `β > 0` and `ρ ≥ 0`, a recursion on `f` for `(1 - E z ^ K) / (1 - z)` if `z ≠ 1`, extended
continuously to `z = 1` by `E K = f β / (ρ + β)` (`transSlope_one`). Here `K` is the number of
transmission attempts of an individual with `f` free half-edges in an auxiliary branching process:
it recovers at rate `ρ` and, until then, attempts one transmission along each free half-edge at rate
`β`, all independently. These are not the infections in the graph, where an attempt infects nobody
if it reaches a vertex that is not susceptible. The proofs use only the recursion, not this
meaning. -/
noncomputable def transSlope (β ρ z : ℝ) : ℕ → ℝ
  | 0 => 0
  | f + 1 => (f + 1) * β * (1 + z * transSlope β ρ z f) / (ρ + (f + 1) * β)

/-- The value `1 - (1 - z) * transSlope β ρ z f`. For `β > 0` and `ρ ≥ 0` this is the generating
function `E z ^ K` of the number `K` of transmission attempts of an individual with `f` free
half-edges in the auxiliary branching process of `transSlope`. The proofs use only the recursion,
not this meaning. -/
noncomputable def transGen (β ρ z : ℝ) (f : ℕ) : ℝ := 1 - (1 - z) * transSlope β ρ z f

/-- Without free half-edges, `transGen` is `1`. -/
@[simp] theorem transGen_zero (β ρ z : ℝ) : transGen β ρ z 0 = 1 := by
  simp [transGen, transSlope]

section TransGen

variable {β ρ z : ℝ}

private theorem transGen_rec (hβ : 0 < β) (hρ : 0 ≤ ρ) (f : ℕ) :
    (ρ + (f + 1) * β) * transGen β ρ z (f + 1) = ρ + (f + 1) * β * (z * transGen β ρ z f) := by
  have h : (0 : ℝ) < ρ + (f + 1) * β := by positivity
  simp only [transGen, transSlope]
  field_simp
  ring

/-- For `β > 0`, `ρ ≥ 0` and `z > 0`, `transGen` is positive. -/
theorem transGen_pos (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z) (f : ℕ) : 0 < transGen β ρ z f := by
  induction f with
  | zero => simp
  | succ f ih =>
    have h : (0 : ℝ) < ρ + (f + 1) * β := by positivity
    have h1 := transGen_rec (z := z) hβ hρ f
    have h2 : 0 < ρ + (f + 1) * β * (z * transGen β ρ z f) := by positivity
    rw [← h1] at h2
    exact (mul_pos_iff_of_pos_left h).1 h2

private theorem transGen_succ_le (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z) (hz1 : z ≤ 1) (f : ℕ) :
    transGen β ρ z (f + 1) ≤ transGen β ρ z f := by
  have key : ∀ f : ℕ, ρ ≤ transGen β ρ z f * (ρ + f * β * (1 - z)) →
      transGen β ρ z (f + 1) ≤ transGen β ρ z f := by
    intro f hf
    have h : (0 : ℝ) < ρ + (f + 1) * β := by positivity
    refine le_of_mul_le_mul_left ?_ h
    rw [transGen_rec hβ hρ]
    have h1 := transGen_pos hβ hρ hz f
    have h2 : 0 ≤ transGen β ρ z f * (β * (1 - z)) :=
      mul_nonneg h1.le (mul_nonneg hβ.le (by linarith))
    nlinarith
  refine key f ?_
  induction f with
  | zero => simp
  | succ f ih =>
    have h1 := transGen_rec (z := z) hβ hρ f
    have h2 := key f ih
    have h3 : (0 : ℝ) ≤ (f + 1) * β * z := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    push_cast
    nlinarith

/-- For `β > 0`, `ρ ≥ 0` and `0 < z ≤ 1`, `transGen` is nonincreasing in the number of free
half-edges. -/
theorem transGen_antitone (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z) (hz1 : z ≤ 1) :
    Antitone (transGen β ρ z) := antitone_nat_of_succ_le (transGen_succ_le hβ hρ hz hz1)

/-- For `β > 0`, `ρ ≥ 0` and `0 < z ≤ 1`, `transGen` is at most `1`. -/
theorem transGen_le_one (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z) (hz1 : z ≤ 1) (f : ℕ) :
    transGen β ρ z f ≤ 1 := by
  simpa using transGen_antitone hβ hρ hz hz1 (Nat.zero_le f)

private theorem transGen_le_mul_succ (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z) (f : ℕ) :
    transGen β ρ z f ≤ (ρ + β) / (β * z) * transGen β ρ z (f + 1) := by
  have h1 := transGen_rec (z := z) hβ hρ f
  have h2 := transGen_pos hβ hρ hz f
  have h3 := transGen_pos hβ hρ hz (f + 1)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h4 : (0 : ℝ) < f + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ h4
  have h5 : (0 : ℝ) ≤ f * ρ * transGen β ρ z (f + 1) := by positivity
  nlinarith

/-- For `β > 0`, `ρ ≥ 0` and `z < 1`, `transGen` at one free half-edge is less than `1`. -/
theorem transGen_one_lt_one (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz1 : z < 1) :
    transGen β ρ z 1 < 1 := by
  have h1 := transGen_rec (z := z) hβ hρ 0
  simp only [Nat.cast_zero, zero_add, one_mul, transGen_zero, mul_one] at h1
  have h2 : 0 < ρ + β := by positivity
  by_contra h3
  push Not at h3
  nlinarith

/-- For `β > 0`, `ρ ≥ 0` and `0 < z < 1`, `transGen` tends to `0` as the number of free half-edges
tends to infinity. -/
theorem tendsto_transGen_atTop (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z) (hz1 : z < 1) :
    Filter.Tendsto (transGen β ρ z) Filter.atTop (𝓝 0) := by
  have hb : BddBelow (Set.range (transGen β ρ z)) :=
    ⟨0, by rintro _ ⟨f, rfl⟩; exact (transGen_pos hβ hρ hz f).le⟩
  have h1 := tendsto_atTop_ciInf (transGen_antitone hβ hρ hz hz1.le) hb
  set L := ⨅ f, transGen β ρ z f with hL
  have h0 : 0 ≤ L := le_ciInf fun f => (transGen_pos hβ hρ hz f).le
  suffices h : L = 0 by rwa [h] at h1
  have h2 : Filter.Tendsto (fun f : ℕ => transGen β ρ z (f + 1)) Filter.atTop (𝓝 L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 h1
  have h3 : ∀ f : ℕ, transGen β ρ z (f + 1) ≤ ρ / β * (1 / ((f : ℝ) + 1)) +
      z * transGen β ρ z f := by
    intro f
    have h4 := transGen_rec (z := z) hβ hρ f
    have h5 := transGen_pos hβ hρ hz (f + 1)
    have h6 : (0 : ℝ) < (f + 1) * β := by positivity
    refine le_of_mul_le_mul_left ?_ h6
    have h7 : (f + 1) * β * (ρ / β * (1 / ((f : ℝ) + 1)) + z * transGen β ρ z f) =
        ρ + (f + 1) * β * (z * transGen β ρ z f) := by
      field_simp
    rw [h7, ← h4]
    nlinarith
  have h8 : Filter.Tendsto (fun f : ℕ => ρ / β * (1 / ((f : ℝ) + 1)) + z * transGen β ρ z f)
      Filter.atTop (𝓝 (ρ / β * 0 + z * L)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).add (h1.const_mul _)
  have h9 := le_of_tendsto_of_tendsto' h2 h8 h3
  nlinarith

end TransGen

/-- For `β > 0` and `ρ ≥ 0`, `transSlope` at `z = 1` is `f β / (ρ + β)`. -/
theorem transSlope_one {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 ≤ ρ) (f : ℕ) :
    transSlope β ρ 1 f = f * β / (ρ + β) := by
  induction f with
  | zero => simp [transSlope]
  | succ f ih =>
    have h : (0 : ℝ) < ρ + (f + 1) * β := by positivity
    have h' : (0 : ℝ) < ρ + β := by positivity
    rw [transSlope, ih]
    push_cast
    field_simp
    ring

/-- `transSlope` is continuous in `z`. -/
theorem continuous_transSlope (β ρ : ℝ) (f : ℕ) : Continuous fun z => transSlope β ρ z f := by
  induction f with
  | zero => exact continuous_const
  | succ f ih =>
    simp only [transSlope]
    fun_prop

/-! ### The potential of the early phase -/

section Growth

variable {H V : Type*} [Fintype H] [DecidableEq H] [Fintype V] [DecidableEq V] (v : H → V)

/-- The number of half-edges of `F` at the vertex `i`, where `v` sends each half-edge to its
vertex. -/
def freeDeg (F : Finset H) (i : V) : ℕ := #(F.filter fun h => v h = i)

/-- The potential of the early phase: the product, over the infective vertices, of `transGen` at the
number of free half-edges of the vertex. For `β > 0`, `ρ ≥ 0` and `0 ≤ z ≤ 1` this is the
probability that all lines of descent die out in an auxiliary branching process, where the infective
vertices make their transmission attempts (`transSlope`) independently, and each attempt starts a
line that dies out with probability `z`, independently of all other lines. In the graph the lines
are not independent, and an attempt need not infect anybody. The proofs use only the formula, not
this meaning. -/
noncomputable def growthPot (β ρ z : ℝ) (x : V → Fin 3) (F : Finset H) : ℝ :=
  ∏ i, if x i = 1 then transGen β ρ z (freeDeg v F i) else 1

omit [Fintype H] [Fintype V] in
/-- Removing two different elements `a` and `b` from `F` lowers the number of half-edges of `F` at a
vertex `i` by one for each of them that is at `i`. -/
theorem freeDeg_sdiff_pair {F : Finset H} {a b : H} (ha : a ∈ F) (hb : b ∈ F) (hab : b ≠ a)
    (i : V) : freeDeg v (F \ {a, b}) i + (if v a = i then 1 else 0) +
      (if v b = i then 1 else 0) = freeDeg v F i := by
  have h1 : F.filter (fun h => v h = i) = (F \ {a, b}).filter (fun h => v h = i) ∪
      ((({a} : Finset H).filter fun h => v h = i) ∪
        (({b} : Finset H).filter fun h => v h = i)) := by
    ext h
    simp only [mem_filter, mem_union, mem_sdiff, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : h = a
      · exact Or.inr (Or.inl ⟨h3, h2⟩)
      · by_cases h4 : h = b
        · exact Or.inr (Or.inr ⟨h4, h2⟩)
        · exact Or.inl ⟨⟨h1, h3, h4⟩, h2⟩
    · rintro (⟨⟨h1, -⟩, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨ha, h2⟩
      · exact ⟨hb, h2⟩
  unfold freeDeg
  rw [h1, card_union_of_disjoint, card_union_of_disjoint, add_assoc]
  · congr 1
    congr 1 <;> · rw [filter_singleton]; split_ifs <;> simp
  · rw [disjoint_left]
    simp only [mem_filter, mem_singleton]
    rintro h ⟨rfl, _⟩ ⟨h2, _⟩
    exact hab h2.symm
  · rw [disjoint_left]
    simp only [mem_filter, mem_union, mem_singleton, mem_sdiff, mem_insert, not_or]
    rintro h ⟨⟨_, h2, h3⟩, _⟩
    exact ⟨fun h4 => h2 h4.1, fun h4 => h3 h4.1⟩

variable {v} {β ρ z : ℝ}

omit [Fintype H] [DecidableEq H] in
/-- For `β > 0`, `ρ ≥ 0` and `z > 0`, `growthPot` is positive. -/
theorem growthPot_pos (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z) (x : V → Fin 3) (F : Finset H) :
    0 < growthPot v β ρ z x F := by
  refine prod_pos fun i _ => ?_
  split_ifs
  · exact transGen_pos hβ hρ hz _
  · exact one_pos

/-- For `β > 0`, `ρ ≥ 0` and `z > 0`, an upper bound for the factor that the vertex of the free
half-edge `h'` brings to `growthPot` when another free half-edge, at an infective vertex, is paired
with `h'`: `transGen` at one free half-edge less if the vertex of `h'` is susceptible,
`(ρ + β) / (β z)` if it is infective, and `1` if it has recovered. -/
noncomputable def growthFactor (v : H → V) (β ρ z : ℝ) (x : V → Fin 3) (F : Finset H)
    (h' : H) : ℝ :=
  if x (v h') = 0 then transGen β ρ z (freeDeg v F (v h') - 1)
  else if x (v h') = 1 then (ρ + β) / (β * z) else 1

omit [Fintype H] in
private theorem growthPot_hit_le (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z) {x : V → Fin 3}
    {F : Finset H} {a h' : H} (ha : a ∈ F) (hxa : x (v a) = 1) (hh' : h' ∈ F) (hne : h' ≠ a) :
    growthPot v β ρ z (hit v x h') (F \ {a, h'}) ≤
      growthPot v β ρ z x F *
        (transGen β ρ z (freeDeg v F (v a) - 1) / transGen β ρ z (freeDeg v F (v a))) *
        growthFactor v β ρ z x F h' := by
  have h1 : growthPot v β ρ z x F *
        (transGen β ρ z (freeDeg v F (v a) - 1) / transGen β ρ z (freeDeg v F (v a))) *
        growthFactor v β ρ z x F h' =
      ∏ i, (if x i = 1 then transGen β ρ z (freeDeg v F i) else 1) *
        (if i = v a then transGen β ρ z (freeDeg v F i - 1) / transGen β ρ z (freeDeg v F i)
          else 1) * (if i = v h' then growthFactor v β ρ z x F h' else 1) := by
    rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq', prod_ite_eq', growthPot]
    simp
  rw [h1, growthPot]
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · split_ifs
    · exact (transGen_pos hβ hρ hz _).le
    · exact zero_le_one
  · have hfree := freeDeg_sdiff_pair v ha hh' hne i
    have hpos := transGen_pos (z := z) hβ hρ hz
    by_cases hia : i = v a
    · subst hia
      have h2 : hit v x h' (v a) = 1 := by
        unfold hit
        split_ifs with h3
        · have : v a ≠ v h' := fun e => by rw [e, h3] at hxa; exact absurd hxa (by decide)
          rw [Function.update_of_ne this, hxa]
        · exact hxa
      rw [ite_eq_left h2, ite_eq_left hxa, ite_eq_left rfl, mul_div_cancel₀ _ (hpos _).ne']
      by_cases h3 : v a = v h'
      · rw [ite_eq_left h3, growthFactor, ← h3, hxa]
        simp only [one_ne_zero, ite_false, ite_true]
        rw [ite_eq_left rfl, ite_eq_left h3.symm] at hfree
        have h4 := transGen_le_mul_succ (z := z) hβ hρ hz (freeDeg v (F \ {a, h'}) (v a))
        rw [show freeDeg v F (v a) - 1 = freeDeg v (F \ {a, h'}) (v a) + 1 by omega, mul_comm]
        exact h4
      · rw [ite_eq_right h3, mul_one]
        rw [ite_eq_left rfl, ite_eq_right (Ne.symm h3)] at hfree
        rw [show freeDeg v F (v a) - 1 = freeDeg v (F \ {a, h'}) (v a) by omega]
    · rw [ite_eq_right hia, mul_one]
      rw [ite_eq_right (Ne.symm hia)] at hfree
      by_cases h3 : i = v h'
      · subst h3
        rw [ite_eq_left rfl]
        rw [ite_eq_left rfl] at hfree
        unfold growthFactor
        by_cases h4 : x (v h') = 0
        · have h5 : hit v x h' (v h') = 1 := by simp [hit, h4]
          rw [ite_eq_left h5, ite_eq_left h4, h4]
          simp only [zero_ne_one, ite_false, one_mul]
          rw [show freeDeg v F (v h') - 1 = freeDeg v (F \ {a, h'}) (v h') by omega]
        · have h5 : hit v x h' (v h') = x (v h') := by simp [hit, h4]
          rw [h5, ite_eq_right h4]
          by_cases h6 : x (v h') = 1
          · rw [ite_eq_left h6, ite_eq_left h6, ite_eq_left h6]
            have h7 := transGen_le_mul_succ (z := z) hβ hρ hz (freeDeg v (F \ {a, h'}) (v h'))
            rw [show freeDeg v F (v h') = freeDeg v (F \ {a, h'}) (v h') + 1 by omega, mul_comm]
            exact h7
          · rw [ite_eq_right h6, ite_eq_right h6, ite_eq_right h6, mul_one]
      · have h5 : hit v x h' i = x i := by
          unfold hit
          split_ifs
          · rw [Function.update_of_ne h3]
          · rfl
        rw [ite_eq_right h3, mul_one, h5]
        rw [ite_eq_right (Ne.symm h3)] at hfree
        rw [show freeDeg v F i = freeDeg v (F \ {a, h'}) i by omega]

omit [Fintype H] in
/-- `growthPot` is superharmonic for the epidemic with its matching revealed, that is,
`revealGen v β ρ (growthPot v β ρ z) x F ≤ 0`, if `β > 0`, `ρ ≥ 0`, `z > 0`, more than one half-edge
is free and, for every free half-edge `a` of an infective vertex, the mean of `growthFactor` over
the other free half-edges is at most `z`. -/
theorem revealGen_growthPot_le (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z) {x : V → Fin 3}
    {F : Finset H} (hF : 1 < #F)
    (hdrift : ∀ a ∈ F, x (v a) = 1 →
      ∑ h' ∈ F.erase a, growthFactor v β ρ z x F h' ≤ z * ((#F : ℝ) - 1)) :
    revealGen v β ρ (growthPot v β ρ z) x F ≤ 0 := by
  have hpos := transGen_pos (z := z) hβ hρ hz
  have hF1 : (0 : ℝ) < (#F : ℝ) - 1 := by
    have : (1 : ℝ) < #F := by exact_mod_cast hF
    linarith
  set P := growthPot v β ρ z x F with hP
  have hP0 : 0 < P := growthPot_pos hβ hρ hz x F
  have hrec : ∀ i, x i = 1 → growthPot v β ρ z (Function.update x i 2) F =
      P / transGen β ρ z (freeDeg v F i) := by
    intro i hi
    rw [eq_div_iff (hpos _).ne', hP, growthPot, growthPot, ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase univ (fun j => if x j = 1 then _ else (1 : ℝ)) (mem_univ i)]
    simp only [Function.update_self, hi, ite_true]
    rw [ite_eq_right (by decide), one_mul, mul_comm]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  set Q : V → ℝ := fun i =>
    P * (transGen β ρ z (freeDeg v F i - 1) / transGen β ρ z (freeDeg v F i)) * z with hQ
  have hhit : ∀ a ∈ F, x (v a) = 1 →
      (∑ h' ∈ F.erase a, growthPot v β ρ z (hit v x h') (F \ {a, h'})) / ((#F : ℝ) - 1) ≤
        Q (v a) := by
    intro a ha hxa
    rw [div_le_iff₀ hF1]
    calc ∑ h' ∈ F.erase a, growthPot v β ρ z (hit v x h') (F \ {a, h'})
        ≤ ∑ h' ∈ F.erase a, P *
            (transGen β ρ z (freeDeg v F (v a) - 1) / transGen β ρ z (freeDeg v F (v a))) *
              growthFactor v β ρ z x F h' :=
          sum_le_sum fun h' hh' =>
            growthPot_hit_le hβ hρ hz ha hxa (mem_of_mem_erase hh') (ne_of_mem_erase hh')
      _ ≤ P * (transGen β ρ z (freeDeg v F (v a) - 1) / transGen β ρ z (freeDeg v F (v a))) *
            (z * ((#F : ℝ) - 1)) := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left (hdrift a ha hxa) ?_
          exact mul_nonneg hP0.le (div_nonneg (hpos _).le (hpos _).le)
      _ = Q (v a) * ((#F : ℝ) - 1) := by rw [hQ]; ring
  have hsum : ∑ a ∈ F with x (v a) = 1, (Q (v a) - P) =
      ∑ i with x i = 1, (freeDeg v F i : ℝ) * (Q i - P) := by
    rw [← sum_fiberwise_of_maps_to (t := univ.filter fun i => x i = 1) (g := v)
      (fun a ha => by simpa using (mem_filter.1 ha).2)]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2], sum_const, nsmul_eq_mul]
    congr 2
    rw [filter_filter, freeDeg]
    congr 1
    refine filter_congr fun a _ => ?_
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨(mem_filter.1 hi).2, rfl⟩
  calc revealGen v β ρ (growthPot v β ρ z) x F
      ≤ ρ * ∑ i with x i = 1, (P / transGen β ρ z (freeDeg v F i) - P) +
          β * ∑ a ∈ F with x (v a) = 1, (Q (v a) - P) := by
        rw [revealGen]
        refine add_le_add (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left (sum_le_sum fun a ha => ?_) hβ.le)
        · congr 1
          exact sum_congr rfl fun i hi => by rw [hrec i (mem_filter.1 hi).2]
        · exact sub_le_sub_right (hhit a (mem_filter.1 ha).1 (mem_filter.1 ha).2) _
    _ = ∑ i with x i = 1, (ρ * (P / transGen β ρ z (freeDeg v F i) - P) +
          β * ((freeDeg v F i : ℝ) * (Q i - P))) := by
        rw [hsum, sum_add_distrib, mul_sum, mul_sum]
    _ = 0 := by
        refine sum_eq_zero fun i _ => ?_
        simp only [hQ]
        cases hf : freeDeg v F i with
        | zero => simp
        | succ f =>
          have h1 := transGen_rec (z := z) hβ hρ f
          have h2 := hpos (f + 1)
          simp only [Nat.add_sub_cancel]
          push_cast
          field_simp
          linear_combination -P * h1
    _ ≤ 0 := le_rfl

end Growth

/-! ### Potentials that control deviations -/

section Deviation

variable {H V : Type*} [DecidableEq H] [Fintype V] [DecidableEq V] {v : H → V}
  {β ρ : ℝ} {x : V → Fin 3} {F : Finset H}

/-- If more than one half-edge is free, `revealGen` is a sum over the increments of `u` at the
recoveries and at the pairings. -/
theorem revealGen_eq (hF : 1 < #F) (u : (V → Fin 3) → Finset H → ℝ) :
    revealGen v β ρ u x F = ρ * ∑ i with x i = 1, (u (Function.update x i 2) F - u x F) +
      β * ∑ a ∈ F with x (v a) = 1,
        (∑ h' ∈ F.erase a, (u (hit v x h') (F \ {a, h'}) - u x F)) / ((#F : ℝ) - 1) := by
  have hF1 : (0 : ℝ) < (#F : ℝ) - 1 := by
    have : (1 : ℝ) < #F := by exact_mod_cast hF
    linarith
  rw [revealGen]
  congr 2
  refine sum_congr rfl fun a ha => ?_
  rw [sum_sub_distrib, sum_const, card_erase_of_mem (mem_filter.1 ha).1, nsmul_eq_mul,
    Nat.cast_pred (by omega), sub_div, mul_div_cancel_left₀ _ hF1.ne']

/-- `revealGen` is additive in the function that it is applied to. -/
theorem revealGen_add (u w : (V → Fin 3) → Finset H → ℝ) :
    revealGen v β ρ (fun x F => u x F + w x F) x F =
      revealGen v β ρ u x F + revealGen v β ρ w x F := by
  simp only [revealGen, sum_add_distrib, add_div, add_sub_add_comm]
  ring

/-- `revealGen` commutes with multiplication by a constant. -/
theorem revealGen_const_mul (c : ℝ) (u : (V → Fin 3) → Finset H → ℝ) :
    revealGen v β ρ (fun x F => c * u x F) x F = c * revealGen v β ρ u x F := by
  simp only [revealGen, ← mul_sum, mul_div_assoc, ← mul_sub]
  ring

/-- `revealGen` commutes with finite sums. -/
theorem revealGen_sum {ι : Type*} (s : Finset ι) (u : ι → (V → Fin 3) → Finset H → ℝ) :
    revealGen v β ρ (fun x F => ∑ k ∈ s, u k x F) x F = ∑ k ∈ s, revealGen v β ρ (u k) x F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [revealGen]
  | insert k s hk ih =>
    simp only [sum_insert hk]
    rw [revealGen_add, ih]

/-- Removing two different elements from `F` lowers its cardinality by `2`. -/
theorem card_sdiff_pair {a h' : H} (ha : a ∈ F) (hh' : h' ∈ F) (hne : h' ≠ a) :
    #(F \ {a, h'}) = #F - 2 := by
  rw [card_sdiff_of_subset (insert_subset ha (singleton_subset_iff.2 hh')),
    card_pair hne.symm]

private theorem revealGen_card (hF : 1 < #F) :
    revealGen v β ρ (fun _ F => (#F : ℝ)) x F = -2 * β * #(F.filter fun a => x (v a) = 1) := by
  have hF1 : (0 : ℝ) < (#F : ℝ) - 1 := by
    have : (1 : ℝ) < #F := by exact_mod_cast hF
    linarith
  rw [revealGen_eq hF]
  have h1 : ∀ a ∈ F.filter fun a => x (v a) = 1,
      (∑ h' ∈ F.erase a, ((#(F \ {a, h'}) : ℝ) - #F)) / ((#F : ℝ) - 1) = -2 := by
    intro a ha
    have ha' := (mem_filter.1 ha).1
    rw [sum_congr rfl fun h' hh' => by
      rw [card_sdiff_pair ha' (mem_of_mem_erase hh') (ne_of_mem_erase hh'), Nat.cast_sub hF],
      sum_const, card_erase_of_mem ha', nsmul_eq_mul, Nat.cast_pred (by omega),
      mul_div_cancel_left₀ _ hF1.ne']
    push_cast
    ring
  rw [sum_congr rfl h1]
  simp only [sub_self, sum_const_zero, mul_zero, zero_add, sum_const, nsmul_eq_mul]
  ring

private theorem revealGen_count (hF : 1 < #F) :
    revealGen v β ρ (fun x _ => (#{i | x i ≠ 2} : ℝ)) x F = -ρ * #{i | x i = 1} := by
  rw [revealGen_eq hF]
  have h1 : ∀ i ∈ univ.filter fun i => x i = 1,
      ((#{j | Function.update x i 2 j ≠ 2} : ℝ) - #{j | x j ≠ 2}) = -1 := by
    intro i hi
    have hi' := (mem_filter.1 hi).2
    have h2 : (univ.filter fun j => x j ≠ 2) =
        insert i (univ.filter fun j => Function.update x i 2 j ≠ 2) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hj : j = i
      · subst hj; simp [hi']
      · simp [hj]
    rw [h2, card_insert_of_notMem (by simp)]
    push_cast
    ring
  rw [sum_congr rfl h1]
  simp only [card_hit, sub_self, sum_const_zero, zero_div, mul_zero, add_zero, sum_const,
    nsmul_eq_mul]
  ring

/-- The potential for the upward deviations of `G x F * r #F` above `g₀`: the square of the positive
part of the deviation, plus multiples of the numbers of free half-edges and of vertices that have
not recovered, which compensate the squared increments. -/
noncomputable def devPot (G : (V → Fin 3) → Finset H → ℝ) (r : ℕ → ℝ) (g₀ C₁ C₂ : ℝ)
    (x : V → Fin 3) (F : Finset H) : ℝ :=
  (max (G x F * r #F - g₀) 0) ^ 2 + (C₁ * #F + C₂ * #{i | x i ≠ 2})

private theorem sq_max_add_le (y e : ℝ) :
    (max (y + e) 0) ^ 2 ≤ (max y 0) ^ 2 + 2 * max y 0 * e + e ^ 2 := by
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy]
    rcases le_total (y + e) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg e]
    · rw [max_eq_left h]; nlinarith
  · rw [max_eq_left hy]
    rcases le_total (y + e) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (y + e)]
    · rw [max_eq_left h]; nlinarith

/-- The deviation potential `devPot G r g₀ C₁ C₂` is superharmonic for the epidemic with its
matching revealed, at a state `x` with more than one free half-edge, if `β, ρ, g₀ ≥ 0` and:

* `0 < r #F ≤ r (#F - 2)` and `r (#F - 2) * (1 - k / (#F - 1)) ≤ r #F`;
* each recovery raises `G x F * r #F` by an amount in `[0, D₂]`;
* each pairing of a free half-edge of an infective vertex changes `G x F * r #F` by at most `D₁`;
* `revealGen v β ρ G x F` is at most `-(k β / (#F - 1)) Y * G x F`, where `Y` is the number of free
  half-edges of infective vertices;
* `D₁ ^ 2 ≤ 2 C₁` and `D₂ ^ 2 ≤ C₂`. -/
theorem revealGen_devPot_le (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hF : 1 < #F)
    {G : (V → Fin 3) → Finset H → ℝ} {r : ℕ → ℝ} {g₀ C₁ C₂ D₁ D₂ k : ℝ}
    (hr : 0 < r #F) (hr' : r #F ≤ r (#F - 2))
    (hrk : r (#F - 2) * (1 - k / ((#F : ℝ) - 1)) ≤ r #F) (hg₀ : 0 ≤ g₀)
    (hG₁ : ∀ i, x i = 1 → 0 ≤ G (Function.update x i 2) F - G x F ∧
      (G (Function.update x i 2) F - G x F) * r #F ≤ D₂)
    (hG₂ : ∀ a ∈ F, x (v a) = 1 → ∀ h' ∈ F, h' ≠ a →
      |G (hit v x h') (F \ {a, h'}) * r (#F - 2) - G x F * r #F| ≤ D₁)
    (hG₃ : revealGen v β ρ G x F ≤
      -(k * β / ((#F : ℝ) - 1)) * #(F.filter fun a => x (v a) = 1) * G x F)
    (hC₁ : D₁ ^ 2 ≤ 2 * C₁) (hC₂ : D₂ ^ 2 ≤ C₂) :
    revealGen v β ρ (devPot G r g₀ C₁ C₂) x F ≤ 0 := by
  have hF1 : (0 : ℝ) < (#F : ℝ) - 1 := by
    have : (1 : ℝ) < #F := by exact_mod_cast hF
    linarith
  set W := G x F * r #F with hW
  set m := max (W - g₀) 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  set I : ℝ := ((#{i | x i = 1} : ℕ) : ℝ) with hI
  set Y : ℝ := ((#(F.filter fun a => x (v a) = 1) : ℕ) : ℝ) with hY
  have hI0 : 0 ≤ I := Nat.cast_nonneg _
  have hY0 : 0 ≤ Y := Nat.cast_nonneg _
  set A₁ := ∑ i with x i = 1, (G (Function.update x i 2) F - G x F) with hA₁
  set A₂ := ∑ a ∈ F with x (v a) = 1,
    (∑ h' ∈ F.erase a, (G (hit v x h') (F \ {a, h'}) - G x F)) / ((#F : ℝ) - 1) with hA₂
  set A₃ := ∑ a ∈ F with x (v a) = 1,
    (∑ h' ∈ F.erase a, (G (hit v x h') (F \ {a, h'}) * r (#F - 2) - W)) / ((#F : ℝ) - 1) with hA₃
  have hA₁0 : 0 ≤ A₁ := sum_nonneg fun i hi => (hG₁ i (mem_filter.1 hi).2).1
  have hA₃eq : A₃ = r (#F - 2) * A₂ + Y * (G x F * (r (#F - 2) - r #F)) := by
    rw [hA₃, hA₂, hY, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    have h1 : ∀ h' ∈ F.erase a, G (hit v x h') (F \ {a, h'}) * r (#F - 2) - W =
        r (#F - 2) * (G (hit v x h') (F \ {a, h'}) - G x F) +
          G x F * (r (#F - 2) - r #F) := by intro h' _; rw [hW]; ring
    rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, sum_const,
      card_erase_of_mem (mem_filter.1 ha).1, nsmul_eq_mul, Nat.cast_pred (by omega)]
    field_simp
  have hG₃' : ρ * A₁ + β * A₂ ≤ -(k * β / ((#F : ℝ) - 1)) * Y * G x F := by
    rw [revealGen_eq hF] at hG₃; exact hG₃
  have hneg : m * (ρ * (A₁ * r #F) + β * A₃) ≤ 0 := by
    rcases le_or_gt (W - g₀) 0 with h1 | h1
    · rw [hm, max_eq_right h1, zero_mul]
    · refine mul_nonpos_of_nonneg_of_nonpos hm0 ?_
      have hG0 : 0 < G x F := by
        have h2 : 0 < G x F * r #F := by rw [← hW]; linarith
        exact (mul_pos_iff_of_pos_right hr).1 h2
      have hr2 : 0 ≤ r (#F - 2) := hr.le.trans hr'
      have h2 : ρ * (A₁ * r #F) ≤ ρ * (A₁ * r (#F - 2)) := by gcongr
      have h3 := mul_le_mul_of_nonneg_left hG₃' hr2
      have h4 : β * Y * G x F * (r (#F - 2) * (1 - k / ((#F : ℝ) - 1)) - r #F) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      rw [hA₃eq]
      have h5 : r (#F - 2) * (-(k * β / ((#F : ℝ) - 1)) * Y * G x F) +
          β * (Y * (G x F * (r (#F - 2) - r #F))) =
          β * Y * G x F * (r (#F - 2) * (1 - k / ((#F : ℝ) - 1)) - r #F) := by ring
      nlinarith
  have hsq : revealGen v β ρ (fun x F => (max (G x F * r #F - g₀) 0) ^ 2) x F ≤
      2 * (m * (ρ * (A₁ * r #F) + β * A₃)) + ρ * (I * D₂ ^ 2) + β * (Y * D₁ ^ 2) := by
    rw [revealGen_eq hF]
    have h1 : ∑ i with x i = 1, ((max (G (Function.update x i 2) F * r #F - g₀) 0) ^ 2 -
        (max (G x F * r #F - g₀) 0) ^ 2) ≤ 2 * m * (A₁ * r #F) + I * D₂ ^ 2 := by
      calc _ ≤ ∑ i with x i = 1, (2 * m * ((G (Function.update x i 2) F - G x F) * r #F) +
              D₂ ^ 2) := by
            refine sum_le_sum fun i hi => ?_
            obtain ⟨h2, h3⟩ := hG₁ i (mem_filter.1 hi).2
            have h4 := sq_max_add_le (W - g₀) ((G (Function.update x i 2) F - G x F) * r #F)
            have h5 : G (Function.update x i 2) F * r #F - g₀ =
                W - g₀ + (G (Function.update x i 2) F - G x F) * r #F := by rw [hW]; ring
            have h6 : ((G (Function.update x i 2) F - G x F) * r #F) ^ 2 ≤ D₂ ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg h2 hr.le) h3 2
            rw [h5]
            linarith
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul]
    have h2 : ∑ a ∈ F with x (v a) = 1, (∑ h' ∈ F.erase a,
        ((max (G (hit v x h') (F \ {a, h'}) * r #(F \ {a, h'}) - g₀) 0) ^ 2 -
          (max (G x F * r #F - g₀) 0) ^ 2)) / ((#F : ℝ) - 1) ≤ 2 * m * A₃ + Y * D₁ ^ 2 := by
      rw [hA₃, hY, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_le_sum fun a ha => ?_
      have ha' := mem_filter.1 ha
      rw [div_le_iff₀ hF1, add_mul, mul_assoc, div_mul_cancel₀ _ hF1.ne', mul_sum]
      have h3 : D₁ ^ 2 * ((#F : ℝ) - 1) = ∑ _h' ∈ F.erase a, D₁ ^ 2 := by
        rw [sum_const, card_erase_of_mem ha'.1, nsmul_eq_mul, Nat.cast_pred (by omega)]; ring
      rw [h3, ← sum_add_distrib]
      refine sum_le_sum fun h' hh' => ?_
      rw [card_sdiff_pair ha'.1 (mem_of_mem_erase hh') (ne_of_mem_erase hh')]
      have h4 := hG₂ a ha'.1 ha'.2 h' (mem_of_mem_erase hh') (ne_of_mem_erase hh')
      have h5 := sq_max_add_le (W - g₀) (G (hit v x h') (F \ {a, h'}) * r (#F - 2) - W)
      have h6 : G (hit v x h') (F \ {a, h'}) * r (#F - 2) - g₀ =
          W - g₀ + (G (hit v x h') (F \ {a, h'}) * r (#F - 2) - W) := by ring
      have h7 : (G (hit v x h') (F \ {a, h'}) * r (#F - 2) - W) ^ 2 ≤ D₁ ^ 2 :=
        sq_le_sq' (by linarith [(abs_le.1 h4).1]) (abs_le.1 h4).2
      rw [h6]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hρ
    have h4 := mul_le_mul_of_nonneg_left h2 hβ
    calc _ ≤ ρ * (2 * m * (A₁ * r #F) + I * D₂ ^ 2) + β * (2 * m * A₃ + Y * D₁ ^ 2) :=
          add_le_add h3 h4
      _ = _ := by ring
  have hlin : revealGen v β ρ (fun x F => C₁ * (#F : ℝ) + C₂ * (#{i | x i ≠ 2} : ℝ)) x F =
      -(2 * C₁) * (β * Y) - C₂ * (ρ * I) := by
    rw [revealGen_add, revealGen_const_mul C₁ (fun _ F => (#F : ℝ)),
      revealGen_const_mul C₂ (fun x _ => (#{i | x i ≠ 2} : ℝ)), revealGen_card hF,
      revealGen_count hF]
    ring
  have hdec : revealGen v β ρ (devPot G r g₀ C₁ C₂) x F =
      revealGen v β ρ (fun x F => (max (G x F * r #F - g₀) 0) ^ 2) x F +
        revealGen v β ρ (fun x F => C₁ * (#F : ℝ) + C₂ * (#{i | x i ≠ 2} : ℝ)) x F := by
    rw [← revealGen_add]; rfl
  rw [hdec, hlin]
  have h1 : β * Y * D₁ ^ 2 ≤ β * Y * (2 * C₁) :=
    mul_le_mul_of_nonneg_left hC₁ (mul_nonneg hβ hY0)
  have h2 : ρ * I * D₂ ^ 2 ≤ ρ * I * C₂ := mul_le_mul_of_nonneg_left hC₂ (mul_nonneg hρ hI0)
  nlinarith

end Deviation

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak
