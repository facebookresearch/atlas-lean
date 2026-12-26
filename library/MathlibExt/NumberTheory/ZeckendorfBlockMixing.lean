/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationCountLe
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCylinder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.SplitBy
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.List.Flatten

/-!
# Mixing for Zeckendorf block variations

An admissible string with no double zero has to alternate. Outside two such exceptional
sets, the early variations are determined by a short prefix, while the late variations
are unchanged by one odometer step except near the tops of much taller towers.
To compare these events we bound the discrepancy of a nearly invariant set on
each tower level. The discrepancy on the bases satisfies an approximate Fibonacci
recursion, and moving up a tower costs at most the total one-step error.

For a gap of `k ≥ 24` blocks, take `h = ⌊k/2⌋`. The largest index increases by at least
two per block. This leaves space for three windows: one to stop the early shifts,
one to stop a single odometer step and one to protect its low digits from late shifts.
The two discarded sets cost at most `2 φ⁻ʰ` each, and the tower estimate costs at most
`14 φ⁻ʰ`. For shorter gaps the stated bound exceeds one.
-/

namespace MetaMathlibExt

open MeasureTheory

@[expose] public section

/-- **Blocks of a Zeckendorf representation.** Let $r \in \mathbb{N}$ have Zeckendorf
representation $r = F_{i_1} + \dots + F_{i_s}$ with $i_1 > \dots > i_s \ge 2$ (Fibonacci numbers
with $F_1 = F_2 = 1$). The blocks of $r$ are the maximal runs of successive terms of the list
$i_1, \dots, i_s$ in which each index is exactly $2$ less than the one before it (the maximal
factors $(10)^m$ of the expansion, a final $1$ at the unit position counting as $10$). The blocks
are listed from the unit digit, so the first block contains $i_s$ and the last contains $i_1$, and
each block lists its indices in decreasing order. The number of blocks of $r$ is $\rho(r)$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Definition 2 (blocks) and Section 7.1. -/
public def zeckBlocks (r : ℕ) : List (List ℕ) :=
  ((Nat.zeckendorf r).splitBy fun a b => a == b + 2).reverse

/-- **Block prefixes of a natural number.** The blocks of $r \in \mathbb{N}$ are the maximal runs
of Zeckendorf indices of $r$ in which consecutive indices differ by exactly $2$, listed from the
unit digit. For $i \in \mathbb{N}$, the block prefix $r[i]$ is the sum of the Fibonacci numbers
$F_j$ over the indices $j$ in the first $i$ blocks of $r$, or in all blocks when $i$ exceeds the
number $\rho(r)$ of blocks. Thus $r[0] = 0$ and $r[i] = r$ for $i \ge \rho(r)$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 7.1 (definition of `r[i]`). -/
public def zeckBlockPrefix (r i : ℕ) : ℕ :=
  (((zeckBlocks r).take i).map fun B => (B.map Nat.fib).sum).sum

/-- **The empty block prefix is zero.** For every natural number $r$, the block prefix $r[0]$,
formed by the first $0$ blocks of the Zeckendorf representation of $r$, equals $0$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 7.1 (convention `r[0] := 0`). -/
public theorem zeckBlockPrefix_zero (r : ℕ) : zeckBlockPrefix r 0 = 0 := by
  simp [zeckBlockPrefix]

/-- **Zero has no blocks.** The list of blocks of $0$ is empty; that is, the number $\rho(0)$ of
blocks of $0$ is $0$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Definition 2 (characteristic lemma: `ρ(0) = 0`). -/
public theorem zeckBlocks_zero : zeckBlocks 0 = [] := by
  simp [zeckBlocks]

end

namespace zeckBlockAction_alpha_mixing

open Nat (fib)
open zeckAdicVariation_count_le zeckNIZ_cylinder_shift

local notation "Ω" => (ℕ → Bool)
local notation "T" => zeckOdometer
local notation "V" => zeckAdicPrefixValue
local notation "φ" => Real.goldenRatio
local notation "q" => Real.goldenRatio⁻¹

private lemma qpos : 0 < q := inv_pos.mpr Real.goldenRatio_pos

private lemma qsmall : q ≤ 2 / 3 := by
  rw [inv_le_iff_one_le_mul₀ Real.goldenRatio_pos]
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

private lemma qeq : q ^ 2 + q = 1 := by
  rw [inv_pow, inv_eq_one_div, inv_eq_one_div]
  generalize he : Real.goldenRatio = x
  have h := Real.goldenRatio_sq
  have hp := Real.goldenRatio_pos
  rw [he] at hp h
  field_simp
  linarith

private lemma fib_bound (n : ℕ) : (fib (n + 1) : ℝ) ≤ φ ^ n := by
  have h := Real.goldenRatio_mul_fib_succ_add_fib n
  rw [pow_succ, mul_comm (φ ^ n)] at h
  apply le_of_mul_le_mul_left _ Real.goldenRatio_pos
  linarith [show (0 : ℝ) ≤ fib n by positivity]

private abbrev level (m n : ℕ) : Set Ω := {x | V m x = n}

variable {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : μ zeckAdicᶜ = 0)
  (hT : MeasurePreserving T μ μ)

private lemma mono_ae {S U : Set Ω} (h : ∀ᵐ x ∂μ, x ∈ S → x ∈ U) : μ.real S ≤ μ.real U :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

include hX hT in
private lemma level_mass {m n : ℕ} (hn : n < fib (m + 1)) : μ.real (level m n) = q ^ m := by
  cases m with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [level, this, zeckAdicPrefixValue_zero]
  | succ m =>
    obtain ⟨hy, hz, hv⟩ := ofNat_facts hn
    have he : level (m + 1) n =ᵐ[μ]
        {x | ∀ i, 2 ≤ i → i ≤ m + 2 → x i = zeckAdicOfNat n i} := by
      filter_upwards [show ∀ᵐ x ∂μ, x ∈ zeckAdic from ae_iff.mpr hX] with x hx
      exact ⟨fun h => digits_eq hx hy (m + 1) (h.trans hv.symm),
        fun h => (prefixValue_congr (m := m + 1) h).trans hv⟩
    rw [measureReal_congr he, measureReal_def,
      zeckOdometer_invariant_measure_cylinder μ hX hT (by omega) hy, hz _ le_rfl,
      ENNReal.toReal_ofReal (by have := Real.goldenRatio_pos; positivity)]
    rw [ite_eq_right (by decide : ¬false = true), one_div, inv_pow]
    rfl

-- The short tower is part of the long tower one order higher.
omit [IsProbabilityMeasure μ] in
include hX in
private lemma short_level {m n : ℕ} (hn : fib (m + 1) ≤ n) (hn' : n < fib (m + 2)) :
    level m n =ᵐ[μ] level (m + 1) n := by
  filter_upwards [show ∀ᵐ x ∂μ, x ∈ zeckAdic from ae_iff.mpr hX] with x hx
  rw [zeckAdicPrefixValue_succ]
  by_cases h : x (m + 2) = true
  · have := (prefixValue_bounds hx m).2 ((hx.2.2 (m + 1)).resolve_right (by simp [h]))
    rw [ite_eq_left h]; omega
  simp [h]

include hX hT in
private lemma level_le (m n : ℕ) : μ.real (level m n) ≤ q ^ m := by
  by_cases h : n < fib (m + 1)
  · exact (level_mass hX hT h).le
  by_cases h' : n < fib (m + 2)
  · rw [measureReal_congr (short_level hX (not_lt.mp h) h'), level_mass hX hT h', pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg qpos.le _) (by linarith [qsmall])
  have he : level m n =ᵐ[μ] ∅ := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ zeckAdic from ae_iff.mpr hX] with x hx
    exact (iff_false_intro (show V m x ≠ n by have := (prefixValue_bounds hx m).1; omega))
  rw [measureReal_congr he, measureReal_empty]
  exact pow_nonneg qpos.le _

private lemma level_disjoint (m : ℕ) (s : Finset ℕ) (B : Set Ω) :
    Set.PairwiseDisjoint (↑s) (fun i => level m i ∩ B) := by
  intro i _ j _ hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.1.symm.trans hj.1)

-- Sum the one-step errors over the disjoint levels below n, not n times over the space.
include hX hT in
private lemma transport {B E : Set Ω} (hB : MeasurableSet B) (hE : MeasurableSet E)
    (h : ∀ᵐ x ∂μ, x ∉ E → (x ∈ B ↔ T x ∈ B)) {m n : ℕ} (hn : n < fib (m + 1)) :
    |μ.real (level m n ∩ B) - μ.real (level m 0 ∩ B)| ≤ μ.real E := by
  have forward (D : Set Ω) (hD : MeasurableSet D) (hd : ∀ᵐ x ∂μ, x ∉ E → x ∈ D → T x ∈ D) :
      μ.real (level m 0 ∩ D) - μ.real (level m n ∩ D) ≤ μ.real E := by
    let a (i : ℕ) := μ.real (level m i ∩ D)
    calc
      _ = ∑ i ∈ Finset.range n, (a i - a (i + 1)) := (Finset.sum_range_sub' a n).symm
      _ ≤ ∑ i ∈ Finset.range n, μ.real (level m i ∩ E) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        apply sub_le_iff_le_add'.mpr
        dsimp [a]
        rw [← hT.measureReal_preimage
          ((measurableSet_prefixValue m (i + 1)).inter hD).nullMeasurableSet]
        refine le_trans (mono_ae ?_) (measureReal_union_le _ _)
        filter_upwards [hd, show ∀ᵐ x ∂μ, x ∈ zeckAdic from ae_iff.mpr hX] with x hx hx'
        rintro ⟨hv, hxd⟩
        by_cases he : x ∈ E
        · exact Or.inr ⟨hv, he⟩
        change V m x = i at hv
        exact Or.inl ⟨((climb hx' (m := m) 1 (Or.inl (by omega))).2.2).trans (by rw [hv]),
          hx he hxd⟩
      _ ≤ μ.real E := by
        rw [← measureReal_biUnion_finset (level_disjoint m _ E)
          (fun i _ => (measurableSet_prefixValue m i).inter hE)]
        exact measureReal_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
  have h₁ := forward B hB (h.mono fun _ hx he => (hx he).mp)
  have h₂ := forward Bᶜ hB.compl (h.mono fun _ hx he => (hx he).not.mp)
  have split (i : ℕ) (hi : i < fib (m + 1)) :
      μ.real (level m i ∩ B) + μ.real (level m i ∩ Bᶜ) = q ^ m :=
    (measureReal_inter_add_sdiff hB).trans (level_mass hX hT hi)
  rw [abs_le]
  constructor <;> linarith [split n hn, split 0 (by omega)]

-- A bounded approximate solution of the backwards Fibonacci recursion has no
-- growing mode: the defect a(n+1) - q a(n) contracts when read backwards.
private lemma recursion (a : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m ∧ a m ≤ 1) {e : ℝ} (he : 0 ≤ e)
    (step : ∀ m, |a m - a (m + 1) - a (m + 2)| ≤ e) (m : ℕ) :
    |a m - q ^ m * a 0| ≤ 6 * e := by
  have aux (n j : ℕ) : |a (j + 1) - q * a j| ≤ 2 * e + q ^ n := by
    induction n generalizing j with
    | zero =>
      rw [pow_zero, abs_le]
      constructor <;> nlinarith [ha j, ha (j + 1), qpos, qsmall]
    | succ n ih =>
      calc
        _ = |q * ((a (j + 1) - a j + a (j + 2)) - (a (j + 2) - q * a (j + 1)))| := by
          congr 1
          linarith only [congrArg (fun z : ℝ => z * a (j + 1)) qeq]
        _ ≤ q * (e + (2 * e + q ^ n)) := by
          rw [abs_mul, abs_of_pos qpos]
          apply mul_le_mul_of_nonneg_left _ qpos.le
          refine (abs_sub _ _).trans (add_le_add ?_ (ih (j + 1)))
          rw [show a (j + 1) - a j + a (j + 2) = -(a j - a (j + 1) - a (j + 2)) by ring,
            abs_neg]
          exact step j
        _ ≤ _ := by rw [pow_succ]; nlinarith [qsmall]
  have defect (j : ℕ) : |a (j + 1) - q * a j| ≤ 2 * e := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one qpos.le (by linarith [qsmall])
    simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds (ht.const_add (2 * e))
      (fun n => aux n j)
  induction m with
  | zero => simp [he]
  | succ m ih =>
    calc
      _ = |(a (m + 1) - q * a m) + q * (a m - q ^ m * a 0)| := by rw [pow_succ]; ring_nf
      _ ≤ 2 * e + q * (6 * e) := by
        refine (abs_add_le _ _).trans (add_le_add (defect m) ?_)
        rw [abs_mul, abs_of_pos qpos]
        exact mul_le_mul_of_nonneg_left ih qpos.le
      _ ≤ _ := by nlinarith [qsmall]

include hX hT in
private lemma discrepancy {B E : Set Ω} (hB : MeasurableSet B) (hE : MeasurableSet E)
    (h : ∀ᵐ x ∂μ, x ∉ E → (x ∈ B ↔ T x ∈ B)) {m n : ℕ} (hn : n < fib (m + 2)) :
    |μ.real (level m n ∩ B) - μ.real (level m n) * μ.real B| ≤ 7 * μ.real E := by
  let a (j : ℕ) := μ.real (level j 0 ∩ B)
  have hrefl : B =ᵐ[μ] B := Filter.Eventually.of_forall fun _ => Iff.rfl
  have step (j : ℕ) : |a j - a (j + 1) - a (j + 2)| ≤ μ.real E := by
    have hj : fib (j + 2) < fib (j + 2 + 1) := (Nat.fib_lt_fib (by omega)).mpr (by omega)
    have hp : 0 < fib (j + 2) := Nat.fib_pos.mpr (by omega)
    have split : level j 0 ∩ B =ᵐ[μ] (level (j + 1) 0 ∩ B) ∪ (level (j + 1) (fib (j + 2)) ∩ B) := by
      filter_upwards [show ∀ᵐ x ∂μ, x ∈ zeckAdic from ae_iff.mpr hX] with x hxz
      have hl := (prefixValue_bounds hxz j).1
      simp only [Set.mem_union, Set.mem_inter_iff, level, Set.mem_ofPred_eq,
        zeckAdicPrefixValue_succ]
      by_cases hx : x (j + 2) = true
      · rw [ite_eq_left hx]; grind
      · rw [ite_eq_right hx]
        grind
    have hd : Disjoint (level (j + 1) 0 ∩ B) (level (j + 1) (fib (j + 2)) ∩ B) :=
      Set.disjoint_left.mpr fun _ hx hy => hp.ne (hx.1.symm.trans hy.1)
    have hs := short_level hX (m := j + 1) (n := fib (j + 2)) le_rfl hj
    have hu : μ.real (level (j + 1) (fib (j + 2)) ∩ B) = μ.real (level (j + 2) (fib (j + 2)) ∩ B) :=
      measureReal_congr (hs.inter hrefl)
    dsimp [a]
    rw [measureReal_congr split, measureReal_union hd ((measurableSet_prefixValue _ _).inter hB),
      hu, add_sub_cancel_left]
    exact transport hX hT hB hE h (m := j + 2) hj
  have main (j : ℕ) (hj : n < fib (j + 1)) :
      |μ.real (level j n ∩ B) - μ.real (level j n) * μ.real B| ≤ 7 * μ.real E := by
    have h0 : a 0 = μ.real B := by simp [a, level, zeckAdicPrefixValue_zero]
    rw [level_mass hX hT hj, ← h0]
    refine (abs_sub_le _ (a j) _).trans ?_
    have hr := recursion a (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
      measureReal_nonneg step j
    have ht := transport hX hT hB hE h hj
    change |μ.real (level j n ∩ B) - a j| ≤ μ.real E at ht
    linarith
  by_cases h' : n < fib (m + 1)
  · exact main m h'
  have hs := short_level hX (not_lt.mp h') hn
  rw [measureReal_congr hs, measureReal_congr (hs.inter hrefl)]
  exact main (m + 1) hn

include hX hT in
private lemma low_event {m : ℕ} {A B E : Set Ω}
    (hA : ∀ x ∈ zeckAdic, ∀ y ∈ zeckAdic, V m x = V m y → x ∈ A → y ∈ A)
    (hB : MeasurableSet B) (hE : MeasurableSet E)
    (h : ∀ᵐ x ∂μ, x ∉ E → (x ∈ B ↔ T x ∈ B)) :
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ φ ^ (m + 1) * (7 * μ.real E) := by
  classical
  let s := (Finset.range (fib (m + 2))).filter fun i => ∃ x ∈ zeckAdic, V m x = i ∧ x ∈ A
  have split (D : Set Ω) (hD : MeasurableSet D) :
      μ.real (A ∩ D) = ∑ i ∈ s, μ.real (level m i ∩ D) := by
    rw [← measureReal_biUnion_finset (level_disjoint m s D)
      (fun i _ => (measurableSet_prefixValue m i).inter hD)]
    apply measureReal_congr
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ zeckAdic from ae_iff.mpr hX] with x hx
    simp only [Set.mem_iUnion, Set.mem_inter_iff, s, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun ⟨ha, hd⟩ => ⟨V m x, ⟨(prefixValue_bounds hx m).1, x, hx, rfl, ha⟩, rfl, hd⟩
    · rintro ⟨i, ⟨-, y, hy, e, ha⟩, hv, hd⟩
      exact ⟨hA y hy x hx (e.trans hv.symm) ha, hd⟩
  have hu := split Set.univ MeasurableSet.univ
  simp only [Set.inter_univ] at hu
  rw [split B hB, hu, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc : (s.card : ℝ) ≤ φ ^ (m + 1) := by
    refine le_trans ?_ (fib_bound (m + 1))
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  calc
    _ ≤ ∑ _i ∈ s, 7 * μ.real E := Finset.sum_le_sum fun _ hi =>
      discrepancy hX hT hB hE h (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr

-- A window of h possible starting positions for a pair of consecutive zeros.
private def good (a h : ℕ) : Set Ω :=
  {x | ∃ i, a < i ∧ i ≤ a + h ∧ x i = false ∧ x (i + 1) = false}

private lemma good_meas (a h : ℕ) : MeasurableSet (good a h) := by
  have he : good a h = ⋃ i ∈ Set.Ioc a (a + h),
      {x : Ω | x i = false} ∩ {x : Ω | x (i + 1) = false} := by
    ext x; simp [good, and_assoc, and_left_comm, and_comm]
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply (i + 1)) measurable_const)

-- A word avoiding 00 is alternating, hence its prefix through a+1 fixes all h later digits.
private lemma alternating {a h : ℕ} (ha : 1 ≤ a) {x y : Ω} (hx : x ∈ zeckAdic)
    (hy : y ∈ zeckAdic) (hx' : x ∉ good a h) (hy' : y ∉ good a h) (he : V a x = V a y) :
    V (a + h) x = V (a + h) y := by
  apply prefixValue_congr
  intro i hi hi'
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hia : i ≤ a
    · exact digits_eq hx hy a he _ hi (by omega)
    have hi0 : a < i := by omega
    have hi1 : i ≤ a + h := by omega
    have hn : ¬(x i = false ∧ x (i + 1) = false) := fun h => hx' ⟨i, hi0, hi1, h⟩
    have hn' : ¬(y i = false ∧ y (i + 1) = false) := fun h => hy' ⟨i, hi0, hi1, h⟩
    have he' := ih (by omega) (by omega)
    have := hx.2.2 i
    have := hy.2.2 i
    grind

include hX hT in
private lemma bad_mass {a : ℕ} (ha : 1 ≤ a) (h : ℕ) : μ.real (good a h)ᶜ ≤ 2 * q ^ h := by
  let f (i : ℕ) := level a i ∩ (good a h)ᶜ
  have term (i : ℕ) : μ.real (f i) ≤ q ^ (a + h) := by
    by_cases hex : ∃ x ∈ zeckAdic, x ∈ f i
    · obtain ⟨x, hx, hv, hx'⟩ := hex
      refine le_trans (mono_ae ?_) (level_le hX hT (a + h) (V (a + h) x))
      filter_upwards [show ∀ᵐ x ∂μ, x ∈ zeckAdic from ae_iff.mpr hX] with y hy
      exact fun ⟨hw, hy'⟩ => alternating ha hy hx hy' hx' (hw.trans hv.symm)
    · refine le_trans (b := μ.real ∅) (mono_ae ?_) ?_
      · filter_upwards [show ∀ᵐ x ∂μ, x ∈ zeckAdic from ae_iff.mpr hX] with x hx
        exact fun h => (hex ⟨x, hx, h⟩).elim
      · rw [measureReal_empty]; exact pow_nonneg qpos.le _
  calc
    _ ≤ μ.real (⋃ i ∈ Finset.range (fib (a + 2)), f i) := by
      apply mono_ae
      filter_upwards [show ∀ᵐ x ∂μ, x ∈ zeckAdic from ae_iff.mpr hX] with x hx
      exact fun h => Set.mem_iUnion₂.mpr ⟨V a x,
        Finset.mem_range.mpr (prefixValue_bounds hx a).1, rfl, h⟩
    _ ≤ _ := (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun i _ => term i)
    _ = (fib (a + 2) : ℝ) * q ^ (a + h) := by simp only [Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    _ ≤ φ ^ (a + 1) * q ^ (a + h) :=
      mul_le_mul_of_nonneg_right (fib_bound (a + 1)) (pow_nonneg qpos.le _)
    _ = φ * q ^ h := by
      rw [pow_succ, pow_add, inv_pow, mul_comm (φ ^ a), mul_assoc, ← mul_assoc (φ ^ a),
        mul_inv_cancel₀ (pow_ne_zero _ Real.goldenRatio_ne_zero), one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right Real.goldenRatio_lt_two.le (pow_nonneg qpos.le _)

local notation "P" => zeckBlockPrefix
local notation "G" => Nat.greatestFib

-- Cutting between blocks cuts the decreasing Zeckendorf list into two intact pieces.
private lemma prefix_split (r : ℕ) {i j : ℕ} (hij : i ≤ j) :
    P r i ≤ P r j ∧ Nat.zeckendorf (P r j) =
      Nat.zeckendorf (P r j - P r i) ++ Nat.zeckendorf (P r i) ∧
    (i < j → j ≤ (zeckBlocks r).length → P r i < P r j) := by
  let : IsTrans ℕ (fun a b => b + 2 ≤ a) := ⟨fun _ _ _ _ _ => by omega⟩
  let L (n : ℕ) := ((zeckBlocks r).take n).reverse.flatten
  let D := ((zeckBlocks r).take j).drop i
  have eq : L j = D.reverse.flatten ++ L i := by
    have he : (zeckBlocks r).take i ++ D = (zeckBlocks r).take j := by
      simpa only [List.take_take, min_eq_left hij] using
        List.take_append_drop i ((zeckBlocks r).take j)
    unfold L
    rw [← he, List.reverse_append, List.flatten_append]
  have rep (n : ℕ) : (L n).IsZeckendorfRep := by
    have hsub : (L n).Sublist (Nat.zeckendorf r) := by
      simpa [L, zeckBlocks] using (List.take_sublist n (zeckBlocks r)).reverse.flatten
    exact ((Nat.isZeckendorfRep_zeckendorf r).pairwise.sublist (hsub.append_right [0])).isChain
  have val (n : ℕ) : ((L n).map fib).sum = P r n := by
    simp [L, List.map_flatten, List.sum_flatten, zeckBlockPrefix, Function.comp_def]
  have hz (n : ℕ) : Nat.zeckendorf (P r n) = L n := by
    rw [← val]; exact Nat.zeckendorf_sum_fib (rep n)
  have hr : D.reverse.flatten.IsZeckendorfRep := by
    have hsub : D.reverse.flatten.Sublist (L j) := eq.symm ▸ List.sublist_append_left _ _
    exact ((rep j).pairwise.sublist (hsub.append_right [0])).isChain
  have hv := val j
  rw [eq, List.map_append, List.sum_append, val] at hv
  have he : Nat.zeckendorf (P r j - P r i) = D.reverse.flatten := by
    rw [← hv, Nat.add_sub_cancel, Nat.zeckendorf_sum_fib hr]
  refine ⟨by omega, by rw [hz, he, hz, eq], ?_⟩
  intro hlt hj
  by_contra! hle
  have hnil : D.reverse.flatten = [] := by rw [← he, Nat.sub_eq_zero_of_le hle]; simp
  have hd : D ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [D, List.length_drop, List.length_take, List.length_nil] at this
    omega
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil D hd
  have hmem := List.mem_of_mem_take (List.mem_of_mem_drop hb)
  have hzero := List.flatten_eq_nil_iff.mp hnil b (List.mem_reverse.mpr hb)
  exact List.ne_nil_of_mem_splitBy (List.mem_reverse.mp hmem) hzero

private lemma separated {r i j : ℕ} (hij : i ≤ j) {n : ℕ}
    (hn : n ∈ Nat.zeckendorf (P r j - P r i)) : G (P r i) + 2 ≤ n := by
  let : IsTrans ℕ (fun a b => b + 2 ≤ a) := ⟨fun _ _ _ _ _ => by omega⟩
  have hw := Nat.isZeckendorfRep_zeckendorf (P r j)
  rw [(prefix_split r hij).2.1, List.IsZeckendorfRep, List.append_assoc] at hw
  apply (List.pairwise_append.mp hw.pairwise).2.2 n hn
  by_cases h : P r i = 0
  · simp [h]
  rw [Nat.zeckendorf_of_pos (Nat.pos_of_ne_zero h)]
  simp

private lemma growth (r i n : ℕ) (hn : i + n ≤ (zeckBlocks r).length) :
    G (P r i) + 2 * n ≤ G (P r (i + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl := (prefix_split r (Nat.le_succ (i + n))).2.2 (by omega) hn
    have hg : G (P r (i + n + 1) - P r (i + n)) ∈
        Nat.zeckendorf (P r (i + n + 1) - P r (i + n)) := by
      rw [Nat.zeckendorf_of_pos (Nat.sub_pos_of_lt hl)]; simp
    have hs := separated (Nat.le_succ (i + n)) hg
    have hu := Nat.greatestFib_mono (Nat.sub_le (P r (i + n + 1)) (P r (i + n)))
    have := ih (by omega)
    rw [← Nat.add_assoc]
    omega

private noncomputable abbrev action (r i : ℕ) (x : Ω) : ℤ :=
  zeckAdicVariation (P r i - P r (i - 1)) (T^[P r (i - 1)] x)

private noncomputable abbrev observed (r : ℕ) (I : ℕ → Prop) :=
  ⨆ (i : ℕ) (_ : I i), MeasurableSpace.comap (action r i) inferInstance

private lemma agree {x y : Ω} {r : ℕ} {I : ℕ → Prop} {S : Set Ω}
    (hs : MeasurableSet[observed r I] S) (he : ∀ i, I i → action r i x = action r i y) :
    x ∈ S ↔ y ∈ S := by
  let m : MeasurableSpace Ω :=
    ⟨fun s => x ∈ s ↔ y ∈ s, Iff.rfl, fun _ h => h.not, fun f hf => by
      simp only [Set.mem_iUnion]; exact exists_congr hf⟩
  have h : observed r I ≤ m := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    rintro _ ⟨s, -, rfl⟩
    change action r i x ∈ s ↔ action r i y ∈ s
    rw [he i hi]
  exact h S hs

omit [IsProbabilityMeasure μ] in
include hT in
private lemma measurable_variation (r : ℕ) : Measurable (zeckAdicVariation r) := by
  let S (d : ℤ) := {x | ∀ᶠ k in Filter.atTop, zeckAdicTruncVariation r k x = d}
  have hm (d : ℤ) : MeasurableSet (S d) := by
    have he : S d = ⋃ n : ℕ, ⋂ k ≥ n, {x | zeckAdicTruncVariation r k x = d} := by
      ext; simp only [S, Set.mem_ofPred_eq, Filter.eventually_atTop, Set.mem_iUnion, Set.mem_iInter]
    rw [he]
    refine MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun ?_ measurable_const
    have hd (i : ℕ) : Measurable fun x : Ω => ((x i).toNat : ℤ) :=
      (Measurable.of_discrete (f := fun b : Bool => (b.toNat : ℤ))).comp (measurable_pi_apply i)
    exact (Finset.measurable_sum _ (fun i _ => (hd i).comp (hT.iterate r).measurable)).sub
      (Finset.measurable_sum _ fun i _ => hd i)
  apply measurable_to_countable'
  intro d
  have he : zeckAdicVariation r ⁻¹' {d} = S d ∪ ({x : Ω | 0 = d} ∩ (⋃ z, S z)ᶜ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    by_cases ht : ∃ z, x ∈ S z
    · obtain ⟨z, hz⟩ := ht
      rw [zeckAdicVariation_eq_of_eventually hz]
      exact ⟨fun e => Or.inl (e ▸ hz), fun h => h.elim (fun hd =>
        (zeckAdicVariation_eq_of_eventually hz).symm.trans
          (zeckAdicVariation_eq_of_eventually hd)) (fun h => (h.2 ⟨z, hz⟩).elim)⟩
    · have hz : zeckAdicVariation r x = 0 := dite_eq_right ht
      rw [hz]
      exact ⟨fun e => Or.inr ⟨e, ht⟩, fun h => h.elim (fun h => (ht ⟨d, h⟩).elim) And.left⟩
  rw [he]
  exact (hm d).union ((measurableSet_eq_fun measurable_const measurable_const).inter
    (MeasurableSet.iUnion hm).compl)

omit [IsProbabilityMeasure μ] in
include hT in
private lemma observed_le (r : ℕ) (I : ℕ → Prop) :
    observed r I ≤ (inferInstance : MeasurableSpace Ω) :=
  iSup_le fun i => iSup_le fun _ =>
    ((measurable_variation hT (P r i - P r (i - 1))).comp
      (hT.iterate (P r (i - 1))).measurable).comap_le

-- Compare variations digit by digit, including the case of a non-stabilising sequence.
private lemma action_eq {r i : ℕ} {x y : Ω}
    (he : ∀ j, 2 ≤ j → ((T^[P r i] x j).toNat : ℤ) - (T^[P r (i - 1)] x j).toNat =
      ((T^[P r i] y j).toNat : ℤ) - (T^[P r (i - 1)] y j).toNat) :
    action r i x = action r i y := by
  let f (z : Ω) (k : ℕ) := zeckAdicTruncVariation (P r i - P r (i - 1)) k (T^[P r (i - 1)] z)
  have hf : f x = f y := by
    funext k
    simp only [f, zeckAdicTruncVariation, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (prefix_split r (Nat.sub_le i 1)).1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => he j (Finset.mem_Icc.mp hj).1
  let lim (u : ℕ → ℤ) := open Classical in
    if h : ∃ d, ∀ᶠ k in Filter.atTop, u k = d then h.choose else 0
  exact congrArg lim hf

private lemma early {r p a h : ℕ} (ha : 3 ≤ a) (hr : P r p < fib a) {A : Set Ω}
    (hA : MeasurableSet[observed r (fun i => 1 ≤ i ∧ i ≤ p ∧ i ≤ (zeckBlocks r).length)] A)
    (x : Ω) (hx : x ∈ zeckAdic) (y : Ω) (hy : y ∈ zeckAdic) (he : V (a + h) x = V (a + h) y)
    (hxA : x ∈ A ∩ good a h) : y ∈ A ∩ good a h := by
  obtain ⟨hxa, i, hi, hi', hi₀, hi₁⟩ := hxA
  have hd := digits_eq hx hy _ he
  have yi := (hd i (by omega) (by omega)).symm.trans hi₀
  have yi' := (hd (i + 1) (by omega) (by omega)).symm.trans hi₁
  refine ⟨?_, i, hi, hi', yi, yi'⟩
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 2 := ⟨i - 2, by omega⟩
  have hv : V l x = V l y := prefixValue_congr fun j hj hj' => hd j hj (by omega)
  have shift (b : ℕ) (hb : b ≤ p) (j : ℕ) :
      T^[P r b] x j = (if j ≤ l + 2 then zeckAdicOfNat (V l y + P r b) j else x j) ∧
      T^[P r b] y j = (if j ≤ l + 2 then zeckAdicOfNat (V l y + P r b) j else y j) := by
    have hl : P r b < fib (l + 1) :=
      (lt_of_le_of_lt (prefix_split r hb).1 hr).trans_le (Nat.fib_mono (by omega))
    exact ⟨by rw [← hv]; exact zeckOdometer_iterate_eq_of_two_zeros hx (by omega) hl hi₀ hi₁ j,
      zeckOdometer_iterate_eq_of_two_zeros hy (by omega) hl yi yi' j⟩
  refine (agree hA ?_).mp hxa
  rintro b ⟨-, hb, -⟩
  apply action_eq
  intro j _
  obtain ⟨e₁, e₂⟩ := shift b hb j
  obtain ⟨e₃, e₄⟩ := shift (b - 1) (by omega) j
  rw [e₁, e₂, e₃, e₄]
  split <;> simp

-- Work at the start of the first late block. A double zero high up makes all
-- remaining partial shifts preserve the same low digits. A second double zero
-- lower down therefore stops the one-step carry identically at every endpoint.
private lemma late {r b t h : ℕ} (ht : 6 ≤ t) (hb : t + h ≤ G (P r b)) {B : Set Ω}
    (hB : MeasurableSet[observed r (fun i => b + 1 ≤ i ∧ i ≤ (zeckBlocks r).length)] B)
    {x : Ω} (hx : x ∈ zeckAdic) (hstop : T^[P r b] x ∈ good 3 (t - 6)) :
    x ∈ B ∩ (T^[P r b] ⁻¹' good t h) ↔ T x ∈ B ∩ (T^[P r b] ⁻¹' good t h) := by
  let y := T^[P r b] x
  have mem (n : ℕ) : T^[n] x ∈ zeckAdic := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact odometer_mem ih
  have hy : y ∈ zeckAdic := mem _
  obtain ⟨u, hu, hu', hu₀, hu₁⟩ := hstop
  obtain ⟨l, rfl⟩ : ∃ l, u = l + 2 := ⟨u - 2, by omega⟩
  have hl : 2 ≤ l := by omega
  have hf : 1 < fib (l + 1) := (show 1 < fib 3 by decide).trans_le (Nat.fib_mono (by omega))
  have high (j : ℕ) (hj : t < j) : T y j = y j :=
    zeckOdometer_iterate_high_digits hy hl hf hu₀ hu₁ j (by omega)
  have hg : T y ∈ good t h ↔ y ∈ good t h := by
    unfold good
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun j => and_congr_right fun hj => ?_
    rw [high j hj, high (j + 1) (by omega)]
  rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage,
    ← Function.iterate_succ_apply, Function.iterate_succ_apply', hg]
  refine and_congr_left fun hgood => agree hB ?_
  obtain ⟨v, hv, hv', hv₀, hv₁⟩ := hgood
  have low (c : ℕ) (hc : b ≤ c) (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ l + 3) :
      T^[P r c] x j = y j := by
    have he : T^[P r c] x = T^[P r c - P r b] y := by
      unfold y
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (prefix_split r hc).1]
    rw [he]
    apply zeckOdometer_iterate_low_digits hy (by omega) hv₀ hv₁ _ j hj (by omega)
    intro n _ hn hn'
    have := separated hc hn'
    omega
  have diff (c : ℕ) (hc : b ≤ c) (j : ℕ) (hj : 2 ≤ j) :
      ((T^[P r c] (T x) j).toNat : ℤ) - (T^[P r c] x j).toNat =
        ((T y j).toNat : ℤ) - (y j).toNat := by
    have he : V l (T^[P r c] x) = V l y :=
      prefixValue_congr fun i hi hi' => low c hc i hi (by omega)
    have hc₀ := (low c hc (l + 2) (by omega) (by omega)).trans hu₀
    have hc₁ := (low c hc (l + 3) (by omega) le_rfl).trans hu₁
    have e₁ := zeckOdometer_iterate_eq_of_two_zeros (mem (P r c)) hl hf hc₀ hc₁ j
    have e₂ := zeckOdometer_iterate_eq_of_two_zeros hy hl hf hu₀ hu₁ j
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    simp only [Function.iterate_one] at e₁ e₂
    unfold zeckAdicPrefixValue at he
    rw [e₁, e₂, he]
    split
    · rw [low c hc j hj (by omega)]
    · simp
  rintro i ⟨hi, -⟩
  apply action_eq
  intro j hj
  have h₁ := diff i (by omega) j hj
  have h₂ := diff (i - 1) (by omega) j hj
  omega

include hX hT in
private lemma estimate {r p b a t h : ℕ} (ha : 3 ≤ a) (hr : P r p < fib a)
    (ht : t = a + h + 1 + h + 6) (hb : t + h ≤ G (P r b)) {A B : Set Ω}
    (hA : MeasurableSet[observed r (fun i => 1 ≤ i ∧ i ≤ p ∧ i ≤ (zeckBlocks r).length)] A)
    (hB : MeasurableSet[observed r (fun i => b + 1 ≤ i ∧ i ≤ (zeckBlocks r).length)] B) :
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ 18 * q ^ h := by
  let F := T^[P r b]
  let U := good a h
  let W := F ⁻¹' good t h
  let E := F ⁻¹' (good 3 (t - 6))ᶜ
  have hf : MeasurePreserving F μ μ := hT.iterate _
  have hw := hf.measurable (good_meas t h)
  have he := hf.measurable (good_meas 3 (t - 6)).compl
  have hbw : MeasurableSet (B ∩ W) := ((observed_le hT _ _) B hB).inter hw
  have inv : ∀ᵐ x ∂μ, x ∉ E → (x ∈ B ∩ W ↔ T x ∈ B ∩ W) := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ zeckAdic from ae_iff.mpr hX] with x hx
    exact fun h => late (by omega) hb hB hx (not_not.mp h)
  have hd := low_event hX hT (early (h := h) ha hr hA) hbw he inv
  have bound : φ ^ (a + h + 1) * (7 * μ.real E) ≤ 14 * q ^ h := by
    have hm : μ.real E ≤ 2 * q ^ (a + h + 1 + h) := by
      unfold E
      rw [hf.measureReal_preimage (good_meas _ _).compl.nullMeasurableSet,
        show t - 6 = a + h + 1 + h by omega]
      exact bad_mass hX hT (by decide) _
    calc
      _ ≤ φ ^ (a + h + 1) * (7 * (2 * q ^ (a + h + 1 + h))) := by
        have := Real.goldenRatio_pos
        gcongr
      _ = _ := by
        rw [pow_add q, inv_pow, show ∀ z w u : ℝ, z * (7 * (2 * (w * u))) = 14 * (z * w) * u
          from fun z w u => by ring,
          mul_inv_cancel₀ (pow_ne_zero _ Real.goldenRatio_ne_zero), mul_one]
  have hu' : μ.real Uᶜ ≤ 2 * q ^ h := bad_mass hX hT (by omega) h
  have hw' : μ.real Wᶜ ≤ 2 * q ^ h := by
    unfold W
    rw [← Set.preimage_compl, hf.measureReal_preimage (good_meas _ _).compl.nullMeasurableSet]
    exact bad_mass hX hT (by omega) h
  have restrict_le (S D : Set Ω) : μ.real S ≤ μ.real (S ∩ D) + μ.real Dᶜ :=
    le_trans (measureReal_mono (show S ⊆ (S ∩ D) ∪ Dᶜ by grind)) (measureReal_union_le _ _)
  have hi : μ.real (A ∩ B) ≤ μ.real ((A ∩ U) ∩ (B ∩ W)) + 4 * q ^ h := by
    have h₁ := restrict_le (A ∩ B) (U ∩ W)
    rw [Set.inter_inter_inter_comm, Set.compl_inter] at h₁
    linarith [measureReal_union_le (μ := μ) Uᶜ Wᶜ]
  have hp : μ.real A * μ.real B ≤ μ.real (A ∩ U) * μ.real (B ∩ W) + 4 * q ^ h := by
    have h₁ := mul_le_mul_of_nonneg_right (restrict_le A U) (measureReal_nonneg (μ := μ) (s := B))
    have h₂ := mul_le_mul_of_nonneg_left (restrict_le B W)
      (measureReal_nonneg (μ := μ) (s := A ∩ U))
    linarith [mul_le_of_le_one_right (measureReal_nonneg (μ := μ) (s := Uᶜ))
      (measureReal_le_one (μ := μ) (s := B)), mul_le_of_le_one_left
        (measureReal_nonneg (μ := μ) (s := Wᶜ)) (measureReal_le_one (μ := μ) (s := A ∩ U))]
  have hm : μ.real (A ∩ U) * μ.real (B ∩ W) ≤ μ.real A * μ.real B := by
    exact mul_le_mul (measureReal_mono Set.inter_subset_left)
      (measureReal_mono Set.inter_subset_left) measureReal_nonneg measureReal_nonneg
  have hs : μ.real ((A ∩ U) ∩ (B ∩ W)) ≤ μ.real (A ∩ B) :=
    measureReal_mono fun _ hx => ⟨hx.1.1, hx.2.1⟩
  rw [abs_le] at hd ⊢
  change -_ ≤ μ.real ((A ∩ U) ∩ (B ∩ W)) - μ.real (A ∩ U) * μ.real (B ∩ W) ∧ _ at hd
  constructor <;> linarith

private lemma base_bound : (3 : ℝ) / 4 ≤ 1 - 1 / φ ^ 8 := by
  have hp : 0 < φ := Real.goldenRatio_pos
  have hf : (3 : ℝ) / 2 ≤ φ := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have he : ((3 : ℝ) / 2) ^ 8 ≤ φ ^ 8 := by gcongr
  have h : (1 : ℝ) / φ ^ 8 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma rate {k : ℕ} (hk : 24 ≤ k) :
    18 * q ^ (k / 2) ≤ 12 * (1 - 1 / φ ^ 8) ^ ((k : ℝ) / 6) := by
  let n := k / 2 - 1
  have hn : (k : ℝ) / 6 ≤ n := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
    exact_mod_cast (show k ≤ n * 6 by dsimp [n]; omega)
  have hq : q ≤ 1 - 1 / φ ^ 8 := by linarith [base_bound, qsmall]
  calc
    _ = 18 * q * q ^ n := by rw [show k / 2 = n + 1 by dsimp [n]; omega, pow_succ]; ring
    _ ≤ 12 * q ^ n := mul_le_mul_of_nonneg_right (by linarith [qsmall]) (pow_nonneg qpos.le _)
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_ge qpos
        (by linarith [qsmall]) hn).trans (Real.rpow_le_rpow qpos.le hq (by positivity)))
        (by norm_num)

private lemma short_gap {k : ℕ} (hk : k < 24) :
    1 ≤ 12 * (1 - 1 / φ ^ 8) ^ ((k : ℝ) / 6) := by
  have he : (k : ℝ) / 6 ≤ (4 : ℕ) := by
    have : (k : ℝ) < 24 := by exact_mod_cast hk
    norm_num; linarith
  calc
    _ ≤ 12 * ((3 : ℝ) / 4) ^ (4 : ℕ) := by norm_num
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_ge (by norm_num)
        (by norm_num) he).trans (Real.rpow_le_rpow (by norm_num) base_bound (by positivity)))
        (by norm_num)

end zeckBlockAction_alpha_mixing

open zeckBlockAction_alpha_mixing in
/-- **An $\alpha$-mixing bound for the block variations.** Let $\mu$ be a probability measure on
the digit sequences $x : \mathbb{N} \to \{0, 1\}$ that gives the complement of the
Zeckendorf-adic integers measure zero and is preserved by the odometer $T$. Let $r \ge 1$, let
$\rho(r)$ be the number of blocks of $r$ and $r[i]$ its block prefixes, and for
$1 \le i \le \rho(r)$ let $X_i(x) = \Delta^{(r[i] - r[i-1])}(T^{r[i-1]}(x))$, where $\Delta^{(m)}$
is the variation and $T^{m}$ the $m$-fold iterate of $T$. Let $k, p \ge 1$, let $A$ be
measurable for the $\sigma$-algebra generated by the $X_i$ with $1 \le i \le \min(p, \rho(r))$,
and let $B$ be measurable for the $\sigma$-algebra generated by the $X_i$ with
$k + p \le i \le \rho(r)$ (the trivial $\sigma$-algebra when there is no such $i$). Then, with
$\varphi$ the golden ratio,
$$|\mu(A \cap B) - \mu(A)\mu(B)| \le 12 (1 - 1/\varphi^8)^{k/6} + 1/\varphi^{2k}.$$

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Theorem 6 (`jis-2024-24.3.2-thm-6`) and its restatement in Section 7
(`jis-2024-24.3.2-thm-unnumbered-2`). -/
public theorem zeckBlockAction_alpha_mixing (μ : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {r k p : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hp : 1 ≤ p) {A B : Set (ℕ → Bool)}
    (hA : MeasurableSet[⨆ (i : ℕ) (_ : 1 ≤ i ∧ i ≤ p ∧ i ≤ (zeckBlocks r).length),
      MeasurableSpace.comap (fun x => zeckAdicVariation
        (zeckBlockPrefix r i - zeckBlockPrefix r (i - 1))
        (zeckOdometer^[zeckBlockPrefix r (i - 1)] x)) inferInstance] A)
    (hB : MeasurableSet[⨆ (i : ℕ) (_ : k + p ≤ i ∧ i ≤ (zeckBlocks r).length),
      MeasurableSpace.comap (fun x => zeckAdicVariation
        (zeckBlockPrefix r i - zeckBlockPrefix r (i - 1))
        (zeckOdometer^[zeckBlockPrefix r (i - 1)] x)) inferInstance] B) :
    |(μ (A ∩ B)).toReal - (μ A).toReal * (μ B).toReal| ≤
      12 * (1 - 1 / Real.goldenRatio ^ 8) ^ ((k : ℝ) / 6) + 1 / Real.goldenRatio ^ (2 * k) := by
  have hq := Real.goldenRatio_pos
  apply le_add_of_le_of_nonneg _ (by positivity)
  by_cases hs : k < 24
  · refine le_trans ?_ (short_gap hs)
    change |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ 1
    rw [abs_le]
    have hu : μ.real A * μ.real B ≤ 1 :=
      (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans measureReal_le_one
    have hl : 0 ≤ μ.real A * μ.real B := mul_nonneg measureReal_nonneg measureReal_nonneg
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := A ∩ B),
      measureReal_le_one (μ := μ) (s := A ∩ B)]
  refine le_trans ?_ (rate (not_lt.mp hs))
  let b := p + (k - 1)
  rw [show k + p = b + 1 by
    unfold b
    rw [Nat.add_assoc, Nat.sub_add_cancel hk, Nat.add_comm]] at hB
  by_cases hb : b + 1 ≤ (zeckBlocks r).length
  · have hlen : 1 ≤ (zeckBlocks r).length := by
      apply List.length_pos_iff.mpr
      simp [zeckBlocks, Nat.zeckendorf_of_pos (show 0 < r from hr)]
    have hpos := (prefix_split r (Nat.zero_le 1)).2.2 (by decide) hlen
    rw [zeckBlockPrefix_zero] at hpos
    have hg : 2 ≤ Nat.greatestFib (zeckBlockPrefix r p) :=
      Nat.le_greatestFib.mpr (hpos.trans_le (prefix_split r hp).1)
    let a := Nat.greatestFib (zeckBlockPrefix r p) + 1
    let t := a + k / 2 + 1 + k / 2 + 6
    have hgap := growth r p (k - 1) (by omega)
    have hbt : t + k / 2 ≤ Nat.greatestFib (zeckBlockPrefix r b) := by
      dsimp [t, a, b]
      omega
    exact estimate hX hT (a := a) (by dsimp [a]; omega) (Nat.lt_fib_greatestFib_add_one _)
      rfl hbt hA hB
  · have hconst (x y : ℕ → Bool) : x ∈ B ↔ y ∈ B :=
      agree (r := r) (I := fun i => b + 1 ≤ i ∧ i ≤ (zeckBlocks r).length) hB
        (fun _ hi => (hb (hi.1.trans hi.2)).elim)
    have hz : B = ∅ ∨ B = Set.univ := by
      rcases B.eq_empty_or_nonempty with h | ⟨x, hx⟩
      · exact Or.inl h
      · exact Or.inr (Set.eq_univ_of_forall fun y => (hconst x y).mp hx)
    rcases hz with rfl | rfl <;> simp only [Set.inter_empty, Set.inter_univ, measure_empty,
      measure_univ, ENNReal.toReal_zero, ENNReal.toReal_one, mul_zero, mul_one, sub_self, abs_zero]
      <;> positivity

end MetaMathlibExt
