/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Integral.LyapunovConvexity
public import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Binary observations with prescribed law and balanced moments

On an atomless probability space, any probability law on infinite binary strings can be realized
by a measurable code while keeping the mean of a given integrable finite-dimensional real vector
unchanged on every positive-probability code event. The assertion also gives the integral on
null events, without division. Conversely, for any fixed binary law with an event of probability
strictly between zero and one, this coding property for every single real observable forces the
source to be atomless. The code may depend on the observable; it need not generate the source
sigma-algebra or be independent of the observable itself.
-/

public section

open Set MeasureTheory Function
open scoped ENNReal

namespace MathlibExt.BalancedCodes

private abbrev Bits := ℕ → Bool

private def cell (w : List Bool) : Set Bits := {y | PiNat.res y w.length = w}

private lemma cell_cons (b : Bool) (w : List Bool) :
    cell (b :: w) = {y | y w.length = b} ∩ cell w := by
  ext y; simp [cell, List.cons.injEq]

private lemma cell_meas (w : List Bool) : MeasurableSet (cell w) := by
  induction w with
  | nil => simp [cell]
  | cons b w ih =>
    rw [cell_cons]; exact ((measurable_pi_apply w.length) (measurableSet_singleton b)).inter ih

private lemma children (w : List Bool) : cell (false :: w) = cell w \ cell (true :: w) := by
  ext y; rw [cell_cons, cell_cons]; simp only [mem_inter_iff, mem_ofPred_eq, mem_sdiff]
  cases y w.length <;> simp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open MathlibExt.MeasureTheory.Integral.LyapunovConvexityWanted in
private lemma split_cell (na : IsAtomless μ) {f : α → E} (hf : Integrable f μ)
    {s : Set α} (hs : MeasurableSet s) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ∃ t ⊆ s, MeasurableSet t ∧ (∫ x in t, f x ∂μ) = p • ∫ x in s, f x ∂μ := by
  let R := lyapunovRange (μ.restrict s) f
  have hR : Convex ℝ R := (lyapunov_convexity f hf.restrict (isAtomless_restrict hs na)).2
  have z : (0 : E) ∈ R := ⟨∅, MeasurableSet.empty, by simp⟩
  have v : (∫ x in s, f x ∂μ) ∈ R := ⟨univ, MeasurableSet.univ, by simp⟩
  have H := hR z v (sub_nonneg.mpr hp.2) hp.1 (show 1 - p + p = 1 by ring)
  obtain ⟨t, ht, eq⟩ := H
  refine ⟨t ∩ s, inter_subset_right, ht.inter hs, ?_⟩
  simpa only [Measure.restrict_restrict ht, smul_zero, zero_add] using eq.symm

private lemma cylinder_balance (ν : Measure Bits) [IsProbabilityMeasure ν]
    (na : IsAtomless μ) {f : α → E} (hf : Integrable f μ) :
    ∃ T : α → Bits, ∀ a n, MeasurableSet (T ⁻¹' PiNat.cylinder a n) ∧
      (∫ x in T ⁻¹' PiNat.cylinder a n, f x ∂μ) = ν.real (PiNat.cylinder a n) • ∫ x, f x ∂μ := by
  classical
  let V := ∫ x, f x ∂μ
  let N (w : List Bool) := {s : Set α // MeasurableSet s ∧ (∫ x in s, f x ∂μ) = ν.real (cell w) • V}
  have root : MeasurableSet (univ : Set α) ∧
      (∫ x in univ, f x ∂μ) = ν.real (cell []) • V := by
    refine ⟨MeasurableSet.univ, ?_⟩; simp [cell, V, Measure.real_def]
  have fork (w : List Bool) (s : N w) : ∃ l : N (false :: w), ∃ r : N (true :: w),
      l.val = s.val \ r.val ∧ r.val ⊆ s.val := by
    let m := ν.real (cell w)
    let t := ν.real (cell (true :: w))
    have sub : cell (true :: w) ⊆ cell w := by rw [cell_cons]; exact inter_subset_right
    have tm : t ≤ m := measureReal_mono sub
    have tp : 0 ≤ t := measureReal_nonneg
    have p1 : t/m ≤ 1 := div_le_one_of_le₀ tm (by exact measureReal_nonneg)
    have frac : t / m * m = t := by
      by_cases h : m = 0
      · have ht : t = 0 := le_antisymm (h ▸ tm) tp; simp [ht]
      · exact div_mul_cancel₀ _ h
    obtain ⟨u, us, um, h⟩ := split_cell na hf s.2.1 ⟨div_nonneg tp measureReal_nonneg, p1⟩
    have eq : (∫ x in u, f x ∂μ) = t • V := by rw [h, s.2.2, smul_smul]; exact congrArg (· • V) frac
    refine ⟨⟨s.val \ u, s.2.1.diff um, ?_⟩, ⟨u, um, eq⟩, rfl, us⟩
    rw [setIntegral_sdiff um hf.integrableOn us, s.2.2, eq, children,
      measureReal_sdiff sub (cell_meas _), sub_smul]
  choose l r spec using fork
  let tree (w : List Bool) : N w := List.rec (motive := N) ⟨univ, root⟩
    (fun b u s ↦ match b with | false => l u s | true => r u s) w
  have left w : (tree (false :: w)).val = (tree w).val \ (tree (true :: w)).val :=
    (spec w (tree w)).1
  have right w : (tree (true :: w)).val ⊆ (tree w).val := (spec w (tree w)).2
  let walk (x : α) : ℕ → List Bool := Nat.rec [] fun _ w ↦ decide (x ∈ (tree (true :: w)).val) :: w
  let T (x : α) (n : ℕ) := decide (x ∈ (tree (true :: walk x n)).val)
  have walk_res x n : PiNat.res (T x) n = walk x n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [PiNat.res_succ, ih]
  have fiber w x : walk x w.length = w ↔ x ∈ (tree w).val := by
    induction w with
    | nil => simp [walk, tree]
    | cons b w ih =>
      change (decide (x ∈ (tree (true :: walk x w.length)).val) :: walk x w.length = b :: w) ↔ _
      simp only [List.cons.injEq]
      constructor
      · rintro ⟨hb, hw⟩; rw [hw] at hb
        cases b with
        | true => simpa using hb
        | false => rw [left]; exact ⟨ih.mp hw, of_decide_eq_false hb⟩
      · intro hx
        have hw : walk x w.length = w := ih.mpr (by
          cases b with
          | true => exact right w hx
          | false => rw [left] at hx; exact hx.1)
        refine ⟨?_, hw⟩; rw [hw]
        cases b with
        | true => simp [hx]
        | false => rw [left] at hx; simp [hx.2]
  refine ⟨T, fun a n ↦ ?_⟩
  have pre : T ⁻¹' PiNat.cylinder a n = (tree (PiNat.res a n)).val := by
    ext x; rw [PiNat.cylinder_eq_res]; change PiNat.res (T x) n = _ ↔ _; rw [walk_res]
    simpa only [PiNat.res_length] using fiber (PiNat.res a n) x
  have target : cell (PiNat.res a n) = PiNat.cylinder a n := by simp [cell, PiNat.cylinder_eq_res]
  rw [pre, ← target]; exact (tree (PiNat.res a n)).2

private lemma all_balance (ν : Measure Bits) [IsProbabilityMeasure ν] (na : IsAtomless μ)
    {f : α → E} (hf : Integrable f μ) : ∃ T : α → Bits, Measurable T ∧ ∀ B, MeasurableSet B →
      (∫ x in T ⁻¹' B, f x ∂μ) = ∫ _ in B, (∫ x, f x ∂μ) ∂ν := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨T, cyl⟩ := cylinder_balance ν na hf
  let C : Set (Set Bits) := {s | ∃ a n, s = PiNat.cylinder a n}
  have gen : (inferInstance : MeasurableSpace Bits) = MeasurableSpace.generateFrom C :=
    (BorelSpace.measurable_eq (α := Bits)).trans
      (PiNat.isTopologicalBasis_cylinders (fun _ ↦ Bool)).borel_eq_generateFrom
  have hT : Measurable T := by
    have hm : @Measurable α Bits _ (MeasurableSpace.generateFrom C) T := by
      apply measurable_generateFrom; rintro _ ⟨a, n, rfl⟩; exact (cyl a n).1
    exact hm.mono le_rfl gen.le
  have piC : IsPiSystem C := by
    rintro _ ⟨a, n, rfl⟩ _ ⟨b, m, rfl⟩ ⟨z, hz, hz'⟩
    rw [← PiNat.mem_cylinder_iff_eq.mp hz, ← PiNat.mem_cylinder_iff_eq.mp hz']
    rcases le_total n m with h | h
    · exact ⟨z, m, inter_eq_right.mpr (PiNat.cylinder_anti z h)⟩
    · exact ⟨z, n, inter_eq_left.mpr (PiNat.cylinder_anti z h)⟩
  refine ⟨T, hT, fun B hB ↦ ?_⟩
  refine MeasurableSpace.induction_on_inter (C := fun s _ ↦ (∫ x in T ⁻¹' s, f x ∂μ) =
    ∫ _ in s, (∫ x, f x ∂μ) ∂ν) gen piC ?_ ?_ ?_ ?_ B hB
  · simp
  · rintro _ ⟨a, n, rfl⟩; rw [setIntegral_const]; exact (cyl a n).2
  · intro B hm ih; rw [preimage_compl, setIntegral_compl (hm.preimage hT) hf,
      setIntegral_compl hm (integrable_const _), ih]; simp [integral_const, Measure.real_def]
  · intro B hd hm ih
    rw [preimage_iUnion, integral_iUnion (fun n ↦ (hm n).preimage hT)
      (fun i j hij ↦ (hd hij).preimage T) hf.integrableOn,
      integral_iUnion hm hd (integrable_const _).integrableOn]
    exact tsum_congr ih

/-- **Prescribe an infinite binary law while preserving vector means on every code event.**
Let $f$ be an integrable function from an atomless probability space to a finite-dimensional
real normed space. For any probability law on binary sequences there is a measurable code with
that law such that, on the preimage of each measurable event $B$, the integral of $f$ equals
the probability of $B$ times its original mean. One code works for all events, not only for
finite prefixes. No standard Borel or countable generation assumption on the source is needed.

Source: proved here. -/
theorem exists_balanced_code (ν : Measure (ℕ → Bool)) [IsProbabilityMeasure ν]
    (na : IsAtomless μ) {f : α → E} (hf : Integrable f μ) :
    ∃ T : α → ℕ → Bool, MeasurePreserving T μ ν ∧ ∀ B, MeasurableSet B →
      (∫ x in T ⁻¹' B, f x ∂μ) = ν.real B • ∫ x, f x ∂μ := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have one : Integrable (fun _ : α ↦ (1 : ℝ)) μ := integrable_const _
  obtain ⟨T, tm, bal⟩ := all_balance ν na (one.prodMk hf)
  have coords B (hm : MeasurableSet B) := bal B hm
  simp only [integral_pair one hf, integral_pair one.restrict hf.restrict,
    integral_const, Measure.real_def, Measure.restrict_apply_univ, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, mul_one, Prod.smul_mk] at coords
  refine ⟨T, ⟨tm, Measure.ext fun B hm ↦ ?_⟩, fun B hm ↦ ?_⟩
  · rw [Measure.map_apply tm hm]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    exact congrArg Prod.fst (coords B hm)
  · simpa only [Measure.real_def] using congrArg Prod.snd (coords B hm)

/-- **A single nontrivial target law tests atomlessness through balanced binary codes.**
Fix a binary-sequence probability law with a measurable event of probability strictly between
zero and one. A source probability measure is atomless exactly when every integrable real
observable admits a code of this law preserving its mean on every positive-mass code event
(and satisfying the proportional integral identity on null events). The code is allowed to
change when the observable changes.

Source: proved here. -/
theorem atomless_iff (ν : Measure (ℕ → Bool)) [IsProbabilityMeasure ν] {B : Set (ℕ → Bool)}
    (hB : MeasurableSet B) (hp : ν.real B ∈ Ioo (0 : ℝ) 1) :
    IsAtomless μ ↔ ∀ f : α → ℝ, Integrable f μ → ∃ T : α → ℕ → Bool,
      MeasurePreserving T μ ν ∧ ∀ C, MeasurableSet C →
        (∫ x in T ⁻¹' C, f x ∂μ) = ν.real C * ∫ x, f x ∂μ := by
  constructor
  · intro na f hf; exact exists_balanced_code ν na hf
  · intro H s hs pos
    obtain ⟨T, m, h⟩ := H (s.indicator (fun _ ↦ 1)) ((integrable_const _).indicator hs)
    have eq := h B hB
    simp only [setIntegral_indicator hs, integral_indicator hs, setIntegral_const, smul_eq_mul,
      mul_one] at eq
    have spos := ENNReal.toReal_pos pos.ne' (measure_ne_top μ s)
    let t := T ⁻¹' B ∩ s
    refine ⟨t, inter_subset_right, (hB.preimage m.measurable).inter hs, ?_, ?_⟩
    · apply (ENNReal.toReal_lt_toReal (by simp) (measure_ne_top μ t)).mp
      simpa only [ENNReal.toReal_zero, ← Measure.real_def] using
        (show 0 < μ.real t from eq ▸ mul_pos hp.1 spos)
    · apply (ENNReal.toReal_lt_toReal (measure_ne_top μ t) (measure_ne_top μ s)).mp
      change μ.real t < μ.real s; rw [eq]; exact mul_lt_of_lt_one_left spos hp.2

end MathlibExt.BalancedCodes
