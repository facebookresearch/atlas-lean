/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Hybrid.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel

/-!
# Gluing the flow segments of a hybrid execution

On a finite chain of intervals with finite right endpoints, at least one of positive length, C¹
flow segments of per-segment vector fields glue when consecutive endpoint states match; no
continuity of the fields is needed. That matching propagates across zero-length slots; the last
positive-length slot containing a time selects its field.
-/

open Set MeasureTheory
open scoped BigOperators

namespace MathlibExt.Analysis.HybridExecutionGluingWanted

/-- The first interval whose stop is strictly above `t` starts at or before `t`. -/
private theorem first_stop_above {N : ℕ} {a b : Fin (N + 1) → ℝ}
    (hjoin : ∀ i : Fin N, b i.castSucc = a i.succ) {t : ℝ}
    (ha : a 0 ≤ t) (hb : t < b (Fin.last N)) :
    ∃ j, a j ≤ t ∧ t < b j ∧ ∀ k < j, b k ≤ t := by
  classical
  let s : Finset (Fin (N + 1)) := Finset.univ.filter fun i => t < b i
  have hs : s.Nonempty := ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  let j := s.min' hs
  have hj : t < b j := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hmin (k : Fin (N + 1)) (hk : k < j) : b k ≤ t := by
    by_contra! h
    exact (not_le_of_gt hk) (Finset.min'_le s k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  refine ⟨j, ?_, hj, hmin⟩
  revert hmin
  refine Fin.cases (fun _ => ha) (fun k hk => ?_) j
  rw [← hjoin k]
  exact hk k.castSucc (Fin.castSucc_lt_succ (i := k))

/-- Matching consecutive boundary values also matches on overlaps across degenerate intervals. -/
private theorem eq_of_mem_chain {N : ℕ} {E : Type*} {a b : Fin (N + 1) → ℝ}
    {x : Fin (N + 1) → ℝ → E} (hb : Monotone b)
    (hjoin : ∀ i : Fin N, b i.castSucc = a i.succ)
    (hmatch : ∀ i : Fin N, x i.succ (a i.succ) = x i.castSucc (b i.castSucc))
    {t : ℝ} (i j : Fin (N + 1)) (hi : t ∈ Icc (a i) (b i))
    (hj : t ∈ Icc (a j) (b j)) : x i t = x j t := by
  suffices h : ∀ j i, i ≤ j → t ∈ Icc (a i) (b i) → t ∈ Icc (a j) (b j) → x i t = x j t by
    rcases le_total i j with hij | hji
    · exact h j i hij hi hj
    · exact (h i j hji hj hi).symm
  intro j
  induction j using Fin.induction with
  | zero =>
      intro i hij _ _
      have : i = 0 := le_antisymm hij (Fin.zero_le i)
      subst i
      rfl
  | succ k ih =>
      intro i hij hi hj
      by_cases he : i = k.succ
      · rw [he]
      have hik : i ≤ k.castSucc := by
        have hh := lt_of_le_of_ne hij he
        change i.val ≤ k.val
        change i.val < k.val + 1 at hh
        omega
      have htk : t ≤ b k.castSucc := hi.2.trans (hb hik)
      have ht : t = a k.succ := le_antisymm (htk.trans_eq (hjoin k)) hj.1
      have hak : a k.castSucc ≤ t := by
        rcases eq_or_lt_of_le hik with h | h
        · rw [← h]; exact hi.1
        · have hk0 : 0 < k.val := by
            have : i.val < k.val := h
            omega
          let m : Fin N := ⟨k.val - 1, by omega⟩
          have hm : m.succ = k.castSucc := by ext; simp [m]; omega
          have hmk : m.castSucc ≤ k.castSucc := by
            change k.val - 1 ≤ k.val
            omega
          rw [← hm, ← hjoin m]
          exact (hb hmk).trans ((hjoin k).trans_le hj.1)
      calc
        x i t = x k.castSucc t :=
          ih i hik hi ⟨hak, htk⟩
        _ = x k.succ t := by rw [ht, ← hjoin k, ← hmatch k, hjoin k]

/-- Integrable increments on the segments give the primitive from the initial time. -/
private theorem integral_from_start {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Fin (N + 1) → ℝ} {z g : ℝ → E}
    (hab : ∀ i, a i ≤ b i) (hjoin : ∀ i : Fin N, b i.castSucc = a i.succ)
    (hstep : ∀ i t, t ∈ Icc (a i) (b i) →
      IntervalIntegrable g volume (a i) t ∧ (∫ s in a i..t, g s) = z t - z (a i))
    (i : Fin (N + 1)) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
    IntervalIntegrable g volume (a 0) t ∧ (∫ s in a 0..t, g s) = z t - z (a 0) := by
  have append {u v : ℝ}
      (hu : IntervalIntegrable g volume (a 0) u ∧ (∫ s in a 0..u, g s) = z u - z (a 0))
      (hv : IntervalIntegrable g volume u v ∧ (∫ s in u..v, g s) = z v - z u) :
      IntervalIntegrable g volume (a 0) v ∧ (∫ s in a 0..v, g s) = z v - z (a 0) := by
    refine ⟨hu.1.trans hv.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hu.1 hv.1, hu.2, hv.2]
    abel
  have hstart (i : Fin (N + 1)) :
      IntervalIntegrable g volume (a 0) (a i) ∧
        (∫ s in a 0..a i, g s) = z (a i) - z (a 0) := by
    induction i using Fin.induction with
    | zero => simp
    | succ k ih =>
        rw [← hjoin k]
        exact append ih (hstep k.castSucc _ ⟨hab _, le_rfl⟩)
  exact append (hstart i) (hstep i t ht)

@[expose] public section

/-- **Gluing the flow segments of a hybrid execution.** Let `tr` be a hybrid trajectory
(`ControlTheory.Hybrid.Trajectory`) over a finite hybrid time set with intervals `Iᵢ`,
`i = 0, …, N`, indexed by `Fin (N + 1)` through `slot`. Write `τᵢ` for the start of `Iᵢ` and
`xᵢ` for the continuous-state curve `tr.state` of segment `i`. Assume every interval has a
finite right endpoint `b i`, write `τ'ᵢ = b i`, and assume at least one interval has positive
length. By `ControlTheory.Hybrid.TimeSet.joins`, every interval but the last is closed,
`Iᵢ = [τᵢ, τ'ᵢ]`, and consecutive intervals share endpoints; the last may be right-open or
right-closed, and the statement works on the closed interval `[τᵢ, τ'ᵢ]` in every case.
Let each `xᵢ` be continuously differentiable on `[τᵢ, τ'ᵢ]` with `ẋᵢ(t) = fᵢ(xᵢ(t))` there
(one-sided within `[τᵢ, τ'ᵢ]` at its endpoints) for vector fields `fᵢ` given per segment, and let
consecutive segments match (`xᵢ₊₁(τᵢ₊₁) = xᵢ(τ'ᵢ)`). No continuity of `fᵢ` is assumed: along the
segment `fᵢ ∘ xᵢ = ẋᵢ` is already continuous on `[τᵢ, τ'ᵢ]`. Then the values on the intervals
of positive length glue into a continuous trajectory `z` on `[τ₀, τ'_N]`; with `σ(t)` the index
of the last positive-length interval containing `t`, `z` satisfies the integral equation
`z(t) = z(τ₀) + ∫ f_{σ(s)}(z(s)) ds` over `[τ₀, t]`, hence is Lipschitz and differentiable with
`ż(t) = f_{σ(t)}(z(t))` away from the switching times. At a switching time `τ'ᵢ < τ'_N` that
ends a positive-length interval `i`, `z` has left derivative `fᵢ(xᵢ(τ'ᵢ))` and right derivative
`fⱼ(xⱼ(τⱼ))` for the next positive-length interval `j`. The total elapsed time telescopes, and
the positive-length intervals cover `[τ₀, τ'_N]` with overlaps only at endpoints. The modes of
`tr` play no role: the fields are supplied per segment. The setting with every interval closed
and continuous vector fields is a special case.

Source: J. Lygeros, *Lecture Notes on Hybrid Systems*, ENSIETA, 2004,
`https://people.eecs.berkeley.edu/~sastry/ee291e/lygeros.pdf`, Definitions
3.2 (hybrid time sets) and 3.3 (hybrid trajectories); the gluing statement
is proved on the ATLAS page from the matching condition and the
fundamental theorem of calculus. -/
theorem hybrid_execution_gluing
    {Q : Type*} {n N : ℕ} (tr : ControlTheory.Hybrid.Trajectory Q n N)
    (f : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : Fin (N + 1) → ℝ) :
    let slot (k : Fin (N + 1)) : {i : ℕ // (i : WithTop ℕ) ≤ N} :=
      ⟨k.val, WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp k.isLt)⟩
    let τ (k : Fin (N + 1)) : ℝ := (tr.time.interval (slot k)).start
    let x (k : Fin (N + 1)) : ℝ → EuclideanSpace ℝ (Fin n) := tr.state (slot k)
    (∀ i, (tr.time.interval (slot i)).stop = b i) →
    (∃ i, τ i < b i) →
    (∀ i, ContDiffOn ℝ 1 (x i) (Icc (τ i) (b i))) →
    (∀ i, ∀ t ∈ Icc (τ i) (b i), HasDerivWithinAt (x i) (f i (x i t)) (Icc (τ i) (b i)) t) →
    (∀ i : Fin N, x i.succ (τ i.succ) = x i.castSucc (b i.castSucc)) →
    (b (Fin.last N) - τ 0 = ∑ i, (b i - τ i)) ∧
    (∀ t ∈ Icc (τ 0) (b (Fin.last N)), ∃ i, τ i < b i ∧ t ∈ Icc (τ i) (b i)) ∧
    (∀ i j, τ i < b i → τ j < b j → i ≠ j →
      ∀ t ∈ Icc (τ i) (b i) ∩ Icc (τ j) (b j),
        (t = τ i ∨ t = b i) ∧ (t = τ j ∨ t = b j)) ∧
    ∃ z : ℝ → EuclideanSpace ℝ (Fin n), ∃ σ : ℝ → Fin (N + 1),
      (∀ i, τ i < b i → ∀ t ∈ Icc (τ i) (b i), z t = x i t) ∧
      (∀ t ∈ Icc (τ 0) (b (Fin.last N)),
        τ (σ t) < b (σ t) ∧ t ∈ Icc (τ (σ t)) (b (σ t)) ∧
        ∀ i, τ i < b i → t ∈ Icc (τ i) (b i) → i ≤ σ t) ∧
      ContinuousOn z (Icc (τ 0) (b (Fin.last N))) ∧
      (∀ t ∈ Icc (τ 0) (b (Fin.last N)),
        z t = z (τ 0) + ∫ s in (τ 0)..t, f (σ s) (z s)) ∧
      (∃ C : NNReal, LipschitzOnWith C z (Icc (τ 0) (b (Fin.last N)))) ∧
      (∀ t ∈ Ioo (τ 0) (b (Fin.last N)), (∀ i, t ≠ b i) →
        DifferentiableAt ℝ z t ∧ deriv z t = f (σ t) (z t)) ∧
      ∀ i, τ i < b i → b i < b (Fin.last N) →
        ∃ j, i < j ∧ τ j < b j ∧ (∀ k, i < k → k < j → ¬ τ k < b k) ∧
          HasDerivWithinAt z (f i (x i (b i))) (Iic (b i)) (b i) ∧
          HasDerivWithinAt z (f j (x j (τ j))) (Ici (b i)) (b i) := by
  classical
  intro slot τ x hclosed hpositive hx hd hmatch
  have hle (i : Fin (N + 1)) : τ i ≤ b i := by
    have hi := (tr.time.interval (slot i)).start_le_stop
    rw [hclosed i] at hi
    exact WithTop.coe_le_coe.mp hi
  have hjoin (i : Fin N) : b i.castSucc = τ i.succ := by
    have hi := (tr.time.joins (slot i.castSucc) (slot i.succ).property).2
    rw [hclosed i.castSucc] at hi
    exact WithTop.coe_injective hi
  have ha : Monotone τ := Fin.monotone_iff_le_succ.mpr fun i =>
    (hle i.castSucc).trans_eq (hjoin i)
  have hb : Monotone b := Fin.monotone_iff_le_succ.mpr fun i =>
    (hjoin i).trans_le (hle i.succ)
  have hbefore {i j : Fin (N + 1)} (hij : i < j) : b i ≤ τ j := by
    let k : Fin N := ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)⟩
    have hk : k.castSucc = i := Fin.ext rfl
    rw [← hk, hjoin k]
    exact ha (Nat.succ_le_of_lt hij)
  have hinglobal (i : Fin (N + 1)) : Icc (τ i) (b i) ⊆ Icc (τ 0) (b (Fin.last N)) :=
    Icc_subset_Icc (ha (Fin.zero_le _)) (hb (Fin.le_last _))
  -- A strict crossing finds the next positive interval, skipping any zero-length ones.
  have hnext (i : Fin (N + 1)) (hi : b i < b (Fin.last N)) :
      ∃ j, i < j ∧ τ j = b i ∧ τ j < b j ∧ ∀ k, i < k → k < j → ¬ τ k < b k := by
    obtain ⟨j, hj, hjb, hmin⟩ := first_stop_above hjoin ((ha (Fin.zero_le i)).trans (hle i)) hi
    have hij : i < j := lt_of_not_ge fun hji => (not_lt_of_ge (hb hji)) hjb
    have hstart : τ j = b i := le_antisymm hj (hbefore hij)
    refine ⟨j, hij, hstart, hstart.trans_lt hjb, ?_⟩
    exact fun k hik hkj => not_lt_of_ge ((hmin k hkj).trans (hbefore hik))
  have hcover (t : ℝ) (ht : t ∈ Icc (τ 0) (b (Fin.last N))) :
      ∃ i, τ i < b i ∧ t ∈ Icc (τ i) (b i) := by
    rcases ht.2.lt_or_eq with ht' | rfl
    · obtain ⟨i, hti, hit, _⟩ := first_stop_above hjoin ht.1 ht'
      exact ⟨i, hti.trans_lt hit, hti, hit.le⟩
    · let s : Finset (Fin (N + 1)) := Finset.univ.filter fun i => τ i < b i
      obtain ⟨k, hk⟩ := hpositive
      have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      let i := s.max' hs
      have hip := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
      have hiend : b (Fin.last N) ≤ b i := by
        by_contra! h
        obtain ⟨j, hij, _, hj, _⟩ := hnext i h
        exact (not_le_of_gt hij)
          (Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
      exact ⟨i, hip, hip.le.trans (hb (Fin.le_last i)), hiend⟩
  have hsep {i j : Fin (N + 1)} {t : ℝ} (hij : i < j)
      (hi : t ∈ Icc (τ i) (b i)) (hj : t ∈ Icc (τ j) (b j)) : t = b i ∧ t = τ j :=
    ⟨le_antisymm hi.2 (le_trans (hbefore hij) hj.1),
      le_antisymm (le_trans hi.2 (hbefore hij)) hj.1⟩
  refine ⟨?_, hcover, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc b, Fin.sum_univ_succ τ]
    simp_rw [hjoin]
    rw [add_comm (τ 0), add_sub_add_left_eq_sub]
  · intro i j _ _ hij t ht
    rcases lt_or_gt_of_ne hij with hij' | hji
    · obtain ⟨hi, hj⟩ := hsep hij' ht.1 ht.2
      exact ⟨Or.inr hi, Or.inl hj⟩
    · obtain ⟨hj, hi⟩ := hsep hji ht.2 ht.1
      exact ⟨Or.inl hi, Or.inr hj⟩
  let active (t : ℝ) : Finset (Fin (N + 1)) :=
    Finset.univ.filter fun i => τ i < b i ∧ t ∈ Icc (τ i) (b i)
  have hactive (t : ℝ) (i : Fin (N + 1)) :
      i ∈ active t ↔ τ i < b i ∧ t ∈ Icc (τ i) (b i) := by simp [active]
  let σ (t : ℝ) : Fin (N + 1) := if h : (active t).Nonempty then (active t).max' h else 0
  have hσ (t : ℝ) (ht : t ∈ Icc (τ 0) (b (Fin.last N))) :
      τ (σ t) < b (σ t) ∧ t ∈ Icc (τ (σ t)) (b (σ t)) ∧
      ∀ i, τ i < b i → t ∈ Icc (τ i) (b i) → i ≤ σ t := by
    obtain ⟨i, hpi, hi⟩ := hcover t ht
    have hne : (active t).Nonempty := ⟨i, (hactive t i).mpr ⟨hpi, hi⟩⟩
    rw [show σ t = (active t).max' hne by simp [σ, hne]]
    obtain ⟨hp, hmem⟩ := (hactive _ _).mp (Finset.max'_mem _ hne)
    exact ⟨hp, hmem, fun j hj hj' => Finset.le_max' _ _ ((hactive _ _).mpr ⟨hj, hj'⟩)⟩
  let z (t : ℝ) := x (σ t) t
  have hagree (i : Fin (N + 1)) {t : ℝ} (ht : t ∈ Icc (τ i) (b i)) : z t = x i t :=
    eq_of_mem_chain hb hjoin hmatch _ _ (hσ t (hinglobal i ht)).2.1 ht
  have hσ_inter (i : Fin (N + 1)) {t : ℝ} (ht : t ∈ Ioo (τ i) (b i)) : σ t = i := by
    have hm : t ∈ Icc (τ i) (b i) := Ioo_subset_Icc_self ht
    have hs := (hσ t (hinglobal i hm)).2.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact ht.1.ne (hsep h hs hm).2.symm
    · exact ht.2.ne (hsep h hm hs).1
  let g (t : ℝ) := f (σ t) (z t)
  have hcont (i : Fin (N + 1)) : ContinuousOn (x i) (Icc (τ i) (b i)) := (hx i).continuousOn
  have hfield (i : Fin (N + 1)) : ContinuousOn (fun s => f i (x i s)) (Icc (τ i) (b i)) := by
    rcases (hle i).lt_or_eq with hlt | heq
    · have hU := uniqueDiffOn_Icc hlt
      refine ((hx i).continuousOn_derivWithin hU le_rfl).congr fun t ht => ?_
      exact ((hd i t ht).derivWithin (hU t ht)).symm
    · rw [heq, Icc_self]
      exact continuousOn_singleton _ _
  have hderivAt (i : Fin (N + 1)) {s : ℝ} (hs : s ∈ Ioo (τ i) (b i)) :
      HasDerivAt (x i) (f i (x i s)) s :=
    (hd i s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hstep (i : Fin (N + 1)) (t : ℝ) (ht : t ∈ Icc (τ i) (b i)) :
      IntervalIntegrable g volume (τ i) t ∧ (∫ s in τ i..t, g s) = z t - z (τ i) := by
    have hsubset : Icc (τ i) t ⊆ Icc (τ i) (b i) := Icc_subset_Icc le_rfl ht.2
    have heq : EqOn g (fun s => f i (x i s)) (Ioo (τ i) t) := by
      intro s hs
      have hsi : s ∈ Ioo (τ i) (b i) := ⟨hs.1, hs.2.trans_le ht.2⟩
      exact show f (σ s) (z s) = f i (x i s) by
        rw [hσ_inter i hsi, hagree i (Ioo_subset_Icc_self hsi)]
    have hint := ((hfield i).mono hsubset).intervalIntegrable_of_Icc ht.1 (μ := volume)
    refine ⟨(intervalIntegrable_congr_uIoo (μ := volume) ?_).2 hint, ?_⟩
    · rwa [uIoo_of_le ht.1]
    · calc
        (∫ s in τ i..t, g s) = ∫ s in τ i..t, f i (x i s) :=
          intervalIntegral.integral_congr_Ioo_of_le ht.1 heq
        _ = x i t - x i (τ i) := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          ((hcont i).mono hsubset) (fun s hs => hderivAt i ⟨hs.1, hs.2.trans_le ht.2⟩) hint
        _ = z t - z (τ i) := by rw [hagree i ht, hagree i ⟨le_rfl, hle i⟩]
  have hprefix (t : ℝ) (ht : t ∈ Icc (τ 0) (b (Fin.last N))) :
      IntervalIntegrable g volume (τ 0) t ∧ (∫ s in τ 0..t, g s) = z t - z (τ 0) :=
    integral_from_start hle hjoin hstep (σ t) t (hσ t ht).2.1
  have hprimitive (t : ℝ) (ht : t ∈ Icc (τ 0) (b (Fin.last N))) :
      z t = z (τ 0) + ∫ s in τ 0..t, g s := by
    rw [(hprefix t ht).2, add_sub_cancel]
  -- A common compact bound on the segment fields bounds the increments of the primitive.
  choose p hp hmax using fun i =>
    isCompact_Icc.exists_isMaxOn ⟨τ i, le_rfl, hle i⟩ (hfield i).norm
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖f i (x i (p i))‖)
    Finset.univ_nonempty
  let K := ‖f j (x j (p j))‖
  have hbound (t : ℝ) (ht : t ∈ Icc (τ 0) (b (Fin.last N))) : ‖g t‖ ≤ K := by
    have hs := (hσ t ht).2.1
    change ‖f (σ t) (z t)‖ ≤ K
    rw [hagree (σ t) hs]
    exact (isMaxOn_iff.mp (hmax (σ t)) t hs).trans (hj _ (Finset.mem_univ _))
  have hdist {u v : ℝ} (hu : u ∈ Icc (τ 0) (b (Fin.last N)))
      (hv : v ∈ Icc (τ 0) (b (Fin.last N))) (huv : u ≤ v) :
      dist (z v) (z u) ≤ K * dist v u := by
    have hiu := (hprefix u hu).1
    have hiv := (hprefix v hv).1
    have hiuv := hiu.symm.trans hiv
    have hdiff : z v - z u = ∫ s in u..v, g s := by
      rw [hprimitive v hv, hprimitive u hu,
        ← intervalIntegral.integral_add_adjacent_intervals hiu hiuv, ← add_assoc,
        add_sub_cancel_left]
    rw [dist_eq_norm, Real.dist_eq, hdiff]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => hbound s ?_
    rw [uIoc_of_le huv] at hs
    exact ⟨hu.1.trans hs.1.le, hs.2.trans hv.2⟩
  have hlip : LipschitzOnWith K.toNNReal z (Icc (τ 0) (b (Fin.last N))) := by
    refine LipschitzOnWith.of_dist_le' fun u hu v hv => ?_
    rcases le_total v u with h | h
    · exact hdist hv hu h
    · rw [dist_comm (z u) (z v), dist_comm u v]
      exact hdist hu hv h
  refine ⟨z, σ, fun i _ _ ht => hagree i ht, hσ, hlip.continuousOn, hprimitive, ⟨_, hlip⟩, ?_, ?_⟩
  · intro t ht hnot
    have hnotstart (i : Fin (N + 1)) : t ≠ τ i := by
      refine Fin.cases ht.1.ne' (fun k => ?_) i
      rw [← hjoin k]
      exact hnot k.castSucc
    have hm := (hσ t (Ioo_subset_Icc_self ht)).2.1
    have hmem := Icc_mem_nhds
      (lt_of_le_of_ne hm.1 (hnotstart _).symm) (lt_of_le_of_ne hm.2 (hnot _))
    have hdz := (hd (σ t) t hm).hasDerivAt hmem |>.congr_of_eventuallyEq
      (Filter.mem_of_superset hmem fun _ hs => hagree (σ t) hs)
    rw [hagree (σ t) hm]
    exact ⟨hdz.differentiableAt, hdz.deriv⟩
  · intro i hi hlast
    obtain ⟨j, hij, hstart, hj, hmin⟩ := hnext i hlast
    have hleft := Icc_mem_nhdsLE hi
    have hright := Icc_mem_nhdsGE hj
    have hi' : b i ∈ Icc (τ i) (b i) := ⟨hi.le, le_rfl⟩
    have hj' : τ j ∈ Icc (τ j) (b j) := ⟨le_rfl, hj.le⟩
    refine ⟨j, hij, hj, hmin, ?_, ?_⟩
    · exact ((hd i _ hi').mono_of_mem_nhdsWithin hleft).congr_of_eventuallyEq
        (Filter.mem_of_superset hleft fun _ hs => hagree i hs) (hagree i hi')
    · rw [← hstart]
      exact ((hd j _ hj').mono_of_mem_nhdsWithin hright).congr_of_eventuallyEq
        (Filter.mem_of_superset hright fun _ hs => hagree j hs) (hagree j hj')

end

end MathlibExt.Analysis.HybridExecutionGluingWanted
