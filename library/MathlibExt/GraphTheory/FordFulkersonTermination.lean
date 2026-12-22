/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Ford–Fulkerson termination on integral capacities

Defines integral capacities and flows, residual walks, directed residual paths, bottleneck
augmentation, and Ford–Fulkerson runs, and proves their bounded termination.

## References

* L. R. Ford Jr. and D. R. Fulkerson, *Flows in Networks*, Princeton University Press, 1962,
  Ch. I, §5–8, `https://doi.org/10.1515/9781400875184`.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.FordFulkersonTermination

open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

/-- Integral nonnegative capacities: every entry is a natural number. -/
def IsIntegralCap {V : Type*} [Fintype V] [DecidableEq V] (cap : V → V → ℝ) : Prop :=
  ∀ u v, ∃ k : ℕ, cap u v = (k : ℝ)

/-- Integral flow: every entry is an integer. -/
def IsIntegralFlow {V : Type*} [Fintype V] [DecidableEq V] (f : V → V → ℝ) : Prop :=
  ∀ u v, ∃ k : ℤ, f u v = (k : ℝ)

/-- Residual step from `u` to `w` for capacities `cap` and flow `f`: `f u w < cap u w` (forward
residual capacity) or `0 < f w u` (backward flow). -/
def IsResidualStep {V : Type*} (cap f : V → V → ℝ) (u w : V) : Prop :=
  f u w < cap u w ∨ 0 < f w u

/-- Residual `s`-`t` walk of length `n`: a vertex sequence `vv` with `vv 0 = s` and `vv n = t` such
that for each `i < n` there is a residual step from `vv i` to `vv (i + 1)`, that is,
`f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1))` or `0 < f (vv (i + 1)) (vv i)`. Vertices may
repeat. -/
def IsResidualPath {V : Type*} (cap : V → V → ℝ) (s t : V) (f : V → V → ℝ)
    (n : ℕ) (vv : ℕ → V) : Prop :=
  vv 0 = s ∧ (∀ i, i < n → IsResidualStep cap f (vv i) (vv (i + 1))) ∧ vv n = t

/-- Directed residual `s`-`t` path: a vertex sequence `vv` of positive length `n` with `vv 0 = s`
and `vv n = t`, and a recorded forward/backward choice `dir` at each step `i < n`. `dir i = true`
selects the forward arc `(vv i, vv (i + 1))` with spare capacity,
`f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1))`; `dir i = false` selects the backward arc
`(vv (i + 1), vv i)` carrying flow, `0 < f (vv (i + 1)) (vv i)`. The vertices `vv 0, …, vv n` are
distinct. -/
def IsDirectedResidualPath {V : Type*} (cap : V → V → ℝ) (s t : V) (f : V → V → ℝ)
    (n : ℕ) (vv : ℕ → V) (dir : ℕ → Bool) : Prop :=
  vv 0 = s ∧ vv n = t ∧ 0 < n ∧
    (∀ i, i < n →
      ((dir i = true ∧ f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1))) ∨
       (dir i = false ∧ 0 < f (vv (i + 1)) (vv i)))) ∧
    (∀ i j, i ≤ n → j ≤ n → vv i = vv j → i = j)

/-- Gap along `(vv, dir)` at index `i`: `cap (vv i) (vv (i + 1)) - f (vv i) (vv (i + 1))` (forward
residual capacity) if `dir i = true`, and `f (vv (i + 1)) (vv i)` (backward flow) if
`dir i = false`. -/
noncomputable def gap {V : Type*} (cap f : V → V → ℝ) (vv : ℕ → V)
    (dir : ℕ → Bool) (i : ℕ) : ℝ :=
  if dir i then cap (vv i) (vv (i + 1)) - f (vv i) (vv (i + 1))
  else f (vv (i + 1)) (vv i)

/-- Bottleneck value: the positive minimum of the gaps along a directed path. -/
def IsBottleneck {V : Type*} (cap f : V → V → ℝ) (n : ℕ) (vv : ℕ → V)
    (dir : ℕ → Bool) (δ : ℝ) : Prop :=
  0 < δ ∧ 0 < n ∧ (∀ i, i < n → δ ≤ gap cap f vv dir i) ∧
    (∃ i, i < n ∧ δ = gap cap f vv dir i)

/-- Augment `f` along `(vv, dir)` of length `n` by `δ`: the value at `(a, b)` is `f a b` plus `δ`
for each index `i < n` with `dir i = true`, `vv i = a` and `vv (i + 1) = b`, minus `δ` for each
index `i < n` with `dir i = false`, `vv i = b` and `vv (i + 1) = a`. So `δ` is added on each forward
arc and subtracted on each backward arc of the path, counted with multiplicity. -/
noncomputable def augment {V : Type*} [DecidableEq V]
    (f : V → V → ℝ) (n : ℕ) (vv : ℕ → V) (dir : ℕ → Bool) (δ : ℝ) : V → V → ℝ :=
  fun a b =>
    f a b
      + ∑ i ∈ Finset.range n,
        (if dir i = true ∧ vv i = a ∧ vv (i + 1) = b then δ else 0)
      - ∑ i ∈ Finset.range n,
        (if dir i = false ∧ vv i = b ∧ vv (i + 1) = a then δ else 0)

/-- One Ford–Fulkerson step: bottleneck augmentation along some simple directed
residual `s`-`t` path. -/
def IsFFStep {V : Type*} [DecidableEq V]
    (cap : V → V → ℝ) (s t : V) (f f' : V → V → ℝ) : Prop :=
  ∃ n vv dir δ, IsDirectedResidualPath cap s t f n vv dir ∧
    IsBottleneck cap f n vv dir δ ∧ f' = augment f n vv dir δ

/-- Ford–Fulkerson run from the zero flow: augment while a residual walk exists,
else stay. -/
def IsFFRun {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s t : V) (fs : ℕ → V → V → ℝ) : Prop :=
  fs 0 = 0 ∧
    ∀ i, ((¬∃ n vv, IsResidualPath cap s t (fs i) n vv) ∧ fs (i + 1) = fs i) ∨
      IsFFStep cap s t (fs i) (fs (i + 1))

private theorem augment_forward {V : Type*} [DecidableEq V]
    (cap f : V → V → ℝ) (s t : V) (n : ℕ) (vv : ℕ → V) (dir : ℕ → Bool) (δ : ℝ)
    (hp : IsDirectedResidualPath cap s t f n vv dir)
    (i : ℕ) (hi : i < n) (hd : dir i = true) :
    augment f n vv dir δ (vv i) (vv (i + 1)) = f (vv i) (vv (i + 1)) + δ := by
  classical
  have hinj := hp.2.2.2.2
  have hf : (∑ j ∈ Finset.range n,
      if dir j = true ∧ vv j = vv i ∧ vv (j + 1) = vv (i + 1) then δ else 0) = δ := by
    rw [Finset.sum_eq_single i]
    · simp [hd]
    · intro j hj hji
      have hne : vv j ≠ vv i := fun h =>
        hji (hinj j i (Nat.le_of_lt (Finset.mem_range.mp hj)) (by omega) h)
      simp [hne]
    · simp [hi]
  have hb : (∑ j ∈ Finset.range n,
      if dir j = false ∧ vv j = vv (i + 1) ∧ vv (j + 1) = vv i then δ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hnot : ¬(dir j = false ∧ vv j = vv (i + 1) ∧ vv (j + 1) = vv i) := by
      rintro ⟨_, h1, h2⟩
      have hji := hinj j (i + 1) (by omega) (by omega) h1
      have hij := hinj (j + 1) i (by omega) (by omega) h2
      omega
    simp [hnot]
  simp only [augment, hf, hb, sub_zero]

private theorem augment_backward {V : Type*} [DecidableEq V]
    (cap f : V → V → ℝ) (s t : V) (n : ℕ) (vv : ℕ → V) (dir : ℕ → Bool) (δ : ℝ)
    (hp : IsDirectedResidualPath cap s t f n vv dir)
    (i : ℕ) (hi : i < n) (hd : dir i = false) :
    augment f n vv dir δ (vv (i + 1)) (vv i) = f (vv (i + 1)) (vv i) - δ := by
  classical
  have hinj := hp.2.2.2.2
  have hb : (∑ j ∈ Finset.range n,
      if dir j = false ∧ vv j = vv i ∧ vv (j + 1) = vv (i + 1) then δ else 0) = δ := by
    rw [Finset.sum_eq_single i]
    · simp [hd]
    · intro j hj hji
      have hne : vv j ≠ vv i := fun h =>
        hji (hinj j i (Nat.le_of_lt (Finset.mem_range.mp hj)) (by omega) h)
      simp [hne]
    · simp [hi]
  have hf : (∑ j ∈ Finset.range n,
      if dir j = true ∧ vv j = vv (i + 1) ∧ vv (j + 1) = vv i then δ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hnot : ¬(dir j = true ∧ vv j = vv (i + 1) ∧ vv (j + 1) = vv i) := by
      rintro ⟨_, h1, h2⟩
      have hji := hinj j (i + 1) (by omega) (by omega) h1
      have hij := hinj (j + 1) i (by omega) (by omega) h2
      omega
    simp [hnot]
  simp only [augment, hf, hb, add_zero]

private theorem augment_untouched {V : Type*} [DecidableEq V]
    (f : V → V → ℝ) (n : ℕ) (vv : ℕ → V) (dir : ℕ → Bool) (δ : ℝ) (a b : V)
    (hf : ¬∃ i, i < n ∧ dir i = true ∧ vv i = a ∧ vv (i + 1) = b)
    (hb : ¬∃ i, i < n ∧ dir i = false ∧ vv i = b ∧ vv (i + 1) = a) :
    augment f n vv dir δ a b = f a b := by
  have h1 : (∑ i ∈ Finset.range n,
      if dir i = true ∧ vv i = a ∧ vv (i + 1) = b then δ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [ite_eq_right (fun h => hf ⟨i, Finset.mem_range.mp hi, h⟩)]
  have h2 : (∑ i ∈ Finset.range n,
      if dir i = false ∧ vv i = b ∧ vv (i + 1) = a then δ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [ite_eq_right (fun h => hb ⟨i, Finset.mem_range.mp hi, h⟩)]
  simp only [augment, h1, h2, add_zero, sub_zero]

private theorem bottleneck_integer {V : Type*} [Fintype V] [DecidableEq V]
    (cap f : V → V → ℝ) (n : ℕ) (vv : ℕ → V) (dir : ℕ → Bool) (δ : ℝ)
    (hc : IsIntegralCap cap) (hf : IsIntegralFlow f)
    (hb : IsBottleneck cap f n vv dir δ) : ∃ d : ℤ, δ = (d : ℝ) ∧ 1 ≤ d := by
  obtain ⟨i, _, heq⟩ := hb.2.2.2
  obtain ⟨c, hc⟩ := hc (vv i) (vv (i + 1))
  obtain ⟨a, ha⟩ := hf (vv i) (vv (i + 1))
  obtain ⟨b, hb'⟩ := hf (vv (i + 1)) (vv i)
  have hd : ∃ d : ℤ, δ = (d : ℝ) := by
    cases hdir : dir i
    · exact ⟨b, by simpa [gap, hdir, hb'] using heq⟩
    · exact ⟨(c : ℤ) - a, by simpa [gap, hdir, hc, ha] using heq⟩
  obtain ⟨d, hd⟩ := hd
  refine ⟨d, hd, ?_⟩
  have : (0 : ℝ) < (d : ℝ) := hd ▸ hb.1
  have : (0 : ℤ) < d := by exact_mod_cast this
  omega

private theorem augmentation_bounds_integral {V : Type*} [Fintype V] [DecidableEq V]
    (cap f : V → V → ℝ) (s t : V) (n : ℕ) (vv : ℕ → V) (dir : ℕ → Bool) (δ : ℝ)
    (hp : IsDirectedResidualPath cap s t f n vv dir)
    (hb : IsBottleneck cap f n vv dir δ)
    (hc : IsIntegralCap cap) (hf : IsFeasibleFlow cap s t f) (hint : IsIntegralFlow f) :
    (∀ a b, 0 ≤ augment f n vv dir δ a b ∧ augment f n vv dir δ a b ≤ cap a b) ∧
      IsIntegralFlow (augment f n vv dir δ) := by
  classical
  obtain ⟨d, hd, _⟩ := bottleneck_integer cap f n vv dir δ hc hint hb
  have hentry : ∀ a b, (0 ≤ augment f n vv dir δ a b ∧
      augment f n vv dir δ a b ≤ cap a b) ∧ ∃ z : ℤ, augment f n vv dir δ a b = (z : ℝ) := by
    intro a b
    obtain ⟨z, hz⟩ := hint a b
    by_cases hfor : ∃ i, i < n ∧ dir i = true ∧ vv i = a ∧ vv (i + 1) = b
    · obtain ⟨i, hi, hdir, ha, hbb⟩ := hfor
      have heq := augment_forward cap f s t n vv dir δ hp i hi hdir
      rw [ha, hbb] at heq
      rw [heq]
      have hg := hb.2.2.1 i hi
      simp only [gap, hdir, ↓reduceIte] at hg
      rw [ha, hbb] at hg
      refine ⟨⟨by linarith [hf.1 a b, hb.1], by linarith⟩, z + d, ?_⟩
      simp [hz, hd]
    · by_cases hback : ∃ i, i < n ∧ dir i = false ∧ vv i = b ∧ vv (i + 1) = a
      · obtain ⟨i, hi, hdir, hbb, ha⟩ := hback
        have heq := augment_backward cap f s t n vv dir δ hp i hi hdir
        rw [ha, hbb] at heq
        rw [heq]
        have hg := hb.2.2.1 i hi
        simp only [gap, hdir, Bool.false_eq_true, ↓reduceIte] at hg
        rw [ha, hbb] at hg
        refine ⟨⟨by linarith, by linarith [hf.2.1 a b, hb.1]⟩, z - d, ?_⟩
        simp [hz, hd]
      · rw [augment_untouched f n vv dir δ a b hfor hback]
        exact ⟨⟨hf.1 a b, hf.2.1 a b⟩, z, hz⟩
  exact ⟨fun a b => (hentry a b).1, fun a b => (hentry a b).2⟩

private theorem augmentation_balance {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → V → ℝ) (n : ℕ) (vv : ℕ → V) (dir : ℕ → Bool) (δ : ℝ) (a : V) :
    flowValue a (augment f n vv dir δ) = flowValue a f +
      (if vv 0 = a then δ else 0) - (if vv n = a then δ else 0) := by
  classical
  let A := fun i => if dir i = true ∧ vv i = a then δ else (0 : ℝ)
  let B := fun i => if dir i = false ∧ vv (i + 1) = a then δ else (0 : ℝ)
  let C := fun i => if dir i = true ∧ vv (i + 1) = a then δ else (0 : ℝ)
  let D := fun i => if dir i = false ∧ vv i = a then δ else (0 : ℝ)
  have hA : ∀ i, (∑ b : V,
      if dir i = true ∧ vv i = a ∧ vv (i + 1) = b then δ else 0) = A i := by
    intro i
    by_cases h : dir i = true ∧ vv i = a
    · simp [A, h.1, h.2]
    · have hh : ∀ b, ¬(dir i = true ∧ vv i = a ∧ vv (i + 1) = b) := fun _ h' => h ⟨h'.1, h'.2.1⟩
      simp [A, h, hh]
  have hB : ∀ i, (∑ b : V,
      if dir i = false ∧ vv i = b ∧ vv (i + 1) = a then δ else 0) = B i := by
    intro i
    by_cases h : dir i = false ∧ vv (i + 1) = a
    · simp [B, h.1, h.2]
    · have hh : ∀ b, ¬(dir i = false ∧ vv i = b ∧ vv (i + 1) = a) := fun _ h' => h ⟨h'.1, h'.2.2⟩
      simp [B, h, hh]
  have hC : ∀ i, (∑ b : V,
      if dir i = true ∧ vv i = b ∧ vv (i + 1) = a then δ else 0) = C i := by
    intro i
    by_cases h : dir i = true ∧ vv (i + 1) = a
    · simp [C, h.1, h.2]
    · have hh : ∀ b, ¬(dir i = true ∧ vv i = b ∧ vv (i + 1) = a) := fun _ h' => h ⟨h'.1, h'.2.2⟩
      simp [C, h, hh]
  have hD : ∀ i, (∑ b : V,
      if dir i = false ∧ vv i = a ∧ vv (i + 1) = b then δ else 0) = D i := by
    intro i
    by_cases h : dir i = false ∧ vv i = a
    · simp [D, h.1, h.2]
    · have hh : ∀ b, ¬(dir i = false ∧ vv i = a ∧ vv (i + 1) = b) := fun _ h' => h ⟨h'.1, h'.2.1⟩
      simp [D, h, hh]
  have hout : (∑ b : V, augment f n vv dir δ a b) = (∑ b : V, f a b) +
      (∑ i ∈ Finset.range n, A i) - ∑ i ∈ Finset.range n, B i := by
    simp only [augment, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range n)]
    simp_rw [hA, hB]
  have hin : (∑ b : V, augment f n vv dir δ b a) = (∑ b : V, f b a) +
      (∑ i ∈ Finset.range n, C i) - ∑ i ∈ Finset.range n, D i := by
    simp only [augment, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range n)]
    simp_rw [hC, hD]
  have hterm : ∀ i, A i - B i - C i + D i =
      (if vv i = a then δ else 0) - (if vv (i + 1) = a then δ else 0) := by
    intro i
    cases hd : dir i <;> by_cases h0 : vv i = a <;> by_cases h1 : vv (i + 1) = a <;>
      simp [A, B, C, D, hd, h0, h1]
  have htel : (∑ i ∈ Finset.range n, (A i - B i - C i + D i)) =
      (if vv 0 = a then δ else 0) - (if vv n = a then δ else 0) := by
    simp_rw [hterm]
    have h := Finset.sum_range_sub (fun i => if vv i = a then δ else (0 : ℝ)) n
    simp only [Finset.sum_sub_distrib] at h ⊢
    linarith
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at htel
  unfold flowValue
  rw [hout, hin]
  linarith

private theorem ffstep_invariants {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s t : V) (hst : s ≠ t) (hc : IsIntegralCap cap)
    (f f' : V → V → ℝ) (hf : IsFeasibleFlow cap s t f) (hi : IsIntegralFlow f)
    (hstep : IsFFStep cap s t f f') :
    IsFeasibleFlow cap s t f' ∧ IsIntegralFlow f' ∧
      ∃ d : ℕ, 1 ≤ d ∧ flowValue s f' = flowValue s f + (d : ℝ) := by
  obtain ⟨n, vv, dir, δ, hp, hb, rfl⟩ := hstep
  obtain ⟨hbound, hint⟩ := augmentation_bounds_integral cap f s t n vv dir δ hp hb hc hf hi
  refine ⟨⟨fun a b => (hbound a b).1, fun a b => (hbound a b).2, ?_⟩, hint, ?_⟩
  · intro a hs ht
    have h := augmentation_balance f n vv dir δ a
    have h0 : vv 0 ≠ a := by rw [hp.1]; exact Ne.symm hs
    have hn : vv n ≠ a := by rw [hp.2.1]; exact Ne.symm ht
    simp only [h0, hn, ↓reduceIte, add_zero, sub_zero] at h
    unfold flowValue at h
    rw [hf.2.2 a hs ht] at h
    linarith
  · obtain ⟨d, hd, hpos⟩ := bottleneck_integer cap f n vv dir δ hc hi hb
    refine ⟨d.toNat, by omega, ?_⟩
    have hnat : (d.toNat : ℝ) = (d : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ d)
    have h := augmentation_balance f n vv dir δ s
    simpa [hp.1, hp.2.1, Ne.symm hst, hd, hnat] using h

private theorem run_invariants {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s t : V) (hst : s ≠ t)
    (hc0 : ∀ u v, 0 ≤ cap u v) (hc : IsIntegralCap cap)
    (fs : ℕ → V → V → ℝ) (hr : IsFFRun cap s t fs) (i : ℕ) :
    IsFeasibleFlow cap s t (fs i) ∧ IsIntegralFlow (fs i) ∧
      ∃ m : ℕ, flowValue s (fs i) = (m : ℝ) := by
  induction i with
  | zero =>
    rw [hr.1]
    refine ⟨⟨fun _ _ => le_refl 0, hc0, fun _ _ _ => by simp⟩, ?_, 0, ?_⟩
    · exact fun _ _ => ⟨0, by simp⟩
    · simp [flowValue]
  | succ i ih =>
    rcases hr.2 i with hstay | hstep
    · simpa only [hstay.2] using ih
    · obtain ⟨hf, hi, d, _, hd⟩ :=
        ffstep_invariants cap s t hst hc (fs i) (fs (i + 1)) ih.1 ih.2.1 hstep
      obtain ⟨m, hm⟩ := ih.2.2
      exact ⟨hf, hi, m + d, by simpa [hm] using hd⟩

private theorem terminal_cut {V : Type*} [Fintype V] [DecidableEq V]
    (cap f : V → V → ℝ) (s t : V) (hf : IsFeasibleFlow cap s t f)
    (hn : ¬∃ n vv, IsResidualPath cap s t f n vv) :
    ∃ S : Finset V, IsSTCut s t S ∧ flowValue s f = cutCapacity cap S := by
  classical
  let S := Finset.univ.filter (Relation.ReflTransGen (IsResidualStep cap f) s)
  have hs : s ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hwalk : ∀ {b}, Relation.ReflTransGen (IsResidualStep cap f) s b →
      ∃ n vv, IsResidualPath cap s b f n vv := by
    intro b hreach
    induction hreach with
    | refl => exact ⟨0, fun _ => s, rfl, fun _ h => by omega, rfl⟩
    | @tail b c hreach hedge ih =>
      obtain ⟨n, vv, h0, hstep, hend⟩ := ih
      refine ⟨n + 1, fun i => if i ≤ n then vv i else c, ?_, ?_, ?_⟩
      · simpa using h0
      · intro i hi
        by_cases hin : i < n
        · simpa only [ite_eq_left (by omega : i ≤ n),
            ite_eq_left (by omega : i + 1 ≤ n)] using hstep i hin
        · have heq : i = n := by omega
          subst i
          simpa [hend] using hedge
      · simp
  have ht : t ∉ S := by
    intro ht
    have hreach : Relation.ReflTransGen (IsResidualStep cap f) s t := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using ht
    exact hn (hwalk hreach)
  have hsat : ∀ u ∈ S, ∀ v ∈ Finset.univ \ S, f u v = cap u v ∧ f v u = 0 := by
    intro u hu v hv
    have huR : Relation.ReflTransGen (IsResidualStep cap f) s u := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hu
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    have hno : ¬IsResidualStep cap f u v := by
      intro h
      apply hvS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact huR.tail h
    have h1 : ¬f u v < cap u v := fun h => hno (Or.inl h)
    have h2 : ¬0 < f v u := fun h => hno (Or.inr h)
    exact ⟨le_antisymm (hf.2.1 u v) (le_of_not_gt h1), le_antisymm (le_of_not_gt h2) (hf.1 v u)⟩
  refine ⟨S, ⟨hs, ht⟩, ?_⟩
  rw [cutFlow_eq s t f hf.2.2 S hs ht]
  have hout : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f u v) = cutCapacity cap S := by
    apply Finset.sum_congr rfl
    intro u hu
    exact Finset.sum_congr rfl fun v hv => (hsat u hu v hv).1
  have hin : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f v u) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    exact Finset.sum_eq_zero fun v hv => (hsat u hu v hv).2
  rw [hout, hin, sub_zero]

private theorem run_stays {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s t : V) (fs : ℕ → V → V → ℝ)
    (hr : IsFFRun cap s t fs) (k : ℕ)
    (hn : ¬∃ n vv, IsResidualPath cap s t (fs k) n vv) :
    ∀ j, k ≤ j → fs j = fs k := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rcases hr.2 j with hstay | hstep
    · exact hstay.2.trans ih
    · obtain ⟨n, vv, dir, δ, hp, _, _⟩ := hstep
      apply False.elim
      apply hn
      rw [← ih]
      refine ⟨n, vv, hp.1, ?_, hp.2.1⟩
      intro i hi
      rcases hp.2.2.2.1 i hi with hfor | hback
      · exact Or.inl hfor.2
      · exact Or.inr hback.2

private theorem run_reaches_terminal {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s t : V) (hst : s ≠ t)
    (hc0 : ∀ u v, 0 ≤ cap u v) (hc : IsIntegralCap cap)
    (fs : ℕ → V → V → ℝ) (hr : IsFFRun cap s t fs) (B : ℕ)
    (hbound : ∀ i, flowValue s (fs i) ≤ (B : ℝ)) :
    ∃ k, k ≤ B ∧ ¬∃ n vv, IsResidualPath cap s t (fs k) n vv := by
  classical
  by_contra h
  have hactive : ∀ i, i ≤ B → ∃ n vv, IsResidualPath cap s t (fs i) n vv := by
    intro i hi
    by_contra hn
    exact h ⟨i, hi, hn⟩
  have hlower : ∀ i, i ≤ B + 1 → (i : ℝ) ≤ flowValue s (fs i) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [hr.1, flowValue]
    | succ i ih =>
      intro hi
      have hiB : i ≤ B := by omega
      rcases hr.2 i with hstay | hstep
      · exact False.elim (hstay.1 (hactive i hiB))
      · have hinv := run_invariants cap s t hst hc0 hc fs hr i
        obtain ⟨_, _, d, hd, heq⟩ :=
          ffstep_invariants cap s t hst hc (fs i) (fs (i + 1)) hinv.1 hinv.2.1 hstep
        have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hiR := ih (by omega)
        simp only [Nat.cast_add, Nat.cast_one]
        linarith
  have hlo := hlower (B + 1) (le_refl _)
  have hhi := hbound (B + 1)
  simp only [Nat.cast_add, Nat.cast_one] at hlo
  linarith

/-- Ford–Fulkerson terminates on integral capacities: let `V` be a finite vertex type, `s ≠ t`
(so `V` has at least two vertices), and `cap : V → V → ℝ` a capacity function whose values are
natural numbers (hence nonnegative).
There is a natural number `Fstar` such that every Ford–Fulkerson run `fs` from the zero flow
(`IsFFRun`: augment by the bottleneck along some simple directed residual `s`-`t` path while a
residual `s`-`t` walk exists, else stay) reaches, at some index `k ≤ Fstar`, a feasible integral
flow `fs k` of value `Fstar` whose value is at least that of every feasible flow, with no residual
`s`-`t` walk, and with `fs j = fs k` for every `j ≥ k`. Capacities and flows are functions on all
ordered pairs of vertices, as in `IsFeasibleFlow` and `flowValue`. Source: L. R. Ford Jr. and D. R.
Fulkerson, *Flows in Networks*, Princeton University Press, 1962, Ch. I, §5–8,
`https://doi.org/10.1515/9781400875184`. At least two vertices and nonnegative capacities follow
from `s ≠ t` and integrality, so they are derived here rather than assumed. -/
public theorem ford_fulkerson_terminates_integral
    {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s t : V)
    (hst : s ≠ t)
    (hcap_int : IsIntegralCap cap) :
    ∃ Fstar : ℕ,
      ∀ fs : ℕ → V → V → ℝ, IsFFRun cap s t fs →
        ∃ k, k ≤ Fstar ∧
          IsFeasibleFlow cap s t (fs k) ∧
          IsIntegralFlow (fs k) ∧
          flowValue s (fs k) = (Fstar : ℝ) ∧
          (∀ f' : V → V → ℝ, IsFeasibleFlow cap s t f' → flowValue s f' ≤ flowValue s (fs k)) ∧
          (¬∃ n vv, IsResidualPath cap s t (fs k) n vv) ∧
          (∀ j, k ≤ j → fs j = fs k)
    := by
  classical
  -- Natural-number capacities are nonnegative.
  have hcap_nonneg : ∀ u v, 0 ≤ cap u v := fun u v => by
    obtain ⟨k, hk⟩ := hcap_int u v
    rw [hk]
    exact k.cast_nonneg
  obtain ⟨f, hf, hmax, _, S, hS, hcut⟩ := max_flow_min_cut cap hcap_nonneg s t hst
  let c : V → V → ℕ := fun u v => Classical.choose (hcap_int u v)
  have hc : ∀ u v, cap u v = (c u v : ℝ) := fun u v => Classical.choose_spec (hcap_int u v)
  let Fstar : ℕ := ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, c u v
  have hF : (Fstar : ℝ) = flowValue s f := by
    rw [hcut]
    simp [Fstar, cutCapacity, hc]
  refine ⟨Fstar, ?_⟩
  intro fs hr
  have hinv := run_invariants cap s t hst hcap_nonneg hcap_int fs hr
  have hbound : ∀ i, flowValue s (fs i) ≤ (Fstar : ℝ) := by
    intro i
    rw [hF]
    exact hmax (fs i) (hinv i).1
  obtain ⟨k, hk, hn⟩ := run_reaches_terminal cap s t hst hcap_nonneg hcap_int fs hr Fstar hbound
  obtain ⟨T, hT, hterm⟩ := terminal_cut cap (fs k) s t (hinv k).1 hn
  have heq : flowValue s (fs k) = (Fstar : ℝ) := by
    apply le_antisymm (hbound k)
    rw [hF, hterm]
    exact flowValue_le_cutCapacity cap s t f hf T hT
  refine ⟨k, hk, (hinv k).1, (hinv k).2.1, heq, ?_, hn, run_stays cap s t fs hr k hn⟩
  intro f' hf'
  rw [hterm]
  exact flowValue_le_cutCapacity cap s t f' hf' T hT

end MathlibExt.GraphTheory.FordFulkersonTermination
