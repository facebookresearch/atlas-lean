/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.ApollonianCirclePacking
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Apollonian circle packings: circle counting

This file proves the circle-counting theorem of Kontorovich and Oh (*Apollonian circle packings and
closed horospheres on hyperbolic 3-manifolds*, J. Amer. Math. Soc. 24 (2011), arXiv:0811.2236v5,
Theorem 1.1): in a bounded Apollonian packing the number of circles of curvature at most `T` is
asymptotic to `c · T^α`, where `α` is the Hausdorff dimension of the residual set.

## Main results

* `MathlibExt.Geometry.ApollonianCirclePackingWanted.kontorovich_oh_circle_count`: for a Descartes
  configuration `C₀` whose circle `C₀ e` has the other three circles internally tangent to it, the
  quotient `N_P(T) / T^α` tends to a positive constant as `T → ∞`.

## Proof outline

The proof is elementary; it does not follow the published argument through closed horospheres.
A triangle of mutually tangent circles is encoded by the three pairwise sums of their vectors and
the vector of the dual circle. Filling the triangle replaces it by three smaller ones, and these
three steps are linear, so the circles filling a triangle are indexed by words in three letters.
The critical exponent of the sum of `d ^ (-s)` over the curvatures `d` is at least `10 / 9`. A
normalized limit of these sums at that exponent is a positive harmonic function on triangles, and
comparing the counting function with it along long runs of one letter gives the asymptotics.
Nested dual discs show that the exponent is the Hausdorff dimension of the residual set. A
triangle that uses the bounding circle reaches the range of these estimates after finitely many
steps, and the swaps of configurations match the steps of the tree.

Source: A. Kontorovich and H. Oh, *Apollonian circle packings and closed horospheres on
hyperbolic 3-manifolds*, J. Amer. Math. Soc. 24 (2011), 603–648, arXiv:0811.2236v5, Theorem 1.1
(not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Geometry.ApollonianCirclePackingWanted

open Filter Topology MathlibExt.Geometry.Euclidean.ApollonianCirclePacking
open scoped ENNReal

section Tree

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private def ch (i : Fin 3) (x : (Fin 3 → E) × E) : (Fin 3 → E) × E :=
  (fun j => if j = i then x.1 i else x.1 j + x.1 i + (2 : ℝ) • x.2, x.2 + x.1 i)

private noncomputable def dd (x : (Fin 3 → E) × E) : E :=
  (1 / 2 : ℝ) • (x.1 0 + x.1 1 + x.1 2) + (2 : ℝ) • x.2

private def act : List (Fin 3) → (Fin 3 → E) × E → (Fin 3 → E) × E
  | [], x => x
  | i :: w, x => act w (ch i x)

private theorem act_append (u v : List (Fin 3)) (x : (Fin 3 → E) × E) :
    act (u ++ v) x = act v (act u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih => exact ih _

private theorem ch_smul (i : Fin 3) (t : ℝ) (x : (Fin 3 → E) × E) :
    ch i (t • x) = t • ch i x := by
  refine Prod.ext (funext fun j => ?_) ?_
  · by_cases h : j = i
    · simp [ch, h]
    · simp only [ch, h, ite_false, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
      module
  · simp [ch]

private theorem act_smul (w : List (Fin 3)) (t : ℝ) (x : (Fin 3 → E) × E) :
    act w (t • x) = t • act w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i u ih => simp only [act, ch_smul, ih]

private theorem dd_smul (t : ℝ) (x : (Fin 3 → E) × E) : dd (t • x) = t • dd x := by
  simp only [dd, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
  module

private theorem dd_ch (i : Fin 3) (x : (Fin 3 → E) × E) :
    dd (ch i x) = dd x + (3 : ℝ) • x.1 i + (2 : ℝ) • x.2 := by
  fin_cases i <;> simp [ch, dd] <;> module

end Tree

private theorem tsum_list (f : List (Fin 3) → ℝ≥0∞) :
    ∑' w, f w = f [] + ∑ i, ∑' w, f (i :: w) := by
  let e : Unit ⊕ (Fin 3 × List (Fin 3)) ≃ List (Fin 3) :=
    { toFun := Sum.elim (fun _ => []) (fun q => q.1 :: q.2)
      invFun := fun l => match l with
        | [] => Sum.inl ()
        | i :: w => Sum.inr (i, w)
      left_inv := by rintro (_ | ⟨i, w⟩) <;> rfl
      right_inv := by rintro (_ | ⟨i, w⟩) <;> rfl }
  have h : ∑' q : Fin 3 × List (Fin 3), f (e (Sum.inr q)) = ∑' i, ∑' w, f (i :: w) :=
    tsum_prod (f := fun (i : Fin 3) (w : List (Fin 3)) => f (i :: w))
  rw [← e.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable, h,
      tsum_fintype]
  simp [e]

private noncomputable def TT (f : (Fin 3 → ℝ) × ℝ → ℝ≥0∞) (x : (Fin 3 → ℝ) × ℝ) : ℝ≥0∞ :=
  ∑' w, f (act w x)

private theorem TT_rec (f : (Fin 3 → ℝ) × ℝ → ℝ≥0∞) (x : (Fin 3 → ℝ) × ℝ) :
    TT f x = f x + ∑ i, TT f (ch i x) := by
  rw [TT, tsum_list]
  rfl

private def Lv {M : Type*} [AddCommMonoid M] (f : (Fin 3 → ℝ) × ℝ → M) :
    ℕ → (Fin 3 → ℝ) × ℝ → M
  | 0, x => f x
  | n + 1, x => ∑ i, Lv f n (ch i x)

private theorem sum_Lv_eq (f : (Fin 3 → ℝ) × ℝ → ℝ≥0∞) (n : ℕ) (x : (Fin 3 → ℝ) × ℝ) :
    ∑ k ∈ Finset.range n, Lv f k x
      = ∑' w : List (Fin 3), if w.length < n then f (act w x) else 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', tsum_list]
    simp only [Lv, List.length_nil, Nat.zero_lt_succ, ite_true, List.length_cons,
      Nat.add_lt_add_iff_right, act]
    rw [Finset.sum_comm, add_comm]
    simp only [ih]

private theorem TT_eq_tsum_Lv (f : (Fin 3 → ℝ) × ℝ → ℝ≥0∞) (x : (Fin 3 → ℝ) × ℝ) :
    TT f x = ∑' n, Lv f n x := by
  apply le_antisymm
  · rw [TT, tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have h : ∑ w ∈ s, f (act w x)
        ≤ ∑' w : List (Fin 3), if w.length < s.sup List.length + 1 then f (act w x) else 0 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun w hw => ?_)) (sum_le_tsum s)
      rw [ite_eq_left (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hw))]
    rw [← sum_Lv_eq] at h
    exact h.trans (sum_le_tsum _)
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n => ?_
    rw [sum_Lv_eq]
    refine tsum_le_tsum fun w => ?_
    split_ifs <;> simp

/-- potential principle -/
private theorem TT_le {S : (Fin 3 → ℝ) × ℝ → Prop} (hS : ∀ x, S x → ∀ i, S (ch i x))
    {f G : (Fin 3 → ℝ) × ℝ → ℝ≥0∞} (h : ∀ x, S x → f x + ∑ i, G (ch i x) ≤ G x)
    {x : (Fin 3 → ℝ) × ℝ} (hx : S x) : TT f x ≤ G x := by
  have key : ∀ n x, S x → ∑ k ∈ Finset.range n, Lv f k x ≤ G x := by
    intro n
    induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      rw [Finset.sum_range_succ']
      simp only [Lv]
      rw [Finset.sum_comm, add_comm]
      refine le_trans ?_ (h x hx)
      gcongr with i
      exact ih _ (hS x hx i)
  rw [TT_eq_tsum_Lv, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => key n x hx

private theorem TT_eq_sum_add (f : (Fin 3 → ℝ) × ℝ → ℝ≥0∞) (n : ℕ) (x : (Fin 3 → ℝ) × ℝ) :
    TT f x = ∑ k ∈ Finset.range n, Lv f k x + Lv (TT f) n x := by
  induction n generalizing x with
  | zero => simp [Lv]
  | succ n ih =>
    rw [Finset.sum_range_succ', TT_rec]
    simp only [Lv]
    rw [Finset.sum_comm, add_comm (∑ i, _) (f x), add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ih _

private theorem Lv_TT_tendsto (f : (Fin 3 → ℝ) × ℝ → ℝ≥0∞) (x : (Fin 3 → ℝ) × ℝ)
    (h : TT f x ≠ ∞) : Tendsto (fun n => Lv (TT f) n x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∑ k ∈ Finset.range n, Lv f k x) atTop (𝓝 (TT f x)) := by
    rw [TT_eq_tsum_Lv]
    exact ENNReal.tendsto_nat_tsum _
  have h2 : ∀ n, Lv (TT f) n x = TT f x - ∑ k ∈ Finset.range n, Lv f k x := by
    intro n
    have h3 : ∑ k ∈ Finset.range n, Lv f k x ≠ ∞ :=
      ne_top_of_le_ne_top h (by rw [TT_eq_sum_add f n x]; exact le_self_add)
    conv_rhs => rw [TT_eq_sum_add f n x]
    rw [ENNReal.add_sub_cancel_left h3]
  simp only [h2]
  have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := TT f x) (f := atTop)) h1 (Or.inl h)
  simpa using this

private theorem Lv_mono {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {S : (Fin 3 → ℝ) × ℝ → Prop} (hS : ∀ x, S x → ∀ i, S (ch i x))
    {f g : (Fin 3 → ℝ) × ℝ → M} (h : ∀ x, S x → f x ≤ g x) (n : ℕ)
    {x : (Fin 3 → ℝ) × ℝ} (hx : S x) : Lv f n x ≤ Lv g n x := by
  induction n generalizing x with
  | zero => exact h x hx
  | succ n ih => exact Finset.sum_le_sum fun i _ => ih (hS x hx i)

private abbrev RS := (Fin 3 → ℝ) × ℝ

private def Dm (x : RS) : Prop :=
  (∀ i, 0 < x.1 i) ∧ 0 < x.2 ∧ ∀ i, 3 * x.1 i ≤ 2 * (x.1 0 + x.1 1 + x.1 2)

private def Cen (x : RS) : Prop := (∀ i, dd x ≤ 36 * x.1 i) ∧ dd x ≤ 36 * x.2

private def ee : RS := (![1, 2, 1], 1)

private theorem dd_real (x : RS) : dd x = (x.1 0 + x.1 1 + x.1 2) / 2 + 2 * x.2 := by
  simp only [dd, smul_eq_mul]
  ring

private theorem ch_snd (i : Fin 3) (x : RS) : (ch i x).2 = x.2 + x.1 i := rfl

private theorem ch_self (i : Fin 3) (x : RS) : (ch i x).1 i = x.1 i := by
  simp [ch]

private theorem ch_ne {i j : Fin 3} (h : j ≠ i) (x : RS) :
    (ch i x).1 j = x.1 j + x.1 i + 2 * x.2 := by
  simp [ch, h]

private theorem dd_ch_real (i : Fin 3) (x : RS) : dd (ch i x) = dd x + 3 * x.1 i + 2 * x.2 := by
  rw [dd_ch]
  simp only [smul_eq_mul]

private theorem Dm.ch {x : RS} (h : Dm x) (i : Fin 3) : Dm (ch i x) := by
  obtain ⟨h1, h2, h3⟩ := h
  have a0 := h1 0
  have a1 := h1 1
  have a2 := h1 2
  have b0 := h3 0
  have b1 := h3 1
  have b2 := h3 2
  refine ⟨fun j => ?_, ?_, fun j => ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [ch_self]
      exact h1 _
    · rw [ch_ne hj]
      linarith [h1 i, h1 j]
  · rw [ch_snd]
    linarith [h1 i]
  · fin_cases i <;> fin_cases j <;>
      simp [ApollonianCirclePackingWanted.ch] <;> linarith

private theorem Dm.act {x : RS} (h : Dm x) (w : List (Fin 3)) : Dm (act w x) := by
  induction w generalizing x with
  | nil => exact h
  | cons i w ih => exact ih (h.ch i)

private theorem Dm.smul {x : RS} (h : Dm x) {t : ℝ} (ht : 0 < t) : Dm (t • x) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i => mul_pos ht (h1 i), mul_pos ht h2, fun i => ?_⟩
  have := mul_le_mul_of_nonneg_left (h3 i) ht.le
  simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  linarith

private theorem Dm_ee : Dm ee := by
  refine ⟨fun i => ?_, by simp [ee], fun i => ?_⟩ <;> fin_cases i <;> norm_num [ee]

private theorem dd_ee : dd ee = 4 := by
  rw [dd_real]
  norm_num [ee]

private theorem Dm.dd_pos {x : RS} (h : Dm x) : 0 < dd x := by
  rw [dd_real]
  linarith [h.1 0, h.1 1, h.1 2, h.2.1]

private theorem Dm.le_dd {x : RS} (h : Dm x) (i : Fin 3) : x.1 i ≤ 2 * dd x := by
  rw [dd_real]
  have a0 := h.1 0
  have a1 := h.1 1
  have a2 := h.1 2
  have a3 := h.2.1
  fin_cases i <;> simp <;> linarith

private theorem Dm.snd_le {x : RS} (h : Dm x) : 2 * x.2 ≤ dd x := by
  rw [dd_real]
  linarith [h.1 0, h.1 1, h.1 2]

private theorem Dm.dd_ch_le {x : RS} (h : Dm x) (i : Fin 3) : dd (ApollonianCirclePackingWanted.ch
    i x) ≤ 8 * dd x := by
  rw [dd_ch_real]
  linarith [h.le_dd i, h.snd_le]

private theorem Dm.dd_lt_ch {x : RS} (h : Dm x) (i : Fin 3) : dd x < dd
    (ApollonianCirclePackingWanted.ch i x) := by
  rw [dd_ch_real]
  linarith [h.1 i, h.2.1]

private theorem dd_ch_le_ne {x : RS} (h : Dm x) {i j : Fin 3} (hij : j ≠ i) :
    2 * dd (ch i x) ≤ 9 * (ch i x).1 j := by
  rw [dd_ch_real, ch_ne hij, dd_real]
  have a0 := h.1 0
  have a1 := h.1 1
  have a2 := h.1 2
  have a3 := h.2.1
  have b0 := h.2.2 0
  have b1 := h.2.2 1
  have b2 := h.2.2 2
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

private theorem Cen_ch_ch {x : RS} (h : Dm x) {i j : Fin 3} (hij : j ≠ i) :
    Cen (ch j (ch i x)) := by
  have hy := h.ch i
  have h1 := dd_ch_le_ne h hij
  have h2 : dd (ch j (ch i x)) ≤ 8 * dd (ch i x) := hy.dd_ch_le j
  have h3 : dd (ch j (ch i x)) ≤ 36 * (ch i x).1 j := by linarith
  refine ⟨fun l => ?_, ?_⟩
  · by_cases hl : l = j
    · subst hl
      rwa [ch_self]
    · rw [ch_ne hl (ch i x)]
      linarith [hy.1 l, hy.2.1]
  · rw [ch_snd]
    linarith [hy.2.1]

private theorem ch_mono (i : Fin 3) {x y : RS} (h : x ≤ y) : ch i x ≤ ch i y := by
  have h1 : ∀ i, x.1 i ≤ y.1 i := h.1
  have h2 : x.2 ≤ y.2 := h.2
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [ch_self, ch_self]
      exact h1 _
    · rw [ch_ne hj, ch_ne hj]
      linarith [h1 i, h1 j]
  · rw [ch_snd, ch_snd]
    linarith [h1 i]

private theorem act_mono (w : List (Fin 3)) {x y : RS} (h : x ≤ y) : act w x ≤ act w y := by
  induction w generalizing x y with
  | nil => exact h
  | cons i w ih => exact ih (ch_mono i h)

private theorem dd_mono {x y : RS} (h : x ≤ y) : dd x ≤ dd y := by
  have h1 : ∀ i, x.1 i ≤ y.1 i := h.1
  have h2 : x.2 ≤ y.2 := h.2
  rw [dd_real, dd_real]
  linarith [h1 0, h1 1, h1 2]

private theorem Dm.le_smul_ee {x : RS} (h : Dm x) : x ≤ (2 * dd x) • ee := by
  have h0 := h.dd_pos
  refine ⟨fun i => ?_, ?_⟩
  · have := h.le_dd i
    fin_cases i <;> simp [ee] at this ⊢ <;> linarith
  · have := h.snd_le
    simp [ee]
    linarith

private theorem Cen.smul_ee_le {x : RS} (h : Cen x) (h0 : 0 < dd x) :
    (dd x / 72) • ee ≤ x := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i => ?_, ?_⟩
  · have := h1 i
    fin_cases i <;> simp [ee] at this ⊢ <;> linarith
  · simp [ee]
    linarith

private noncomputable def Pw (s : ℝ) (x : RS) : ℝ≥0∞ := ENNReal.ofReal (dd x ^ (-s))

private theorem TT_Pw_anti (s : ℝ) (hs : 0 ≤ s) {x y : RS} (hx : Dm x) (h : x ≤ y) :
    TT (Pw s) y ≤ TT (Pw s) x := by
  refine tsum_le_tsum fun w => ENNReal.ofReal_le_ofReal ?_
  exact Real.rpow_le_rpow_of_nonpos (hx.act w).dd_pos (dd_mono (act_mono w h)) (by linarith)

private theorem TT_Pw_smul (s : ℝ) {t : ℝ} (ht : 0 < t) {x : RS} (hx : Dm x) :
    TT (Pw s) (t • x) = ENNReal.ofReal (t ^ (-s)) * TT (Pw s) x := by
  rw [TT, TT, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [Pw, Pw, act_smul, dd_smul, smul_eq_mul, Real.mul_rpow ht.le (hx.act w).dd_pos.le,
    ENNReal.ofReal_mul (by positivity)]

private theorem TT_Pw_le_of_Cen (s : ℝ) (hs : 0 ≤ s) {x : RS} (hx : Dm x) (hc : Cen x) :
    TT (Pw s) x ≤ ENNReal.ofReal ((dd x / 72) ^ (-s)) * TT (Pw s) ee := by
  have h0 := hx.dd_pos
  rw [← TT_Pw_smul s (by positivity) Dm_ee]
  exact TT_Pw_anti s hs (Dm_ee.smul (by positivity)) (hc.smul_ee_le h0)

private theorem le_TT_Pw (s : ℝ) (hs : 0 ≤ s) {x : RS} (hx : Dm x) :
    ENNReal.ofReal ((2 * dd x) ^ (-s)) * TT (Pw s) ee ≤ TT (Pw s) x := by
  have h0 := hx.dd_pos
  rw [← TT_Pw_smul s (by positivity) Dm_ee]
  exact TT_Pw_anti s hs hx hx.le_smul_ee

private theorem TT_Pw_three (x : RS) (hx : Dm x) : TT (Pw 3) x ≠ ∞ := by
  let G : RS → ℝ≥0∞ := fun x => ENNReal.ofReal (32 / (x.1 0 * x.1 1 * x.1 2))
  refine ne_top_of_le_ne_top (b := G x) ENNReal.ofReal_ne_top (TT_le (S := Dm) (fun x h i => h.ch
      i) ?_ hx)
  intro x hx
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have hs := hx.2.1
  have hd := hx.dd_pos
  have key : 1 / dd x ^ 3 + (32 / (x.1 0 * (x.1 1 + x.1 0 + 2 * x.2) * (x.1 2 + x.1 0 + 2 * x.2))
      + 32 / ((x.1 0 + x.1 1 + 2 * x.2) * x.1 1 * (x.1 2 + x.1 1 + 2 * x.2))
      + 32 / ((x.1 0 + x.1 2 + 2 * x.2) * (x.1 1 + x.1 2 + 2 * x.2) * x.1 2))
      ≤ 32 / (x.1 0 * x.1 1 * x.1 2) := by
    rw [dd_real]
    generalize x.1 0 = p at *
    generalize x.1 1 = q at *
    generalize x.1 2 = r at *
    generalize x.2 = s at *
    have aux : ∀ p u v u' v' : ℝ, 0 < p → 0 < u → 0 < v → u ≤ u' → v ≤ v' →
        32 / (p * u' * v') ≤ 32 / (p * u * v) := by
      intro p u v u' v' hp hu hv h1 h2
      have := hu.trans_le h1
      have := hv.trans_le h2
      gcongr
    have e1 : 32 / (p * (q + p + 2 * s) * (r + p + 2 * s)) ≤ 32 / (p * (q + p) * (r + p)) :=
      aux _ _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have e2 : 32 / ((p + q + 2 * s) * q * (r + q + 2 * s)) ≤ 32 / ((p + q) * q * (r + q)) := by
      rw [mul_comm (p + q + 2 * s), mul_comm (p + q)]
      exact aux _ _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have e3 : 32 / ((p + r + 2 * s) * (q + r + 2 * s) * r) ≤ 32 / ((p + r) * (q + r) * r) := by
      rw [mul_comm _ r, mul_comm _ r, ← mul_assoc, ← mul_assoc]
      exact aux _ _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have e4 : 1 / ((p + q + r) / 2 + 2 * s) ^ 3 ≤ 64 / ((p + q) * (q + r) * (r + p)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have u1 : p + q ≤ 2 * ((p + q + r) / 2 + 2 * s) := by linarith
      have u2 : q + r ≤ 2 * ((p + q + r) / 2 + 2 * s) := by linarith
      have u3 : r + p ≤ 2 * ((p + q + r) / 2 + 2 * s) := by linarith
      have hD : 0 < (p + q + r) / 2 + 2 * s := by positivity
      calc 1 * ((p + q) * (q + r) * (r + p))
          ≤ 1 * ((2 * ((p + q + r) / 2 + 2 * s)) * (2 * ((p + q + r) / 2 + 2 * s))
            * (2 * ((p + q + r) / 2 + 2 * s))) := by gcongr
        _ ≤ 64 * ((p + q + r) / 2 + 2 * s) ^ 3 := by nlinarith [pow_pos hD 3]
    have e5 : 64 / ((p + q) * (q + r) * (r + p)) + (32 / (p * (q + p) * (r + p))
        + 32 / ((p + q) * q * (r + q)) + 32 / ((p + r) * (q + r) * r)) = 32 / (p * q * r) := by
      field_simp
      ring
    linarith
  have hD : dd x ^ (-(3:ℝ)) = 1 / dd x ^ 3 := by
    rw [Real.rpow_neg hd.le, one_div]
    norm_cast
  rw [Fin.sum_univ_three, Pw, hD, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
  · refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) key)
    simp [ch]
  all_goals
    have d0 := hx.ch 0
    have d1 := hx.ch 1
    have d2 := hx.ch 2
    have := d0.1 0; have := d0.1 1; have := d0.1 2
    have := d1.1 0; have := d1.1 1; have := d1.1 2
    have := d2.1 0; have := d2.1 1; have := d2.1 2
    positivity

private def KK (x : RS) : Prop :=
  Dm x ∧ 4 * x.2 ^ 2 + x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2
      = 2 * (x.1 0 * x.1 1 + x.1 1 * x.1 2 + x.1 2 * x.1 0) ∧
    ∀ i, 2 * x.1 i ≤ x.1 0 + x.1 1 + x.1 2 + x.2

private theorem KK.ch {x : RS} (h : KK x) (i : Fin 3) : KK (ch i x) := by
  obtain ⟨h1, h2, h3⟩ := h
  have b0 := h3 0
  have b1 := h3 1
  have b2 := h3 2
  have a3 := h1.2.1
  refine ⟨h1.ch i, ?_, fun j => ?_⟩
  · fin_cases i <;> simp [ApollonianCirclePackingWanted.ch] <;> linear_combination h2
  · fin_cases i <;> fin_cases j <;> simp [ApollonianCirclePackingWanted.ch] <;>
      linarith [h1.1 0, h1.1 1, h1.1 2]

private theorem KK_ee : KK ee := by
  refine ⟨Dm_ee, by norm_num [ee], fun i => ?_⟩
  fin_cases i <;> norm_num [ee]

private def KS (x : RS) : Prop := KK x ∧ ∀ i, 2 * x.1 i ≤ x.1 0 + x.1 1 + x.1 2

private theorem KS.ch {x : RS} (h : KS x) (i : Fin 3) : KS (ch i x) := by
  obtain ⟨h0, h3⟩ := h
  have h1 := h0.1
  have b0 := h3 0
  have b1 := h3 1
  have b2 := h3 2
  have a3 := h1.2.1
  refine ⟨h0.ch i, fun j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [ApollonianCirclePackingWanted.ch] <;>
    linarith [h1.1 0, h1.1 1, h1.1 2]

private theorem KS_ee : KS ee := by
  refine ⟨KK_ee, fun i => ?_⟩
  fin_cases i <;> norm_num [ee]

private def rp (i : Fin 3) (k : ℕ) (x : RS) : RS := act (List.replicate k i) x

private theorem rp_zero (i : Fin 3) (x : RS) : rp i 0 x = x := rfl

private theorem rp_succ (i : Fin 3) (k : ℕ) (x : RS) : rp i (k + 1) x = rp i k (ch i x) := rfl

private theorem rp_succ' (i : Fin 3) (k : ℕ) (x : RS) : rp i (k + 1) x = ch i (rp i k x) := by
  rw [rp, List.replicate_succ', act_append]
  rfl

private theorem rp_snd (i : Fin 3) (k : ℕ) (x : RS) : (rp i k x).2 = x.2 + k * x.1 i := by
  induction k generalizing x with
  | zero => simp [rp_zero]
  | succ k ih =>
    rw [rp_succ, ih, ch_snd, ch_self]
    push_cast
    ring

private theorem rp_self (i : Fin 3) (k : ℕ) (x : RS) : (rp i k x).1 i = x.1 i := by
  induction k generalizing x with
  | zero => simp [rp_zero]
  | succ k ih => rw [rp_succ, ih, ch_self]

private theorem rp_ne {i j : Fin 3} (h : j ≠ i) (k : ℕ) (x : RS) :
    (rp i k x).1 j = x.1 j + 2 * k * x.2 + k ^ 2 * x.1 i := by
  induction k generalizing x with
  | zero => simp [rp_zero]
  | succ k ih =>
    rw [rp_succ, ih, ch_snd, ch_self, ch_ne h]
    push_cast
    ring

private theorem dd_rp (i : Fin 3) (k : ℕ) (x : RS) :
    dd (rp i k x) = dd x + 2 * k * x.2 + k ^ 2 * x.1 i + 2 * k * x.1 i := by
  induction k generalizing x with
  | zero => simp [rp_zero]
  | succ k ih =>
    rw [rp_succ, ih, dd_ch_real, ch_snd, ch_self]
    push_cast
    ring

private theorem Dm.rp {x : RS} (h : Dm x) (i : Fin 3) (k : ℕ) : Dm (rp i k x) := h.act _

private theorem KK.exists_min {y : RS} (h : KK y) :
    ∃ i, y.1 i * dd y ≤ 7 * y.2 ^ 2 ∧ 2 * y.1 i ≤ 3 * y.2 := by
  have aux : ∀ p q r s : ℝ, 0 < p → 0 < s → p ≤ q → q ≤ r → r ≤ p + q + s →
      4 * s ^ 2 + p ^ 2 + q ^ 2 + r ^ 2 = 2 * (p * q + q * r + r * p) → 3 * p ^ 2 ≤ 5 * s ^ 2 := by
    intro p q r s hp hs h1 h2 h4 h5
    obtain ⟨C, hC⟩ : ∃ C, C = (p + q - r) / 2 := ⟨_, rfl⟩
    have c1 : p ^ 2 - C ^ 2 ≤ s ^ 2 := by
      have : s ^ 2 - (p ^ 2 - C ^ 2) = (q - p) * p := by rw [hC]; linear_combination h5 / 4
      nlinarith [mul_nonneg (sub_nonneg.2 h1) hp.le]
    have c2 : 4 * C ^ 2 ≤ p ^ 2 + s ^ 2 := by
      rcases le_total 0 C with h | h
      · nlinarith [sq_nonneg s]
      · nlinarith [sq_nonneg p]
    linarith
  have key : ∀ p q r s : ℝ, 0 < p → 0 < q → 0 < r → 0 < s → p ≤ q → p ≤ r → q ≤ p + r + s →
      r ≤ p + q + s → 4 * s ^ 2 + p ^ 2 + q ^ 2 + r ^ 2 = 2 * (p * q + q * r + r * p) →
      p * ((p + q + r) / 2 + 2 * s) ≤ 7 * s ^ 2 ∧ 2 * p ≤ 3 * s := by
    intro p q r s hp hq hr hs h1 h2 h3 h4 h5
    have c1 : 3 * p ^ 2 ≤ 5 * s ^ 2 := by
      rcases le_total q r with h | h
      · exact aux p q r s hp hs h1 h h4 h5
      · exact aux p r q s hp hs h2 h (by linarith) (by linarith)
    have c2 : p ≤ 13 / 10 * s := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith [sq_nonneg s]
    have c3 : (q + r - p) / 2 * p ≤ s ^ 2 + p * s / 2 + s ^ 2 / 4 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4)]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right c2 hs.le]
    · linarith
  obtain ⟨h1, h2, h3⟩ := h
  have b0 := h3 0
  have b1 := h3 1
  have b2 := h3 2
  have a0 := h1.1 0
  have a1 := h1.1 1
  have a2 := h1.1 2
  have a3 := h1.2.1
  rw [dd_real]
  rcases le_total (y.1 0) (y.1 1) with h01 | h01 <;> rcases le_total (y.1 1) (y.1 2) with h12 | h12
  · refine ⟨0, key _ _ _ _ a0 a1 a2 a3 h01 (h01.trans h12) ?_ ?_ h2⟩ <;> linarith
  · rcases le_total (y.1 0) (y.1 2) with h02 | h02
    · refine ⟨0, key _ _ _ _ a0 a1 a2 a3 h01 h02 ?_ ?_ h2⟩ <;> linarith
    · refine ⟨2, ?_⟩
      have := key _ _ _ _ a2 a0 a1 a3 h02 h12 (by linarith) (by linarith) (by linarith)
      exact ⟨by linarith [this.1], this.2⟩
  · refine ⟨1, ?_⟩
    have := key _ _ _ _ a1 a2 a0 a3 h12 h01 (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith [this.1], this.2⟩
  · refine ⟨2, ?_⟩
    have := key _ _ _ _ a2 a0 a1 a3 (h12.trans h01) h12 (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith [this.1], this.2⟩

private theorem KK.exists_rp_le {y : RS} (h : KK y) :
    ∃ i, (∀ k : ℕ, k * y.2 ≤ dd y → dd (rp i k y) ≤ 13 * dd y) ∧
      ∀ j ≠ i, dd y ≤ 7 * y.1 j := by
  obtain ⟨i, h1, h2⟩ := h.exists_min
  refine ⟨i, fun k hk => ?_, fun j hj => ?_⟩
  swap
  · have h4 : y.2 ^ 2 ≤ y.1 i * y.1 j := by
      have h5 := h.2.1
      fin_cases i <;> fin_cases j <;> simp at hj ⊢ <;>
        nlinarith [sq_nonneg (y.1 0 + y.1 1 - y.1 2), sq_nonneg (y.1 1 + y.1 2 - y.1 0),
          sq_nonneg (y.1 0 + y.1 2 - y.1 1)]
    refine le_of_mul_le_mul_left ?_ (h.1.1 i)
    linarith
  have hd := h.1.dd_pos
  have hs := h.1.2.1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : (k : ℝ) ^ 2 * y.1 i ≤ 7 * dd y := by
    have e2 : ((k : ℝ) * y.2) ^ 2 ≤ dd y ^ 2 := by gcongr
    have e3 : ((k : ℝ) ^ 2 * y.1 i) * dd y ≤ (7 * dd y) * dd y := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (k : ℝ))]
    exact le_of_mul_le_mul_right e3 hd
  rw [dd_rp]
  nlinarith [mul_le_mul_of_nonneg_left h2 hk0]

private theorem sum_rp_le (f : RS → ℝ≥0∞) (i : Fin 3) (n : ℕ) (y : RS) :
    ∑ k ∈ Finset.range n, f (rp i k y) ≤ TT f y := by
  have hinj : Function.Injective fun k : ℕ => List.replicate k i := fun a b hab => by
    simpa using congrArg List.length hab
  exact (sum_le_tsum _).trans
    (tsum_comp_le_tsum_of_injective hinj fun w => f (act w y))

private theorem KK.le_TT {y : RS} (h : KK y) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (dd y / y.2 * (13 * dd y) ^ (-s)) ≤ TT (Pw s) y := by
  obtain ⟨i, hi, -⟩ := h.exists_rp_le
  have hd := h.1.dd_pos
  have hs2 := h.1.2.1
  refine le_trans ?_ (sum_rp_le (Pw s) i (⌊dd y / y.2⌋₊ + 1) y)
  have h1 : ∀ k ∈ Finset.range (⌊dd y / y.2⌋₊ + 1),
      ENNReal.ofReal ((13 * dd y) ^ (-s)) ≤ Pw s (rp i k y) := by
    intro k hk
    refine ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (h.1.rp i k).dd_pos (hi k ?_) (by linarith))
    have h2 : (k : ℝ) ≤ dd y / y.2 :=
      (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans
        (Nat.floor_le (by positivity))
    rwa [le_div_iff₀ hs2] at h2
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  exact (Nat.lt_floor_add_one _).le

private theorem KS.gain {x : RS} (h : KS x) :
    1 / x.2 + 1 / dd x ≤ ∑ i, 1 / (x.2 + x.1 i) := by
  obtain ⟨⟨h1, h2, -⟩, h3⟩ := h
  have a0 := h1.1 0
  have a1 := h1.1 1
  have a2 := h1.1 2
  have a3 := h1.2.1
  have b0 := h3 0
  have b1 := h3 1
  have b2 := h3 2
  rw [dd_real, Fin.sum_univ_three]
  generalize x.1 0 = p at *
  generalize x.1 1 = q at *
  generalize x.1 2 = r at *
  generalize x.2 = s at *
  have k1 : 0 ≤ ((p + q + r) / 2 - p) * ((p + q + r) / 2 - q) * ((p + q + r) / 2 - r) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hD : 0 < (p + q + r) / 2 + 2 * s := by positivity
  rw [← sub_nonneg]
  have e : 1 / (s + p) + 1 / (s + q) + 1 / (s + r) - (1 / s + 1 / ((p + q + r) / 2 + 2 * s))
      = (s ^ 3 * ((p + q + r) / 2 + 2 * s)
          + (((p + q + r) / 2 - p) * ((p + q + r) / 2 - q) * ((p + q + r) / 2 - r))
            * ((p + q + r) / 2 + 3 * s))
        / (s * (s + p) * (s + q) * (s + r) * ((p + q + r) / 2 + 2 * s)) := by
    rw [eq_div_iff (by positivity)]
    field_simp
    have h4 : s ^ 2 = (2 * (p * q + q * r + r * p) - p ^ 2 - q ^ 2 - r ^ 2) / 4 := by linarith
    linear_combination (16 * s ^ 2 + 24 * (p + q + r) * s + 4 * (p + q + r) ^ 2) * h4
  rw [e]
  positivity

private noncomputable def Ps (x : RS) : ℝ≥0∞ := ENNReal.ofReal (dd x ^ (-(1 / 9) : ℝ) / x.2)

private theorem KS.sub {x : RS} (h : KS x) : Ps x ≤ ∑ i, Ps (ApollonianCirclePackingWanted.ch i
    x) := by
  have hd := h.1.1.dd_pos
  have hs := h.1.1.2.1
  have key : ∀ i, dd x ^ (-(1 / 9) : ℝ) * (1 / (x.2 + x.1 i) - 1 / 3 / dd x)
      ≤ dd (ApollonianCirclePackingWanted.ch i x) ^ (-(1 / 9) : ℝ) /
          (ApollonianCirclePackingWanted.ch i x).2 := by
    intro i
    have hp := h.1.1.1 i
    rw [ch_snd, dd_ch_real]
    set u := (3 * x.1 i + 2 * x.2) / dd x with hu
    have hu0 : 0 ≤ u := by positivity
    have e1 : dd x + 3 * x.1 i + 2 * x.2 = dd x * (1 + u) := by
      rw [hu]
      field_simp
      ring
    have e2 : (1 + u) ^ (1 / 9 : ℝ) ≤ 1 + 1 / 9 * u :=
      rpow_one_add_le_one_add_mul_self (by linarith) (by norm_num) (by norm_num)
    have e3 : 1 - 1 / 9 * u ≤ (1 + u) ^ (-(1 / 9) : ℝ) := by
      have h5 : 0 < (1 + u) ^ (1 / 9 : ℝ) := by positivity
      rw [Real.rpow_neg (by linarith), ← one_div, le_div_iff₀ h5]
      rcases le_total (1 - 1 / 9 * u) 0 with h6 | h6
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left e2 h6, sq_nonneg u]
    rw [e1, Real.mul_rpow hd.le (by linarith), mul_div_assoc]
    gcongr
    have e4 : 1 / 9 * u / (x.2 + x.1 i) ≤ 1 / 3 / dd x := by
      rw [hu, div_le_div_iff₀ (by positivity) hd]
      field_simp
      linarith
    calc 1 / (x.2 + x.1 i) - 1 / 3 / dd x
        ≤ 1 / (x.2 + x.1 i) - 1 / 9 * u / (x.2 + x.1 i) := by linarith
      _ = (1 - 1 / 9 * u) / (x.2 + x.1 i) := by ring
      _ ≤ _ := by gcongr
  unfold Ps
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Finset.sum_le_sum fun i _ => key i))
    rw [← Finset.mul_sum, div_eq_mul_one_div]
    gcongr
    rw [Finset.sum_sub_distrib]
    have := h.gain
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e : ((3 : ℕ) : ℝ) * (1 / 3 / dd x) = 1 / dd x := by
      push_cast
      ring
    linarith
  · intro i _
    have := (h.1.1.ch i).dd_pos
    have := (h.1.1.ch i).2.1
    positivity

private theorem TT_ten_ninths : TT (Pw (10 / 9)) ee = ∞ := by
  by_contra hfin
  have h1 : ∀ n, ∀ x, KS x → Ps x ≤ Lv Ps n x := by
    intro n
    induction n with
    | zero => intro x _; exact le_rfl
    | succ n ih => exact fun x hx => hx.sub.trans (Finset.sum_le_sum fun i _ => ih _ (hx.ch i))
  have h2 : ∀ x, KS x → Ps x ≤ ENNReal.ofReal (13 ^ (10 / 9 : ℝ)) * TT (Pw (10 / 9)) x := by
    intro x hx
    have hd := hx.1.1.dd_pos
    have hs := hx.1.1.2.1
    refine le_trans ?_ (mul_le_mul_right (hx.1.le_TT (by norm_num : (0 : ℝ) ≤ 10 / 9)) _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) hd.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 13)]
    have e : dd x ^ (-(1 / 9) : ℝ) = dd x * dd x ^ (-(10 / 9) : ℝ) := by
      rw [← Real.rpow_one_add' hd.le (by norm_num)]
      norm_num
    rw [e]
    field_simp
  have h3 := Lv_TT_tendsto (Pw (10 / 9)) ee hfin
  have h4 : ∀ n, Ps ee ≤ ENNReal.ofReal (13 ^ (10 / 9 : ℝ)) * Lv (TT (Pw (10 / 9))) n ee := by
    intro n
    refine (h1 n ee KS_ee).trans ?_
    have h5 : ∀ n x, Lv (fun x => ENNReal.ofReal (13 ^ (10 / 9 : ℝ)) * TT (Pw (10 / 9)) x) n x
        = ENNReal.ofReal (13 ^ (10 / 9 : ℝ)) * Lv (TT (Pw (10 / 9))) n x := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; simp only [Lv, ih, Finset.mul_sum]
    rw [← h5]
    exact Lv_mono (S := KS) (fun x hx i => hx.ch i) h2 n KS_ee
  have h6 := ge_of_tendsto' (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (13 ^ (10 / 9 : ℝ))) h3
    (Or.inr ENNReal.ofReal_ne_top)) h4
  rw [mul_zero, nonpos_iff_eq_zero, Ps, ENNReal.ofReal_eq_zero, dd_ee] at h6
  have : (0 : ℝ) < 4 ^ (-(1 / 9) : ℝ) / ee.2 := by
    have := Dm_ee.2.1
    positivity
  linarith

private theorem rpow_step {s u v : ℝ} (hs : 1 < s) (hu : 0 < u) (hv : 0 < v) :
    (s - 1) * (v - u) * v ^ (-s) ≤ u ^ (1 - s) - v ^ (1 - s) := by
  have ht : 0 < u / v := by positivity
  have h1 : 1 + (s - 1) * (1 - u / v) ≤ (u / v) ^ (1 - s) := by
    rw [Real.rpow_def_of_pos ht]
    have h2 := Real.add_one_le_exp (Real.log (u / v) * (1 - s))
    have h3 := Real.log_le_sub_one_of_pos ht
    nlinarith
  have h4 : u ^ (1 - s) = v ^ (1 - s) * (u / v) ^ (1 - s) := by
    rw [← Real.mul_rpow hv.le ht.le]
    congr 1
    field_simp
  have h5 : v ^ (1 - s) = v * v ^ (-s) := by
    rw [sub_eq_add_neg, Real.rpow_add hv, Real.rpow_one]
  have h6 : 0 < v ^ (-s) := by positivity
  rw [h4]
  have h7 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ v ^ (1 - s))
  have h8 : v ^ (1 - s) * (1 + (s - 1) * (1 - u / v))
      = v ^ (1 - s) + (s - 1) * (v - u) * v ^ (-s) := by
    rw [h5]
    field_simp
  linarith

private theorem tsum_rpow_le {s D δ : ℝ} (hs : 1 < s) (hD : 0 < D) (hδ : 0 < δ) :
    ∑' k : ℕ, ENNReal.ofReal ((D + (k + 1) * δ) ^ (-s))
      ≤ ENNReal.ofReal (D ^ (1 - s) / ((s - 1) * δ)) := by
  have hs1 : 0 < s - 1 := by linarith
  have key : ∀ n : ℕ, ∑ k ∈ Finset.range n, (D + ((k : ℝ) + 1) * δ) ^ (-s)
      ≤ (D ^ (1 - s) - (D + n * δ) ^ (1 - s)) / ((s - 1) * δ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := rpow_step hs (u := D + n * δ) (v := D + (n + 1) * δ) (by positivity) (by positivity)
      have h2 : (D + ((n : ℝ) + 1) * δ) ^ (-s)
          ≤ ((D + n * δ) ^ (1 - s) - (D + (n + 1) * δ) ^ (1 - s)) / ((s - 1) * δ) := by
        rw [le_div_iff₀ (by positivity)]
        calc _ = (s - 1) * (D + (n + 1) * δ - (D + n * δ)) * (D + (n + 1) * δ) ^ (-s) := by ring
          _ ≤ _ := h
      push_cast
      calc _ ≤ _ := add_le_add ih h2
        _ = _ := by ring
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ((key n).trans ?_)
  gcongr
  have : 0 ≤ (D + n * δ) ^ (1 - s) := by positivity
  linarith

private theorem TT_le_run (f : RS → ℝ≥0∞) (i : Fin 3) (x : RS) :
    TT f x ≤ ∑' k : ℕ, (f (rp i k x) + ∑ j ∈ Finset.univ.erase i, TT f (ch j (rp i k x))) := by
  have key : ∀ N x, ∑ k ∈ Finset.range N, Lv f k x
      ≤ ∑' k : ℕ, (f (rp i k x) + ∑ j ∈ Finset.univ.erase i, TT f (ch j (rp i k x))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro x
      rw [Finset.sum_range_succ', tsum_eq_zero_add' CompleteLattice.summable]
      simp only [Lv, rp_zero, rp_succ]
      have e1 : ∑ k ∈ Finset.range N, ∑ j, Lv f k (ch j x) = ∑ k ∈ Finset.range N, Lv f k (ch i x)
          + ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.range N, Lv f k (ch j x) := by
        rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [e1]
      calc _ = (f x + ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.range N, Lv f k (ch j x))
            + ∑ k ∈ Finset.range N, Lv f k (ch i x) := by ring
        _ ≤ _ := by
          gcongr with j hj
          · rw [TT_eq_tsum_Lv]
            exact sum_le_tsum _
          · exact ih _
  rw [TT_eq_tsum_Lv, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => key n x

private theorem TT_ch_le {s : ℝ} (hs : 1 < s) {x : RS} (hx : Dm x) (i : Fin 3) :
    TT (Pw s) (ch i x) ≤ ENNReal.ofReal
      (3 * 72 ^ s * (dd x ^ (1 - s) / ((s - 1) * (3 * x.1 i + 2 * x.2)))) * TT (Pw s) ee := by
  have hd := hx.dd_pos
  have hp := hx.1 i
  have hs2 := hx.2.1
  have hδ : 0 < 3 * x.1 i + 2 * x.2 := by positivity
  have h1 : ∀ k : ℕ, Pw s (rp i k (ch i x))
      + ∑ j ∈ Finset.univ.erase i, TT (Pw s) (ch j (rp i k (ch i x)))
      ≤ ENNReal.ofReal (3 * 72 ^ s) * TT (Pw s) ee
        * ENNReal.ofReal ((dd x + (k + 1) * (3 * x.1 i + 2 * x.2)) ^ (-s)) := by
    intro k
    set y := rp i k (ch i x) with hy
    have hyD : Dm y := (hx.ch i).rp i k
    have hyd := hyD.dd_pos
    have h2 : dd x + (k + 1) * (3 * x.1 i + 2 * x.2) ≤ dd y := by
      have : y = rp i (k + 1) x := rfl
      rw [this, dd_rp]
      push_cast
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [mul_nonneg hk hp.le, mul_nonneg (mul_nonneg hk hk) hp.le]
    have h3 : dd y ^ (-s) ≤ (dd x + (k + 1) * (3 * x.1 i + 2 * x.2)) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
    have h72 : (0 : ℝ) < 72 ^ s := by positivity
    have h4 : Pw s y ≤ ENNReal.ofReal (72 ^ s * dd y ^ (-s)) * TT (Pw s) ee := by
      have h5 : ENNReal.ofReal (4 ^ (-s)) ≤ TT (Pw s) ee := by
        rw [TT_rec, Pw, dd_ee]
        exact le_self_add
      refine le_trans ?_ (mul_le_mul_right h5 _)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h6 : (1 : ℝ) ≤ 72 ^ s * 4 ^ (-s) := by
        rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) (by
            norm_num)]
        exact Real.one_le_rpow (by norm_num) (by linarith)
      nlinarith [Real.rpow_pos_of_pos hyd (-s)]
    have h7 : ∀ j ∈ Finset.univ.erase i, TT (Pw s) (ch j y)
        ≤ ENNReal.ofReal (72 ^ s * dd y ^ (-s)) * TT (Pw s) ee := by
      intro j hj
      have hc : Cen (ch j y) := by
        have : y = ch i (rp i k x) := by rw [← rp_succ', rp_succ]
        rw [this]
        exact Cen_ch_ch (hx.rp i k) (Finset.ne_of_mem_erase hj)
      refine (TT_Pw_le_of_Cen s (by linarith) (hyD.ch j) hc).trans ?_
      gcongr
      have h8 := hyD.dd_lt_ch j
      rw [Real.div_rpow (hyD.ch j).dd_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤
          72),
        div_inv_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hyd h8.le (by linarith)) h72.le
    have h9 : (Finset.univ.erase i).card = 2 := by simp
    calc _ ≤ ENNReal.ofReal (72 ^ s * dd y ^ (-s)) * TT (Pw s) ee
          + ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (72 ^ s * dd y ^ (-s)) * TT (Pw s) ee :=
          add_le_add h4 (Finset.sum_le_sum h7)
      _ = 3 * (ENNReal.ofReal (72 ^ s * dd y ^ (-s)) * TT (Pw s) ee) := by
          rw [Finset.sum_const, h9]
          ring
      _ ≤ 3 * (ENNReal.ofReal (72 ^ s * (dd x + (k + 1) * (3 * x.1 i + 2 * x.2)) ^ (-s))
          * TT (Pw s) ee) := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul h72.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
          ring
  refine (TT_le_run (Pw s) i (ch i x)).trans ((tsum_le_tsum h1).trans ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * 72 ^ s)]
  calc _ ≤ ENNReal.ofReal (3 * 72 ^ s) * TT (Pw s) ee
        * ENNReal.ofReal (dd x ^ (1 - s) / ((s - 1) * (3 * x.1 i + 2 * x.2))) := by
        gcongr
        exact tsum_rpow_le hs hd hδ
    _ = _ := by ring

private noncomputable def al : ℝ := sInf {s : ℝ | 0 ≤ s ∧ TT (Pw s) ee ≠ ∞}

private theorem Dm.dd_le_act {x : RS} (h : Dm x) (w : List (Fin 3)) :
    dd x ≤ dd (ApollonianCirclePackingWanted.act w x) := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons i w ih => exact (h.dd_lt_ch i).le.trans (ih (h.ch i))

private theorem TT_ee_anti {s t : ℝ} (h : s ≤ t) : TT (Pw t) ee ≤ TT (Pw s) ee := by
  refine tsum_le_tsum fun w => ENNReal.ofReal_le_ofReal ?_
  have h1 := Dm_ee.dd_le_act w
  rw [dd_ee] at h1
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

private theorem al_fin {s : ℝ} (h : al < s) : TT (Pw s) ee ≠ ∞ := by
  obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt
    (s := {s : ℝ | 0 ≤ s ∧ TT (Pw s) ee ≠ ∞}) ⟨3, by norm_num, TT_Pw_three ee Dm_ee⟩ h
  exact ne_top_of_le_ne_top ht.2 (TT_ee_anti hts.le)

private theorem al_ge : 10 / 9 ≤ al := by
  refine le_csInf ⟨3, by norm_num, TT_Pw_three ee Dm_ee⟩ fun s hs => ?_
  by_contra h
  exact hs.2 (top_le_iff.1 (TT_ten_ninths ▸ TT_ee_anti (not_le.1 h).le))

private theorem al_le_of {s : ℝ} (h0 : 0 ≤ s) (h : TT (Pw s) ee ≠ ∞) : al ≤ s :=
  csInf_le ⟨0, fun _ hs => hs.1⟩ ⟨h0, h⟩

private theorem al_le : al ≤ 3 := al_le_of (by norm_num) (TT_Pw_three ee Dm_ee)

private theorem Dm.exists_smul_le {x : RS} (h : Dm x) : ∃ t : ℝ, 0 < t ∧ t • ee ≤ x := by
  obtain ⟨t, ht⟩ : ∃ t, t = min (min (x.1 0) (x.1 1 / 2)) (min (x.1 2) x.2) := ⟨_, rfl⟩
  have h0 : t ≤ x.1 0 := ht ▸ (min_le_left _ _).trans (min_le_left _ _)
  have h1 : t ≤ x.1 1 / 2 := ht ▸ (min_le_left _ _).trans (min_le_right _ _)
  have h2 : t ≤ x.1 2 := ht ▸ (min_le_right _ _).trans (min_le_left _ _)
  have h3 : t ≤ x.2 := ht ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t, ?_, fun i => ?_, ?_⟩
  · rw [ht]
    exact lt_min (lt_min (h.1 0) (by linarith [h.1 1])) (lt_min (h.1 2) h.2.1)
  · fin_cases i <;> simp [ee] <;> linarith
  · simpa [ee] using h3

private theorem TT_Pw_fin {s : ℝ} (hs : 0 ≤ s) (h : TT (Pw s) ee ≠ ∞) {x : RS} (hx : Dm x) :
    TT (Pw s) x ≠ ∞ := by
  obtain ⟨t, ht, hle⟩ := hx.exists_smul_le
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := t ^ (-s))) h) ?_
  rw [← TT_Pw_smul s ht Dm_ee]
  exact TT_Pw_anti s hs (Dm_ee.smul ht) hle

private noncomputable def pr (s : ℝ) (x : RS) : ℝ := (TT (Pw s) x).toReal

private theorem pr_rec {s : ℝ} (hs : 0 ≤ s) (h : TT (Pw s) ee ≠ ∞) {x : RS} (hx : Dm x) :
    pr s x = dd x ^ (-s) + ∑ i, pr s (ch i x) := by
  have hd := hx.dd_pos
  have h1 : ∀ i ∈ Finset.univ, TT (Pw s) (ch i x) ≠ ∞ := fun i _ => TT_Pw_fin hs h (hx.ch i)
  have h2 : Pw s x ≠ ∞ := ENNReal.ofReal_ne_top
  rw [pr, TT_rec, ENNReal.toReal_add h2 (ENNReal.sum_ne_top.2 h1),
    ENNReal.toReal_sum h1, Pw, ENNReal.toReal_ofReal (by positivity)]
  rfl

private theorem pr_ch_le {s : ℝ} (hs : 1 < s) (h : TT (Pw s) ee ≠ ∞) {x : RS} (hx : Dm x)
    (i : Fin 3) : pr s (ch i x) * (3 * x.1 i + 2 * x.2)
      ≤ 3 * 72 ^ s / (s - 1) * pr s ee * dd x ^ (1 - s) := by
  have hd := hx.dd_pos
  have hp := hx.1 i
  have hs2 := hx.2.1
  have hs1 : 0 < s - 1 := by linarith
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) (TT_ch_le hs hx i)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
  change pr s (ch i x) ≤ _ * pr s ee at h1
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
  field_simp

private theorem TT_al : TT (Pw al) ee = ∞ := by
  by_contra hfin
  have ha := al_ge
  have ha1 : 0 < al - 1 := by linarith
  have hpr : ∀ x, 0 ≤ pr al x := fun x => ENNReal.toReal_nonneg
  obtain ⟨C, hC⟩ : ∃ C, C = 3 * 72 ^ al / (al - 1) * pr al ee := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    have := hpr ee
    positivity
  obtain ⟨ε, he0, he1, he2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 3 * C * ε ≤ 1 / 2 := by
    refine ⟨1 / (6 * C + 1), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
  have key : ∀ x, Dm x → dd x ^ (-(al - ε)) + ∑ i, 2 * pr al (ch i x) * dd (ch i x) ^ ε
      ≤ 2 * pr al x * dd x ^ ε := by
    intro x hx
    have hd := hx.dd_pos
    have h1 : ∀ i, 2 * pr al (ch i x) * dd (ch i x) ^ ε
        ≤ dd x ^ ε * (2 * pr al (ch i x) + 2 * ε * C * dd x ^ (-al)) := by
      intro i
      have hp := hx.1 i
      have hs2 := hx.2.1
      have e1 : dd (ch i x) = dd x * (1 + (3 * x.1 i + 2 * x.2) / dd x) := by
        rw [dd_ch_real]
        field_simp
        ring
      have hu : 0 ≤ (3 * x.1 i + 2 * x.2) / dd x := by positivity
      have e2 := rpow_one_add_le_one_add_mul_self (s := (3 * x.1 i + 2 * x.2) / dd x) (p := ε)
        (by linarith) he0.le he1
      have e3 := pr_ch_le (by linarith) hfin hx i
      rw [← hC, sub_eq_add_neg, Real.rpow_add hd, Real.rpow_one] at e3
      have e4 : pr al (ch i x) * ((3 * x.1 i + 2 * x.2) / dd x) ≤ C * dd x ^ (-al) := by
        rw [← mul_div_assoc, div_le_iff₀ hd]
        linarith
      rw [e1, Real.mul_rpow hd.le (by linarith)]
      calc _ = dd x ^ ε * (2 * pr al (ch i x) * (1 + (3 * x.1 i + 2 * x.2) / dd x) ^ ε) := by ring
        _ ≤ dd x ^ ε * (2 * pr al (ch i x) * (1 + ε * ((3 * x.1 i + 2 * x.2) / dd x))) := by
          have := hpr (ch i x)
          gcongr
        _ = dd x ^ ε * (2 * pr al (ch i x)
            + 2 * ε * (pr al (ch i x) * ((3 * x.1 i + 2 * x.2) / dd x))) := by ring
        _ ≤ dd x ^ ε * (2 * pr al (ch i x) + 2 * ε * (C * dd x ^ (-al))) := by gcongr
        _ = _ := by ring
    have h2 := pr_rec (by linarith) hfin hx
    have h3 : dd x ^ (-(al - ε)) = dd x ^ ε * dd x ^ (-al) := by
      rw [← Real.rpow_add hd]
      congr 1
      ring
    have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h4
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    have h5 : 0 < dd x ^ (-al) := by positivity
    have h6 : 0 < dd x ^ ε := by positivity
    rw [h3]
    have h7 : dd x ^ (-al) + (2 * ∑ i, pr al (ch i x) + ((3 : ℕ) : ℝ) * (2 * ε * C * dd x ^ (-al)))
        ≤ 2 * pr al x := by
      rw [h2]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right he2 h5.le]
    nlinarith [mul_le_mul_of_nonneg_left h7 h6.le]
  have h8 : TT (Pw (al - ε)) ee ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (TT_le (S := Dm) (fun x h i => h.ch i)
      (G := fun x => ENNReal.ofReal (2 * pr al x * dd x ^ ε)) (fun x hx => ?_) Dm_ee)
    have hd := hx.dd_pos
    have h9 : ∀ i ∈ Finset.univ, 0 ≤ 2 * pr al (ch i x) * dd (ch i x) ^ ε := fun i _ => by
      have := (hx.ch i).dd_pos
      have := hpr (ch i x)
      positivity
    rw [Pw, ← ENNReal.ofReal_sum_of_nonneg h9, ← ENNReal.ofReal_add (by positivity)
      (Finset.sum_nonneg h9)]
    exact ENNReal.ofReal_le_ofReal (key x hx)
  linarith [al_le_of (by linarith) h8]

/-- limit function -/
private structure Har (F : RS → ℝ) (C : ℝ) : Prop where
  C_pos : 0 < C
  harm : ∀ x, Dm x → F x = ∑ i, F (ch i x)
  smul : ∀ x t, Dm x → 0 < t → F (t • x) = t ^ (-al) * F x
  anti : ∀ x y, Dm x → Dm y → x ≤ y → F y ≤ F x
  one : F ee = 1
  le : ∀ x i, Dm x → F (ch i x) * (3 * x.1 i + 2 * x.2) ≤ C * dd x ^ (1 - al)

private theorem pr_tendsto : Tendsto (fun s => pr s ee) (𝓝[>] al) atTop := by
  rw [tendsto_atTop]
  intro R
  have h := TT_al
  rw [TT, tsum_eq_iSup_sum] at h
  have h1 : ENNReal.ofReal R < ⨆ s : Finset (List (Fin 3)), ∑ w ∈ s, Pw al (act w ee) := by
    rw [h]
    exact ENNReal.ofReal_lt_top
  obtain ⟨W, hW⟩ := lt_iSup_iff.1 h1
  have hpos : ∀ w, 0 < dd (act w ee) := fun w => (Dm_ee.act w).dd_pos
  have h2 : ∀ s, ∑ w ∈ W, Pw s (act w ee) = ENNReal.ofReal (∑ w ∈ W, dd (act w ee) ^ (-s)) := by
    intro s
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => (Real.rpow_pos_of_pos (hpos w) _).le]
    rfl
  rw [h2, ENNReal.ofReal_lt_ofReal_iff'] at hW
  have h3 : Continuous fun s : ℝ => ∑ w ∈ W, dd (act w ee) ^ (-s) :=
    continuous_finsetSum _ fun w _ => (Real.continuous_const_rpow (hpos w).ne').comp continuous_neg
  have h4 : ∀ᶠ s in 𝓝[>] al, R < ∑ w ∈ W, dd (act w ee) ^ (-s) :=
    nhdsWithin_le_nhds (h3.continuousAt.eventually (lt_mem_nhds hW.1))
  filter_upwards [h4, self_mem_nhdsWithin] with s hs hs2
  refine hs.le.trans ?_
  rw [pr, ← ENNReal.ofReal_le_iff_le_toReal (al_fin hs2), ← h2]
  exact sum_le_tsum _

private theorem exists_har : ∃ F C, Har F C := by
  have ha := al_ge
  let U : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] al)
  have hU : (U : Filter ℝ) ≤ 𝓝[>] al := Ultrafilter.of_le _
  have hU1 : ∀ᶠ s in (U : Filter ℝ), al < s := hU self_mem_nhdsWithin
  have hU2 : Tendsto (fun s : ℝ => s) U (𝓝 al) := hU.trans nhdsWithin_le_nhds
  have hU3 : ∀ᶠ s in (U : Filter ℝ), s < al + 1 :=
    hU2.eventually (gt_mem_nhds (by linarith))
  have hU4 : Tendsto (fun s => pr s ee) U atTop := pr_tendsto.mono_left hU
  have hU5 : ∀ᶠ s in (U : Filter ℝ), 0 < pr s ee := hU4.eventually (eventually_gt_atTop 0)
  have hdiv : ∀ x, Dm x → ∃ a, Tendsto (fun s => pr s x / pr s ee) U (𝓝 a) := by
    intro x hx
    obtain ⟨t, ht, hle⟩ := hx.exists_smul_le
    obtain ⟨a, -, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max (t ^ (-(al + 1)))
        1)).ultrafilter_le_nhds
      (U.map fun s => pr s x / pr s ee) (by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        filter_upwards [hU1, hU3, hU5] with s h1 h2 h3
        have h0 : 0 ≤ pr s x := ENNReal.toReal_nonneg
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ h3]
        have h4 : pr s x ≤ t ^ (-s) * pr s ee := by
          have h5 : TT (Pw s) x ≤ ENNReal.ofReal (t ^ (-s)) * TT (Pw s) ee := by
            rw [← TT_Pw_smul s ht Dm_ee]
            exact TT_Pw_anti s (by linarith) (Dm_ee.smul ht) hle
          have h6 := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (al_fin h1)) h5
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h6
        refine h4.trans (mul_le_mul_of_nonneg_right ?_ h3.le)
        rcases le_total t 1 with h7 | h7
        · exact (Real.rpow_le_rpow_of_exponent_ge ht h7 (by linarith)).trans (le_max_left _ _)
        · exact (Real.rpow_le_one_of_one_le_of_nonpos h7 (by linarith)).trans (le_max_right _ _))
    exact ⟨a, h⟩
  choose! F hF using hdiv
  have hsum : ∀ x, Dm x → Tendsto (fun s => ∑ i, pr s (ch i x) / pr s ee) U
      (𝓝 (∑ i, F (ch i x))) := fun x hx => tendsto_finsetSum _ fun i _ => hF _ (hx.ch i)
  have hrp : ∀ {x} (_ : Dm x) (c : ℝ), Tendsto (fun s : ℝ => dd x ^ (c - s)) U (𝓝 (dd x ^ (c -
      al))) := by
    intro x hx c
    exact ((Real.continuous_const_rpow hx.dd_pos.ne').tendsto _).comp (tendsto_const_nhds.sub hU2)
  refine ⟨F, 3 * 72 ^ al / (al - 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < al - 1 := by linarith
    positivity
  · intro x hx
    have h1 : Tendsto (fun s => dd x ^ (0 - s) / pr s ee) U (𝓝 0) := (hrp hx 0).div_atTop hU4
    have h2 := h1.add (hsum x hx)
    rw [zero_add] at h2
    refine tendsto_nhds_unique (hF x hx) (h2.congr' ?_)
    filter_upwards [hU1] with s hs
    rw [pr_rec (by linarith) (al_fin hs) hx, add_div, Finset.sum_div, zero_sub]
  · intro x t hx ht
    have h1 : Tendsto (fun s : ℝ => t ^ (-s) * (pr s x / pr s ee)) U (𝓝 (t ^ (-al) * F x)) :=
      (((Real.continuous_const_rpow ht.ne').tendsto _).comp hU2.neg).mul (hF x hx)
    refine tendsto_nhds_unique (hF _ (hx.smul ht)) (h1.congr fun s => ?_)
    have h2 : pr s (t • x) = t ^ (-s) * pr s x := by
      rw [pr, TT_Pw_smul s ht hx, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      rfl
    rw [h2, mul_div_assoc]
  · intro x y hx hy hxy
    refine le_of_tendsto_of_tendsto (hF y hy) (hF x hx) ?_
    filter_upwards [hU1, hU5] with s hs h3
    have := ENNReal.toReal_mono (TT_Pw_fin (by linarith) (al_fin hs) hx)
      (TT_Pw_anti s (by linarith) hx hxy)
    exact div_le_div_of_nonneg_right this h3.le
  · refine tendsto_nhds_unique (hF ee Dm_ee) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hU5] with s hs
    rw [div_self hs.ne']
  · intro x i hx
    have h1 := (hF _ (hx.ch i)).mul_const (3 * x.1 i + 2 * x.2)
    have h2 : Tendsto (fun s : ℝ => 3 * 72 ^ s / (s - 1) * dd x ^ (1 - s)) U
        (𝓝 (3 * 72 ^ al / (al - 1) * dd x ^ (1 - al))) := by
      refine Tendsto.mul (Tendsto.div (Tendsto.const_mul _ ?_) (hU2.sub_const 1) (by linarith))
        (hrp hx 1)
      exact ((Real.continuous_const_rpow (by norm_num)).tendsto _).comp hU2
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hU1, hU5] with s hs h3
    have := pr_ch_le (by linarith) (al_fin hs) hx i
    rw [div_mul_eq_mul_div, div_le_iff₀ h3]
    linarith

private noncomputable def ii (x : RS) : ℝ≥0∞ := if dd x ≤ 1 then 1 else 0

private noncomputable def nn (x : RS) : ℝ := (TT ii x).toReal

private theorem TT_ii_fin {x : RS} (hx : Dm x) : TT ii x ≠ ∞ := by
  have ha := al_ge
  refine ne_top_of_le_ne_top (TT_Pw_fin (by linarith) (al_fin (lt_add_one al)) hx) ?_
  refine tsum_le_tsum fun w => ?_
  have h := (hx.act w).dd_pos
  unfold ii
  split_ifs with h1
  · rw [Pw, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h h1 (by linarith))
  · exact bot_le

private theorem nn_nonneg (x : RS) : 0 ≤ nn x := ENNReal.toReal_nonneg

private theorem nn_rec {x : RS} (hx : Dm x) :
    nn x = (if dd x ≤ 1 then 1 else 0) + ∑ i, nn (ch i x) := by
  have h1 : ∀ i ∈ Finset.univ, TT ii (ch i x) ≠ ∞ := fun i _ => TT_ii_fin (hx.ch i)
  have h2 : ii x ≠ ∞ := by
    unfold ii
    split_ifs <;> simp
  rw [nn, TT_rec, ENNReal.toReal_add h2 (ENNReal.sum_ne_top.2 h1), ENNReal.toReal_sum h1]
  congr 1
  unfold ii
  split_ifs <;> simp

private theorem nn_anti {x y : RS} (hx : Dm x) (h : x ≤ y) : nn y ≤ nn x := by
  refine ENNReal.toReal_mono (TT_ii_fin hx) (tsum_le_tsum fun w => ?_)
  have := dd_mono (act_mono w h)
  unfold ii
  by_cases h1 : dd (act w y) ≤ 1
  · rw [ite_eq_left h1, ite_eq_left (this.trans h1)]
  · rw [ite_eq_right h1]
    exact bot_le

private theorem Har.pos {F : RS → ℝ} {C : ℝ} (h : Har F C) {x : RS} (hx : Dm x) :
    (2 * dd x) ^ (-al) ≤ F x := by
  have hd := hx.dd_pos
  have h1 := h.anti _ _ hx (Dm_ee.smul (by positivity)) hx.le_smul_ee
  rwa [h.smul _ _ Dm_ee (by positivity), h.one, mul_one] at h1

private theorem Har.pos' {F : RS → ℝ} {C : ℝ} (h : Har F C) {x : RS} (hx : Dm x) : 0 < F x := by
  have hd := hx.dd_pos
  exact lt_of_lt_of_le (by positivity) (h.pos hx)

private theorem Har.nn_le {F : RS → ℝ} {C : ℝ} (h : Har F C) :
    ∃ Cu : ℝ, 0 < Cu ∧ ∀ x, Dm x → nn x ≤ Cu * F x := by
  have ha := al_ge
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 16 ^ al := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨8 * c, by positivity, fun x hx => ?_⟩
  let G : RS → ℝ := fun x => if dd x ≤ 1 then c * F x * (8 - dd x) else 0
  have hG : ∀ x, Dm x → 0 ≤ G x := by
    intro x hx
    have := h.pos' hx
    simp only [G]
    split_ifs with h1
    · have : 0 ≤ 8 - dd x := by linarith
      positivity
    · exact le_rfl
  have key : TT ii x ≤ ENNReal.ofReal (G x) := by
    refine TT_le (S := Dm) (fun x h i => h.ch i) (G := fun x => ENNReal.ofReal (G x))
      (fun x hx => ?_) hx
    have hd := hx.dd_pos
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hG _ (hx.ch i)]
    by_cases h1 : dd x ≤ 1
    · rw [ii, ite_eq_left h1, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun i _ => hG _ (hx.ch i))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : ∀ i, G (ch i x) ≤ c * F (ch i x) * (8 - dd x) - dd x ^ (-al) * (dd (ch i x) - dd
          x) := by
        intro i
        have h3 := h.pos (hx.ch i)
        have h4 := hx.dd_ch_le i
        have h5 := hx.dd_lt_ch i
        have h5' := (hx.ch i).dd_pos
        have h6 : dd x ^ (-al) ≤ c * F (ch i x) := by
          have h7 : (16 * dd x) ^ (-al) ≤ F (ch i x) :=
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)).trans h3
          rw [Real.mul_rpow (by norm_num) hd.le, Real.rpow_neg (by norm_num), ← hc] at h7
          calc dd x ^ (-al) = c * (c⁻¹ * dd x ^ (-al)) := by field_simp
            _ ≤ _ := by gcongr
        have h8 := h.pos' (hx.ch i)
        have h9 : G (ch i x) ≤ c * F (ch i x) * (8 - dd (ch i x)) := by
          simp only [G]
          split_ifs
          · exact le_rfl
          · have : 0 ≤ 8 - dd (ch i x) := by linarith
            positivity
        nlinarith [mul_le_mul_of_nonneg_right h6 (sub_nonneg.2 h5.le)]
      have h10 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
      have h11 : ∑ i, (c * F (ch i x) * (8 - dd x) - dd x ^ (-al) * (dd (ch i x) - dd x))
          = c * F x * (8 - dd x)
            - dd x ^ (-al) * (3 * (x.1 0 + x.1 1 + x.1 2) + 6 * x.2) := by
        rw [h.harm x hx]
        simp only [Fin.sum_univ_three, dd_ch_real]
        ring
      have h16 : 3 * dd x ≤ 3 * (x.1 0 + x.1 1 + x.1 2) + 6 * x.2 := by
        rw [dd_real]
        linarith [hx.1 0, hx.1 1, hx.1 2]
      have h12 : 1 ≤ dd x ^ (-al) * (3 * (x.1 0 + x.1 1 + x.1 2) + 6 * x.2) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h16 (by positivity))
        have h13 : dd x ^ (-al) * dd x = dd x ^ (1 - al) := by
          rw [sub_eq_neg_add, Real.rpow_add hd, Real.rpow_one]
        have h14 : 1 ≤ dd x ^ (1 - al) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd h1 (by linarith)
        nlinarith
      have h15 : G x = c * F x * (8 - dd x) := ite_eq_left h1
      rw [h15]
      linarith
    · have h2 : ∑ i, G (ch i x) = 0 := Finset.sum_eq_zero fun i _ =>
        ite_eq_right fun h3 => h1 ((hx.dd_lt_ch i).le.trans h3)
      rw [h2, ii, ite_eq_right h1]
      simp
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top key
  rw [ENNReal.toReal_ofReal (hG x hx)] at h1
  refine h1.trans ?_
  have h2 := h.pos' hx
  have h3 := hx.dd_pos
  simp only [G]
  split_ifs
  · nlinarith [mul_pos hc0 h2, mul_pos (mul_pos hc0 h2) h3]
  · positivity

/-- induction along the tree -/
private theorem tree_ind {S : ℝ} {P : RS → Prop} (hbig : ∀ x, KK x → S ≤ dd x → dd x ≤ 8 * S → P x)
    (hstep : ∀ x, KK x → dd x < S → (∀ i, P (ch i x)) → P x) {x : RS} (hx : KK x) (hxS : dd x ≤ 8 *
        S) :
    P x := by
  have key : ∀ n : ℕ, ∀ x, KK x → dd x ≤ 8 * S → S < dd x + n * x.2 → P x := by
    intro n
    induction n with
    | zero =>
      intro x hx h1 h2
      exact hbig x hx (by simpa using h2.le) h1
    | succ n ih =>
      intro x hx h1 h2
      rcases le_or_gt S (dd x) with h3 | h3
      · exact hbig x hx h3 h1
      · refine hstep x hx h3 fun i => ih _ (hx.ch i) ?_ ?_
        · linarith [hx.1.dd_ch_le i]
        · have h4 := hx.1.1 i
          have h5 := hx.1.2.1
          rw [dd_ch_real, ch_snd]
          push_cast at h2
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith [mul_nonneg this h4.le]
  obtain ⟨n, hn⟩ := exists_nat_gt (S / x.2)
  refine key n x hx hxS ?_
  rw [div_lt_iff₀ hx.1.2.1] at hn
  linarith [hx.1.dd_pos]

private theorem Har.le_nn {F : RS → ℝ} {C : ℝ} (h : Har F C) :
    ∃ cl : ℝ, 0 < cl ∧ ∀ x, KK x → dd x ≤ 1 / 2 → cl * F x ≤ nn x := by
  have ha := al_ge
  have ha3 := al_le
  have hC := h.C_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (219 * C) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have key : ∀ x, KK x → dd x ≤ 8 * 1 → c * F x * (1 - dd x ^ 3) ≤ nn x := by
    intro x hx h8
    refine tree_ind (S := 1) (P := fun x => c * F x * (1 - dd x ^ 3) ≤ nn x) ?_ ?_ hx h8
    · intro x hx h1 _
      have := h.pos' hx.1
      have h2 : 1 ≤ dd x ^ 3 := one_le_pow₀ h1
      nlinarith [nn_nonneg x, mul_pos hc0 this]
    · intro x hx h1 ih
      have hd := hx.1.dd_pos
      rw [nn_rec hx.1, ite_eq_left h1.le]
      have h2 : ∀ i, c * F (ch i x) * (1 - dd x ^ 3) ≤ nn (ch i x) + 1 / 3 := by
        intro i
        have h3 := h.le x i hx.1
        have h4 := hx.1.dd_ch_le i
        have h5 := hx.1.dd_lt_ch i
        have h6 := h.pos' (hx.1.ch i)
        have h7 : dd (ch i x) ^ 3 - dd x ^ 3 ≤ (3 * x.1 i + 2 * x.2) * (73 * dd x ^ 2) := by
          have e : 3 * x.1 i + 2 * x.2 = dd (ch i x) - dd x := by
            rw [dd_ch_real]
            ring
          rw [e]
          have : dd (ch i x) ^ 2 + dd (ch i x) * dd x + dd x ^ 2 ≤ 73 * dd x ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 h5.le)]
        have h9 : dd x ^ (1 - al) * dd x ^ 2 ≤ 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hd]
          exact Real.rpow_le_one hd.le h1.le (by push_cast; linarith)
        have h10 : c * (F (ch i x) * (dd (ch i x) ^ 3 - dd x ^ 3)) ≤ 1 / 3 := by
          calc _ ≤ c * (F (ch i x) * ((3 * x.1 i + 2 * x.2) * (73 * dd x ^ 2))) := by gcongr
            _ = c * (73 * dd x ^ 2) * (F (ch i x) * (3 * x.1 i + 2 * x.2)) := by ring
            _ ≤ c * (73 * dd x ^ 2) * (C * dd x ^ (1 - al)) := by gcongr
            _ = c * 73 * C * (dd x ^ (1 - al) * dd x ^ 2) := by ring
            _ ≤ c * 73 * C * 1 := by gcongr
            _ = 1 / 3 := by
              rw [hc]
              field_simp
              norm_num
        have := ih i
        nlinarith
      have h11 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← h.harm x hx.1, Finset.sum_add_distrib] at h11
      simp at h11
      linarith
  refine ⟨c / 2, by positivity, fun x hx h1 => ?_⟩
  have h2 := key x hx (by linarith)
  have h3 : dd x ^ 3 ≤ 1 / 2 := by
    have := hx.1.dd_pos
    calc dd x ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ ≤ _ := by norm_num
  have h4 := h.pos' hx.1
  nlinarith [mul_pos hc0 h4]

private theorem dd_smul_real (t : ℝ) (x : RS) : dd (t • x) = t * dd x := by
  rw [dd_smul, smul_eq_mul]

private theorem KK.smul {x : RS} (h : KK x) {t : ℝ} (ht : 0 < t) : KK (t • x) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.smul ht, ?_, fun i => ?_⟩
  · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    linear_combination t ^ 2 * h2
  · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (h3 i) ht.le]

private theorem cut_le {F : RS → ℝ} {C : ℝ} (h : Har F C) {S c : ℝ} (hS : 0 < S) (hS1 : S ≤ 1)
    (hy : ∀ y, KK y → S ≤ dd y → dd y ≤ 8 * S → nn y ≤ c * F y) {x : RS} (hx : KK x)
    (hxS : dd x ≤ S) : nn x ≤ c * F x + nn (S⁻¹ • x) := by
  refine tree_ind (S := S) (P := fun x => nn x ≤ c * F x + nn (S⁻¹ • x)) ?_ ?_ hx (by linarith)
  · intro x hx h1 h2
    exact (hy x hx h1 h2).trans (le_add_of_nonneg_right (nn_nonneg _))
  · intro x hx h1 ih
    rw [nn_rec hx.1, ite_eq_left (by linarith), nn_rec (hx.1.smul (by positivity)), dd_smul_real,
        ite_eq_left
      (by rw [inv_mul_le_iff₀ hS]; linarith), h.harm x hx.1]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ih i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    simp only [ch_smul]
    linarith

private theorem cut_ge {F : RS → ℝ} {C : ℝ} (h : Har F C) {S c : ℝ} (hS : 0 < S)
    (hy : ∀ y, KK y → S ≤ dd y → dd y ≤ 8 * S → c * F y ≤ nn y) {x : RS} (hx : KK x)
    (hxS : dd x ≤ S) : c * F x ≤ nn x := by
  refine tree_ind (S := S) (P := fun x => c * F x ≤ nn x) hy ?_ hx (by linarith)
  intro x hx h1 ih
  rw [nn_rec hx.1, h.harm x hx.1, Finset.mul_sum]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ih i
  split_ifs <;> linarith

private theorem run_ge {u : RS → ℝ} (i : Fin 3) (n : ℕ) {x : RS}
    (hu : ∀ k < n, ∑ j, u (ch j (rp i k x)) ≤ u (rp i k x)) :
    ∑ k ∈ Finset.range n, ∑ j ∈ Finset.univ.erase i, u (ch j (rp i k x)) + u (rp i n x) ≤ u x := by
  induction n with
  | zero => simp [rp_zero]
  | succ n ih =>
    have h1 := ih fun k hk => hu k (by omega)
    have h2 := hu n (by omega)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← rp_succ'] at h2
    rw [Finset.sum_range_succ]
    linarith

private def Ce (z : RS) : Prop := KK z ∧ (∀ i, dd z ≤ 80 * z.1 i) ∧ dd z ≤ 80 * z.2

private theorem Har.le_Ce {F : RS → ℝ} {C : ℝ} (h : Har F C) {z : RS} (hz : Ce z) :
    F z ≤ (dd z / 160) ^ (-al) := by
  obtain ⟨h0, h1, h2⟩ := hz
  have hd := h0.1.dd_pos
  have h3 : (dd z / 160) • ee ≤ z := by
    refine ⟨fun i => ?_, ?_⟩
    · have := h1 i
      fin_cases i <;> simp [ee] at this ⊢ <;> linarith
    · simp [ee]
      linarith
  have h4 := h.anti _ _ (Dm_ee.smul (by positivity)) h0.1 h3
  rwa [h.smul _ _ Dm_ee (by positivity), h.one, mul_one] at h4

private theorem KK.rp {x : RS} (h : KK x) (i : Fin 3) (k : ℕ) : KK (rp i k x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [rp_succ']
    exact ih.ch i

private theorem Dm.dd_rp_le {x : RS} (h : Dm x) (i : Fin 3) (k : ℕ) :
    dd (ApollonianCirclePackingWanted.rp i k x) ≤ 8 ^ k * dd x := by
  induction k with
  | zero => simp [rp_zero]
  | succ k ih =>
    rw [rp_succ', pow_succ]
    linarith [(h.rp i k).dd_ch_le i]

private theorem Dm.le_dd_rp {x : RS} (h : Dm x) (i : Fin 3) (k : ℕ) :
    dd x ≤ dd (ApollonianCirclePackingWanted.rp i k x) := h.dd_le_act _

private theorem Har.sum_run {F : RS → ℝ} {C : ℝ} (h : Har F C) (i : Fin 3) (n : ℕ) {x : RS}
    (hx : Dm x) : ∑ k ∈ Finset.range n, ∑ j ∈ Finset.univ.erase i, F (ch j (rp i k x))
      + F (rp i n x) = F x := by
  apply le_antisymm
  · exact run_ge i n fun k _ => (h.harm _ (hx.rp i k)).ge
  · have := run_ge (u := fun x => - F x) i n (x := x) fun k _ => by
      rw [Finset.sum_neg_distrib, ← h.harm _ (hx.rp i k)]
    simp only [Finset.sum_neg_distrib] at this
    linarith

private theorem Ce_run {y : RS} (hy : KK y) {i : Fin 3} (hi : ∀ j ≠ i, dd y ≤ 7 * y.1 j) (k : ℕ)
    {j : Fin 3} (hj : j ≠ i) : Ce (ch j (rp i k y)) := by
  refine ⟨(hy.rp i k).ch j, ?_⟩
  cases k with
  | zero =>
    rw [rp_zero]
    have h1 := hi j hj
    have h2 := hy.1.dd_ch_le j
    refine ⟨fun l => ?_, ?_⟩
    · by_cases hl : l = j
      · subst hl
        rw [ch_self]
        linarith [hy.1.1 l]
      · rw [ch_ne hl]
        linarith [hy.1.1 l, hy.1.1 j, hy.1.2.1]
    · rw [ch_snd]
      linarith [hy.1.1 j, hy.1.2.1]
  | succ k =>
    rw [rp_succ']
    have h1 := Cen_ch_ch (hy.1.rp i k) hj
    have h2 := ((hy.rp i k).ch i).ch j
    exact ⟨fun l => by linarith [h1.1 l, h2.1.1 l], by linarith [h1.2, h2.1.2.1]⟩

private theorem Har.lower {F : RS → ℝ} {C : ℝ} (h : Har F C) {y : RS} (hy : KK y) {i : Fin 3}
    (hi : ∀ k : ℕ, k * y.2 ≤ dd y → dd (rp i k y) ≤ 13 * dd y) :
    dd y * (208 * dd y) ^ (-al) ≤ y.2 * F y := by
  have ha := al_ge
  have hd := hy.1.dd_pos
  have hs := hy.1.2.1
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := exists_ne i
  have h1 := h.sum_run i (⌊dd y / y.2⌋₊ + 1) hy.1
  have h2 : ∑ k ∈ Finset.range (⌊dd y / y.2⌋₊ + 1), (208 * dd y) ^ (-al) ≤
      ∑ k ∈ Finset.range (⌊dd y / y.2⌋₊ + 1), ∑ j ∈ Finset.univ.erase i, F (ch j (rp i k y)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have h3 : (k : ℝ) ≤ dd y / y.2 :=
      (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans
        (Nat.floor_le (by positivity))
    rw [le_div_iff₀ hs] at h3
    have h4 := hi k h3
    have h5 := (hy.1.rp i k).dd_ch_le j
    have h6 := ((hy.1.rp i k).ch j).dd_pos
    have h7 : (208 * dd y) ^ (-al) ≤ F (ch j (rp i k y)) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)).trans
        (h.pos ((hy.1.rp i k).ch j))
    exact h7.trans (Finset.single_le_sum (f := fun j => F (ch j (rp i k y)))
      (fun j _ => (h.pos' ((hy.1.rp i k).ch j)).le) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 := h.pos' (hy.1.rp i (⌊dd y / y.2⌋₊ + 1))
  have h4 : dd y / y.2 ≤ ((⌊dd y / y.2⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have h5 : 0 < (208 * dd y) ^ (-al) := by positivity
  have h6 : dd y / y.2 * (208 * dd y) ^ (-al) ≤ F y := by
    linarith [mul_le_mul_of_nonneg_right h4 h5.le]
  calc _ = y.2 * (dd y / y.2 * (208 * dd y) ^ (-al)) := by field_simp
    _ ≤ _ := by gcongr

private theorem Har.escape {F : RS → ℝ} {C : ℝ} (h : Har F C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ y, KK y → ∃ (i : Fin 3) (n : ℕ),
      (∀ k < n, ∀ j ≠ i, Ce (ch j (rp i k y)) ∧ dd (ch j (rp i k y)) ≤ B * dd y) ∧
      dd (rp i n y) ≤ B * dd y ∧ F (rp i n y) ≤ F y / 2 := by
  have ha := al_ge
  have hC := h.C_pos
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 < R ∧ C * R ^ (-(al - 1)) ≤ 208 ^ (-al) := by
    have h1 : Tendsto (fun R : ℝ => C * R ^ (-(al - 1))) atTop (𝓝 (C * 0)) :=
      (tendsto_rpow_neg_atTop (by linarith)).const_mul C
    rw [mul_zero] at h1
    have h2 := (h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 208 ^ (-al)))).and
      (eventually_gt_atTop 1)
    obtain ⟨R, h3, h4⟩ := h2.exists
    exact ⟨R, h4, h3.le⟩
  refine ⟨64 * R, by linarith, fun y hy => ?_⟩
  obtain ⟨i, hi1, hi2⟩ := hy.exists_rp_le
  have hd := hy.1.dd_pos
  have hs := hy.1.2.1
  have hex : ∃ k : ℕ, R * dd y ≤ dd (rp i k y) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (R * dd y / (2 * y.2))
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hn
    rw [dd_rp]
    have := hy.1.1 i
    have : (0 : ℝ) ≤ n ^ 2 * y.1 i + 2 * n * y.1 i := by positivity
    linarith
  classical
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℕ, R * dd y ≤ dd (rp i m y) ∧ ∀ k < m, dd (rp i k y) < R * dd y :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_le.1 (Nat.find_min hex hk)⟩
  have hm8 : dd (rp i m y) ≤ 8 * (R * dd y) := by
    cases m with
    | zero =>
      rw [rp_zero]
      nlinarith
    | succ m =>
      rw [rp_succ']
      linarith [(hy.1.rp i m).dd_ch_le i, hmin m (Nat.lt_succ_self m)]
  have hRd : 0 < R * dd y := by positivity
  refine ⟨i, m + 1, fun k hk j hj => ⟨Ce_run hy hi2 k hj, ?_⟩, ?_, ?_⟩
  · have h1 := (hy.1.rp i k).dd_ch_le j
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h2 | h2
    · linarith [hmin k h2]
    · subst h2
      linarith
  · rw [rp_succ']
    linarith [(hy.1.rp i m).dd_ch_le i]
  · rw [rp_succ']
    have h1 := h.le (rp i m y) i (hy.1.rp i m)
    have h2 := h.lower hy hi1
    have h3 := h.pos' ((hy.1.rp i m).ch i)
    have h4 : y.2 ≤ (rp i m y).2 := by
      rw [rp_snd]
      have := hy.1.1 i
      have : (0 : ℝ) ≤ m * y.1 i := by positivity
      linarith
    have h5 : dd (rp i m y) ^ (1 - al) ≤ (R * dd y) ^ (1 - al) :=
      Real.rpow_le_rpow_of_nonpos hRd hm (by linarith)
    have h6 : C * (R * dd y) ^ (1 - al) ≤ dd y * (208 * dd y) ^ (-al) := by
      rw [Real.mul_rpow (by linarith) hd.le, Real.mul_rpow (by norm_num) hd.le,
        show (1 : ℝ) - al = -(al - 1) by ring]
      have h7 : dd y ^ (-(al - 1)) = dd y * dd y ^ (-al) := by
        rw [show -(al - 1) = 1 + -al by ring, Real.rpow_add hd, Real.rpow_one]
      rw [h7]
      have h8 : 0 < dd y * dd y ^ (-al) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hR h8.le]
    have h9 := (hy.1.rp i m).1 i
    have h10 : F (ch i (rp i m y)) * (2 * y.2) ≤ y.2 * F y := by
      calc _ ≤ F (ch i (rp i m y)) * (3 * (rp i m y).1 i + 2 * (rp i m y).2) := by
            gcongr
            linarith
        _ ≤ C * dd (rp i m y) ^ (1 - al) := h1
        _ ≤ C * (R * dd y) ^ (1 - al) := by gcongr
        _ ≤ _ := h6.trans h2
    have h11 : (2 * F (ch i (rp i m y))) * y.2 ≤ F y * y.2 := by linarith
    linarith [le_of_mul_le_mul_right h11 hs]

private def pat (K : ℕ) (z : RS) : RS := ch 2 (rp 0 K z)

private theorem dd_pat_le {z : RS} (hz : Dm z) (K : ℕ) : dd (pat K z) ≤ 8 ^ (K + 1) * dd z := by
  rw [pow_succ]
  have h1 := (hz.rp 0 K).dd_ch_le 2
  have h2 := hz.dd_rp_le 0 K
  unfold pat
  linarith

private theorem Har.pat_le {F : RS → ℝ} {C : ℝ} (h : Har F C) (K : ℕ) {z : RS} (hz : Ce z) :
    (320 * 8 ^ (K + 1)) ^ (-al) * F z ≤ F (pat K z) := by
  have ha := al_ge
  have hd := hz.1.1.dd_pos
  have hD : Dm (pat K z) := (hz.1.1.rp 0 K).ch 2
  have hdp := hD.dd_pos
  calc _ ≤ (320 * 8 ^ (K + 1)) ^ (-al) * (dd z / 160) ^ (-al) := by
        gcongr
        exact h.le_Ce hz
    _ = (2 * (8 ^ (K + 1) * dd z)) ^ (-al) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ (2 * dd (pat K z)) ^ (-al) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [dd_pat_le hz.1.1 K]) (by linarith)
    _ ≤ _ := h.pos hD

/-- a pattern value is controlled by the start value -/
private theorem pat_le_of_nonneg {v : RS → ℝ} (K : ℕ) {z : RS} (hz : KK z)
    (hv : ∀ k ≤ K, ∑ j, v (ch j (rp 0 k z)) ≤ v (rp 0 k z))
    (h0 : ∀ x, KK x → dd z ≤ dd x → dd x ≤ 8 ^ (K + 1) * dd z → 0 ≤ v x) : v (pat K z) ≤ v z := by
  have hd := hz.1.dd_pos
  have h1 := run_ge (u := v) 0 (K + 1) (x := z) fun k hk => hv k (by omega)
  have h2 : ∀ k ∈ Finset.range (K + 1), ∀ j, 0 ≤ v (ch j (rp 0 k z)) := by
    intro k hk j
    refine h0 _ ((hz.rp 0 k).ch j) ((hz.1.le_dd_rp 0 k).trans ((hz.1.rp 0 k).dd_lt_ch j).le) ?_
    have h3 := (hz.1.rp 0 k).dd_ch_le j
    have h4 := hz.1.dd_rp_le 0 k
    have h5 : (8 : ℝ) ^ k ≤ 8 ^ K :=
      pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [pow_succ]
    nlinarith
  have h3 : 0 ≤ v (rp 0 (K + 1) z) := h0 _ (hz.rp 0 _) (hz.1.le_dd_rp 0 _) (hz.1.dd_rp_le 0 _)
  have h4 : v (pat K z) ≤ ∑ j ∈ Finset.univ.erase 0, v (ch j (rp 0 K z)) :=
    Finset.single_le_sum (f := fun j => v (ch j (rp 0 K z)))
      (fun j _ => h2 K (Finset.self_mem_range_succ K) j) (by decide : (2 : Fin 3) ∈
          Finset.univ.erase 0)
  have h5 := Finset.single_le_sum (f := fun k => ∑ j ∈ Finset.univ.erase 0, v (ch j (rp 0 k z)))
    (fun k hk => Finset.sum_nonneg fun j _ => h2 k hk j) (Finset.self_mem_range_succ K)
  linarith

private theorem Har.propagate {F : RS → ℝ} {C : ℝ} (h : Har F C) (K : ℕ) :
    ∃ q B : ℝ, 0 ≤ q ∧ q < 1 ∧ 1 ≤ B ∧ ∀ (r : ℕ) (S η c : ℝ) (u : RS → ℝ), 0 ≤ c →
      (∀ x, KK x → ∑ i, u (ch i x) ≤ u x) → (∀ x, KK x → 0 ≤ u x) →
      (∀ z, Ce z → S ≤ dd z → dd z ≤ η → c * F (pat K z) ≤ u (pat K z)) →
      ∀ y, KK y → S ≤ dd y → dd y * B ^ r ≤ η → c * (1 - q ^ r) * F y ≤ u y := by
  have ha := al_ge
  obtain ⟨B₁, hB1, hesc⟩ := h.escape
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (320 * 8 ^ (K + 1)) ^ (-al) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by
    rw [hp]
    refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
    have : (1 : ℝ) ≤ 8 ^ (K + 1) := one_le_pow₀ (by norm_num)
    linarith
  have h8 : (1 : ℝ) ≤ 8 ^ (K + 1) := one_le_pow₀ (by norm_num)
  refine ⟨1 - p / 2, 8 ^ (K + 1) * B₁, by linarith, by linarith, by nlinarith, ?_⟩
  intro r S η c u hc hsup hpos hpat
  have hB : (1 : ℝ) ≤ 8 ^ (K + 1) * B₁ := by nlinarith
  obtain ⟨B, hBdef⟩ : ∃ B, B = 8 ^ (K + 1) * B₁ := ⟨_, rfl⟩
  rw [← hBdef] at hB ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - p / 2 := ⟨_, rfl⟩
  rw [← hq]
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  induction r with
  | zero => intro y hy _ _; simpa using hpos y hy
  | succ r ih =>
    intro y hy hSy hyη
    have hd := hy.1.dd_pos
    have hqr : 0 ≤ q ^ r := pow_nonneg hq0 r
    have hBr : 1 ≤ B ^ r := one_le_pow₀ hB
    obtain ⟨v, hv⟩ : ∃ v : RS → ℝ, v = fun x => u x - c * (1 - q ^ r) * F x := ⟨_, rfl⟩
    have hvs : ∀ x, KK x → ∑ i, v (ch i x) ≤ v x := by
      intro x hx
      rw [hv]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← h.harm x hx.1]
      linarith [hsup x hx]
    have hvn : ∀ x, KK x → dd y ≤ dd x → dd x ≤ B * dd y → 0 ≤ v x := by
      intro x hx h1 h2
      rw [hv]
      refine sub_nonneg.2 (ih x hx (hSy.trans h1) (le_trans ?_ hyη))
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hBr)]
    obtain ⟨i, n, h1, h2, h3⟩ := hesc y hy
    have hBB : B₁ * dd y ≤ B * dd y := by
      rw [hBdef]
      nlinarith [mul_pos (zero_lt_one.trans_le hB1) hd]
    have h4 : ∀ k < n, ∀ j ≠ i, c * q ^ r * p * F (ch j (rp i k y)) ≤ v (ch j (rp i k y)) := by
      intro k hk j hj
      obtain ⟨h5, h6⟩ := h1 k hk j hj
      have hyz : dd y ≤ dd (ch j (rp i k y)) :=
        (hy.1.le_dd_rp i k).trans ((hy.1.rp i k).dd_lt_ch j).le
      have hzB : 8 ^ (K + 1) * dd (ch j (rp i k y)) ≤ B * dd y := by
        rw [hBdef, mul_assoc]
        gcongr
      have h7 := pat_le_of_nonneg (v := v) K h5.1 (fun k _ => hvs _ (h5.1.rp 0 k))
        fun x hx h8 h9 => hvn x hx (hyz.trans h8) (h9.trans hzB)
      have h10 := hpat _ h5 (hSy.trans hyz) (by
        have := h5.1.1.dd_pos
        have h11 : B * dd y ≤ η := by
          refine le_trans ?_ hyη
          rw [pow_succ]
          nlinarith [mul_pos (zero_lt_one.trans_le hB) hd]
        nlinarith)
      have h12 := h.pat_le K h5
      rw [← hp] at h12
      have h13 : c * q ^ r * F (pat K (ch j (rp i k y))) ≤ v (pat K (ch j (rp i k y))) := by
        rw [hv]
        simp only
        linarith
      have h14 : 0 ≤ c * q ^ r := by positivity
      have := mul_le_mul_of_nonneg_left h12 h14
      linarith
    have h5 := run_ge (u := v) i n (x := y) fun k _ => hvs _ (hy.rp i k)
    have h6 : c * q ^ r * p * ∑ k ∈ Finset.range n, ∑ j ∈ Finset.univ.erase i, F (ch j (rp i k y))
        ≤ ∑ k ∈ Finset.range n, ∑ j ∈ Finset.univ.erase i, v (ch j (rp i k y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj =>
        h4 k (Finset.mem_range.1 hk) j (Finset.ne_of_mem_erase hj)
    have h7 := h.sum_run i n hy.1
    have h8 := hvn _ (hy.rp i n) (hy.1.le_dd_rp i n) (h2.trans hBB)
    have h9 : F y / 2 ≤ ∑ k ∈ Finset.range n, ∑ j ∈ Finset.univ.erase i, F (ch j (rp i k y)) := by
      linarith
    have h10 : 0 ≤ c * q ^ r * p := by positivity
    have h11 := mul_le_mul_of_nonneg_left h9 h10
    have h12 : v y = u y - c * (1 - q ^ r) * F y := by rw [hv]
    have h13 : c * (1 - q ^ (r + 1)) * F y = c * (1 - q ^ r) * F y + c * q ^ r * p * (F y / 2) := by
      rw [pow_succ, hq]
      ring
    linarith

private def up (F : RS → ℝ) : Set ℝ :=
  {c | ∃ η > 0, ∀ x, KK x → dd x ≤ η → nn x ≤ c * F x}

private def lo (F : RS → ℝ) : Set ℝ :=
  {c | ∃ η > 0, ∀ x, KK x → dd x ≤ η → c * F x ≤ nn x}

private theorem Har.lo_le_up {F : RS → ℝ} {C : ℝ} (h : Har F C) {c c' : ℝ} (h1 : c ∈ lo F)
    (h2 : c' ∈ up F) : c ≤ c' := by
  obtain ⟨η, hη, h1⟩ := h1
  obtain ⟨η', hη', h2⟩ := h2
  have ht : 0 < min η η' / 4 := by positivity
  have h3 : dd ((min η η' / 4) • ee) = min η η' := by
    rw [dd_smul_real, dd_ee]
    ring
  have h4 := KK_ee.smul ht
  have h5 := (h1 _ h4 (h3.le.trans (min_le_left _ _))).trans (h2 _ h4 (h3.le.trans (min_le_right _
      _)))
  exact le_of_mul_le_mul_right h5 (h.pos' h4.1)

private theorem pat_bounds {z : RS} (hz : Ce z) (k : ℕ) :
    ((k : ℝ) ^ 2 * z.1 0) • ee ≤ pat k z ∧ pat k z ≤ (((k : ℝ) + 321) ^ 2 * z.1 0) • ee := by
  obtain ⟨h0, h1, -⟩ := hz
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have a0 := h0.1.1 0
  have a1 := h0.1.1 1
  have a2 := h0.1.1 2
  have a3 := h0.1.2.1
  have b0 := h1 0
  have b1 := h0.1.le_dd 1
  have b2 := h0.1.le_dd 2
  have b3 := h0.1.snd_le
  have e2 : (pat k z).1 2 = z.1 2 + 2 * k * z.2 + k ^ 2 * z.1 0 := by
    rw [pat, ch_self, rp_ne (by decide)]
  have e0 : (pat k z).1 0 = z.1 0 + (z.1 2 + 2 * k * z.2 + k ^ 2 * z.1 0)
      + 2 * (z.2 + k * z.1 0) := by
    rw [pat, ch_ne (by decide), rp_self, rp_ne (j := 2) (by decide), rp_snd]
  have e1 : (pat k z).1 1 = (z.1 1 + 2 * k * z.2 + k ^ 2 * z.1 0)
      + (z.1 2 + 2 * k * z.2 + k ^ 2 * z.1 0) + 2 * (z.2 + k * z.1 0) := by
    rw [pat, ch_ne (by decide), rp_ne (by decide), rp_ne (by decide), rp_snd]
  have e3 : (pat k z).2 = z.2 + k * z.1 0 + (z.1 2 + 2 * k * z.2 + k ^ 2 * z.1 0) := by
    rw [pat, ch_snd, rp_ne (by decide), rp_snd]
  have c1 : 0 ≤ (k : ℝ) * z.2 := by positivity
  have c2 : 0 ≤ (k : ℝ) * z.1 0 := by positivity
  have c3 : (k : ℝ) * z.2 ≤ 40 * (k * z.1 0) := by
    have : z.2 ≤ 40 * z.1 0 := by linarith
    nlinarith
  constructor
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
        change _ * ee.1 0 ≤ (pat k z).1 0
        rw [e0]
        simp only [ee, Matrix.cons_val_zero]
        nlinarith
      · change _ * ee.1 1 ≤ (pat k z).1 1
        rw [e1]
        simp only [ee, Matrix.cons_val_one, Matrix.cons_val_zero]
        nlinarith
      · change _ * ee.1 2 ≤ (pat k z).1 2
        rw [e2]
        simp only [ee, Matrix.cons_val]
        nlinarith
    · change _ * ee.2 ≤ (pat k z).2
      rw [e3]
      simp only [ee]
      nlinarith
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · change (pat k z).1 0 ≤ _ * ee.1 0
        rw [e0]
        simp only [ee, Matrix.cons_val_zero]
        nlinarith
      · change (pat k z).1 1 ≤ _ * ee.1 1
        rw [e1]
        simp only [ee, Matrix.cons_val_one, Matrix.cons_val_zero]
        nlinarith
      · change (pat k z).1 2 ≤ _ * ee.1 2
        rw [e2]
        simp only [ee, Matrix.cons_val]
        nlinarith
    · change (pat k z).2 ≤ _ * ee.2
      rw [e3]
      simp only [ee]
      nlinarith

private theorem Har.F_ray {F : RS → ℝ} {C : ℝ} (h : Har F C) {t : ℝ} (ht : 0 < t) :
    F (t • ee) = t ^ (-al) := by
  rw [h.smul _ _ Dm_ee ht, h.one, mul_one]

private theorem Har.near_sup {F : RS → ℝ} {C M : ℝ} (h : Har F C) (hM : IsGLB (up F) M) {Cu : ℝ}
    (hCu : 0 < Cu) (hnn : ∀ x, Dm x → nn x ≤ Cu * F x) {S : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) :
    ∃ y, KK y ∧ S ≤ dd y ∧ dd y ≤ 8 * S ∧ (M - 2 * (Cu * S ^ al)) * F y < nn y := by
  by_contra hcon
  push Not at hcon
  have h1 : M - Cu * S ^ al ∈ up F := by
    refine ⟨S, hS, fun x hx hxS => ?_⟩
    have h2 := cut_le h hS hS1 (fun y h1 h2 h3 => hcon y h1 h2 h3) hx hxS
    have h3 := hnn _ (hx.1.smul (inv_pos.2 hS))
    rw [h.smul _ _ hx.1 (inv_pos.2 hS), Real.inv_rpow hS.le, Real.rpow_neg hS.le, inv_inv] at h3
    linarith
  have h2 := hM.1 h1
  have h3 : 0 < Cu * S ^ al := by positivity
  linarith

private theorem Har.window {F : RS → ℝ} {C M Q : ℝ} (h : Har F C) (hM : IsGLB (up F) M)
    (hQ : Q < M) (L : ℕ) : ∃ z, Ce z ∧ ∀ k ≤ L, Q * F (pat k z) ≤ nn (pat k z) := by
  have ha := al_ge
  obtain ⟨Cu, hCu, hnn⟩ := h.nn_le
  obtain ⟨B₁, hB1, hesc⟩ := h.escape
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (320 * 8 ^ (L + 1)) ^ (-al) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = p * (M - Q) / 2 := ⟨_, rfl⟩
  have he0 : 0 < e := by
    have : 0 < M - Q := by linarith
    rw [he]
    positivity
  obtain ⟨c1, ⟨η0, hη0, hc1⟩, hMc, hcM⟩ := hM.exists_between (show M < M + e / 4 by linarith)
  obtain ⟨η, hη⟩ : ∃ η, η = min (min η0 1) (e / (6 * Cu)) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ η0 := hη ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ 1 := hη ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : Cu * η ≤ e / 6 := by
    have : η ≤ e / (6 * Cu) := hη ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hηa : η ^ al ≤ η := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hηpos hη2 (show (1 : ℝ) ≤ al by linarith)
  have h8 : (1 : ℝ) ≤ 8 ^ (L + 1) := one_le_pow₀ (by norm_num)
  obtain ⟨S, hS⟩ : ∃ S, S = η / (8 ^ (L + 1) * (8 * B₁)) := ⟨_, rfl⟩
  have hSpos : 0 < S := by rw [hS]; positivity
  have hSη : 8 ^ (L + 1) * (B₁ * (8 * S)) = η := by
    rw [hS]
    field_simp
  have hSB : B₁ * (8 * S) ≤ η := by
    rw [← hSη]
    exact le_mul_of_one_le_left (by positivity) h8
  have hS2 : 8 * S ≤ η := le_trans (le_mul_of_one_le_left (by positivity) hB1) hSB
  obtain ⟨y, hy, hy1, hy2, hy3⟩ := h.near_sup hM hCu hnn hSpos (by linarith)
  obtain ⟨G, hG⟩ : ∃ G : RS → ℝ, G = fun x => c1 * F x - nn x + nn (η⁻¹ • x) := ⟨_, rfl⟩
  have hGs : ∀ x, KK x → dd x ≤ η → ∑ i, G (ch i x) ≤ G x := by
    intro x hx hxη
    rw [hG]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← h.harm x hx.1, nn_rec hx.1, ite_eq_left (hxη.trans hη2),
      nn_rec (hx.1.smul (inv_pos.2 hηpos)), dd_smul_real,
      ite_eq_left (by rw [inv_mul_le_iff₀ hηpos]; linarith)]
    simp only [ch_smul]
    linarith
  have hGn : ∀ x, KK x → dd x ≤ η → 0 ≤ G x := by
    intro x hx hxη
    rw [hG]
    have := hc1 x hx (hxη.trans hη1)
    have := nn_nonneg (η⁻¹ • x)
    simp only
    linarith
  have hFy := h.pos' hy.1
  have hyd := hy.1.dd_pos
  have hGy : G y < e * F y := by
    have h3 := hnn _ (hy.1.smul (inv_pos.2 hηpos))
    rw [h.smul _ _ hy.1 (inv_pos.2 hηpos), Real.inv_rpow hηpos.le, Real.rpow_neg hηpos.le,
      inv_inv] at h3
    have h4 : S ^ al ≤ η ^ al := by
      gcongr
      linarith
    have h5 : c1 - (M - 2 * (Cu * S ^ al)) + Cu * η ^ al ≤ e := by
      have h6 := mul_le_mul_of_nonneg_left h4 hCu.le
      have h7 := mul_le_mul_of_nonneg_left hηa hCu.le
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 hFy.le
    rw [hG]
    simp only
    linarith
  obtain ⟨i, n, h1, h2, h3⟩ := hesc y hy
  have hle : ∀ x, dd x ≤ B₁ * dd y → 8 ^ (L + 1) * dd x ≤ η := by
    intro x hx
    rw [← hSη]
    gcongr
    refine hx.trans ?_
    gcongr
  have hle' : ∀ x, dd x ≤ B₁ * dd y → dd x ≤ η := by
    intro x hx
    refine hx.trans (le_trans ?_ hSB)
    gcongr
  have hex : ∃ k < n, ∃ j, j ≠ i ∧ G (ch j (rp i k y)) ≤ 2 * e * F (ch j (rp i k y)) := by
    by_contra hcon
    push Not at hcon
    have h4 := run_ge (u := G) i n (x := y) fun k hk => by
      obtain ⟨j, hj⟩ : ∃ j, j ≠ i := exists_ne i
      exact hGs _ (hy.rp i k) (hle' _ (((hy.1.rp i k).dd_lt_ch j).le.trans (h1 k hk j hj).2))
    have h5 := hGn _ (hy.rp i n) (hle' _ h2)
    have h6 := h.sum_run i n hy.1
    have h7 : 2 * e * ∑ k ∈ Finset.range n, ∑ j ∈ Finset.univ.erase i, F (ch j (rp i k y))
        ≤ ∑ k ∈ Finset.range n, ∑ j ∈ Finset.univ.erase i, G (ch j (rp i k y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj =>
        (hcon k (Finset.mem_range.1 hk) j (Finset.ne_of_mem_erase hj)).le
    have h8 : F y / 2 ≤ ∑ k ∈ Finset.range n, ∑ j ∈ Finset.univ.erase i, F (ch j (rp i k y)) := by
      linarith
    have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 2 * e)
    linarith
  obtain ⟨k0, hk0, j, hj, hz⟩ := hex
  obtain ⟨hzC, hzB⟩ := h1 k0 hk0 j hj
  generalize ch j (rp i k0 y) = z at hz hzC hzB
  refine ⟨z, hzC, fun k hk => ?_⟩
  have hzd := hzC.1.1.dd_pos
  have hzη := hle z hzB
  have hkL : (8 : ℝ) ^ (k + 1) ≤ 8 ^ (L + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 := pat_le_of_nonneg (v := G) k hzC.1
    (fun l hl => hGs _ (hzC.1.rp 0 l) (((hzC.1.1.dd_rp_le 0 l).trans (by
      gcongr
      · norm_num
      · omega)).trans hzη))
    fun x hx _ hx2 => hGn x hx (hx2.trans (le_trans (by gcongr) hzη))
  have h5 := h.pat_le k hzC
  have h6 : p ≤ (320 * 8 ^ (k + 1)) ^ (-al) := by
    rw [hp]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
  have hFz := h.pos' hzC.1.1
  have h7 : p * F z ≤ F (pat k z) := (mul_le_mul_of_nonneg_right h6 hFz.le).trans h5
  have h8 : G (pat k z) ≤ (M - Q) * F (pat k z) := by
    refine h4.trans (hz.trans ?_)
    have := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ M - Q)
    rw [he]
    linarith
  have h9 : 0 < F (pat k z) := lt_of_lt_of_le (by positivity) h7
  have h10 : G (pat k z) = c1 * F (pat k z) - nn (pat k z) + nn (η⁻¹ • pat k z) := by rw [hG]
  have h11 := nn_nonneg (η⁻¹ • pat k z)
  have h12 := mul_le_mul_of_nonneg_right hMc h9.le
  linarith

private theorem Har.core {F : RS → ℝ} {C M Q : ℝ} (h : Har F C) (hM : IsGLB (up F) M)
    (hQ0 : 0 < Q) (hQ : Q < M) {K : ℕ} (hK : 2 ≤ K) : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ r : ℕ,
      Q * (((((K : ℝ) + 321) / (K - 1)) ^ 2) ^ (-al)) ^ 2 * (1 - q ^ r) ∈ lo F := by
  have ha := al_ge
  obtain ⟨q, B, hq0, hq1, hB, hprop⟩ := h.propagate K
  refine ⟨q, hq0, hq1, fun r => ?_⟩
  have hBr : 1 ≤ B ^ r := one_le_pow₀ hB
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨L, hL⟩ := exists_nat_gt ((K : ℝ) + 1280 * B ^ r * (K + 321) ^ 2)
  have hBK : 0 < 1280 * B ^ r * ((K : ℝ) + 321) ^ 2 := by positivity
  have hL2 : 1280 * B ^ r * ((K : ℝ) + 321) ^ 2 ≤ (L : ℝ) ^ 2 := by nlinarith
  obtain ⟨z, hz, hzL⟩ := h.window hM hQ L
  obtain ⟨a, haa⟩ : ∃ a : ℝ, a = ((K : ℝ) + 321) / (K - 1) := ⟨_, rfl⟩
  have haK : a * (K - 1) = K + 321 := by
    rw [haa, div_mul_cancel₀]
    linarith
  have ha0 : 0 < a := by
    rw [haa]
    have : (0 : ℝ) < K - 1 := by linarith
    positivity
  rw [← haa]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = z.1 0 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ hz.1.1.1 0
  have ray : ∀ τ, (K : ℝ) ^ 2 * ρ ≤ τ → τ ≤ (L : ℝ) ^ 2 * ρ →
      Q * (a ^ 2) ^ (-al) * τ ^ (-al) ≤ nn (τ • ee) := by
    intro τ h1 h2
    have hτ : 0 < τ := lt_of_lt_of_le (by positivity) h1
    classical
    have hex : ∃ k : ℕ, τ ≤ (k : ℝ) ^ 2 * ρ := ⟨L, h2⟩
    obtain ⟨k, hk, hkL, hkm⟩ : ∃ k : ℕ, τ ≤ (k : ℝ) ^ 2 * ρ ∧ k ≤ L ∧
        ∀ m < k, (m : ℝ) ^ 2 * ρ < τ :=
      ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex h2, fun m hm => not_le.1 (Nat.find_min
          hex hm)⟩
    have hKk : (K : ℝ) ≤ k := by
      have h3 : (K : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := le_of_mul_le_mul_right (h1.trans hk) hρ0
      exact le_of_sq_le_sq h3 (Nat.cast_nonneg k)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by
      have : K ≤ k := by exact_mod_cast hKk
      omega⟩
    have h3 := hkm m (Nat.lt_succ_self m)
    push_cast at hKk hk
    have h4 : (m : ℝ) + 1 + 321 ≤ a * m := by
      have h5 : ((m : ℝ) + 1 + 321) * (K - 1) ≤ a * m * (K - 1) := by
        have : a * m * (K - 1) = (K + 321) * m := by rw [← haK]; ring
        rw [this]
        nlinarith
      exact le_of_mul_le_mul_right h5 (by linarith)
    have h5 := pat_bounds hz (m + 1)
    have h6 := hzL (m + 1) hkL
    rw [← hρ] at h5
    push_cast at h5
    have hKp : KK (pat (m + 1) z) := (hz.1.rp 0 _).ch 2
    have h7 : (((m : ℝ) + 1 + 321) ^ 2 * ρ) ^ (-al) ≤ F (pat (m + 1) z) := by
      rw [← h.F_ray (by positivity)]
      exact h.anti _ _ hKp.1 (Dm_ee.smul (by positivity)) h5.2
    have h8 : (a ^ 2 * τ) ^ (-al) ≤ (((m : ℝ) + 1 + 321) ^ 2 * ρ) ^ (-al) := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      calc ((m : ℝ) + 1 + 321) ^ 2 * ρ ≤ (a * m) ^ 2 * ρ := by gcongr
        _ = a ^ 2 * ((m : ℝ) ^ 2 * ρ) := by ring
        _ ≤ _ := by gcongr
    have h9 : nn (pat (m + 1) z) ≤ nn (τ • ee) := by
      refine nn_anti (Dm_ee.smul hτ) (le_trans ?_ h5.1)
      have h10 : (0 : RS) ≤ ee := ⟨fun i => (Dm_ee.1 i).le, Dm_ee.2.1.le⟩
      exact smul_le_smul_of_nonneg_right hk h10
    rw [mul_assoc, ← Real.mul_rpow (by positivity) hτ.le]
    exact (mul_le_mul_of_nonneg_left (h8.trans h7) hQ0.le).trans (h6.trans h9)
  have hθ : 0 < (a ^ 2) ^ (-al) := by positivity
  have hfin := fun y (hy : KK y) (h1 : 80 * ρ ≤ dd y) (h2 : dd y ≤ 8 * (80 * ρ)) =>
    hprop r (80 * ρ) ((L : ℝ) ^ 2 * ρ / (2 * (K + 321) ^ 2)) (Q * ((a ^ 2) ^ (-al)) ^ 2) nn
      (by positivity) (fun x hx => by
        rw [nn_rec hx.1]
        split_ifs <;> linarith) (fun x _ => nn_nonneg x) (fun w hw h3 h4 => by
        have hw0 := hw.1.1.1 0
        have h5 := pat_bounds hw K
        have h6 : dd w ≤ 80 * w.1 0 := hw.2.1 0
        have h7 := hw.1.1.le_dd 0
        have h8 : ρ ≤ w.1 0 := by linarith
        rw [le_div_iff₀ (by positivity)] at h4
        have h9 := ray (((K : ℝ) + 321) ^ 2 * w.1 0) (by gcongr; linarith) (by nlinarith)
        have hKp : KK (pat K w) := (hw.1.rp 0 _).ch 2
        have h10 := nn_anti hKp.1 h5.2
        have h11 := h.anti _ _ (Dm_ee.smul (by positivity)) hKp.1 h5.1
        rw [h.F_ray (by positivity)] at h11
        have h12 : (a ^ 2) ^ (-al) * ((K : ℝ) ^ 2 * w.1 0) ^ (-al)
            ≤ (((K : ℝ) + 321) ^ 2 * w.1 0) ^ (-al) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          have h13 : (K : ℝ) + 321 ≤ a * K := by nlinarith
          calc ((K : ℝ) + 321) ^ 2 * w.1 0 ≤ (a * K) ^ 2 * w.1 0 := by gcongr
            _ = _ := by ring
        calc _ ≤ Q * ((a ^ 2) ^ (-al)) ^ 2 * ((K : ℝ) ^ 2 * w.1 0) ^ (-al) := by gcongr
          _ = Q * (a ^ 2) ^ (-al) * ((a ^ 2) ^ (-al) * ((K : ℝ) ^ 2 * w.1 0) ^ (-al)) := by ring
          _ ≤ Q * (a ^ 2) ^ (-al) * (((K : ℝ) + 321) ^ 2 * w.1 0) ^ (-al) := by gcongr
          _ ≤ _ := h9.trans h10) y hy h1 (by
        rw [le_div_iff₀ (by positivity)]
        have h3 := mul_le_mul_of_nonneg_right hL2 hρ0.le
        have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ B ^ r * (2 * ((K : ℝ) + 321)
            ^ 2))
        linarith)
  exact ⟨80 * ρ, by positivity, fun x hx hxS => cut_ge h (by positivity) hfin hx hxS⟩

private theorem count_asymp : ∃ (F : RS → ℝ) (κ : ℝ), 0 < κ ∧ (∀ x, KK x → 0 < F x) ∧
    ∀ x, KK x → Tendsto (fun t : ℝ => t ^ al * nn (t • x)) (𝓝[>] 0) (𝓝 (κ * F x)) := by
  have ha := al_ge
  obtain ⟨F, C, h⟩ := exists_har
  obtain ⟨Cu, hCu, hnn⟩ := h.nn_le
  obtain ⟨cl, hcl, hln⟩ := h.le_nn
  have h1 : Cu ∈ up F := ⟨1, one_pos, fun x hx _ => hnn x hx.1⟩
  have h2 : cl ∈ lo F := ⟨1 / 2, by norm_num, hln⟩
  have hM : IsGLB (up F) (sInf (up F)) :=
    isGLB_csInf ⟨Cu, h1⟩ ⟨cl, fun c hc => h.lo_le_up h2 hc⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = sInf (up F) := ⟨_, rfl⟩
  rw [← hMdef] at hM
  have hMpos : 0 < M := hcl.trans_le (hM.2 fun c hc => h.lo_le_up h2 hc)
  have hmono : ∀ {a b}, a ≤ b → b ∈ lo F → a ∈ lo F := by
    rintro a b hab ⟨η, hη, hb⟩
    exact ⟨η, hη, fun x hx hx2 => (mul_le_mul_of_nonneg_right hab (h.pos' hx.1).le).trans (hb x hx
        hx2)⟩
  have hlo : ∀ Q, Q < M → Q ∈ lo F := by
    intro Q hQ
    obtain ⟨Q', hQ1, hQ2⟩ := exists_between (max_lt hQ hMpos)
    have hQ'0 : 0 < Q' := (le_max_right _ _).trans_lt hQ1
    have hQ'1 : Q < Q' := (le_max_left _ _).trans_lt hQ1
    have hlim : Tendsto (fun K : ℕ => Q' * (((((K : ℝ) + 321) / (K - 1)) ^ 2) ^ (-al)) ^ 2) atTop
        (𝓝 (Q' * (((1 : ℝ) ^ 2) ^ (-al)) ^ 2)) := by
      have h3 : Tendsto (fun K : ℕ => ((K : ℝ) + 321) / (K - 1)) atTop (𝓝 1) := by
        have h4 : Tendsto (fun K : ℕ => 1 + 322 / ((K : ℝ) - 1)) atTop (𝓝 (1 + 0)) := by
          refine tendsto_const_nhds.add (Tendsto.const_div_atTop ?_ _)
          exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        rw [add_zero] at h4
        refine h4.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with K hK
        have : (2 : ℝ) ≤ K := by exact_mod_cast hK
        have : (K : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      exact (((h3.pow 2).rpow_const (Or.inl (by norm_num))).pow 2).const_mul Q'
    rw [one_pow, Real.one_rpow, one_pow, mul_one] at hlim
    obtain ⟨K, hK1, hK2⟩ := ((hlim.eventually (lt_mem_nhds hQ'1)).and (eventually_ge_atTop
        2)).exists
    obtain ⟨q, hq0, hq1, hq⟩ := h.core hM hQ'0 hQ2 hK2
    have hlim2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_sub 1).const_mul
      (Q' * (((((K : ℝ) + 321) / (K - 1)) ^ 2) ^ (-al)) ^ 2)
    rw [sub_zero, mul_one] at hlim2
    obtain ⟨r, hr⟩ := (hlim2.eventually (lt_mem_nhds hK1)).exists
    exact hmono hr.le (hq r)
  refine ⟨F, M, hMpos, fun x hx => h.pos' hx.1, fun x hx => ?_⟩
  have hF := h.pos' hx.1
  have hd := hx.1.dd_pos
  have hres : ∀ η > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ dd (t • x) ≤ η := by
    intro η hη
    have : ∀ᶠ t : ℝ in 𝓝[>] 0, t < η / dd x :=
      nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
    filter_upwards [this, self_mem_nhdsWithin] with t h3 h4
    rw [lt_div_iff₀ hd] at h3
    exact ⟨h4, by rw [dd_smul_real]; exact h3.le⟩
  have hsc : ∀ t c : ℝ, 0 < t → t ^ al * (c * F (t • x)) = c * F x := by
    intro t c ht
    rw [h.smul _ _ hx.1 ht, Real.rpow_neg ht.le]
    have : t ^ al ≠ 0 := by positivity
    field_simp
  refine tendsto_order.2 ⟨fun a ha' => ?_, fun a ha' => ?_⟩
  · rw [← div_lt_iff₀ hF] at ha'
    obtain ⟨Q, hQ1, hQ2⟩ := exists_between ha'
    obtain ⟨η, hη, h3⟩ := hlo Q hQ2
    filter_upwards [hres η hη] with t ht
    have h4 := mul_le_mul_of_nonneg_left (h3 _ (hx.smul ht.1) ht.2) (Real.rpow_nonneg ht.1.le al)
    rw [hsc t Q ht.1] at h4
    rw [div_lt_iff₀ hF] at hQ1
    linarith
  · rw [gt_iff_lt, ← lt_div_iff₀ hF] at ha'
    obtain ⟨Q, ⟨η, hη, h3⟩, -, hQ2⟩ := hM.exists_between ha'
    filter_upwards [hres η hη] with t ht
    have h4 := mul_le_mul_of_nonneg_left (h3 _ (hx.smul ht.1) ht.2) (Real.rpow_nonneg ht.1.le al)
    rw [hsc t Q ht.1] at h4
    rw [lt_div_iff₀ hF] at hQ2
    linarith

private noncomputable def bb (v w : ℝ × ℂ × ℝ) : ℝ :=
  v.2.1.re * w.2.1.re + v.2.1.im * w.2.1.im - (v.1 * w.2.2 + v.2.2 * w.1) / 2

private theorem bb_comm (v w : ℝ × ℂ × ℝ) : bb v w = bb w v := by
  simp only [bb]
  ring

private theorem bb_add_left (u v w : ℝ × ℂ × ℝ) : bb (u + v) w = bb u w + bb v w := by
  simp [bb]
  ring

private theorem bb_smul_left (t : ℝ) (v w : ℝ × ℂ × ℝ) : bb (t • v) w = t * bb v w := by
  simp [bb]
  ring

private theorem bb_add_right (u v w : ℝ × ℂ × ℝ) : bb u (v + w) = bb u v + bb u w := by
  rw [bb_comm, bb_add_left, bb_comm v, bb_comm w]

private theorem bb_smul_right (t : ℝ) (v w : ℝ × ℂ × ℝ) : bb v (t • w) = t * bb v w := by
  rw [bb_comm, bb_smul_left, bb_comm w]

private noncomputable def cvec (C : PlaneCircle) : ℝ × ℂ × ℝ :=
  (C.radius⁻¹, (C.radius⁻¹ : ℝ) • C.center, (Complex.normSq C.center - C.radius ^ 2) / C.radius)

private theorem bb_cvec_self (C : PlaneCircle) : bb (cvec C) (cvec C) = 1 := by
  have h := C.radius_pos
  simp only [bb, cvec, Complex.normSq_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

private noncomputable def pvec (z : ℂ) : ℝ × ℂ × ℝ := (1, z, Complex.normSq z)

private theorem mem_iff_bb (C : PlaneCircle) (z : ℂ) :
    z ∈ (C.toSphere : Set ℂ) ↔ bb (pvec z) (cvec C) = 0 := by
  have h := C.radius_pos
  have h1 : bb (pvec z) (cvec C)
      = (C.radius ^ 2 - ((z.re - C.center.re) ^ 2 + (z.im - C.center.im) ^ 2)) / (2 *
          C.radius) := by
    simp only [bb, cvec, pvec, Complex.normSq_apply, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring
  rw [h1, div_eq_zero_iff, or_iff_left (by positivity), EuclideanGeometry.Sphere.mem_coe,
    EuclideanGeometry.mem_sphere, Complex.dist_eq_re_im, Real.sqrt_eq_iff_eq_sq (by positivity)
        h.le]
  constructor <;> intro h <;> linarith

private theorem bb_pvec_null {N : ℝ × ℂ × ℝ} (hN : bb N N = 0) (h1 : N.1 ≠ 0) (z : ℂ) :
    bb (pvec z) N = 0 ↔ z = (N.1⁻¹ : ℝ) • N.2.1 := by
  have h2 : N.2.2 = (N.2.1.re ^ 2 + N.2.1.im ^ 2) / N.1 := by
    rw [eq_div_iff h1]
    simp only [bb] at hN
    linarith
  have h3 : bb (pvec z) N
      = - (N.1 / 2) * ((z.re - N.1⁻¹ * N.2.1.re) ^ 2 + (z.im - N.1⁻¹ * N.2.1.im) ^ 2) := by
    simp only [bb, pvec, h2, Complex.normSq_apply]
    field_simp
    ring
  rw [h3]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (by simpa using h1)
    · apply Complex.ext
      · simp
        nlinarith [sq_nonneg (z.re - N.1⁻¹ * N.2.1.re), sq_nonneg (z.im - N.1⁻¹ * N.2.1.im)]
      · simp
        nlinarith [sq_nonneg (z.re - N.1⁻¹ * N.2.1.re), sq_nonneg (z.im - N.1⁻¹ * N.2.1.im)]
  · rintro rfl
    simp

private theorem tangentAt_of_bb {C D : PlaneCircle} {a b : ℝ}
    (hab : bb (a • cvec C + b • cvec D) (a • cvec C + b • cvec D) = 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hz : (a • cvec C + b • cvec D).1 ≠ 0) (hB : a * b * bb (cvec C) (cvec D) = -1)
    (ha2 : a ^ 2 = 1) (hb2 : b ^ 2 = 1) :
    TangentAt C D (((a • cvec C + b • cvec D).1⁻¹ : ℝ) • (a • cvec C + b • cvec D).2.1) := by
  set N := a • cvec C + b • cvec D with hN
  have hself := bb_cvec_self
  rw [TangentAt]
  ext z
  rw [Set.mem_inter_iff, mem_iff_bb, mem_iff_bb, Set.mem_singleton_iff, ← bb_pvec_null hab hz]
  constructor
  · rintro ⟨h1, h2⟩
    rw [hN, bb_add_right, bb_smul_right, bb_smul_right, h1, h2]
    simp
  · intro h
    have hz' := (bb_pvec_null hab hz z).1 h
    have h4 : pvec z = (N.1⁻¹ : ℝ) • N := by
      have h5 : N.2.2 = (N.2.1.re ^ 2 + N.2.1.im ^ 2) / N.1 := by
        rw [eq_div_iff hz]
        simp only [bb] at hab
        linarith
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [pvec, hz]
      · simpa [pvec] using hz'
      · rw [hz']
        simp [pvec, h5, Complex.normSq_apply]
        field_simp
    have h6 : bb N (cvec C) = 0 := by
      rw [hN, bb_add_left, bb_smul_left, bb_smul_left, hself, bb_comm (cvec D)]
      have : a * (a * 1 + b * bb (cvec C) (cvec D)) = 0 := by linear_combination ha2 + hB
      exact (mul_eq_zero.1 this).resolve_left ha
    have h7 : bb N (cvec D) = 0 := by
      rw [hN, bb_add_left, bb_smul_left, bb_smul_left, hself]
      have : b * (a * bb (cvec C) (cvec D) + b * 1) = 0 := by linear_combination hb2 + hB
      exact (mul_eq_zero.1 this).resolve_left hb
    rw [h4, bb_smul_left, bb_smul_left, h6, h7]
    simp

private theorem bb_cvec (C D : PlaneCircle) :
    bb (cvec C) (cvec D) = (C.radius ^ 2 + D.radius ^ 2
      - ((C.center.re - D.center.re) ^ 2 + (C.center.im - D.center.im) ^ 2))
        / (2 * C.radius * D.radius) := by
  have h := C.radius_pos
  have h' := D.radius_pos
  simp only [bb, cvec, Complex.normSq_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

private theorem mem_iff_sq (C : PlaneCircle) (z : ℂ) :
    z ∈ (C.toSphere : Set ℂ)
      ↔ (z.re - C.center.re) ^ 2 + (z.im - C.center.im) ^ 2 = C.radius ^ 2 := by
  rw [EuclideanGeometry.Sphere.mem_coe, EuclideanGeometry.mem_sphere, Complex.dist_eq_re_im,
    Real.sqrt_eq_iff_eq_sq (by positivity) C.radius_pos.le]

private theorem circle_ext {C D : PlaneCircle} (h1 : C.center = D.center)
    (h2 : C.radius = D.radius) : C = D := by
  obtain ⟨⟨c, r⟩, h⟩ := C
  obtain ⟨⟨c', r'⟩, h'⟩ := D
  simp only at h1 h2
  subst h1 h2
  rfl

private theorem bb_sq_of_tangentAt {C D : PlaneCircle} {p : ℂ} (h : TangentAt C D p) (hne : C ≠ D) :
    bb (cvec C) (cvec D) ^ 2 = 1 := by
  have hr := C.radius_pos
  have hr' := D.radius_pos
  have hp : p ∈ (C.toSphere : Set ℂ) ∩ D.toSphere := by
    rw [show (C.toSphere : Set ℂ) ∩ D.toSphere = {p} from h]
    rfl
  have hu : ∀ z, z ∈ (C.toSphere : Set ℂ) → z ∈ (D.toSphere : Set ℂ) → z = p := by
    intro z h1 h2
    have : z ∈ (C.toSphere : Set ℂ) ∩ D.toSphere := ⟨h1, h2⟩
    rwa [show (C.toSphere : Set ℂ) ∩ D.toSphere = {p} from h] at this
  have h1 := (mem_iff_sq C p).1 hp.1
  have h2 := (mem_iff_sq D p).1 hp.2
  rw [bb_cvec, div_pow, div_eq_one_iff_eq (by positivity)]
  obtain ⟨a, ha⟩ : ∃ a, a = D.center.re - C.center.re := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = D.center.im - C.center.im := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = p.re - C.center.re := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = p.im - C.center.im := ⟨_, rfl⟩
  have e1 : x ^ 2 + y ^ 2 = C.radius ^ 2 := by rw [hx, hy, h1]
  have e2 : (x - a) ^ 2 + (y - b) ^ 2 = D.radius ^ 2 := by
    rw [hx, hy, ha, hb, ← h2]
    ring
  have hL : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h0
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    refine hne (circle_ext (Complex.ext (by linarith) (by linarith)) ?_)
    rw [ha0, hb0] at e2
    nlinarith
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (x * a + y * b) / (a ^ 2 + b ^ 2) := ⟨_, rfl⟩
  have ht' : t * (a ^ 2 + b ^ 2) = 2 * (x * a + y * b) := by
    rw [ht]
    field_simp
  have h3 := hu ⟨C.center.re + (t * a - x), C.center.im + (t * b - y)⟩
    ((mem_iff_sq _ _).2 (by
      simp only
      linear_combination e1 + t * ht'))
    ((mem_iff_sq _ _).2 (by
      simp only
      have e3 : D.center.re = C.center.re + a := by rw [ha]; ring
      have e4 : D.center.im = C.center.im + b := by rw [hb]; ring
      rw [e3, e4]
      linear_combination e2 + (t - 2) * ht'))
  have e5 : t * a = 2 * x := by
    have := congrArg Complex.re h3
    simp only at this
    linarith
  have e6 : t * b = 2 * y := by
    have := congrArg Complex.im h3
    simp only at this
    linarith
  have e7 : x * b - y * a = 0 := by linear_combination (-b / 2) * e5 + (a / 2) * e6
  have e8 : (C.center.re - D.center.re) ^ 2 + (C.center.im - D.center.im) ^ 2 = a ^ 2 + b ^ 2 := by
    rw [ha, hb]
    ring
  rw [e8, ← e1, ← e2]
  have e9 : (2 * C.radius * D.radius) ^ 2 = 4 * (x ^ 2 + y ^ 2) * ((x - a) ^ 2 + (y - b) ^ 2) := by
    rw [e1, e2]
    ring
  rw [mul_pow, mul_pow] at e9 ⊢
  rw [e1, e2] at e9 ⊢
  rw [← e1, ← e2]
  linear_combination (-4 * (x * b - y * a)) * e7

private abbrev VV := ℝ × ℂ × ℝ

private def GG (q : Fin 4 → VV) : Prop := ∀ i j, bb (q i) (q j) = if i = j then 1 else -1

private noncomputable def refl (i : Fin 4) (q : Fin 4 → VV) : Fin 4 → VV :=
  Function.update q i ((2 : ℝ) • (∑ j, q j) - (3 : ℝ) • q i)

private theorem bb_sub_left (u v w : VV) : bb (u - v) w = bb u w - bb v w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, bb_add_left, bb_smul_left]
  ring

private theorem bb_sum_left {ι : Type*} (s : Finset ι) (f : ι → VV) (w : VV) :
    bb (∑ i ∈ s, f i) w = ∑ i ∈ s, bb (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bb]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bb_add_left, ih]

private theorem GG.sum_left {q : Fin 4 → VV} (h : GG q) (j : Fin 4) : bb (∑ i, q i) (q j) = -2 := by
  rw [bb_sum_left, Fin.sum_univ_four]
  simp only [h _ _]
  fin_cases j <;> norm_num

private theorem GG.new_left {q : Fin 4 → VV} (h : GG q) (i j : Fin 4) :
    bb ((2 : ℝ) • (∑ j, q j) - (3 : ℝ) • q i) (q j) = if i = j then -7 else -1 := by
  rw [bb_sub_left, bb_smul_left, bb_smul_left, h.sum_left, h i j]
  split_ifs <;> norm_num

private theorem GG.new_self {q : Fin 4 → VV} (h : GG q) (i : Fin 4) :
    bb ((2 : ℝ) • (∑ j, q j) - (3 : ℝ) • q i) ((2 : ℝ) • (∑ j, q j) - (3 : ℝ) • q i) = 1 := by
  have h1 : bb (∑ j, q j) (∑ j, q j) = -8 := by
    rw [bb_sum_left, Finset.sum_congr rfl fun j _ => (bb_comm _ _).trans (h.sum_left j)]
    norm_num
  rw [bb_sub_left, bb_smul_left, bb_smul_left, bb_comm _ (_ - _), bb_comm _ (_ - _), bb_sub_left,
    bb_sub_left, bb_smul_left, bb_smul_left, bb_smul_left, bb_smul_left, h1, h.sum_left,
    bb_comm (q i), h.sum_left, h i i]
  norm_num

private theorem GG.refl {q : Fin 4 → VV} (h : GG q) (i : Fin 4) : GG (refl i q) := by
  intro a b
  unfold ApollonianCirclePackingWanted.refl
  by_cases ha : a = i <;> by_cases hb : b = i
  · subst ha
    subst hb
    rw [Function.update_self, h.new_self, ite_eq_left rfl]
  · subst ha
    rw [Function.update_self, Function.update_of_ne hb, h.new_left, ite_eq_right (Ne.symm hb),
      ite_eq_right (Ne.symm hb)]
  · subst hb
    rw [Function.update_self, Function.update_of_ne ha, bb_comm, h.new_left, ite_eq_right (Ne.symm
        ha),
      ite_eq_right ha]
  · rw [Function.update_of_ne ha, Function.update_of_ne hb, h a b]

private theorem GG.exists_coeff {q : Fin 4 → VV} (h : GG q) (v : VV) :
    ∃ c : Fin 4 → ℝ, v = ∑ i, c i • q i := by
  have hli : LinearIndependent ℝ q := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∀ j, ∑ i, g i * bb (q i) (q j) = 0 := by
      intro j
      have h2 : bb (∑ i, g i • q i) (q j) = 0 := by
        rw [hg]
        simp [bb]
      rw [bb_sum_left] at h2
      simpa only [bb_smul_left] using h2
    have e0 := h1 0
    have e1 := h1 1
    have e2 := h1 2
    have e3 := h1 3
    simp only [Fin.sum_univ_four, h _ _] at e0 e1 e2 e3
    norm_num at e0 e1 e2 e3
    intro i
    fin_cases i <;> simp <;> linarith
  have hc : Fintype.card (Fin 4) = Module.finrank ℝ VV := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hc
  refine ⟨fun i => b.repr v i, ?_⟩
  have := b.sum_repr v
  simpa [b] using this.symm

private theorem GG.eq_or_eq {q : Fin 4 → VV} (h : GG q) {i : Fin 4} {v : VV} (hv : bb v v = 1)
    (hv2 : ∀ j, j ≠ i → bb v (q j) = -1) :
    v = q i ∨ v = (2 : ℝ) • (∑ j, q j) - (3 : ℝ) • q i := by
  obtain ⟨c, hc⟩ := h.exists_coeff v
  set S := ∑ j, c j with hS
  have h1 : ∀ j, bb v (q j) = 2 * c j - S := by
    intro j
    rw [hc, bb_sum_left, hS, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [bb_smul_left, h _ _]
    fin_cases j <;> norm_num <;> ring
  have h2 : ∀ j, j ≠ i → c j = (S - 1) / 2 := fun j hj => by linarith [h1 j, hv2 j hj]
  have h3 : c i = (3 - S) / 2 := by
    have h4 : S = c i + ∑ j ∈ Finset.univ.erase i, c j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [Finset.sum_congr rfl fun j hj => h2 j (Finset.ne_of_mem_erase hj), Finset.sum_const] at h4
    simp at h4
    linarith
  have h5 : v = ((S - 1) / 2) • (∑ j, q j) + (2 - S) • q i := by
    have h6 : ∑ j, c j • q j = c i • q i + ∑ j ∈ Finset.univ.erase i, c j • q j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have h7 : ∑ j, q j = q i + ∑ j ∈ Finset.univ.erase i, q j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [hc, h6, Finset.sum_congr rfl fun j hj => by rw [h2 j (Finset.ne_of_mem_erase hj)],
      ← Finset.smul_sum, h3, h7]
    module
  have h8 : (S - 1) * (S - 5) = 0 := by
    have h9 : bb v v = (S - 1) / 2 * (∑ j, bb v (q j)) + (2 - S) * bb v (q i) := by
      calc bb v v = bb (((S - 1) / 2) • (∑ j, q j) + (2 - S) • q i) v := by rw [← h5]
        _ = _ := by
          rw [bb_add_left, bb_smul_left, bb_smul_left, bb_sum_left]
          simp only [bb_comm _ v]
    have h10 : ∑ j, bb v (q j) = 2 * S - 4 * S := by
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hS]
      simp
    rw [hv, h10, h1 i, h3] at h9
    linear_combination -h9
  rcases mul_eq_zero.1 h8 with h9 | h9
  · left
    rw [h5, show S = 1 by linarith]
    module
  · right
    rw [h5, show S = 5 by linarith]
    module

private abbrev XS := (Fin 3 → ℝ × ℂ × ℝ) × (ℝ × ℂ × ℝ)

private def pj (X : XS) : RS := (fun i => (X.1 i).1, X.2.1)

private theorem pj_ch (i : Fin 3) (X : XS) : pj (ch i X) = ch i (pj X) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · by_cases h : j = i <;> simp [pj, ch, h]
  · simp [pj, ch]

private theorem pj_act (w : List (Fin 3)) (X : XS) : pj (act w X) = act w (pj X) := by
  induction w generalizing X with
  | nil => rfl
  | cons i w ih => rw [act, ih, pj_ch]; rfl

private theorem pj_dd (X : XS) : (dd X).1 = dd (pj X) := by
  simp [dd, pj]
  ring

/-- Gram data of a triangle state -/
private structure GV (X : XS) : Prop where
  null : ∀ i, bb (X.1 i) (X.1 i) = 0
  off : ∀ i j, i ≠ j → bb (X.1 i) (X.1 j) = -2
  unit : bb X.2 X.2 = 1
  orth : ∀ i, bb X.2 (X.1 i) = 0
  kk : KK (pj X)

private theorem GV.ch {X : XS} (h : GV X) (i : Fin 3) : GV (ch i X) := by
  have o' : ∀ i, bb (X.1 i) X.2 = 0 := fun i => by rw [bb_comm, h.orth]
  have e1 : (ApollonianCirclePackingWanted.ch i X).1 i = X.1 i := by simp
      [ApollonianCirclePackingWanted.ch]
  have e2 : ∀ j, j ≠ i → (ApollonianCirclePackingWanted.ch i X).1 j = X.1 j + X.1 i + (2 : ℝ) •
      X.2 :=
    fun j hj => by simp [ApollonianCirclePackingWanted.ch, hj]
  have e3 : (ApollonianCirclePackingWanted.ch i X).2 = X.2 + X.1 i := rfl
  refine ⟨fun j => ?_, fun j k hjk => ?_, ?_, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · rw [hj, e1, h.null]
    · rw [e2 j hj]
      simp only [bb_add_left, bb_add_right, bb_smul_left, bb_smul_right, h.null, h.unit, h.orth, o',
        h.off j i hj, h.off i j (Ne.symm hj)]
      norm_num
  · by_cases hj : j = i
    · have hk : k ≠ i := fun hk => hjk (hj.trans hk.symm)
      rw [hj, e1, e2 k hk]
      simp only [bb_add_right, bb_smul_right, h.null, o', h.off i k (Ne.symm hk)]
      norm_num
    · by_cases hk : k = i
      · rw [hk, e1, e2 j hj]
        simp only [bb_add_left, bb_smul_left, h.null, h.orth, h.off j i hj]
        norm_num
      · rw [e2 j hj, e2 k hk]
        simp only [bb_add_left, bb_add_right, bb_smul_left, bb_smul_right, h.null, h.unit, h.orth,
          o', h.off j i hj, h.off i k (Ne.symm hk), h.off j k hjk]
        norm_num
  · rw [e3]
    simp only [bb_add_left, bb_add_right, h.null, h.unit, h.orth, o']
    norm_num
  · rw [e3]
    by_cases hj : j = i
    · rw [hj, e1, bb_add_left, h.orth, h.null, add_zero]
    · rw [e2 j hj]
      simp only [bb_add_left, bb_add_right, bb_smul_right, h.null, h.unit, h.orth, o',
        h.off i j (Ne.symm hj)]
      norm_num
  · rw [pj_ch]
    exact h.kk.ch i

private theorem GV.act {X : XS} (h : GV X) (w : List (Fin 3)) : GV (act w X) := by
  induction w generalizing X with
  | nil => exact h
  | cons i w ih => exact ih (h.ch i)

private theorem bb_pvec_formula {N : ℝ × ℂ × ℝ} (hN : bb N N = 0) (h1 : N.1 ≠ 0) (z : ℂ) :
    bb (pvec z) N = -(N.1 / 2) * dist z ((N.1⁻¹ : ℝ) • N.2.1) ^ 2 := by
  have h2 : N.2.2 = (N.2.1.re ^ 2 + N.2.1.im ^ 2) / N.1 := by
    rw [eq_div_iff h1]
    simp only [bb] at hN
    linarith
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]
  simp only [bb, pvec, h2, Complex.normSq_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

private theorem bb_unit_formula {Y : ℝ × ℂ × ℝ} (hY : bb Y Y = 1) (h1 : Y.1 ≠ 0) (z : ℂ) :
    bb (pvec z) Y = ((Y.1⁻¹) ^ 2 - dist z ((Y.1⁻¹ : ℝ) • Y.2.1) ^ 2) * (Y.1 / 2) := by
  have h2 : Y.2.2 = (Y.2.1.re ^ 2 + Y.2.1.im ^ 2 - 1) / Y.1 := by
    rw [eq_div_iff h1]
    simp only [bb] at hY
    linarith
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]
  simp only [bb, pvec, h2, Complex.normSq_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

/-- closed dual disc -/
private def DD (X : XS) : Set ℂ := {z | 0 ≤ bb (pvec z) X.2}

private noncomputable def cc (X : XS) : ℂ := (X.2.1⁻¹ : ℝ) • X.2.2.1

private theorem GV.pos {X : XS} (h : GV X) (i : Fin 3) : 0 < (X.1 i).1 := h.kk.1.1 i

private theorem GV.pos2 {X : XS} (h : GV X) : 0 < X.2.1 := h.kk.1.2.1

private theorem GV.DD_eq {X : XS} (h : GV X) : DD X = Metric.closedBall (cc X) (X.2.1⁻¹) := by
  have h1 := h.pos2
  ext z
  rw [DD, Set.mem_ofPred_eq, bb_unit_formula h.unit h1.ne', Metric.mem_closedBall]
  constructor
  · intro h2
    have h3 : 0 ≤ X.2.1⁻¹ ^ 2 - dist z (cc X) ^ 2 := by
      by_contra h4
      have := mul_neg_of_neg_of_pos (not_le.1 h4) (half_pos h1)
      exact absurd h2 (not_le.2 this)
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · intro h2
    have h3 : dist z (cc X) ^ 2 ≤ X.2.1⁻¹ ^ 2 := by gcongr
    exact mul_nonneg (sub_nonneg.2 h3) (half_pos h1).le

private theorem GV.null_le {X : XS} (h : GV X) (i : Fin 3) (z : ℂ) : bb (pvec z) (X.1 i) ≤ 0 := by
  have h1 := h.pos i
  rw [bb_pvec_formula (h.null i) h1.ne']
  nlinarith [mul_nonneg h1.le (sq_nonneg (dist z (((X.1 i).1⁻¹ : ℝ) • (X.1 i).2.1)))]

private theorem GV.bb_act_le {X : XS} (h : GV X) (w : List (Fin 3)) (z : ℂ) :
    bb (pvec z) (ApollonianCirclePackingWanted.act w X).2 ≤ bb (pvec z) X.2 := by
  induction w generalizing X with
  | nil => exact le_rfl
  | cons i w ih =>
    refine (ih (h.ch i)).trans ?_
    change bb (pvec z) (X.2 + X.1 i) ≤ _
    rw [bb_add_right]
    linarith [h.null_le i z]

private theorem GV.DD_act {X : XS} (h : GV X) (w : List (Fin 3)) :
    DD (ApollonianCirclePackingWanted.act w X) ⊆ DD X := fun z hz => le_trans hz (h.bb_act_le w z)

private theorem GV.sep_ch {X : XS} (h : GV X) {i j : Fin 3} (hij : i ≠ j) {z : ℂ}
    (hz : z ∈ DD (ApollonianCirclePackingWanted.ch j X)) :
    bb (pvec z) (ApollonianCirclePackingWanted.ch i X).2 ≤ 0 := by
  have h1 := (h.ch i).null_le j z
  have h2 : (ApollonianCirclePackingWanted.ch i X).1 j = X.1 j + X.1 i + (2 : ℝ) • X.2 := by
    simp [ApollonianCirclePackingWanted.ch, hij.symm]
  have h3 : 0 ≤ bb (pvec z) (X.2 + X.1 j) := hz
  change bb (pvec z) (X.2 + X.1 i) ≤ 0
  rw [h2, bb_add_right, bb_add_right, bb_smul_right] at h1
  rw [bb_add_right] at h3 ⊢
  linarith

/-- Incomparable words have dual discs with disjoint interiors (their boundaries may touch). -/
private theorem GV.sep {X : XS} (h : GV X) {v w : List (Fin 3)} (h1 : ¬ v <+: w) (h2 : ¬ w <+: v)
    {z : ℂ} (hz : z ∈ DD (ApollonianCirclePackingWanted.act w X)) :
    bb (pvec z) (ApollonianCirclePackingWanted.act v X).2 ≤ 0 := by
  induction v generalizing X w with
  | nil => exact absurd List.nil_prefix h1
  | cons i v ih =>
    cases w with
    | nil => exact absurd List.nil_prefix h2
    | cons j w =>
      by_cases hij : i = j
      · subst hij
        exact ih (h.ch i) (fun h3 => h1 (List.cons_prefix_cons.2 ⟨rfl, h3⟩))
          (fun h3 => h2 (List.cons_prefix_cons.2 ⟨rfl, h3⟩)) hz
      · exact ((h.ch i).bb_act_le v z).trans (h.sep_ch hij ((h.ch j).DD_act w hz))

/-- margin after the two letters `0, 1` -/
private theorem GV.margin {X : XS} (h : GV X) {z : ℂ}
    (hz : z ∈ DD (ApollonianCirclePackingWanted.act [0, 1] X)) :
    1 / (16 * dd (pj X)) ≤ bb (pvec z) X.2 := by
  have hY := h.ch 0
  obtain ⟨a, ha⟩ : ∃ a, a = (X.1 0).1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ((ApollonianCirclePackingWanted.ch 0 X).1 1).1 := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ h.pos 0
  have hb0 : 0 < b := hb ▸ hY.pos 1
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = ((X.1 0).1⁻¹ : ℝ) • (X.1 0).2.1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = (((ApollonianCirclePackingWanted.ch 0 X).1 1).1⁻¹ : ℝ) •
    ((ApollonianCirclePackingWanted.ch 0 X).1 1).2.1 := ⟨_, rfl⟩
  have e1 := bb_pvec_formula (h.null 0) (h.pos 0).ne' z
  have e2 := bb_pvec_formula (hY.null 1) (hY.pos 1).ne' z
  rw [← hp, ← ha] at e1
  rw [← hq, ← hb] at e2
  have h3 : 0 ≤ bb (pvec z) (X.2 + X.1 0 + (ApollonianCirclePackingWanted.ch 0 X).1 1) := hz
  rw [bb_add_right, bb_add_right, e1, e2] at h3
  have h4 : a * b * dist p q ^ 2 = 4 := by
    have h5 := bb_pvec_formula (h.null 0) (h.pos 0).ne' q
    rw [← hp, ← ha] at h5
    have h6 := hY.off 1 0 (by decide)
    have h7 : (ApollonianCirclePackingWanted.ch 0 X).1 0 = X.1 0 := by
      simp [ApollonianCirclePackingWanted.ch]
    rw [h7] at h6
    have h8 : (ApollonianCirclePackingWanted.ch 0 X).1 1 = b • pvec q := by
      have hn := hY.null 1
      have hbn : b ≠ 0 := hb0.ne'
      generalize (ApollonianCirclePackingWanted.ch 0 X).1 1 = N at *
      have h9 : N.2.2 = (N.2.1.re ^ 2 + N.2.1.im ^ 2) / N.1 := by
        rw [eq_div_iff (hb ▸ hbn)]
        simp only [bb] at hn
        linarith
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [pvec, hb]
      · rw [hq, ← hb]
        simp [pvec, hbn]
      · rw [h9, hq, ← hb]
        simp [pvec, Complex.normSq_apply]
        field_simp
    rw [h8, bb_smul_left, h5, dist_comm] at h6
    linarith
  have hd := h.kk.1.dd_pos
  have ha1 : a ≤ 16 * dd (pj X) := by
    have := h.kk.1.le_dd 0
    rw [show (pj X).1 0 = a from ha.symm] at this
    linarith
  have hb1 : b ≤ 16 * dd (pj X) := by
    have h5 := hY.kk.1.le_dd 1
    rw [show (pj (ApollonianCirclePackingWanted.ch 0 X)).1 1 = b from hb.symm, pj_ch] at h5
    linarith [h.kk.1.dd_ch_le 0]
  have h9 : dist p q ≤ dist z p + dist z q := by
    rw [dist_comm z p]
    exact dist_triangle _ _ _
  obtain ⟨m, hm⟩ : ∃ m, m = 16 * dd (pj X) := ⟨_, rfl⟩
  rw [← hm] at ha1 hb1 ⊢
  have hm0 : 0 < m := by linarith
  have h10 : dist p q ^ 2 ≤ 2 * (dist z p ^ 2 + dist z q ^ 2) := by
    have := sq_nonneg (dist z p - dist z q)
    have := dist_nonneg (x := p) (y := q)
    nlinarith
  have h11 : 1 / m ≤ a / 2 * dist z p ^ 2 + b / 2 * dist z q ^ 2 := by
    obtain ⟨P, hP⟩ : ∃ P, P = dist z p ^ 2 := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = dist z q ^ 2 := ⟨_, rfl⟩
    have hP0 : 0 ≤ P := by rw [hP]; positivity
    have hR0 : 0 ≤ R := by rw [hR]; positivity
    rw [← hP, ← hR] at h10 ⊢
    have h12 : 2 ≤ a * b * (P + R) := by
      have := mul_le_mul_of_nonneg_left h10 (mul_pos ha0 hb0).le
      linarith
    rw [div_le_iff₀ hm0]
    have h13 : a * b * P ≤ a * P * m := by nlinarith [mul_nonneg ha0.le hP0]
    have h14 : a * b * R ≤ b * R * m := by nlinarith [mul_nonneg hb0.le hR0]
    linarith
  linarith

private theorem GV.gap {X : XS} (h : GV X) {z z' : ℂ} (h1 : 1 / (16 * dd (pj X)) ≤ bb (pvec z) X.2)
    (h2 : bb (pvec z') X.2 ≤ 0) : 1 / (32 * dd (pj X)) ≤ dist z z' := by
  have hs := h.pos2
  have hd := h.kk.1.dd_pos
  have hsd : 2 * X.2.1 ≤ dd (pj X) := h.kk.1.snd_le
  rw [bb_unit_formula h.unit hs.ne'] at h1 h2
  change _ ≤ (X.2.1⁻¹ ^ 2 - dist z (cc X) ^ 2) * _ at h1
  change (X.2.1⁻¹ ^ 2 - dist z' (cc X) ^ 2) * _ ≤ _ at h2
  have h3 : dist z' (cc X) ≤ dist z z' + dist z (cc X) := by
    rw [dist_comm z z']
    exact dist_triangle _ _ _
  generalize dd (pj X) = D at *
  generalize dist z z' = δ at *
  have hR0 := dist_nonneg (x := z) (y := cc X)
  have hR1 := dist_nonneg (x := z') (y := cc X)
  generalize dist z (cc X) = R at *
  generalize dist z' (cc X) = R' at *
  generalize X.2.1 = s at *
  by_contra hcon
  have hδ : δ < 1 / (32 * D) := not_le.1 hcon
  have h16 : 0 < 1 / (16 * D) := by positivity
  have hRs : R < s⁻¹ := by
    by_contra h5
    have h6 : s⁻¹ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) (not_lt.1 h5) 2
    nlinarith
  have hδ0 : 0 ≤ δ + R := by linarith
  have h7 : R' ^ 2 ≤ (δ + R) ^ 2 := pow_le_pow_left₀ hR1 h3 2
  have h8 : 1 / (16 * D) ≤ ((δ + R) ^ 2 - R ^ 2) * (s / 2) := by nlinarith
  have h9 : s * R < 1 := by
    have := mul_lt_mul_of_pos_left hRs hs
    rwa [mul_inv_cancel₀ hs.ne'] at this
  rcases le_or_gt δ 0 with h10 | h10
  · have : (δ + R) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hδ0 (by linarith) 2
    nlinarith
  · have h11 : δ * D < 1 / 32 := by
      rw [lt_div_iff₀ (by positivity)] at hδ
      linarith
    have h12 : 1 / 16 ≤ ((δ + R) ^ 2 - R ^ 2) * (s / 2) * D := by
      rw [div_le_iff₀ (by positivity)] at h8
      linarith
    have h13 : ((δ + R) ^ 2 - R ^ 2) * (s / 2) * D = δ * D * (δ * s / 2) + δ * D * (s * R) := by
        ring
    have hδD : 0 < δ * D := by positivity
    have h14 : δ * s / 2 ≤ 1 / 100 := by nlinarith
    nlinarith

private theorem nn_zero {x : RS} (hx : Dm x) (h : 1 < dd x) : nn x = 0 := by
  have : TT ii x = 0 := by
    rw [TT, tsum_eq_zero_iff]
    intro w
    rw [ii, ite_eq_right]
    linarith [hx.dd_le_act w]
  rw [nn, this, ENNReal.toReal_zero]

private theorem leaves {S : ℝ} (hS : 0 < S) {x : RS} (hx : KK x) (hxS : dd x ≤ 8 * S) :
    ∃ V : Finset (List (Fin 3)), (∀ v ∈ V, dd (act v x) ≤ 8 * S) ∧
      (∀ v ∈ V, ∀ w ∈ V, v <+: w → v = w) ∧ 2 * nn ((2 / S) • x) + 1 ≤ V.card := by
  refine tree_ind (S := S) (P := fun x => ∃ V : Finset (List (Fin 3)),
    (∀ v ∈ V, dd (act v x) ≤ 8 * S) ∧ (∀ v ∈ V, ∀ w ∈ V, v <+: w → v = w) ∧
      2 * nn ((2 / S) • x) + 1 ≤ V.card) ?_ ?_ hx hxS
  · intro x hx h1 h2
    refine ⟨{[]}, by simpa [act] using h2, by simp, ?_⟩
    rw [nn_zero (hx.1.smul (by positivity))]
    · simp
    · rw [dd_smul_real, div_mul_eq_mul_div, lt_div_iff₀ hS]
      linarith
  · intro x hx h1 ih
    choose V hV1 hV2 hV3 using ih
    refine ⟨Finset.univ.biUnion fun i => (V i).image (List.cons i), ?_, ?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hv
      obtain ⟨i, w, hw, rfl⟩ := hv
      exact hV1 i w hw
    · intro v hv w hw hvw
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hv hw
      obtain ⟨i, v, hv, rfl⟩ := hv
      obtain ⟨j, w, hw, rfl⟩ := hw
      obtain ⟨rfl, h2⟩ := List.cons_prefix_cons.1 hvw
      rw [hV2 i v hv w hw h2]
    · rw [Finset.card_biUnion]
      · simp only [Finset.card_image_of_injective _ List.cons_injective]
        rw [nn_rec (hx.1.smul (by positivity))]
        have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hV3 i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            at h2
        simp only [ch_smul]
        push_cast at h2 ⊢
        split_ifs <;> linarith
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv hw
        simp only [Finset.mem_image] at hv hw
        obtain ⟨v', -, rfl⟩ := hv
        obtain ⟨w', -, h3⟩ := hw
        exact hij (List.cons.inj h3).1.symm

private def LL (X : XS) : Set ℂ := {z | ∀ n : ℕ, ∃ w : List (Fin 3), n ≤ w.length ∧ z ∈ DD (act w
    X)}

private def wd {N : ℕ} (e : Fin N → List (Fin 3)) (a : ℕ → Fin N) : ℕ → List (Fin 3)
  | 0 => []
  | n + 1 => wd e a n ++ (e (a n) ++ [0, 1])

private theorem wd_congr {N : ℕ} (e : Fin N → List (Fin 3)) {a b : ℕ → Fin N} {n : ℕ}
    (h : ∀ i < n, a i = b i) : wd e a n = wd e b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wd, wd, ih fun i hi => h i (by omega), h n (by omega)]

private theorem le_length_wd {N : ℕ} (e : Fin N → List (Fin 3)) (a : ℕ → Fin N) (n : ℕ) :
    n ≤ (wd e a n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [wd, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem dd_act_le_mul {y : RS} (hy : Dm y) (v : List (Fin 3)) :
    dd (act v y) ≤ 2 * dd y * dd (act v ee) := by
  have h := dd_mono (act_mono v hy.le_smul_ee)
  rwa [act_smul, dd_smul_real] at h

private theorem exists_words {s : ℝ} (hs0 : 0 < s) (hs : s < al) :
    ∃ (B : ℝ) (N : ℕ) (e : Fin N → List (Fin 3)), 1 < B ∧ 1 < N ∧ B ^ s ≤ N ∧
      (∀ i j, i ≠ j → ¬ e i <+: e j) ∧
      ∀ i (y : RS), Dm y → dd (act (e i) y) ≤ B * dd y ∧ dd (act (e i ++ [0, 1]) y) ≤ B * dd y := by
  obtain ⟨F, κ, hκ, hF, hlim⟩ := count_asymp
  have h1 := hlim ee KK_ee
  have hc : 0 < κ * F ee := mul_pos hκ (hF _ KK_ee)
  obtain ⟨c, hcdef⟩ : ∃ c, c = κ * F ee := ⟨_, rfl⟩
  rw [← hcdef] at h1 hc
  have h2 : Tendsto (fun S : ℝ => 2 / S) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, by
      filter_upwards [eventually_gt_atTop 0] with S hS
      exact div_pos two_pos hS⟩
  have h3 := (h1.comp h2).eventually (lt_mem_nhds (half_lt_self hc))
  have h4 : ∀ᶠ S : ℝ in atTop, 1024 ^ s * 2 ^ al * (2 / c) ≤ S ^ (al - s) :=
    (tendsto_rpow_atTop (by linarith)).eventually (eventually_ge_atTop _)
  obtain ⟨S, h3, h4, hS⟩ := (h3.and (h4.and (eventually_ge_atTop 1))).exists
  have hS0 : 0 < S := by linarith
  obtain ⟨V, hV1, hV2, hV3⟩ := leaves hS0 KK_ee (by rw [dd_ee]; linarith)
  have hB : 1 < 1024 * S := by linarith
  have h5 : (1024 * S) ^ s ≤ V.card := by
    simp only [Function.comp] at h3
    have h6 : (1024 * S) ^ s ≤ nn ((2 / S) • ee) := by
      have h7 : 0 < (2 / S) ^ al := by positivity
      refine le_of_mul_le_mul_left (le_trans ?_ h3.le) h7
      rw [Real.div_rpow two_pos.le hS0.le, Real.mul_rpow (by norm_num) hS0.le]
      have h8 : S ^ (al - s) = S ^ al / S ^ s := Real.rpow_sub hS0 _ _
      rw [h8, le_div_iff₀ (by positivity)] at h4
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc _ = (1024 ^ s * 2 ^ al * (2 / c) * S ^ s) * (c / 2) := by field_simp
        _ ≤ S ^ al * (c / 2) := by gcongr
        _ = _ := by ring
    linarith [nn_nonneg ((2 / S) • ee)]
  have hN : 1 < V.card := by
    have : (1 : ℝ) < V.card := (Real.one_lt_rpow hB hs0).trans_le h5
    exact_mod_cast this
  refine ⟨1024 * S, V.card, fun i => (V.equivFin.symm i).1, hB, hN, h5, ?_, ?_⟩
  · intro i j hij h6
    exact hij (V.equivFin.symm.injective (Subtype.ext (hV2 _ (V.equivFin.symm i).2 _
      (V.equivFin.symm j).2 h6)))
  · intro i y hy
    have h6 := hV1 _ (V.equivFin.symm i).2
    have h7 := dd_act_le_mul hy (V.equivFin.symm i).1
    have hd := hy.dd_pos
    have h8 : dd (act (V.equivFin.symm i).1 y) ≤ 16 * S * dd y := by nlinarith
    refine ⟨by nlinarith, ?_⟩
    rw [act_append]
    have h9 := (hy.act (V.equivFin.symm i).1).dd_ch_le 0
    have h10 := ((hy.act (V.equivFin.symm i).1).ch 0).dd_ch_le 1
    change dd (ch 1 (ch 0 _)) ≤ _
    linarith

private theorem dim_low {X : XS} (hX : GV X) {s : ℝ} (hs0 : 0 < s) (hs : s < al) :
    ENNReal.ofReal s ≤ dimH (LL X) := by
  obtain ⟨B, N, e, hB, hN, hBN, he, hd⟩ := exists_words hs0 hs
  have hB0 : 0 < B := by linarith
  have hDX := hX.kk.1.dd_pos
  have hdn : ∀ a n, dd (pj (act (wd e a n) X)) ≤ B ^ n * dd (pj X) := by
    intro a n
    induction n with
    | zero => simp [wd, act]
    | succ n ih =>
      rw [wd, act_append, pj_act]
      have := (hd (a n) _ (hX.act (wd e a n)).kk.1).2
      rw [pow_succ]
      nlinarith
  have hz : ∀ a, ∃ z, ∀ n, z ∈ DD (act (wd e a n) X) := by
    intro a
    have h := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => DD (act (wd e a n) X)) (fun n => by
        simp only [wd, act_append (wd e a n)]
        exact (hX.act _).DD_act _) (fun n => by
        have := (hX.act (wd e a n)).pos2
        rw [(hX.act _).DD_eq]
        exact Metric.nonempty_closedBall.2 (by positivity)) (by
        rw [(hX.act _).DD_eq]
        exact isCompact_closedBall _ _) (fun n => by
        rw [(hX.act _).DD_eq]
        exact Metric.isClosed_closedBall)
    obtain ⟨z, hz⟩ := h
    exact ⟨z, Set.mem_iInter.1 hz⟩
  choose z hz using hz
  obtain ⟨M, hM⟩ : ∃ M, M = 32 * B * dd (pj X) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have key : ∀ a b n, (∀ i < n, a i = b i) → a n ≠ b n → 1 / (M * B ^ n) ≤ dist (z a) (z b) := by
    intro a b n h1 h2
    have hY := hX.act (wd e a n)
    have h3 := hz a (n + 1)
    have h4 := hz b (n + 1)
    rw [wd, act_append, act_append] at h3 h4
    rw [← wd_congr e h1] at h4
    have hYv := hY.act (e (a n))
    have h5 := hYv.margin h3
    have h6 := hY.sep (he _ _ h2) (he _ _ h2.symm) ((hY.act _).DD_act _ h4)
    refine le_trans ?_ (hYv.gap h5 h6)
    have h7 := (hd (a n) _ hY.kk.1).1
    have h8 := hYv.kk.1.dd_pos
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [pj_act, hM]
    have h9 := mul_le_mul_of_nonneg_left (hdn a n) hB0.le
    linarith
  have hhol : ∀ a b, |Real.ofDigits a - Real.ofDigits b| ≤ M ^ s * dist (z a) (z b) ^ s := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp only [sub_self, abs_zero, dist_self]
      positivity
    · classical
      have hex : ∃ n, a n ≠ b n := Function.ne_iff.1 hab
      have h1 : ∀ i < Nat.find hex, a i = b i := fun i hi => not_not.1 (Nat.find_min hex hi)
      refine (Real.abs_ofDigits_sub_ofDigits_le h1).trans ?_
      have h2 := key a b _ h1 (Nat.find_spec hex)
      generalize Nat.find hex = n at *
      have h3 : (1 / B ^ n) ≤ M * dist (z a) (z b) := by
        rw [div_le_iff₀ (by positivity)] at h2 ⊢
        linarith
      rw [← Real.mul_rpow hM0.le dist_nonneg]
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h3 hs0.le)
      rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, one_div]
      refine inv_anti₀ (by positivity) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le, mul_comm, Real.rpow_mul hB0.le,
        Real.rpow_natCast]
      gcongr
  have hinj : Function.Injective z := by
    intro a b hab
    by_contra hne
    classical
    have hex : ∃ n, a n ≠ b n := Function.ne_iff.1 hne
    have h2 := key a b _ (fun i hi => not_not.1 (Nat.find_min hex hi)) (Nat.find_spec hex)
    rw [hab, dist_self] at h2
    have : 0 < 1 / (M * B ^ Nat.find hex) := by positivity
    linarith
  have instLocalAuto1 : Nonempty (ℕ → Fin N) := ⟨fun _ => ⟨0, by omega⟩⟩
  let f : ℂ → ℝ := fun p => Real.ofDigits (Function.invFun z p)
  have hf : ∀ a, f (z a) = Real.ofDigits a := fun a => by
    simp only [f, Function.leftInverse_invFun hinj a]
  have hH : HolderOnWith (Real.toNNReal (M ^ s)) (Real.toNNReal s) f (Set.range z) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [hf, hf, edist_dist, edist_dist, Real.coe_toNNReal s hs0.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hs0.le]
    change _ ≤ ENNReal.ofReal (M ^ s) * _
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hhol a b)
  have h1 := hH.dimH_image_le (Real.toNNReal_pos.2 hs0)
  have h2 : Set.Icc (0 : ℝ) 1 ⊆ f '' Set.range z := by
    intro t ht
    obtain ⟨a, -, ha⟩ := Real.ofDigits_SurjOn hN ht
    exact ⟨z a, ⟨a, rfl⟩, by rw [hf, ha]⟩
  have h3 : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by
        norm_num⟩)]
    simp
  have h4 := (h3 ▸ dimH_mono h2).trans h1
  have h5 : Set.range z ⊆ LL X := by
    rintro _ ⟨a, rfl⟩ n
    exact ⟨_, le_length_wd e a n, hz a n⟩
  refine le_trans ?_ (dimH_mono h5)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hs0)) (Or.inl ENNReal.coe_ne_top),
      one_mul] at h4
  exact h4

private noncomputable def fs (s : ℝ) (x : RS) : ℝ≥0∞ := ENNReal.ofReal (x.2 ^ (-s))

private noncomputable def RR (s : ℝ) (i : Fin 3) (x : RS) : ℝ≥0∞ := ∑' k : ℕ, fs s (rp i k x)

private theorem RR_rec (s : ℝ) (i : Fin 3) (x : RS) : RR s i x = fs s x + RR s i (ch i x) := by
  rw [RR, tsum_eq_zero_add' CompleteLattice.summable]
  rfl

private theorem RR_ch_le {s D δ : ℝ} (hs : 1 < s) (hD : 0 < D) (hδ : 0 < δ) {i : Fin 3} {x : RS}
    (_hx : Dm x) (h : ∀ k : ℕ, D + (k + 1) * δ ≤ x.2 + (k + 1) * x.1 i) :
    RR s i (ch i x) ≤ ENNReal.ofReal (D ^ (1 - s) / ((s - 1) * δ)) := by
  refine le_trans (tsum_le_tsum fun k => ?_) (tsum_rpow_le hs hD hδ)
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith))
  rw [← rp_succ, rp_snd]
  push_cast
  exact h k

private theorem fs_sum_le {s : ℝ} (hs : 1 < s) : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ x, KK x →
    ∑ j, ∑ i ∈ Finset.univ.erase j, RR s i (ch j x) ≤ 2 * fs s x + K * Pw s x := by
  have hs1 : 0 < s - 1 := by linarith
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = ENNReal.ofReal (7 ^ s + 9 ^ s / (s - 1)) := ⟨_, rfl⟩
  refine ⟨6 * K₁, ENNReal.mul_ne_top (by norm_num) (hK₁ ▸ ENNReal.ofReal_ne_top), fun x hx => ?_⟩
  obtain ⟨i₀, -, hi₀⟩ := hx.exists_rp_le
  have hd := hx.1.dd_pos
  have key : ∀ j, ∀ i ∈ Finset.univ.erase j, RR s i (ch j x)
      ≤ (if j = i₀ then fs s x else 0) + K₁ * Pw s x := by
    intro j i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have hy := hx.1.ch j
    have h1 := dd_ch_le_ne hx.1 hij
    have h2 := hx.1.dd_lt_ch j
    have hyi := hy.1 i
    have h3 : RR s i (ch i (ch j x)) ≤ ENNReal.ofReal (9 ^ s / (s - 1) * dd x ^ (-s)) := by
      refine (RR_ch_le (D := dd x / 9) (δ := dd x / 9) hs (by positivity) (by positivity) hy
        fun k => ?_).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have := hy.2.1
        have h4 : dd x / 9 ≤ (ch j x).1 i / 2 := by linarith
        nlinarith [mul_nonneg hk hyi.le, mul_le_mul_of_nonneg_left h4 hk]
      · rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one,
          Real.div_rpow hd.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 9)]
        field_simp
    have h4 : fs s (ch j x) ≤ (if j = i₀ then fs s x else 0) + ENNReal.ofReal (7 ^ s * dd x ^
        (-s)) := by
      have hxj := hx.1.1 j
      have hx2 := hx.1.2.1
      split_ifs with hj
      · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
        exact Real.rpow_le_rpow_of_nonpos hx2 (by rw [ch_snd]; linarith) (by linarith)
      · rw [zero_add]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 := hi₀ j hj
        calc (ch j x).2 ^ (-s) ≤ (dd x / 7) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [ch_snd]; linarith) (by linarith)
          _ = _ := by
            rw [Real.div_rpow hd.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 7)]
            field_simp
    rw [RR_rec]
    refine (add_le_add h4 h3).trans (le_of_eq ?_)
    rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), hK₁, Pw,
      ← ENNReal.ofReal_mul (by positivity), add_mul]
  calc _ ≤ ∑ j, ∑ i ∈ Finset.univ.erase j, ((if j = i₀ then fs s x else 0) + K₁ * Pw s x) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum (key j)
    _ = _ := by
      have h9 : ∀ j : Fin 3, (Finset.univ.erase j).card = 2 := fun j => by simp
      simp only [Finset.sum_const, h9, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀]
      simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

private theorem TT_fs_fin {s : ℝ} (hs : al < s) {x : RS} (hx : KK x) : TT (fs s) x ≠ ∞ := by
  have ha := al_ge
  have hs1 : 1 < s := by linarith
  obtain ⟨K, hK, h⟩ := fs_sum_le hs1
  let G : RS → ℝ≥0∞ := fun x => ∑ i, RR s i x + K * TT (Pw s) x
  refine ne_top_of_le_ne_top (b := G x) ?_ (TT_le (S := KK) (fun x h i => h.ch i) (fun x hx => ?_)
      hx)
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun i _ => ?_,
      ENNReal.mul_ne_top hK (TT_Pw_fin (by linarith) (al_fin hs) hx.1)⟩
    rw [RR_rec]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (RR_ch_le hs1 hx.1.2.1 (hx.1.1 i) hx.1 fun k => le_rfl)⟩
  · have h1 := h x hx
    have h2 : ∑ j, ∑ i, RR s i (ch j x) = ∑ j, RR s j (ch j x)
        + ∑ j, ∑ i ∈ Finset.univ.erase j, RR s i (ch j x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    simp only [G]
    rw [Finset.sum_add_distrib, h2, ← Finset.mul_sum, TT_rec (Pw s) x,
      Finset.sum_congr rfl fun i _ => RR_rec s i x, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc _ ≤ fs s x + (∑ j, RR s j (ch j x) + (2 * fs s x + K * Pw s x) + K * ∑ i, TT (Pw s) (ch i
        x)) := by
          gcongr
      _ = _ := by
        push_cast
        ring

private theorem dimH_le_of_cover {g : List (Fin 3) → ℝ≥0∞} {E : List (Fin 3) → Set ℂ} {s : ℝ}
    (hs0 : 0 < s) (hfin : ∑' w, g w ≠ ∞) (hdiam : ∀ w, Metric.ediam (E w) ^ s ≤ g w) :
    dimH {z | ∀ n : ℕ, ∃ w : List (Fin 3), w.length = n ∧ z ∈ E w} ≤ ENNReal.ofReal s := by
  borelize ℂ
  have hT := ENNReal.tendsto_tsum_compl_atTop_zero hfin
  have hr : Tendsto (fun S : Finset (List (Fin 3)) => (∑' b : {w // w ∉ S}, g b) ^ (1 / s)) atTop
      (𝓝 0) := by
    have h1 := ((ENNReal.continuous_rpow_const (y := 1 / s)).tendsto 0).comp hT
    rwa [ENNReal.zero_rpow_of_pos (by positivity)] at h1
  have hmeas := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum
    (ι := fun S : Finset (List (Fin 3)) => {w // w ∉ S}) (l := atTop) s
    {z | ∀ n : ℕ, ∃ w : List (Fin 3), w.length = n ∧ z ∈ E w} _ hr (fun S w => E w.1)
    (Eventually.of_forall fun S w => by
      have h1 := (hdiam w.1).trans (le_tsum (f := fun b : {w // w ∉ S} => g b) w)
      rw [one_div]
      exact (ENNReal.le_rpow_inv_iff hs0).2 h1)
    (Eventually.of_forall fun S z hz => by
      obtain ⟨w, hw, hzw⟩ := hz (S.sup List.length + 1)
      refine Set.mem_iUnion.2 ⟨⟨w, fun hwS => ?_⟩, hzw⟩
      have := Finset.le_sup (f := List.length) hwS
      omega)
  have h6 : Tendsto (fun S : Finset (List (Fin 3)) => ∑' i : {w // w ∉ S}, Metric.ediam (E i.1) ^ s)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => bot_le)
      fun S => tsum_le_tsum fun w => hdiam w.1
  rw [h6.liminf_eq] at hmeas
  refine dimH_le_of_hausdorffMeasure_ne_top (d := Real.toNNReal s) ?_
  rw [Real.coe_toNNReal s hs0.le]
  exact ne_top_of_le_ne_top ENNReal.zero_ne_top hmeas

private theorem dim_up {X : XS} (hX : GV X) {s : ℝ} (hs : al < s) :
    dimH {z | ∀ n : ℕ, ∃ w : List (Fin 3), w.length = n ∧ z ∈ DD (act w X)} ≤ ENNReal.ofReal s := by
  borelize ℂ
  have ha := al_ge
  have hs0 : 0 < s := by linarith
  obtain ⟨g, hg⟩ : ∃ g : List (Fin 3) → ℝ≥0∞,
    g = fun w => ENNReal.ofReal (2 ^ s) * fs s (act w (pj X)) := ⟨_, rfl⟩
  have hfin : ∑' w, g w ≠ ∞ := by
    rw [hg, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (TT_fs_fin hs hX.kk)
  have hdiam : ∀ w, Metric.ediam (DD (act w X)) ^ s ≤ g w := by
    intro w
    have h1 := hX.act w
    have h2 := h1.pos2
    have h3 : Metric.ediam (DD (act w X)) ≤ ENNReal.ofReal (2 * (act w X).2.1⁻¹) := by
      rw [h1.DD_eq]
      refine Metric.ediam_le_of_forall_dist_le fun a ha b hb => ?_
      have h4 := dist_triangle_right a b (cc (act w X))
      have h5 := Metric.mem_closedBall.1 ha
      have h6 := Metric.mem_closedBall.1 hb
      linarith
    refine (ENNReal.rpow_le_rpow h3 hs0.le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le, hg]
    simp only [fs]
    rw [← ENNReal.ofReal_mul (by positivity), ← pj_act]
    change _ = ENNReal.ofReal (2 ^ s * (act w X).2.1 ^ (-s))
    rw [Real.mul_rpow two_pos.le (by positivity), Real.inv_rpow h2.le, Real.rpow_neg h2.le]
  obtain ⟨E, hE⟩ : ∃ E : List (Fin 3) → Set ℂ, E = fun w => DD (act w X) := ⟨_, rfl⟩
  have hdiam' : ∀ w, Metric.ediam (E w) ^ s ≤ g w := by rw [hE]; exact hdiam
  have hset : {z | ∀ n : ℕ, ∃ w : List (Fin 3), w.length = n ∧ z ∈ DD (act w X)}
      = {z | ∀ n : ℕ, ∃ w : List (Fin 3), w.length = n ∧ z ∈ E w} := by rw [hE]
  rw [hset]
  clear hdiam hset hE hg
  exact dimH_le_of_cover hs0 hfin hdiam'

private theorem null_eq {N : VV} (hN : bb N N = 0) {p : ℂ} (h : bb (pvec p) N = 0) :
    N = N.1 • pvec p := by
  obtain ⟨a, u, c⟩ := N
  simp only [bb, pvec, Complex.normSq_apply] at hN h
  have h1 : (u.re - a * p.re) ^ 2 + (u.im - a * p.im) ^ 2 = 0 := by
    linear_combination hN - 2 * a * h
  have h2 : u.re = a * p.re := by nlinarith [sq_nonneg (u.re - a * p.re), sq_nonneg (u.im - a *
      p.im)]
  have h3 : u.im = a * p.im := by nlinarith [sq_nonneg (u.re - a * p.re), sq_nonneg (u.im - a *
      p.im)]
  refine Prod.ext ?_ (Prod.ext (Complex.ext ?_ ?_) ?_)
  · simp [pvec]
  · simpa [pvec] using h2
  · simpa [pvec] using h3
  · simp only [pvec, Prod.smul_snd, smul_eq_mul, Complex.normSq_apply]
    rw [h2, h3] at h
    linear_combination -2 * h

private theorem touch {u w x : VV} {p : ℂ} (hu : bb u u = 1) (hw : bb w w = 1) (h1 : bb u w = 1)
    (hne : u ≠ w) (hx : bb u x = bb w x) (pu : bb (pvec p) u = 0) (pw : bb (pvec p) w = 0) :
    bb (pvec p) x = 0 := by
  have hs : ∀ a b c : VV, bb a (b - c) = bb a b - bb a c := fun a b c => by
    rw [bb_comm, bb_sub_left, bb_comm b, bb_comm c]
  have h2 : bb (u - w) (u - w) = 0 := by
    rw [bb_sub_left, hs, hs, hu, hw, h1, bb_comm w u, h1]
    norm_num
  have h3 : bb (pvec p) (u - w) = 0 := by rw [hs, pu, pw, sub_zero]
  have h4 := null_eq h2 h3
  have h5 : (u - w).1 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h4
    exact hne (sub_eq_zero.1 h4)
  have h6 : bb (u - w) x = 0 := by rw [bb_sub_left, hx, sub_self]
  rw [h4, bb_smul_left] at h6
  exact (mul_eq_zero.1 h6).resolve_left h5

private theorem cvec_pos (C : PlaneCircle) : 0 < (cvec C).1 := inv_pos.2 C.radius_pos

private theorem cvec_inj {C D : PlaneCircle} (h : cvec C = cvec D) : C = D := by
  have h1 : C.radius⁻¹ = D.radius⁻¹ := congrArg Prod.fst h
  have h2 : (C.radius⁻¹ : ℝ) • C.center = (D.radius⁻¹ : ℝ) • D.center := congrArg (fun v => v.2.1) h
  rw [h1] at h2
  exact circle_ext (smul_right_injective ℂ (inv_ne_zero D.radius_pos.ne') h2) (inv_injective h1)

private theorem bb_neg_left (v w : VV) : bb (-v) w = -bb v w := by
  rw [← neg_one_smul ℝ v, bb_smul_left]
  ring

private def Rep (C : Fin 4 → PlaneCircle) (q : Fin 4 → VV) : Prop :=
  ∀ i, q i = cvec (C i) ∨ q i = -cvec (C i)

private theorem Rep.mem {C : Fin 4 → PlaneCircle} {q : Fin 4 → VV} (h : Rep C q) (i : Fin 4) (z :
    ℂ) :
    z ∈ ((C i).toSphere : Set ℂ) ↔ bb (pvec z) (q i) = 0 := by
  rw [mem_iff_bb]
  rcases h i with h | h
  · rw [h]
  · rw [h, bb_comm _ (-_), bb_neg_left, neg_eq_zero, bb_comm]

private theorem tangent_mem {C D : PlaneCircle} {p : ℂ} (h : TangentAt C D p) :
    p ∈ (C.toSphere : Set ℂ) ∧ p ∈ (D.toSphere : Set ℂ) := by
  have : p ∈ (C.toSphere : Set ℂ) ∩ D.toSphere := by
    rw [show (C.toSphere : Set ℂ) ∩ D.toSphere = {p} from h]
    rfl
  exact this

private theorem tangent_unique {C D : PlaneCircle} {p z : ℂ} (h : TangentAt C D p)
    (h1 : z ∈ (C.toSphere : Set ℂ)) (h2 : z ∈ (D.toSphere : Set ℂ)) : z = p := by
  have : z ∈ (C.toSphere : Set ℂ) ∩ D.toSphere := ⟨h1, h2⟩
  rwa [show (C.toSphere : Set ℂ) ∩ D.toSphere = {p} from h] at this

private theorem GG_init {C : Fin 4 → PlaneCircle} (hC : IsDescartesConfiguration C) (e : Fin 4)
    (he : ∀ j, j ≠ e → dist (C e).center (C j).center = (C e).radius - (C j).radius) :
    ∃ q, GG q ∧ Rep C q ∧ q e = -cvec (C e) ∧ ∀ i ≠ e, q i = cvec (C i) := by
  obtain ⟨hinj, p, hp, hp2⟩ := hC
  obtain ⟨q, hq⟩ : ∃ q : Fin 4 → VV, q = fun i => if i = e then -cvec (C i) else cvec (C i) :=
      ⟨_, rfl⟩
  have q1 : q e = -cvec (C e) := by rw [hq]; simp
  have q2 : ∀ i ≠ e, q i = cvec (C i) := fun i hi => by rw [hq]; simp [hi]
  have hR : Rep C q := fun i => by
    by_cases hi : i = e
    · right
      rw [hi, q1]
    · exact Or.inl (q2 i hi)
  have h1 : ∀ i ≠ e, bb (q e) (q i) = -1 := by
    intro i hi
    have h2 := he i hi
    have r1 := (C e).radius_pos
    have r2 := (C i).radius_pos
    rw [Complex.dist_eq_re_im] at h2
    have h3 : 0 ≤ (C e).radius - (C i).radius := h2 ▸ Real.sqrt_nonneg _
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) h3] at h2
    rw [q1, q2 i hi, bb_neg_left, bb_cvec, h2]
    congr 1
    rw [div_eq_one_iff_eq (by positivity)]
    ring
  refine ⟨q, fun i j => ?_, hR, q1, q2⟩
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    rcases hR i with h | h
    · rw [h, bb_cvec_self]
    · rw [h, bb_neg_left, bb_comm, bb_neg_left, bb_cvec_self, neg_neg]
  rw [ite_eq_right hij]
  by_cases hi : i = e
  · rw [hi]
    exact h1 j fun h => hij (hi.trans h.symm)
  by_cases hj : j = e
  · rw [hj, bb_comm]
    exact h1 i hi
  have h2 := bb_sq_of_tangentAt (hp i j hij) (fun h => hij (hinj h))
  rw [← q2 i hi, ← q2 j hj] at h2
  rcases (sq_eq_sq_iff_eq_or_eq_neg.1 (h2.trans (one_pow 2).symm)) with h3 | h3
  · exfalso
    have h4 := tangent_mem (hp i j hij)
    have h5 := touch (x := q e) (p := p i j) (by rw [q2 i hi, bb_cvec_self])
      (by rw [q2 j hj, bb_cvec_self]) h3
      (fun h => hij (hinj (cvec_inj (by rw [← q2 i hi, ← q2 j hj, h]))))
      (by rw [bb_comm, h1 i hi, bb_comm, h1 j hj]) ((hR.mem i _).1 h4.1) ((hR.mem j _).1 h4.2)
    exact hp2 i j e hij hi hj (tangent_unique (hp i e hi) h4.1 ((hR.mem e _).2 h5))
  · exact h3

private theorem GG.swap {C : Fin 4 → PlaneCircle} {q : Fin 4 → VV} (hq : GG q) (hR : Rep C q)
    {i : Fin 4} {D : PlaneCircle} (hD : D ≠ C i)
    (hC : IsDescartesConfiguration (Function.update C i D)) :
    Rep (Function.update C i D) (ApollonianCirclePackingWanted.refl i q) := by
  obtain ⟨hinj, p, hp, hp2⟩ := hC
  have u1 : Function.update C i D i = D := Function.update_self _ _ _
  have u2 : ∀ j ≠ i, Function.update C i D j = C j := fun j hj => Function.update_of_ne hj _ _
  have hne : ∀ j ≠ i, D ≠ C j := fun j hj h => hj (hinj (by rw [u2 j hj, u1, h]))
  have ht : ∀ j ≠ i, TangentAt D (C j) (p i j) := fun j hj => by
    have := hp i j hj.symm
    rwa [u1, u2 j hj] at this
  have hsq : ∀ j ≠ i, bb (cvec D) (q j) = 1 ∨ bb (cvec D) (q j) = -1 := by
    intro j hj
    have h1 := bb_sq_of_tangentAt (ht j hj) (hne j hj)
    have h2 := (sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans (one_pow 2).symm))
    rcases hR j with h | h
    · rwa [h]
    · rw [h, bb_comm, bb_neg_left, bb_comm]
      rcases h2 with h2 | h2 <;> rw [h2] <;> simp
  have hvne : ∀ j ≠ i, cvec D ≠ q j := by
    intro j hj h
    rcases hR j with h1 | h1
    · exact hne j hj (cvec_inj (h.trans h1))
    · have h2 := cvec_pos D
      have h3 := cvec_pos (C j)
      rw [h, h1] at h2
      simp only [Prod.fst_neg] at h2
      linarith
  have hmix : ∀ j ≠ i, ∀ k ≠ i, bb (cvec D) (q j) = 1 → bb (cvec D) (q k) = -1 → False := by
    intro j hj k hk h1 h2
    have hjk : j ≠ k := by
      rintro rfl
      linarith
    have h4 := tangent_mem (ht j hj)
    have h5 := touch (x := q k) (p := p i j) (bb_cvec_self D) (by rw [hq j j, ite_eq_left rfl]) h1
      (hvne j hj) (by rw [h2, hq j k, ite_eq_right hjk]) ((mem_iff_bb D _).1 h4.1) ((hR.mem j _).1
          h4.2)
    exact hp2 i j k hj.symm hk.symm hjk (tangent_unique (ht k hk) h4.1 ((hR.mem k _).2 h5))
  have hfin : ∀ v : VV, (v = cvec D ∨ v = -cvec D) → bb v v = 1 → (∀ j, j ≠ i → bb v (q j) = -1) →
      Rep (Function.update C i D) (ApollonianCirclePackingWanted.refl i q) := by
    intro v hv hv1 hv2 j
    by_cases hj : j = i
    · subst hj
      rw [u1, ApollonianCirclePackingWanted.refl, Function.update_self]
      rcases hq.eq_or_eq hv1 hv2 with h | h
      · exfalso
        have h2 := cvec_pos D
        have h3 := cvec_pos (C j)
        rcases hv with h4 | h4 <;> rcases hR j with h5 | h5 <;> rw [h4, h5] at h
        · exact hD (cvec_inj h)
        · rw [h] at h2
          simp only [Prod.fst_neg] at h2
          linarith
        · rw [← h] at h3
          simp only [Prod.fst_neg] at h3
          linarith
        · exact hD (cvec_inj (neg_injective h))
      · rwa [← h]
    · rw [u2 j hj, ApollonianCirclePackingWanted.refl, Function.update_of_ne hj]
      exact hR j
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := exists_ne i
  rcases hsq j hj with h | h
  · refine hfin (-cvec D) (Or.inr rfl) (by
      rw [bb_neg_left, bb_comm, bb_neg_left, bb_cvec_self, neg_neg]) fun k hk => ?_
    rw [bb_neg_left]
    rcases hsq k hk with h1 | h1
    · rw [h1]
    · exact (hmix j hj k hk h h1).elim
  · refine hfin (cvec D) (Or.inl rfl) (bb_cvec_self D) fun k hk => ?_
    rcases hsq k hk with h1 | h1
    · exact (hmix k hk j hj h1 h).elim
    · exact h1

private theorem exists_circle {v : VV} (hv : bb v v = 1) (h0 : 0 < v.1) : ∃ D : PlaneCircle, cvec D
    = v := by
  refine ⟨⟨⟨(v.1⁻¹ : ℝ) • v.2.1, v.1⁻¹⟩, inv_pos.2 h0⟩, ?_⟩
  have h1 : v.2.2 = (v.2.1.re ^ 2 + v.2.1.im ^ 2 - 1) / v.1 := by
    rw [eq_div_iff h0.ne']
    simp only [bb] at hv
    linarith
  refine Prod.ext (inv_inv _) (Prod.ext ?_ ?_)
  · simp [cvec, h0.ne']
  · simp [cvec, h1, Complex.normSq_apply]
    field_simp

/-- a signed Gram quadruple with nonzero pair sums is a Descartes configuration -/
private theorem GG.descartes {C : Fin 4 → PlaneCircle} {q : Fin 4 → VV} (hq : GG q) (hR : Rep C q)
    (hs : ∀ i j, i ≠ j → (q i).1 + (q j).1 ≠ 0) : IsDescartesConfiguration C := by
  have hN : ∀ i j, i ≠ j → bb (q i + q j) (q i + q j) = 0 := by
    intro i j hij
    simp only [bb_add_left, bb_add_right, hq i i, hq j j, hq i j, hq j i, ite_eq_right hij,
      ite_eq_right hij.symm]
    norm_num
  have hinj : Function.Injective C := by
    intro i j h
    by_contra hij
    have h1 := hq i j
    have h2 := hs i j hij
    rw [ite_eq_right hij] at h1
    rcases hR i with h3 | h3 <;> rcases hR j with h4 | h4 <;> rw [h3, h4, h] at h1 h2
    · rw [bb_cvec_self] at h1
      norm_num at h1
    · simp at h2
    · simp at h2
    · rw [bb_neg_left, bb_comm, bb_neg_left, bb_cvec_self] at h1
      norm_num at h1
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 → Fin 4 → ℂ,
    p = fun i j => (((q i + q j).1)⁻¹ : ℝ) • (q i + q j).2.1 := ⟨_, rfl⟩
  have hpv : ∀ i j, i ≠ j → bb (pvec (p i j)) (q i + q j) = 0 := fun i j hij => by
    rw [bb_pvec_null (hN i j hij) (hs i j hij), hp]
  have hpe : ∀ i j, i ≠ j → q i + q j = (q i + q j).1 • pvec (p i j) := fun i j hij =>
    null_eq (hN i j hij) (hpv i j hij)
  refine ⟨hinj, p, fun i j hij => ?_, fun i j k hij hik hjk h => ?_⟩
  · have hc : ∀ l, bb (q i + q j) (q l) = 0 → bb (pvec (p i j)) (q l) = 0 := by
      intro l hl
      rw [hpe i j hij, bb_smul_left] at hl
      exact (mul_eq_zero.1 hl).resolve_left (hs i j hij)
    ext z
    rw [Set.mem_inter_iff, hR.mem i, hR.mem j, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : bb (pvec z) (q i + q j) = 0 := by rw [bb_add_right, h1, h2, add_zero]
      rw [(bb_pvec_null (hN i j hij) (hs i j hij) z).1 h3, hp]
    · rintro rfl
      refine ⟨hc i ?_, hc j ?_⟩
      · rw [bb_add_left, hq i i, hq j i, ite_eq_left rfl, ite_eq_right hij.symm]
        norm_num
      · rw [bb_add_left, hq i j, hq j j, ite_eq_left rfl, ite_eq_right hij]
        norm_num
  · have h1 : bb (q i + q j) (q i + q k) = -2 := by
      simp only [bb_add_left, bb_add_right, hq i i, hq j i, hq i k, hq j k,
        ite_eq_right hij.symm, ite_eq_right hik, ite_eq_right hjk]
      norm_num
    rw [hpe i j hij, hpe i k hik, h, bb_smul_left, bb_smul_right] at h1
    have h2 : bb (pvec (p i k)) (pvec (p i k)) = 0 := by
      simp only [bb, pvec, Complex.normSq_apply]
      ring
    rw [h2] at h1
    norm_num at h1

private noncomputable def hs (X : XS) : VV := (1 / 2 : ℝ) • (X.1 0 + X.1 1 + X.1 2)

/-- `q` is the triangle of `X` (placed by `σ`) together with its new circle at `l` -/
private def St (X : XS) (l : Fin 4) (σ : Fin 3 → Fin 4) (q : Fin 4 → VV) : Prop :=
  Function.Injective σ ∧ (∀ m, σ m ≠ l) ∧ q l = dd X ∧ ∀ m, q (σ m) = hs X - X.1 m

private theorem sum_four {σ : Fin 3 → Fin 4} {l : Fin 4} (h1 : Function.Injective σ)
    (h2 : ∀ m, σ m ≠ l) (q : Fin 4 → VV) : ∑ j, q j = q l + ∑ m, q (σ m) := by
  have h3 : Finset.univ.erase l = Finset.univ.image σ := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_erase.2 ⟨h2 m, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ h1]
      simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), h3, Finset.sum_image fun a _ b _ h => h1 h]

private theorem St.child {X : XS} {l : Fin 4} {σ : Fin 3 → Fin 4} {q : Fin 4 → VV}
    (h : St X l σ q) (m : Fin 3) :
    St (ch m X) (σ m) (Function.update σ m l) (refl (σ m) q) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : hs (ch m X) = hs X + X.1 m + (2 : ℝ) • X.2 := by
    fin_cases m <;> simp [hs, ch] <;> module
  refine ⟨fun a b hab => ?_, fun a => ?_, ?_, fun a => ?_⟩
  · by_cases ha : a = m <;> by_cases hb : b = m
    · rw [ha, hb]
    · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (h2 b)
    · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (h2 a)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact h1 hab
  · by_cases ha : a = m
    · rw [ha, Function.update_self]
      exact (h2 m).symm
    · rw [Function.update_of_ne ha]
      exact fun h => ha (h1 h)
  · rw [refl, Function.update_self, sum_four h1 h2, h3, dd_ch]
    simp only [h4, Fin.sum_univ_three, hs, dd]
    module
  · by_cases ha : a = m
    · rw [ha, Function.update_self, refl, Function.update_of_ne (h2 m).symm, h3, e1]
      simp only [ch, ite_true, hs, dd]
      module
    · rw [Function.update_of_ne ha, refl, Function.update_of_ne fun h => ha (h1 h), h4, e1]
      simp only [ch, ha, ite_false]
      module

private theorem refl_refl (i : Fin 4) (q : Fin 4 → VV) : refl i (refl i q) = q := by
  have h1 : ∑ j, refl i q j = (3 : ℝ) • ∑ j, q j - (4 : ℝ) • q i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_congr rfl fun j hj => by
        rw [refl, Function.update_of_ne (Finset.ne_of_mem_erase hj)],
      refl, Function.update_self, ← Finset.add_sum_erase _ q (Finset.mem_univ i)]
    module
  funext j
  by_cases hj : j = i
  · subst hj
    conv_lhs => rw [refl]
    rw [Function.update_self, h1, refl, Function.update_self]
    module
  · rw [refl, Function.update_of_ne hj, refl, Function.update_of_ne hj]

private theorem GV.bb_dd {X : XS} (h : GV X) : bb X.2 (dd X) = 2 := by
  simp only [dd, bb_add_right, bb_smul_right, h.orth, h.unit]
  norm_num

private theorem dimH_sphere_le (c : ℂ) (r : ℝ) : dimH (Metric.sphere c r) ≤ 1 := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.sphere_eq_empty_of_neg hr, dimH_empty]
    exact bot_le
  · have h1 : Metric.sphere c r = Set.range (circleMap c r) := by
      rw [range_circleMap, abs_of_nonneg hr]
    rw [h1]
    refine (lipschitzWith_circleMap c r).dimH_range_le.trans (le_of_eq ?_)
    exact Real.dimH_univ

private structure GA (X : XS) : Prop where
  null : ∀ i, bb (X.1 i) (X.1 i) = 0
  off : ∀ i j, i ≠ j → bb (X.1 i) (X.1 j) = -2
  unit : bb X.2 X.2 = 1
  orth : ∀ i, bb X.2 (X.1 i) = 0

private theorem GA.chh {X : XS} (h : GA X) (i : Fin 3) : GA (ch i X) := by
  have o' : ∀ i, bb (X.1 i) X.2 = 0 := fun i => by rw [bb_comm, h.orth]
  have e1 : (ApollonianCirclePackingWanted.ch i X).1 i = X.1 i := by simp
      [ApollonianCirclePackingWanted.ch]
  have e2 : ∀ j, j ≠ i → (ApollonianCirclePackingWanted.ch i X).1 j = X.1 j + X.1 i + (2 : ℝ) •
      X.2 :=
    fun j hj => by simp [ApollonianCirclePackingWanted.ch, hj]
  have e3 : (ApollonianCirclePackingWanted.ch i X).2 = X.2 + X.1 i := rfl
  refine ⟨fun j => ?_, fun j k hjk => ?_, ?_, fun j => ?_⟩
  · by_cases hj : j = i
    · rw [hj, e1, h.null]
    · rw [e2 j hj]
      simp only [bb_add_left, bb_add_right, bb_smul_left, bb_smul_right, h.null, h.unit, h.orth, o',
        h.off j i hj, h.off i j (Ne.symm hj)]
      norm_num
  · by_cases hj : j = i
    · have hk : k ≠ i := fun hk => hjk (hj.trans hk.symm)
      rw [hj, e1, e2 k hk]
      simp only [bb_add_right, bb_smul_right, h.null, o', h.off i k (Ne.symm hk)]
      norm_num
    · by_cases hk : k = i
      · rw [hk, e1, e2 j hj]
        simp only [bb_add_left, bb_smul_left, h.null, h.orth, h.off j i hj]
        norm_num
      · rw [e2 j hj, e2 k hk]
        simp only [bb_add_left, bb_add_right, bb_smul_left, bb_smul_right, h.null, h.unit, h.orth,
          o', h.off j i hj, h.off i k (Ne.symm hk), h.off j k hjk]
        norm_num
  · rw [e3]
    simp only [bb_add_left, bb_add_right, h.null, h.unit, h.orth, o']
    norm_num
  · rw [e3]
    by_cases hj : j = i
    · rw [hj, e1, bb_add_left, h.orth, h.null, add_zero]
    · rw [e2 j hj]
      simp only [bb_add_left, bb_add_right, bb_smul_right, h.null, h.unit, h.orth, o',
        h.off i j (Ne.symm hj)]
      norm_num

private theorem GV.ga {X : XS} (h : GV X) : GA X := ⟨h.null, h.off, h.unit, h.orth⟩

private theorem GA.actt {X : XS} (h : GA X) (w : List (Fin 3)) : GA (act w X) := by
  induction w generalizing X with
  | nil => exact h
  | cons i w ih => exact ih (h.chh i)

private noncomputable def Lf (W : VV) (X : XS) : RS := (fun i => bb W (X.1 i), bb W X.2)

private theorem Lf_ch (W : VV) (i : Fin 3) (X : XS) : Lf W (ch i X) = ch i (Lf W X) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · by_cases h : j = i <;> simp [Lf, ch, h, bb_add_right, bb_smul_right]
  · simp [Lf, ch, bb_add_right]

private theorem Lf_act (W : VV) (w : List (Fin 3)) (X : XS) : Lf W (act w X) = act w (Lf W X) := by
  induction w generalizing X with
  | nil => rfl
  | cons i w ih => rw [act, ih, Lf_ch]; rfl

private theorem Lf_dd (W : VV) (X : XS) : bb W (dd X) = dd (Lf W X) := by
  simp [dd, Lf, bb_add_right, bb_smul_right]
  ring

private theorem dd_act_pos {x : RS} (h : ∀ i, 0 ≤ x.1 i) (h2 : 0 ≤ x.2) (w : List (Fin 3)) :
    dd x ≤ dd (act w x) := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons i w ih =>
    refine le_trans ?_ (ih (x := ch i x) (fun j => ?_) ?_)
    · rw [dd_ch_real]
      linarith [h i]
    · by_cases hj : j = i
      · rw [hj, ch_self]
        exact h i
      · rw [ch_ne hj]
        linarith [h i, h j]
    · rw [ch_snd]
      linarith [h i]

private theorem dd_act_neg {x : RS} (h : ∀ i, x.1 i ≤ 0) (h2 : x.2 ≤ 0) (w : List (Fin 3)) :
    dd (act w x) ≤ 0 := by
  induction w generalizing x with
  | nil =>
    change dd x ≤ 0
    rw [dd_real]
    linarith [h 0, h 1, h 2]
  | cons i w ih =>
    refine ih (x := ch i x) (fun j => ?_) ?_
    · by_cases hj : j = i
      · rw [hj, ch_self]
        exact h i
      · rw [ch_ne hj]
        linarith [h i, h j]
    · rw [ch_snd]
      linarith [h i]

private theorem GA.two_le {X : XS} (h : GA X) (w : List (Fin 3)) : 2 ≤ bb X.2 (dd (act w X)) := by
  rw [Lf_dd, Lf_act]
  refine le_trans (le_of_eq ?_) (dd_act_pos (fun i => ?_) ?_ w)
  · rw [dd_real]
    simp [Lf, h.orth, h.unit]
  · simp [Lf, h.orth]
  · simp [Lf, h.unit]

private theorem GA.four_le {X : XS} (h : GA X) (i : Fin 3) (w : List (Fin 3)) :
    4 ≤ bb X.2 (dd (act (i :: w) X)) := by
  rw [Lf_dd, Lf_act, act]
  have e1 : (Lf X.2 X).2 = 1 := h.unit
  have e2 : ∀ i, (Lf X.2 X).1 i = 0 := h.orth
  refine le_trans (le_of_eq ?_) (dd_act_pos (fun j => ?_) ?_ w)
  · rw [dd_ch_real, dd_real, e1, e2, e2, e2, e2]
    norm_num
  · by_cases hj : j = i
    · rw [hj, ch_self, e2]
    · rw [ch_ne hj, e2, e2, e1]
      norm_num
  · rw [ch_snd, e1, e2]
    norm_num

private theorem GA.sep_le {X : XS} (h : GA X) {i j : Fin 3} (hij : i ≠ j) (w : List (Fin 3)) :
    bb (ch i X).2 (dd (act w (ch j X))) ≤ 0 := by
  have o' : ∀ i, bb (X.1 i) X.2 = 0 := fun i => by rw [bb_comm, h.orth]
  rw [Lf_dd, Lf_act]
  refine dd_act_neg (fun m => ?_) ?_ w
  · change bb (X.2 + X.1 i) (if m = j then X.1 j else X.1 m + X.1 j + (2 : ℝ) • X.2) ≤ 0
    split_ifs with hm
    · rw [bb_add_left, h.orth, h.off i j hij]
      norm_num
    · by_cases hmi : m = i
      · rw [hmi]
        simp only [bb_add_left, bb_add_right, bb_smul_right, h.orth, h.unit, h.null, o', h.off i j
            hij]
        norm_num
      · simp only [bb_add_left, bb_add_right, bb_smul_right, h.orth, h.unit, h.off i m (Ne.symm
          hmi), o',
          h.off i j hij]
        norm_num
  · change bb (X.2 + X.1 i) (X.2 + X.1 j) ≤ 0
    simp only [bb_add_left, bb_add_right, h.orth, h.unit, o', h.off i j hij]
    norm_num

private theorem GA.inj {X : XS} (h : GA X) {v w : List (Fin 3)}
    (hvw : dd (act v X) = dd (act w X)) : v = w := by
  have h0 : bb X.2 (dd X) = 2 := by
    rw [Lf_dd, dd_real]
    simp [Lf, h.orth, h.unit]
  induction v generalizing X w with
  | nil =>
    cases w with
    | nil => rfl
    | cons j w =>
      have := h.four_le j w
      rw [← hvw] at this
      change 4 ≤ bb X.2 (dd X) at this
      linarith
  | cons i v ih =>
    cases w with
    | nil =>
      have := h.four_le i v
      rw [hvw] at this
      change 4 ≤ bb X.2 (dd X) at this
      linarith
    | cons j w =>
      by_cases hij : i = j
      · subst hij
        rw [ih (h.chh i) hvw (by
          rw [Lf_dd, dd_real]
          simp [Lf, (h.chh i).orth, (h.chh i).unit])]
      · have h1 := (h.chh i).two_le v
        have h2 := h.sep_le hij w
        change dd (ApollonianCirclePackingWanted.act v (ApollonianCirclePackingWanted.ch i X)) = dd
            (ApollonianCirclePackingWanted.act w (ApollonianCirclePackingWanted.ch j X)) at hvw
        rw [hvw] at h1
        linarith

private theorem bb_sub_right (u v w : VV) : bb u (v - w) = bb u v - bb u w := by
  rw [bb_comm, bb_sub_left, bb_comm v, bb_comm w]

private theorem GG.desc {q : Fin 4 → VV} (h : GG q) :
    (∑ j, (q j).1) ^ 2 = 2 * ∑ j, (q j).1 ^ 2 := by
  obtain ⟨c, hc⟩ := h.exists_coeff ((0, 0, -2) : VV)
  have h0 : ∀ v : VV, bb ((0, 0, -2) : VV) v = v.1 := fun v => by
    simp [bb]
    ring
  have h1 : ∀ j, (q j).1 = 2 * c j - ∑ i, c i := by
    intro j
    rw [← h0, hc, bb_sum_left, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [bb_smul_left, h _ _]
    fin_cases j <;> norm_num <;> ring
  have h2 : ∑ i, c i * (q i).1 = 0 := by
    have h3 : bb (∑ i, c i • q i) ((0, 0, -2) : VV) = 0 := by
      rw [← hc]
      simp [bb]
    rw [bb_sum_left] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bb_smul_left, bb_comm, h0]
  simp only [Fin.sum_univ_four] at h1 h2 ⊢
  rw [h1 0, h1 1, h1 2, h1 3] at h2 ⊢
  linear_combination (-4) * h2

private noncomputable def Xr (q : Fin 4 → VV) (l : Fin 4) (σ : Fin 3 → Fin 4) : XS :=
  (fun m => (∑ j, q j) - q l - q (σ m), (1 / 2 : ℝ) • (∑ j, q j) - q l)

private theorem GG.ss {q : Fin 4 → VV} (h : GG q) : bb (∑ j, q j) (∑ j, q j) = -8 := by
  rw [bb_sum_left, Finset.sum_congr rfl fun j _ => (bb_comm _ _).trans (h.sum_left j)]
  norm_num

private theorem GG.xr {q : Fin 4 → VV} (h : GG q) {l : Fin 4} {σ : Fin 3 → Fin 4}
    (h1 : Function.Injective σ) (h2 : ∀ m, σ m ≠ l) : GA (Xr q l σ) := by
  have s' : ∀ j, bb (q j) (∑ i, q i) = -2 := fun j => by rw [bb_comm, h.sum_left]
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_, fun i => ?_⟩ <;>
    simp only [Xr, bb_sub_left, bb_sub_right, bb_smul_left, bb_smul_right, h.sum_left, s', h.ss,
      h _ _, h2 _, (h2 _).symm, ite_true, ite_false]
  · norm_num
  · rw [ite_eq_right fun e => hij (h1 e)]
    norm_num
  · norm_num
  · norm_num

private theorem xr_st {q : Fin 4 → VV} {l : Fin 4} {σ : Fin 3 → Fin 4}
    (h1 : Function.Injective σ) (h2 : ∀ m, σ m ≠ l) : St (Xr q l σ) l σ (refl l q) := by
  have e := sum_four h1 h2 q
  rw [Fin.sum_univ_three] at e
  refine ⟨h1, h2, ?_, fun m => ?_⟩
  · rw [refl, Function.update_self]
    simp only [Xr, dd]
    rw [e]
    module
  · rw [refl, Function.update_of_ne (h2 m)]
    simp only [Xr, hs]
    rw [e]
    module

private theorem GG.xr_sep {q : Fin 4 → VV} (h : GG q) {l m : Fin 4} {σ τ : Fin 3 → Fin 4}
    (hlm : l ≠ m) (w : List (Fin 3)) : bb (Xr q l σ).2 (dd (act w (Xr q m τ))) ≤ 0 := by
  have s' : ∀ j, bb (q j) (∑ i, q i) = -2 := fun j => by rw [bb_comm, h.sum_left]
  rw [Lf_dd, Lf_act]
  refine dd_act_neg (fun a => ?_) ?_ w <;>
    simp only [Lf, Xr, bb_sub_left, bb_sub_right, bb_smul_left, bb_smul_right, h.sum_left, s', h.ss,
      h _ _, hlm, ite_false]
  · split_ifs <;> norm_num
  · norm_num

private def IV (c M μ : ℝ) (j : Fin 3) (x : RS) : Prop :=
  (4 * x.2 ^ 2 + x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2
      = 2 * (x.1 0 * x.1 1 + x.1 1 * x.1 2 + x.1 2 * x.1 0)) ∧
  2 * x.1 j = x.1 0 + x.1 1 + x.1 2 + 2 * c ∧ (∀ i, i ≠ j → μ ≤ x.1 i) ∧
  (x.2 ≤ 0 → x.1 0 + x.1 1 + x.1 2 - x.1 j - 2 * x.2 ≤ M)

private theorem IV_sc {c M μ P Q s : ℝ} (hc : 0 < c) (hμ : 0 < μ) (hM : μ * M ≤ c ^ 2)
    (h : s ^ 2 = P * Q - c ^ 2) (hP : μ ≤ P) (hQ : μ ≤ Q) (hs : s ≤ 0 → P + Q - 2 * s ≤ M) :
    0 < P + Q + 2 * s ∧ μ ≤ P + Q + 2 * s ∧
      (s + P ≤ 0 → P + (P + Q + 2 * s) - 2 * (s + P) ≤ M) := by
  have h1 : 0 < P := by linarith
  have h2 : 0 < Q := by linarith
  have h3 : 0 < P + Q + 2 * s := by
    by_contra hcon
    have : (P + Q) ^ 2 ≤ (2 * s) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (P - Q), pow_pos hc 2]
  refine ⟨h3, ?_, fun h4 => ?_⟩
  · rcases le_or_gt s 0 with h4 | h4
    · have h5 := hs h4
      have h6 : (P + Q + 2 * s) * P = (s + P) ^ 2 + c ^ 2 := by linear_combination -h
      have h7 : μ * P ≤ μ * M := mul_le_mul_of_nonneg_left (by linarith) hμ.le
      refine le_of_mul_le_mul_right ?_ h1
      nlinarith [sq_nonneg (s + P)]
    · linarith
  · have := hs (by linarith)
    linarith

set_option linter.flexible false in
private theorem IV.other {c M μ : ℝ} {j : Fin 3} {x : RS} (h : IV c M μ j x) (hc : 0 < c) (hμ : 0 <
    μ)
    (hM : μ * M ≤ c ^ 2) {i : Fin 3} (hij : i ≠ j) : IV c M μ j (ch i x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [ch] <;> linear_combination h1
  · fin_cases i <;> fin_cases j <;> simp at hij h2 <;> simp [ch] <;> linarith
  · intro k hk
    fin_cases i <;> fin_cases j <;> simp at hij h2 <;> fin_cases k <;> simp at hk <;> simp [ch]
    all_goals try exact h3 _ (by decide)
    · have := (IV_sc (s := x.2) (P := x.1 0) (Q := x.1 2) hc hμ hM (by
        have e : x.1 1 = x.1 0 + x.1 2 + 2 * c := by linarith
        rw [e] at h1
        linear_combination h1 / 4) (h3 0 (by decide)) (h3 2 (by decide)) (fun h => by
          have := h4 h
          simp at this
          linarith)).2.1
      linarith
    · have := (IV_sc (s := x.2) (P := x.1 0) (Q := x.1 1) hc hμ hM (by
        have e : x.1 2 = x.1 0 + x.1 1 + 2 * c := by linarith
        rw [e] at h1
        linear_combination h1 / 4) (h3 0 (by decide)) (h3 1 (by decide)) (fun h => by
          have := h4 h
          simp at this
          linarith)).2.1
      linarith
    · have := (IV_sc (s := x.2) (P := x.1 1) (Q := x.1 2) hc hμ hM (by
        have e : x.1 0 = x.1 1 + x.1 2 + 2 * c := by linarith
        rw [e] at h1
        linear_combination h1 / 4) (h3 1 (by decide)) (h3 2 (by decide)) (fun h => by
          have := h4 h
          simp at this
          linarith)).2.1
      linarith
    · have := (IV_sc (s := x.2) (P := x.1 1) (Q := x.1 0) hc hμ hM (by
        have e : x.1 2 = x.1 0 + x.1 1 + 2 * c := by linarith
        rw [e] at h1
        linear_combination h1 / 4) (h3 1 (by decide)) (h3 0 (by decide)) (fun h => by
          have := h4 h
          simp at this
          linarith)).2.1
      linarith
    · have := (IV_sc (s := x.2) (P := x.1 2) (Q := x.1 1) hc hμ hM (by
        have e : x.1 0 = x.1 1 + x.1 2 + 2 * c := by linarith
        rw [e] at h1
        linear_combination h1 / 4) (h3 2 (by decide)) (h3 1 (by decide)) (fun h => by
          have := h4 h
          simp at this
          linarith)).2.1
      linarith
    · have := (IV_sc (s := x.2) (P := x.1 2) (Q := x.1 0) hc hμ hM (by
        have e : x.1 1 = x.1 0 + x.1 2 + 2 * c := by linarith
        rw [e] at h1
        linear_combination h1 / 4) (h3 2 (by decide)) (h3 0 (by decide)) (fun h => by
          have := h4 h
          simp at this
          linarith)).2.1
      linarith
  · intro h5
    have h6 := h3 i hij
    rw [ch_snd] at h5
    have h7 := h4 (by linarith)
    fin_cases i <;> fin_cases j <;> simp at hij h2 h5 h6 h7 <;> simp [ch] <;>
      linarith [h3 0, h3 1, h3 2]

private theorem IV_base {c μ P Q s J : ℝ} (hc : 0 < c) (hμ : 0 < μ) (h : s ^ 2 = P * Q - c ^ 2)
    (hP : μ ≤ P) (hQ : μ ≤ Q) (hJ : J = P + Q + 2 * c) :
    -(P + Q) < 2 * s ∧ 0 < P ∧ 0 < Q ∧ 0 < J ∧ (2 * c ≤ s → 2 * c ≤ P + Q) := by
  have h1 : 0 < P := by linarith
  have h2 : 0 < Q := by linarith
  refine ⟨?_, h1, h2, by linarith, fun h5 => ?_⟩
  · by_contra hcon
    have : (P + Q) ^ 2 ≤ (2 * s) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (P - Q), pow_pos hc 2]
  · by_contra hcon
    have h6 : (P + Q) ^ 2 < (2 * c) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (P - Q)]

set_option linter.flexible false in
private theorem IV.sc {c M μ : ℝ} {j : Fin 3} {x : RS} (h : IV c M μ j x) (hc : 0 < c) (hμ : 0 < μ)
    :
    (∀ i, 0 < x.1 i) ∧ 0 < dd x ∧ KK (ch j x) ∧ (2 * c ≤ x.2 → KK x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hq : 4 * (ch j x).2 ^ 2 + (ch j x).1 0 ^ 2 + (ch j x).1 1 ^ 2 + (ch j x).1 2 ^ 2
      = 2 * ((ch j x).1 0 * (ch j x).1 1 + (ch j x).1 1 * (ch j x).1 2 + (ch j x).1 2 * (ch j x).1
          0) := by
    fin_cases j <;> simp [ch] <;> linear_combination h1
  rw [dd_real]
  have hb : ∃ P Q, -(P + Q) < 2 * x.2 ∧ 0 < P ∧ 0 < Q ∧ 0 < x.1 j ∧ (2 * c ≤ x.2 → 2 * c ≤ P + Q) ∧
      ((j = 0 ∧ P = x.1 1 ∧ Q = x.1 2) ∨ (j = 1 ∧ P = x.1 0 ∧ Q = x.1 2) ∨
        (j = 2 ∧ P = x.1 0 ∧ Q = x.1 1)) := by
    fin_cases j <;> simp at h2
    · obtain ⟨a, b, d, e, f⟩ := IV_base (P := x.1 1) (Q := x.1 2) (s := x.2) (J := x.1 0) hc hμ (by
        have e : x.1 0 = x.1 1 + x.1 2 + 2 * c := by linarith
        rw [e] at h1
        linear_combination h1 / 4) (h3 1 (by decide)) (h3 2 (by decide)) (by linarith)
      exact ⟨_, _, a, b, d, e, f, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨a, b, d, e, f⟩ := IV_base (P := x.1 0) (Q := x.1 2) (s := x.2) (J := x.1 1) hc hμ (by
        have e : x.1 1 = x.1 0 + x.1 2 + 2 * c := by linarith
        rw [e] at h1
        linear_combination h1 / 4) (h3 0 (by decide)) (h3 2 (by decide)) (by linarith)
      exact ⟨_, _, a, b, d, e, f, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · obtain ⟨a, b, d, e, f⟩ := IV_base (P := x.1 0) (Q := x.1 1) (s := x.2) (J := x.1 2) hc hμ (by
        have e : x.1 2 = x.1 0 + x.1 1 + 2 * c := by linarith
        rw [e] at h1
        linear_combination h1 / 4) (h3 0 (by decide)) (h3 1 (by decide)) (by linarith)
      exact ⟨_, _, a, b, d, e, f, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  obtain ⟨P, Q, a, b, d, e, f, hh⟩ := hb
  rcases hh with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    refine ⟨fun i => ?_, by linarith, ⟨⟨fun i => ?_, ?_, fun i => ?_⟩, hq, fun i => ?_⟩,
      fun h5 => ⟨⟨fun i => ?_, by linarith, fun i => ?_⟩, h1, fun i => ?_⟩⟩
    · fin_cases i <;> simp <;> linarith
    · fin_cases i <;> simp [ch] <;> linarith
    · simp [ch]
      linarith
    · fin_cases i <;> simp [ch] <;> linarith
    · fin_cases i <;> simp [ch] <;> linarith
    · fin_cases i <;> simp <;> linarith
    · have := f h5
      fin_cases i <;> simp <;> linarith
    · fin_cases i <;> simp <;> linarith

private theorem GA.gv {X : XS} (h : GA X) (hk : KK (pj X)) : GV X := ⟨h.null, h.off, h.unit,
    h.orth, hk⟩

private theorem reduce {P : XS → Prop} (hV : ∀ X, GV X → P X)
    (hS : ∀ X, GA X → (∀ i, 0 < (X.1 i).1) → 0 < (dd X).1 → (∀ i, P (ch i X)) → P X)
    {c M μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) (hM : μ * M ≤ c ^ 2) {j : Fin 3} (n : ℕ) {X : XS}
    (hX : GA X) (hI : IV c M μ j (pj X)) (hn : 2 * c ≤ X.2.1 + n * μ) : P X := by
  induction n generalizing X with
  | zero => exact hV X (hX.gv ((hI.sc hc hμ).2.2.2 (by
    change 2 * c ≤ X.2.1
    simpa using hn)))
  | succ n ih =>
    obtain ⟨h1, h2, h3, -⟩ := hI.sc hc hμ
    refine hS X hX h1 (by rw [pj_dd]; exact h2) fun i => ?_
    by_cases hij : i = j
    · subst hij
      exact hV _ ((hX.chh i).gv (by rw [pj_ch]; exact h3))
    · refine ih (hX.chh i) (by rw [pj_ch]; exact hI.other hc hμ hM hij) ?_
      have h4 : μ ≤ (X.1 i).1 := hI.2.2.1 i hij
      change _ ≤ (X.2 + X.1 i).1 + _
      rw [Prod.fst_add]
      push_cast at hn
      linarith

private theorem reduce' {P : XS → Prop} (hV : ∀ X, GV X → P X)
    (hS : ∀ X, GA X → (∀ i, 0 < (X.1 i).1) → 0 < (dd X).1 → (∀ i, P (ch i X)) → P X)
    {c : ℝ} (hc : 0 < c) {j : Fin 3} {X : XS} (hX : GA X) (hp : ∀ i, 0 < (X.1 i).1)
    (hq : 4 * (pj X).2 ^ 2 + (pj X).1 0 ^ 2 + (pj X).1 1 ^ 2 + (pj X).1 2 ^ 2
      = 2 * ((pj X).1 0 * (pj X).1 1 + (pj X).1 1 * (pj X).1 2 + (pj X).1 2 * (pj X).1 0))
    (hj : 2 * (pj X).1 j = (pj X).1 0 + (pj X).1 1 + (pj X).1 2 + 2 * c) : P X := by
  obtain ⟨M, hM⟩ : ∃ M, M = |(pj X).1 0 + (pj X).1 1 + (pj X).1 2 - (pj X).1 j - 2 * (pj X).2| +
      1 :=
    ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min (c ^ 2 / M) (min (X.1 0).1 (min (X.1 1).1 (X.1 2).1)) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by
    rw [hμ]
    exact lt_min (by positivity) (lt_min (hp 0) (lt_min (hp 1) (hp 2)))
  have hμi : ∀ i, μ ≤ (X.1 i).1 := by
    intro i
    have h1 : μ ≤ min (X.1 0).1 (min (X.1 1).1 (X.1 2).1) := hμ ▸ min_le_right _ _
    have h2 := le_min_iff.1 h1
    have h3 := le_min_iff.1 h2.2
    fin_cases i
    · exact h2.1
    · exact h3.1
    · exact h3.2
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 * c - X.2.1) / μ)
  rw [div_le_iff₀ hμ0] at hn
  refine reduce hV hS hc hμ0 (M := M) (j := j) ?_ n hX ⟨hq, hj, fun i _ => hμi i, fun _ => ?_⟩ (by
      linarith)
  · rw [← le_div_iff₀ hM0, hμ]
    exact min_le_left _ _
  · rw [hM]
    linarith [le_abs_self ((pj X).1 0 + (pj X).1 1 + (pj X).1 2 - (pj X).1 j - 2 * (pj X).2)]

private noncomputable abbrev Xo (q : Fin 4 → VV) (l : Fin 4) : XS := Xr q l l.succAbove

private inductive TQ (q₀ : Fin 4 → VV) : XS → Fin 4 → (Fin 3 → Fin 4) → (Fin 4 → VV) → Prop
  | root (l : Fin 4) : TQ q₀ (Xo q₀ l) l l.succAbove (refl l q₀)
  | child {X : XS} {l : Fin 4} {σ : Fin 3 → Fin 4} {q : Fin 4 → VV} (m : Fin 3)
      (h : TQ q₀ X l σ q) : TQ q₀ (ch m X) (σ m) (Function.update σ m l) (refl (σ m) q)

private theorem TQ.st {q₀ q : Fin 4 → VV} {X : XS} {l : Fin 4} {σ : Fin 3 → Fin 4}
    (h : TQ q₀ X l σ q) : St X l σ q := by
  induction h with
  | root l => exact xr_st Fin.succAbove_right_injective (Fin.succAbove_ne l)
  | child m _ ih => exact ih.child m

private theorem TQ.gg {q₀ q : Fin 4 → VV} (h₀ : GG q₀) {X : XS} {l : Fin 4} {σ : Fin 3 → Fin 4}
    (h : TQ q₀ X l σ q) : GG q := by
  induction h with
  | root l => exact h₀.refl l
  | child m _ ih => exact ih.refl _

private theorem TQ.word {q₀ q : Fin 4 → VV} {X : XS} {l : Fin 4} {σ : Fin 3 → Fin 4}
    (h : TQ q₀ X l σ q) : ∃ l₀ w, X = act w (Xo q₀ l₀) := by
  induction h with
  | root l => exact ⟨l, [], rfl⟩
  | child m _ ih =>
    obtain ⟨l₀, w, hw⟩ := ih
    exact ⟨l₀, w ++ [m], by rw [act_append, ← hw]; rfl⟩

private theorem TQ_all (q₀ : Fin 4 → VV) (l₀ : Fin 4) (w : List (Fin 3)) :
    ∃ l σ q, TQ q₀ (act w (Xo q₀ l₀)) l σ q := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨_, _, _, TQ.root l₀⟩
  | append_singleton w m ih =>
    obtain ⟨l, σ, q, h⟩ := ih
    refine ⟨σ m, Function.update σ m l, refl (σ m) q, ?_⟩
    rw [act_append]
    exact h.child m

private theorem TQ.back {q₀ q : Fin 4 → VV} {X : XS} {l : Fin 4} {σ : Fin 3 → Fin 4}
    (h : TQ q₀ X l σ q) : refl l q = q₀ ∨ ∃ X' l' σ', TQ q₀ X' l' σ' (refl l q) := by
  cases h with
  | root l => exact Or.inl (refl_refl _ _)
  | child m h =>
    right
    rw [refl_refl]
    exact ⟨_, _, _, h⟩

private theorem TQ.inA {q₀ q : Fin 4 → VV} {X : XS} {l : Fin 4} {σ : Fin 3 → Fin 4}
    (h : TQ q₀ X l σ q) (i : Fin 4) :
    (∃ j, q i = q₀ j) ∨ ∃ l₀ w, q i = dd (act w (Xo q₀ l₀)) := by
  induction h with
  | root l =>
    by_cases hi : i = l
    · subst hi
      exact Or.inr ⟨i, [], (TQ.root i).st.2.2.1⟩
    · rw [refl, Function.update_of_ne hi]
      exact Or.inl ⟨i, rfl⟩
  | @child X l σ q m h ih =>
    by_cases hi : i = σ m
    · subst hi
      obtain ⟨l₀, w, hw⟩ := (h.child m).word
      right
      exact ⟨l₀, w, by rw [← hw]; exact (h.child m).st.2.2.1⟩
    · rw [refl, Function.update_of_ne hi]
      exact ih

private theorem exists_idx {σ : Fin 3 → Fin 4} {l i : Fin 4} (h1 : Function.Injective σ)
    (h2 : ∀ m, σ m ≠ l) (hi : i ≠ l) : ∃ m, σ m = i := by
  have h3 : Finset.univ.image σ = Finset.univ.erase l := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_erase.2 ⟨h2 m, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ h1]
      simp
  have h4 : i ∈ Finset.univ.image σ := by
    rw [h3]
    exact Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
  obtain ⟨m, -, hm⟩ := Finset.mem_image.1 h4
  exact ⟨m, hm⟩

private theorem reach_fwd {C₀ : Fin 4 → PlaneCircle} {q₀ : Fin 4 → VV} (h₀ : GG q₀) (hR : Rep C₀ q₀)
    {C : Fin 4 → PlaneCircle} (h : IsReachable C₀ C) :
    ∃ q, GG q ∧ Rep C q ∧ (q = q₀ ∨ ∃ X l σ, TQ q₀ X l σ q) := by
  induction h with
  | base => exact ⟨q₀, h₀, hR, Or.inl rfl⟩
  | swap i D _ hD hC ih =>
    obtain ⟨q, h1, h2, h3⟩ := ih
    refine ⟨refl i q, h1.refl i, h1.swap h2 hD hC, ?_⟩
    rcases h3 with rfl | ⟨X, l, σ, h3⟩
    · exact Or.inr ⟨_, _, _, TQ.root i⟩
    · by_cases hi : i = l
      · subst hi
        exact h3.back
      · obtain ⟨m, rfl⟩ := exists_idx h3.st.1 h3.st.2.1 hi
        exact Or.inr ⟨_, _, _, h3.child m⟩

private theorem rep_sign {v : VV} {D : PlaneCircle} (h : v = cvec D ∨ v = -cvec D) (hv : 0 < v.1) :
    cvec D = v := by
  rcases h with h | h
  · exact h.symm
  · have := cvec_pos D
    rw [h, Prod.fst_neg] at hv
    linarith

private theorem packing_sub {C₀ : Fin 4 → PlaneCircle} {q₀ : Fin 4 → VV} (h₀ : GG q₀) (hR : Rep C₀
    q₀)
    (hd : ∀ l w, 0 < (dd (act w (Xo q₀ l))).1) {D : PlaneCircle} (hD : D ∈ apollonianPacking C₀) :
    (∃ j, D = C₀ j) ∨ ∃ l w, cvec D = dd (act w (Xo q₀ l)) := by
  obtain ⟨C, hC, i, rfl⟩ := hD
  obtain ⟨q, h1, h2, h3⟩ := reach_fwd h₀ hR hC
  have h4 : (∃ j, q i = q₀ j) ∨ ∃ l₀ w, q i = dd (act w (Xo q₀ l₀)) := by
    rcases h3 with rfl | ⟨X, l, σ, h3⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact h3.inA i
  rcases h4 with ⟨j, h4⟩ | ⟨l, w, h4⟩
  · left
    refine ⟨j, cvec_inj ?_⟩
    have p1 := cvec_pos (C i)
    have p2 := cvec_pos (C₀ j)
    rcases h2 i with h5 | h5 <;> rcases hR j with h6 | h6 <;> rw [h5, h6] at h4
    · exact h4
    · rw [h4, Prod.fst_neg] at p1
      linarith
    · rw [← h4, Prod.fst_neg] at p2
      linarith
    · exact neg_injective h4
  · right
    refine ⟨l, w, ?_⟩
    rw [← h4]
    exact rep_sign (h2 i) (by rw [h4]; exact hd l w)

private theorem node_step {C₀ C : Fin 4 → PlaneCircle} {p : Fin 4 → VV} (hC : IsReachable C₀ C)
    (hR : Rep C p) (hp : GG p) {i : Fin 4} {Y : XS} {τ : Fin 3 → Fin 4} (hS : St Y i τ (refl i p))
    (h1 : ∀ a, 0 < (Y.1 a).1) (h2 : ∀ a b, a ≠ b → 0 < ((ch b Y).1 a).1) (h3 : 0 < (dd Y).1) :
    ∃ C', IsReachable C₀ C' ∧ Rep C' (refl i p) := by
  have g := hp.refl i
  have e : refl i p i = dd Y := hS.2.2.1
  have e' : refl i p i = (2 : ℝ) • (∑ j, p j) - (3 : ℝ) • p i := by rw [refl, Function.update_self]
  obtain ⟨D, hD⟩ := exists_circle (v := refl i p i) (by rw [g i i, ite_eq_left rfl])
    (by rw [e]; exact h3)
  have hrep : Rep (Function.update C i D) (refl i p) := by
    intro j
    by_cases hj : j = i
    · subst hj
      left
      rw [Function.update_self, hD]
    · rw [Function.update_of_ne hj, refl, Function.update_of_ne hj]
      exact hR j
  refine ⟨_, hC.swap i D ?_ (g.descartes hrep ?_), hrep⟩
  · intro h
    have h4 := hp.new_left i i
    rw [← e', ← hD, h, ite_eq_left rfl] at h4
    rcases hR i with h5 | h5 <;> rw [h5] at h4
    · rw [bb_cvec_self] at h4
      norm_num at h4
    · rw [bb_comm, bb_neg_left, bb_cvec_self] at h4
      norm_num at h4
  · have c1 : ∀ m, (refl i p i).1 + (refl i p (τ m)).1 ≠ 0 := by
      intro m
      rw [e, hS.2.2.2 m]
      have a0 := h2 0 1 (by decide)
      have a1 := h2 1 2 (by decide)
      have a2 := h2 0 2 (by decide)
      simp [ch] at a0 a1 a2
      apply ne_of_gt
      fin_cases m <;> simp [dd, hs] <;> linarith
    intro a b hab
    by_cases ha : a = i
    · subst ha
      obtain ⟨m, rfl⟩ := exists_idx hS.1 hS.2.1 hab.symm
      exact c1 m
    · obtain ⟨m, rfl⟩ := exists_idx hS.1 hS.2.1 ha
      by_cases hb : b = i
      · subst hb
        rw [add_comm]
        exact c1 m
      · obtain ⟨n, rfl⟩ := exists_idx hS.1 hS.2.1 hb
        have hmn : m ≠ n := fun h => hab (h ▸ rfl)
        rw [hS.2.2.2 m, hS.2.2.2 n]
        have a0 := h1 0
        have a1 := h1 1
        have a2 := h1 2
        apply ne_of_gt
        fin_cases m <;> fin_cases n <;> simp at hmn <;> simp [hs] <;> linarith

private theorem TQ.reach {C₀ : Fin 4 → PlaneCircle} {q₀ q : Fin 4 → VV} (h₀ : GG q₀) (hR : Rep C₀
    q₀)
    (hp : ∀ l w i, 0 < ((act w (Xo q₀ l)).1 i).1) (hd : ∀ l w, 0 < (dd (act w (Xo q₀ l))).1)
    {X : XS} {l : Fin 4} {σ : Fin 3 → Fin 4} (h : TQ q₀ X l σ q) :
    ∃ C, IsReachable C₀ C ∧ Rep C q := by
  have pos : ∀ {X l σ q}, TQ q₀ X l σ q → (∀ a, 0 < (X.1 a).1) ∧
      (∀ a b, a ≠ b → 0 < ((ch b X).1 a).1) ∧ 0 < (dd X).1 := by
    intro X l σ q h
    obtain ⟨l₀, w, rfl⟩ := h.word
    refine ⟨hp l₀ w, fun a b _ => ?_, hd l₀ w⟩
    have := hp l₀ (w ++ [b]) a
    rwa [act_append] at this
  induction h with
  | root l =>
    obtain ⟨a, b, c⟩ := pos (TQ.root (q₀ := q₀) l)
    exact node_step IsReachable.base hR h₀ (TQ.root l).st a b c
  | child m h ih =>
    obtain ⟨C, h1, h2⟩ := ih
    obtain ⟨a, b, c⟩ := pos (h.child m)
    exact node_step h1 h2 (h.gg h₀) (h.child m).st a b c

private theorem sub_packing {C₀ : Fin 4 → PlaneCircle} {q₀ : Fin 4 → VV} (h₀ : GG q₀) (hR : Rep C₀
    q₀)
    (hp : ∀ l w i, 0 < ((act w (Xo q₀ l)).1 i).1) (hd : ∀ l w, 0 < (dd (act w (Xo q₀ l))).1)
    (l : Fin 4) (w : List (Fin 3)) :
    ∃ D ∈ apollonianPacking C₀, cvec D = dd (act w (Xo q₀ l)) := by
  obtain ⟨i, σ, q, h⟩ := TQ_all q₀ l w
  obtain ⟨C, h1, h2⟩ := h.reach h₀ hR hp hd
  refine ⟨C i, ⟨C, h1, i, rfl⟩, ?_⟩
  rw [← h.st.2.2.1]
  exact rep_sign (h2 i) (by rw [h.st.2.2.1]; exact hd l w)

private def Cs (v : VV) : Set ℂ := {z | bb (pvec z) v = 0}

private noncomputable def Rs (X : XS) : Set ℂ := closure (⋃ w, Cs (dd (act w X)))

private theorem continuous_bb (v : VV) : Continuous fun z => bb (pvec z) v := by
  simp only [bb, pvec, Complex.normSq_apply]
  fun_prop

private theorem isClosed_Cs (v : VV) : IsClosed (Cs v) :=
  isClosed_eq (continuous_bb v) continuous_const

private theorem dimH_Cs_le {v : VV} (hv : bb v v = 1) (h0 : 0 < v.1) : dimH (Cs v) ≤ 1 := by
  obtain ⟨D, rfl⟩ := exists_circle hv h0
  have : Cs (cvec D) = Metric.sphere D.center D.radius := by
    ext z
    rw [Cs, Set.mem_ofPred_eq, ← mem_iff_bb]
  rw [this]
  exact dimH_sphere_le _ _

private theorem ga_dd {X : XS} (h : GA X) : bb (dd X) (dd X) = 1 := by
  have o' : ∀ i, bb (X.1 i) X.2 = 0 := fun i => by rw [bb_comm, h.orth]
  simp only [dd, bb_add_left, bb_add_right, bb_smul_left, bb_smul_right, h.null, h.unit, h.orth, o',
    h.off 0 1 (by decide), h.off 0 2 (by decide), h.off 1 0 (by decide), h.off 1 2 (by decide),
    h.off 2 0 (by decide), h.off 2 1 (by decide)]
  norm_num

private theorem Rs_sub (X : XS) : Rs X ⊆ Cs (dd X) ∪ ⋃ i, Rs (ch i X) := by
  refine closure_minimal (Set.iUnion_subset fun w => ?_)
    ((isClosed_Cs _).union (isClosed_iUnion_of_finite fun i => isClosed_closure))
  cases w with
  | nil => exact Set.subset_union_left
  | cons i w =>
    refine fun z hz => Or.inr (Set.mem_iUnion.2 ⟨i, subset_closure (Set.mem_iUnion.2 ⟨w, hz⟩)⟩)

private theorem Cs_sub_DD {X : XS} (h : GV X) : Cs (dd X) ⊆ DD X := by
  intro z hz
  have h0 := h.null_le 0 z
  have h1 := h.null_le 1 z
  have h2 := h.null_le 2 z
  have h3 : bb (pvec z) (dd X) = 0 := hz
  simp only [dd, bb_add_right, bb_smul_right] at h3
  change 0 ≤ bb (pvec z) X.2
  linarith

private theorem Rs_level (n : ℕ) {X : XS} (h : GV X) : Rs X ⊆ (⋃ w, Cs (dd (act w X))) ∪
    {z | ∃ w : List (Fin 3), w.length = n ∧ z ∈ DD (act w X)} := by
  induction n generalizing X with
  | zero =>
    have h1 : Rs X ⊆ DD X := by
      refine closure_minimal (Set.iUnion_subset fun w => ?_) (by
        rw [h.DD_eq]
        exact Metric.isClosed_closedBall)
      exact (Cs_sub_DD (h.act w)).trans (h.DD_act w)
    exact fun z hz => Or.inr ⟨[], rfl, h1 hz⟩
  | succ n ih =>
    refine (Rs_sub X).trans (Set.union_subset ?_ (Set.iUnion_subset fun i => ?_))
    · exact fun z hz => Or.inl (Set.mem_iUnion.2 ⟨[], hz⟩)
    · refine (ih (h.ch i)).trans (Set.union_subset ?_ ?_)
      · exact Set.iUnion_subset fun w z hz => Or.inl (Set.mem_iUnion.2 ⟨i :: w, hz⟩)
      · rintro z ⟨w, hw, hz⟩
        exact Or.inr ⟨i :: w, by simp [hw], hz⟩

private theorem one_le_al : (1 : ℝ≥0∞) ≤ ENNReal.ofReal al := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [al_ge])

private theorem dimH_Rs_gv {X : XS} (h : GV X) : dimH (Rs X) ≤ ENNReal.ofReal al := by
  have h1 : Rs X ⊆ (⋃ w, Cs (dd (act w X))) ∪
      {z | ∀ n : ℕ, ∃ w : List (Fin 3), w.length = n ∧ z ∈ DD (act w X)} := by
    intro z hz
    by_cases h2 : z ∈ ⋃ w, Cs (dd (act w X))
    · exact Or.inl h2
    · exact Or.inr fun n => (Rs_level n h hz).resolve_left h2
  refine (dimH_mono h1).trans ?_
  rw [dimH_union, dimH_iUnion]
  refine max_le (iSup_le fun w => ?_) ?_
  · refine (dimH_Cs_le (ga_dd (h.ga.actt w)) ?_).trans one_le_al
    rw [pj_dd]
    exact (h.act w).kk.1.dd_pos
  · refine ge_of_tendsto (f := fun s : ℝ => ENNReal.ofReal s) (x := 𝓝[>] al) ?_ ?_
    · exact (ENNReal.continuous_ofReal.tendsto al).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact dim_up h hs

private def Good (X : XS) : Prop :=
  (∀ w i, 0 < ((act w X).1 i).1) ∧ (∀ w, 0 < (dd (act w X)).1) ∧
  (∀ t : ℝ, 0 < t → TT ii (t • pj X) ≠ ∞) ∧
  (∃ κ : ℝ, 0 < κ ∧ Tendsto (fun t : ℝ => t ^ al * nn (t • pj X)) (𝓝[>] 0) (𝓝 κ)) ∧
  dimH (Rs X) ≤ ENNReal.ofReal al

private theorem good_gv {X : XS} (h : GV X) : Good X := by
  obtain ⟨F, κ, h1, h2, h3⟩ := count_asymp
  refine ⟨fun w i => (h.act w).pos i, fun w => ?_, fun t ht => TT_ii_fin (h.kk.1.smul ht),
    ⟨κ * F (pj X), mul_pos h1 (h2 _ h.kk), h3 _ h.kk⟩, dimH_Rs_gv h⟩
  rw [pj_dd]
  exact (h.act w).kk.1.dd_pos

private theorem good_step {X : XS} (h : GA X) (hp : ∀ i, 0 < (X.1 i).1) (hd : 0 < (dd X).1)
    (hi : ∀ i, Good (ch i X)) : Good X := by
  have ha : 0 < al := by linarith [al_ge]
  have e1 : ∀ t : ℝ, TT ii (t • pj X) = ii (t • pj X) + ∑ i, TT ii (t • pj (ch i X)) := by
    intro t
    rw [TT_rec]
    simp only [ch_smul, pj_ch]
  have e2 : ∀ x, ii x ≤ 1 := fun x => by
    unfold ii
    split_ifs <;> simp
  have e3 : ∀ x, ii x ≠ ∞ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (e2 x)
  have e4 : ∀ t : ℝ, 0 < t → ∑ i, TT ii (t • pj (ch i X)) ≠ ∞ := fun t ht =>
    ENNReal.sum_ne_top.2 fun i _ => (hi i).2.2.1 t ht
  refine ⟨fun w => ?_, fun w => ?_, fun t ht => ?_, ?_, ?_⟩
  · cases w with
    | nil => exact hp
    | cons i w => exact (hi i).1 w
  · cases w with
    | nil => exact hd
    | cons i w => exact (hi i).2.1 w
  · rw [e1]
    exact ENNReal.add_ne_top.2 ⟨e3 _, e4 t ht⟩
  · choose κ hκ hκt using fun i => (hi i).2.2.2.1
    refine ⟨∑ i, κ i, Finset.sum_pos (fun i _ => hκ i) Finset.univ_nonempty, ?_⟩
    have h1 : Tendsto (fun t : ℝ => t ^ al * (ii (t • pj X)).toReal) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => t ^ al) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 al (Or.inr ha.le)).tendsto
        rw [Real.zero_rpow ha.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) ENNReal.toReal_nonneg
      · filter_upwards [self_mem_nhdsWithin] with t ht
        refine mul_le_of_le_one_right (Real.rpow_nonneg (le_of_lt ht) _) ?_
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using e2 _)
    have h3 := h1.add (tendsto_finsetSum Finset.univ fun i _ => hκt i)
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [nn, e1, ENNReal.toReal_add (e3 _) (e4 t ht),
      ENNReal.toReal_sum fun i _ => (hi i).2.2.1 t ht, mul_add, Finset.mul_sum]
    rfl
  · refine (dimH_mono (Rs_sub X)).trans ?_
    rw [dimH_union, dimH_iUnion]
    exact max_le ((dimH_Cs_le (ga_dd h) hd).trans one_le_al) (iSup_le fun i => (hi i).2.2.2.2)

private theorem xo_quad {q : Fin 4 → VV} (h : GG q) (l : Fin 4) :
    ∃ a b d L : ℝ, a = (q (l.succAbove 0)).1 ∧ b = (q (l.succAbove 1)).1 ∧ d = (q (l.succAbove
        2)).1 ∧
      L = (q l).1 ∧ pj (Xo q l) = (![b + d, a + d, a + b], (a + b + d - L) / 2) ∧
      (a + b + d - L) ^ 2 = 4 * (a * b + b * d + d * a) := by
  have e := sum_four (Fin.succAbove_right_injective (p := l)) (Fin.succAbove_ne l) q
  rw [Fin.sum_univ_three] at e
  have e1 := congrArg Prod.fst e
  simp only [Prod.fst_add] at e1
  have hq := h.desc
  rw [Fin.sum_univ_succAbove _ l, Fin.sum_univ_succAbove _ l, Fin.sum_univ_three,
      Fin.sum_univ_three] at hq
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, Prod.ext (funext fun i => ?_) ?_, ?_⟩
  · fin_cases i <;> simp only [pj, Xo, Xr, Prod.fst_sub, e1] <;> simp <;> ring
  · simp only [pj, Xo, Xr, Prod.fst_sub, Prod.smul_fst, e1, smul_eq_mul]
    ring
  · linear_combination -hq

private theorem good_root {q : Fin 4 → VV} (h : GG q) {e : Fin 4} (he : (q e).1 < 0)
    (hpos : ∀ i ≠ e, 0 < (q i).1) (hpair : ∀ i ≠ e, 0 < (q e).1 + (q i).1) (l : Fin 4) :
    Good (Xo q l) ∧ (l = e → GV (Xo q l)) := by
  have hga : GA (Xo q l) := h.xr Fin.succAbove_right_injective (Fin.succAbove_ne l)
  obtain ⟨a, b, d, L, ha, hb, hd, hL, hx, hq⟩ := xo_quad h l
  have hgv : l = e → GV (Xo q l) := by
    intro hl
    subst hl
    have ha0 := hpos _ (Fin.succAbove_ne l 0)
    have hb0 := hpos _ (Fin.succAbove_ne l 1)
    have hd0 := hpos _ (Fin.succAbove_ne l 2)
    rw [← ha] at ha0
    rw [← hb] at hb0
    rw [← hd] at hd0
    rw [← hL] at he
    refine hga.gv ?_
    rw [hx]
    refine ⟨⟨fun i => ?_, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp only
      linarith
    · fin_cases i <;> simp <;> linarith
    · simp
      linear_combination hq
    · fin_cases i <;> simp <;> linarith
  refine ⟨?_, hgv⟩
  by_cases hl : l = e
  · exact good_gv (hgv hl)
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hl)
  have hne : ∀ m, m ≠ j → l.succAbove m ≠ e := fun m hm h1 =>
    hm (Fin.succAbove_right_injective (p := l) (h1.trans hj.symm))
  have q1 : 4 * (pj (Xo q l)).2 ^ 2 + (pj (Xo q l)).1 0 ^ 2 + (pj (Xo q l)).1 1 ^ 2
      + (pj (Xo q l)).1 2 ^ 2 = 2 * ((pj (Xo q l)).1 0 * (pj (Xo q l)).1 1
        + (pj (Xo q l)).1 1 * (pj (Xo q l)).1 2 + (pj (Xo q l)).1 2 * (pj (Xo q l)).1 0) := by
    rw [hx]
    simp
    linear_combination hq
  have q2 : 2 * (pj (Xo q l)).1 j = (pj (Xo q l)).1 0 + (pj (Xo q l)).1 1 + (pj (Xo q l)).1 2
      + 2 * -(q e).1 := by
    rw [hx, ← hj]
    fin_cases j <;> simp [ha, hb, hd] <;> ring
  have q3 : ∀ i, 0 < (pj (Xo q l)).1 i := by
    rw [hx]
    have p0 := fun h0 => hpos _ (hne 0 h0)
    have p1 := fun h0 => hpos _ (hne 1 h0)
    have p2 := fun h0 => hpos _ (hne 2 h0)
    have r0 := fun h0 => hpair _ (hne 0 h0)
    have r1 := fun h0 => hpair _ (hne 1 h0)
    have r2 := fun h0 => hpair _ (hne 2 h0)
    rw [← ha] at p0 r0
    rw [← hb] at p1 r1
    rw [← hd] at p2 r2
    rw [← hj] at r0 r1 r2
    intro i
    fin_cases j
    · have s1 := p1 (by decide)
      have s2 := p2 (by decide)
      have s3 := r1 (by decide)
      have s4 := r2 (by decide)
      simp only [Fin.zero_eta, ← ha] at s3 s4
      fin_cases i <;> simp <;> linarith
    · have s1 := p0 (by decide)
      have s2 := p2 (by decide)
      have s3 := r0 (by decide)
      have s4 := r2 (by decide)
      simp only [Fin.mk_one, ← hb] at s3 s4
      fin_cases i <;> simp <;> linarith
    · have s1 := p0 (by decide)
      have s2 := p1 (by decide)
      have s3 := r0 (by decide)
      have s4 := r1 (by decide)
      simp only [Fin.reduceFinMk, ← hd] at s3 s4
      fin_cases i <;> simp <;> linarith
  exact reduce' (P := Good) (fun _ => good_gv) (fun _ => good_step) (c := -(q e).1) (by linarith)
    (j := j) hga q3 q1 q2

private theorem nn_count {X : XS} {T : ℝ} (hT : 0 < T) (h : TT ii (T⁻¹ • pj X) ≠ ∞) :
    {w | (dd (act w X)).1 ≤ T}.Finite ∧
      nn (T⁻¹ • pj X) = ({w | (dd (act w X)).1 ≤ T}.ncard : ℝ) := by
  have e : ∀ w, ii (act w (T⁻¹ • pj X)) = if (dd (act w X)).1 ≤ T then 1 else 0 := by
    intro w
    rw [ii, act_smul, dd_smul_real, ← pj_act, ← pj_dd]
    have : T⁻¹ * (dd (act w X)).1 ≤ 1 ↔ (dd (act w X)).1 ≤ T := by
      rw [inv_mul_le_iff₀ hT, mul_one]
    simp only [this]
  have h1 : ∑' w, (if (dd (act w X)).1 ≤ T then (1 : ℝ≥0∞) else 0) ≠ ∞ := by
    rw [TT] at h
    simpa only [e] using h
  have hf : {w | (dd (act w X)).1 ≤ T}.Finite := by
    refine (ENNReal.finite_const_le_of_tsum_ne_top h1 one_ne_zero).subset fun w hw => ?_
    rw [Set.mem_ofPred_eq] at hw ⊢
    rw [ite_eq_left hw]
  refine ⟨hf, ?_⟩
  rw [nn, TT]
  simp only [e]
  have h3 : ∀ w ∉ hf.toFinset, (if (dd (act w X)).1 ≤ T then (1 : ℝ≥0∞) else 0) = 0 :=
    fun w hw => ite_eq_right fun h2 => hw (hf.mem_toFinset.2 h2)
  have h4 : ∑ w ∈ hf.toFinset, (if (dd (act w X)).1 ≤ T then (1 : ℝ≥0∞) else 0)
      = ∑ _w ∈ hf.toFinset, 1 := Finset.sum_congr rfl fun w hw => ite_eq_left (hf.mem_toFinset.1 hw)
  rw [tsum_eq_sum h3, h4, Set.ncard_eq_toFinset_card _ hf]
  simp

private theorem count_bounds {C₀ : Fin 4 → PlaneCircle} {q₀ : Fin 4 → VV} (h₀ : GG q₀)
    (hR : Rep C₀ q₀) (hG : ∀ l, Good (Xo q₀ l)) {T : ℝ} (hT : 0 < T) :
    ∑ l, nn (T⁻¹ • pj (Xo q₀ l)) ≤ circleCount C₀ T ∧
      (circleCount C₀ T : ℝ) ≤ ∑ l, nn (T⁻¹ • pj (Xo q₀ l)) + 4 := by
  have hc := fun l => nn_count hT ((hG l).2.2.1 T⁻¹ (by positivity))
  have hga : ∀ l, GA (Xo q₀ l) := fun l => h₀.xr Fin.succAbove_right_injective (Fin.succAbove_ne l)
  obtain ⟨A, hA⟩ : ∃ A : Fin 4 → Set (List (Fin 3)), A = fun l => {w | (dd (act w (Xo q₀ l))).1 ≤
      T} :=
    ⟨_, rfl⟩
  have hAf : ∀ l, (A l).Finite := fun l => by rw [hA]; exact (hc l).1
  have hAn : ∀ l, nn (T⁻¹ • pj (Xo q₀ l)) = ((A l).ncard : ℝ) := fun l => by rw [hA]; exact (hc l).2
  obtain ⟨U, hU⟩ : ∃ U : Finset VV, U = Finset.univ.biUnion fun l =>
    (hAf l).toFinset.image fun w => dd (act w (Xo q₀ l)) := ⟨_, rfl⟩
  have hUc : (U.card : ℝ) = ∑ l, nn (T⁻¹ • pj (Xo q₀ l)) := by
    rw [hU, Finset.card_biUnion]
    · push_cast
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hAn, Finset.card_image_of_injective _ fun v w hvw => (hga l).inj hvw,
        Set.ncard_eq_toFinset_card _ (hAf l)]
    · intro l _ m _ hlm
      refine Finset.disjoint_left.2 ?_
      intro v h1 h2
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨w', -, h3⟩ := Finset.mem_image.1 h2
      have h4 := (hga l).two_le w
      have h5 := h₀.xr_sep (σ := l.succAbove) (τ := m.succAbove) hlm w'
      rw [h3] at h5
      linarith
  obtain ⟨S, hS⟩ : ∃ S, S = {D | D ∈ apollonianPacking C₀ ∧ D.curvature ≤ T} := ⟨_, rfl⟩
  have hinj : Function.Injective cvec := fun _ _ => cvec_inj
  have hN : circleCount C₀ T = (cvec '' S).ncard := by
    rw [Set.ncard_image_of_injective _ hinj, hS]
    rfl
  have h1 : (U : Set VV) ⊆ cvec '' S := by
    intro v hv
    rw [hU] at hv
    obtain ⟨l, -, h2⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hv)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h2
    have hw := (hAf l).mem_toFinset.1 hw
    rw [hA] at hw
    obtain ⟨D, hD, hDv⟩ := sub_packing h₀ hR (fun l => (hG l).1) (fun l => (hG l).2.1) l w
    refine ⟨D, ?_, hDv⟩
    rw [hS]
    refine ⟨hD, ?_⟩
    change (cvec D).1 ≤ T
    rw [hDv]
    exact hw
  have h2 : cvec '' S ⊆ (U ∪ Finset.univ.image fun j => cvec (C₀ j) : Finset VV) := by
    rintro _ ⟨D, hD, rfl⟩
    rw [hS] at hD
    rw [Finset.mem_coe, Finset.mem_union]
    rcases packing_sub h₀ hR (fun l => (hG l).2.1) hD.1 with ⟨j, rfl⟩ | ⟨l, w, h3⟩
    · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · left
      have h4 : (cvec D).1 ≤ T := hD.2
      rw [h3] at h4 ⊢
      rw [hU]
      refine Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ ?_⟩
      rw [Set.Finite.mem_toFinset, hA]
      exact h4
  rw [hN, ← hUc]
  constructor
  · rw [← Set.ncard_coe_finset U]
    exact_mod_cast Set.ncard_le_ncard h1 ((Finset.finite_toSet _).subset h2)
  · have h3 := Set.ncard_le_ncard h2 (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h3
    have h4 := Finset.card_union_le U (Finset.univ.image fun j => cvec (C₀ j))
    have h5 : (Finset.univ.image fun j => cvec (C₀ j)).card ≤ 4 :=
      Finset.card_image_le.trans (by simp)
    exact_mod_cast h3.trans (h4.trans (Nat.add_le_add_left h5 _))

private theorem count_tendsto {C₀ : Fin 4 → PlaneCircle} {q₀ : Fin 4 → VV} (h₀ : GG q₀)
    (hR : Rep C₀ q₀) (hG : ∀ l, Good (Xo q₀ l)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun T : ℝ => (circleCount C₀ T : ℝ) / T ^ al) atTop (𝓝 c) := by
  have ha : 0 < al := by linarith [al_ge]
  choose κ hκ hκt using fun l => (hG l).2.2.2.1
  refine ⟨∑ l, κ l, Finset.sum_pos (fun l _ => hκ l) Finset.univ_nonempty, ?_⟩
  have h1 : Tendsto (fun T : ℝ => ∑ l, T⁻¹ ^ al * nn (T⁻¹ • pj (Xo q₀ l))) atTop (𝓝 (∑ l, κ l)) :=
    tendsto_finsetSum _ fun l _ => (hκt l).comp tendsto_inv_atTop_nhdsGT_zero
  have h2 : Tendsto (fun T : ℝ => 4 / T ^ al) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ha)
  have h3 := h1.add h2
  rw [add_zero] at h3
  have e : ∀ T : ℝ, 0 < T → ∑ l, T⁻¹ ^ al * nn (T⁻¹ • pj (Xo q₀ l))
      = (∑ l, nn (T⁻¹ • pj (Xo q₀ l))) / T ^ al := by
    intro T hT
    rw [← Finset.mul_sum, Real.inv_rpow hT.le, div_eq_inv_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h3 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with T hT
    rw [e T hT]
    have := (count_bounds h₀ hR hG hT).1
    gcongr
  · filter_upwards [eventually_gt_atTop 0] with T hT
    rw [e T hT, ← add_div]
    have := (count_bounds h₀ hR hG hT).2
    gcongr

private theorem circle_eq_Cs (D : PlaneCircle) : (D.toSphere : Set ℂ) = Cs (cvec D) :=
  Set.ext fun z => mem_iff_bb D z

private theorem residual_le {C₀ : Fin 4 → PlaneCircle} {q₀ : Fin 4 → VV} (h₀ : GG q₀)
    (hR : Rep C₀ q₀) (hG : ∀ l, Good (Xo q₀ l)) : dimH (residualSet C₀) ≤ ENNReal.ofReal al := by
  have h1 : residualSet C₀ ⊆ (⋃ j, Cs (cvec (C₀ j))) ∪ ⋃ l, Rs (Xo q₀ l) := by
    refine closure_minimal (Set.iUnion₂_subset fun D hD => ?_)
      ((isClosed_iUnion_of_finite fun j => isClosed_Cs _).union
        (isClosed_iUnion_of_finite fun l => isClosed_closure))
    rw [circle_eq_Cs]
    rcases packing_sub h₀ hR (fun l => (hG l).2.1) hD with ⟨j, rfl⟩ | ⟨l, w, h3⟩
    · exact fun z hz => Or.inl (Set.mem_iUnion.2 ⟨j, hz⟩)
    · rw [h3]
      exact fun z hz => Or.inr (Set.mem_iUnion.2 ⟨l, subset_closure (Set.mem_iUnion.2 ⟨w, hz⟩)⟩)
  refine (dimH_mono h1).trans ?_
  rw [dimH_union, dimH_iUnion, dimH_iUnion]
  exact max_le (iSup_le fun j => (dimH_Cs_le (bb_cvec_self _) (cvec_pos _)).trans one_le_al)
    (iSup_le fun l => (hG l).2.2.2.2)

private theorem snd_ge {X : XS} (h : GV X) {m : ℝ} (hm : ∀ i, m ≤ (X.1 i).1) (w : List (Fin 3)) :
    w.length * m ≤ (act w X).2.1 := by
  have key : ∀ (w : List (Fin 3)) (X : XS), GV X → (∀ i, m ≤ (X.1 i).1) →
      X.2.1 + w.length * m ≤ (act w X).2.1 := by
    intro w
    induction w with
    | nil => intro X _ _; simp [act]
    | cons i w ih =>
      intro X h hm
      have h1 := ih (ch i X) (h.ch i) fun j => by
        by_cases hj : j = i
        · simpa [ch, hj] using hm i
        · have := hm j
          have := h.pos i
          have := h.pos2
          simp [ch, hj]
          linarith
      have h2 : (ch i X).2.1 = X.2.1 + (X.1 i).1 := rfl
      have h3 := hm i
      rw [h2] at h1
      rw [act, List.length_cons]
      push_cast
      linarith
  linarith [key w X h hm, h.pos2]

private theorem LL_sub {C₀ : Fin 4 → PlaneCircle} {q₀ : Fin 4 → VV} (h₀ : GG q₀)
    (hR : Rep C₀ q₀) (hG : ∀ l, Good (Xo q₀ l)) {l : Fin 4} (hV : GV (Xo q₀ l)) :
    LL (Xo q₀ l) ⊆ residualSet C₀ := by
  intro z hz
  obtain ⟨m, hm⟩ : ∃ m, m = min ((Xo q₀ l).1 0).1 (min ((Xo q₀ l).1 1).1 ((Xo q₀ l).1 2).1) :=
      ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min (hV.pos 0) (lt_min (hV.pos 1) (hV.pos 2))
  have hmi : ∀ i, m ≤ ((Xo q₀ l).1 i).1 := by
    intro i
    have h2 := le_min_iff.1 (le_of_eq hm)
    have h3 := le_min_iff.1 h2.2
    fin_cases i
    · exact h2.1
    · exact h3.1
    · exact h3.2
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (ε * m))
  rw [div_lt_iff₀ (by positivity)] at hn
  obtain ⟨w, hw, hzw⟩ := hz n
  have hY := hV.act w
  have hsg := snd_ge hV hmi w
  obtain ⟨i, σ, q, h⟩ := TQ_all q₀ l w
  obtain ⟨C, h1, h2⟩ := h.reach h₀ hR (fun l => (hG l).1) (fun l => (hG l).2.1)
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = (((act w (Xo q₀ l)).1 0).1⁻¹ : ℝ) • ((act w (Xo q₀ l)).1 0).2.1 :=
      ⟨_, rfl⟩
  have h3 : bb (pvec p) ((act w (Xo q₀ l)).1 0) = 0 := (bb_pvec_null (hY.null 0) (hY.pos 0).ne'
      p).2 hp
  have h4 := null_eq (hY.null 0) h3
  have h5 : ∀ v, bb ((act w (Xo q₀ l)).1 0) v = 0 → bb (pvec p) v = 0 := by
    intro v hv
    rw [h4, bb_smul_left] at hv
    exact (mul_eq_zero.1 hv).resolve_left (hY.pos 0).ne'
  have h6 : p ∈ DD (act w (Xo q₀ l)) := by
    change 0 ≤ bb (pvec p) (act w (Xo q₀ l)).2
    rw [h5 _ (by rw [bb_comm, hY.orth])]
  have h7 : p ∈ ((C (σ 1)).toSphere : Set ℂ) := by
    rw [h2.mem, h.st.2.2.2 1]
    apply h5
    rw [bb_sub_right]
    simp only [hs, bb_smul_right, bb_add_right, hY.null, hY.off 0 1 (by decide), hY.off 0 2 (by
        decide)]
    norm_num
  refine ⟨p, Set.mem_iUnion₂.2 ⟨C (σ 1), ⟨C, h1, _, rfl⟩, h7⟩, ?_⟩
  rw [hY.DD_eq, Metric.mem_closedBall] at hzw h6
  have h8 := dist_triangle_right z p (cc (act w (Xo q₀ l)))
  have h9 := hY.pos2
  have h10 : (n : ℝ) * m ≤ (act w (Xo q₀ l)).2.1 := le_trans (by gcongr) hsg
  have h11 : 2 * (act w (Xo q₀ l)).2.1⁻¹ < ε := by
    rw [← div_eq_mul_inv, div_lt_iff₀ h9]
    nlinarith
  linarith

private theorem residual_dim {C₀ : Fin 4 → PlaneCircle} {q₀ : Fin 4 → VV} (h₀ : GG q₀)
    (hR : Rep C₀ q₀) (hG : ∀ l, Good (Xo q₀ l)) {l : Fin 4} (hV : GV (Xo q₀ l)) :
    (dimH (residualSet C₀)).toReal = al := by
  have ha : 0 < al := by linarith [al_ge]
  have h1 : dimH (residualSet C₀) = ENNReal.ofReal al := by
    refine le_antisymm (residual_le h₀ hR hG) ?_
    refine le_of_tendsto (f := fun s : ℝ => ENNReal.ofReal s) (x := 𝓝[<] al)
      ((ENNReal.continuous_ofReal.tendsto al).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT ha] with s hs
    exact (dim_low hV hs.1 hs.2).trans (dimH_mono (LL_sub h₀ hR hG hV))
  rw [h1, ENNReal.toReal_ofReal ha.le]

/-- **Kontorovich–Oh circle-counting theorem.** Let `P` be a bounded Apollonian circle packing,
presented by a Descartes configuration `C₀` containing its bounding circle `C₀ e` (the other three
circles are internally tangent to it), and let `α` be the Hausdorff dimension of the residual set
of `P`. Then there is `c > 0` with `N_P(T) ∼ c · T^α` as `T → ∞`, that is,
`N_P(T) / T^α → c` (A. Kontorovich and H. Oh, *Apollonian circle packings and closed horospheres
on hyperbolic 3-manifolds*, J. Amer. Math. Soc. 24 (2011), arXiv:0811.2236v5, Theorem 1.1, bounded
case; restated as H. Oh, arXiv:1312.1383v2, Theorem 1.5). Every bounded packing has such a
presentation, for instance by its root quadruple, whose negative entry is the bounding circle
(Kontorovich and Oh, Definition 2.2); numerically
`α ≈ 1.30568` (McMullen). -/
public theorem kontorovich_oh_circle_count (C₀ : Fin 4 → PlaneCircle)
    (hC₀ : IsDescartesConfiguration C₀) (e : Fin 4)
    (he : ∀ j, j ≠ e → dist (C₀ e).center (C₀ j).center = (C₀ e).radius - (C₀ j).radius) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun T : ℝ => (circleCount C₀ T : ℝ) / T ^ (dimH (residualSet C₀)).toReal)
        atTop (𝓝 c) := by
  obtain ⟨q, hq, hR, hqe, hqi⟩ := GG_init hC₀ e he
  have h1 : (q e).1 < 0 := by
    rw [hqe, Prod.fst_neg]
    linarith [cvec_pos (C₀ e)]
  have h2 : ∀ i ≠ e, 0 < (q i).1 := fun i hi => by
    rw [hqi i hi]
    exact cvec_pos _
  have h3 : ∀ i ≠ e, 0 < (q e).1 + (q i).1 := by
    intro i hi
    have h4 := he i hi
    have h5 : (C₀ i).radius < (C₀ e).radius := by
      refine lt_of_le_of_ne (sub_nonneg.1 (h4 ▸ dist_nonneg)) fun h6 => hi (hC₀.1 ?_)
      rw [h6, sub_self, dist_eq_zero] at h4
      exact circle_ext h4.symm h6
    rw [hqe, hqi i hi, Prod.fst_neg]
    have h7 : (C₀ e).radius⁻¹ < (C₀ i).radius⁻¹ := inv_strictAnti₀ (C₀ i).radius_pos h5
    change 0 < -(C₀ e).radius⁻¹ + (C₀ i).radius⁻¹
    linarith
  have hG := fun l => (good_root hq h1 h2 h3 l).1
  rw [residual_dim hq hR hG ((good_root hq h1 h2 h3 e).2 rfl)]
  exact count_tendsto hq hR hG

end MathlibExt.Geometry.ApollonianCirclePackingWanted
