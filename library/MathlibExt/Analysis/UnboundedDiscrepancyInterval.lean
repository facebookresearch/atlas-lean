/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded discrepancy on some interval (Erdős Problem 255)

Source: T. F. Bloom, Erdős Problems, Problem #255, https://www.erdosproblems.com/255 (status PROVED
(LEAN)). UnsolvedMath record UM-30006795 (`EP-255`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The sequence is `z 0, z 1, …` (indices shifted by one, which changes `D_N` by at most one).
Intervals are closed, `[a, b]` with `0 ≤ a < b ≤ 1`; Schmidt's theorem gives intervals `[0, x]`, so
this choice is covered. Since a real sequence is unbounded exactly when its limsup is `∞` (finitely
many terms are bounded), `limsup_N |D_N| = ∞` is stated as unboundedness.

The proof uses a finite spatial grid. On each dyadic block of times, the mean discrepancies on
its two halves differ by a function with a definite mean square: most short spatial intervals
miss the entire block. The elementary variance identity adds these gains over all time scales.
Baire's theorem turns a hypothetical bound at every endpoint into a bound on a single interval.
-/

@[expose] public section

namespace MathlibExt.Analysis.UnboundedDiscrepancyIntervalErdosProblem255Wanted

open Classical in
/-- The discrepancy `D_N([a, b]) = #{n < N : z n ∈ [a, b]} - N (b - a)` of the first `N` terms
`z 0, …, z (N - 1)` of a sequence (the source's `z₁, …, z_N`). -/
noncomputable def discrepancy (z : ℕ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  (((Finset.range N).filter fun n => z n ∈ Set.Icc a b).card : ℝ) - N * (b - a)

/-- Erdős Problem 255: every sequence `z 0, z 1, …` in `[0, 1]` has an interval `[a, b] ⊆ [0, 1]`
with `a < b` on which the discrepancy `D_N([a, b]) = #{n < N : z n ∈ [a, b]} - N (b - a)` is
unbounded in absolute value as `N` varies, i.e. `limsup_N |D_N([a, b])| = ∞`. -/
def unboundedDiscrepancyInterval : Prop :=
  ∀ z : ℕ → ℝ, (∀ n, z n ∈ Set.Icc (0 : ℝ) 1) →
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ M : ℝ, ∃ N : ℕ, M < |discrepancy z a b N|

open Finset
open Set (Icc Ioc Ioo)

private lemma count_mono (z : ℕ → ℝ) (N : ℕ) {x y : ℝ} (h : x ≤ y) :
    discrepancy z 0 x N + N * x ≤ discrepancy z 0 y N + N * y := by
  classical
  simp only [discrepancy, sub_zero, sub_add_cancel]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn, h₀, hx⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn, h₀, hx.trans h⟩

-- On a stretch of times with no spatial hit, the spatial increment is affine in time.
private lemma gap_slope (z : ℕ → ℝ) {x y : ℝ} (hxy : x ≤ y) (s j : ℕ)
    (h : ∀ i < j, z (s + i) ∉ Ioc x y) :
    discrepancy z 0 y (s + j) - discrepancy z 0 x (s + j) =
      discrepancy z 0 y s - discrepancy z 0 x s - j * (y - x) := by
  classical
  induction j with
  | zero => simp
  | succ j ih =>
    have hj := h j (Nat.lt_succ_self j)
    have he : z (s + j) ∈ Icc 0 y ↔ z (s + j) ∈ Icc 0 x := by
      constructor
      · intro ⟨h₀, hy⟩
        exact ⟨h₀, le_of_not_gt fun hx => hj ⟨hx, hy⟩⟩
      · exact fun ⟨h₀, hx⟩ => ⟨h₀, hx.trans hxy⟩
    have e := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    unfold discrepancy at e ⊢
    have hf (b : ℝ) : s + j ∉ (range (s + j)).filter (fun n => z n ∈ Icc 0 b) :=
      fun hn => (Nat.lt_irrefl _) (mem_range.mp (mem_filter.mp hn).1)
    rw [Nat.add_succ, Finset.range_add_one]
    by_cases hx : z (s + j) ∈ Icc 0 x
    · have hy := he.mpr hx
      simp only [filter_insert, ite_eq_left hx, ite_eq_left hy, card_insert_of_notMem (hf _),
        Nat.cast_succ, sub_zero] at e ⊢
      linarith only [e]
    · have hy := fun h' => hx (he.mp h')
      simp only [filter_insert, ite_eq_right hx, ite_eq_right hy, Nat.cast_succ, sub_zero] at e ⊢
      linarith only [e]

-- The arithmetic mean over `2 ^ k` consecutive times, defined by repeated bisection.
private noncomputable def block (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, s => f s
  | k + 1, s => (block f k s + block f k (s + 2 ^ k)) / 2

private lemma block_mixed (f g : ℕ → ℝ) (k s t : ℕ) (c : ℝ)
    (h : ∀ i < 2 ^ k, f (s + t + i) - g (s + t + i) - (f (s + i) - g (s + i)) = c) :
    block f k (s + t) - block g k (s + t) - (block f k s - block g k s) = c := by
  induction k generalizing s with
  | zero => simpa [block] using h 0 (by simp)
  | succ k ih =>
    rw [pow_succ] at h
    have h₁ := ih s fun i hi => h i (by omega)
    have h₂ := ih (s + 2 ^ k) fun i hi => by
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        h (2 ^ k + i) (by omega)
    simp only [block, show s + t + 2 ^ k = s + 2 ^ k + t by omega]
    linarith

-- A single point spoils at most w of the spatial intervals (y q, y (q + w)].
private lemma spoiled_card {y : ℕ → ℝ} (hy : StrictMono y) (p : ℝ) (Q w : ℕ) :
    ((range (Q - w)).filter fun q => p ∈ Ioc (y q) (y (q + w))).card ≤ w := by
  classical
  let B := (range (Q - w)).filter fun q => p ∈ Ioc (y q) (y (q + w))
  change B.card ≤ w
  by_cases h : B.Nonempty
  · let b := B.min' h
    have hb : b ∈ B := min'_mem _ _
    have hs : B ⊆ Finset.Ico b (b + w) := by
      intro q hq
      have hp := (mem_filter.mp hb).2
      have hq' := (mem_filter.mp hq).2
      exact Finset.mem_Ico.mpr ⟨min'_le _ _ hq, hy.lt_iff_lt.mp (hq'.1.trans_le hp.2)⟩
    simpa using card_le_card hs
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma many_gaps {y : ℕ → ℝ} (hy : StrictMono y) (z : ℕ → ℝ) (s H Q w : ℕ)
    (hH : 0 < H) (hw : 0 < w) (hQ : Q = 8 * H * w) :
    ∃ G : Finset ℕ, G ⊆ range (Q - w) ∧ Q ≤ 2 * G.card ∧
      ∀ q ∈ G, ∀ i < 2 * H, z (s + i) ∉ Ioc (y q) (y (q + w)) := by
  classical
  let B (i : ℕ) := (range (Q - w)).filter fun q => z (s + i) ∈ Ioc (y q) (y (q + w))
  let U := (range (2 * H)).biUnion B
  refine ⟨range (Q - w) \ U, sdiff_subset, ?_, ?_⟩
  · have hb : U.card ≤ 2 * H * w := calc
      U.card ≤ ∑ i ∈ range (2 * H), (B i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range (2 * H), w := sum_le_sum fun i _ => spoiled_card hy _ Q w
      _ = _ := by simp
    have hpart := card_sdiff_add_card_inter (range (Q - w)) U
    have hint : ((range (Q - w)) ∩ U).card ≤ U.card := card_le_card inter_subset_right
    rw [card_range] at hpart
    have hHw : w ≤ H * w := by simpa using Nat.mul_le_mul_right w hH
    rw [show 8 * H * w = 8 * (H * w) by ring] at hQ
    rw [show 2 * H * w = 2 * (H * w) by ring] at hb
    omega
  · intro q hq i hi hp
    exact (mem_sdiff.mp hq).2 (mem_biUnion.mpr
      ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨(mem_sdiff.mp hq).1, hp⟩⟩)

private lemma square_sum (d : ℕ → ℝ) {G : Finset ℕ} {Q w : ℕ} (A : ℝ)
    (hw : w ≤ Q) (hG : G ⊆ range (Q - w)) (hcard : Q ≤ 2 * G.card)
    (hd : ∀ q ∈ G, d (q + w) - d q = -A) :
    (Q : ℝ) * A ^ 2 ≤ 8 * ∑ q ∈ range Q, d q ^ 2 := by
  have hsub (a : ℕ) : (∑ q ∈ G, d (a + q) ^ 2) ≤ ∑ q ∈ range (Q - w), d (a + q) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hG fun i _ _ => sq_nonneg _
  have hzero : (∑ q ∈ G, d q ^ 2) ≤ ∑ q ∈ range Q, d q ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (hG.trans (range_mono (Nat.sub_le ..))) fun i _ _ => sq_nonneg _
  have hs := sum_range_add (fun q => d q ^ 2) w (Q - w)
  rw [Nat.add_sub_of_le hw] at hs
  have hshift := hsub w
  have htotal := sum_le_sum (s := G) (f := fun _ => A ^ 2)
    (g := fun q => 2 * (d (w + q) ^ 2 + d q ^ 2)) fun q hq => by
      have e := hd q hq
      rw [Nat.add_comm q w] at e
      calc A ^ 2 = (d q - d (w + q)) ^ 2 := by rw [show A = d q - d (w + q) by linarith only [e]]
           _ ≤ _ := by nlinarith only [sq_nonneg (d (w + q) + d q)]
  simp only [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib] at htotal
  have hc : (Q : ℝ) ≤ 2 * (G.card : ℝ) := by exact_mod_cast hcard
  have hn := sum_nonneg (s := range w) fun i _ => sq_nonneg (d i)
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg A), htotal, hs, hshift, hzero, hn]

-- The squared difference of the means of the two half-blocks has a scale-independent lower bound.
private lemma block_gain (z : ℕ → ℝ) (a δ : ℝ) (hδ : 0 < δ) (k s Q w : ℕ)
    (hw : 0 < w) (hQ : Q = 8 * 2 ^ k * w) :
    (Q : ℝ) * ((Q : ℝ) * δ / 8) ^ 2 ≤ 8 * ∑ q ∈ range Q,
      (block (discrepancy z 0 (a + q * δ)) k (s + 2 ^ k) -
        block (discrepancy z 0 (a + q * δ)) k s) ^ 2 := by
  let y (q : ℕ) := a + q * δ
  have hym : StrictMono y := fun i j hij => by
    dsimp [y]
    have hij' : (i : ℝ) < j := by exact_mod_cast hij
    linarith only [mul_lt_mul_of_pos_right hij' hδ]
  obtain ⟨G, hG, hc, hempty⟩ := many_gaps hym z s (2 ^ k) Q w (by positivity) hw hQ
  have hwQ : w ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ (by positivity)
  apply square_sum _ _ hwQ hG hc
  intro q hq
  have hym' : y q ≤ y (q + w) := hym.monotone (by omega)
  have mixed := block_mixed (discrepancy z 0 (y (q + w))) (discrepancy z 0 (y q)) k s
    (2 ^ k) (-((2 ^ k : ℕ) : ℝ) * (y (q + w) - y q)) fun i hi => by
      have e := gap_slope z hym' (s + i) (2 ^ k) fun j hj => by
        simpa only [Nat.add_assoc] using hempty q hq (i + j) (by omega)
      rw [show s + i + 2 ^ k = s + 2 ^ k + i by omega] at e
      linarith only [e]
  have hscale : (Q : ℝ) = 8 * ((2 ^ k : ℕ) : ℝ) * w := by exact_mod_cast hQ
  have hdy : y (q + w) - y q = (w : ℝ) * δ := by simp only [y, Nat.cast_add]; ring
  rw [hdy] at mixed
  change block (discrepancy z 0 (y (q + w))) k (s + 2 ^ k) -
    block (discrepancy z 0 (y (q + w))) k s -
    (block (discrepancy z 0 (y q)) k (s + 2 ^ k) - block (discrepancy z 0 (y q)) k s) = _
  linarith only [mixed, congrArg (fun v : ℝ => v * δ) hscale]

private lemma energy_bound (z : ℕ → ℝ) (a δ K : ℝ) (hδ : 0 < δ) (Q : ℕ)
    (hb : ∀ q < Q, ∀ N, |discrepancy z 0 (a + q * δ) N| ≤ K) (k s w : ℕ)
    (hw : 0 < w) (hQ : Q = 8 * 2 ^ k * w) :
    (∑ q ∈ range Q, (block (discrepancy z 0 (a + q * δ)) k s) ^ 2) +
      k * (Q : ℝ) * ((Q : ℝ) * δ / 8) ^ 2 / 32 ≤ Q * K ^ 2 := by
  induction k generalizing s w with
  | zero =>
    simp only [block, Nat.cast_zero, zero_mul, zero_div, add_zero]
    calc
      _ ≤ ∑ _q ∈ range Q, K ^ 2 := Finset.sum_le_sum fun q hq => by
        have hh := hb q (mem_range.mp hq) s
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
      _ = (Q : ℝ) * K ^ 2 := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
  | succ k ih =>
    have hQ' : Q = 8 * 2 ^ k * (2 * w) := by rw [hQ, pow_succ]; ring
    have h₁ := ih s (2 * w) (by positivity) hQ'
    have h₂ := ih (s + 2 ^ k) (2 * w) (by positivity) hQ'
    have hg := block_gain z a δ hδ k s Q (2 * w) (by positivity) hQ'
    let l (q : ℕ) := block (discrepancy z 0 (a + q * δ)) k s
    let r (q : ℕ) := block (discrepancy z 0 (a + q * δ)) k (s + 2 ^ k)
    have he : 4 * (∑ q ∈ range Q, ((l q + r q) / 2) ^ 2) +
        (∑ q ∈ range Q, (r q - l q) ^ 2) = 2 * (∑ q ∈ range Q, (l q) ^ 2) +
        2 * (∑ q ∈ range Q, (r q) ^ 2) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun q _ => by ring
    simp only [block, Nat.cast_succ]
    dsimp only [l, r] at he
    linarith only [he, h₁, h₂, hg]

-- Endpoint monotonicity gives the same bound on the interior of the closure, with one unit
-- of slack. In particular no continuity assumption at a hit of the sequence is necessary.
private lemma local_bound (z : ℕ → ℝ)
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ K : ℕ, ∀ N, |discrepancy z 0 x N| ≤ K) :
    ∃ a b K : ℝ, a < b ∧ ∀ x ∈ Icc a b, ∀ N, |discrepancy z 0 x N| ≤ K := by
  let U := Ioo (0 : ℝ) 1
  have : Nonempty U := ⟨⟨1 / 2, by constructor <;> norm_num⟩⟩
  have hU : IsOpen U := isOpen_Ioo
  have : BaireSpace U := hU.baireSpace
  let E (K : ℕ) := {x : ℝ | ∀ N, |discrepancy z 0 x N| ≤ K}
  let C (K : ℕ) : Set U := Subtype.val ⁻¹' closure (E K)
  have hC (K : ℕ) : IsClosed (C K) := isClosed_closure.preimage continuous_subtype_val
  have hcover : (⋃ K, C K) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨K, hK⟩ := hb x x.2
    exact Set.mem_iUnion.mpr ⟨K, subset_closure hK⟩
  obtain ⟨K, t, ht⟩ : ∃ K, (interior (C K)).Nonempty := by
    exact nonempty_interior_of_iUnion_of_closed hC hcover
  let V := Subtype.val '' interior (C K)
  have hV : IsOpen V := hU.isOpenMap_subtype_val _ isOpen_interior
  have hVsub : V ⊆ closure (E K) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (show x ∈ C K from interior_subset hx)
  obtain ⟨e, he, heV⟩ := Metric.isOpen_iff.mp hV t.val ⟨t, ht, rfl⟩
  refine ⟨t.val - e / 4, t.val + e / 4, K + 1, by linarith, ?_⟩
  intro x hx N
  let d := min (e / 4) (1 / ((N : ℝ) + 1))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hd₁ : d ≤ e / 4 := min_le_left ..
  have hd₂ : d * ((N : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have inside {p : ℝ} (hp₁ : x - d ≤ p) (hp₂ : p ≤ x + d) : p ∈ closure (E K) := by
    apply hVsub (heV ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hit {l r p : ℝ} (hp : p ∈ closure (E K)) (hlp : l < p) (hpr : p < r) :
      ∃ v ∈ Ioo l r, v ∈ E K :=
    (mem_closure_iff.mp hp) _ isOpen_Ioo ⟨hlp, hpr⟩
  obtain ⟨u, hu, huE⟩ := hit (inside (p := x - d / 2) (by linarith) (by linarith))
    (l := x - d) (r := x) (by linarith) (by linarith)
  obtain ⟨v, hv, hvE⟩ := hit (inside (p := x + d / 2) (by linarith) (by linarith))
    (l := x) (r := x + d) (by linarith) (by linarith)
  have huK := (abs_le.mp (huE N)).1
  have hvK := (abs_le.mp (hvE N)).2
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  apply abs_le.mpr
  constructor
  · linarith only [count_mono z N hu.2.le, huK, mul_le_mul_of_nonneg_left hu.1.le hN, hd₂, hd.le]
  · linarith only [count_mono z N hv.1.le, hvK, mul_le_mul_of_nonneg_left hv.2.le hN, hd₂, hd.le]

/--
Resolved true: Schmidt proved that for every sequence in `[0, 1]` some interval has unbounded
discrepancy, and later that all but countably many intervals `[0, x]` do. erdosproblems.com/255
lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #255,
https://www.erdosproblems.com/255 (status PROVED (LEAN)); resolution: W. M. Schmidt, Irregularities
of distribution, Quart. J. Math. Oxford Ser. (2) (1968), 181-191, erdosproblems.com/255: answered
yes by Schmidt [Sc68]; Schmidt, Irregularities of distribution. VI, Compositio Math. (1972), 63-74,
shows it for all but countably many intervals [0, x], https://www.erdosproblems.com/255.
-/
public theorem unboundedDiscrepancyInterval_holds : unboundedDiscrepancyInterval := by
  intro z _
  by_contra h
  have hb (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ∃ K : ℕ, ∀ N, |discrepancy z 0 x N| ≤ K := by
    by_contra! hn
    apply h
    refine ⟨0, x, le_rfl, hx.1, hx.2.le, fun M => ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_gt M
    obtain ⟨N, hN⟩ := hn K
    exact ⟨N, hK.trans hN⟩
  obtain ⟨a, b, K, hab, hK⟩ := local_bound z hb
  have hL : 0 < ((b - a) / 8) ^ 2 / 32 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (K ^ 2 / (((b - a) / 8) ^ 2 / 32))
  let Q := 8 * 2 ^ m
  have hQ : (0 : ℝ) < Q := by dsimp [Q]; positivity
  let δ := (b - a) / (Q : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) hQ
  have hprod : (Q : ℝ) * δ = b - a := by dsimp [δ]; field_simp
  have hg (q : ℕ) (hq : q < Q) (N : ℕ) : |discrepancy z 0 (a + q * δ) N| ≤ K := by
    apply hK _ ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg q) hδ.le), ?_⟩
    have hh : (q : ℝ) ≤ Q := by exact_mod_cast hq.le
    linarith only [mul_le_mul_of_nonneg_right hh hδ.le, hprod]
  have he := energy_bound z a δ K hδ Q hg m 0 1 (by decide) (by simp [Q])
  rw [hprod] at he
  have hn := sum_nonneg (s := range Q) fun q _ =>
    sq_nonneg (block (discrepancy z 0 (a + q * δ)) m 0)
  have hm' := (div_lt_iff₀ hL).mp hm
  nlinarith only [he, hn, mul_lt_mul_of_pos_right hm' hQ]

end MathlibExt.Analysis.UnboundedDiscrepancyIntervalErdosProblem255Wanted
