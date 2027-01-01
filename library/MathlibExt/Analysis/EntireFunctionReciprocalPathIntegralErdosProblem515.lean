/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity
import MathlibExt.Analysis.Complex.Wiman.InfiniteTaylorSupport
import MathlibExt.Analysis.Complex.Wiman.MaximumTermLeModulus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paths to infinity with finite reciprocal integrals

We first prove a discrete growth estimate on a square mesh. The energy of a cutoff of a
subharmonic function bounds the number of dyadic scales separating two high points. Applied to
a small perturbation of the logarithm of the modulus, this gives a short polygonal path on
which the modulus stays large. We concatenate these paths as the logarithm doubles.
-/

noncomputable section

namespace MathlibExt.Analysis.EntireFunctionReciprocalPathIntegralErdosProblem515Wanted

open MeasureTheory Filter
open scoped Topology

section Grid

open Finset

private abbrev Site := ℤ × ℤ
private def east : Site := (1, 0)
private def north : Site := (0, 1)
private def axis (n : ℕ) : Site := (n, 0)

private def box (n : ℕ) : Finset Site :=
  Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n

private lemma in_box (p : Site) (n : ℕ) : p ∈ box n ↔
    (- (n : ℤ) ≤ p.1 ∧ p.1 ≤ n) ∧ (- (n : ℤ) ≤ p.2 ∧ p.2 ≤ n) := by
  simp [box]

private lemma card_box (n : ℕ) : #(box n) = (2 * n + 1) ^ 2 := by
  rw [box, card_product, Int.card_Icc, pow_two]
  congr 1 <;> omega

private def Adj (p q : Site) : Prop :=
  q = p + east ∨ q = p - east ∨ q = p + north ∨ q = p - north

private lemma Adj.symm {p q : Site} (h : Adj p q) : Adj q p := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [Adj]

private lemma Adj.mem {p q : Site} (h : Adj p q) {m n : ℕ} (hp : p ∈ box m) (hm : m < n) :
    q ∈ box n := by
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [in_box, east, north, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at * <;>
    omega

private def Submean (v : Site → ℝ) (m : ℕ) : Prop :=
  ∀ p ∈ box m, 0 < v p →
    4 * v p < v (p + east) + v (p - east) + v (p + north) + v (p - north)

private inductive Walk (v : Site → ℝ) : ℕ → Site → Prop
  | start : Walk v 0 0
  | step {n p q} : Walk v n p → Adj p q → 0 < v q → Walk v (n + 1) q

private lemma Walk.mem {v : Site → ℝ} {n : ℕ} {p : Site} (h : Walk v n p) : p ∈ box n := by
  induction h with
  | start => simp [in_box]
  | step _ ha _ ih => exact ha.mem ih (Nat.lt_succ_self _)

-- The intrinsic distance is capped one step beyond the cutoff radius.
private structure Grid (m : ℕ) where
  v : Site → ℝ
  d : Site → ℕ
  pos : 0 < m
  nonneg : ∀ p, 0 ≤ v p
  submean : Submean v m
  start : d 0 = 0
  short : ∀ p, p ∈ box (d p) ∨ m < d p
  step : ∀ {p q}, Adj p q → 0 < v q → d q ≤ d p + 1
  bound : ∀ p, d p ≤ m → v p ≤ 2

variable {m : ℕ} (g : Grid m)

private lemma Grid.mem {p : Site} {n : ℕ} (hd : g.d p ≤ n) (hn : n ≤ m) : p ∈ box n := by
  have h := g.short p
  simp only [in_box] at h ⊢
  omega

private def Grid.cut (p : Site) : ℝ := max 0 (1 - (g.d p : ℝ) / m)
private def Grid.F (p : Site) : ℝ := g.cut p * g.v p

private lemma Grid.cut_zero {p : Site} (h : m ≤ g.d p) : g.cut p = 0 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast g.pos
  exact max_eq_left (sub_nonpos.mpr ((one_le_div hm).mpr (by exact_mod_cast h)))

private lemma Grid.cut_diff {p q : Site} (h : Adj p q) (hp : 0 < g.v p) :
    g.cut q - g.cut p ≤ 1 / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast g.pos
  have hs : (g.d p : ℝ) ≤ g.d q + 1 := by exact_mod_cast g.step h.symm hp
  rw [sub_le_iff_le_add, Grid.cut, max_le_iff]
  refine ⟨add_nonneg (by positivity) (le_max_left ..), ?_⟩
  apply le_trans _ (add_le_add_right (le_max_right 0 (1 - (g.d p : ℝ) / m)) _)
  field_simp
  linarith

private lemma Grid.edge_cost {p q : Site} (h : Adj p q) :
    g.v p * g.v q * (g.cut q - g.cut p) ^ 2 ≤ 4 / (m : ℝ) ^ 2 := by
  rcases (g.nonneg p).eq_or_lt with hp | hp
  · rw [← hp, zero_mul, zero_mul]; positivity
  rcases (g.nonneg q).eq_or_lt with hq | hq
  · rw [← hq, mul_zero, zero_mul]; positivity
  by_cases hd : g.d p ≤ m ∧ g.d q ≤ m
  · have hδ : |g.cut q - g.cut p| ≤ 1 / m := abs_sub_le_iff.mpr
      ⟨g.cut_diff h hp, g.cut_diff h.symm hq⟩
    calc
      _ ≤ 2 * 2 * (1 / (m : ℝ)) ^ 2 := by
        rw [← sq_abs]
        gcongr
        · exact g.bound p hd.1
        · exact g.bound q hd.2
      _ = _ := by norm_num [div_pow, div_eq_mul_inv]
  · have ha := g.step h hq
    have hb := g.step h.symm hp
    rw [g.cut_zero (p := p) (by omega), g.cut_zero (p := q) (by omega), sub_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

private def energy (F : Site → ℝ) (p : Site) : ℝ :=
  (F (p + east) - F p) ^ 2 + (F (p + north) - F p) ^ 2

private def Grid.test (p : Site) : ℝ := (g.cut p) ^ 2 * g.v p

-- Translate the term in the summation by parts that contains the test function at `p + e`.
private lemma Grid.shift {e : Site} (he : ∀ p, Adj p (p + e)) :
    ∑ p ∈ box m, (g.v (p + e) - g.v p) * g.test (p + e) =
      ∑ p ∈ box m, (g.v p - g.v (p - e)) * g.test p := by
  have small (p : Site) (hp : g.test p ≠ 0) : g.d p < m := by
    by_contra! h
    simp [Grid.test, g.cut_zero h] at hp
  refine sum_bij_ne_zero (fun p _ _ => p + e) (fun p _ hp => ?_)
    (fun _ _ _ _ _ _ h => add_right_cancel h) (fun q _ hq => ?_) (by simp)
  · exact g.mem (small _ (right_ne_zero_of_mul hp)).le le_rfl
  · have ha : Adj q (q - e) := by simpa using (he (q - e)).symm
    have hd := small _ (right_ne_zero_of_mul hq)
    exact ⟨q - e, ha.mem (g.mem le_rfl hd.le) hd, by simpa using hq, sub_add_cancel ..⟩

private lemma Grid.direction {e : Site} (he : ∀ p, Adj p (p + e)) :
    ∑ p ∈ box m, (g.F (p + e) - g.F p) ^ 2 ≤
      ∑ p ∈ box m, ((2 * g.v p - g.v (p + e) - g.v (p - e)) * g.test p + 4 / (m : ℝ) ^ 2) := by
  let a := fun p => (g.v (p + e) - g.v p) * g.test (p + e)
  let b := fun p => (g.v p - g.v (p - e)) * g.test p
  suffices h : ∑ p ∈ box m, (g.F (p + e) - g.F p) ^ 2 ≤
      ∑ p ∈ box m, ((2 * g.v p - g.v (p + e) - g.v (p - e)) * g.test p + 4 / (m : ℝ) ^ 2 +
        a p - b p) by
    rw [sum_sub_distrib, sum_add_distrib, show ∑ p ∈ box m, a p = ∑ p ∈ box m, b p from
      g.shift he, add_sub_cancel_right] at h
    exact h
  apply sum_le_sum
  intro p _
  dsimp [a, b, Grid.F, Grid.test]
  linear_combination g.edge_cost (he p)

private lemma Grid.energy_le (s : Finset Site) : ∑ p ∈ s, energy g.F p ≤ 200 := by
  have hz (p : Site) (hp : p ∉ box m) : g.F p = 0 := by
    have hd : m ≤ g.d p := le_of_not_gt fun h => hp (g.mem h.le le_rfl)
    simp [Grid.F, g.cut_zero hd]
  have hs : ∑ p ∈ s, energy g.F p ≤ ∑ p ∈ box m, energy g.F p := by
    calc
      _ ≤ ∑ p ∈ s ∪ box m, energy g.F p := sum_le_sum_of_subset_of_nonneg
        subset_union_left (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by
        symm
        apply sum_subset subset_union_right
        intro p _ hp
        have zero (q : Site) (h : Adj p q) : g.F q = 0 := by
          have hd : m ≤ g.d q := le_of_not_gt fun hq =>
            hp (h.symm.mem (g.mem le_rfl hq.le) hq)
          simp [Grid.F, g.cut_zero hd]
        simp [energy, hz p hp, zero _ (.inl rfl),
          zero _ (.inr (.inr (.inl rfl)))]
  apply hs.trans
  simp only [energy, sum_add_distrib]
  apply (add_le_add (g.direction (e := east) fun _ => Or.inl rfl)
    (g.direction (e := north) fun _ => Or.inr (Or.inr (Or.inl rfl)))).trans
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _p ∈ box m, 8 / (m : ℝ) ^ 2 := by
      apply sum_le_sum
      intro p hp
      simp only [div_eq_mul_inv]
      rcases (g.nonneg p).eq_or_lt with h | h
      · simp [Grid.test, ← h]; linarith
      have ht : 0 ≤ g.test p := mul_nonneg (sq_nonneg _) h.le
      linarith [mul_le_mul_of_nonneg_right (g.submean p hp h).le ht]
    _ ≤ _ := by
      rw [sum_const, card_box, nsmul_eq_mul, ← mul_div_assoc]
      have hm : (1 : ℝ) ≤ m := by exact_mod_cast g.pos
      push_cast
      rw [div_le_iff₀ (by positivity)]
      nlinarith

private lemma cauchy {α : Type} (s : Finset α) (f : α → ℝ) :
    (∑ p ∈ s, f p) ^ 2 ≤ (s.card : ℝ) * ∑ p ∈ s, f p ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

private def cost (f : Site → ℝ) (p : Site) : ℝ :=
  |f (p + east) - f p| + |f (p + north) - f p|

private def osc (f : Site → ℝ) (p : Site) : ℝ := 4 * ∑ i ∈ box 1, cost f (p + i)

private lemma osc_nonneg (f : Site → ℝ) (p : Site) : 0 ≤ osc f p := by
  unfold osc cost
  positivity

private lemma Grid.osc_le (s : Finset Site) : ∑ p ∈ s, osc g.F p ^ 2 ≤ 518400 := by
  calc
    _ ≤ ∑ p ∈ s, 288 * ∑ i ∈ box 1, energy g.F (p + i) := by
      apply sum_le_sum
      intro p _
      have hc := cauchy (box 1) (fun i => cost g.F (p + i))
      norm_num [card_box] at hc
      have hd : ∑ i ∈ box 1, cost g.F (p + i) ^ 2 ≤ ∑ i ∈ box 1, 2 * energy g.F (p + i) := by
        apply sum_le_sum
        intro i _
        unfold cost energy
        generalize g.F (p + i + east) - g.F (p + i) = a
        generalize g.F (p + i + north) - g.F (p + i) = b
        nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
      rw [← mul_sum] at hd
      unfold osc
      linarith
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      have h : ∑ i ∈ box 1, ∑ p ∈ s, energy g.F (p + i) ≤ ∑ _i ∈ box 1, (200 : ℝ) := by
        apply sum_le_sum
        intro i _
        simpa only [sum_image (show Set.InjOn (· + i) (↑s : Set Site) from
          fun _ _ _ _ h => add_right_cancel h)] using g.energy_le (s.image (· + i))
      norm_num [card_box] at h
      linarith

private def Corner (p q : Site) : Prop :=
  q = p ∨ q = p + east ∨ q = p + north ∨ q = p + east + north

-- All the edges used to compare any two corners start within a unit box about either one.
private lemma corner_le (f : Site → ℝ) {p q r : Site} (hq : Corner p q) (hr : Corner p r) :
    f q - osc f q ≤ f r := by
  let a := ∑ i ∈ box 1, cost f (q + i)
  have h (x : Site) (hx : x - q ∈ box 1) : cost f x ≤ a := by
    simpa only [add_sub_cancel] using single_le_sum
      (f := fun i => cost f (q + i))
      (fun i _ => show 0 ≤ cost f (q + i) by unfold cost; positivity) hx
  have hp := h p (by rcases hq with rfl | rfl | rfl | rfl <;>
    norm_num [in_box, east, north])
  have he := h (p + east) (by rcases hq with rfl | rfl | rfl | rfl <;>
    norm_num [in_box, east, north])
  have aux (x : Site) (hx : Corner p x) : |f x - f p| ≤ 2 * a := by
    have h1 := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans hp)
    have h2 := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans hp)
    have h3 := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans he)
    rcases hx with rfl | rfl | rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  change f q - 4 * a ≤ f r
  linarith [(abs_le.mp (aux q hq)).2, (abs_le.mp (aux r hr)).1]

private lemma int_const (f : ℤ → ℝ) (h : ∀ i, f (i + 1) = f i) (a b : ℤ) : f a = f b := by
  have h0 (i : ℤ) : f i = f 0 := by
    induction i using Int.induction_on with
    | zero => rfl
    | succ i ih => exact (h _).trans ih
    | pred i ih => rw [← h (-(i : ℤ) - 1), sub_add_cancel, ih]
  exact (h0 a).trans (h0 b).symm

-- A field of finite support with zero circulation has a primitive with the same box bound.
private lemma primitive (A : Site → Site → ℝ)
    (hz : ∀ p q, p ∉ box m → q ∉ box m → A p q = 0)
    (hc : ∀ p, A p (p + east) + A (p + east) (p + east + north) =
      A p (p + north) + A (p + north) (p + north + east)) :
    ∃ φ : Site → ℝ, (∀ p, p ∉ box m → φ p = 0) ∧
      (∀ p, φ (p + east) - φ p = A p (p + east)) ∧
      ∀ p, φ (p + north) - φ p = A p (p + north) := by
  let l : ℤ := -(m : ℤ) - 1
  let φ := fun p : Site => ∑ i ∈ range (p.1 - l).toNat,
    A (l + i, p.2) ((l + i, p.2) + east)
  have left (y : ℤ) : φ (l, y) = 0 := by simp [φ]
  have hx (p : Site) : φ (p + east) - φ p = A p (p + east) := by
    obtain ⟨x, y⟩ := p
    simp only [φ, east, Prod.mk_add_mk, add_zero]
    by_cases h : l ≤ x
    · rw [show (x + 1 - l).toNat = (x - l).toNat + 1 by omega, sum_range_succ,
        add_sub_cancel_left, show l + ((x - l).toNat : ℤ) = x by omega]
    · rw [show (x + 1 - l).toNat = 0 by omega, show (x - l).toNat = 0 by omega,
        sub_self, hz] <;> simp only [in_box, l] at * <;> omega
  have hy (p : Site) : φ (p + north) - φ p = A p (p + north) := by
    obtain ⟨x, y⟩ := p
    let D (x : ℤ) := φ ((x, y) + north) - φ (x, y) - A (x, y) ((x, y) + north)
    have hd (i : ℤ) : D (i + 1) = D i := by
      have h := hc (i, y)
      have h1 := hx (i, y)
      have h2 := hx ((i, y) + north)
      simp only [D, east, north, Prod.mk_add_mk, add_zero] at h h1 h2 ⊢
      linarith
    apply sub_eq_zero.mp
    change D x = 0
    rw [int_const D hd x l]
    simp only [D, north, Prod.mk_add_mk, add_zero, left, sub_self, zero_sub, neg_eq_zero]
    apply hz <;> simp only [in_box, l] <;> omega
  refine ⟨φ, ?_, hx, hy⟩
  rintro ⟨x, y⟩ hp
  have row (j : ℤ) (hj : j < -(m : ℤ) ∨ (m : ℤ) < j) : φ (x, j) = 0 := by
    apply Eq.trans _ (left j)
    apply int_const (fun i => φ (i, j)) _ x l
    intro i
    have h := hx (i, j)
    rw [hz] at h
    · simpa [east] using sub_eq_zero.mp h
    all_goals simp only [in_box, east, Prod.snd_add]; omega
  by_cases h : y < -(m : ℤ) ∨ (m : ℤ) < y
  · exact row y h
  apply Eq.trans _ (row l (by unfold l; omega))
  apply int_const (fun j => φ (x, j)) _ y l
  intro j
  have hv := hy (x, j)
  rw [hz] at hv
  · simpa [north] using sub_eq_zero.mp hv
  all_goals simp only [in_box, north, Prod.fst_add] at hp ⊢; omega

private lemma Grid.cross {j : ℕ} {p q : Site} (ha : Adj p q) (hp : g.d p < j)
    (hq : ¬g.d q < j) (h : 0 < g.F q) : g.d q = j := by
  have hv : 0 < g.v q := (g.nonneg q).lt_of_ne fun he => by simp [Grid.F, ← he] at h
  have := g.step ha hv
  omega

private lemma Grid.high {j : ℕ} (hj : 2 * j ≤ m) {p q : Site} (ha : Adj p q)
    (hp : g.d p < j) (hq : ¬g.d q < j) (h : 1 / 2 ≤ g.v q) :
    g.d q = j ∧ 1 / 4 ≤ g.F q := by
  have hd := g.step ha (by linarith : 0 < g.v q)
  have he : g.d q = j := by omega
  have hc : 1 / 2 ≤ g.cut q := by
    apply le_max_of_le_right
    have hm : (0 : ℝ) < m := by exact_mod_cast g.pos
    rw [he]
    field_simp
    linarith [show 2 * (j : ℝ) ≤ m by exact_mod_cast hj]
  exact ⟨he, by unfold Grid.F; nlinarith⟩

-- A compactly supported potential constant on edges joining high sites is zero there:
-- otherwise maximize the subharmonic function where the potential is nonzero.
private lemma Grid.vanish (φ : Site → ℝ) (hz : ∀ p, p ∉ box m → φ p = 0)
    (hc : ∀ p q, Adj p q → 1 / 2 ≤ g.v p → 1 / 2 ≤ g.v q → φ q = φ p)
    (p : Site) (hp : 1 / 2 ≤ g.v p) : φ p = 0 := by
  by_contra hn
  let S := (box m).filter fun p => φ p ≠ 0
  have hi (q) (h : φ q ≠ 0) : q ∈ S := mem_filter.mpr ⟨by_contra fun he => h (hz q he), h⟩
  obtain ⟨q, hq, hmax⟩ := exists_max_image S g.v ⟨p, hi p hn⟩
  have h := hp.trans (hmax p (hi p hn))
  obtain ⟨hb, hne⟩ := mem_filter.mp hq
  have hnbr (r) (ha : Adj q r) : g.v r ≤ g.v q := by
    by_contra! hr
    exact hr.not_ge (hmax r (hi r (by rw [hc q r ha h (h.trans hr.le)]; exact hne)))
  linarith [g.submean q hb (by linarith), hnbr _ (.inl rfl), hnbr _ (.inr (.inl rfl)),
    hnbr _ (.inr (.inr (.inl rfl))), hnbr _ (.inr (.inr (.inr rfl)))]

private def Grid.layer (j : ℕ) : Finset Site := (box m).filter fun p => g.d p = j

private def Grid.bad (n : ℕ) := (Icc 1 n).image fun i => g.d (axis i)

-- Retain the signed boundary edges of the intrinsic ball whose outer endpoint is low.
-- If the intervals miss s, each square retains all its boundary edges or none of them.
private lemma Grid.cover {n j : ℕ} (h0 : 1 / 2 ≤ g.v 0) (hn : 2 < g.v (axis n))
    (hj : 2 * j ≤ m) (hj0 : 0 < j) (hb : j ∉ g.bad n) :
    Set.Ico (0 : ℝ) (1 / 4) ⊆ ⋃ p ∈ g.layer j, Set.Icc (g.F p - osc g.F p) (g.F p) := by
  classical
  rintro s ⟨hs, hs'⟩
  by_contra miss
  let mark (p : Site) := g.d p = j ∧ s < g.F p
  let B (p : Site) : ℝ := if g.d p < j then 1 else 0
  let A (p q : Site) : ℝ := if mark p ∨ mark q then 0 else B q - B p
  have zero (p q : Site) (hp : p ∉ box m) (hq : q ∉ box m) : A p q = 0 := by
    have outside (r : Site) (hr : r ∉ box m) : ¬ g.d r < j := fun h => hr (g.mem (by omega) le_rfl)
    simp [A, B, outside p hp, outside q hq]
  have curl (p : Site) : A p (p + east) + A (p + east) (p + east + north) =
      A p (p + north) + A (p + north) (p + north + east) := by
    rw [add_right_comm p north east]
    have c0 : Corner p p := .inl rfl
    have c1 : Corner p (p + east) := .inr (.inl rfl)
    have c2 : Corner p (p + north) := .inr (.inr (.inl rfl))
    have c3 : Corner p (p + east + north) := .inr (.inr (.inr rfl))
    by_cases h : ∃ r, Corner p r ∧ mark r
    · obtain ⟨r, hr, hdr, hsr⟩ := h
      have hh (q) (hq : Corner p q) : s < g.F q := by
        by_contra! hq'
        apply miss
        refine Set.mem_iUnion₂.mpr ⟨r, mem_filter.mpr ⟨g.mem (by omega) le_rfl, hdr⟩, ?_⟩
        exact ⟨(corner_le g.F hr hq).trans hq', hsr.le⟩
      have eq (u v) (hu : Corner p u) (hv : Corner p v) (ha : Adj u v) : A u v = 0 := by
        unfold A
        split
        · rfl
        next h =>
          have iff : g.d u < j ↔ g.d v < j := by
            constructor
            · intro h1
              by_contra h2
              exact h (.inr ⟨g.cross ha h1 h2 (hs.trans_lt (hh v hv)), hh v hv⟩)
            · intro h1
              by_contra h2
              exact h (.inl ⟨g.cross ha.symm h1 h2 (hs.trans_lt (hh u hu)), hh u hu⟩)
          simp [B, iff]
      rw [eq _ _ c0 c1 (.inl rfl), eq _ _ c1 c3 (.inr (.inr (.inl rfl))),
        eq _ _ c0 c2 (.inr (.inr (.inl rfl))), eq _ _ c2 c3 (.inl (add_right_comm ..))]
    · push Not at h
      simp [A, h _ c0, h _ c1, h _ c2, h _ c3]
  obtain ⟨φ, hz, hx, hy⟩ := primitive A zero curl
  have diff (p q) (ha : Adj p q) : φ q - φ p = A p q := by
    have swap (x y) : A x y = -A y x := by simp [A, or_comm]; split <;> simp
    rcases ha with rfl | rfl | rfl | rfl
    · exact hx p
    · rw [swap]; simpa using congrArg Neg.neg (hx (p - east))
    · exact hy p
    · rw [swap]; simpa using congrArg Neg.neg (hy (p - north))
  have same (p q) (ha : Adj p q) (hp : 1 / 2 ≤ g.v p) (hq : 1 / 2 ≤ g.v q) : φ q = φ p := by
    rw [← sub_eq_zero, diff p q ha]
    unfold A
    split
    · rfl
    next h =>
      have iff : g.d p < j ↔ g.d q < j := by
        constructor
        · intro h1
          by_contra h2
          have hh := g.high hj ha h1 h2 hq
          exact h (.inr ⟨hh.1, hs'.trans_le hh.2⟩)
        · intro h1
          by_contra h2
          have hh := g.high hj ha.symm h1 h2 hp
          exact h (.inl ⟨hh.1, hs'.trans_le hh.2⟩)
      simp [B, iff]
  have hφ := g.vanish φ hz same
  have none (i : ℕ) (hi : i ≤ n) : ¬mark (axis i) := by
    rintro ⟨he, _⟩
    by_cases h : i = 0
    · subst i; change g.d 0 = j at he; rw [g.start] at he; omega
    exact hb (mem_image.mpr ⟨i, mem_Icc.mpr ⟨by omega, hi⟩, he⟩)
  have line (i : ℕ) (hi : i ≤ n) : φ (axis i) - B (axis i) = φ 0 - B 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h := hx (axis i)
      rw [show axis i + east = axis (i + 1) by simp [axis, east],
        show A (axis i) (axis (i + 1)) = B (axis (i + 1)) - B (axis i) by
          simp [A, none _ hi, none i (by omega)]] at h
      linarith [ih (by omega)]
  have he := line n le_rfl
  have hn' : ¬g.d (axis n) < j := fun h => hn.not_ge (g.bound _ (by omega))
  simp [hφ 0 h0, hφ (axis n) (by linarith), B, g.start, hj0, hn'] at he

private lemma Grid.layer_le {n j : ℕ} (h0 : 1 / 2 ≤ g.v 0) (hn : 2 < g.v (axis n))
    (hj : 2 * j ≤ m) (hj0 : 0 < j) (hb : j ∉ g.bad n) :
    1 / 4 ≤ ∑ p ∈ g.layer j, osc g.F p := by
  have h := (measure_mono (μ := volume) (g.cover h0 hn hj hj0 hb)).trans
    (measure_biUnion_finset_le _ _)
  simp only [Real.volume_Ico, sub_zero, Real.volume_Icc, sub_sub_cancel] at h
  apply (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun _ _ => osc_nonneg ..)).mp
  rwa [ENNReal.ofReal_sum_of_nonneg (fun _ _ => osc_nonneg ..)]

private def Grid.ball (r : ℕ) : Finset Site := (box m).filter fun p => g.d p < r

-- Each doubling of the radius costs a fixed amount of energy. The connector can meet at
-- most n layers, so at least half of the layers in the band contribute.
private lemma Grid.doubling {n r : ℕ} (h0 : 1 / 2 ≤ g.v 0) (hn : 2 < g.v (axis n))
    (hr : 2 * n ≤ r) (hr0 : 0 < r) (hm : 4 * r ≤ m) :
    (∑ p ∈ g.ball r, osc g.F p ^ 2) + 1 / 1600 ≤ ∑ p ∈ g.ball (2 * r), osc g.F p ^ 2 := by
  let s := Ico r (2 * r) \ g.bad n
  let S := s.biUnion g.layer
  have size : r ≤ 2 * s.card := by
    have hb : #(g.bad n) ≤ n := card_image_le.trans (by rw [Nat.card_Icc]; omega)
    have h : #(Ico r (2 * r)) ≤ s.card + #(g.bad n) := card_le_card_sdiff_add_card
    rw [Nat.card_Ico] at h
    omega
  have mem (p) (hp : p ∈ S) : p ∈ box m ∧ r ≤ g.d p ∧ g.d p < 2 * r := by
    obtain ⟨j, hj, hjp⟩ := mem_biUnion.mp hp
    obtain ⟨hp', he⟩ := mem_filter.mp hjp
    exact ⟨hp', he.symm ▸ mem_Ico.mp (mem_sdiff.mp hj).1⟩
  have bound : (S.card : ℝ) ≤ 25 * (r : ℝ) ^ 2 := by
    have h : S ⊆ box (2 * r) := fun p hp => g.mem (mem p hp).2.2.le (by omega)
    have hc := card_le_card h
    rw [card_box] at hc
    exact_mod_cast (hc.trans (show (2 * (2 * r) + 1) ^ 2 ≤ 25 * r ^ 2 by nlinarith))
  have mass : (r : ℝ) / 8 ≤ ∑ p ∈ S, osc g.F p := by
    have dis : (s : Set ℕ).PairwiseDisjoint g.layer := by
      intro i _ j _ hij
      exact disjoint_left.mpr fun p hi hj =>
        hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    rw [show S = s.biUnion g.layer from rfl, sum_biUnion dis]
    calc
      _ ≤ ∑ _j ∈ s, (1 / 4 : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
        linarith [show (r : ℝ) ≤ 2 * s.card by exact_mod_cast size]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        obtain ⟨h, hb⟩ := mem_sdiff.mp hj
        obtain ⟨_, _⟩ := mem_Ico.mp h
        exact g.layer_le h0 hn (by omega) (by omega) hb
  have low : 1 / 1600 ≤ ∑ p ∈ S, osc g.F p ^ 2 := by
    have hp : 0 < (r : ℝ) := by exact_mod_cast hr0
    have h := (pow_le_pow_left₀ (by positivity) mass 2).trans (cauchy S (osc g.F))
    have ht := h.trans (mul_le_mul_of_nonneg_right bound (sum_nonneg fun _ _ => sq_nonneg _))
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linarith
  refine (add_le_add_right low _).trans ?_
  have dis : Disjoint (g.ball r) S := disjoint_left.mpr fun p hp h =>
    (mem_filter.mp hp).2.not_ge (mem p h).2.1
  rw [← sum_union dis]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro p hp
  rcases mem_union.mp hp with h | h
  · obtain ⟨hp', hd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hp', by omega⟩
  · exact mem_filter.mpr ⟨(mem p h).1, (mem p h).2.2⟩

private lemma Grid.scales {n k : ℕ} (h0 : 1 / 2 ≤ g.v 0) (hn : 2 < g.v (axis n))
    (hn0 : 0 < n) (hm : 4 * 2 ^ k * n ≤ m) :
    (k : ℝ) / 1600 ≤ ∑ p ∈ g.ball (2 * 2 ^ k * n), osc g.F p ^ 2 := by
  induction k with
  | zero => simp only [Nat.cast_zero, zero_div]; exact sum_nonneg fun _ _ => sq_nonneg _
  | succ k ih =>
    rw [pow_succ] at hm ⊢
    have he : 2 * (2 ^ k * 2) * n = 2 * (2 * 2 ^ k * n) := by ring
    have hm' : 4 * (2 * 2 ^ k * n) ≤ m := by convert hm using 1; ring
    have hr : 2 * n ≤ 2 * 2 ^ k * n := by
      have hk : 0 < 2 ^ k := by positivity
      exact Nat.mul_le_mul_right _ (by omega)
    rw [he, Nat.cast_succ, add_div]
    exact (add_le_add_left (ih (by nlinarith)) _).trans
      (g.doubling h0 hn hr (by positivity) hm')

private lemma grid_growth : ∃ Q : ℕ, 1 ≤ Q ∧ ∀ n : ℕ, 0 < n → ∀ v : Site → ℝ,
    (∀ p, 0 ≤ v p) → Submean v (Q * n) → 1 / 2 ≤ v 0 → 2 < v (axis n) →
    ∃ l p, Walk v l p ∧ l ≤ Q * n ∧ 2 < v p := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (1600 * 518400 : ℝ)
  refine ⟨4 * 2 ^ k, by exact Nat.succ_le_of_lt (by positivity), ?_⟩
  intro n hn v hv hs h0 he
  by_contra! h
  let m := 4 * 2 ^ k * n
  have ex (p : Site) : ∃ l, Walk v l p ∨ m < l := ⟨m + 1, .inr (by omega)⟩
  let d (p) := Nat.find (ex p)
  have spec (p) : Walk v (d p) p ∨ m < d p := Nat.find_spec (ex p)
  let g : Grid m := {
    v := v
    d := d
    pos := by unfold m; positivity
    nonneg := hv
    submean := hs
    start := Nat.eq_zero_of_le_zero (Nat.find_min' (ex 0) (.inl .start))
    short := fun p => (spec p).imp_left Walk.mem
    step := by
      intro p q ha hq
      apply Nat.find_min' (ex q)
      exact (spec p).imp (fun w => w.step ha hq) (fun h => Nat.lt_succ_of_lt h)
    bound := fun p hp => h _ _ ((spec p).resolve_right hp.not_gt) hp }
  have hh := (g.scales (k := k) h0 (n := n) he hn le_rfl).trans (g.osc_le _)
  linarith

end Grid

section Rotation

open Complex Metric Asymptotics

private lemma slope_eq (f : ℂ → ℂ) (z : ℂ) : z * dslope f 0 z = f z - f 0 := by
  simpa using sub_smul_dslope f 0 z

private lemma entire_slope {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (dslope f 0) := by
  rw [← differentiableOn_univ, Complex.differentiableOn_dslope (by simp)]
  exact hf.differentiableOn

-- Dividing out the zero at the origin multiplies the character of the rotation by -i.
private lemma rotate_slope {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ}
    (hr : ∀ z, f (I * z) = a * f z) (z : ℂ) :
    dslope f 0 (I * z) = -I * a * dslope f 0 z := by
  have h0 : f 0 = a * f 0 := by simpa using hr 0
  have h (z : ℂ) (hz : z ≠ 0) : dslope f 0 (I * z) = -I * a * dslope f 0 z := by
    apply mul_left_cancel₀ (mul_ne_zero I_ne_zero hz)
    rw [slope_eq, hr]
    calc
      _ = a * (f z - f 0) := by linear_combination -h0
      _ = _ := by rw [← slope_eq]; linear_combination a * z * dslope f 0 z * I_sq
  by_cases hz : z = 0
  · subst z
    have de := (entire_slope hf).continuous
    have h1 : Continuous (fun z => dslope f 0 (I * z)) :=
      de.comp (continuous_const.mul continuous_id)
    have h2 : Continuous (fun z => -I * a * dslope f 0 z) := continuous_const.mul de
    have he : (fun z => dslope f 0 (I * z)) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z => -I * a * dslope f 0 z) := by
      filter_upwards [self_mem_nhdsWithin] with x hx using h _ hx
    exact tendsto_nhds_unique ((h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
      (h2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  · exact h _ hz

private lemma rotation_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hr : ∀ z, f (I * z) = f z)
    {B : ℝ} (hb : ∀ z, ‖z‖ < 1 → ‖f z - f 0‖ ≤ B) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f z - f 0‖ ≤ B * ‖z‖ ^ 3 := by
  have r1 := rotate_slope hf (a := 1) (by simpa using hr)
  have r2 := rotate_slope (entire_slope hf) r1
  have e1 : dslope f 0 0 = 0 := by
    have h := r1 0
    rw [mul_zero, mul_one] at h
    have hi : 1 + I ≠ 0 := by intro he; have := congrArg Complex.re he; simp at this
    exact (mul_eq_zero.mp (show (1 + I) * dslope f 0 0 = 0 by linear_combination h)).resolve_left hi
  have e2 : dslope (dslope f 0) 0 0 = 0 := by
    have h := r2 0
    rw [mul_zero, mul_one, neg_mul_neg, I_mul_I] at h
    linear_combination h / 2
  have little : (f · - f 0) =o[𝓝 (0 : ℂ)] (fun x => ‖x - 0‖ ^ 2) := by
    rw [isLittleO_iff]
    intro ε hε
    have ht := (entire_slope (entire_slope hf)).continuous.continuousAt (x := 0)
    have ht' : ∀ᶠ x in 𝓝 (0 : ℂ), ‖dslope (dslope f 0) 0 x‖ < ε := by
      simpa only [mem_ball, dist_eq_norm, e2, sub_zero] using
        ht.tendsto.eventually (ball_mem_nhds _ hε)
    filter_upwards [ht'] with x hx
    have hd := slope_eq (dslope f 0) x
    rw [e1, sub_zero] at hd
    rw [← slope_eq, ← hd, norm_mul, norm_mul, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ ‖x‖ * (‖x‖ * ε) := by gcongr
      _ = _ := by ring
  have hs := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
    (R₁ := 1) (R₂ := B) hf.differentiableOn
    (fun w hw => by simpa [mem_closedBall, dist_eq_norm] using hb w (by simpa [mem_ball] using hw))
    little (z := z) (by simpa [mem_ball] using hz)
  simpa [dist_eq_norm] using hs

private def four (f : ℂ → ℂ) (w t : ℂ) :=
  f (w + t) * f (w - t) * f (w + I * t) * f (w - I * t)

private lemma four_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (x : ℂ) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ w ∈ closedBall x R, ∀ t : ℂ, ‖t‖ < 1 →
      ‖four f w t - (f w) ^ 4‖ ≤ B * ‖t‖ ^ 3 := by
  let H := fun p : ℂ × ℂ => four f p.1 p.2 - four f p.1 0
  have hc : Continuous H := by
    have := hf.continuous
    unfold H four
    fun_prop
  have hk := (isCompact_closedBall x R).prod (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1, by positivity, ?_⟩
  intro w hw t ht
  have he : four f w 0 = f w ^ 4 := by simp [four]; ring
  rw [← he]
  apply rotation_bound (f := four f w) (by unfold four; fun_prop) _ _ ht
  · intro z
    unfold four
    rw [← mul_assoc I, I_mul_I]
    simp only [neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add]
    ring
  · intro z hz
    exact (hB (w, z) ⟨hw, by simpa [mem_closedBall] using hz.le⟩).trans (le_max_left ..)

private def height (f : ℂ → ℂ) (w : ℂ) := Real.log ‖f w‖

-- The product estimate only needs to hold at high sites. There the product is bounded
-- away from zero, and taking logarithms costs at most twice the absolute error.
private lemma log_four {f : ℂ → ℂ} {w t : ℂ} (hw : 0 < height f w) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (h : ‖four f w t - f w ^ 4‖ ≤ δ) :
    4 * height f w ≤ height f (w + t) + height f (w - t) + height f (w + I * t) +
      height f (w - I * t) + 2 * δ := by
  have hw' : 1 < ‖f w‖ := by
    by_contra! hle
    exact hw.not_ge (Real.log_nonpos (norm_nonneg _) hle)
  have h1 : ‖f w‖ ^ 4 - ‖four f w t‖ ≤ δ := by
    rw [← norm_pow]
    exact (norm_sub_norm_le _ _).trans (by rwa [norm_sub_rev])
  have h2 : 1 / 2 ≤ ‖four f w t‖ := by linarith [one_le_pow₀ hw'.le (n := 4)]
  have hp : 0 < ‖four f w t‖ := by linarith
  have hd : 0 ≤ δ := le_trans (norm_nonneg _) h
  have hw0 : 0 < ‖f w‖ := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos (pow_pos hw0 4) hp)
  have he : ‖f w‖ ^ 4 / ‖four f w t‖ - 1 ≤ 2 * δ := by
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith
  replace hl := hl.trans he
  rw [Real.log_div (by positivity) hp.ne', Real.log_pow] at hl
  have hn := hp.ne'
  simp only [four, norm_mul, ne_eq, mul_eq_zero, not_or] at hn
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hn
  simp only [four, norm_mul, Real.log_mul (mul_ne_zero (mul_ne_zero h₁ h₂) h₃) h₄,
    Real.log_mul (mul_ne_zero h₁ h₂) h₃, Real.log_mul h₁ h₂, Nat.cast_ofNat] at hl
  unfold height
  linarith

end Rotation

section Mesh

open Complex Metric

private lemma exp_height {f : ℂ → ℂ} {w : ℂ} (hw : 0 < height f w) :
    Real.exp (height f w) = ‖f w‖ := by
  apply Real.exp_log
  exact (norm_nonneg _).lt_of_ne fun he => by simp [height, ← he] at hw

private def site (x t : ℂ) (p : Site) := x + (p.1 + (p.2 : ℂ) * I) * t

private lemma site_zero (x t : ℂ) : site x t 0 = x := by simp [site]

private lemma site_right (x t : ℂ) (p : Site) : site x t (p + east) = site x t p + t := by
  simp [site, east]; ring

private lemma site_left (x t : ℂ) (p : Site) : site x t (p - east) = site x t p - t := by
  simp [site, east]; ring

private lemma site_up (x t : ℂ) (p : Site) : site x t (p + north) = site x t p + I * t := by
  simp [site, north]; ring

private lemma site_down (x t : ℂ) (p : Site) : site x t (p - north) = site x t p - I * t := by
  simp [site, north]; ring

private lemma site_dist (x t : ℂ) {p q : Site} (h : Adj p q) :
    dist (site x t q) (site x t p) = ‖t‖ := by
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [site_right, site_left, site_up, site_down, dist_eq_norm]

private lemma site_mem (x t : ℂ) {m : ℕ} {p : Site} (hp : p ∈ box m) :
    site x t p ∈ closedBall x (2 * m * ‖t‖) := by
  rw [mem_closedBall, dist_eq_norm, site, add_sub_cancel_left, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
  rw [in_box] at hp
  have hu : |(p.1 : ℝ)| ≤ m := abs_le.mpr (by exact_mod_cast hp.1)
  have hv : |(p.2 : ℝ)| ≤ m := abs_le.mpr (by exact_mod_cast hp.2)
  linarith

private def weight (f : ℂ → ℂ) (x : ℂ) (a β : ℝ) (w : ℂ) : ℝ :=
  max 0 ((height f w + β * ‖w - x‖ ^ 2) / a - 1 / 2)

private lemma weight_lt {f : ℂ → ℂ} {x w : ℂ} {a β c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c)
    (hβ : β * ‖w - x‖ ^ 2 ≤ 1 / 12) (h : c < weight f x a β w) :
    (c + 5 / 12) * a < height f w := by
  have h' := (lt_div_iff₀ (show 0 < a by linarith)).mp
    (lt_sub_iff_add_lt.mp ((lt_max_iff.mp h).resolve_left hc.not_gt))
  linarith

private lemma weight_submean {f : ℂ → ℂ} {x w t : ℂ} {a β B : ℝ} (ha : 1 ≤ a)
    (hβ : 0 < β) (hb : 0 < B) (hs : 0 < ‖t‖) (ht : ‖t‖ < 1)
    (hsmall : B * ‖t‖ ≤ min β (1 / 2)) (hw : 0 < height f w)
    (h : ‖four f w t - f w ^ 4‖ ≤ B * ‖t‖ ^ 3) (hv : 0 < weight f x a β w) :
    4 * weight f x a β w < weight f x a β (w + t) + weight f x a β (w - t) +
      weight f x a β (w + I * t) + weight f x a β (w - I * t) := by
  have hδ : B * ‖t‖ ^ 3 ≤ 1 / 2 := by
    apply le_trans _ (hsmall.trans (min_le_right ..))
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hs.le ht.le (by decide)) hb.le
  have hlog := log_four hw hδ h
  have he (u : ℂ) : ‖w + u - x‖ ^ 2 + ‖w - u - x‖ ^ 2 = 2 * (‖w - x‖ ^ 2 + ‖u‖ ^ 2) := by
    rw [show w + u - x = w - x + u by abel, sub_right_comm w u x,
      parallelogram_law_with_norm ℂ]
  have hi := he (I * t)
  rw [norm_mul, norm_I, one_mul] at hi
  have hl := mul_le_mul_of_nonneg_right (hsmall.trans (min_le_left ..)) (sq_nonneg ‖t‖)
  have hv' := (lt_max_iff.mp hv).resolve_left (lt_irrefl _)
  unfold weight
  rw [max_eq_right hv'.le]
  apply lt_of_lt_of_le _ (add_le_add (add_le_add (add_le_add (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
  have ha' : 0 < a := by linarith
  field_simp
  simp only [mul_comm t I]
  linarith [congrArg (β * ·) (he t), congrArg (β * ·) hi, mul_pos hβ (sq_pos_of_pos hs)]

private lemma mesh_size {x z : ℂ} (hne : z ≠ x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (t : ℂ), 0 < n ∧ 0 < ‖t‖ ∧ ‖t‖ < δ ∧ site x t (axis n) = z ∧
      n * ‖t‖ = dist z x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (dist z x / δ)
  have hpos := dist_pos.mpr hne
  have hn' : (0 : ℝ) < n := (div_pos hpos hδ).trans hn
  have hn0 : 0 < n := by exact_mod_cast hn'
  let t : ℂ := (z - x) / n
  have ht : ‖t‖ = dist z x / n := by rw [dist_eq_norm, norm_div, Complex.norm_natCast]
  refine ⟨n, t, hn0, ht.symm ▸ div_pos hpos hn', ?_, ?_, ?_⟩
  · rw [ht, div_lt_iff₀ hn', mul_comm]; exact (div_lt_iff₀ hδ).mp hn
  · simp only [site, axis, t, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
    rw [mul_div_cancel₀ _ (show (n : ℂ) ≠ 0 by exact_mod_cast hn0.ne'), add_sub_cancel]
  · rw [ht, mul_div_cancel₀ _ hn'.ne']

-- Choose the mesh only after fixing the working disk. The quadratic term gives strict
-- subharmonicity on the mesh and changes each normalized height by at most 1/12.
private lemma high_mesh {f : ℂ → ℂ} (hf : Differentiable ℂ f) {x z : ℂ} {a : ℝ}
    (ha : 1 ≤ a) (hx : height f x = a) (hz : 3 * a ≤ height f z) (Q : ℕ) :
    ∃ (n : ℕ) (t : ℂ) (v : Site → ℝ), 0 < n ∧ 0 < ‖t‖ ∧ n * ‖t‖ = dist z x ∧
      (∀ p, 0 ≤ v p) ∧ Submean v (Q * n) ∧ 1 / 2 ≤ v 0 ∧ 2 < v (axis n) ∧
      ∀ p ∈ box (Q * n), (2 < v p → 2 * a ≤ height f (site x t p)) ∧
        (0 < v p → ∀ w, dist w (site x t p) ≤ ‖t‖ → Real.exp (a / 3) ≤ ‖f w‖) := by
  have ha' : 0 < a := by linarith
  have hne : z ≠ x := by intro h; rw [h] at hz; linarith
  let R := 2 * Q * dist z x
  let β := 1 / (12 * (1 + R ^ 2))
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨B, hb, hB⟩ := four_bound hf x R
  have hu := (isCompact_closedBall x (R + 1)).uniformContinuousOn_of_continuous
    hf.continuous.continuousOn
  have he : 0 < Real.exp (5 / 12 * a) - Real.exp (a / 3) := by
    rw [sub_pos, Real.exp_lt_exp]; linarith
  obtain ⟨δ, hδ, hu'⟩ := Metric.uniformContinuousOn_iff.mp hu _ he
  obtain ⟨n, t, hn, ht, ht', htz, hdist⟩ := mesh_size hne
    (show 0 < min (min 1 δ) (min β (1 / 2) / B) by positivity)
  obtain ⟨ht1, htδ⟩ := lt_min_iff.mp (lt_min_iff.mp ht').1
  have hsmall : B * ‖t‖ ≤ min β (1 / 2) := by
    rw [mul_comm]; exact ((lt_div_iff₀ hb).mp (lt_min_iff.mp ht').2).le
  have hm (p) (hp : p ∈ box (Q * n)) : site x t p ∈ closedBall x R := by
    have hr : R = 2 * ((Q * n : ℕ) : ℝ) * ‖t‖ := by
      unfold R; rw [← hdist, Nat.cast_mul]; ring
    rw [hr]; exact site_mem x t hp
  have hpert (p) (hp : p ∈ box (Q * n)) : β * ‖site x t p - x‖ ^ 2 ≤ 1 / 12 := by
    have hr := mem_closedBall.mp (hm p hp)
    rw [dist_eq_norm] at hr
    unfold β
    field_simp
    nlinarith [norm_nonneg (site x t p - x)]
  let v := fun p => weight f x a β (site x t p)
  have high (p) (hp : p ∈ box (Q * n)) (h : 0 < v p) : 5 / 12 * a < height f (site x t p) := by
    simpa using weight_lt ha le_rfl (hpert p hp) h
  refine ⟨n, t, v, hn, ht, hdist, fun _ => le_max_left .., ?_, ?_, ?_, ?_⟩
  · intro p hp hv
    dsimp only [v]
    rw [site_right, site_left, site_up, site_down]
    exact weight_submean ha hβ hb ht ht1 hsmall (by linarith [high p hp hv])
      (hB _ (hm p hp) t ht1) hv
  · simp [v, site_zero, weight, hx, div_self ha'.ne']
    norm_num
  · dsimp only [v]
    rw [htz]
    apply lt_max_of_lt_right
    rw [lt_sub_iff_add_lt, lt_div_iff₀ ha']
    linarith [mul_nonneg hβ.le (sq_nonneg ‖z - x‖)]
  · intro p hp
    refine ⟨fun h => by linarith [weight_lt ha (by norm_num : (0 : ℝ) ≤ 2) (hpert p hp) h], ?_⟩
    intro h w hw
    have h1 := high p hp h
    have h2 := Real.exp_lt_exp.mpr h1
    rw [exp_height (by linarith)] at h2
    have h3 := mem_closedBall.mp (hm p hp)
    have h4 := hu' _ (mem_closedBall.mpr (show dist (site x t p) x ≤ R + 1 by linarith))
      w (mem_closedBall.mpr (by linarith [dist_triangle w (site x t p) x]))
      (by rw [dist_comm]; exact hw.trans_lt htδ)
    rw [dist_eq_norm] at h4
    linarith [norm_sub_norm_le (f (site x t p)) (f w)]

end Mesh

section Paths

open Set

private def UnitSpeed (γ : ℝ → ℂ) (b : ℝ) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ b → eVariationOn γ (Icc s t) = ENNReal.ofReal (t - s)

private lemma variation_line {γ : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, dist (γ u) (γ v) = dist u v) :
    eVariationOn γ (Icc s t) = ENNReal.ofReal (t - s) := by
  have hl : LipschitzOnWith 1 γ (Icc s t) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    simp [h x hx y hy]
  apply le_antisymm
  · simpa [eVariationOn_id_Icc] using hl.comp_eVariationOn_le (mapsTo_id (Icc s t))
  · have he := eVariationOn.edist_le γ (right_mem_Icc.mpr hst) (left_mem_Icc.mpr hst)
    rwa [edist_dist, h t (right_mem_Icc.mpr hst) s (left_mem_Icc.mpr hst), Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hst)] at he

private lemma speed_append {γ η : ℝ → ℂ} {b c : ℝ} (hu : UnitSpeed γ b)
    (he : EqOn η γ (Iic b)) (hl : ∀ u ∈ Icc b c, ∀ v ∈ Icc b c, dist (η u) (η v) = dist u v) :
    UnitSpeed η c := by
  intro s t hs hst ht
  have left (r) (hr : s ≤ r) (hb : r ≤ b) : eVariationOn η (Icc s r) = ENNReal.ofReal (r - s) :=
    (eVariationOn.eq_of_eqOn (he.mono (show Icc s r ⊆ Iic b from
      fun _ h => h.2.trans hb))).trans (hu _ _ hs hr hb)
  have right (r) (hr : b ≤ r) (hrt : r ≤ t) : eVariationOn η (Icc r t) = ENNReal.ofReal (t - r) :=
    variation_line hrt fun x hx y hy =>
      hl x ⟨hr.trans hx.1, hx.2.trans ht⟩ y ⟨hr.trans hy.1, hy.2.trans ht⟩
  rcases le_total t b with h | h
  · exact left t hst h
  rcases le_total b s with h' | h'
  · exact right s h' hst
  have hv := eVariationOn.Icc_add_Icc η h' h (mem_univ _)
  simp only [univ_inter] at hv
  rw [← hv, left b h' le_rfl, right b le_rfl h,
    ← ENNReal.ofReal_add (sub_nonneg.mpr h') (sub_nonneg.mpr h)]
  congr 1
  ring

private lemma append_segment {γ : ℝ → ℂ} {b l : ℝ} (hu : UnitSpeed γ b)
    {z : ℂ} (hz : dist z (γ b) = l) (hl : 0 < l) :
    ∃ η, UnitSpeed η (b + l) ∧ EqOn η γ (Iic b) ∧ η (b + l) = z ∧
      ∀ t ∈ Icc b (b + l), dist (η t) z ≤ l := by
  let line := fun t : ℝ => γ b + ((t - b) / l) • (z - γ b)
  let η := fun t => if t ≤ b then γ t else line t
  have eq : EqOn η γ (Iic b) := fun _ h => ite_eq_left h
  have right (t) (ht : b ≤ t) : η t = line t := by
    rcases ht.eq_or_lt with rfl | h
    · simp [η, line]
    · exact ite_eq_right h.not_ge
  have tip : η (b + l) = z := by rw [right _ (by linarith)]; simp [line, hl.ne']
  have iso (u) (hu : b ≤ u) (v) (hv : b ≤ v) : dist (η u) (η v) = dist u v := by
    rw [right u hu, right v hv, dist_eq_norm, Real.dist_eq]
    dsimp only [line]
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, ← dist_eq_norm z, hz, Real.norm_eq_abs,
      ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hl, div_mul_cancel₀ _ hl.ne']
  refine ⟨η, speed_append hu eq (fun u hu v hv => iso _ hu.1 _ hv.1), eq, tip, ?_⟩
  intro t ht
  rw [← tip, iso t ht.1 _ (by linarith), Real.dist_eq, abs_le]
  constructor <;> linarith [ht.1, ht.2]

private lemma append_walk {f : ℂ → ℂ} {γ : ℝ → ℂ} {b a : ℝ} {x t : ℂ} {v : Site → ℝ}
    {m l : ℕ} {p : Site}
    (hu : UnitSpeed γ b) (hx : γ b = x) (ht : 0 < ‖t‖) (h0 : Real.exp (a / 3) ≤ ‖f x‖)
    (hw : Walk v l p) (hl : l ≤ m)
    (h : ∀ q ∈ box m, 0 < v q → ∀ w, dist w (site x t q) ≤ ‖t‖ → Real.exp (a / 3) ≤ ‖f w‖) :
    ∃ η, UnitSpeed η (b + l * ‖t‖) ∧ EqOn η γ (Iic b) ∧ η (b + l * ‖t‖) = site x t p ∧
      ∀ u ∈ Icc b (b + l * ‖t‖), Real.exp (a / 3) ≤ ‖f (η u)‖ := by
  induction hw with
  | start =>
    simp only [Nat.cast_zero, zero_mul, add_zero, site_zero]
    exact ⟨γ, hu, fun _ _ => rfl, hx, by simpa [hx] using h0⟩
  | @step n p q walk adj pos ih =>
    obtain ⟨η, hs, he, hp, hh⟩ := ih (by omega)
    have hd := site_dist x t adj
    rw [← hp] at hd
    obtain ⟨η', hs', he', hq, hnear⟩ := append_segment hs hd ht
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have hb : b ≤ b + n * ‖t‖ := le_add_of_nonneg_right (by positivity)
    refine ⟨η', hs', (he'.mono (Iic_subset_Iic.mpr hb)).trans he, hq, ?_⟩
    intro u hu
    rcases le_total u (b + n * ‖t‖) with h' | h'
    · rw [he' h']; exact hh u ⟨hu.1, h'⟩
    · exact h q (adj.mem walk.mem hl) pos _ (hnear u ⟨h', hu.2⟩)

private lemma dist_of_speed {γ : ℝ → ℂ} {b : ℝ} (h : UnitSpeed γ b) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ b) : dist (γ t) (γ s) ≤ t - s := by
  have he := eVariationOn.edist_le γ (right_mem_Icc.mpr hst) (left_mem_Icc.mpr hst)
  rwa [edist_dist, h _ _ hs hst ht, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hst)] at he

private structure Prefix (f : ℂ → ℂ) where
  b : ℝ
  γ : ℝ → ℂ
  nonneg : 0 ≤ b
  speed : UnitSpeed γ b
  high : 1 ≤ height f (γ b)

variable {f : ℂ → ℂ}

private def Prefix.level (p : Prefix f) := height f (p.γ p.b)

private structure Extends (Q : ℕ) (p q : Prefix f) : Prop where
  longer : p.b ≤ q.b
  agrees : EqOn q.γ p.γ (Iic p.b)
  doubles : 2 * p.level ≤ q.level
  cost : ∀ z : ℂ, Real.exp (3 * p.level) ≤ ‖f z‖ → q.b ≤ p.b + Q * dist z (p.γ p.b)
  lower : ∀ t ∈ Icc p.b q.b, Real.exp (p.level / 3) ≤ ‖f (q.γ t)‖

private lemma exists_large (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) (C : ℝ) : ∃ x, C ≤ ‖f x‖ := by
  by_contra! h
  obtain ⟨c, hc⟩ := hf.exists_const_forall_eq_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨x, rfl⟩; exact (h x).le⟩)
  exact hn ⟨Polynomial.C c, by simpa using hc⟩

-- Choose the nearest point of the next superlevel set, so that the very same extension
-- satisfies the length bound for every candidate used later in Cauchy's estimate.
private lemma extension (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) :
    ∃ Q : ℕ, ∀ p : Prefix f, ∃ q, Extends Q p q := by
  obtain ⟨Q, _, hg⟩ := grid_growth
  refine ⟨Q, fun p => ?_⟩
  let x := p.γ p.b
  let a := p.level
  have ha : 1 ≤ a := p.high
  let S := {z | Real.exp (3 * a) ≤ ‖f z‖}
  have hc : IsClosed S := isClosed_le continuous_const hf.continuous.norm
  obtain ⟨z, hz, hd⟩ := hc.exists_infDist_eq_dist (exists_large hf hn _) x
  have hz' : 3 * a ≤ height f z := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hz)).mpr hz
  obtain ⟨n, t, v, hn0, ht, he, hv, hsub, h0, h1, hs⟩ := high_mesh hf ha (x := x) rfl hz' Q
  obtain ⟨l, u, walk, hl, hu⟩ := hg n hn0 v hv hsub h0 h1
  have hm : u ∈ box (Q * n) := by
    have := walk.mem
    simp only [in_box] at this ⊢
    omega
  have hx : Real.exp (a / 3) ≤ ‖f x‖ := by
    have h := exp_height (show 0 < height f x from lt_of_lt_of_le zero_lt_one ha)
    rw [← h, Real.exp_le_exp]; change a / 3 ≤ a; linarith
  obtain ⟨η, hη, heq, hend, hlow⟩ := append_walk p.speed (show p.γ p.b = x from rfl) ht hx
    walk hl (fun q hq => (hs q hq).2)
  have hhigh : 2 * a ≤ height f (η (p.b + l * ‖t‖)) := by rw [hend]; exact (hs u hm).1 hu
  have hle : p.b ≤ p.b + l * ‖t‖ := le_add_of_nonneg_right (by positivity)
  refine ⟨⟨_, η, p.nonneg.trans hle, hη, by linarith⟩, hle, heq, hhigh, ?_, hlow⟩
  intro w hw
  change p.b + l * ‖t‖ ≤ p.b + Q * dist w x
  have hd' : dist z x ≤ dist w x := by
    rw [dist_comm z, dist_comm w, ← hd]
    exact Metric.infDist_le_dist_of_mem (show w ∈ S from hw)
  apply add_le_add_right
  calc
    _ ≤ ((Q * n : ℕ) : ℝ) * ‖t‖ := by gcongr
    _ = Q * dist z x := by rw [Nat.cast_mul, mul_assoc, he]
    _ ≤ _ := by gcongr

private lemma chain (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) :
    ∃ (Q : ℕ) (P : ℕ → Prefix f), (P 0).b = 0 ∧ ∀ n, Extends Q (P n) (P (n + 1)) := by
  obtain ⟨x, hx⟩ := exists_large hf hn (Real.exp 1)
  have ha : 1 ≤ height f x := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hx)).mpr hx
  let p : Prefix f := ⟨0, fun _ => x, le_rfl, by
    intro s t hs hst ht
    obtain rfl : s = 0 := le_antisymm (hst.trans ht) hs
    obtain rfl : t = 0 := le_antisymm ht hst
    simp, ha⟩
  obtain ⟨Q, hQ⟩ := extension hf hn
  choose next hnext using hQ
  let P : ℕ → Prefix f := Nat.rec p (fun _ q => next q)
  exact ⟨Q, P, rfl, fun n => hnext (P n)⟩

end Paths

section Growth

open Complex Set

variable {f : ℂ → ℂ}

-- A single nonzero Taylor coefficient of sufficiently high order suffices for each ε.
private lemma nearby (hf : Differentiable ℂ f) (hn : IsTranscendental f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∃ z, ‖z‖ = Real.exp (ε * a) ∧ Real.exp (3 * a) ≤ ‖f z‖ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
  obtain ⟨m, hm, hmk⟩ := (infinite_support_wimanTaylorCoefficient f hf hn).exists_gt k
  have hc : 0 < ‖wimanTaylorCoefficient f m‖ := norm_pos_iff.mpr hm
  have hd : 0 < (m : ℝ) * ε - 3 := sub_pos.mpr ((div_lt_iff₀ hε).mp
    (hk.trans (by exact_mod_cast hmk)))
  have ht : Tendsto (fun a : ℝ => ((m : ℝ) * ε - 3) * a) atTop atTop :=
    Tendsto.const_mul_atTop hd tendsto_id
  filter_upwards [ht.eventually_ge_atTop (-Real.log ‖wimanTaylorCoefficient f m‖)] with a ha
  have hr := Real.exp_pos (ε * a)
  obtain ⟨z, hz, he, _⟩ := exists_mem_sphere_eq_wimanMaximumModulus f hf hr.le
  refine ⟨z, by simpa [Metric.mem_sphere] using hz, ?_⟩
  rw [← he]
  apply le_trans _ (wimanMaximumTerm_le_wimanMaximumModulus f hf hr)
  apply le_trans _ (wimanTerm_le_wimanMaximumTerm f hf _ m)
  rw [wimanTerm, abs_of_pos hr, ← Real.exp_nat_mul,
    ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp]
  linarith

private lemma escape {α : Type} {l : Filter α} {γ : α → ℂ} (hf : Continuous f)
    (h : Tendsto (fun t => ‖f (γ t)‖) l atTop) : Tendsto (fun t => ‖γ t‖) l atTop := by
  apply tendsto_atTop.2
  intro r
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hf.continuousOn
  filter_upwards [h.eventually_gt_atTop C] with t ht
  by_contra! h'
  exact ht.not_ge (hC _ (by simpa [Metric.mem_closedBall] using h'.le))

private structure Run (f : ℂ → ℂ) where
  Q : ℕ
  P : ℕ → Prefix f
  start : (P 0).b = 0
  step : ∀ n, Extends Q (P n) (P (n + 1))

variable (r : Run f)

private lemma Run.mono : Monotone (fun n => (r.P n).b) :=
  monotone_nat_of_le_succ fun n => (r.step n).longer

private lemma Run.agree {i j : ℕ} (h : i ≤ j) {t : ℝ} (ht : t ≤ (r.P i).b) :
    (r.P j).γ t = (r.P i).γ t := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hij ih => exact ((r.step j).agrees (ht.trans (r.mono hij))).trans ih

private lemma Run.level_top : Tendsto (fun n => (r.P n).level) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  have hh (i) : 1 ≤ (r.P i).level := (r.P i).high
  induction n with
  | zero => simpa using (zero_le_one.trans (hh 0))
  | succ n ih => push_cast; linarith [(r.step n).doubles, hh n]

private lemma Run.endpoint (n : ℕ) :
    ‖(r.P n).γ (r.P n).b‖ ≤ ‖(r.P 0).γ 0‖ + (r.P n).b := by
  have h := dist_of_speed (r.P n).speed le_rfl (r.P n).nonneg le_rfl
  rw [r.agree (Nat.zero_le n) (le_of_eq r.start.symm), sub_zero, dist_eq_norm] at h
  linarith [norm_sub_norm_le ((r.P n).γ (r.P n).b) ((r.P 0).γ 0)]

private lemma Run.time_top (hf : Continuous f) : Tendsto (fun n => (r.P n).b) atTop atTop := by
  have h : Tendsto (fun n => ‖f ((r.P n).γ (r.P n).b)‖) atTop atTop := by
    apply (Real.tendsto_exp_atTop.comp r.level_top).congr
    exact fun n => exp_height (zero_lt_one.trans_le (r.P n).high)
  apply tendsto_atTop.2
  intro R
  filter_upwards [(escape hf h).eventually_ge_atTop (‖(r.P 0).γ 0‖ + R)] with n hn
  linarith [r.endpoint n]

private lemma Run.path (hf : Continuous f) :
    ∃ γ : ℝ → ℂ, ∀ n, EqOn γ (r.P n).γ (Iic (r.P n).b) := by
  have ex (t : ℝ) : ∃ i, t ≤ (r.P i).b := ((r.time_top hf).eventually_ge_atTop t).exists
  choose i hi using ex
  refine ⟨fun t => (r.P (i t)).γ t, ?_⟩
  intro n t ht
  rcases le_total n (i t) with h | h
  · exact r.agree h ht
  · exact (r.agree h (hi t)).symm

-- Write Rₙ = exp(ε aₙ). The recurrence bₙ₊₁ ≤ bₙ + Q (Rₙ + |x₀| + bₙ) has
-- bₙ = O(Rₙ) since Rₙ₊₁ ≥ Rₙ². Thus eventually bₙ₊₁ ≤ Rₙ² as well.
private lemma Run.time_bound (hf : Differentiable ℂ f) (hn : IsTranscendental f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (r.P (n + 1)).b ≤ Real.exp (2 * ε * (r.P n).level) := by
  let R := fun n => Real.exp (ε * (r.P n).level)
  have ht : Tendsto R atTop atTop := Real.tendsto_exp_atTop.comp (r.level_top.const_mul_atTop hε)
  have hp (n) : 0 < R n := Real.exp_pos _
  have he (n) : R n ^ 2 = Real.exp (2 * ε * (r.P n).level) := by
    rw [mul_assoc, two_mul, Real.exp_add, sq]
  have grow (n) : R n ^ 2 ≤ R (n + 1) := by
    rw [he, mul_comm 2, mul_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (r.step n).doubles hε.le)
  let D := 1 + 3 * (r.Q : ℝ)
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((r.level_top.eventually (nearby hf hn hε)).and
    (ht.eventually_ge_atTop ‖(r.P 0).γ 0‖)).and (ht.eventually_ge_atTop D))
  have step (n) (h : N ≤ n) (C : ℝ) (hc : 1 ≤ C) (hC : (r.P n).b ≤ C * R n) :
      (r.P (n + 1)).b ≤ D * C * R n := by
    obtain ⟨⟨⟨z, hz, hfz⟩, hx⟩, _⟩ := hN n h
    have h1 : R n ≤ C * R n := le_mul_of_one_le_left (hp n).le hc
    have h2 : dist z ((r.P n).γ (r.P n).b) ≤ 3 * (C * R n) := by
      rw [dist_eq_norm]
      apply (norm_sub_le ..).trans
      change ‖z‖ = R n at hz
      linarith [r.endpoint n]
    apply ((r.step n).cost z hfz).trans
    unfold D
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r.Q : (0 : ℝ) ≤ r.Q)]
  let C := max 1 ((r.P N).b / R N)
  have hc : 1 ≤ C := le_max_left ..
  have bound (n) (h : N ≤ n) : (r.P n).b ≤ C * R n := by
    induction n, h using Nat.le_induction with
    | base => exact (div_le_iff₀ (hp N)).mp (le_max_right ..)
    | succ n h ih =>
      apply (step n h C hc ih).trans
      calc
        _ ≤ R n * C * R n := by gcongr; exact (hN n h).2
        _ = C * R n ^ 2 := by ring
        _ ≤ _ := by gcongr; exact grow n
  filter_upwards [eventually_ge_atTop N, ht.eventually_ge_atTop (D * C)] with n h h'
  rw [← he, sq]
  exact (step n h C hc (bound n h)).trans (mul_le_mul_of_nonneg_right h' (hp n).le)

private lemma Run.variation (hf : Continuous f) {γ : ℝ → ℂ}
    (hγ : ∀ n, EqOn γ (r.P n).γ (Iic (r.P n).b)) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    eVariationOn γ (Icc s t) = ENNReal.ofReal (t - s) := by
  obtain ⟨n, hn⟩ := ((r.time_top hf).eventually_ge_atTop t).exists
  rw [eVariationOn.eq_of_eqOn ((hγ n).mono (show Icc s t ⊆ Iic (r.P n).b from
    fun _ h => h.2.trans hn))]
  exact (r.P n).speed _ _ hs hst hn

private lemma Run.continuous (hf : Continuous f) {γ : ℝ → ℂ}
    (hγ : ∀ n, EqOn γ (r.P n).γ (Iic (r.P n).b)) : ContinuousOn γ (Ici 0) := by
  have hl : LipschitzOnWith 1 γ (Ici 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have bound (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : dist (γ v) (γ u) ≤ dist v u := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv)]
      exact dist_of_speed (b := v) (fun x y hx hxy _ => r.variation hf hγ x y hx hxy) hu huv le_rfl
    simp only [NNReal.coe_one, one_mul]
    rcases le_total s t with h | h
    · rw [dist_comm, dist_comm s]; exact bound s t hs h
    · exact bound t s ht h
  exact hl.continuousOn

private lemma Run.lower (hf : Continuous f) {γ : ℝ → ℂ}
    (hγ : ∀ n, EqOn γ (r.P n).γ (Iic (r.P n).b)) {N : ℕ} {t : ℝ} (ht : (r.P N).b ≤ t) :
    ∃ n ≥ N, t < (r.P (n + 1)).b ∧ Real.exp ((r.P n).level / 3) ≤ ‖f (γ t)‖ := by
  obtain ⟨n, hn, hl, hu⟩ := (r.time_top hf).exists_le_lt_succ ht
  refine ⟨n, hn, hu, ?_⟩
  rw [hγ (n + 1) hu.le]
  exact (r.step n).lower t ⟨hl, hu.le⟩

private lemma Run.tendsto_norm (hf : Continuous f) {γ : ℝ → ℂ}
    (hγ : ∀ n, EqOn γ (r.P n).γ (Iic (r.P n).b)) : Tendsto (fun t => ‖γ t‖) atTop atTop := by
  apply escape hf
  apply tendsto_atTop.2
  intro R
  obtain ⟨N, hN⟩ := eventually_atTop.1 (r.level_top.eventually_ge_atTop (3 * R))
  filter_upwards [eventually_ge_atTop (r.P N).b] with t ht
  obtain ⟨n, hn, _, h⟩ := r.lower hf hγ ht
  exact le_trans (by linarith [hN n hn, Real.add_one_le_exp ((r.P n).level / 3)]) h

private lemma Run.integrable (hf : Differentiable ℂ f) (hn : IsTranscendental f) {γ : ℝ → ℂ}
    (hγ : ∀ n, EqOn γ (r.P n).γ (Iic (r.P n).b)) (lam : ℝ) (hlam : 0 < lam) :
    IntegrableOn (fun t => ‖f (γ t)‖ ^ (-lam)) (Ici 0) := by
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < ‖f (γ t)‖ := by
    obtain ⟨_, _, _, h⟩ := r.lower hf.continuous hγ (r.start.trans_le ht)
    exact (Real.exp_pos _).trans_le h
  have hc : ContinuousOn (fun t => ‖f (γ t)‖ ^ (-lam)) (Ici 0) :=
    (hf.continuous.comp_continuousOn (r.continuous hf.continuous hγ)).norm.rpow_const
      (fun t ht => .inl (hp t ht).ne')
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (r.time_bound hf hn (show 0 < lam / 12 by positivity))
  let T := max 1 (r.P N).b
  have ht : 0 < T := zero_lt_one.trans_le (le_max_left ..)
  rw [← Icc_union_Ioi_eq_Ici ht.le, integrableOn_union]
  refine ⟨(hc.mono Icc_subset_Ici_self).integrableOn_Icc, ?_⟩
  have htail : ContinuousOn (fun t => ‖f (γ t)‖ ^ (-lam)) (Ioi T) :=
    hc.mono (fun _ h => ht.le.trans (le_of_lt h))
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht)
    (htail.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have ht0 : 0 < t := ht.trans ht'
  obtain ⟨n, hnn, hb, hm⟩ := r.lower hf.continuous hγ
    (show (r.P N).b ≤ t from (le_max_right ..).trans (le_of_lt ht'))
  have h1 := (Real.log_le_iff_le_exp ht0).mpr (hb.le.trans (hN n hnn))
  have h2 := (Real.le_log_iff_exp_le (hp t ht0.le)).mpr hm
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_def_of_pos (hp t ht0.le), Real.rpow_def_of_pos ht0, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right h2 hlam.le]

end Growth

@[expose] public section

/-!
Source: T. F. Bloom, Erdős Problems, Problem #515, https://www.erdosproblems.com/515 (status
PROVED). UnsolvedMath record UM-30006912 (`EP-515`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The path is parametrized by arc length (`γ : [0, ∞) → ℂ` with the variation of `γ` on `[s, t]` equal
to `t - s`), so the line integral is `∫₀^∞ |f(γ t)| ^ (-λ) dt`; any locally rectifiable path to `∞`
has such a parametrization. One path serves every `λ`.
-/

/-- Erdős Problem 515: for every entire `f` that is not a polynomial there is a locally rectifiable
path to `∞`, parametrized by arc length `γ : [0, ∞) → ℂ`, with
`∫_γ |f(z)| ^ (-λ) |dz| = ∫₀^∞ |f(γ t)| ^ (-λ) dt < ∞` for every `λ > 0`. -/
def pathWithFiniteReciprocalIntegrals : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) →
    ∃ γ : ℝ → ℂ,
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → eVariationOn γ (Set.Icc s t) = ENNReal.ofReal (t - s)) ∧
      Filter.Tendsto (fun t => ‖γ t‖) Filter.atTop Filter.atTop ∧
      ∀ lam : ℝ, 0 < lam →
        MeasureTheory.IntegrableOn (fun t => ‖f (γ t)‖ ^ (-lam)) (Set.Ici 0)

/--
**Lewis–Rossi–Weitsman theorem on paths with finite reciprocal integrals.**
For every entire function $f$ that is not a polynomial there is one path
$\gamma : [0, \infty) \to \mathbb{C}$, parametrized by arc length (the variation of $\gamma$ on
$[s, t]$ is $t - s$ whenever $0 \le s \le t$) and with $|\gamma(t)| \to \infty$ as $t \to \infty$,
such that $\int_0^\infty |f(\gamma(t))|^{-\lambda} \, dt < \infty$ for every $\lambda > 0$. The same
path serves every $\lambda$.

T. F. Bloom, *Erdős Problems*, Problem #515: Huber [Hu57], Zhang [Zh77],
Lewis, Rossi, and Weitsman [LRW84]. As recorded in Erdős Problems,
Problem #515, the general case is due to Lewis, Rossi and Weitsman (1984, Ark. Mat.).

Source: T. F. Bloom, *Erdős Problems*, Problem #515, <https://www.erdosproblems.com/515>; J. Lewis,
J. Rossi and A. Weitsman, On the growth of subharmonic functions along paths, Ark. Mat. 22 (1984),
109–119, <https://doi.org/10.1007/BF02384375>.
-/
public theorem pathWithFiniteReciprocalIntegrals_holds : pathWithFiniteReciprocalIntegrals := by
  intro f hf hn
  obtain ⟨Q, P, h0, hs⟩ := chain hf hn
  let r : Run f := ⟨Q, P, h0, hs⟩
  obtain ⟨γ, hγ⟩ := r.path hf.continuous
  exact ⟨γ, r.variation hf.continuous hγ, r.tendsto_norm hf.continuous hγ, r.integrable hf hn hγ⟩

end

end MathlibExt.Analysis.EntireFunctionReciprocalPathIntegralErdosProblem515Wanted
