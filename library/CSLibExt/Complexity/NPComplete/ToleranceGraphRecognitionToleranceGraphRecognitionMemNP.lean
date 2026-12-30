/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Basic.Real.Basic

import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# TOLERANCE GRAPH RECOGNITION belongs to NP

The definitions in `MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition` describe
real tolerance representations of graphs given by edge lists and their bitstring decision problem.

`MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition.toleranceGraphRecognition_mem_NP`
proves membership in NP. A finite system of linear comparisons gives a short rational
representation, whose denominators can be cleared. Every yes-instance has a certificate listing integer coordinates only
for vertices incident to an edge. The verifier checks edge coverage and every pair of listed
vertices using polynomial-time decoding, list scans, comparisons, and binary addition.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition

open scoped Matrix

/-- An instance: vertex count `n` (vertices `0, …, n - 1`) and edge list. -/
abbrev ToleranceGraphRecognitionInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : ToleranceGraphRecognitionInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- Well-formedness of an instance: the edge list describes a simple graph on `0, …, n - 1` (no
duplicate edges in either orientation, no self-loops, endpoints in range). -/
def WellFormed (i : ToleranceGraphRecognitionInstance) : Prop :=
  i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2

/-- The length of the intersection of the intervals `[a, b]` and `[c, d]` (`0` if they are
disjoint). -/
noncomputable def overlap (a b c d : ℝ) : ℝ := max 0 (min b d - max a c)

/-- `(l, r, t)` is a tolerance representation of `G`: vertex `v` has the closed interval
`[l v, r v]` and the positive tolerance `t v`, and two distinct vertices are adjacent if and
only if their intervals intersect in length at least the smaller of their tolerances. -/
def IsToleranceRepresentation {V : Type*} (G : SimpleGraph V) (l r t : V → ℝ) : Prop :=
  (∀ v, l v ≤ r v ∧ 0 < t v) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ min (t u) (t v) ≤ overlap (l u) (r u) (l v) (r v))

/-- The graph of the instance is a tolerance graph. -/
def ToleranceGraphRecognitionFeasible (i : ToleranceGraphRecognitionInstance) : Prop :=
  ∃ l r t : Fin i.1 → ℝ, IsToleranceRepresentation (Graph i) l r t

open Classical in
/-- TOLERANCE GRAPH RECOGNITION as a decision problem over bitstrings. -/
noncomputable def toleranceGraphRecognitionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ToleranceGraphRecognitionInstance) x with
  | some i => decide (WellFormed i ∧ ToleranceGraphRecognitionFeasible i)
  | none => false

private theorem overlap_ge_iff {a b c d t : ℝ} (ht : 0 < t) :
    t ≤ overlap a b c d ↔ t + a ≤ b ∧ t + c ≤ b ∧ t + a ≤ d ∧ t + c ≤ d := by
  unfold overlap
  rw [le_max_iff]
  have h : ¬ t ≤ 0 := not_le.mpr ht
  simp only [h, false_or, le_sub_iff_add_le, le_min_iff, add_max, max_le_iff, and_assoc]

private theorem tolerance_test {a b c d s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    min s t ≤ overlap a b c d ↔
      (s + a ≤ b ∧ s + c ≤ b ∧ s + a ≤ d ∧ s + c ≤ d) ∨
      (t + a ≤ b ∧ t + c ≤ b ∧ t + a ≤ d ∧ t + c ≤ d) := by
  rw [min_le_iff, overlap_ge_iff hs, overlap_ge_iff ht]

private abbrev Comparison (ι : Type) := ι × ι × ι × ι

private def difference {ι : Type} {R : Type} [Ring R] (v : ι → R)
    (r : Comparison ι) : R := v r.2.2.1 + v r.2.2.2 - v r.1 - v r.2.1

private def coefficient {ι : Type} [DecidableEq ι] (r : Comparison ι) (j : ι) : ℤ :=
  (if j = r.2.2.1 then 1 else 0) + (if j = r.2.2.2 then 1 else 0) -
    (if j = r.1 then 1 else 0) - (if j = r.2.1 then 1 else 0)

private theorem coefficient_sum {ι R : Type} [Fintype ι] [DecidableEq ι]
    [Field R] (v : ι → R) (r : Comparison ι) :
    (∑ j, (coefficient r j : R) * v j) = difference v r := by
  simp [coefficient, difference, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

private theorem short_additive_model {ι : Type} [Fintype ι]
    (x : ι → ℝ) (z : ι) (hx : ∀ i, 0 ≤ x i) (hz : x z = 0) :
    ∃ q : ι → ℚ, (∀ i, 0 ≤ q i) ∧ q z = 0 ∧
      (∀ a b c d, x a + x b ≤ x c + x d ↔ q a + q b ≤ q c + q d) ∧
      ∀ i, (q i).num.natAbs.size ≤
          (Fintype.card ι + 2 * (Fintype.card ι ^ 4 + 1) + 5) ^ 2 ∧
        (q i).den.size ≤ (Fintype.card ι + 2 * (Fintype.card ι ^ 4 + 1) + 5) ^ 2 := by
  classical
  let Rows := Option (Comparison ι)
  let neg (r : Comparison ι) : Prop := difference x r < 0
  let scale : ℝ := 1 + ∑ r : Comparison ι, if neg r then (-difference x r)⁻¹ else 0
  have hnonneg (r : Comparison ι) : 0 ≤ if neg r then (-difference x r)⁻¹ else 0 := by
    split_ifs with hr
    · exact inv_nonneg.mpr (neg_pos.mpr hr).le
    · exact le_rfl
  have hscale : 0 < scale := by
    have hsum : 0 ≤ ∑ r : Comparison ι, if neg r then (-difference x r)⁻¹ else 0 :=
      Finset.sum_nonneg fun r _ => hnonneg r
    dsimp [scale]
    linarith
  have hmargin (r : Comparison ι) (hr : neg r) : 1 ≤ scale * (-difference x r) := by
    have hd : 0 < -difference x r := neg_pos.mpr hr
    have hsum : (-difference x r)⁻¹ ≤
        ∑ s : Comparison ι, if neg s then (-difference x s)⁻¹ else 0 := by
      simpa only [hr, ↓reduceIte] using
        (Finset.single_le_sum
          (f := fun s : Comparison ι => if neg s then (-difference x s)⁻¹ else 0)
          (fun s _ => hnonneg s) (Finset.mem_univ r))
    have hle : (-difference x r)⁻¹ ≤ scale := by dsimp [scale]; linarith
    have := mul_le_mul_of_nonneg_right hle hd.le
    simpa only [inv_mul_cancel₀ hd.ne'] using this
  let A : Matrix Rows (ι ⊕ Rows) ℤ := fun r j => match r, j with
    | none, Sum.inl i => if i = z then 1 else 0
    | none, Sum.inr _ => 0
    | some r, Sum.inl i => if neg r then -coefficient r i else coefficient r i
    | some r, Sum.inr s => if s = some r then -1 else 0
  let rhs : Rows → ℤ := fun r => match r with
    | none => 0
    | some r => if neg r then 1 else 0
  let v : ι ⊕ Rows → ℝ := Sum.elim (fun i => scale * x i) fun r => match r with
    | none => 0
    | some r => if neg r then scale * (-difference x r) - 1 else scale * difference x r
  have hv : 0 ≤ v := by
    rintro (i | r)
    · exact mul_nonneg hscale.le (hx i)
    · cases r with
      | none => exact le_rfl
      | some r =>
          dsimp [v]
          split_ifs with hr
          · exact sub_nonneg.mpr (hmargin r hr)
          · exact mul_nonneg hscale.le (le_of_not_gt hr)
  have scale_difference (r : Comparison ι) :
      difference (fun i => scale * x i) r = scale * difference x r := by
    dsimp [difference]
    ring
  have hAv : (A.map (Int.cast : ℤ → ℝ)) *ᵥ v = fun r => (rhs r : ℝ) := by
    funext r
    change (∑ j, (A r j : ℝ) * v j) = _
    rw [Fintype.sum_sum_type]
    cases r with
    | none => simp [A, v, rhs, hz]
    | some r =>
        by_cases hr : neg r
        · simp only [A, hr, ↓reduceIte, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
            v, Sum.elim_inl]
          rw [coefficient_sum, scale_difference]
          simp [rhs, hr]
        · simp only [A, hr, ↓reduceIte, v, Sum.elim_inl]
          rw [coefficient_sum, scale_difference]
          simp [rhs, hr]
  have hA : ∀ r j, |A r j| ≤ 2 ^ 3 := by
    intro r j
    rcases j with i | s
    · cases r <;> simp only [A, coefficient] <;> split_ifs <;> norm_num
    · cases r with
      | none => norm_num [A]
      | some r => dsimp [A]; split_ifs <;> norm_num
  have hb : ∀ r, |rhs r| ≤ 2 ^ 3 := by
    intro r
    cases r with
    | none => norm_num [rhs]
    | some r => dsimp [rhs]; split_ifs <;> norm_num
  obtain ⟨u, hu, hAu, hsize⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le A rhs 3 hA hb hv hAv
  have hrow (r : Comparison ι) :
      (if neg r then -difference (fun i => u (.inl i)) r
        else difference (fun i => u (.inl i)) r) - u (.inr (some r)) = rhs (some r) := by
    have he := congrFun hAu (some r)
    change (∑ j, (A (some r) j : ℚ) * u j) = _ at he
    rw [Fintype.sum_sum_type] at he
    by_cases hr : neg r
    · simp only [A, hr, ↓reduceIte, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at he ⊢
      rw [coefficient_sum] at he
      simpa [sub_eq_add_neg] using he
    · simp only [A, hr, ↓reduceIte] at he ⊢
      rw [coefficient_sum] at he
      simpa [sub_eq_add_neg] using he
  refine ⟨fun i => u (.inl i), fun i => hu (.inl i), ?_, ?_, ?_⟩
  · have he := congrFun hAu none
    change (∑ j, (A none j : ℚ) * u j) = _ at he
    rw [Fintype.sum_sum_type] at he
    simpa [A, rhs] using he
  · intro a b c d
    let r : Comparison ι := (a, b, c, d)
    have he := hrow r
    have hs : (0 : ℚ) ≤ u (.inr (some (a, b, c, d))) := hu (.inr (some r))
    by_cases hr : neg r
    · simp only [hr, ↓reduceIte] at he
      have hxlt : x c + x d < x a + x b := by
        have hr' : x c + x d - x a - x b < 0 := hr
        linarith
      have hq : u (.inl c) + u (.inl d) < u (.inl a) + u (.inl b) := by
        simp only [rhs, hr, ↓reduceIte] at he
        dsimp [difference, r] at he
        linarith
      exact iff_of_false (not_le.mpr hxlt) (not_le.mpr hq)
    · simp only [hr, ↓reduceIte] at he
      have hxle : x a + x b ≤ x c + x d := by
        have := le_of_not_gt hr
        dsimp [neg, difference, r] at this
        linarith
      have hq : u (.inl a) + u (.inl b) ≤ u (.inl c) + u (.inl d) := by
        simp only [rhs, hr, ↓reduceIte] at he
        dsimp [difference, r] at he
        linarith
      exact iff_of_true hxle hq
  · intro i
    have hcard : Fintype.card (ι ⊕ Rows) + Fintype.card Rows + 3 + 2 =
        Fintype.card ι + 2 * (Fintype.card ι ^ 4 + 1) + 5 := by
      simp only [Rows, Comparison, Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
      ring
    simpa only [hcard] using hsize (.inl i)

private theorem clear_model {ι : Type} [Fintype ι] (q : ι → ℚ) (K : ℕ)
    (hq : ∀ i, 0 ≤ q i) (hsize : ∀ i, (q i).num.natAbs.size ≤ K ∧ (q i).den.size ≤ K) :
    ∃ v : ι → ℕ, (∀ i, v i = 0 ↔ q i = 0) ∧
      (∀ a b c d, v a + v b ≤ v c + v d ↔ q a + q b ≤ q c + q d) ∧
      ∀ i, (v i).size ≤ (Fintype.card ι + 1) * K + 1 := by
  classical
  let D : ℚ := ∏ i, ((q i).den : ℚ)
  let N : ι → ℕ := fun i => (q i).num.natAbs * ∏ j ∈ Finset.univ.erase i, (q j).den
  have hD : 0 < D := Finset.prod_pos fun i _ => by exact_mod_cast (q i).den_pos
  have hcast (i : ι) : (N i : ℚ) = D * q i := by
    have hn : ((q i).num.natAbs : ℚ) = ((q i).num : ℚ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs,
        abs_of_nonneg (Rat.num_nonneg.mpr (hq i))]
    dsimp [N, D]
    rw [Nat.cast_mul, Nat.cast_prod, hn,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨N, ?_, ?_, ?_⟩
  · intro i
    rw [← Nat.cast_eq_zero (R := ℚ), hcast, mul_eq_zero]
    simp [hD.ne']
  · intro a b c d
    have he : (N a + N b : ℚ) = D * (q a + q b) := by
      rw [hcast, hcast, mul_add]
    have he' : (N c + N d : ℚ) = D * (q c + q d) := by
      rw [hcast, hcast, mul_add]
    exact_mod_cast (by rw [he, he']; constructor <;> intro h <;> nlinarith :
      (N a + N b : ℚ) ≤ N c + N d ↔ q a + q b ≤ q c + q d)
  · intro i
    have hnum : (q i).num.natAbs ≤ 2 ^ K := (Nat.size_le.mp (hsize i).1).le
    have hden : ∀ j, (q j).den ≤ 2 ^ K := fun j => (Nat.size_le.mp (hsize j).2).le
    have hp : (∏ j ∈ Finset.univ.erase i, (q j).den) ≤ 2 ^ (Fintype.card ι * K) := by
      calc (∏ j ∈ Finset.univ.erase i, (q j).den) ≤
          ∏ _j ∈ Finset.univ.erase i, 2 ^ K := Finset.prod_le_prod fun j _ => hden j
        _ = 2 ^ ((Finset.univ.erase i).card * K) := by rw [Finset.prod_const, ← pow_mul, mul_comm]
        _ ≤ 2 ^ (Fintype.card ι * K) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right K (by
            simpa only [Finset.card_univ] using
              (Finset.card_erase_le (s := Finset.univ) (a := i))))
    apply Nat.size_le.mpr
    calc N i ≤ 2 ^ K * 2 ^ (Fintype.card ι * K) := Nat.mul_le_mul hnum hp
      _ = 2 ^ ((Fintype.card ι + 1) * K) := by rw [← pow_add]; congr 1; ring
      _ < 2 ^ ((Fintype.card ι + 1) * K + 1) := Nat.pow_lt_pow_succ (by decide)

private theorem integer_representation {V : Type} [Fintype V] (G : SimpleGraph V)
    {l r t : V → ℝ} (h : IsToleranceRepresentation G l r t) :
    ∃ a b s : V → ℕ, IsToleranceRepresentation G (fun v => (a v : ℝ))
        (fun v => (b v : ℝ)) (fun v => (s v : ℝ)) ∧
      ∀ v, (a v).size ≤ (3 * Fintype.card V + 2) *
          (3 * Fintype.card V + 1 + 2 * ((3 * Fintype.card V + 1) ^ 4 + 1) + 5) ^ 2 + 1 ∧
        (b v).size ≤ (3 * Fintype.card V + 2) *
          (3 * Fintype.card V + 1 + 2 * ((3 * Fintype.card V + 1) ^ 4 + 1) + 5) ^ 2 + 1 ∧
        (s v).size ≤ (3 * Fintype.card V + 2) *
          (3 * Fintype.card V + 1 + 2 * ((3 * Fintype.card V + 1) ^ 4 + 1) + 5) ^ 2 + 1 := by
  classical
  let C : ℝ := ∑ v, |l v|
  have hC (v : V) : -l v ≤ C := by
    dsimp [C]
    exact (neg_le_abs (l v)).trans
      (Finset.single_le_sum (fun w _ => abs_nonneg (l w)) (Finset.mem_univ v))
  let I := Option (Fin 3 × V)
  let x : I → ℝ := fun i => match i with
    | none => 0
    | some (k, v) => if k = 0 then l v + C else if k = 1 then r v + C else t v
  have hx : ∀ i, 0 ≤ x i := by
    rintro (_ | ⟨k, v⟩)
    · exact le_rfl
    · dsimp [x]
      split_ifs with h0 h1
      · linarith [hC v]
      · linarith [hC v, (h.1 v).1]
      · exact (h.1 v).2.le
  obtain ⟨q, hq, hq0, hc, hsize⟩ := short_additive_model x none hx rfl
  obtain ⟨N, hN0, hN, hNsize⟩ := clear_model q _ hq hsize
  have hzero : N none = 0 := (hN0 none).mpr hq0
  have hcomp (a b c d : I) : x a + x b ≤ x c + x d ↔ N a + N b ≤ N c + N d :=
    (hc a b c d).trans (hN a b c d).symm
  let a : V → ℕ := fun v => N (some (0, v))
  let b : V → ℕ := fun v => N (some (1, v))
  let s : V → ℕ := fun v => N (some (2, v))
  have hab (v : V) : a v ≤ b v := by
    have he := (hcomp (some (0, v)) none (some (1, v)) none).mp
      (by simpa [x] using (h.1 v).1)
    simpa [a, b, hzero] using he
  have hs (v : V) : 0 < s v := by
    have ht : ¬ x (some (2, v)) + x none ≤ x none + x none := by
      simpa [x] using (not_le.mpr (h.1 v).2)
    have hn := mt (hcomp (some (2, v)) none none none).mpr ht
    exact Nat.pos_of_ne_zero (by simpa [s, hzero] using hn)
  have he (v w u : V) : t v + l w ≤ r u ↔ s v + a w ≤ b u := by
    have hc := hcomp (some (2, v)) (some (0, w)) (some (1, u)) none
    change t v + l w ≤ r u ↔ N (some (2, v)) + N (some (0, w)) ≤ N (some (1, u))
    norm_num [x, hzero] at hc
    simpa only [← add_assoc, add_le_add_iff_right] using hc
  refine ⟨a, b, s, ⟨?_, ?_⟩, ?_⟩
  · intro v
    change (a v : ℝ) ≤ (b v : ℝ) ∧ 0 < (s v : ℝ)
    exact ⟨Nat.cast_le.mpr (hab v), Nat.cast_pos.mpr (hs v)⟩
  · intro v w hvw
    rw [h.2 v w hvw, tolerance_test (h.1 v).2 (h.1 w).2,
      tolerance_test (by change (0 : ℝ) < (s v : ℝ); exact Nat.cast_pos.mpr (hs v))
        (by change (0 : ℝ) < (s w : ℝ); exact Nat.cast_pos.mpr (hs w))]
    simp only [he v v v, he v w v, he v v w, he v w w,
      he w v v, he w w v, he w v w, he w w w]
    norm_cast
  · intro v
    refine ⟨?_, ?_, ?_⟩
    all_goals simpa [I, Fintype.card_option, Fintype.card_prod] using hNsize (some (_, v))

open GraphColoring.Verification (Rec)

private def enough (a b : Rec) (t : ℕ) : Bool :=
  decide (t + a.2.1 ≤ a.2.2.1) && decide (t + b.2.1 ≤ a.2.2.1) &&
    decide (t + a.2.1 ≤ b.2.2.1) && decide (t + b.2.1 ≤ b.2.2.1)

private def related (a b : Rec) : Bool := enough a b a.2.2.2 || enough a b b.2.2.2

private def edge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private def compatible (E : List (ℕ × ℕ)) (a b : Rec) : Bool :=
  a.1 == b.1 || (edge E a.1 b.1 == related a b)

private def good (a : Rec) : Bool := decide (a.2.1 ≤ a.2.2.1) && decide (0 < a.2.2.2)

private def covered (R : List Rec) (e : ℕ × ℕ) : Bool :=
  R.any (fun a => a.1 == e.1) && R.any (fun a => a.1 == e.2)

private def check (E : List (ℕ × ℕ)) (R : List Rec) : Bool :=
  E.all (covered R) && R.all fun a => good a && R.all (compatible E a)

private theorem related_iff (a b : Rec) (ha : 0 < a.2.2.2) (hb : 0 < b.2.2.2) :
    related a b = true ↔
      min (a.2.2.2 : ℝ) (b.2.2.2 : ℝ) ≤ overlap a.2.1 a.2.2.1 b.2.1 b.2.2.1 := by
  rw [tolerance_test (by exact_mod_cast ha) (by exact_mod_cast hb)]
  simp only [related, enough, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  norm_cast

private theorem edge_iff (E : List (ℕ × ℕ)) (u v : ℕ) :
    edge E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [edge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (he | he)
    · exact ⟨(u, v), he, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), he, Or.inr ⟨rfl, rfl⟩⟩

private theorem zero_overlap (a b : ℝ) : overlap a b 0 0 = 0 := by
  unfold overlap
  exact max_eq_left (by linarith [min_le_right b (0 : ℝ), le_max_right a (0 : ℝ)])

private theorem zero_overlap_left (a b : ℝ) : overlap 0 0 a b = 0 := by
  simpa only [overlap, min_comm, max_comm] using zero_overlap a b

private theorem check_sound {i : ToleranceGraphRecognitionInstance} {R : List Rec}
    (h : check i.2 R = true) : ToleranceGraphRecognitionFeasible i := by
  classical
  have hh : i.2.all (covered R) = true ∧
      R.all (fun a => good a && R.all (compatible i.2 a)) = true := by
    simpa only [check, Bool.and_eq_true] using h
  have hc : ∀ e ∈ i.2, (∃ a ∈ R, a.1 = e.1) ∧ (∃ a ∈ R, a.1 = e.2) := by
    simpa only [List.all_eq_true, covered, Bool.and_eq_true, List.any_eq_true,
      beq_iff_eq] using hh.1
  have hp : ∀ a ∈ R, (a.2.1 ≤ a.2.2.1 ∧ 0 < a.2.2.2) ∧
      ∀ b ∈ R, a.1 = b.1 ∨ edge i.2 a.1 b.1 = related a b := by
    simpa only [List.all_eq_true, Bool.and_eq_true, good, decide_eq_true_eq,
      compatible, Bool.or_eq_true, beq_iff_eq] using hh.2
  let seen (v : Fin i.1) : Prop := ∃ a ∈ R, a.1 = v.val
  let a (v : Fin i.1) : ℝ := if h : seen v then h.choose.2.1 else 0
  let b (v : Fin i.1) : ℝ := if h : seen v then h.choose.2.2.1 else 0
  let t (v : Fin i.1) : ℝ := if h : seen v then h.choose.2.2.2 else 1
  have ht (v : Fin i.1) : a v ≤ b v ∧ 0 < t v := by
    dsimp [a, b, t]
    split_ifs with hv
    · have he := (hp _ hv.choose_spec.1).1
      exact ⟨by exact_mod_cast he.1, by exact_mod_cast he.2⟩
    · norm_num
  have hadj (u v : Fin i.1) (ha : (Graph i).Adj u v) : seen u ∧ seen v := by
    rcases ha.2 with he | he
    · exact ⟨hc _ he |>.1, hc _ he |>.2⟩
    · exact ⟨hc _ he |>.2, hc _ he |>.1⟩
  refine ⟨a, b, t, ht, ?_⟩
  intro u v huv
  by_cases hu : seen u <;> by_cases hv : seen v
  · have hne : hu.choose.1 ≠ hv.choose.1 := by
      rw [hu.choose_spec.2, hv.choose_spec.2]
      exact fun he => huv (Fin.ext he)
    have he := ((hp _ hu.choose_spec.1).2 _ hv.choose_spec.1).resolve_left hne
    have hr := related_iff hu.choose hv.choose (hp _ hu.choose_spec.1).1.2
      (hp _ hv.choose_spec.1).1.2
    have heq : (Graph i).Adj u v ↔ edge i.2 hu.choose.1 hv.choose.1 = true := by
      rw [edge_iff, hu.choose_spec.2, hv.choose_spec.2]
      change (u ≠ v ∧ _) ↔ _
      exact and_iff_right huv
    rw [heq, he, hr]
    simp only [a, b, t, hu, hv, ↓reduceDIte]
  · have hn : ¬ (Graph i).Adj u v := fun ha => hv (hadj u v ha).2
    have ho : overlap (a u) (b u) (a v) (b v) = 0 := by
      simpa only [a, b, hv, ↓reduceDIte] using zero_overlap (a u) (b u)
    rw [ho]
    exact iff_of_false hn (not_le.mpr (lt_min (ht u).2 (ht v).2))
  · have hn : ¬ (Graph i).Adj u v := fun ha => hu (hadj u v ha).1
    have ho : overlap (a u) (b u) (a v) (b v) = 0 := by
      simpa only [a, b, hu, ↓reduceDIte] using zero_overlap_left (a v) (b v)
    rw [ho]
    exact iff_of_false hn (not_le.mpr (lt_min (ht u).2 (ht v).2))
  · have hn : ¬ (Graph i).Adj u v := fun ha => hu (hadj u v ha).1
    have ho : overlap (a u) (b u) (a v) (b v) = 0 := by
      simp [a, b, hu, hv, zero_overlap]
    rw [ho]
    exact iff_of_false hn (not_le.mpr (lt_min (ht u).2 (ht v).2))

private def budget (k : ℕ) : ℕ :=
  (3 * k + 2) * (3 * k + 1 + 2 * ((3 * k + 1) ^ 4 + 1) + 5) ^ 2 + 1

private theorem check_complete {i : ToleranceGraphRecognitionInstance} (hw : WellFormed i)
    (hf : ToleranceGraphRecognitionFeasible i) :
    ∃ R : List Rec, check i.2 R = true ∧ R.length ≤ 2 * i.2.length ∧
      ∀ a ∈ R, a.1 < i.1 ∧ a.2.1.size ≤ budget (2 * i.2.length) ∧
        a.2.2.1.size ≤ budget (2 * i.2.length) ∧ a.2.2.2.size ≤ budget (2 * i.2.length) := by
  classical
  obtain ⟨l, r, t, h⟩ := hf
  let verts : List (Fin i.1) := i.2.attach.flatMap fun e =>
    [⟨e.val.1, (hw.2 e.val e.property).1⟩, ⟨e.val.2, (hw.2 e.val e.property).2.1⟩]
  let S : Finset (Fin i.1) := verts.toFinset
  let G : SimpleGraph S := (Graph i).comap Subtype.val
  have hG : IsToleranceRepresentation G (fun v => l v.val) (fun v => r v.val)
      (fun v => t v.val) := by
    refine ⟨fun v => h.1 v.val, fun u v huv => ?_⟩
    exact h.2 u.val v.val (fun he => huv (Subtype.ext he))
  obtain ⟨a, b, s, hrep, hsz⟩ := integer_representation G hG
  have hlength : verts.length = 2 * i.2.length := by
    simp [verts, List.length_flatMap, mul_comm]
  have hcard : Fintype.card S ≤ 2 * i.2.length := by
    rw [Fintype.card_coe]
    exact (List.toFinset_card_le verts).trans hlength.le
  have hbudget : budget (Fintype.card S) ≤ budget (2 * i.2.length) := by
    unfold budget
    gcongr
  let toS (v : {v // v ∈ verts}) : S := ⟨v.val, List.mem_toFinset.mpr v.property⟩
  let row (v : {v // v ∈ verts}) : Rec := (v.val.val, a (toS v), b (toS v), s (toS v))
  let R : List Rec := verts.attach.map row
  have hends (e : ℕ × ℕ) (he : e ∈ i.2) :
      (⟨e.1, (hw.2 e he).1⟩ : Fin i.1) ∈ verts ∧
        (⟨e.2, (hw.2 e he).2.1⟩ : Fin i.1) ∈ verts := by
    constructor <;> apply List.mem_flatMap.mpr <;>
      exact ⟨⟨e, he⟩, List.mem_attach _ _, by simp⟩
  refine ⟨R, ?_, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro e he
      obtain ⟨hu, hv⟩ := hends e he
      simp only [covered, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
      constructor
      · exact ⟨row ⟨_, hu⟩, List.mem_map.mpr ⟨⟨_, hu⟩, List.mem_attach _ _, rfl⟩, rfl⟩
      · exact ⟨row ⟨_, hv⟩, List.mem_map.mpr ⟨⟨_, hv⟩, List.mem_attach _ _, rfl⟩, rfl⟩
    · rintro x hx
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
      constructor
      · simp only [good, row, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.cast_le.mp (hrep.1 (toS v)).1, Nat.cast_pos.mp (hrep.1 (toS v)).2⟩
      · rintro y hy
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp hy
        rw [compatible, Bool.or_eq_true, beq_iff_eq]
        by_cases he : v.val = w.val
        · exact Or.inl (congrArg Fin.val he)
        · refine Or.inr ?_
          have hn : toS v ≠ toS w := fun h => he (congrArg (fun x : S => x.val) h)
          change (edge i.2 v.val.val w.val.val == related (row v) (row w)) = true
          have heq : edge i.2 v.val.val w.val.val = related (row v) (row w) := by
            rw [Bool.eq_iff_iff, edge_iff,
              related_iff _ _ (Nat.cast_pos.mp (hrep.1 (toS v)).2)
                (Nat.cast_pos.mp (hrep.1 (toS w)).2)]
            have hh := hrep.2 (toS v) (toS w) hn
            change (v.val ≠ w.val ∧ ((v.val.val, w.val.val) ∈ i.2 ∨
              (w.val.val, v.val.val) ∈ i.2)) ↔ _ at hh
            simpa only [ne_eq, he, not_false_eq_true, true_and, row, toS] using hh
          rw [heq]
          cases related (row v) (row w) <;> rfl
  · simpa only [R, List.length_map, List.length_attach, hlength] using le_refl (2 * i.2.length)
  · rintro x hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨v.val.isLt, (hsz (toS v)).1.trans hbudget,
      (hsz (toS v)).2.1.trans hbudget, (hsz (toS v)).2.2.trans hbudget⟩

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

private def readRow (x : List Bool) : Rec :=
  let lr := afterFrame x
  let rt := afterFrame lr
  (decodeNat (firstFrame x), decodeNat (firstFrame lr),
    decodeNat (firstFrame rt), decodeNat (afterFrame rt))

private def edgeRaw (p e : List Bool) : Bool :=
  let u := decodeNat (firstFrame p)
  let v := decodeNat (afterFrame p)
  let a := decodeNat (firstFrame e)
  let b := decodeNat (afterFrame e)
  (u == a && v == b) || (u == b && v == a)

private def keyRaw (v x : List Bool) : Bool :=
  decodeNat v == (readRow x).1

private def coverRaw (R e : List Bool) : Bool :=
  anyF keyRaw (firstFrame e) R && anyF keyRaw (afterFrame e) R

private def compareRaw (c y : List Bool) : Bool :=
  let x := afterFrame c
  let a := readRow x
  let b := readRow y
  let endpoints := delimit (firstFrame x) ++ firstFrame y
  a.1 == b.1 || (anyF edgeRaw endpoints (firstFrame c) == related a b)

private def checkRaw (E R : List Bool) : Bool :=
  allF coverRaw R E &&
    allF (fun c x => good (readRow x) &&
      allF compareRaw (delimit (firstFrame c) ++ x) (afterFrame c)) (delimit E ++ R) R

private def coloringInput (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)

private def verifyCertificate (q : List Bool × List Bool) : Bool :=
  let input := q.1
  let colors := firstFrame q.2
  let coordinates := afterFrame q.2
  (bitDecode (α := ToleranceGraphRecognitionInstance) input).isSome &&
    GraphColoring.Verification.gcCheck (coloringInput input) colors &&
    (bitDecode (α := List Rec) coordinates).isSome && checkRaw (afterFrame input) coordinates

private theorem readRow_eq {x : List Bool} {a : Rec} (h : bitDecode x = some a) :
    readRow x = a := by
  obtain ⟨h0, h1⟩ := decode_pair_fields h
  obtain ⟨h2, h3⟩ := decode_pair_fields h1
  obtain ⟨h4, h5⟩ := decode_pair_fields h3
  exact Prod.ext (Option.some.inj h0)
    (Prod.ext (Option.some.inj h2) (Prod.ext (Option.some.inj h4) (Option.some.inj h5)))

private theorem checkRaw_eq {E R : List Bool} {es : List (ℕ × ℕ)} {rs : List Rec}
    (he : bitDecode E = some es) (hr : bitDecode R = some rs) :
    checkRaw E R = check es rs := by
  unfold checkRaw check
  congr 1
  · refine allF_decode he fun e a ha => ?_
    obtain ⟨h1, h2⟩ := decode_pair_fields ha
    unfold coverRaw covered
    congr 1
    · refine anyF_decode hr fun x b hb => ?_
      simp only [keyRaw, readRow_eq hb, Option.some.inj h1]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq]
      exact eq_comm
    · refine anyF_decode hr fun x b hb => ?_
      simp only [keyRaw, readRow_eq hb, Option.some.inj h2]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq]
      exact eq_comm
  · refine allF_decode hr fun x a ha => ?_
    simp only [firstFrame_delimit, afterFrame_delimit, readRow_eq ha]
    congr 1
    refine allF_decode hr fun y b hb => ?_
    simp only [compareRaw, afterFrame_delimit, firstFrame_delimit, readRow_eq ha, readRow_eq hb,
      compatible]
    congr 1
    congr 1
    refine anyF_decode he fun e p hp => ?_
    obtain ⟨h1, h2⟩ := decode_pair_fields hp
    obtain ⟨ha1, -⟩ := decode_pair_fields ha
    obtain ⟨hb1, -⟩ := decode_pair_fields hb
    simp only [edgeRaw, firstFrame_delimit, afterFrame_delimit,
      Option.some.inj h1, Option.some.inj h2, Option.some.inj ha1, Option.some.inj hb1]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    simp only [eq_comm, and_comm]

private theorem polyLe {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => decide (decodeNat (a x) ≤ decodeNat (b x)) := by
  simpa only [← decide_not, not_lt, Function.comp_apply] using polyNotB (polyNatLt hb ha)

private theorem polyEnough {a b t : List Bool → List Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (ht : IsPolyTime t) :
    IsPolyTime fun x => enough (readRow (a x)) (readRow (b x)) (decodeNat (t x)) := by
  have hal := ha.comp (polyAfterFrame.comp polyFirstFrame)
  have hbl := hb.comp (polyAfterFrame.comp polyFirstFrame)
  have har := ha.comp ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  have hbr := hb.comp ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  have has := polyEncodeAdd ht hal
  have hbs := polyEncodeAdd ht hbl
  have h := combine Bool.and
    (combine Bool.and (combine Bool.and (polyLe has har) (polyLe hbs har)) (polyLe has hbr))
    (polyLe hbs hbr)
  convert h using 1
  funext x
  delta enough readRow
  simp only [decode_encodeNat, Function.comp_apply]

private theorem polyRelated {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => related (readRow (a x)) (readRow (b x)) :=
  combine Bool.or
    (polyEnough ha hb (ha.comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)))
    (polyEnough ha hb (hb.comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)))

private theorem polyCheckRaw {E R : List Bool → List Bool} (he : IsPolyTime E) (hr : IsPolyTime R) :
    IsPolyTime fun x => checkRaw (E x) (R x) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have key : IsPolyTime fun s => keyRaw (firstFrame s) (afterFrame s) := polyNatEq f (g.comp f)
  have cover : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF key (g.comp f) f) (polyAnyF key (g.comp g) f)
  have e : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (f.comp f) (g.comp f)) (polyNatEq (f.comp g) (g.comp g)))
      (combine Bool.and (polyNatEq (f.comp f) (g.comp g)) (polyNatEq (f.comp g) (g.comp f)))
  have x := f.comp g
  have cmp : IsPolyTime fun s => compareRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (x.comp f) (g.comp f))
      (combine (· == ·) (polyAnyF e (polyPack (x.comp f) (g.comp f)) (f.comp f))
        (polyRelated x g))
  have ok : IsPolyTime fun s => good (readRow (afterFrame s)) :=
    combine Bool.and (polyLe ((g.comp g).comp f) (((g.comp g).comp g).comp f))
      (polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])
        (((g.comp g).comp g).comp g))
  have row : IsPolyTime fun s => good (readRow (afterFrame s)) &&
      allF compareRaw (delimit (firstFrame (firstFrame s)) ++ afterFrame s)
        (afterFrame (firstFrame s)) :=
    combine Bool.and ok (polyAllF cmp (polyPack (f.comp f) g) (f.comp g))
  exact combine Bool.and (polyAllF cover hr he) (polyAllF row (polyPack he hr) hr)

private theorem polyVerify : IsPolyTime verifyCertificate := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_list pair)
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat pair))
  have ci : IsPolyTime coloringInput :=
    polyPack polyFirstFrame (polyPack polyAfterFrame polyFirstFrame)
  have gc := (StreamScan.polyPair (x.comp ci) (w.comp polyFirstFrame)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have raw := combine Bool.and (combine Bool.and (combine Bool.and (inst _ x) gc)
    (rows _ (w.comp polyAfterFrame))) (polyCheckRaw (x.comp polyAfterFrame) (w.comp polyAfterFrame))
  refine polyFromRaw raw fun ⟨a, b⟩ => ?_
  have he : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verifyCertificate]

private theorem coloringInput_decode {x : List Bool} {i : ToleranceGraphRecognitionInstance}
    (hx : bitDecode x = some i) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (coloringInput x) =
      some (i.1, i.2, i.1) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp only [coloringInput,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    hn, he, Option.bind_some, Option.map_some]

private theorem verify_sound {x w : List Bool} {i : ToleranceGraphRecognitionInstance}
    (hx : bitDecode x = some i) (hv : verifyCertificate (x, w) = true) :
    WellFormed i ∧ ToleranceGraphRecognitionFeasible i := by
  simp only [verifyCertificate, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
  obtain ⟨⟨hg, hr⟩, hc⟩ := hv
  unfold GraphColoring.Verification.gcCheck at hg
  rw [coloringInput_decode hx] at hg
  cases hd : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
  | none => simp [hd] at hg
  | some C =>
      simp only [hd] at hg
      cases hR : bitDecode (α := List Rec) (afterFrame w) with
      | none => simp [hR] at hr
      | some R =>
          have hh := checkRaw_eq (decode_pair_fields hx).2 hR
          rw [hh] at hc
          exact ⟨(GraphColoring.Verification.sound hg).1, check_sound hc⟩

private theorem verify_complete {x : List Bool} {i : ToleranceGraphRecognitionInstance}
    {C : List (ℕ × ℕ)} {R : List Rec} (hx : bitDecode x = some i)
    (hg : GraphColoring.Verification.ok i.1 i.1 i.2 C = true) (hc : check i.2 R = true) :
    verifyCertificate (x, bitEncode (C, R)) = true := by
  have hw : bitEncode (C, R) = delimit (bitEncode C) ++ bitEncode R := rfl
  simp only [verifyCertificate, hw, firstFrame_delimit, afterFrame_delimit, hx, Option.isSome_some,
    bitDecode_bitEncode, GraphColoring.Verification.gcCheck, coloringInput_decode hx,
    checkRaw_eq (decode_pair_fields hx).2 (bitDecode_bitEncode R), hg, hc, Bool.and_self]

private theorem budget_bound {k n : ℕ} (hk : k ≤ 2 * n) :
    budget k ≤ 300000000 * (n + 1) ^ 9 := by
  let z := n + 1
  have hz : 1 ≤ z := by dsimp [z]; omega
  have h4 : z ≤ z ^ 4 := by
    calc z = z ^ 1 := by simp
      _ ≤ z ^ 4 := Nat.pow_le_pow_right hz (by decide)
  have h4' : 1 ≤ z ^ 4 := Nat.one_le_pow _ _ hz
  have h9 : 1 ≤ z ^ 9 := Nat.one_le_pow _ _ hz
  have h1 : 3 * k + 1 ≤ 7 * z := by dsimp [z]; omega
  have h2 : 3 * k + 2 ≤ 8 * z := by dsimp [z]; omega
  have hbig : 3 * k + 1 + 2 * ((3 * k + 1) ^ 4 + 1) + 5 ≤ 5000 * z ^ 4 := by
    calc 3 * k + 1 + 2 * ((3 * k + 1) ^ 4 + 1) + 5 ≤
          7 * z + 2 * ((7 * z) ^ 4 + 1) + 5 := by gcongr
      _ ≤ 5000 * z ^ 4 := by rw [mul_pow]; norm_num; omega
  have he : 8 * z * (5000 * z ^ 4) ^ 2 = 200000000 * z ^ 9 := by ring
  calc budget k ≤ 8 * z * (5000 * z ^ 4) ^ 2 + 1 := by unfold budget; gcongr
    _ = 200000000 * z ^ 9 + 1 := by rw [he]
    _ ≤ 300000000 * z ^ 9 := by omega

private theorem row_length (a : Rec) : (bitEncode a).length =
    2 * a.1.size + 2 * a.2.1.size + 2 * a.2.2.1.size + a.2.2.2.size + 3 := by
  change (delimit (bitEncode a.1) ++
    (delimit (bitEncode a.2.1) ++ (delimit (bitEncode a.2.2.1) ++ bitEncode a.2.2.2))).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem certificate_bound {x : List Bool} {i : ToleranceGraphRecognitionInstance}
    {C : List (ℕ × ℕ)} {R : List Rec} (hx : bitDecode x = some i)
    (hC : C.length = i.2.length) (hCs : ∀ c ∈ C, c.1 < 2 * i.2.length ∧ c.2 < 2 * i.2.length)
    (hR : R.length ≤ 2 * i.2.length)
    (hRs : ∀ a ∈ R, a.1 < i.1 ∧ a.2.1.size ≤ budget (2 * i.2.length) ∧
      a.2.2.1.size ≤ budget (2 * i.2.length) ∧ a.2.2.2.size ≤ budget (2 * i.2.length)) :
    (bitEncode (C, R)).length ≤ 1000000000000 * (x.length + 1) ^ 10 := by
  have hm := decoded_snd_list_length_le hx
  have hn : i.1.size ≤ x.length + 1 := by
    obtain ⟨p, r, hpr, hp, -⟩ := decoded_pair_parts hx
    have hs : i.1.size ≤ p.length + 1 := by
      rw [← (Option.some.inj hp : decodeNat p = i.1), ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    have hl : p.length ≤ x.length := by rw [hpr, List.length_append, length_delimit]; omega
    omega
  have hb := budget_bound (Nat.mul_le_mul_left 2 hm)
  let z := x.length + 1
  have hz : 1 ≤ z := by dsimp [z]; omega
  have hrow : ∀ a ∈ R, (bitEncode a).length ≤ 2 * z + 5 * (300000000 * z ^ 9) + 3 := by
    intro a ha
    have hf := hRs a ha
    have hsize : a.1.size ≤ i.1.size :=
      Nat.size_le.mpr (hf.1.trans (Nat.size_le.mp (le_refl i.1.size)))
    rw [row_length]
    dsimp [z] at *
    omega
  have rows_length : ∀ L : List Rec,
      (∀ a ∈ L, (bitEncode a).length ≤ 2 * z + 5 * (300000000 * z ^ 9) + 3) →
      (bitEncode L).length ≤ L.length * (4 * z + 10 * (300000000 * z ^ 9) + 7) := by
    intro L
    induction L with
    | nil => intro _; change 0 ≤ _; exact Nat.zero_le _
    | cons a L ih =>
      intro hL
      have ht := ih fun b hb => hL b (by simp [hb])
      have ha := hL a (by simp)
      change (delimit (bitEncode a) ++ bitEncode L).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons]
      have he : (L.length + 1) * (4 * z + 10 * (300000000 * z ^ 9) + 7) =
          L.length * (4 * z + 10 * (300000000 * z ^ 9) + 7) +
            (4 * z + 10 * (300000000 * z ^ 9) + 7) := by ring
      rw [he]
      omega
  have hrows := rows_length R hrow
  have hcolors := GraphColoring.Verification.witness_length_le C (2 * i.2.length) hCs
  have hcolors' : (bitEncode C).length ≤ 15 * z ^ 2 := by
    rw [hC] at hcolors
    have he : i.2.length * (6 * (2 * i.2.length) + 3) ≤ 15 * z ^ 2 := by
      dsimp [z]
      nlinarith
    exact hcolors.trans he
  have hl : R.length ≤ 2 * z := hR.trans (by dsimp [z]; omega)
  have hrows' := hrows.trans (Nat.mul_le_mul_right _ hl)
  have he : 2 * z * (4 * z + 10 * (300000000 * z ^ 9) + 7) =
      6000000000 * z ^ 10 + 8 * z ^ 2 + 14 * z := by ring
  rw [he] at hrows'
  have h1 : z ≤ z ^ 10 := by
    calc z = z ^ 1 := by simp
      _ ≤ z ^ 10 := Nat.pow_le_pow_right hz (by decide)
  have h2 : z ^ 2 ≤ z ^ 10 := Nat.pow_le_pow_right hz (by decide)
  have h0 : 1 ≤ z ^ 10 := Nat.one_le_pow _ _ hz
  change (delimit (bitEncode C) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit]
  change _ ≤ 1000000000000 * z ^ 10
  omega

/-- **TOLERANCE GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time.

For membership: Hayward and Shamir (2004), as Mertzios, Sau and Zaks (2011), Section 1, cite it. -/
public theorem toleranceGraphRecognition_mem_NP :
    toleranceGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 1000000000000 * (Polynomial.X + 1) ^ 10,
    verifyCertificate, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ToleranceGraphRecognitionInstance) x with
  | none => simp [toleranceGraphRecognitionDec, hx, verifyCertificate]
  | some i =>
      simp only [toleranceGraphRecognitionDec, hx, decide_eq_true_eq,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      constructor
      · rintro ⟨hw, hf⟩
        obtain ⟨R, hc, hR, hRs⟩ := check_complete hw hf
        have hcol : GraphColoring.GraphColoringFeasible (i.1, i.2, i.1) := by
          simpa only [GraphColoring.GraphColoringFeasible, Fintype.card_fin] using
            (GraphColoring.Graph (i.1, i.2, i.1)).colorable_of_fintype
        obtain ⟨C, hg, hC, hCs⟩ := GraphColoring.Verification.complete hw hcol
        exact ⟨bitEncode (C, R), certificate_bound hx hC hCs hR hRs,
          verify_complete hx hg hc⟩
      · rintro ⟨w, -, hv⟩
        exact verify_sound hx hv

end MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition
