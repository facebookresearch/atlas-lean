/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedToleranceGraphRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.EdgeListCheck
import CSLibExt.Complexity.NPComplete.InducedPathMemNP
import CSLibExt.Complexity.NPComplete.IrredundanceNumberBipartiteMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BOUNDED TOLERANCE GRAPH RECOGNITION belongs to NP

Two vertices with intervals `[l, r]` and `[l', r']` and tolerances `0 < t ≤ r - l` and
`0 < t' ≤ r' - l'` are nonadjacent exactly when `r - l'` or `r' - l` is below both tolerances
(`min_le_overlap_iff`). So the graph of a representation depends only on which of finitely many
linear forms `r - l' - t''` are nonnegative. `exists_nat_sign` replaces the real numbers by
natural numbers without changing that. The natural numbers have polynomially many bits: with one
slack variable per form the conditions become linear equations, which have a short rational
solution by `MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le`, and clearing
its denominators keeps the numbers short.

A certificate has a row `(v, l, r, t)` of natural numbers for each endpoint `v` of each edge. The
vertex count is written in binary, so isolated vertices get no row; `sound` gives them unit
intervals far to the right of all others. The verifier checks that the edge list is well formed,
that every endpoint of an edge has a row, and that the rows meet the conditions of a bounded
tolerance representation (`Valid`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedToleranceGraphRecognition

open MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition

/-! ### Rounding to short natural numbers -/

section Rounding

open Matrix

/-- Some positive factor scales finitely many reals so that the negative ones are at most `-1`. -/
private theorem exists_scale {κ : Type*} [Finite κ] (f : κ → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k, f k < 0 → c * f k ≤ -1 := by
  have h : ∀ᶠ c : ℝ in Filter.atTop, ∀ k, f k < 0 → c * f k ≤ -1 := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk : f k < 0
    · filter_upwards [(Filter.tendsto_id.atTop_mul_const_of_neg hk).eventually_le_atBot (-1)]
        with c hc _ using hc
    · exact .of_forall fun _ h => absurd h hk
  exact ((Filter.eventually_gt_atTop 0).and h).exists

/-- **Rounding a nonnegative vector to short natural numbers.** For finitely many linear forms
with coefficients `-1`, `0` and `1` and a nonnegative real vector `x`, some vector `y` of natural
numbers makes the same forms nonnegative as `x` does. The binary lengths of its entries are bounded
in terms of the numbers of variables and forms alone. -/
private theorem exists_nat_sign {κ ι : Type*} [Fintype κ] [Fintype ι] (A : Matrix κ ι ℤ)
    (hA : ∀ k i, |A k i| ≤ 1) {x : ι → ℝ} (hx : 0 ≤ x) :
    ∃ y : ι → ℕ,
      (∀ i, (y i).size ≤ Fintype.card ι * (Fintype.card ι + 2 * Fintype.card κ + 2) ^ 2) ∧
      ∀ k, 0 ≤ ∑ i, A k i * (y i : ℤ) ↔ 0 ≤ ∑ i, (A k i : ℝ) * x i := by
  classical
  let f : κ → ℝ := A.map (Int.cast : ℤ → ℝ) *ᵥ x
  obtain ⟨c, hc₀, hc⟩ := exists_scale f
  -- One slack variable per form turns the sign conditions into equations.
  let d : κ → ℤ := fun k => if 0 ≤ f k then -1 else 1
  let b : κ → ℤ := fun k => if 0 ≤ f k then 0 else -1
  let s : κ → ℝ := fun k => if 0 ≤ f k then c * f k else -1 - c * f k
  have hM : ∀ k j, |fromCols A (diagonal d) k j| ≤ 2 ^ 0 := by
    rintro k (i | k')
    · simpa using hA k i
    · by_cases h : k = k'
      · subst h
        by_cases h0 : 0 ≤ f k <;> simp [d, h0]
      · simp [diagonal_apply_ne _ h]
  have hb : ∀ k, |b k| ≤ 2 ^ 0 := fun k => by by_cases h0 : 0 ≤ f k <;> simp [b, h0]
  have hs : 0 ≤ Sum.elim (c • x) s := by
    rintro (i | k)
    · exact mul_nonneg hc₀.le (hx i)
    · by_cases h0 : 0 ≤ f k
      · simpa [s, h0] using mul_nonneg hc₀.le h0
      · simpa [s, h0] using hc k (not_le.mp h0)
  have hsol : (fromCols A (diagonal d)).map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim (c • x) s =
      fun k => (b k : ℝ) := by
    rw [fromCols_map, diagonal_map Int.cast_zero, fromCols_mulVec_sumElim, mulVec_smul]
    funext k
    change c * f k + (diagonal (fun k => (d k : ℝ)) *ᵥ s) k = b k
    rw [mulVec_diagonal]
    by_cases h0 : 0 ≤ f k <;> simp [d, b, s, h0]
  obtain ⟨q, hq₀, hq, hqs⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le _ b 0 hM hb hs hsol
  -- Clear the denominators of the variables.
  let D : ℕ := ∏ i, (q (.inl i)).den
  let y : ι → ℕ := fun i =>
    (q (.inl i)).num.natAbs * ∏ j ∈ Finset.univ.erase i, (q (.inl j)).den
  have hD : (0 : ℚ) < D := by exact_mod_cast Finset.prod_pos fun i _ => (q (.inl i)).den_pos
  have hy (i) : (y i : ℚ) = D * q (.inl i) := by
    have h₁ : ((q (.inl i)).num.natAbs : ℚ) = q (.inl i) * (q (.inl i)).den := by
      rw [Rat.mul_den_eq_num, ← Int.cast_natCast,
        Int.natAbs_of_nonneg (Rat.num_nonneg.2 (hq₀ (.inl i)))]
    have h₂ : D = (q (.inl i)).den * ∏ j ∈ Finset.univ.erase i, (q (.inl j)).den :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    simp only [h₂, y, Nat.cast_mul, h₁]
    ring
  refine ⟨y, fun i => ?_, fun k => ?_⟩
  · have hS : (Fintype.card (ι ⊕ κ) + Fintype.card κ + 0 + 2) ^ 2 =
        (Fintype.card ι + 2 * Fintype.card κ + 2) ^ 2 := by
      rw [Fintype.card_sum]
      ring
    rw [hS] at hqs
    set S := (Fintype.card ι + 2 * Fintype.card κ + 2) ^ 2
    have hprod : ∏ j ∈ Finset.univ.erase i, (q (.inl j)).den ≤ (2 ^ S) ^ (Fintype.card ι - 1) := by
      refine (Finset.prod_le_pow_card _ _ _ fun j _ => (Nat.size_le.1 (hqs _).2).le).trans_eq ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    refine Nat.size_le.2 (calc
      y i < 2 ^ S * (2 ^ S) ^ (Fintype.card ι - 1) :=
        Nat.mul_lt_mul_of_lt_of_le (Nat.size_le.1 (hqs _).1) hprod (by positivity)
      _ = 2 ^ (Fintype.card ι * S) := ?_)
    rw [← pow_succ', Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i⟩), ← pow_mul, mul_comm]
  · have hk := congrFun hq k
    rw [fromCols_map, diagonal_map Int.cast_zero, ← Sum.elim_comp_inl_inr q,
      fromCols_mulVec_sumElim, Pi.add_apply, mulVec_diagonal] at hk
    have hAy : ((∑ i, A k i * (y i : ℤ) : ℤ) : ℚ) =
        D * (A.map (Int.cast : ℤ → ℚ) *ᵥ (q ∘ Sum.inl)) k := by
      rw [← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul,
        show (D : ℚ) • (q ∘ Sum.inl) = fun i => (y i : ℚ) from funext fun i => (hy i).symm]
      simp [mulVec, dotProduct]
    have hsk : 0 ≤ (q ∘ Sum.inr) k := hq₀ _
    rw [← Int.cast_nonneg_iff (R := ℚ), hAy, mul_nonneg_iff_of_pos_left hD]
    change _ ↔ 0 ≤ f k
    by_cases h0 : 0 ≤ f k <;> simp only [d, b, h0, ite_true, ite_false] at hk <;>
      push_cast at hk <;> simp only [h0, iff_true, iff_false, not_le] <;> linarith

end Rounding

/-! ### Certificates -/

/-- For intervals with tolerances `p = (l, r, t)` and `q = (l', r', t')`, the difference `r - l'`
is below both tolerances. -/
private def Before {R : Type*} [Add R] [LT R] (p q : R × R × R) : Prop :=
  p.2.1 < q.1 + p.2.2 ∧ p.2.1 < q.1 + q.2.2

/-- Two intervals at least as long as their positive tolerances meet in length at least the
smaller tolerance unless one of them is before the other. -/
private theorem min_le_overlap_iff {l r t l' r' t' : ℝ} (ht : 0 < t) (ht' : 0 < t')
    (h : t ≤ r - l) (h' : t' ≤ r' - l') :
    min t t' ≤ overlap l r l' r' ↔
      ¬ (Before (l, r, t) (l', r', t') ∨ Before (l', r', t') (l, r, t)) := by
  rw [overlap, le_max_iff, or_iff_right (not_le.2 (lt_min ht ht'))]
  unfold Before
  grind

/-- A certificate lists rows `(v, l, r, t)`: a vertex, the endpoints of its interval and its
tolerance. -/
private abbrev Cert := List (ℕ × ℕ × ℕ × ℕ)

/-- The conditions on a certificate for the edge list `E`: every endpoint of an edge has a row,
every tolerance is positive and at most the length of its interval, and the rows of two distinct
vertices are before one another in some order exactly when the vertices are not adjacent. -/
private def Valid (E : List (ℕ × ℕ)) (C : Cert) : Prop :=
  (∀ e ∈ E, (∃ p ∈ C, p.1 = e.1) ∧ ∃ p ∈ C, p.1 = e.2) ∧
    (∀ p ∈ C, 0 < p.2.2.2 ∧ ¬ Before p.2 p.2) ∧
    ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 ∨
      (((p.1, q.1) ∈ E ∨ (q.1, p.1) ∈ E) ↔ ¬ (Before p.2 q.2 ∨ Before q.2 p.2))

/-- **Soundness.** The graph of an edge list with a valid certificate is a bounded tolerance
graph. A vertex without a row is isolated and gets a unit interval far to the right. -/
private theorem sound {n : ℕ} {E : List (ℕ × ℕ)} {C : Cert} (h : Valid E C) :
    BoundedToleranceGraphRecognitionFeasible (n, E) := by
  obtain ⟨hcov, hrow, hpair⟩ := h
  replace hrow : ∀ p ∈ C, 0 < p.2.2.2 ∧ p.2.1 + p.2.2.2 ≤ p.2.2.1 := fun p hp =>
    (hrow p hp).imp_right fun h => not_lt.1 fun h' => h ⟨h', h'⟩
  -- `M` lies to the right of every interval of the certificate.
  obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ C, p.2.2.1 < M :=
    ⟨(C.map (·.2.2.1)).sum + 1, fun p hp =>
      Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hp))⟩
  have hex (v : Fin n) : ∃ d : ℕ × ℕ × ℕ, (v.val, d) ∈ C ∨
      (∀ p ∈ C, p.1 ≠ v) ∧ d = (M + 2 * v, M + 2 * v + 1, 1) := by
    by_cases hv : ∃ p ∈ C, p.1 = v
    · obtain ⟨p, hp, he⟩ := hv
      exact ⟨p.2, Or.inl (he ▸ hp)⟩
    · exact ⟨_, Or.inr ⟨fun p hp he => hv ⟨p, hp, he⟩, rfl⟩⟩
  choose d hd using hex
  have hpos (v) : 0 < (d v).2.2 ∧ (d v).1 + (d v).2.2 ≤ (d v).2.1 := by
    rcases hd v with h | ⟨-, h⟩
    · exact hrow _ h
    · rw [h]
      exact ⟨one_pos, le_rfl⟩
  have hadj (u v : Fin n) (huv : u ≠ v) : (Graph (n, E)).Adj u v ↔
      ¬ (Before (d u) (d v) ∨ Before (d v) (d u)) := by
    have hG : (Graph (n, E)).Adj u v ↔ (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E :=
      and_iff_right huv
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    rw [hG]
    rcases hd u with hu | ⟨hu, hu'⟩ <;> rcases hd v with hv | ⟨hv, hv'⟩
    · exact (hpair _ hu _ hv).resolve_left hne
    all_goals
      refine iff_of_false (fun h => ?_) (not_not.2 ?_)
      · rcases h with h | h <;> obtain ⟨⟨p, hp, h₁⟩, q, hq, h₂⟩ := hcov _ h <;>
          first
          | exact hu _ hp h₁
          | exact hu _ hq h₂
          | exact hv _ hp h₁
          | exact hv _ hq h₂
    · have := hM _ hu
      rw [hv']
      left
      constructor <;> dsimp only at * <;> omega
    · have := hM _ hv
      rw [hu']
      right
      constructor <;> dsimp only at * <;> omega
    · rw [hu', hv']
      rcases lt_or_gt_of_ne hne with h | h
      · left
        constructor <;> dsimp only <;> omega
      · right
        constructor <;> dsimp only <;> omega
  have hcast (u v) : Before (R := ℝ) ((d u).1, (d u).2.1, (d u).2.2)
      ((d v).1, (d v).2.1, (d v).2.2) ↔ Before (d u) (d v) := by
    unfold Before
    dsimp only
    norm_cast
  have hreal (v) : (0 : ℝ) < (d v).2.2 ∧ ((d v).2.2 : ℝ) ≤ (d v).2.1 - (d v).1 := by
    rw [le_sub_iff_add_le']
    exact_mod_cast hpos v
  refine ⟨fun v => (d v).1, fun v => (d v).2.1, fun v => (d v).2.2,
    ⟨fun v => ⟨by linarith [hreal v], (hreal v).1⟩, fun u v huv => ?_⟩, fun v => (hreal v).2⟩
  rw [hadj u v huv, min_le_overlap_iff (hreal u).1 (hreal v).1 (hreal u).2 (hreal v).2, hcast,
    hcast]

/-- The bound on the binary lengths of the numbers `l`, `r` and `t` in a certificate with `k`
rows. -/
private def rowBits {R : Type*} [Semiring R] (k : R) : R := 3 * k * (2 * k ^ 3 + 5 * k + 2) ^ 2

/-- Finitely many intervals with positive tolerances can be replaced by intervals and tolerances
given by short natural numbers so that every comparison between a right endpoint and the sum of a
left endpoint and a tolerance keeps its outcome. -/
private theorem exists_nat_rows {V : Type*} [Fintype V] (l r t : V → ℝ) (ht : ∀ v, 0 < t v) :
    ∃ y : V → ℕ × ℕ × ℕ,
      (∀ v, (y v).1.size ≤ rowBits (Fintype.card V) ∧ (y v).2.1.size ≤ rowBits (Fintype.card V) ∧
        (y v).2.2.size ≤ rowBits (Fintype.card V)) ∧
      (∀ v, 0 < (y v).2.2) ∧ ∀ u v w, (y u).2.1 < (y v).1 + (y w).2.2 ↔ r u < l v + t w := by
  classical
  -- Shift the intervals to the right so that all numbers are nonnegative.
  let c := ∑ v, (|l v| + |r v|)
  have hc (v) : |l v| + |r v| ≤ c :=
    Finset.single_le_sum (f := fun v => |l v| + |r v|) (fun _ _ => by positivity)
      (Finset.mem_univ v)
  let x : V ⊕ V ⊕ V → ℝ := Sum.elim (fun v => l v + c) (Sum.elim (fun v => r v + c) t)
  have hx : 0 ≤ x := by
    rintro (v | v | v)
    · change 0 ≤ l v + c
      linarith [hc v, neg_abs_le (l v), abs_nonneg (r v)]
    · change 0 ≤ r v + c
      linarith [hc v, neg_abs_le (r v), abs_nonneg (l v)]
    · exact (ht v).le
  -- The forms `r u - l v - t w` and `- t v`.
  let A : Matrix ((V × V × V) ⊕ V) (V ⊕ V ⊕ V) ℤ := Sum.elim
    (fun k => Sum.elim (-Pi.single k.2.1 1) (Sum.elim (Pi.single k.1 1) (-Pi.single k.2.2 1)))
    fun v => Sum.elim 0 (Sum.elim 0 (-Pi.single v 1))
  have hA : ∀ k i, |A k i| ≤ 1 := by
    rintro (k | v) (i | i | i) <;> simp only [A, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      abs_neg, Pi.single_apply, Pi.zero_apply] <;> try split_ifs
    all_goals simp
  obtain ⟨y, hy, hsign⟩ := exists_nat_sign A hA hx
  have hB : Fintype.card (V ⊕ V ⊕ V) *
      (Fintype.card (V ⊕ V ⊕ V) + 2 * Fintype.card ((V × V × V) ⊕ V) + 2) ^ 2 =
        rowBits (Fintype.card V) := by
    simp only [Fintype.card_sum, Fintype.card_prod, rowBits]
    ring
  rw [hB] at hy
  refine ⟨fun v => (y (.inl v), y (.inr (.inl v)), y (.inr (.inr v))),
    fun v => ⟨hy _, hy _, hy _⟩, fun v => ?_, fun u v w => not_iff_not.1 ?_⟩
  · have h : y (.inr (.inr v)) = 0 ↔ t v ≤ 0 := by
      simpa [A, x, Fintype.sum_sum_type, Pi.single_apply] using hsign (.inr v)
    exact Nat.pos_of_ne_zero fun h₀ => (ht v).not_ge (h.1 h₀)
  · have h₁ : ∑ i, A (.inl (u, v, w)) i * (y i : ℤ) =
        y (.inr (.inl u)) - (y (.inl v) + y (.inr (.inr w))) := by
      simp [A, Fintype.sum_sum_type, Pi.single_apply]
      ring
    have h₂ : ∑ i, (A (.inl (u, v, w)) i : ℝ) * x i = r u - (l v + t w) := by
      simp [A, x, Fintype.sum_sum_type, Pi.single_apply]
      ring
    have h := hsign (.inl (u, v, w))
    rw [h₁, h₂, sub_nonneg, sub_nonneg] at h
    rw [not_lt, not_lt, ← h]
    norm_cast

/-- **Completeness.** A well-formed bounded tolerance graph has a valid certificate with two rows
for each edge, whose numbers have short binary representations. -/
private theorem complete {n : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E))
    (h : BoundedToleranceGraphRecognitionFeasible (n, E)) :
    ∃ C, Valid E C ∧ C.length = 2 * E.length ∧ ∀ p ∈ C, p.1 < n ∧
      p.2.1.size ≤ rowBits (2 * E.length) ∧ p.2.2.1.size ≤ rowBits (2 * E.length) ∧
        p.2.2.2.size ≤ rowBits (2 * E.length) := by
  obtain ⟨l, r, t, ⟨hlt, hadj⟩, hb⟩ := h
  -- One row for each endpoint of each edge.
  let vtx : Fin E.length × Bool → Fin n := fun a =>
    if a.2 then ⟨(E.get a.1).1, (hw.2 _ (List.get_mem _ _)).1⟩
    else ⟨(E.get a.1).2, (hw.2 _ (List.get_mem _ _)).2.1⟩
  obtain ⟨y, hy, hpos, hcmp⟩ :=
    exists_nat_rows (l ∘ vtx) (r ∘ vtx) (t ∘ vtx) fun a => (hlt _).2
  have hbef (a b) : Before (y a) (y b) ↔ Before (l (vtx a), r (vtx a), t (vtx a))
      (l (vtx b), r (vtx b), t (vtx b)) := and_congr (hcmp a b a) (hcmp a b b)
  have hmem (a) : a ∈ (Finset.univ : Finset (Fin E.length × Bool)).toList :=
    Finset.mem_toList.2 (Finset.mem_univ a)
  have hcard : Fintype.card (Fin E.length × Bool) = 2 * E.length := by simp [mul_comm]
  rw [hcard] at hy
  refine ⟨(Finset.univ : Finset (Fin E.length × Bool)).toList.map fun a => ((vtx a).val, y a),
    ⟨fun e he => ?_, List.forall_mem_map.2 fun a _ => ⟨hpos a, ?_⟩,
      List.forall_mem_map.2 fun a _ => List.forall_mem_map.2 fun b _ => ?_⟩,
    by rw [List.length_map, Finset.length_toList, Finset.card_univ, hcard],
    List.forall_mem_map.2 fun a _ => ⟨(vtx a).isLt, hy a⟩⟩
  · obtain ⟨j, rfl⟩ := List.get_of_mem he
    exact ⟨⟨_, List.mem_map_of_mem (hmem (j, true)), rfl⟩,
      _, List.mem_map_of_mem (hmem (j, false)), rfl⟩
  · rw [hbef]
    exact fun h => absurd h.1 (not_lt.2 (by linarith [hb (vtx a)]))
  · by_cases hab : vtx a = vtx b
    · exact Or.inl (congrArg Fin.val hab)
    · right
      rw [hbef, hbef, ← min_le_overlap_iff (hlt _).2 (hlt _).2 (hb _) (hb _), ← hadj _ _ hab]
      exact (and_iff_right hab).symm

/-! ### The check on raw bit strings -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open GraphColoring.EdgeListCheck (joinsRaw anyF_joinsRaw isPolyTime_joinsRaw)
open GraphColoring.Verification (gcCheck isPolyTime_gcCheck)
open IrredundanceNumberBipartite (allF_iff)
open MaximumLeafSpanningTree (gcInst gcCheck_eq)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- Read the two fields of a raw pair. -/
private def readPair {α β : Type} (f : List Bool → α) (g : List Bool → β) (s : List Bool) :
    α × β := (f (firstFrame s), g (afterFrame s))

private theorem readPair_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : List Bool → α} {g : List Bool → β} (hf : ∀ {s a}, bitDecode s = some a → f s = a)
    (hg : ∀ {s b}, bitDecode s = some b → g s = b) {s : List Bool} {p : α × β}
    (h : bitDecode s = some p) : readPair f g s = p :=
  Prod.ext (hf (decode_pair_fields h).1) (hg (decode_pair_fields h).2)

/-- Read a raw row `(v, l, r, t)`. -/
private def row : List Bool → ℕ × ℕ × ℕ × ℕ :=
  readPair decodeNat (readPair decodeNat (readPair decodeNat decodeNat))

private theorem row_eq {s : List Bool} {p : ℕ × ℕ × ℕ × ℕ} (h : bitDecode s = some p) :
    row s = p :=
  have hn {s : List Bool} {a : ℕ} (h : bitDecode s = some a) : decodeNat s = a := Option.some.inj h
  readPair_eq hn (readPair_eq hn (readPair_eq hn hn)) h

/-- `Before` on natural numbers, as a Boolean. -/
private def before (p q : ℕ × ℕ × ℕ) : Bool :=
  decide (p.2.1 < q.1 + p.2.2) && decide (p.2.1 < q.1 + q.2.2)

private theorem before_iff (p q : ℕ × ℕ × ℕ) : before p q = true ↔ Before p q := by
  simp [before, Before]

/-- Some row of `C` has the vertex `v`. -/
private def hasRow (C v : List Bool) : Bool :=
  anyF (fun v p => decide ((row p).1 = decodeNat v)) v C

/-- The rows `p` and `q` have the same vertex, or they are before one another in some order exactly
when their vertices are not adjacent; read on `delimit E ++ p` and `q`. -/
private def pairOk (c q : List Bool) : Bool :=
  decide ((row (afterFrame c)).1 = (row q).1) ||
    (anyF joinsRaw (delimit (firstFrame (afterFrame c)) ++ firstFrame q) (firstFrame c) ^^
      (before (row (afterFrame c)).2 (row q).2 || before (row q).2 (row (afterFrame c)).2))

/-- The row `p` passes `pairOk` with every row of `C`; read on `delimit E ++ C` and `p`. -/
private def rowOk (c p : List Bool) : Bool :=
  allF pairOk (delimit (firstFrame c) ++ p) (afterFrame c)

/-- The check of a raw certificate `C` for a raw instance `x`. The first test is the GRAPH COLORING
check that gives each vertex its own color, which passes exactly on well-formed edge lists. -/
private def check (x C : List Bool) : Bool :=
  gcCheck (gcInst (firstFrame x) (afterFrame x)) (afterFrame x) &&
    (allF (fun C e => hasRow C (firstFrame e) && hasRow C (afterFrame e)) C (afterFrame x) &&
      (allF (fun _ p => decide (0 < (row p).2.2.2) && !before (row p).2 (row p).2) [] C &&
        allF rowOk (delimit (afterFrame x) ++ C) C))

private theorem hasRow_iff {Cw v : List Bool} {C : Cert} {a : ℕ} (hC : bitDecode Cw = some C)
    (hv : bitDecode v = some a) : hasRow Cw v = true ↔ ∃ p ∈ C, p.1 = a := by
  rw [hasRow, anyF_decode (Q := fun p => decide (p.1 = a)) hC fun b p hb => by
    rw [row_eq hb, Option.some.inj hv]]
  simp

private theorem pairOk_iff {Ew p q : List Bool} {E : List (ℕ × ℕ)} {a b : ℕ × ℕ × ℕ × ℕ}
    (hE : bitDecode Ew = some E) (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    pairOk (delimit Ew ++ p) q = true ↔ a.1 = b.1 ∨
      (((a.1, b.1) ∈ E ∨ (b.1, a.1) ∈ E) ↔ ¬ (Before a.2 b.2 ∨ Before b.2 a.2)) := by
  have h₁ : decodeNat (firstFrame p) = a.1 := congrArg Prod.fst (row_eq hp)
  have h₂ : decodeNat (firstFrame q) = b.1 := congrArg Prod.fst (row_eq hq)
  simp only [pairOk, firstFrame_delimit, afterFrame_delimit, row_eq hp, row_eq hq,
    anyF_joinsRaw hE, h₁, h₂, Bool.or_eq_true, decide_eq_true_iff, ← before_iff]
  cases before a.2 b.2 <;> cases before b.2 a.2 <;> simp

/-- On a decoded instance and certificate, the check tests well-formedness and validity. -/
private theorem check_iff {x Cw : List Bool} {n : ℕ} {E : List (ℕ × ℕ)} {C : Cert}
    (hx : bitDecode x = some (n, E)) (hC : bitDecode Cw = some C) :
    check x Cw = true ↔ WellFormed (n, E) ∧ Valid E C := by
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  have hgc : GraphColoring.Verification.ok n n E E = true ↔ WellFormed (n, E) :=
    ⟨fun h => (GraphColoring.Verification.sound h).1, fun h => InducedPath.ok_self (K := n) h⟩
  rw [check, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, gcCheck_eq hN hE hE, hgc]
  refine and_congr_right fun _ => and_congr (allF_iff hE _ fun e a _ he => ?_)
    (and_congr (allF_iff hC _ fun p a _ hp => ?_) (allF_iff hC _ fun p a _ hp => ?_))
  · rw [Bool.and_eq_true, hasRow_iff hC (decode_pair_fields he).1,
      hasRow_iff hC (decode_pair_fields he).2]
  · simp [row_eq hp, ← before_iff]
  · rw [rowOk, firstFrame_delimit, afterFrame_delimit]
    exact allF_iff hC _ fun q b _ hq => pairOk_iff hE hp hq

/-! ### Polynomial time -/

private theorem polyBefore {p q : List Bool → List Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => before (row (p s)).2 (row (q s)).2 := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hlt {t : List Bool → List Bool} (ht : IsPolyTime t) : IsPolyTime fun s =>
      decide ((row (p s)).2.2.1 < (row (q s)).2.1 + decodeNat (t s)) := by
    have h := polyNatLt (((hp.comp hA).comp hA).comp hF) (polyEncodeAdd ((hq.comp hA).comp hF) ht)
    simp only [decode_encodeNat] at h
    exact h
  exact combine Bool.and (hlt (((hp.comp hA).comp hA).comp hA))
    (hlt (((hq.comp hA).comp hA).comp hA))

private theorem polyCheck {X C : List Bool → List Bool} (hX : IsPolyTime X) (hC : IsPolyTime C) :
    IsPolyTime fun s => check (X s) (C s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := StreamScan.polyDelimit
  have hnil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst ([] : List Bool)
  have hE := hX.comp hA
  have hgc := (StreamScan.polyPair (StreamScan.polyAppend (StreamScan.polyAppend
    ((hX.comp hF).comp hD) (hE.comp hD)) (hX.comp hF)) hE).comp isPolyTime_gcCheck
  have hhas {v : List Bool → List Bool} (hv : IsPolyTime v) :
      IsPolyTime fun s => hasRow (firstFrame s) (v s) :=
    polyAnyF (polyNatEq (hA.comp hF) hF) hv hF
  have hcov := combine Bool.and (hhas (hA.comp hF)) (hhas (hA.comp hA))
  have hlen := combine Bool.and (polyNatLt hnil (((hA.comp hA).comp hA).comp hA))
    (polyNotB (polyBefore hA hA))
  have hpair : IsPolyTime fun s => pairOk (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq ((hF.comp hA).comp hF) (hA.comp hF))
      (combine Bool.xor (polyAnyF isPolyTime_joinsRaw
        (polyPack ((hF.comp hA).comp hF) (hA.comp hF)) (hF.comp hF))
        (combine Bool.or (polyBefore (hF.comp hA) hA) (polyBefore hA (hF.comp hA))))
  have hrow : IsPolyTime fun s => rowOk (firstFrame s) (afterFrame s) :=
    polyAllF hpair (polyPack (hF.comp hF) hA) (hF.comp hA)
  exact combine Bool.and hgc (combine Bool.and (polyAllF hcov hC hE)
    (combine Bool.and (polyAllF hlen hnil hC) (polyAllF hrow (polyPack hE hC) hC)))

/-! ### Membership -/

/-- The bound on the lengths of certificates. -/
private noncomputable def bound : Polynomial ℕ :=
  2 * .X * (2 * (2 * (.X + 1) + 5 * rowBits (2 * .X) + 3) + 1)

private theorem length_le_bound {x : List Bool} {n : ℕ} {E : List (ℕ × ℕ)} {C : Cert}
    (hx : bitDecode x = some (n, E)) (hl : C.length = 2 * E.length)
    (hC : ∀ p ∈ C, p.1 < n ∧ p.2.1.size ≤ rowBits (2 * E.length) ∧
      p.2.2.1.size ≤ rowBits (2 * E.length) ∧ p.2.2.2.size ≤ rowBits (2 * E.length)) :
    (bitEncode C).length ≤ bound.eval x.length := by
  have hE : E.length ≤ x.length := decoded_snd_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    have h := MaximumWeightConnectedSubgraph.size_decodeNat_le (firstFrame x)
    rw [Option.some.inj (decode_pair_fields hx).1] at h
    have := length_frames x
    omega
  have hmono : rowBits (2 * E.length) ≤ rowBits (2 * x.length) := by
    unfold rowBits
    gcongr
  have hrow : ∀ p ∈ C, (bitEncode p).length ≤
      2 * (x.length + 1) + 5 * rowBits (2 * x.length) + 3 := by
    intro p hp
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hC p hp
    have := (Nat.size_le_size h₁.le).trans hn
    change (delimit (bitEncode p.1) ++ (delimit (bitEncode p.2.1) ++
      (delimit (bitEncode p.2.2.1) ++ bitEncode p.2.2.2))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have heval : bound.eval x.length = 2 * x.length *
      (2 * (2 * (x.length + 1) + 5 * rowBits (2 * x.length) + 3) + 1) := by
    simp [bound, rowBits]
  rw [heval]
  refine (MaximumLeafSpanningTree.length_encode_list_le C hrow).trans ?_
  rw [hl]
  gcongr

/-- **BOUNDED TOLERANCE GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem boundedToleranceGraphRecognition_mem_NP :
    boundedToleranceGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  classical
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ BoundedToleranceGraphRecognitionFeasible i)
    (check := fun i C => decide (WellFormed i ∧ Valid i.2 C)) (fun x => ?_)
    (fun hx hw => Bool.eq_iff_iff.2 ((check_iff hx hw).trans decide_eq_true_iff.symm))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hpair))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat hpair))) polyCheck bound
    (fun i C h => (of_decide_eq_true h).imp_right sound) fun x i hx h => ?_
  · unfold boundedToleranceGraphRecognitionDec
    cases bitDecode (α := ToleranceGraphRecognitionInstance) x <;> simp
  · obtain ⟨C, hC, hl, hb⟩ := complete h.1 h.2
    exact ⟨C, decide_eq_true ⟨h.1, hC⟩, length_le_bound hx hl hb⟩

end MetaMathlibExt.Complexity.NPComplete.BoundedToleranceGraphRecognition
