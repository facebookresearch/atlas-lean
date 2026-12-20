/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import MathlibExt.GameTheory.EuclidGameCalkinWilf
public import MathlibExt.GameTheory.SmithRemoteness
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Golden-ratio bounds on optimal Euclid play

For a Calkin–Wilf vertex $m/n$ in row $k$ with $m>n$, if $(m,n)$ is a next-player win
and its Smith remoteness equals $k$, then $\varphi<m/n<\varphi+1$. The row index is
an upper bound for the length of play, since every move ascends at least one row.

The proof uses the golden cone of P-positions. A winning move from an N-position in row $k$
reaches a P-position. If that move skips more than one row, its destination has remoteness at
most $k-2$, so the starting remoteness is at most $k-1$. Thus, when the starting remoteness is
$k$, every winning move subtracts just one copy of the smaller entry. Applying the cone bound
to that follower gives the upper inequality. For a P-position $m/n$ in row $k$ with $m\ne n$
and remoteness $k$, there is just one legal move. Its N-position is in row $k-1$ with
remoteness $k-1$, and the same restriction on winning moves gives the P-position bounds.

For a walk from $(1,1)$ with remoteness equal to its length, steps $2i+1$ and $2i+2$ go in
opposite directions whenever both steps exist.

## References

* Michael A. Jones and Brittany C. Ohlinger, *Self-Similar Structure of P-Positions
  of the Game Euclid*, The Fibonacci Quarterly 62 (1) (2024), pp. 15–28,
  Section 2 (the P-position cone) and Propositions 6.2–6.3 and 6.5 (pp. 24–25).
* A. J. Cole and A. J. T. Davie, *A game based on the Euclidean algorithm and a winning
  strategy for it*, The Mathematical Gazette 53 (386) (1969), pp. 354–357.
* T. Lengyel, *A Nim-type game and continued fractions*, The Fibonacci Quarterly
  41 (4) (2003), pp. 310–320 (the golden cone argument).
* S. Hofmann, G. Schuster, and J. Steuding, *Euclid, Calkin & Wilf—playing with rationals*,
  Elemente der Mathematik 63 (3) (2008), pp. 109–117 (moves along Calkin–Wilf branches).
* C. A. B. Smith, *Graphs and composite games*, Journal of Combinatorial Theory 1 (1)
  (1966), pp. 51–81 (remoteness).
-/

namespace MetaMathlibExt

open SpragueGrundy
open scoped goldenRatio

private def goldenCone (a b : ℕ) : Prop :=
  (a : ℝ) < φ * b ∧ (b : ℝ) < φ * a

private theorem cone_iff_ratio {a b : ℕ} (hb : 0 < b) :
    goldenCone a b ↔ φ - 1 < (a : ℝ) / b ∧ (a : ℝ) / b < φ := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hφ : φ * (φ - 1) = 1 := by nlinarith only [Real.goldenRatio_sq]
  have hmul : φ * ((φ - 1) * (b : ℝ)) = b := by rw [← mul_assoc, hφ, one_mul]
  have hlt : (b : ℝ) < φ * a ↔ (φ - 1) * b < a := calc
    (b : ℝ) < φ * a ↔ φ * ((φ - 1) * b) < φ * a := by rw [hmul]
    _ ↔ _ := mul_lt_mul_iff_of_pos_left Real.goldenRatio_pos
  rw [goldenCone, lt_div_iff₀ hb', div_lt_iff₀ hb', hlt, and_comm]

-- Subtracting a positive integer from a ratio in this open interval of width one leaves it.
private theorem not_cone_sub {a b j : ℕ} (hb : 0 < b) (hj : 0 < j) (h : j * b < a)
    (hp : goldenCone a b) : ¬goldenCone (a - j * b) b := by
  intro hq
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hleft := ((cone_iff_ratio hb).1 hq).1
  rw [Nat.cast_sub h.le, Nat.cast_mul, sub_div, mul_div_cancel_right₀ _ hb'] at hleft
  linarith [((cone_iff_ratio hb).1 hp).2]

-- The floor is the shift into the cone. Irrationality excludes its lower endpoint.
private theorem exists_cone_sub {a b : ℕ} (hb : 0 < b) (h : φ * b ≤ (a : ℝ)) :
    ∃ j : ℕ, 0 < j ∧ j * b < a ∧ goldenCone (a - j * b) b := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hratio := (le_div_iff₀ hb').2 h
  let j := ⌊(a : ℝ) / b - (φ - 1)⌋₊
  have hfloor : 1 ≤ (a : ℝ) / b - (φ - 1) := by linarith
  have hj : 0 < j := (Nat.one_le_floor_iff _).2 hfloor
  have hlo : φ - 1 ≤ (a : ℝ) / b - (j : ℝ) := by
    have hle := Nat.floor_le (zero_le_one.trans hfloor)
    linarith
  have hhi : (a : ℝ) / b - (j : ℝ) < φ := by
    have hlt := Nat.lt_floor_add_one ((a : ℝ) / b - (φ - 1))
    linarith
  have hreal : (j : ℝ) * b < a := (lt_div_iff₀ hb').1 (by linarith [Real.one_lt_goldenRatio])
  have hlegal : j * b < a := by exact_mod_cast hreal
  refine ⟨j, hj, hlegal, (cone_iff_ratio hb).2 ?_⟩
  rw [Nat.cast_sub hlegal.le, Nat.cast_mul, sub_div, mul_div_cancel_right₀ _ hb'.ne']
  have hirr : Irrational (φ - 1) := by
    rw [← neg_sub, Real.one_sub_goldenConj]
    exact Real.goldenConj_irrational.neg
  have hne : φ - 1 ≠ (a : ℝ) / b - j := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast] using
      hirr.ne_rat ((a : ℚ) / b - j)
  exact ⟨lt_of_le_of_ne hlo hne, hhi⟩

private theorem isP_iff_cone (p : ℕ × ℕ) :
    0 < p.1 → 0 < p.2 → (IsP euclidGame p ↔ goldenCone p.1 p.2) := by
  induction p using (wfRel euclidGame).induction with
  | h p ih =>
    obtain ⟨a, b⟩ := p
    intro ha hb
    refine (isP_iff euclidGame (a, b)).trans ?_
    constructor
    · intro hall
      constructor
      · by_contra! h
        obtain ⟨j, hj, hlt, hcone⟩ := exists_cone_sub hb h
        have hq : (a - j * b, b) ∈ euclidGame.moves (a, b) := by
          exact mem_euclidGame_moves.mpr (mem_euclidMoves_iff.mpr (Or.inl ⟨hb, j, hj, hlt, rfl⟩))
        exact hall _ hq ((ih _ hq (Nat.sub_pos_of_lt hlt) hb).2 hcone)
      · by_contra! h
        obtain ⟨j, hj, hlt, hcone⟩ := exists_cone_sub ha h
        have hq : (a, b - j * a) ∈ euclidGame.moves (a, b) := by
          exact mem_euclidGame_moves.mpr (mem_euclidMoves_iff.mpr (Or.inr ⟨ha, j, hj, hlt, rfl⟩))
        exact hall _ hq ((ih _ hq ha (Nat.sub_pos_of_lt hlt)).2 ⟨hcone.2, hcone.1⟩)
    · intro hc q hq hp
      have hmove := mem_euclidGame_moves.mp hq
      rcases mem_euclidMoves_iff.1 hmove with ⟨_, j, hj, hlt, rfl⟩ | ⟨_, j, hj, hlt, rfl⟩
      · exact not_cone_sub hb hj hlt hc ((ih _ hq (Nat.sub_pos_of_lt hlt) hb).1 hp)
      · have hcone := (ih _ hq ha (Nat.sub_pos_of_lt hlt)).1 hp
        exact not_cone_sub ha hj hlt ⟨hc.2, hc.1⟩ ⟨hcone.2, hcone.1⟩

/-- Either the remoteness of a pair is zero, or the pair has a Euclid move to a pair whose
remoteness is one less. -/
private theorem exists_move_of_remoteness (p : ℕ × ℕ) :
    euclidRemoteness p = 0 ∨
      ∃ q ∈ euclidMoves p, euclidRemoteness p = 1 + euclidRemoteness q := by
  rw [euclidRemoteness_eq p]
  split_ifs with he hv
  · obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.min'_mem _ he)).1
    exact Or.inr ⟨q, hq, by rw [hEq]⟩
  · obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hv)
    exact Or.inr ⟨q, hq, by rw [hEq]⟩
  · exact Or.inl rfl

/-- **Row bound for Euclid remoteness.** For every pair in row $k$ of the Calkin–Wilf tree,
the Smith remoteness of that position in Euclid is at most $k$. -/
public theorem euclidRemoteness_le_row {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ calkinWilfRow k) :
    smithRemoteness euclidGame p ≤ k := by
  induction k using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    obtain ⟨a, b⟩ := p
    have hbound (q : ℕ × ℕ) (hq : q ∈ euclidGame.moves (a, b)) :
        smithRemoteness euclidGame q < k := by
      have hmove := mem_euclidGame_moves.mp hq
      rcases mem_euclidMoves_iff.1 hmove with ⟨_, j, hj, hlt, rfl⟩ | ⟨_, j, hj, hlt, rfl⟩
      · obtain ⟨hjk, hmem⟩ := (calkinWilfRow_sub_mul hp j).1 hlt
        exact (ih (k - j) (by omega) hmem).trans_lt (by omega)
      · obtain ⟨hjk, hmem⟩ := (calkinWilfRow_sub_mul hp j).2 hlt
        exact (ih (k - j) (by omega) hmem).trans_lt (by omega)
    rcases exists_move_of_remoteness (a, b) with h0 | ⟨q, hq, hrq⟩
    · exact h0.trans_le (Nat.zero_le k)
    · have : euclidRemoteness q < k := hbound q hq
      exact hrq.trans_le (by omega)

/-- Let $(m, n)$ lie in row $k$ of the Calkin–Wilf tree, and let $q$ be a Euclid move from
$(m, n)$ with $k \le 1 + R(q)$, where $R$ is the remoteness. Then the move subtracts the smaller
entry exactly once: either $n < m$ and $q = (m - n, n)$, or $m < n$ and $q = (m, n - m)$. -/
private theorem move_to_parent_of_remoteness {k m n : ℕ} {q : ℕ × ℕ}
    (hk : (m, n) ∈ calkinWilfRow k) (hq : q ∈ euclidMoves (m, n))
    (hle : k ≤ 1 + euclidRemoteness q) :
    (n < m ∧ q = (m - n, n)) ∨ (m < n ∧ q = (m, n - m)) := by
  rcases mem_euclidMoves_iff.1 hq with ⟨-, j, hj, hmul, rfl⟩ | ⟨-, j, hj, hmul, rfl⟩
  · obtain ⟨hjk, hrow⟩ := (calkinWilfRow_sub_mul hk j).1 hmul
    have : euclidRemoteness (m - j * n, n) ≤ k - j := euclidRemoteness_le_row hrow
    obtain rfl : j = 1 := by omega
    exact Or.inl ⟨by simpa using hmul, by rw [one_mul]⟩
  · obtain ⟨hjk, hrow⟩ := (calkinWilfRow_sub_mul hk j).2 hmul
    have : euclidRemoteness (m, n - j * m) ≤ k - j := euclidRemoteness_le_row hrow
    obtain rfl : j = 1 := by omega
    exact Or.inr ⟨by simpa using hmul, by rw [one_mul]⟩

-- A winning move from a maximal-remoteness N-position must go to its parent.
private theorem max_remoteness_N_reply {k m n : ℕ} (hk : (m, n) ∈ calkinWilfRow k)
    (hnP : ¬ IsP euclidGame (m, n)) (hr : smithRemoteness euclidGame (m, n) = k) :
    (n < m ∧ IsP euclidGame (m - n, n)) ∨ (m < n ∧ IsP euclidGame (m, n - m)) := by
  have hreply : ¬∀ q ∈ euclidGame.moves (m, n), ¬IsP euclidGame q :=
    mt (isP_iff euclidGame (m, n)).2 hnP
  push Not at hreply
  obtain ⟨q, hq, hP⟩ := hreply
  have hv : smithRemoteness euclidGame q ∈
      ((euclidGame.moves (m, n)).image (smithRemoteness euclidGame)).filter Even :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq,
      (even_smithRemoteness_iff_isP _ _).2 hP⟩
  have hle : k ≤ 1 + smithRemoteness euclidGame q := by
    rw [← hr, smithRemoteness_eq euclidGame (m, n), dite_eq_left ⟨_, hv⟩]
    exact Nat.add_le_add_left (Finset.min'_le _ _ hv) 1
  rcases move_to_parent_of_remoteness hk (mem_euclidGame_moves.mp hq) hle with
    ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
  · exact Or.inl ⟨hlt, hP⟩
  · exact Or.inr ⟨hlt, hP⟩

/-- **Golden-ratio bounds for N-positions of maximal remoteness above 1.** Let $\varphi$ be the
golden ratio. If the pair $(m, n)$, read as the fraction $m/n$, lies in row $k$ of the Calkin–Wilf
tree, $n < m$, the position $(m, n)$ of Euclid is not a P-position, and its Smith remoteness in
Euclid equals $k$, then $\varphi < m/n < \varphi + 1$.

Source: Michael A. Jones and Brittany C. Ohlinger, *Self-Similar Structure of P-Positions
of the Game Euclid*, The Fibonacci Quarterly 62.1 (2024), Proposition 6.3. -/
public theorem golden_bounds_of_max_remoteness_N (k m n : ℕ) (hk : (m, n) ∈ calkinWilfRow k)
    (hmn : n < m) (hN : euclidPPosition m n = false)
    (hr : SpragueGrundy.smithRemoteness euclidGame (show euclidGame.Pos from (m, n)) = k) :
    Real.goldenRatio < (m : ℝ) / n ∧ (m : ℝ) / n < Real.goldenRatio + 1 := by
  have hnP : ¬IsP euclidGame (m, n) := fun h => by
    have ht := (euclidPPosition_eq_true_iff m n).2 h
    rw [hN] at ht
    exact Bool.false_ne_true ht
  obtain ⟨-, hreply⟩ := (max_remoteness_N_reply hk hnP hr).resolve_right
    (fun h => (not_lt_of_ge hmn.le) h.1)
  have ⟨hm, hn⟩ : 0 < m ∧ 0 < n := calkinWilfRow_pos hk
  have hqcone := ((isP_iff_cone (m - n, n) (Nat.sub_pos_of_lt hmn) hn).1 hreply).1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmn' : (n : ℝ) < m := by exact_mod_cast hmn
  have hnocone : ¬goldenCone m n := mt (isP_iff_cone (m, n) hm hn).2 hnP
  have hlow : φ * (n : ℝ) < m := by
    refine lt_of_le_of_ne (le_of_not_gt fun h => hnocone ⟨h, ?_⟩) ?_
    · have hφm := mul_lt_mul_of_pos_right Real.one_lt_goldenRatio
        (show (0 : ℝ) < m from hn'.trans hmn')
      linarith
    · exact (Real.goldenRatio_irrational.mul_natCast hn.ne').ne_nat m
  refine ⟨(lt_div_iff₀ hn').2 hlow, (div_lt_iff₀ hn').2 ?_⟩
  rw [Nat.cast_sub hmn.le] at hqcone
  linarith only [hqcone]

-- Evaluate the public recurrence when the finite move set has just one element.
private theorem remoteness_of_forced_euclid_move {p q : ℕ × ℕ}
    (hs : euclidMoves p = {q}) :
    euclidRemoteness p = 1 + euclidRemoteness q := by
  rw [euclidRemoteness_eq, hs, Finset.image_singleton]
  by_cases he : Even (euclidRemoteness q)
  · rw [Finset.filter_singleton, ite_eq_left he, dite_eq_left (Finset.singleton_nonempty _),
      Finset.min'_singleton]
  · rw [Finset.filter_singleton, ite_eq_right he, dite_eq_right (by simp),
      dite_eq_left (Finset.singleton_nonempty _), Finset.max'_singleton]

/-- **Remoteness when neither Euclid pile exceeds twice the other.** For positive $m,n$ with
$m \le 2n$ and $n \le 2m$, equality of the piles gives remoteness zero. Otherwise the only move
subtracts the smaller pile once from the larger, and increases the remaining remoteness by one
when counted from the starting position. -/
public theorem euclid_smithRemoteness_of_nearby_piles {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m ≤ 2 * n) (hnm : n ≤ 2 * m) :
    euclidRemoteness (m, n) =
      if m < n then 1 + euclidRemoteness (m, n - m)
      else if n < m then 1 + euclidRemoteness (m - n, n) else 0 := by
  rcases lt_trichotomy m n with hlt | rfl | hlt
  · rw [ite_eq_left hlt]
    apply remoteness_of_forced_euclid_move
    refine Finset.ext fun q => (mem_euclidMoves_iff (q := q)).trans
      (Iff.trans ?_ Finset.mem_singleton.symm)
    constructor
    · rintro (⟨-, j, hj, hmul, -⟩ | ⟨-, j, hj, hmul, rfl⟩)
      · exact (not_lt_of_ge (hlt.le.trans (Nat.le_mul_of_pos_left n hj)) hmul).elim
      · have hj' : j = 1 := by
          by_contra hne
          exact (not_lt_of_ge (hnm.trans (Nat.mul_le_mul_right m (by omega)))) hmul
        rw [hj', one_mul]
    · rintro rfl
      exact Or.inr ⟨hm, 1, by simp, by simpa using hlt, by simp⟩
  · simp only [lt_irrefl, ite_false]
    have hmoves : euclidMoves (m, m) = ∅ := by
      refine Finset.ext fun q => (mem_euclidMoves_iff (q := q)).trans ?_
      refine iff_of_false ?_ (Finset.notMem_empty _)
      rintro (⟨-, j, hj, hmul, -⟩ | ⟨-, j, hj, hmul, -⟩) <;>
        exact (not_lt_of_ge (Nat.le_mul_of_pos_left _ hj)) hmul
    rw [euclidRemoteness_eq, hmoves]
    simp
  · rw [ite_eq_right hlt.not_gt, ite_eq_left hlt]
    apply remoteness_of_forced_euclid_move
    refine Finset.ext fun q => (mem_euclidMoves_iff (q := q)).trans
      (Iff.trans ?_ Finset.mem_singleton.symm)
    constructor
    · rintro (⟨-, j, hj, hmul, rfl⟩ | ⟨-, j, hj, hmul, -⟩)
      · have hj' : j = 1 := by
          by_contra hne
          exact (not_lt_of_ge (hmn.trans (Nat.mul_le_mul_right n (by omega)))) hmul
        rw [hj', one_mul]
      · exact (not_lt_of_ge (hlt.le.trans (Nat.le_mul_of_pos_left m hj)) hmul).elim
    · rintro rfl
      exact Or.inl ⟨hn, 1, by simp, by simpa using hlt, by simp⟩

/-- **Golden-ratio bounds for P-positions of maximal remoteness.** Let $\varphi$ be the golden
ratio. If the pair $(m, n)$, read as the fraction $m/n$, lies in row $k$ of the Calkin–Wilf tree,
$m \ne n$, the position $(m, n)$ of Euclid is a P-position, and its Smith remoteness in Euclid
equals $k$, then $(\varphi + 2)/(\varphi + 1) < m/n < \varphi$ or
$1/\varphi < m/n < (\varphi + 1)/(\varphi + 2)$.

The hypothesis $m \ne n$ corrects the printed statement, which fails at the root $1/1$ (a
P-position with $0$ moves in row $0$, and $1$ lies in neither interval).

Source: Michael A. Jones and Brittany C. Ohlinger, *Self-Similar Structure of P-Positions
of the Game Euclid*, The Fibonacci Quarterly 62.1 (2024), Proposition 6.5. -/
public theorem golden_bounds_of_max_remoteness_P (k m n : ℕ)
    (hk : (m, n) ∈ calkinWilfRow k) (hmn : m ≠ n) (hP : euclidPPosition m n = true)
    (hr : SpragueGrundy.smithRemoteness euclidGame (show euclidGame.Pos from (m, n)) = k) :
    ((Real.goldenRatio + 2) / (Real.goldenRatio + 1) < (m : ℝ) / n ∧
        (m : ℝ) / n < Real.goldenRatio) ∨
      (1 / Real.goldenRatio < (m : ℝ) / n ∧
        (m : ℝ) / n < (Real.goldenRatio + 1) / (Real.goldenRatio + 2)) := by
  have ⟨hm, hn⟩ : 0 < m ∧ 0 < n := calkinWilfRow_pos hk
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp := (euclidPPosition_eq_true_iff m n).mp hP
  have hc := (isP_iff_cone (m, n) hm hn).mp hp
  have hφ := Real.goldenRatio_pos
  have hφ₁ : 0 < φ + 1 := by positivity
  have hφ₂ : 0 < φ + 2 := by positivity
  have hr' : euclidRemoteness (m, n) = k := hr
  have hstep {q : ℕ × ℕ} (hq : q ∈ euclidGame.moves (m, n))
      (hs : k = 1 + smithRemoteness euclidGame q) :
      ¬ IsP euclidGame q ∧ smithRemoteness euclidGame q = k - 1 :=
    ⟨(isP_iff euclidGame (m, n)).mp hp q hq, by omega⟩
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · have hcap : n < 2 * m := by
      have hc' : (n : ℝ) < 2 * (m : ℝ) :=
        hc.2.trans (mul_lt_mul_of_pos_right Real.goldenRatio_lt_two hm')
      exact_mod_cast hc'
    have hq : (m, n - m) ∈ euclidGame.moves (m, n) := by
      exact mem_euclidGame_moves.mpr (mem_euclidMoves_iff.mpr
        (Or.inr ⟨hm, 1, by simp, by simpa using hlt, by simp⟩))
    have hs := euclid_smithRemoteness_of_nearby_piles hm hn (by omega) hcap.le
    rw [hr', ite_eq_left hlt] at hs
    have hrow : (m, n - m) ∈ calkinWilfRow (k - 1) := by
      simpa only [one_mul] using ((calkinWilfRow_sub_mul hk 1).2 (by simpa using hlt)).2
    obtain ⟨hnP, hrem⟩ := hstep hq hs
    obtain ⟨hsub, hreply⟩ | ⟨hsub, -⟩ := max_remoteness_N_reply hrow hnP hrem
    · have hg := ((isP_iff_cone (m - (n - m), n - m)
        (Nat.sub_pos_of_lt hsub) (Nat.sub_pos_of_lt hlt)).mp hreply).1
      rw [Nat.cast_sub hsub.le, Nat.cast_sub hlt.le] at hg
      right
      exact ⟨(div_lt_div_iff₀ hφ hn').2 (by simpa only [mul_one, mul_comm] using hc.2),
        (div_lt_div_iff₀ hn' hφ₂).2 (by nlinarith only [hg])⟩
    · omega
  · have hcap : m < 2 * n := by
      have hc' : (m : ℝ) < 2 * (n : ℝ) :=
        hc.1.trans (mul_lt_mul_of_pos_right Real.goldenRatio_lt_two hn')
      exact_mod_cast hc'
    have hq : (m - n, n) ∈ euclidGame.moves (m, n) := by
      exact mem_euclidGame_moves.mpr (mem_euclidMoves_iff.mpr
        (Or.inl ⟨hn, 1, by simp, by simpa using hlt, by simp⟩))
    have hs := euclid_smithRemoteness_of_nearby_piles hm hn hcap.le (by omega)
    rw [hr', ite_eq_right hlt.not_gt, ite_eq_left hlt] at hs
    have hrow : (m - n, n) ∈ calkinWilfRow (k - 1) := by
      simpa only [one_mul] using ((calkinWilfRow_sub_mul hk 1).1 (by simpa using hlt)).2
    obtain ⟨hnP, hrem⟩ := hstep hq hs
    obtain ⟨hsub, -⟩ | ⟨hsub, hreply⟩ := max_remoteness_N_reply hrow hnP hrem
    · omega
    · have hg := ((isP_iff_cone (m - n, n - (m - n))
        (Nat.sub_pos_of_lt hlt) (Nat.sub_pos_of_lt hsub)).mp hreply).2
      rw [Nat.cast_sub hsub.le, Nat.cast_sub hlt.le] at hg
      left
      exact ⟨(div_lt_div_iff₀ hφ₁ hn').2 (by nlinarith only [hg]), (div_lt_iff₀ hn').2 hc.1⟩

private abbrev walk (w : List Bool) : ℕ × ℕ :=
  w.foldl (fun q b => if b then (q.1 + q.2, q.2) else (q.1, q.1 + q.2)) (1, 1)

-- A remoteness-maximizing endpoint has an optimal move to its immediate parent.
private theorem remoteness_walk_parent (w : List Bool) (b : Bool)
    (hr : euclidRemoteness (walk (w ++ [b])) = (w ++ [b]).length) :
    euclidRemoteness (walk w) = w.length := by
  have hrow := foldl_mem_calkinWilfRow (w ++ [b])
  simp only [List.length_append, List.length_singleton] at hr hrow
  obtain ⟨q, hmove, hq⟩ : ∃ q ∈ euclidMoves (walk (w ++ [b])),
      euclidRemoteness q = w.length := by
    rcases exists_move_of_remoteness (walk (w ++ [b])) with h0 | ⟨q, hq, hrq⟩
    · omega
    · exact ⟨q, hq, by omega⟩
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hrow
  simp only [walk, List.foldl_append, List.foldl_cons, List.foldl_nil] at hmove
  cases b
  · simp only [Bool.false_eq_true, ite_false] at hrow hmove
    obtain ⟨hlt, -⟩ | ⟨-, rfl⟩ := move_to_parent_of_remoteness hrow hmove (by omega)
    · omega
    · rwa [Nat.add_sub_cancel_left] at hq
  · simp only [ite_true] at hrow hmove
    obtain ⟨-, rfl⟩ | ⟨hlt, -⟩ := move_to_parent_of_remoteness hrow hmove (by omega)
    · rwa [Nat.add_sub_cancel] at hq
    · omega

private theorem remoteness_walk_prefix (w v : List Bool)
    (hr : euclidRemoteness (walk (w ++ v)) = (w ++ v).length) :
    euclidRemoteness (walk w) = w.length := by
  induction v using List.reverseRecOn with
  | nil => simpa only [List.append_nil] using hr
  | append_singleton v b ih =>
    rw [← List.append_assoc] at hr
    exact ih (remoteness_walk_parent (w ++ v) b hr)

/-- **Maximal-remoteness paths alternate in pairs.** In the Calkin–Wilf tree the vertex $a/b$ has
son $a/(a+b)$ and daughter $(a+b)/b$. Let $w = (w_0, \dots, w_{\ell-1})$ be a sequence of steps,
each "son" or "daughter", and let $a/b$ be the vertex reached from the root $1/1$ by following
$w$. If the Smith remoteness of the position $(a, b)$ of Euclid equals $\ell$, then
$w_{2i} \ne w_{2i+1}$ for every $i$ with $2i + 1 < \ell$; that is, steps $2i+1$ and $2i+2$ are
one son step and one daughter step, in either order.

Source: Michael A. Jones and Brittany C. Ohlinger, *Self-Similar Structure of P-Positions
of the Game Euclid*, The Fibonacci Quarterly 62.1 (2024), Proposition 6.2. -/
public theorem max_remoteness_path_alternates (w : List Bool)
    (hw : euclidRemoteness
      (w.foldl (fun q b => if b then (q.1 + q.2, q.2) else (q.1, q.1 + q.2)) (1, 1)) = w.length)
    (i : ℕ) (hi : 2 * i + 1 < w.length) :
    w[2 * i]! ≠ w[2 * i + 1]! := by
  intro heq
  have hi' : 2 * i < w.length := by omega
  have htake : w.take (2 * i + 1 + 1) = w.take (2 * i) ++ [w[2 * i]!, w[2 * i]!] := by
    calc
      _ = (w.take (2 * i) ++ [w[2 * i]!]) ++ [w[2 * i + 1]!] := by
        rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hi',
          getElem!_pos w _ hi', getElem!_pos w _ hi]
      _ = _ := by simp only [List.append_assoc, List.singleton_append, ← heq]
  have hr := remoteness_walk_prefix (w.take (2 * i + 1 + 1)) (w.drop (2 * i + 1 + 1))
    (by rw [List.take_append_drop]; exact hw)
  have hEven : Even (euclidRemoteness (walk (w.take (2 * i + 1 + 1)))) := by
    rw [hr, List.length_take, min_eq_left (by omega)]
    exact ⟨i + 1, by omega⟩
  have hp := (even_smithRemoteness_iff_isP _ _).1 hEven
  have hpos := calkinWilfRow_pos (foldl_mem_calkinWilfRow (w.take (2 * i + 1 + 1)))
  have hc := (isP_iff_cone _ hpos.1 hpos.2).1 hp
  have hbase := calkinWilfRow_pos (foldl_mem_calkinWilfRow (w.take (2 * i)))
  have hx : 0 < ((walk (w.take (2 * i))).1 : ℝ) := by exact_mod_cast hbase.1
  have hy : 0 < ((walk (w.take (2 * i))).2 : ℝ) := by exact_mod_cast hbase.2
  rw [htake] at hc
  cases hb : w[2 * i]! with
  | false =>
    have hlt := hc.2
    simp only [hb, List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.false_eq_true,
      ite_false, Nat.cast_add] at hlt
    linarith [mul_lt_mul_of_pos_right Real.goldenRatio_lt_two hx]
  | true =>
    have hlt := hc.1
    simp only [hb, List.foldl_append, List.foldl_cons, List.foldl_nil, ite_true,
      Nat.cast_add] at hlt
    linarith [mul_lt_mul_of_pos_right Real.goldenRatio_lt_two hy]

end MetaMathlibExt
