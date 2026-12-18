/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Reducing the depth of a directed acyclic graph by deleting edges

Number each vertex by the maximum length of a directed walk ending there. Label an edge
by the highest binary digit at which its endpoint numbers differ. Deleting all edges in
several label classes allows those digit positions to be discarded: the shortened numbers
still increase strictly along every surviving edge.
-/

@[expose] public section

namespace Cslib.Circuit.DepthReduction

open Relation Finset

variable {I V : Type*}

/-- **Depth bound for an edge-labelled directed graph.**
A finite set $E$ of edge identifiers has endpoint maps $s,t$ into a vertex type. A step from
$x$ to $y$ uses an identifier $e\in E$ with $s(e)=x$ and $t(e)=y$. Depth at most $d$ means
that every directed walk has at most $d$ edges; a stationary walk has length zero. A finite
depth bound excludes cycles. Parallel edges are counted separately by their identifiers.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §13.4.3, Lemma 13.14 (Valiant), p. 247,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states a circuit-edge deletion bound $km/\log d$ giving depth at most $d/2^{k-1}$.
Edge-labelled multigraphs, separately counted parallel edges and zero-length stationary walks
are the depth convention defined here. -/
def DepthLE (E : Finset I) (s t : I → V) (d : ℕ) : Prop :=
  ∀ ⦃x y n⦄, RelatesInSteps (fun u v => ∃ e ∈ E, s e = u ∧ t e = v) x y n → n ≤ d

-- Derive the level labelling from the depth hypothesis; it is not additional input.
private theorem levels {E : Finset I} {s t : I → V} {d : ℕ} (bound : DepthLE E s t d) :
    ∃ level : V → ℕ, (∀ v, level v ≤ d) ∧ ∀ e ∈ E, level (s e) < level (t e) := by
  classical
  let R := fun u v => ∃ e ∈ E, s e = u ∧ t e = v
  let p := fun v n => ∃ u, RelatesInSteps R u v n
  let f := fun v => Nat.findGreatest (p v) d
  refine ⟨f, fun _ => Nat.findGreatest_le d, ?_⟩
  intro e he
  obtain ⟨u, path⟩ : p (s e) (f (s e)) :=
    Nat.findGreatest_spec (Nat.zero_le d) ⟨s e, .refl _⟩
  have longer := path.tail u (s e) (t e) _ ⟨e, he, rfl, rfl⟩
  exact Nat.le_findGreatest (P := p (t e)) (bound longer) ⟨u, longer⟩

-- A cut splits the numbers in [0,2B) into two halves. `low` retains the local coordinate.
private def low (B x : ℕ) := if x < B then x else x - B

private def label : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | h + 1, x, y => if x < 2 ^ h ∧ 2 ^ h ≤ y then h else label h (low (2 ^ h) x) (low (2 ^ h) y)

private abbrev cap (S : Finset ℕ) (h : ℕ) := 2 ^ ((range h) \ S).card

private def compact (S : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h + 1, x =>
    (if x < 2 ^ h ∨ h ∈ S then 0 else cap S h) + compact S h (low (2 ^ h) x)

private theorem cap_succ (S : Finset ℕ) (h : ℕ) :
    cap S (h + 1) = if h ∈ S then cap S h else 2 * cap S h := by
  dsimp only [cap]; rw [range_add_one]; by_cases hh : h ∈ S
  · simp [hh, insert_sdiff_of_mem _ hh]
  · rw [insert_sdiff_of_notMem _ hh, card_insert_of_notMem (by simp), pow_succ']; simp [hh]

private theorem low_bound {x h : ℕ} (hx : x < 2 ^ (h + 1)) : low (2 ^ h) x < 2 ^ h := by
  rw [pow_succ] at hx; unfold low; split <;> omega

private theorem compact_bound (S : Finset ℕ) (h x : ℕ) (hx : x < 2 ^ h) :
    compact S h x < cap S h := by
  induction h generalizing x with
  | zero => simp [compact, cap]
  | succ h ih =>
    have rest := ih _ (low_bound hx)
    by_cases hh : h ∈ S
    · simpa [compact, cap_succ, hh] using rest
    · by_cases lo : x < 2 ^ h <;> simp [compact, cap_succ, hh, lo] <;> omega

private theorem label_lt (h x y : ℕ) (hxy : x < y) (hy : y < 2 ^ h) : label h x y < h := by
  induction h generalizing x y with
  | zero => simp at hy; omega
  | succ h ih =>
    rw [label]; split
    · omega
    · have ord : low (2 ^ h) x < low (2 ^ h) y := by unfold low; split_ifs <;> omega
      exact Nat.lt_succ_of_lt (ih _ _ ord (low_bound hy))

private theorem preserved (S : Finset ℕ) (h x y : ℕ) (hxy : x < y) (hy : y < 2 ^ h)
    (keep : label h x y ∉ S) : compact S h x < compact S h y := by
  induction h generalizing x y with
  | zero => simp at hy; omega
  | succ h ih =>
    by_cases cross : x < 2 ^ h ∧ 2 ^ h ≤ y
    · have hh : h ∉ S := by simpa [label, cross] using keep
      have lx := compact_bound S h _ (low_bound (hxy.trans hy))
      simpa [compact, cross.1, not_lt.mpr cross.2, hh] using
        (show compact S h (low (2 ^ h) x) < cap S h + compact S h (low (2 ^ h) y) by omega)
    · have ord : low (2 ^ h) x < low (2 ^ h) y := by unfold low; split_ifs <;> omega
      have strict := ih _ _ ord (low_bound hy) (by simpa [label, cross] using keep)
      have side : x < 2 ^ h ↔ y < 2 ^ h := by omega
      simpa only [compact, side, Nat.add_lt_add_iff_left] using strict

private theorem cheapest (C : Finset ℕ) (w : ℕ → ℕ) (k : ℕ) (hk : k ≤ C.card) :
    ∃ S ⊆ C, S.card = k ∧ ∀ a ∈ S, ∀ b ∈ C \ S, w a ≤ w b := by
  induction k with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨T, sub, card, before⟩ := ih (by omega)
    have hr : (C \ T).Nonempty := sdiff_nonempty.mpr fun h => by
      have := card_le_card h; omega
    obtain ⟨p, hp, least⟩ := exists_min_image (C \ T) w hr
    refine ⟨insert p T, insert_subset (mem_sdiff.mp hp).1 sub, ?_, ?_⟩
    · rw [card_insert_of_notMem (mem_sdiff.mp hp).2, card]
    · intro a ha b hb
      have hb' : b ∈ C \ T := mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1,
        fun h => (mem_sdiff.mp hb).2 (mem_insert_of_mem h)⟩
      rcases mem_insert.mp ha with rfl | ha
      · exact least _ hb'
      · exact before _ ha _ hb'

private theorem cheap_sum (C : Finset ℕ) (w : ℕ → ℕ) (k : ℕ) (hk : k ≤ C.card) :
    ∃ S ⊆ C, S.card = k ∧ (∑ a ∈ S, w a) * C.card ≤ k * ∑ a ∈ C, w a := by
  obtain ⟨S, hS, hs, cmp⟩ := cheapest C w k hk
  refine ⟨S, hS, hs, ?_⟩
  let T := C \ S
  have compareSums : ∑ a ∈ S, ∑ _b ∈ T, w a ≤ ∑ _a ∈ S, ∑ b ∈ T, w b :=
    sum_le_sum fun a ha => sum_le_sum fun b hb => cmp a ha b hb
  simp only [sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum] at compareSums
  have total : (∑ a ∈ T, w a) + ∑ a ∈ S, w a = ∑ a ∈ C, w a := sum_sdiff hS
  have cnt : T.card + S.card = C.card := card_sdiff_add_card_eq_card hS
  rw [← total, ← cnt, ← hs, Nat.mul_add, Nat.mul_add]
  simpa only [Nat.mul_comm] using Nat.add_le_add_right compareSums (S.card * ∑ a ∈ S, w a)

-- Ranks strictly increase along surviving walks, not merely along individual retained edges.
private theorem path_rank {R : V → V → Prop} (p : V → ℕ) (rise : ∀ x y, R x y → p x < p y)
    {x y n} (h : RelatesInSteps R x y n) : n + p x ≤ p y := by
  induction h with
  | refl => simp
  | tail u v _ _ edge ih => have := rise u v edge; omega

/-- **Edge deletion reduces directed depth.**
Let $E$ contain $m$ directed edges, with source and target specified for each edge identifier.
Suppose every directed walk uses at most $d$ edges, where $d\ge1$, and put
$h=1+\lfloor\log_2 d\rfloor$. For any natural $k$, one can delete at most
$\lfloor km/h\rfloor$ edge identifiers so that every walk in the remaining graph uses at most
$\lfloor d/2^{k-1}\rfloor$ edges. Depth counts edges, including zero for an isolated vertex;
parallel edges need not be identified. Natural subtraction $k-1$ means $\max\{k-1,0\}$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §13.4.3, Lemma 13.14 (Valiant), p. 13.13 (247),
<https://theory.cs.princeton.edu/complexity/book.pdf>, for $km/\log d$ deleted edges and depth
$d/2^{k-1}$; the integer form with $h=1+\lfloor\log_2 d\rfloor$, including $d=1$, is proved here. -/
theorem exists_depth_reducing_deletion [DecidableEq I] (E : Finset I) (s t : I → V)
    (d k : ℕ) (hd : 0 < d) (bound : DepthLE E s t d) :
    ∃ D ⊆ E, D.card ≤ k * E.card / (Nat.log 2 d + 1) ∧ DepthLE (E \ D) s t (d / 2 ^ (k - 1)) := by
  classical
  by_cases hz : k = 0
  case pos => subst k; exact ⟨∅, empty_subset _, by simp, by simpa using bound⟩
  by_cases bits : k ≤ Nat.log 2 d + 1
  case neg =>
    refine ⟨E, Subset.rfl, (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr ?_, ?_⟩
    · rw [Nat.mul_comm E.card]; exact Nat.mul_le_mul_right _ (by omega)
    · rw [sdiff_self]; intro x y n path
      cases n with
      | zero => exact Nat.zero_le _
      | succ n => obtain ⟨_, _, _, he, _⟩ := path.succ; simp at he
  let h := Nat.log 2 d + 1
  have top : d < 2 ^ h := Nat.lt_pow_succ_log_self (by decide) d
  have bot : 2 ^ h ≤ 2*d := by
    rw [show 2 ^ h = 2 * 2^(Nat.log 2 d) from pow_succ' ..]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hd.ne')
  obtain ⟨level, capLevel, inc⟩ := levels bound
  let bucket := fun e => label h (level (s e)) (level (t e))
  have inRange {e} (he : e ∈ E) : bucket e ∈ range h :=
    mem_range.mpr (label_lt _ _ _ (inc _ he) ((capLevel _).trans_lt top))
  let weight := fun j => (E.filter (fun e => bucket e = j)).card
  obtain ⟨S, sub, cnt, cost⟩ := cheap_sum (range h) weight k (by simpa using bits)
  let D := E.filter (fun e => bucket e ∈ S)
  have sumD : ∑ j ∈ S, weight j = D.card := sum_card_fiberwise_eq_card_filter E S bucket
  have sumE : E.card = ∑ j ∈ range h, weight j := card_eq_sum_card_fiberwise fun _ he => inRange he
  refine ⟨D, filter_subset _ _, (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr ?_, ?_⟩
  · simpa only [sumD, card_range, ← sumE] using cost
  · intro x y n path
    let p := fun v => compact S h (level v)
    have rise {a b} (step : ∃ e ∈ E \ D, s e = a ∧ t e = b) : p a < p b := by
      obtain ⟨e, he, rfl, rfl⟩ := step
      obtain ⟨mem, kept⟩ := mem_sdiff.mp he
      exact preserved S h _ _ (inc e mem) ((capLevel _).trans_lt top)
        (fun bad => kept (mem_filter.mpr ⟨mem, bad⟩))
    have climbs := path_rank p (fun _ _ h => rise h) path
    have pc : p y < cap S h := compact_bound S h _ ((capLevel y).trans_lt top)
    have free : ((range h) \ S).card = h - k := by rw [card_sdiff_of_subset sub, card_range, cnt]
    have small : n < 2^(h-k) := by change p y < 2^_ at pc; rw [free] at pc; omega
    have powBudget := Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos k)
    rw [Nat.pow_sub_mul_pow _ bits] at powBudget
    cases k with
    | zero => omega
    | succ k =>
      have limit : n * 2 ^ k * 2 < 2 * d := calc
        n * 2 ^ k * 2 = n * 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_assoc]
        _ < 2 ^ h := powBudget
        _ ≤ 2 * d := bot
      apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      change n * 2 ^ k ≤ d
      omega

end Cslib.Circuit.DepthReduction
