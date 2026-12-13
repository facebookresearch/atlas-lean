/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Timing the purchase of jointly counted support -/

@[expose] public section
namespace MathlibExt.GameTheory.JointCanvassTiming
open Finset

/-- **Outreach cost with a given number of joint supporters.** The two chambers
need $a,b$ additional votes. A joint supporter counts in both chambers and costs
$c$; a supporter specific to either chamber costs one. After buying $z$ joint
supporters, pay for each remaining individual shortfall. Extra joint votes above
a chamber's requirement still cost money and carry no further benefit there.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
choices. The support rule and the timing of the purchase are specified here. -/
def outlay (c : ℝ) (a b z : ℕ) := c * z + ((a - z : ℕ) : ℝ) + ((b - z : ℕ) : ℝ)

/-- **Advance joint-support bills and contingent bills price different aspects of the polls.**
Suppose $1<c<2$ and the two integer vote shortfalls have a finite public law. With
up to $k$ joint supporters available after the shortfalls are known, uniquely buy
the least of $k,a,b$. Raising a mandatory advance purchase from $k$ to $k+1$
changes expected expense by $c$ minus the sum of the two marginal shortfall-tail
probabilities at $k$. In contrast, one more contingent supporter saves $2-c$
times the probability that both shortfalls exceed $k$. If $u,v$ separate seats
are already secured, the first contingent seat measures the off-diagonal joint
tail at $(u,v)$. Four such readings determine each positive pair of shortfalls.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the
unilateral cost comparison. The contingent purchase and poll readouts are derived here. -/
theorem timing {I : Type*} [Fintype I] (p : I → ℝ) (A B : I → ℕ) (nn : ∀ i, 0 ≤ p i)
    (mass : (∑ i, p i) = 1) (c : ℝ) (low : 1 < c) (high : c < 2) :
    let avg := fun f : I → ℝ => ∑ i, p i * f i
    let pre := fun k => avg (fun i => outlay c (A i) (B i) k)
    let take := fun a b k : ℕ => min k (min a b)
    let late := fun u v k : ℕ => avg (fun i =>
      outlay c (A i - u) (B i - v) (take (A i - u) (B i - v) k))
    let prob := fun (e : I → Prop) [DecidablePred e] => avg (fun i => if e i then 1 else 0)
    let read := fun u v => late u v 0 - late u v 1
    (∀ a b k z : ℕ, z≤k → outlay c a b (take a b k)≤outlay c a b z ∧
      (outlay c a b (take a b k)=outlay c a b z ↔ z=take a b k)) ∧
      (∀ k, pre (k + 1) - pre k=c - prob (fun i => k<A i) - prob (fun i => k<B i)) ∧
      (∀ k, late 0 0 k - late 0 0 (k + 1)=(2 - c) * prob (fun i => k<A i ∧ k<B i)) ∧
      (∀ u v, read u v=(2 - c) * prob (fun i => u<A i ∧ v<B i)) ∧
      (∀ u v, 0≤read u v) ∧
        ∀ u v, read u v - read (u + 1) v - read u (v + 1) + read (u + 1) (v + 1)=
          (2 - c) * prob (fun i => A i=u + 1 ∧ B i=v + 1) := by
  classical
  intro avg pre take late prob read
  have clipped a b k : outlay c a b (take a b k)=(a : ℝ) + b - (2 - c) * (take a b k) := by
    have x : take a b k≤a := (min_le_right ..).trans (min_le_left ..)
    have y : take a b k≤b := (min_le_right ..).trans (min_le_right ..)
    dsimp only [outlay]; rw [Nat.cast_sub x, Nat.cast_sub y]; ring
  have savings u v k : late u v k - late u v (k + 1)=
      (2 - c) * prob (fun i => k<A i - u ∧ k<B i - v) := by
    dsimp [late, avg, prob]; rw [← sum_sub_distrib, mul_sum]; apply sum_congr rfl; intro i _
    simp only [clipped]; by_cases both : k<A i - u ∧ k<B i - v
    · simp only [both]
      have l : k + 1≤min (A i - u) (B i - v) := le_min both.1 both.2
      dsimp [take]
      rw [min_eq_left l, min_eq_left (by omega : k≤min (A i - u) (B i - v))]; push_cast; ring
    · have r : min (A i - u) (B i - v)≤k := by omega
      dsimp [take]; simp only [both,↓reduceIte, min_eq_right r,
        min_eq_right (by omega : min (A i - u) (B i - v)≤k + 1)]; ring
  have one u v : read u v=(2 - c) * prob (fun i => u<A i ∧ v<B i) := by
    simpa only [Nat.zero_add, Nat.sub_pos_iff_lt] using savings u v 0
  refine ⟨?_, ?_, ?_, one, ?_, ?_⟩
  · intro a b k z zk; rw [clipped]; let t := take a b k
    have ta : t≤a := (min_le_right ..).trans (min_le_left ..)
    have tb : t≤b := (min_le_right ..).trans (min_le_right ..)
    rcases le_total z t with early|past
    · have delta : outlay c a b z - ((a : ℝ) + b - (2 - c) * t)=(2 - c) * ((t : ℝ) - z) := by
        dsimp [outlay]; rw [Nat.cast_sub (early.trans ta), Nat.cast_sub (early.trans tb)]; ring
      have ec : (z : ℝ)≤t := by exact_mod_cast early
      refine ⟨by nlinarith only [delta,
        mul_nonneg (sub_nonneg.mpr high.le) (sub_nonneg.mpr ec)], ?_, ?_⟩
      · intro eq; by_contra ne; have lt : (z : ℝ)<t := by exact_mod_cast lt_of_le_of_ne early ne
        nlinarith only [delta, eq, mul_pos (sub_pos.mpr high) (sub_pos.mpr lt)]
      · rintro rfl; rw [clipped]
    · by_cases eq : z=t
      · rw [eq]; exact ⟨(clipped a b k).ge, fun _ => rfl, fun _ => (clipped a b k).symm⟩
      · have lt : t<z := lt_of_le_of_ne past (Ne.symm eq)
        have hit : t=a ∨ t=b := by dsimp [t, take] at *; omega
        have lc : (t : ℝ)<z := by exact_mod_cast lt
        have catchall (q : ℕ) : (q : ℝ)≤(z : ℝ) + (q - z : ℕ) := by
          exact_mod_cast (show q≤z + (q - z) by omega)
        have gain : (a : ℝ) + b - (2 - c) * t<outlay c a b z := by
          dsimp [outlay]; rcases hit with id|id
          · rw [← id, Nat.sub_eq_zero_of_le past]; push_cast
            nlinarith only [catchall b, mul_pos (sub_pos.mpr low) (sub_pos.mpr lc)]
          · rw [← id, Nat.sub_eq_zero_of_le past]; push_cast
            nlinarith only [catchall a, mul_pos (sub_pos.mpr low) (sub_pos.mpr lc)]
        exact ⟨gain.le, iff_of_false gain.ne eq⟩
  · intro k; have cv : c=(∑ i, p i * c) := by rw [← sum_mul, mass, one_mul]
    conv_rhs => rw [cv]
    dsimp only [pre, prob, avg]; simp only [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    have drop (q : ℕ) : ((q - (k + 1) : ℕ) : ℝ) - (q - k : ℕ)= -(if k<q then (1 : ℝ) else 0) := by
      split_ifs with h
      · rw [Nat.cast_sub (by omega : k + 1≤q), Nat.cast_sub (by omega : k≤q)]; push_cast; ring
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]; norm_num
    dsimp [outlay]; push_cast
    linear_combination p i * (drop (A i)) + p i * (drop (B i))
  · intro k; simpa only [Nat.sub_zero] using savings 0 0 k
  · intro u v; rw [one]; apply mul_nonneg (sub_nonneg.mpr high.le)
    dsimp [prob, avg]; apply sum_nonneg; intro i _; split_ifs <;> simp_all
  · intro u v; simp only [one]; dsimp [prob, avg]; simp only [mul_sum]
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]; apply sum_congr rfl; intro i _
    split_ifs <;> first | omega | ring

end MathlibExt.GameTheory.JointCanvassTiming
