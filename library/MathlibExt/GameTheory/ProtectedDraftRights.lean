/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Identification from protected draft-right prices -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ProtectedDraftRights
open Finset

/-- **Value of protecting the first ranks of a draft right.** Each rank $i<n$ has
frequency $p_i$, positive current delivery value $v_i$ and nonnegative conditional
continuation value $c_i$. Protecting the first $k$ ranks replaces immediate delivery
at those ranks by $d c_i$; other ranks deliver now. The value at zero protection is
therefore the mean current delivery value. Ranks are numbered from zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 9.1.2, p. 172, describes player
selection. The protected right and its two settlement dates are defined here. -/
def quote (p v c : ℕ → ℝ) (n k : ℕ) (d : ℝ) :=
  (∑ i ∈ range n, p i * v i)+∑ i ∈ range k, p i * (d * c i - v i)

/-- **Two protection-price ladders identify rank frequencies and continuation values.**
Let $d<e$ be two discount factors, and let $A_k,B_k$ be the quoted prices for
protecting the first $k$ of $n$ ranks. From their successive increments $a_i,b_i$ form
$H_i=(b_i-a_i)/(e-d)$ and $P_i=(dH_i-a_i)/v_i$. The ladders are compatible exactly
when $P$ is a probability law, $H$ is nonnegative and vanishes at zero-frequency ranks,
and both initial prices equal the mean current value under $P$. Every compatible law
then has $p_i=P_i$ and $p_i c_i=H_i$. At positive ranks the continuation is uniquely
$H_i/P_i$; at an absent rank it may be any nonnegative value. No observations beyond
the last protection depth are used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 9.1.2, p. 172, concerns team choices.
The two pricing ladders and the boundary-sensitive identification are derived here. -/
theorem identify (v A B : ℕ → ℝ) (n : ℕ) (d e : ℝ) (different : d < e)
    (positive : ∀ i < n, 0 < v i) :
    let a := fun i => A (i + 1) - A i; let b := fun i => B (i + 1) - B i
    let H := fun i => (b i - a i) / (e - d); let P := fun i => (d * H i - a i) / v i
    let law := fun p c : ℕ → ℝ => (∑ i ∈ range n, p i)=1 ∧
      (∀ i < n, 0 ≤ p i ∧ 0 ≤ c i) ∧ ∀ k ≤ n, A k=quote p v c n k d ∧ B k=quote p v c n k e
    let start := ∑ i ∈ range n, P i * v i
    let valid := A 0=start ∧ B 0=start ∧ (∑ i ∈ range n, P i)=1 ∧
      ∀ i < n, 0 ≤ P i ∧ 0 ≤ H i ∧ (P i=0 → H i=0)
    ((∃ p c, law p c) ↔ valid) ∧ (∀ p c, law p c ↔ valid ∧
      ∀ i < n, p i=P i ∧ 0 ≤ c i ∧ p i * c i=H i) ∧
      (valid → ∀ u : ℕ → ℝ, (∀ i < n, 0 ≤ u i) →
        law P (fun i => if P i=0 then u i else H i / P i)) := by
  classical
  intro a b H P law start valid
  have gap := sub_pos.mpr different
  have lines p c (given : law p c) i (hi : i < n) : p i=P i ∧ p i * c i=H i := by
    obtain ⟨s, t⟩ := given.2.2 i hi.le; obtain ⟨s', t'⟩ := given.2.2 (i + 1) hi
    dsimp [quote] at s t s' t'; rw [sum_range_succ] at s' t'
    have ad : a i=p i * (d * c i - v i) := by dsimp [a]; linarith only [s, s']
    have be : b i=p i * (e * c i - v i) := by dsimp [b]; linarith only [t, t']
    have h : p i * c i=H i := by apply (eq_div_iff gap.ne').2; rw [ad, be]; ring
    refine ⟨(eq_div_iff (positive i hi).ne').2 ?_, h⟩; rw [← h, ad]; ring
  have char p c : law p c ↔ valid ∧ ∀ i < n, p i=P i ∧ 0 ≤ c i ∧ p i * c i=H i := by
    constructor
    · intro g; have all i hi := lines p c g i hi
      have sum : (∑ i ∈ range n, p i * v i)=start :=
        sum_congr rfl (fun i hi => by rw [(all i (mem_range.mp hi)).1])
      have same : (∑ i ∈ range n, p i)=∑ i ∈ range n, P i :=
        sum_congr rfl (fun i hi => (all i (mem_range.mp hi)).1)
      obtain ⟨at0, bt0⟩ := g.2.2 0 (Nat.zero_le n)
      simp only [quote, range_zero, sum_empty, add_zero] at at0 bt0
      refine ⟨⟨at0.trans sum, bt0.trans sum, same ▸ g.1, ?_⟩, ?_⟩
      · intro i hi; obtain ⟨eq, h⟩ := all i hi; obtain ⟨nn, cc⟩ := g.2.1 i hi
        exact ⟨eq ▸ nn, h ▸ mul_nonneg nn cc, fun z => by rw [← h, eq, z, zero_mul]⟩
      · intro i hi; exact ⟨(all i hi).1, (g.2.1 i hi).2, (all i hi).2⟩
    · rintro ⟨g, all⟩; have s i hi := (all i hi).1
      have same : (∑ i ∈ range n, p i)=∑ i ∈ range n, P i := sum_congr rfl
        (fun i h => s i (mem_range.mp h))
      have at0 : (∑ i ∈ range n, p i * v i)=start :=
        sum_congr rfl (fun i hi => by rw [s i (mem_range.mp hi)])
      refine ⟨same.trans g.2.2.1, fun i h => ⟨(s i h).symm ▸ (g.2.2.2 i h).1, (all i h).2.1⟩, ?_⟩
      intro k hk; induction k with
      | zero => simpa [quote, at0] using And.intro g.1 g.2.1
      | succ k ih =>
        obtain ⟨aa, bb⟩ := ih (by omega); have kn : k < n := by omega
        have val := div_mul_cancel₀ (d * H k - a k) (positive k kn).ne'
        change P k * v k=_ at val
        have diff := div_mul_cancel₀ (b k - a k) gap.ne'; change H k * (e - d)=_ at diff
        rw [← s k kn,← (all k kn).2.2] at val; rw [← (all k kn).2.2] at diff
        dsimp [a, b] at val diff; dsimp [quote] at aa bb ⊢; rw [sum_range_succ, sum_range_succ]
        constructor <;> linarith only [val, diff, aa, bb]
  have choice (g : valid) (u : ℕ → ℝ) (nn : ∀ i < n, 0 ≤ u i) :
      law P (fun i => if P i=0 then u i else H i / P i) := by
    apply (char _ _).2; refine ⟨g, ?_⟩; intro i hi; obtain ⟨pn, hn, z⟩ := g.2.2.2 i hi
    split_ifs with empty
    · exact ⟨rfl, nn i hi, by rw [empty, zero_mul, z empty]⟩
    · exact ⟨rfl, div_nonneg hn pn, by field_simp⟩
  exact ⟨⟨fun ⟨p, c, h⟩ => ((char p c).1 h).1,
    fun g => ⟨_, _, choice g (fun _ => 0) (by simp)⟩⟩, char, choice⟩

end MathlibExt.GameTheory.ProtectedDraftRights
