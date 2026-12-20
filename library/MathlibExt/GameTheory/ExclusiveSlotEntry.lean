/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Symmetric entry into exclusive advertising slots -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ExclusiveSlotEntry

open Finset

/-- **No profitable switch against the same independent slot lottery.** For a finite, possibly
empty, set of slots and arbitrary real vectors $v$ and $p$ indexed by it, `Stable v p` means
$v_i(1-p_i)\le\sum_j p_j\,v_j(1-p_j)$ for every slot $i$. Interpretation, when every
$v_i>0$ and $p$ has nonnegative entries summing to one: both firms draw a slot independently
from $p$, a sole advertiser at slot $i$ earns $v_i$ and neither firm earns anything at a
collision. Then $v_i(1-p_i)$ is the return of a pure switch to $i$, the right-hand side is
the current expected return, and `Stable` says that no pure switch is profitable.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.8, p. 95, asks about three firms and two
specified slots. This two-firm, finite-slot problem is defined here. -/
def Stable {I : Type*} [Fintype I] (v p : I → ℝ) :=
  ∀ i, v i * (1 - p i) ≤ ∑ j, p j * (v j * (1 - p j))

private theorem formula {I : Type*} [Fintype I] (v p : I → ℝ) (hv : ∀ i, 0 < v i)
    (hp : ∀ i, 0 ≤ p i) (P : (∑ i, p i) = 1) (hs : Stable v p) :
    let u := ∑ j, p j * (v j * (1 - p j)); ∀ i, p i = max 0 (1 - u / v i) := by
  intro u
  have nn (i) : 0 ≤ p i * (u - v i * (1 - p i)) := mul_nonneg (hp i) (sub_nonneg.mpr (hs i))
  have zero : (∑ i, p i * (u - v i * (1 - p i)))=0 := by
    have h (i : I) : p i * (u - v i * (1 - p i)) = p i * u - p i * (v i * (1 - p i)) := mul_sub ..
    simp_rw [h]; rw [sum_sub_distrib,← sum_mul, P, one_mul]; exact sub_self u
  intro i; have le := single_le_sum (fun i _ => nn i) (mem_univ i); rw [zero] at le
  rcases (hp i).eq_or_lt with z|pos
  · rw [← z]; symm; apply max_eq_left; have a := hs i
    change _ ≤ u at a; rw [← z] at a; have one : 1 ≤ u / v i := (le_div_iff₀ (hv i)).2 (by linarith)
    linarith
  · have pay := (mul_eq_zero.mp (le_antisymm le (nn i))).resolve_left pos.ne'
    have eq : 1 - p i = u / v i := (eq_div_iff (hv i).ne').2 (by linarith)
    rw [show 1 - u / v i = p i by linarith, max_eq_right (hp i)]

/-- **The unique symmetric allocation and its active slots.** With two advertisers and a
nonempty finite collection of positive slot values, there is a common payoff $u≥0$ for which
the entries $\max(0,1-u/v_i)$ sum to one. These entries are the unique common distribution
stable against a unilateral switch. A slot is used precisely when $v_i>u$; an unused slot
with $v_i=u$ may tie for the best response. One available slot is allowed and has payoff zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.8, p. 95, asks for symmetric play in
the three-firm, two-slot example. The two-firm threshold, existence, support and uniqueness
for arbitrary finite positive values are proved here. -/
theorem entry_level {I : Type*} [Fintype I] [Nonempty I] (v : I → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ u ≥ (0 : ℝ), let p := fun i => max 0 (1 - u / v i)
      (∑ i, p i) = 1 ∧ Stable v p ∧ (∀ i, 0 < p i ↔ u < v i) ∧
      ∀ q, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 → Stable v q → q=p := by
  classical
  let F := fun t : ℝ => ∑ i, max 0 (1 - t / v i)
  obtain ⟨j, _, top⟩ := exists_max_image univ v univ_nonempty
  have high : F (v j)=0 := by
    apply sum_eq_zero; intro i _; apply max_eq_left
    have h : 1 ≤ v j / v i := (le_div_iff₀ (hv i)).2 (by simpa using top i (mem_univ i)); linarith
  have low : 1 ≤ F 0 := by
    have h : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty I›
    simpa [F] using h
  have cont : Continuous F := by dsimp [F]; fun_prop (disch := positivity)
  obtain ⟨u, hu, sum⟩ := intermediate_value_Icc' (hv j).le cont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (F (v j)) (F 0) from ⟨by rw [high]; norm_num, low⟩)
  refine ⟨u, hu.1, ?_⟩; intro p
  have mass : (∑ i, p i) = 1 := sum
  have pos (i) : 0 < p i ↔ u < v i := by
    change 0 < max 0 (1 - u / v i) ↔ _; rw [lt_max_iff]; simp only [lt_irrefl, false_or]
    rw [sub_pos, div_lt_one (hv i)]
  have ret (i) : v i * (1 - p i) ≤ u ∧ p i * (v i * (1 - p i))=p i * u := by
    by_cases used : u < v i
    · have t : 0 ≤ 1 - u / v i := by have := (div_lt_one (hv i)).2 used; linarith
      have e : p i=1 - u / v i := max_eq_right t
      have a : v i * (1 - p i)=u := by rw [e]; field_simp [(hv i).ne']; ring
      rw [a]; simp
    · have t : 1 - u / v i ≤ 0 := by have := (one_le_div (hv i)).2 (le_of_not_gt used); linarith
      have e : p i=0 := max_eq_left t; simp [e, le_of_not_gt used]
  have total : (∑ i, p i * (v i * (1 - p i)))=u := by
    simp_rw [(ret _).2]; rw [← sum_mul, mass, one_mul]
  refine ⟨mass, fun i => total ▸ (ret i).1, pos, ?_⟩
  intro q qn qm qstable; let t := ∑ i, q i * (v i * (1 - q i))
  have e := formula v q hv qn qm qstable
  have ordered (i : I) (le : u ≤ t) : q i ≤ p i := by
    rw [e]; apply max_le_max_left; dsimp only [t] at le
    linarith [div_le_div_of_nonneg_right le (hv i).le]
  have rev (i : I) (le : t ≤ u) : p i ≤ q i := by
    rw [e]; apply max_le_max_left; dsimp only [t] at le
    linarith [div_le_div_of_nonneg_right le (hv i).le]
  funext i; by_contra ne; rcases le_total u t with h | h
  · have k := sum_lt_sum (s := univ) (fun j _ => ordered j h)
      ⟨i, mem_univ i, (ordered i h).lt_of_ne ne⟩
    linarith
  · have k := sum_lt_sum (s := univ) (fun j _ => rev j h)
      ⟨i, mem_univ i, (rev i h).lt_of_ne (Ne.symm ne)⟩
    linarith

end MathlibExt.GameTheory.ExclusiveSlotEntry
