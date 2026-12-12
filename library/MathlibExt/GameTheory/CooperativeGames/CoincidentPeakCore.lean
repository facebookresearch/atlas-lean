/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! # Stable allocations of a two-date peak-demand charge -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CoincidentPeakCore
open Finset

/-- **Bill of a scaled pool.** A participant with nonnegative participation weight $w_i$
contributes that fraction or multiple of its load. For two load vectors $a,b$, the pool
is charged the larger of the two totals. Member charges are linear in the participation
weights. Homogeneity means that permitting all nonnegative weights gives the same test as
restricting each weight to the unit interval.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, uses efficiency and coalition
constraints. The weighted bill for a two-date peak is defined here. -/
abbrev bill {I : Type*} [Fintype I] (w x : I → ℝ) := dotProduct w x

/-- **Peak-date allocations and tied-peak mixtures.** Allocate the full peak bill of the
whole facility and require the allocated charges of every scaled subpool to be no more
than its own bill. If one date has a strictly larger grand total, the only stable charge
vector is that date's load vector. For equal totals all and only the common convex
mixtures of the two load vectors are stable. The mixing weight is common to every user,
not a separate interpolation for each user. Nonnegative physical loads give the tariff
interpretation; the linear characterization holds for signed loads too.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, defines the core for coalitions.
The characterization for continuously scaled participation is proved here. -/
theorem allocations {I : Type*} [Fintype I] (a b x : I → ℝ) :
    let A := ∑ i, a i; let B := ∑ i, b i
    let stable := (∑ i, x i)=max A B ∧ ∀ w, (∀ i, 0 ≤ w i) → bill w x ≤ max (bill w a) (bill w b)
    stable ↔ (B < A ∧ x=a) ∨ (A < B ∧ x=b) ∨ (A=B ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ i, x i=t * a i + (1 - t) * b i) := by
  classical
  intro A B stable
  classical
  let basis := fun i j : I => if i=j then (1 : ℝ) else 0
  have unit i v : bill (basis i) v=v i := by simp [bill, dotProduct, basis, ite_mul]
  have add (h : I → ℝ) (k : ℝ) (v : I → ℝ) : bill (fun i => h i + k) v=bill h v + k*∑ i, v i := by
    dsimp [bill, dotProduct]; simp_rw [add_mul]; rw [sum_add_distrib,← mul_sum]
  have sub (h g : I → ℝ) (t : ℝ) (v : I → ℝ) :
      bill (fun i => h i - t * g i) v=bill h v - t * bill g v := by
    dsimp [bill, dotProduct]; simp_rw [sub_mul, mul_assoc]; rw [sum_sub_distrib,← mul_sum]
  have shift (h : I → ℝ) i : -h i ≤ ∑ j,|h j| :=
    (neg_le_abs _).trans (single_le_sum (fun j _ => abs_nonneg (h j)) (mem_univ i))
  have strict (u v : I → ℝ) (higher : (∑ i, v i) < ∑ i, u i) (eff : (∑ i, x i)=∑ i, u i)
      (all : ∀ w, (∀ i, 0 ≤ w i) → bill w x ≤ max (bill w u) (bill w v)) : x=u := by
    have each i (_ : i ∈ univ) : x i ≤ u i := by
      let t := max 0 ((v i - u i) / ((∑ j, u j)-∑ j, v j))
      have nt : 0 ≤ t := le_max_left ..
      have h := all (fun j => basis i j + t)
        (fun j => add_nonneg (by dsimp [basis]; split_ifs <;> norm_num) nt)
      simp only [add, unit, eff] at h
      have z := (div_le_iff₀ (sub_pos.mpr higher)).1 (show _ ≤ t from le_max_right ..)
      rw [max_eq_left (by linarith only [z])] at h; linarith
    exact funext (fun i => (sum_eq_sum_iff_of_le each).1 eff i (mem_univ i))
  constructor
  · rintro ⟨eff, all⟩; rcases lt_trichotomy A B with lt|tie|gt
    · right; left; refine ⟨lt, strict b a lt (eff.trans (max_eq_right lt.le)) ?_⟩
      intro w nn; simpa only [max_comm (bill w a)] using all w nn
    · right; right; refine ⟨tie, ?_⟩; rw [max_eq_left tie.ge] at eff
      have upper h : bill h x ≤ max (bill h a) (bill h b) := by
        let t := ∑ j,|h j|; have v := all (fun i => h i + t) (fun i => by linarith [shift h i])
        simp only [add] at v
        change bill h x + t * (∑ i, x i) ≤ max (bill h a + t * A) (bill h b + t * B) at v
        rwa [eff,← tie, max_add_add_right, add_le_add_iff_right] at v
      have equal h (z : bill h a=bill h b) : bill h x=bill h b := by
        have lo := upper (fun i => -h i); have hi := upper h
        have neg v : bill (fun i => -h i) v= -bill h v := by simp [bill, dotProduct,← sum_neg_distrib]
        simp only [neg, z, max_self] at lo hi; linarith
      by_cases same : a=b
      · subst b
        exact ⟨0, by constructor <;> norm_num, fun i => by simpa [unit] using equal (basis i) rfl⟩
      · obtain ⟨j, diff⟩ : ∃ j, a j ≠ b j := by
          by_contra! h; exact same (funext h)
        let t := (x j - b j) / (a j - b j)
        have rel : t * (a j - b j)=x j - b j := div_mul_cancel₀ _ (sub_ne_zero.mpr diff)
        have top := upper (basis j); rw [unit, unit, unit] at top
        have bot := upper (fun i => -(basis j i))
        have neg v : bill (fun i => -(basis j i)) v= -v j := by
          change (∑ i, (-(basis j i)) * v i)=_
          simp only [neg_mul, sum_neg_distrib]; exact congrArg Neg.neg (unit j v)
        rw [neg, neg, neg] at bot
        have between : t ∈ Set.Icc 0 1 := by
          rcases lt_or_gt_of_ne diff with l|l <;> dsimp [t] <;> constructor
          · exact div_nonneg_of_nonpos (by grind) (by linarith)
          · exact (div_le_one_of_neg (by linarith)).2 (by grind)
          · exact div_nonneg (by grind) (by linarith)
          · exact (div_le_one (by linarith)).2 (by grind)
        refine ⟨t, between, ?_⟩; intro i; let r := (a i - b i) / (a j - b j)
        have rr : r * (a j - b j)=a i - b i := div_mul_cancel₀ _ (sub_ne_zero.mpr diff)
        let h := fun k => basis i k - r * basis j k
        have e v : bill h v=v i - r * v j := by dsimp [h]; rw [sub, unit, unit]
        have z := equal h (by rw [e, e]; linarith only [rr]); rw [e, e] at z
        linear_combination z - r * rel + t * rr
    · left; exact ⟨gt, strict a b gt (eff.trans (max_eq_left gt.le)) all⟩
  · rintro (⟨lt, rfl⟩|⟨lt, rfl⟩|⟨tie, t,⟨lo, hi⟩, mix⟩)
    · exact ⟨(max_eq_left lt.le).symm, fun w _ => le_max_left ..⟩
    · exact ⟨(max_eq_right lt.le).symm, fun w _ => le_max_right ..⟩
    · have eq w : bill w x=t * bill w a + (1 - t) * bill w b := by
        dsimp [bill, dotProduct]; simp_rw [mix]; rw [mul_sum, mul_sum,← sum_add_distrib]
        apply sum_congr rfl; intros; ring
      constructor
      · simp_rw [mix]; rw [sum_add_distrib,← mul_sum,← mul_sum]; change t * A + (1 - t) * B=_
        rw [tie, max_self]; ring
      · intro w _; rw [eq]; rcases le_total (bill w a) (bill w b) with l|l
        · rw [max_eq_right l]; nlinarith [mul_nonneg lo (sub_nonneg.mpr l)]
        · rw [max_eq_left l]; nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr l)]

end MathlibExt.GameTheory.CoincidentPeakCore
