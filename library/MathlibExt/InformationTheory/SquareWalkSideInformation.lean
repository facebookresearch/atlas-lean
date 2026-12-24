/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

namespace InformationTheory

open Finset

private def vertical {n : ℕ} (x : Fin (n + 1) → Bool) (start : Bool) : Fin (n + 1) → Bool :=
  Fin.induction start fun i y => if x i.succ = x i.castSucc then !y else y

/-- **One initial bit resolves every missing vertical coordinate of an axis-aligned square walk.**
Consider the walk on the axis-aligned square whose vertices are the four bit pairs, where each
move changes exactly one coordinate. Every horizontal record of $n+1$ positions admits exactly
two vertical records, and the initial vertical bit together with the horizontal record
determines the vertical record. There are $2^{n+2}$ paths in all, and any deterministic guess
of the vertical record from the horizontal one alone is right on at most $2^{n+1}$ of them,
with equality for some guess; as all paths are equally likely under a uniform start and
equiprobable edge choices, that guess is right with probability exactly $1/2$. In particular,
for this axis-aligned walk one bit per block suffices for zero error.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.8, pp. 266–267, asks this question for the walk on the
square of Exercise II.7, whose vertices lie on the axes. This declaration treats the square
rotated by 45° (Exercise II.7(b)), where each move changes one coordinate. Its finite-block
statements are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem square_walk_side_information (n : ℕ) :
    let W := Fin (n + 1) → Bool
    let fiber := fun x : W => univ.filter fun y : W => ∀ i : Fin n,
      (x i.succ = x i.castSucc ↔ y i.succ ≠ y i.castSucc)
    (∀ x, (fiber x).card = 2) ∧
      (∃ decode : W → Bool → W, ∀ x y, y ∈ fiber x → decode x (y 0) = y) ∧
      (∑ x, (fiber x).card) = 2 ^ (n + 2) ∧
      IsGreatest {k : ℕ | ∃ guess : W → W, (∑ x, ((fiber x).filter (· = guess x)).card) = k}
        (2 ^ (n + 1)) := by
  classical
  intro W fiber
  have start (x : W) (b : Bool) : vertical x b 0 = b := Fin.induction_zero ..
  have step (x : W) (b : Bool) (i : Fin n) : vertical x b i.succ =
      if x i.succ = x i.castSucc then !(vertical x b i.castSucc) else vertical x b i.castSucc :=
    Fin.induction_succ ..
  have mem (x : W) (b : Bool) : vertical x b ∈ fiber x := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩;intro i;rw [step]
    by_cases eq : x i.succ=x i.castSucc <;> simp [eq]
  have recov (x y : W) (hy : y ∈ fiber x) : vertical x (y 0) = y := by
    have edge := (mem_filter.mp hy).2
    funext j;induction j using Fin.induction with
    | zero => exact start x _
    | succ i ih =>
      rw [step,ih]
      by_cases eq : x i.succ=x i.castSucc
      · rw [ite_eq_left eq];have ne := (edge i).mp eq
        cases h₁ : y i.castSucc <;> cases h₂ : y i.succ <;> simp_all
      · rw [ite_eq_right eq];exact (not_ne_iff.mp (fun ne => eq ((edge i).mpr ne))).symm
  have size (x : W) : (fiber x).card=2 := by
    refine card_eq_two.mpr ⟨vertical x false,vertical x true,?_,?_⟩
    · intro eq;have h := congrFun eq 0;rw [start,start] at h;contradiction
    · ext y;simp only [mem_insert,mem_singleton];constructor
      · intro hy;have e := (recov x y hy).symm;cases h : y 0
        · exact Or.inl (h ▸ e)
        · exact Or.inr (h ▸ e)
      · rintro (rfl | rfl) <;> exact mem _ _
  have cardW : Fintype.card W=2^(n+1) := by simp [W]
  have one (x : W) : ((fiber x).filter (· = vertical x false)).card=1 := by
    have hs : (fiber x).filter (· = vertical x false) = {vertical x false} := by
      ext y;simp only [mem_filter,mem_singleton];constructor
      · exact And.right
      · rintro rfl;exact ⟨mem x false,rfl⟩
    rw [hs,card_singleton]
  refine ⟨size,⟨vertical,recov⟩,?_,⟨?_,?_⟩⟩
  · simp only [size,sum_const,card_univ,cardW,nsmul_eq_mul];exact (pow_succ 2 (n+1)).symm
  · refine ⟨fun x => vertical x false,?_⟩
    change (∑ x : W,((fiber x).filter (· = vertical x false)).card) = _
    simp only [one,sum_const,card_univ,cardW,nsmul_eq_mul,mul_one];rfl
  · rintro _ ⟨g,rfl⟩
    calc
      _ ≤ ∑ _x : W, 1 := sum_le_sum fun x _ => card_le_one.mpr fun u hu v hv =>
        (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      _ = _ := by simp [cardW]

end InformationTheory
