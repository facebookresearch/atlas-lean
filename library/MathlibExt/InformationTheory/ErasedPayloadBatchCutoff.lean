/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **A sharp packet-size cutoff with fixed overhead and independent erasures.** Let $h>0$ and
$0<s<1$. A packet carrying a positive integer number $a$ of units costs $h+a$ and is accepted
exactly if all $a$ units survive, independently with probability $s$ each. Its expected useful
payload per unit cost is $a s^a/(h+a)$. The smallest optimal size is the first $a$ with
$(1-s)a(h+a+1)\ge sh$. It is the unique maximizer unless equality holds there, in which case the
next larger size ties and no other size does. The cutoff includes size one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.30, p. 468 (packet retransmission and efficiency).
Proved here: the integer payload optimum and complete tie criterion for this erasure model.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erased_payload_batch_cutoff (h s : ℝ) (hh : 0 < h) (hs : s ∈ Set.Ioo 0 1) :
    let F := fun n : ℕ => ((n:ℝ)+1)*s^(n+1)/(h+n+1)
    let C := fun n : ℕ => (1-s)*((n:ℝ)+1)*(h+n+2)
    ∃ k : ℕ,(s*h≤C k ∧ ∀ j<k,C j<s*h) ∧ IsGreatest (Set.range F) (F k) ∧
      ∀ j : ℕ,F j=F k ↔ j=k ∨ (j=k+1 ∧ C k=s*h) := by
  classical
  intro F C
  have sp := hs.1; have fail := sub_pos.mpr hs.2
  have diff n : F (n+1)-F n=s^(n+1)*(s*h-C n)/((h+n+1)*(h+n+2)) := by
    dsimp only [F,C]; push_cast; rw [pow_succ s (n+1)]; field_simp; ring
  have sign (n : ℕ) : 0<s^(n+1)/((h+(n:ℝ)+1)*(h+n+2)) := by positivity
  have step n : F (n+1)-F n=(s^(n+1)/((h+n+1)*(h+n+2)))*(s*h-C n) := by rw [diff]; ring
  have inc : StrictMono C := strictMono_nat_of_lt_succ fun n => by
    dsimp only [C]; push_cast; have z := mul_pos fail (show 0<h+2*(n:ℝ)+4 by positivity)
    linarith only [z]
  obtain ⟨n,large⟩ := exists_nat_gt (s*h/(1-s))
  have big : s*h≤C n := by
    have e := (div_lt_iff₀ fail).mp large; dsimp only [C]
    have a := mul_nonneg (mul_nonneg fail.le (show 0≤(n:ℝ)+1 by positivity))
      (show 0≤h+n+1 by positivity)
    linarith only [a,e,fail]
  have existsK : ∃ j : ℕ,s*h≤C j := ⟨n,big⟩
  let k := Nat.find existsK
  have high : s*h≤C k := Nat.find_spec existsK
  have before j (hj : j<k) : C j<s*h := lt_of_not_ge (Nat.find_min existsK hj)
  have rise j (hj : j<k) : F j<F (j+1) :=
    sub_pos.mp ((step j) ▸ mul_pos (sign j) (sub_pos.mpr (before j hj)))
  have fall j (hj : k<j) : F (j+1)<F j := by
    apply sub_neg.mp; rw [step]
    exact mul_neg_of_pos_of_neg (sign j) (sub_neg.mpr (high.trans_lt (inc hj)))
  have weak : F (k+1)≤F k := by
    apply sub_nonpos.mp; rw [step]
    exact mul_nonpos_of_nonneg_of_nonpos (sign _).le (sub_nonpos.mpr high)
  have left {j l : ℕ} (jl : j<l) (lk : l≤k) : F j<F l := by
    induction l with
    | zero => omega
    | succ l ih => rcases (Nat.lt_succ_iff.mp jl).eq_or_lt with e|e
                   · subst j; exact rise _ (by omega)
                   · exact (ih e (by omega)).trans (rise _ (by omega))
  have right {j : ℕ} (jl : k+1<j) : F j<F (k+1) := by
    induction j with
    | zero => omega
    | succ j ih => rcases (Nat.lt_succ_iff.mp jl).eq_or_lt with e|e
                   · rw [←e]; exact fall _ (by omega)
                   · exact (fall j (by omega)).trans (ih e)
  have tie : F (k+1)=F k ↔ C k=s*h := by
    rw [←sub_eq_zero,step,mul_eq_zero,or_iff_right (sign _).ne',sub_eq_zero,eq_comm]
  refine ⟨k,⟨high,before⟩,⟨Set.mem_range_self _,?_⟩,?_⟩
  · rintro _ ⟨j,rfl⟩; rcases lt_trichotomy j k with lt|eq|gt
    · exact (left lt le_rfl).le
    · rw [eq]
    · rcases (Nat.succ_le_of_lt gt).eq_or_lt with e|e
      · rw [←e]; exact weak
      · exact (right e).le.trans weak
  · intro j; constructor
    · intro e; by_cases jk : j=k
      · exact Or.inl jk
      · have gt : k<j := lt_of_not_ge fun le => (left (lt_of_le_of_ne le jk) le_rfl).ne e
        have jn : j=k+1 := by
          by_contra! no; exact (right (by omega : k+1<j)).trans_le weak |>.ne <| e
        exact Or.inr ⟨jn,tie.mp (jn ▸ e)⟩
    · rintro (rfl|⟨rfl,h⟩)
      · exact rfl
      · exact tie.mpr h

end InformationTheory
