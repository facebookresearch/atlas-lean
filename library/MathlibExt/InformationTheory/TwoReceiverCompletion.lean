/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Completion time of a common repair packet for two erasure receivers.**
Both receivers need the packet before slot one; each stops waiting at its first successful
reception. In each slot a repair packet serves each receiver that receives it. The two erasures
in a slot may be dependent; slots are iid. Let $0≤a,b<1$ be the individual erasure
probabilities and $c$ the probability both erase. The probability at least one receiver
still waits after $n$ slots is $a^n+b^n-c^n$. Its sum, the expected completion time, is
$1/(1-a)+1/(1-b)-1/(1-c)$. For fixed margins this time decreases strictly with $c$.
The sharp best and worst times occur at the two Fréchet bounds on $c$ and correspond
to explicit nonnegative joint slot laws.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.30, p. 468 (packet retransmission).
Proved here: the two-receiver completion law and the dependence extrema.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_receiver_completion (a b : ℝ) (ha : a ∈ Set.Ico 0 1) (hb : b ∈ Set.Ico 0 1) :
    let ok := fun c : ℝ => 0≤c ∧ 0≤a-c ∧ 0≤b-c ∧ 0≤1-a-b+c
    let lo := max 0 (a+b-1); let hi := min a b
    let tail := fun c (n : ℕ) => Nat.rec (motive := fun _ => ℝ × ℝ × ℝ) (1,0,0)
      (fun _ z => (c*z.1,(a-c)*z.1+a*z.2.1,(b-c)*z.1+b*z.2.2)) n
    let time := fun c : ℝ => ∑' n : ℕ,((tail c n).1+(tail c n).2.1+(tail c n).2.2)
    (∀ c,ok c ↔ c ∈ Set.Icc lo hi) ∧
      (∀ c,ok c → (∀ n,(tail c n).1+(tail c n).2.1+(tail c n).2.2=a^n+b^n-c^n) ∧
        time c=1/(1-a)+1/(1-b)-1/(1-c)) ∧ StrictAntiOn time (Set.Icc lo hi) ∧
      IsLeast {x | ∃ c,ok c ∧ time c=x} (time hi) ∧
      IsGreatest {x | ∃ c,ok c ∧ time c=x} (time lo) := by
  intro ok lo hi tail time
  have valid c : ok c ↔ c ∈ Set.Icc lo hi := by
    simp only [ok,Set.mem_Icc,lo,hi,min_def,max_def]
    split_ifs <;> constructor <;> intro h <;> grind
  have ends : lo≤hi := max_le (le_min ha.1 hb.1) (le_min (by linarith [hb.2]) (by linarith [ha.2]))
  have form (c : ℝ) (h : ok c) : (∀ n,(tail c n).1+(tail c n).2.1+(tail c n).2.2=a^n+b^n-c^n) ∧
      time c=1/(1-a)+1/(1-b)-1/(1-c) := by
    have state n : (tail c n).1=c^n ∧ (tail c n).2.1=a^n-c^n ∧ (tail c n).2.2=b^n-c^n := by
      induction n with
      | zero => change (1:ℝ)=c^0 ∧ (0:ℝ)=a^0-c^0 ∧ (0:ℝ)=b^0-c^0; simp
      | succ n ih =>
        change c*(tail c n).1=_ ∧ (a-c)*(tail c n).1+a*(tail c n).2.1=_ ∧
          (b-c)*(tail c n).1+b*(tail c n).2.2=_
        rw [ih.1,ih.2.1,ih.2.2,pow_succ,pow_succ,pow_succ]
        constructor <;> (repeat' constructor) <;> ring
    have eq n : (tail c n).1+(tail c n).2.1+(tail c n).2.2=a^n+b^n-c^n := by
      rw [(state n).1,(state n).2.1,(state n).2.2]; ring
    have ca : c<1 := (sub_nonneg.mp h.2.1).trans_lt ha.2
    refine ⟨eq,?_⟩; dsimp only [time]; simp_rw [eq]
    have hsum := ((hasSum_geometric_of_lt_one ha.1 ha.2).add
      (hasSum_geometric_of_lt_one hb.1 hb.2)).sub
      (hasSum_geometric_of_lt_one h.1 ca)
    simpa only [one_div] using hsum.tsum_eq
  have anti : StrictAntiOn time (Set.Icc lo hi) := by
    intro x hx y hy lt; rw [(form _ ((valid _).mpr hx)).2,(form _ ((valid _).mpr hy)).2]
    have yp : 0<1-y := sub_pos.mpr (hy.2.trans_lt ((min_le_left a b).trans_lt ha.2))
    have xp : 0<1-x := by linarith
    have more : 1/(1-x)<1/(1-y) := (div_lt_div_iff₀ xp yp).mpr (by linarith)
    linarith only [more]
  have hl : lo ∈ Set.Icc lo hi := ⟨le_rfl,ends⟩; have hh : hi ∈ Set.Icc lo hi := ⟨ends,le_rfl⟩
  refine ⟨valid,form,anti,⟨⟨hi,(valid hi).mpr hh,rfl⟩,?_⟩,⟨⟨lo,(valid lo).mpr hl,rfl⟩,?_⟩⟩
  · rintro _ ⟨c,h,rfl⟩; exact anti.antitoneOn ((valid c).mp h) hh ((valid c).mp h).2
  · rintro _ ⟨c,h,rfl⟩; exact anti.antitoneOn hl ((valid c).mp h) ((valid c).mp h).1

end InformationTheory
