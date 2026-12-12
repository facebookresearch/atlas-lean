/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # A simultaneous optimal quota for windows of successful probes on a cycle -/

@[expose] public section
namespace SeedWindow
open Finset

/-- **A balanced bit records the increase of the cumulative floor at the next position.**
The intended period is positive and the success count is at most that period.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives acceptance under
random choices. Defined here. -/
def bit (N m i : Nat) := decide (i*m/N<(i+1)*m/N)

/-- **A cyclic window counts its successes with multiplicity when it wraps more than once.**
The first probe starts at the specified position.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes acceptance for fixed
random choices. Defined here. -/
def wins {N : Nat} [NeZero N] (s : Fin N → Bool) (i : Fin N) (k : Nat) :=
  ∑ j ∈ range k,(s (i+Fin.ofNat N j)).toNat

/-- **One cyclic schedule maximizes the worst-start success count simultaneously at all horizons.**
Let $N>0$ and $0\le m\le N$. With $m$ successes per period $N$, every window in this schedule
has either the floor or the ceiling of $km/N$ successes. No schedule of that weight can
improve the floor guarantee at all starting positions for even one fixed length. This is
deterministic spacing, not independent sampling.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes computations whose
transitions are chosen by fair coin flips. Proved here. -/
theorem quota (N m : Nat) [NeZero N] (fit : m ≤ N) :
    let q := fun i : Fin N => bit N m i.val
    (∑ i,(q i).toNat)=m ∧ ∀ k,
      (∀ i,wins q i k=(k*m)/N ∨ wins q i k=((k*m+N-1)/N)) ∧
      IsGreatest {h | ∃ s : Fin N → Bool,(∑ i,(s i).toNat)=m ∧ ∀ i,h≤wins s i k} (k*m/N) := by
  intro q
  have pos := NeZero.pos N
  let F (n : Nat) := n*m/N
  have periodic (n) : F (n+N)=F n+m := by simp [F,Nat.add_mul,Nat.add_mul_div_left, pos]
  have diff (i) : (bit N m i).toNat=F (i+1)-F i := by
    have lo : F i≤F (i+1) := Nat.div_le_div_right (by rw [Nat.succ_mul]; omega)
    have hi : F (i+1)≤F i+1 := by
      have h : (i+1)*m ≤ i*m+N := by rw [Nat.succ_mul]; omega
      simpa [F,Nat.add_div_right, pos] using Nat.div_le_div_right (c:=N) h
    unfold bit; change (decide (F i<F (i+1))).toNat=_
    by_cases h : F i<F (i+1) <;> simp [h] <;> omega
  have periodicBit (i) : bit N m (i+N)=bit N m i := by
    unfold bit; change decide (F (i+N)<F (i+N+1))=decide (F i<F (i+1))
    rw [show i+N+1=i+1+N by omega,periodic,periodic]; simp
  have reduce (i) : bit N m (i%N)=bit N m i := by
    induction i using Nat.strong_induction_on with
    | ind i ih => by_cases h : i<N
                  · rw [Nat.mod_eq_of_lt h]
                  · have le : N ≤ i := by omega
                    rw [←Nat.sub_add_cancel le,periodicBit,Nat.add_mod_right]; exact ih _ (by omega)
  have sum (i k : Nat) : (∑ j ∈ range k,(bit N m (i+j)).toNat)=F (i+k)-F i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih,diff]
      have le : F i≤F (i+k) := Nat.div_le_div_right (by nlinarith)
      have more : F (i+k)≤F (i+k+1) := Nat.div_le_div_right (by nlinarith)
      rw [show i+(k+1)=i+k+1 by omega]; omega
  have window (i : Fin N) (k : Nat) : wins q i k=F (i.val+k)-F i.val := by
    unfold wins; rw [←sum]; apply sum_congr rfl; intro j _
    change (bit N m ((i.val+j%N)%N)).toNat=_; rw [Nat.add_mod_mod,reduce]
  have mass : (∑ i,(q i).toNat)=m := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (bit N m i).toNat)]
    simpa [F,pos] using sum 0 N
  have bound (i : Fin N) (k : Nat) : wins q i k=k*m/N ∨ wins q i k=(k*m+N-1)/N := by
    rw [window]; have de := Nat.mod_add_div (i.val*m) N; have dk := Nat.mod_add_div (k*m) N
    have hm := Nat.mod_lt (i.val*m) pos; have hr := Nat.mod_lt (k*m) pos
    have form : F (i.val+k)=F i.val+k*m/N+((i.val*m%N+k*m%N)/N) := by
      dsimp [F]; rw [Nat.add_mul]; conv_lhs => rw [←de,←dk]
      rw [show i.val*m%N+N*(i.val*m/N)+(k*m%N+N*(k*m/N))=
          i.val*m%N+k*m%N+N*(i.val*m/N+k*m/N) by ring,Nat.add_mul_div_left _ _ pos]; omega
    have ceil : (k*m+N-1)/N=k*m/N+(if k*m%N=0 then 0 else 1) := by
      conv_lhs => rw [←dk]
      rw [show k*m%N+N*(k*m/N)+N-1=(k*m%N+N-1)+N*(k*m/N) by omega,
        Nat.add_mul_div_left _ _ pos]
      by_cases z : k*m%N=0
      · simp [z,Nat.div_eq_of_lt (by omega : N-1<N)]
      · have u : (k*m%N+N-1)/N=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [ite_eq_right z,u,Nat.add_comm]
    have carry : (i.val*m%N+k*m%N)/N≤1 := (Nat.div_le_iff_le_mul_add_pred pos).2 (by omega)
    have no (h : k*m%N=0) : (i.val*m%N+k*m%N)/N=0 := by rw [h,Nat.add_zero,Nat.div_eq_of_lt hm]
    have exactWindow : F (i.val+k)-F i.val=k*m/N+(i.val*m%N+k*m%N)/N := by
      rw [form,Nat.add_assoc,Nat.add_sub_cancel_left]
    rw [exactWindow]; by_cases zero : (i.val*m%N+k*m%N)/N=0
    · left; rw [zero,Nat.add_zero]
    · right; have one := Nat.le_antisymm carry (Nat.one_le_iff_ne_zero.mpr zero)
      have nz : k*m%N≠0 := fun e => zero (no e)
      rw [one,ceil,ite_eq_right nz]
  refine ⟨mass,fun k => ⟨fun i => bound i k,⟨q,mass,?_⟩,?_⟩⟩
  · intro i; rcases bound i k with e|e; · omega
    rw [e]; exact Nat.div_le_div_right (by omega)
  · rintro h ⟨s,ms,low⟩; have lim := sum_le_sum (s:=(univ : Finset (Fin N))) (fun i _ => low i)
    have tot : (∑ i,wins s i k)=k*m := by
      unfold wins; rw [sum_comm]
      have perm (j : Nat) : (∑ i : Fin N,(s (i+Fin.ofNat N j)).toNat)=m :=
        (Equiv.sum_comp (Equiv.addRight (Fin.ofNat N j)) (fun i => (s i).toNat)).trans ms
      simp only [perm,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
    rw [tot,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lim
    exact (Nat.le_div_iff_mul_le pos).2 (by simpa [mul_comm] using lim)

end SeedWindow
