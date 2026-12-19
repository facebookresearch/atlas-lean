/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! # A single finite coupling for all local switch-count tails -/

@[expose] public section
namespace SwitchWear
open Finset

/-- **A seed's switch wear counts both directions within a specified clock window.**
Let $B_t$ be the set of successful tickets at clock $t$, among the tickets $0, \dots, M-1$.
For a start clock $s$, a length $h$ and a ticket $i$, this is the number of $j < h$ such that
$i$ lies in exactly one of $B_{s+j}$ and $B_{s+j+1}$: the number of changes of the ticket's bit
between consecutive clocks among $s, s+1, \dots, s+h$. It is $0$ when $h = 0$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random tapes. The
ticket wear observable is local. Defined here. -/
def wear {M : ℕ} (B : ℕ → Finset (Fin M)) (s h : ℕ) (i : Fin M) :=
  ∑ j ∈ range h, if (i∈B (s+j)) ↔ (i∈B (s+j+1)) then 0 else 1

/-- **The wear bill sums each ticket's excess above the given cap.**
For success sets $B_t$ of the tickets $0, \dots, M-1$, a start clock $s$, a length $h$ and a
natural-number cap $c$, this is the sum over all $M$ tickets $i$ of $\max(w_i - c, 0)$, where
$w_i$ is the wear of ticket $i$ on that window.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies uniform seeds. The
capped trajectory bill is local. Defined here. -/
def bill {M : ℕ} (B : ℕ → Finset (Fin M)) (s h c : ℕ) := ∑ i,(wear B s h i-c)

private def up (a : ℕ → ℕ) (t : ℕ) := ∑ j∈range t,(a (j+1)-a j)
private def down (a : ℕ → ℕ) (t : ℕ) := ∑ j∈range t,(a j-a (j+1))
private def bit {M : ℕ} (B : ℕ → Finset (Fin M)) (s : ℕ) (i : Fin M) := if i∈B s then 1 else 0
private def buys {M : ℕ} (B : ℕ → Finset (Fin M)) (s h : ℕ) (i : Fin M) :=
  ∑ j ∈ range h,(bit B (s+j+1) i-bit B (s+j) i)
private def sells {M : ℕ} (B : ℕ → Finset (Fin M)) (s h : ℕ) (i : Fin M) :=
  ∑ j ∈ range h,(bit B (s+j) i-bit B (s+j+1) i)
private def ticks {M : ℕ} (x : Fin M) (t : ℕ) := ∑ j∈range t,if j%M=x.val then 1 else 0

private theorem counter {M : ℕ} (x : Fin M) (t r : ℕ) :
    ticks x (t+r*M)=ticks x t+r := by
  have first : ticks x M=1 := by
    unfold ticks; rw [sum_eq_single x.val]
    · simp [Nat.mod_eq_of_lt x.isLt]
    · intro j h ne; simp [Nat.mod_eq_of_lt (mem_range.mp h),ne]
    · simp [x.isLt]
  have once (j) : ticks x (j+M)=ticks x j+1 := by
    induction j with
    | zero => simpa [ticks] using first
    | succ j ih =>
      rw [show j+1+M=j+M+1 by omega]
      simp only [ticks,sum_range_succ,Nat.add_mod_right] at *; omega
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_mul,←Nat.add_assoc,once,ih]; omega

private theorem inc {M : ℕ} (x : Fin M) : Monotone (ticks x) := by
  apply monotone_nat_of_le_succ; intro t; simp only [ticks,sum_range_succ]; omega

private theorem tally {M : ℕ} (pos : 0 < M) (t : ℕ) : ∑ x : Fin M, ticks x t = t := by
  induction t with
  | zero => simp [ticks]
  | succ t ih =>
    simp only [ticks,sum_range_succ,sum_add_distrib] at *; rw [ih]; congr 1
    let k : Fin M:=⟨t%M,Nat.mod_lt _ pos⟩
    have eq (x : Fin M) : t%M=x.val ↔ x=k := ⟨fun e => Fin.ext e.symm,fun e => by subst x; rfl⟩
    simp [eq]

private theorem span (a : ℕ → ℕ) (t : ℕ) : a 0+up a t=down a t+a t := by
  induction t with
  | zero => simp [up,down]
  | succ t ih => simp only [up,down,sum_range_succ] at *; omega

private theorem balance {M : ℕ} (B : ℕ → Finset (Fin M)) (s h : ℕ) (i : Fin M) :
    bit B s i+buys B s h i=bit B (s+h) i+sells B s h i ∧ wear B s h i=buys B s h i+sells B s h i :=
        by
  induction h with
  | zero => simp [buys,sells,wear]
  | succ h ih =>
    obtain ⟨net,tot⟩:=ih; let x:=bit B (s+h) i; let y:=bit B (s+h+1) i
    let z:=if (i∈B (s+h)) ↔ (i∈B (s+h+1)) then 0 else 1
    have one : (y-x)+(x-y)=z := by
      by_cases a:i∈B (s+h) <;> by_cases b:i∈B (s+h+1) <;> simp [x,y,z,bit,a,b]
    have wu : buys B s (h+1) i=buys B s h i+(y-x) := sum_range_succ ..
    have wd : sells B s (h+1) i=sells B s h i+(x-y) := sum_range_succ ..
    have ww : wear B s (h+1) i=wear B s h i+z := sum_range_succ ..
    change bit B s i+buys B s (h+1) i=y+sells B s (h+1) i ∧ _
    change bit B s i+buys B s h i=x+sells B s h i at net; omega

private theorem sumBit {M : ℕ} (B : ℕ → Finset (Fin M)) (t : ℕ) : ∑ x,bit B t x=(B t).card := by
  simp [bit]

private theorem lower {M : ℕ} (a : ℕ → ℕ) (B : ℕ → Finset (Fin M)) (stock : ∀ t, (B t).card = a t)
    (s h : ℕ) : up a (s+h)≤up a s+∑ i,buys B s h i ∧ down a (s+h)≤down a s+∑ i,sells B s h i := by
  induction h with
  | zero => simp [buys,sells]
  | succ h ih =>
    let t:=s+h
    have f i : bit B (t+1) i≤bit B t i+(bit B (t+1) i-bit B t i) := by omega
    have g i : bit B t i≤bit B (t+1) i+(bit B t i-bit B (t+1) i) := by omega
    have u:=sum_le_sum (s:=univ) (fun i _ => f i); have d:=sum_le_sum (s:=univ) (fun i _ => g i)
    simp only [sum_add_distrib,sumBit,stock] at u d
    dsimp only [t] at u d
    simp only [Nat.add_succ,up,down,buys,sells,sum_range_succ,sum_add_distrib] at *
    omega

private def gate {M : ℕ} (a : ℕ → ℕ) (t : ℕ) := univ.filter (fun i : Fin M => ticks i
    (down a t)<ticks i (a 0+up a t))
private theorem gateBit {M : ℕ} (a : ℕ → ℕ) (cap : ∀ t, a t ≤ M) (t : ℕ) (i : Fin M) :
    ticks i (down a t)+bit (gate a) t i=ticks i (a 0+up a t) := by
  have e:=span a t; have c:=cap t
  have lo:=inc i (show down a t≤a 0+up a t by omega)
  have hi:=inc i (show a 0+up a t≤down a t+1*M by omega); rw [counter] at hi
  simp only [bit,gate,mem_filter,mem_univ,true_and]; split_ifs <;> omega

private theorem gateStock {M : ℕ} (a : ℕ → ℕ) (cap : ∀ t, a t ≤ M) (pos : 0 < M) (t : ℕ) :
    (gate (M:=M) a t).card=a t := by
  have e:=sum_congr (s₁:=univ) rfl (fun i _ => gateBit a cap t i)
  rw [sum_add_distrib,tally pos,tally pos,sumBit] at e; have b:=span a t; omega

private theorem flows {M : ℕ} (a : ℕ → ℕ) (cap : ∀ t, a t ≤ M) (s h : ℕ) (i : Fin M) :
    ticks i (a 0+up a s)+buys (gate a) s h i=ticks i (a 0+up a (s+h)) ∧
    ticks i (down a s)+sells (gate a) s h i=ticks i (down a (s+h)) := by
  induction h with
  | zero => simp [buys,sells]
  | succ h ih =>
    let t:=s+h; have e:=gateBit a cap t i; have f:=gateBit a cap (t+1) i
    have u : up a (t+1)=up a t+(a (t+1)-a t) := sum_range_succ ..
    have d : down a (t+1)=down a t+(a t-a (t+1)) := sum_range_succ ..
    have l:=inc i (show down a t≤down a (t+1) by omega)
    have r:=inc i (show a 0+up a t≤a 0+up a (t+1) by omega)
    simp only [buys,sells,sum_range_succ] at ih ⊢
    change _=ticks i (a 0+up a (t+1)) ∧ _=ticks i (down a (t+1))
    dsimp only [t] at *; rcases le_total (a (s+h)) (a (s+h+1)) with le|le
    · have same : down a (s+h+1)=down a (s+h) := by omega
      rw [same] at f ⊢; omega
    · have same : up a (s+h+1)=up a (s+h) := by omega
      rw [same] at f ⊢; omega

private theorem excess {J : Type*} [Fintype J] (f g : J → ℕ) :
    (∑ i,f i)-(∑ i,g i)≤∑ i,(f i-g i) := by
  have e:=sum_le_sum (s:=univ) (fun i _ => (show f i≤g i+(f i-g i) by
    omega)); rw [sum_add_distrib] at e; omega
private theorem exactBill {J : Type*} [Fintype J] (f g : J → ℕ) (cmp : (∀ i, f i ≤ g i) ∨ (∀ i,
    g i ≤ f i)) :
    ∑ i,(f i-g i)=(∑ i,f i)-(∑ i,g i) := by
  rcases cmp with h|h
  · have e:=sum_le_sum (s:=univ) (fun i _ => h i); simp [Nat.sub_eq_zero_of_le,e,h]
  · have e:=sum_congr (s₁:=univ) rfl (fun i _ => Nat.sub_add_cancel (h i))
    rw [sum_add_distrib] at e; exact Nat.eq_sub_of_add_eq e

private def room {M : ℕ} (B : ℕ → Finset (Fin M)) (s r e : ℕ) (i : Fin M) := r+e*(1-bit B s i)
private def stopRoom {M : ℕ} (B : ℕ → Finset (Fin M)) (s r e : ℕ) (i : Fin M) := r+e*bit B s i
private theorem cut {M : ℕ} (B : ℕ → Finset (Fin M)) (s h r e : ℕ) (small : e ≤ 1) :
    bill B s h (2*r+e)=(∑ i,(buys B s h i-room B s r e i)) +
      ∑ i,(sells B s h i-stopRoom B s r e i) := by
  unfold bill; rw [←sum_add_distrib]; apply sum_congr rfl; intro i _
  obtain ⟨net,cost⟩:=balance B s h i; rw [cost]; dsimp only [room,stopRoom]; dsimp only [bit] at *
  interval_cases e <;> split_ifs at * <;> omega

private theorem rooms {M : ℕ} (B : ℕ → Finset (Fin M)) (s r e : ℕ) :
    (∑ i,room B s r e i)=M*r+e*(M-(B s).card) ∧ (∑ i,stopRoom B s r e i)=M*r+e*(B s).card := by
  have lim i : bit B s i≤1 := by dsimp only [bit]; split_ifs <;> decide
  have d:=sum_congr (s₁:=univ) rfl (fun i _ => Nat.sub_add_cancel (lim i))
  simp only [sum_add_distrib,sumBit,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at d
  have c : (∑ i,(1-bit B s i))=M-(B s).card := Nat.eq_sub_of_add_eq d
  simp only [room,stopRoom,sum_add_distrib,←mul_sum,sumBit,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id,c,and_self]

/-- **One finite bank minimizes every window's wear excess at every natural-number cap.**
Let $M > 0$ be the number of tickets $0, \dots, M-1$, and let $a_t \le M$ be the stock at each
clock $t$. There is one choice of success sets $B_t \subseteq \{0, \dots, M-1\}$ for all clocks
simultaneously, with $|B_t| = a_t$ for every $t$, such that the following holds for every
start clock $s$, length $h$ and cap $2r+e$ with $r$ a natural number and $e \in \{0, 1\}$. Let
$U = \sum_{j<h} \max(a_{s+j+1} - a_{s+j}, 0)$ and $D = \sum_{j<h} \max(a_{s+j} - a_{s+j+1}, 0)$.
Then the wear bill of $B$ at cap $2r+e$ on that window equals
$\max(U - (Mr + e(M - a_s)), 0) + \max(D - (Mr + e a_s), 0)$, and it is at most the wear bill,
at the same cap and window, of any success sets $C_t$ with $|C_t| = a_t$ for every $t$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies uniform seeds. The
simultaneous window-wear optimum is local. Proved here. -/
theorem frontier (M : ℕ) (positive : 0 < M) (a : ℕ → ℕ) (cap : ∀ t, a t ≤ M) :
    ∃ B : ℕ → Finset (Fin M), (∀ t,(B t).card=a t) ∧ ∀ s h r e : ℕ,e≤1 →
      let U:=∑ j∈range h,(a (s+j+1)-a (s+j)); let D:=∑ j∈range h,(a (s+j)-a (s+j+1))
      bill B s h (2*r+e)=(U-(M*r+e*(M-a s)))+(D-(M*r+e*a s)) ∧
      ∀ C : ℕ → Finset (Fin M),(∀ t,(C t).card=a t) → bill B s h (2*r+e)≤bill C s h (2*r+e) := by
  let B:=gate (M:=M) a; have size:=gateStock a cap positive
  refine ⟨B,size,?_⟩; intro s h r e small U D
  have totalU (l) : up a (s+l)=up a s+∑ j∈range l,(a (s+j+1)-a (s+j)) := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.add_succ]; simp only [up,sum_range_succ] at *; omega
  have totalD (l) : down a (s+l)=down a s+∑ j∈range l,(a (s+j)-a (s+j+1)) := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.add_succ]; simp only [down,sum_range_succ] at *; omega
  have u : up a (s+h)=up a s+U := totalU h; have d : down a (s+h)=down a s+D := totalD h
  have count:=flows a cap s h; have cu:=sum_congr (s₁:=univ) rfl (fun i _ => (count i).1)
  have cd:=sum_congr (s₁:=univ) rfl (fun i _ => (count i).2)
  simp only [sum_add_distrib,tally positive] at cu cd
  have start:=span a s; let U₀:=M*r+e*(M-a s); let D₀:=M*r+e*a s
  have border (i : Fin M) : ticks i (a 0+up a s+U₀)=ticks i (a 0+up a s)+room B s r e i ∧
      ticks i (down a s+D₀)=ticks i (down a s)+stopRoom B s r e i := by
    have b:=gateBit a cap s i; have stock:=cap s
    dsimp only [U₀,D₀]; interval_cases e
    · simp [room,stopRoom,mul_comm M r,counter]
    · have lo : down a s+(M*r+1*a s)= a 0+up a s+r*M := by rw [mul_comm M r,one_mul]; omega
      have hi : a 0+up a s+(M*r+1*(M-a s))=down a s+(r+1)*M := by
        simp only [one_mul,Nat.add_mul]; rw [mul_comm M r]; omega
      rw [lo,hi,counter,counter]; dsimp only [room,stopRoom,B] at *
      have val : bit (gate a) s i≤1 := by dsimp [bit]; split_ifs <;> decide
      omega
  have wu : (∀ i,buys B s h i≤room B s r e i) ∨ (∀ i,room B s r e i≤buys B s h i) := by
    rcases le_total U U₀ with le|le
    · left; intro i
      have k:=inc i (show a 0+up a (s+h)≤a 0+up a s+U₀ by
        omega)
      have m:=(count i).1; have n:=(border i).1
      exact Nat.le_of_add_le_add_left (m.trans_le (k.trans_eq n))
    · right; intro i
      have k:=inc i (show a 0+up a s+U₀≤a 0+up a (s+h) by
        omega)
      have m:=(count i).1; have n:=(border i).1
      exact Nat.le_of_add_le_add_left (n.symm.trans_le (k.trans_eq m.symm))
  have wd : (∀ i,sells B s h i≤stopRoom B s r e i) ∨ (∀ i,stopRoom B s r e i≤sells B s h i) := by
    rcases le_total D D₀ with le|le
    · left; intro i
      have k:=inc i (show down a (s+h)≤down a s+D₀ by
        omega)
      have m:=(count i).2; have n:=(border i).2
      exact Nat.le_of_add_le_add_left (m.trans_le (k.trans_eq n))
    · right; intro i
      have k:=inc i (show down a s+D₀≤down a (s+h) by
        omega)
      have m:=(count i).2; have n:=(border i).2
      exact Nat.le_of_add_le_add_left (n.symm.trans_le (k.trans_eq m.symm))
  have bu : (∑ i,buys B s h i)=U := by dsimp only [B]; omega
  have bd : (∑ i,sells B s h i)=D := by dsimp only [B]; omega
  have optimum : bill B s h (2*r+e)=_ := (cut B s h r e small)
  rw [exactBill _ _ wu,exactBill _ _ wd,(rooms B s r e).1,(rooms B s r e).2,size,bu,bd] at optimum
  refine ⟨optimum,?_⟩; intro C stock; rw [optimum,cut C s h r e small]
  have bds:=lower a C stock s h
  have l:=excess (buys C s h) (room C s r e); have k:=excess (sells C s h) (stopRoom C s r e)
  rw [(rooms C s r e).1,stock] at l; rw [(rooms C s r e).2,stock] at k; omega

end SwitchWear
