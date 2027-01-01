/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # What a fixed-size deck of induced permutation parities forgets -/

@[expose] public section
namespace OrderParity
open Finset

/-- **Count the marked unordered pairs inside one named subrow modulo two.**
A finite set of positions inherits their original linear order. Sum the pair
marks on its strictly increasing pairs, so that neither diagonals nor duplicate
orientations are charged. For the inversion marks of a rival order the sum is
its induced inversion parity.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered word positions. The fixed-size parity deck is local. Defined here. -/
def deck {I : Type*} [LinearOrder I] (e : I → I → ZMod 2) (S : Finset I) :=
  ∑ i ∈ S, ∑ j ∈ S, if i < j then e i j else 0

private theorem ins {I : Type*} [LinearOrder I] (e : I → I → ZMod 2) (sym : ∀ i j, e i j = e j i)
    (S : Finset I) (i : I) (off : i ∉ S) :
    deck e (insert i S) = deck e S+∑ j ∈ S,e i j := by
  dsimp [deck]; rw [sum_insert off]; simp_rw [sum_insert off]
  simp only [lt_irrefl,ite_false,zero_add]
  rw [sum_add_distrib]
  conv_rhs => rw [add_comm]
  rw [←add_assoc]; congr 1
  rw [←sum_add_distrib]; apply sum_congr rfl; intro j jm
  rcases lt_or_gt_of_ne (show i ≠ j by intro eq; exact off (eq ▸ jm)) with h|h <;>
    simp [h,h.not_gt,sym j i]

private theorem fill {I : Type*} [Fintype I] (C : Finset I) (t : Nat)
    (room : t + C.card ≤ Fintype.card I) : ∃ S : Finset I,S.card = t ∧ ∀ i ∈ C, i ∉ S := by
  classical
  obtain ⟨S,sub,card⟩:=exists_subset_card_eq (n:=t) (s:=univ \ C) (by
    rw [card_sdiff_of_subset (subset_univ _)]; simp; omega)
  exact ⟨S,card,fun i m n => (mem_sdiff.mp (sub n)).2 m⟩

private theorem rect {I : Type*} [Fintype I] [LinearOrder I] (e : I → I → ZMod 2)
    (sym : ∀ i j, e i j = e j i) (k : Nat) (room : k + 4 ≤ Fintype.card I)
    (empty : ∀ S : Finset I, S.card = k+2 → deck e S = 0)
    (a b c d : I) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    e a c+e b d = e a d+e b c := by
  let A : Finset I:={a,b,c,d}; have small : A.card ≤ 4 := by
    have h:=card_insert_le a {b,c,d}; have j:=card_insert_le b {c,d}
    have l:=card_le_two (a:=c) (b:=d)
    dsimp [A]; omega
  obtain ⟨T,n,off⟩:=fill A k (by omega)
  have law (i j : I) (im : i ∈ A) (jm : j ∈ A) (ne : i ≠ j) :
      deck e T + (∑ x ∈ T,e j x) + e i j + (∑ x ∈ T,e i x) = 0 := by
    have ih:=off i im; have jh:=off j jm; have ij : i ∉ insert j T := by simp [ne,ih]
    have h:=empty (insert i (insert j T)) (by simp [ne,ih,jh,n])
    rw [ins e sym _ i ij,ins e sym _ j jh,sum_insert jh] at h; linear_combination h
  have am : a ∈ A := by simp [A]
  have bm : b ∈ A := by simp [A]
  have cm : c ∈ A := by simp [A]
  have dm : d ∈ A := by simp [A]
  linear_combination law a c am cm ac + law b d bm dm bd - law a d am dm ad - law b c bm cm bc

private theorem binary (u : ZMod 2) : u = 0 ∨ u = 1 := by
  have e:=ZMod.natCast_zmod_val u; have bound:=u.val_lt
  rcases (show u.val = 0 ∨ u.val = 1 by omega) with h|h <;> rw [h] at e <;> simp_all
private theorem twice (u : ZMod 2) : u+u = 0 := by rcases binary u with rfl|rfl <;> decide

private theorem switching {I : Type*} [Fintype I] [LinearOrder I] (e : I → I → ZMod 2)
    (sym : ∀ i j, e i j = e j i) (k : Nat) (room : k + 4 ≤ Fintype.card I)
    (empty : ∀ S : Finset I, S.card = k+2 → deck e S = 0) :
    ∃ c : ZMod 2, ∃ b : I → ZMod 2,∀ i j, i ≠ j → e i j = b i + b j + c := by
  obtain ⟨A,n,_⟩:=fill (∅ : Finset I) 3 (by simp; omega)
  obtain ⟨o,a,b,oa,ob,ab,rfl⟩:=Finset.card_eq_three.mp n
  let tri:=fun i j => e i j+e i o+e j o
  have move i j t (io : i ≠ o) (jo : j ≠ o) (to' : t ≠ o) (ij : i ≠ j) (it : i ≠ t) :
      tri i j = tri i t := by
    have h:=rect e sym k room empty i o j t ij it (Ne.symm jo) (Ne.symm to')
    dsimp [tri]; rw [sym o j,sym o t] at h; linear_combination h+twice (e j o)-twice (e t o)
  have rev i j : tri i j = tri j i := by dsimp [tri]; rw [sym i j]; ring
  have constant i j (io : i ≠ o) (jo : j ≠ o) (ij : i ≠ j) : tri i j = tri a b := by
    by_cases ia : i = a
    · subst i; exact move a j b io jo (Ne.symm ob) ij ab
    by_cases ja : j = a
    · subst j; rw [rev]; exact move a i b jo io (Ne.symm ob) (Ne.symm ij) ab
    exact (move i j a io jo (Ne.symm oa) ij ia).trans ((rev i a).trans
      (move a i b (Ne.symm oa) io (Ne.symm ob) (Ne.symm ia) ab))
  let c:=tri a b; let color:=fun i => if i = o then c else e i o
  refine ⟨c,color,?_⟩; intro i j ne; by_cases io : i = o <;> by_cases jo : j = o
  · grind
  · subst i; simp [color,jo,sym o j]; linear_combination -(twice c)
  · subst j; simp [color,io]; linear_combination -(twice c)
  · have h:=constant i j io jo ne; dsimp [tri] at h; simp only [color,io,jo,ite_false]
    change _ = _+_+tri a b
    linear_combination h-twice (e i o)-twice (e j o)

private theorem curve {I : Type*} [LinearOrder I] (e : I → I → ZMod 2) (sym : ∀ i j, e i j = e j i)
    (b : I → ZMod 2) (c : ZMod 2) (h : ∀ i j, i ≠ j → e i j = b i + b j + c) (S : Finset I) :
    deck e S+(∑ i ∈ S,b i) = S.card*(∑ i ∈ S,b i)+(S.card.choose 2)*c := by
  induction S using Finset.induction_on with
  | empty => simp [deck]
  | @insert i S off ih =>
    rw [ins e sym _ _ off,sum_insert off,card_insert_of_notMem off,Nat.choose_succ_succ S.card 1]
    simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
    have eq : (∑ j ∈ S,e i j) = S.card*b i+(∑ j ∈ S,b j)+S.card*c := by
      rw [sum_congr rfl (fun j m => h i j (fun eq => off (eq ▸ m)))]
      simp [sum_add_distrib,nsmul_eq_mul]
    rw [eq]; linear_combination ih

/-- **The silent pair-mark patterns of an interior subset deck are cuts plus one constant.**
On a finite linearly ordered set of at least k plus four names, observe the
parity of marked pairs inside each subset of size k plus two. The pair marks
are symmetric binary values; diagonal marks are never read. All readings vanish
exactly for a switching pattern: a pair of distinct names is marked by the sum
modulo two of their two vertex bits and a global bit. At even subset size the
vertex bits can be taken constant. The global bit must vanish if the number
of pairs in a measured set is odd. The converse allows arbitrary vertex bits
at odd size, even when some names receive equal bits.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named positions. The fixed-size pair-parity kernel is local. Proved here. -/
theorem kernel {I : Type*} [Fintype I] [LinearOrder I] (k : Nat) (room : k + 4 ≤ Fintype.card I)
    (e : I → I → ZMod 2) (sym : ∀ i j, e i j = e j i) :
    (∀ S : Finset I, S.card = k+2 → deck e S = 0) ↔
    ∃ c : ZMod 2, ∃ b : I → ZMod 2,(∀ i j, i ≠ j → e i j = b i + b j + c) ∧
      (Even (k+2) → ∀ i,b i = 0) ∧ ((k+2).choose 2 : ZMod 2)*c = 0 := by
  have sum k (b : I → ZMod 2) (c : ZMod 2) (S : Finset I) (cnt : S.card = k+2)
      (h : ∀ i j, i ≠ j → e i j = b i + b j + c) :
      deck e S = (if Even (k+2) then (∑ i ∈ S,b i) else 0)+((k+2).choose 2 : ZMod 2)*c := by
    have z:=curve e sym b c h S; rw [cnt] at z
    have parity : ((k+2:Nat):ZMod 2) = if Even (k+2) then 0 else 1 := by
      rw [←ZMod.natCast_mod]
      rcases Nat.mod_two_eq_zero_or_one (k+2) with m|m <;> simp_all [Nat.even_iff]
    rw [parity] at z; split_ifs at z ⊢ <;>
      first | linear_combination z | linear_combination z - twice (∑ i ∈ S,b i)
  constructor
  · intro silent; obtain ⟨c,b,h⟩:=switching e sym k room silent
    obtain ⟨S,cnt,_⟩:=fill (∅ : Finset I) (k+2) (by simp; omega)
    by_cases even : Even (k+2)
    · have const i j : b i = b j := by
        by_cases ij : i = j; · rw [ij]
        obtain ⟨T,sz,out⟩:=fill ({i,j} : Finset I) (k+1) (by
          have :=card_le_two (a:=i) (b:=j); omega)
        have im:=out i (by simp); have jm:=out j (by simp)
        have lhs x (xm : x ∉ T) : b x+(∑ i ∈ T,b i)+((k+2).choose 2 : ZMod 2)*c = 0 := by
          have cnt : (insert x T).card = k+2 := by simp [xm,sz]
          have v:=sum k b c _ cnt h; rw [silent _ cnt] at v; simpa [even,sum_insert xm] using v.symm
        linear_combination lhs i im - lhs j jm
      have eq i j (ne : i ≠ j) : e i j = 0+0+c := by rw [h i j ne,const i j,twice]; simp
      refine ⟨c,fun _ => 0,eq,fun _ _ => rfl,?_⟩; have v:=sum k _ c S cnt eq
      rw [silent _ cnt] at v; simpa [even] using v.symm
    · refine ⟨c,b,h,fun ev => False.elim (even ev),?_⟩; have z:=sum k b c S cnt h
      rw [silent _ cnt] at z; simpa [even] using z.symm
  · rintro ⟨c,b,h,zero,phase⟩ S cnt; rw [sum k b c S cnt h,phase]; split_ifs with yes
    · simp [zero yes]
    · simp

/-- **Compare a rival linear order with the original order on both ends of a pair.**
Ranks of named positions are natural numbers. The mark is one if the two
orders disagree on this pair and zero otherwise, with zero on the diagonal.
The inverse result uses distinct ranks at distinct positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
named word positions. The inversion mark is local. Defined here. -/
def reversal {I : Type*} [LinearOrder I] (r : I → Nat) (i j : I) : ZMod 2 :=
  if (i < j ∧ r j < r i) ∨ (j < i ∧ r i < r j) then 1 else 0

private theorem bits (a b c : ZMod 2) : a+b+c = 0 ↔ ((a = b) ↔ c = 0) := by
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
    rcases binary c with rfl|rfl <;> decide

private theorem parityPhase (n : Nat) : (n.choose 2 : ZMod 2) = if n%4 < 2 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _|_|_|_|n
    · decide
    · decide
    · decide
    · decide
    have h:=ih n (by omega)
    have step : (n+4).choose 2 = n.choose 2+4*n+6 := by
      simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.choose_zero_right]
      change _ = n.choose (Nat.succ 1)+4*n+6; omega
    rw [step]; push_cast; have v : (4:ZMod 2) = 0 := by decide
    have w : (6:ZMod 2) = 0 := by decide
    rw [v,w,zero_mul,add_zero,add_zero,h]
    simp [show (n+4)%4=n%4 by omega]

/-- **A fixed-size order-sign deck leaves precisely rotation and reversal freedoms modulo four.**
On finitely many linearly arranged named positions, compare a second order with
no tied ranks. Observe the induced permutation parity for every subset of size
K, where K is at least two and excludes at least two positions. If K is two
modulo four, only the original order is invisible. For zero modulo four a
global reversal is also possible. At three modulo four exactly cyclic rotations
are invisible, and at one modulo four reversed rotations are possible as well.
A rotation is represented by a monotone two-color cut: within each color the
orientation is kept, and pairs across the cut switch orientation. Reversing all
orientations applies to that entire cut order. The converse holds for every
such cut; no additional permutation can pass the same deck.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered positions. The residue-class classification is local. Proved here. -/
theorem orders (n k : Nat) (room : k + 4 ≤ n + 1) (r : Fin (n + 1) → Nat)
    (injective : Function.Injective r) :
    (∀ S : Finset (Fin (n+1)),S.card = k+2 → deck (reversal r) S = 0) ↔
      ∃ rev : Bool, ∃ s : Fin (n+1) → Bool, Monotone s ∧
        (Even (k+2) → ∀ i,s i = false) ∧ ((k+2)%4≥2 → rev = false) ∧
        ∀ i j, i < j → (r i < r j ↔ ((s i = s j) ↔ rev = false)) := by
  let e:=reversal r
  have sym i j : e i j = e j i := by dsimp [e,reversal]; simp only [or_comm]
  have rule i j (lt : i < j) : e i j = 0 ↔ r i < r j := by
    have neq:=injective.ne lt.ne; dsimp [e,reversal]; simp [lt,lt.not_gt]; omega
  have ker:=kernel k (I:=Fin (n+1)) (by simpa using room) e sym
  constructor
  · intro silent; obtain ⟨c,b,mark,even,par⟩:=ker.mp silent
    let rev:=decide (c ≠ 0); let s:=fun i => decide (b i ≠ b 0)
    have same i j : s i = s j ↔ b i = b j := by
      rcases binary (b i) with u|u <;> rcases binary (b j) with v|v <;>
        rcases binary (b 0) with x|x <;> simp [s,u,v,x]
    have compare i j (lt : i < j) : r i < r j ↔ ((s i = s j) ↔ rev = false) := by
      rw [←rule i j lt,mark i j lt.ne,bits,same]; simp [rev]
    refine ⟨rev,s,?_,?_,?_,compare⟩
    · intro i j le; by_contra! bad
      have colors (a b : Bool) (bad : b<a) : a=true ∧ b=false := by
        revert bad; cases a <;> cases b <;> decide
      obtain ⟨si,sj⟩:=colors _ _ bad
      have base : s 0 = false := by simp [s]
      have lt : i < j := by apply lt_of_le_of_ne le; grind
      have il : (0:Fin (n+1)) < i := lt_of_le_of_ne (Fin.zero_le _) (by grind)
      have p:=compare 0 i il; have q:=compare i j lt; have t:=compare 0 j (il.trans lt)
      have a:=injective.ne il.ne; have b:=injective.ne lt.ne; have c:=injective.ne (il.trans lt).ne
      rw [base,si] at p; rw [si,sj] at q; rw [base,sj] at t
      cases cr : rev <;> rw [cr] at p q t <;> simp at p q t <;> omega
    · intro ev i; simp [s,even ev]
    · intro m; rw [parityPhase] at par
      have zero : c = 0 := by simpa [show ¬(k+2)%4 < 2 by omega] using par
      simp [rev,zero]
  · rintro ⟨rev,s,_,even,phase,comp⟩
    let c : ZMod 2:=if rev then 1 else 0; let b : Fin (n+1) → ZMod 2:= fun i => if s i then 1 else 0
    have orient i j (lt : i < j) : e i j = b i + b j + c := by
      have t:=comp i j lt; have v:=rule i j lt; have neq:=injective.ne lt.ne
      have sameZero : (b i+b j+c=0) ↔ ((s i=s j) ↔ rev=false) := by
        cases ci : s i <;> cases cj : s j <;> cases rev <;>
          simp only [b,c,ci,cj,Bool.false_eq_true,ite_false,ite_true] <;> decide
      have eq:=(v.trans t).trans sameZero.symm
      rcases binary (e i j) with h|h <;> rcases binary (b i+b j+c) with k|k <;> grind
    apply ker.mpr; refine ⟨c,b,?_,fun ev i => by simp [b,even ev],?_⟩
    · intro i j ne; rcases lt_or_gt_of_ne ne with lt|lt; · exact orient i j lt
      rw [sym,orient j i lt]; ring
    · rw [parityPhase]; by_cases small : (k+2)%4 < 2
      · simp [small]
      · simp [small,c,phase (by omega)]

end OrderParity
