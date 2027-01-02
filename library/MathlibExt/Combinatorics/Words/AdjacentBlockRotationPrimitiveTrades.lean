/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Minimal ambiguities for random exchanges of adjacent blocks -/

@[expose] public section
namespace BlockTrade
open Finset

/-- **An exchange crosses exactly the pairs with one position in each moved block.**
The two half-open blocks are $[a,b)$ and $[b,c)$ in their original order.
The entry at $x,y$ is one if $x$ lies in the left block and $y$ in the
right block, and zero otherwise. On a word of distinctly indexed letters,
for original positions $x<y$, it is one exactly when the exchange puts the
later letter before the earlier one; for $x\ge y$ it is zero. Empty or
reversed blocks contribute zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The isolated block-exchange reading is local. Defined here. -/
def cross (a b c x y : ℕ) : ℤ := if a ≤ x ∧ x < b ∧ b ≤ y ∧ y < c then 1 else 0

/-- **The exchange menu has two possible starting cuts and one long interval of final letters.**
For $n$ short moves per starting cut, the middle cut of move $i$ is $i+2$
and its right block has one letter. The long move has middle cut two and
right block length $n$. The left block begins at cut zero or one. Its
integer weights may be signed when comparing two laws. For original
positions $x<y$, the reading at $x,y$ sums the weights of exactly those
moves reversing that named pair; for $x\ge y$ it is zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies position comparisons. The incomplete exchange survey is local. Defined here. -/
def reading {n : ℕ} (a b : Fin n → ℤ) (u v : ℤ) (x y : ℕ) : ℤ :=
  (∑ i, (a i * cross 0 (i.val+2) (i.val+3) x y + b i * cross 1 (i.val+2) (i.val+3) x y)) +
    u * cross 0 2 (n+2) x y + v * cross 1 2 (n+2) x y

private theorem column {n : ℕ} (a b : Fin n → ℤ) (u v : ℤ) (x : ℕ) (k : Fin n) :
    reading a b u v x (k.val+2) =
      (if x < k.val+2 then a k else 0) + (if 1 ≤ x ∧ x < k.val+2 then b k else 0) +
      (if x < 2 then u else 0) + (if x=1 then v else 0) := by
  classical
  have onlyOne (i : Fin n) : i.val+2 ≤ k.val+2 ∧ k.val+2 < i.val+3 ↔ i=k := by
    constructor
    · rintro ⟨h,j⟩; apply Fin.ext; omega
    · rintro rfl; omega
  have small (i : Fin n) (p : ℕ) : cross p (i.val+2) (i.val+3) x (k.val+2) =
      if i=k then (if p ≤ x ∧ x < k.val+2 then 1 else 0) else 0 := by
    by_cases e : i=k
    · subst i; simp [cross]
    · rw [ite_eq_right e]; unfold cross; apply ite_eq_right
      intro h; exact e ((onlyOne i).mp h.2.2)
  have tailEnd : k.val+2 < n+2 := by omega
  unfold reading
  rw [sum_eq_single_of_mem k (mem_univ _) (fun i _ ne => by simp [small i, ne])]
  simp only [cross, Nat.zero_le, true_and, tailEnd, and_true]
  split_ifs <;> omega

private theorem outside {n : ℕ} (a b : Fin n → ℤ) (u v : ℤ) (x y : ℕ)
    (out : ¬(2 ≤ y ∧ y < n+2)) : reading a b u v x y=0 := by
  have exc (i : Fin n) : ¬(i.val+2 ≤ y ∧ y < i.val+3) := by omega
  simp [reading,cross,exc,out]

/-- **With at least two short moves per cut, every indistinguishable change uses the entire menu.**
For integer weights on both copies of all $n$ short moves and the two long
moves, with $n\ge2$, the two complete named-pair inversion tables agree
exactly when there is one integer shift. It adds the same amount to every
cut-zero short weight and the cut-one long weight, and subtracts it from
every cut-one short weight and the cut-zero long weight. Thus fixing even
one move's weight removes the ambiguity. No positivity is assumed here.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered positions. The full indistinguishability criterion for this menu is local.
Proved here. -/
theorem kernel {n : ℕ} (hn : 2 ≤ n) (a b A B : Fin n → ℤ) (u v U V : ℤ) :
    (∀ x y, x < y → reading a b u v x y = reading A B U V x y) ↔
      ∃ d : ℤ, U=u-d ∧ V=v+d ∧ ∀ i, A i=a i+d ∧ B i=b i-d := by
  constructor
  · intro same
    have zero (k : Fin n) := same 0 (k.val+2) (by omega)
    have one (k : Fin n) := same 1 (k.val+2) (by omega)
    let k : Fin n := ⟨1,by omega⟩
    have two := same 2 (k.val+2) (by simp [k])
    simp only [column] at zero one two
    have z (i : Fin n) : a i+u=A i+U := by simpa using zero i
    have o (i : Fin n) : a i+b i+u+v=A i+B i+U+V := by simpa using one i
    have t : a k+b k=A k+B k := by simpa [k] using two
    have j:=o k; refine ⟨u-U,by omega,by omega,fun i => ?_⟩
    have f:=z i; have g:=o i; omega
  · rintro ⟨d,rfl,rfl,diff⟩ x y _
    by_cases live : 2 ≤ y ∧ y < n+2
    · let k : Fin n := ⟨y-2,by omega⟩
      have e : y=k.val+2 := by dsimp [k]; omega
      rw [e,column,column,(diff k).1,(diff k).2]; split_ifs <;> omega
    · rw [outside _ _ _ _ _ _ live,outside _ _ _ _ _ _ live]

/-- **Uniform laws on disjoint move sets of arbitrarily large size have identical pair surveys.**
For $n\ge2$ use all $n$ cut-zero short moves and the cut-one long move in
one experiment, and the opposite $n+1$ moves in the other, each with one
ticket. Both experiments have $n+1$ tickets. Their integer inversion
counts agree at every original pair, so division by the common total gives
identical probabilities. Any pair of fits supported on this same menu that
agrees on even one long ticket weight agrees at every move.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The unbounded minimal pairs of exchange laws are local. Proved here. -/
theorem trades {n : ℕ} (hn : 2 ≤ n) :
    (∀ x y, x < y → reading (n:=n) (fun _ => 1) (fun _ => 0) 0 1 x y =
      reading (n:=n) (fun _ => 0) (fun _ => 1) 1 0 x y) ∧
    ∀ (a b A B : Fin n → ℤ) (u v V : ℤ),
      (∀ x y, x < y → reading a b u v x y=reading A B u V x y) → a=A ∧ b=B ∧ v=V := by
  constructor
  · apply (kernel hn ..).mpr; exact ⟨-1,by decide,by decide,fun _ => by decide⟩
  · intro a b A B u v V h
    obtain ⟨d,e,f,g⟩ := (kernel hn ..).mp h
    have hd : d=0 := by omega
    exact ⟨funext (fun i => by rw [(g i).1,hd,add_zero]),
      funext (fun i => by rw [(g i).2,hd,sub_zero]),by omega⟩


/-- **A two-start menu allows arbitrary right blocks between named cuts.**
A finite menu lists pairs of middle and end cuts. Each listed right block
can be preceded by a left block beginning at zero or at one, with separate
integer weights. For original positions $x<y$, the entry at $x,y$ is the
total weight of the operations reversing them; for $x\ge y$ it is zero.
Repeated endpoint pairs, if supplied, contribute additively. This register
is defined without an ordering premise.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The two-start block survey is local. Defined here. -/
def survey {E : Type*} [Fintype E] (m n : E → ℕ) (a b : E → ℤ) (x y : ℕ) :=
  ∑ e, (a e * cross 0 (m e) (n e) x y + b e * cross 1 (m e) (n e) x y)

private def interval (m n y : ℕ) : ℤ := if m ≤ y ∧ y < n then 1 else 0

private theorem atCut (p m n u v : ℕ) (small : p ≤ 1) (lo : 2 ≤ u) (later : u < v)
    (proper : m < n) :
    cross p m n (u-1) (v-1)-cross p m n u (v-1)-cross p m n (u-1) v+cross p m n u v =
      if m=u ∧ n=v then 1 else 0 := by
  unfold cross; split_ifs <;> omega

private theorem difference {E : Type*} [Fintype E] (m n : E → ℕ) (a b : E → ℤ)
    (u v : ℕ) (lo : 2 ≤ u) (later : u < v) (proper : ∀ e, m e < n e) :
    survey m n a b (u-1) (v-1)-survey m n a b u (v-1)-survey m n a b (u-1) v+
      survey m n a b u v = ∑ e, if m e=u ∧ n e=v then a e+b e else 0 := by
  classical
  unfold survey; rw [←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]; apply sum_congr rfl
  intro e _; have L:=atCut 0 (m e) (n e) u v (by decide) lo later (proper e)
  have R:=atCut 1 (m e) (n e) u v (by decide) lo later (proper e)
  split_ifs at L R ⊢ <;> linear_combination a e * L + b e * R

private theorem leftmost {E : Type*} [Fintype E] (m n : E → ℕ) (a b : E → ℤ)
    (start : ∀ e, 2 ≤ m e) (y : ℕ) : survey m n a b 0 y = ∑ e, a e * interval (m e) (n e) y := by
  apply sum_congr rfl; intro e _; have h:=start e
  simp [cross,interval,show 0 < m e by omega]

/-- **Pair observations determine the total at every block and the net flow at each cut.**
On a finite menu of distinct right blocks with middle cuts at least two and
strictly later end cuts, each block can start the exchange at either zero
or one. Two integer laws have identical named inversion counts exactly when
the combined weights of the two starts agree at every block and the changes
of start-zero weight have zero total across every cut. A block crosses cut
$y$ when its middle cut is at most $y$ and its end cut is larger. Thus the
remaining transfers form the circulations of the allowed endpoint graph.
No degree bound, common block length or nonnegativity assumption is needed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered word positions. The endpoint-flow description is local. Proved here. -/
theorem flows {E : Type*} [Fintype E] (m n : E → ℕ) (a b A B : E → ℤ)
    (start : ∀ e, 2 ≤ m e) (proper : ∀ e, m e < n e)
    (distinct : Function.Injective (fun e => (m e, n e))) :
    (∀ x y, survey m n a b x y = survey m n A B x y) ↔
      (∀ e, a e+b e=A e+B e) ∧
      ∀ y, (∑ e, (a e-A e) * (if m e ≤ y ∧ y < n e then 1 else 0))=0 := by
  classical
  constructor
  · intro same; constructor
    · intro f
      have eq (u v : E → ℤ) : (∑ e, if m e=m f ∧ n e=n f then u e+v e else 0)=u f+v f := by
        have singles e : (m e=m f ∧ n e=n f) ↔ e=f :=
          ⟨fun t => distinct (Prod.ext t.1 t.2), fun t => t ▸ ⟨rfl,rfl⟩⟩
        simp only [singles,sum_ite_eq',mem_univ,ite_true]
      have d:=difference m n a b (m f) (n f) (start f) (proper f) proper
      simpa only [same,difference m n A B _ _ (start f) (proper f) proper,eq] using d.symm
    · intro y; have eq:=same 0 y; rw [leftmost _ _ _ _ start,leftmost _ _ _ _ start] at eq
      simpa only [sub_mul,sum_sub_distrib,sub_eq_zero,interval] using eq
  · rintro ⟨tot,bal⟩ x y; by_cases zero : x=0
    · subst x; rw [leftmost _ _ _ _ start,leftmost _ _ _ _ start]
      simpa only [sub_mul,sum_sub_distrib,sub_eq_zero,interval] using bal y
    · apply sum_congr rfl; intro e _
      have eq : cross 1 (m e) (n e) x y=cross 0 (m e) (n e) x y := by
        simp [cross,show 1 ≤ x by omega]
      rw [eq,←add_mul,←add_mul,tot]

end BlockTrade
