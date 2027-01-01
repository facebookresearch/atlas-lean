/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Worst-offset fairness for comparison prices on a cyclic key order -/

@[expose] public section
namespace CutFair
open Finset

/-- **Moving the start across a block reverses exactly the cross-block comparisons.**
On a finite cyclic key order, prices are supplied symmetrically on the two ends of each
comparison. Its price
is charged once when one end belongs to the displaced block and the other does
not. Translating the block varies the hidden start while preserving its shape.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies comparison queries.
The shifted separation measure is local. Defined here. -/
def bill {I : Type*} [Add I] [Fintype I] [DecidableEq I] (w : I → I → ℚ) (s : I) (B : Finset I) :=
  ∑ i ∈ B,∑ j ∈ Bᶜ,w (s+i) (s+j)

/-- **Changing the cut of a circular ranking reverses exactly the comparisons crossing its arc.**
Express the two key positions relative to the first cut. Moving it forward by
$d$ reverses their strict comparison precisely when exactly one position lies
strictly before $d$ in the old ranking.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies comparison queries.
The cut interpretation is local. Proved here. -/
theorem crossed (n : Nat) [NeZero n] (a b d : ZMod n) :
    (¬(a.val<b.val ↔ (a-d).val<(b-d).val)) ↔ ¬(a.val<d.val ↔ b.val<d.val) := by
  have wrap (z : ZMod n) : (z-d).val=if d.val≤z.val then z.val-d.val else n+z.val-d.val := by
    split_ifs with h; · exact ZMod.val_sub h
    have vals := ZMod.val_add (z-d) d; rw [sub_add_cancel] at vals
    have za:=ZMod.val_lt z; have da:=ZMod.val_lt d; have diff:=ZMod.val_lt (z-d)
    by_cases small : (z-d).val+d.val<n
    · rw [Nat.mod_eq_of_lt small] at vals; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at vals; omega
  rw [wrap a,wrap b]; have :=ZMod.val_lt a; have :=ZMod.val_lt b; have :=ZMod.val_lt d
  split_ifs <;> omega

private theorem mixed {I : Type*} [AddCommGroup I] [Fintype I] [DecidableEq I] (w : I → I → ℚ)
    (sym : ∀ i j, w i j = w j i) s B a b (am : a ∉ B) (bm : b ∉ B) (ab : a ≠ b) :
    bill w s (insert a B)+bill w s (insert b B)-bill w s B-bill w s (insert a (insert b B))=
      2*w (s+a) (s+b) := by
  let f := fun i j => w (s+i) (s+j)
  have expand S : bill w s S=(∑ i ∈ S,∑ j,f i j)-∑ i ∈ S,∑ j ∈ S,f i j := by
    dsimp [bill]; rw [←sum_sub_distrib]; apply sum_congr rfl; intro i im
    have h := sum_compl_add_sum S (fun j => f i j); dsimp [f] at *; linarith
  simp only [expand,sum_insert am,sum_insert bm,sum_insert (show a ∉ insert b B by simp [ab,am]),
    sum_add_distrib]; dsimp [f]; rw [sym (s+b) (s+a)]; ring

/-- **The averaged price schedule is a competitor with the same chord inventory.**
On a finite cyclic key order, its price on a pair depends only on the displacement between the two
endpoints.
For every prescribed displacement the total assigned price is unchanged.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite comparisons.
The price normalization is local. Proved here. -/
theorem inventory {I : Type*} [AddCommGroup I] [Fintype I] (w : I → I → ℚ) (d : I) :
    let total := fun k => ∑ i,w i (i+k)
    let v := fun i j => total (j-i)/(Fintype.card I:ℚ)
    (∑ a,v a (a+d))=total d := by
  intro total v; have n : (Fintype.card I:ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [v,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ n]

/-- **Simultaneous optimality at every circular offset forces a translation-invariant panel.**
For a symmetric price matrix with zero diagonal, fix the total price of each directed chord
length in a finite cyclic key order.
Average those prices uniformly over all starts. Its constant separation for
each block is a sharp upper bound for the worst starting position of any panel
with the same totals. A panel attains all those upper bounds exactly when its
price on each individual chord is independent of the start. It suffices to
monitor each open arc and the three arcs obtained by including either or both
endpoints. A uniform shortfall of at most $E$ in these guarantees bounds every
individual chord price error by the number of starts times $E$. The interior blocks may be any sets
excluding the two named endpoints, including the circular open arcs.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives ordered input queries.
The simultaneous equality and inverse result is local. Proved here. -/
theorem rigidity {I : Type*} [AddCommGroup I] [Fintype I] [DecidableEq I] (w : I → I → ℚ)
    (sym : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0) (M : I → Finset I)
    (interior : ∀ d, 0 ∉ M d ∧ d ∉ M d) :
    let total := fun d => ∑ i,w i (i+d)
    let avg := fun i j => total (j-i)/(Fintype.card I:ℚ)
    let shapes := fun d => [M d,insert 0 (M d),insert d (M d),insert 0 (insert d (M d))]
    (∀ B : Finset I,∃ s,bill w s B≤bill avg 0 B) ∧
      ((∀ d,∀ B ∈ shapes d,∀ s,bill avg 0 B≤bill w s B) ↔ w=avg) ∧
      ∀ E : ℚ,0≤E → (∀ d,∀ B ∈ shapes d,∀ s,bill avg 0 B-E≤bill w s B) →
        ∀ a b,|w a b-avg a b|≤(Fintype.card I:ℚ)*E := by
  classical
  intro total avg shapes; have N : (Fintype.card I:ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have sumEdge a b : (∑ s,w (s+a) (s+b))=total (b-a) := by
    have e:=Equiv.sum_comp (Equiv.addRight a) (fun u => w u (u+(b-a)))
    simpa [total,add_assoc,add_left_comm,add_comm,sub_eq_add_neg] using e
  have flat s B : bill avg s B=bill avg 0 B := by simp [bill,avg]
  have sa a b : avg a b=avg b a := by
    dsimp [avg]; rw [←sumEdge a b,←sumEdge b a]; congr 1; apply sum_congr rfl
    intro i _; exact sym _ _
  have sumAll B : (∑ s,bill w s B)=∑ _s : I,bill avg 0 B := by
    dsimp only [bill]; rw [sum_comm]; simp_rw [sum_comm (s:=univ) (t:=Bᶜ),sumEdge]
    simp only [zero_add,avg,sum_const,nsmul_eq_mul]; rw [mul_sum]; apply sum_congr rfl; intro i _
    rw [mul_sum]; apply sum_congr rfl; intro j _; rw [card_univ,mul_div_cancel₀ _ N]
  constructor
  · intro B; by_contra! all
    have h:=sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun s _ => all s)
    rw [sumAll] at h; exact lt_irrefl _ h
  · constructor
    · constructor
      · intro lower; have equal d B (bm : B ∈ shapes d) s : bill w s B=bill avg 0 B :=
          ((sum_eq_sum_iff_of_le (fun t _ => lower d B bm t)).1 (sumAll B).symm s (mem_univ _)).symm
        funext a b; by_cases ab : a=b; · subst b; simp [avg,total,diag]
        let d:=b-a; have non : (0:I)≠d := Ne.symm (sub_ne_zero.mpr (Ne.symm ab))
        have m:=mixed w sym a (M d) 0 d (interior d).1 (interior d).2 non
        have r:=mixed avg sa 0 (M d) 0 d (interior d).1 (interior d).2 non
        rw [equal d _ (by simp [shapes]),equal d _ (by simp [shapes]),
          equal d _ (by simp [shapes]),equal d _ (by simp [shapes])] at m
        rw [add_zero,show a+d=b by dsimp [d]; abel] at m; simp only [zero_add] at r
        have back : avg 0 d=avg a b := by simp [avg,d]
        linarith only [m,r,back]
      · intro eq d B _ s; rw [eq]; exact (flat s B).ge
    · intro E ep near a b
      have budget d B (bm : B ∈ shapes d) s : bill w s B≤bill avg 0 B+((Fintype.card I:ℚ)-1)*E := by
        have h:=sum_le_sum (s:=univ.erase s) (fun z _ => near d B bm z)
        have total:=sum_erase_add univ (fun z => bill w z B) (mem_univ s)
        rw [sumAll] at total; simp only [sum_const,card_erase_of_mem (mem_univ s),card_univ,
          nsmul_eq_mul,Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨s⟩),Nat.cast_one] at h total
        linarith only [total,h]
      by_cases ab : a=b
      · subst b; have z : avg a a=0 := by simp [avg,total,diag]
        rw [z,diag,sub_zero,abs_zero]; positivity
      let d:=b-a; have non : (0:I)≠d := Ne.symm (sub_ne_zero.mpr (Ne.symm ab))
      have U:=mixed w sym a (M d) 0 d (interior d).1 (interior d).2 non
      have V:=mixed avg sa 0 (M d) 0 d (interior d).1 (interior d).2 non
      have eq : avg 0 d=avg a b := by simp [avg,d]
      rw [add_zero,show a+d=b by dsimp [d]; abel] at U; simp only [zero_add] at V
      let X:=insert 0 (M d); let Y:=insert d (M d); let Z:=insert 0 Y
      have bx : X ∈ shapes d := by simp [X,shapes]
      have by' : Y ∈ shapes d := by simp [Y,shapes]
      have bz : Z ∈ shapes d := by simp [Z,Y,shapes]
      have bm : M d ∈ shapes d := by simp [shapes]
      have lx:=near d X bx a; have ly:=near d Y by' a
      have lz:=near d Z bz a; have lm:=near d _ bm a
      have ux:=budget d X bx a; have uy:=budget d Y by' a
      have uz:=budget d Z bz a; have um:=budget d _ bm a
      change bill w a X+bill w a Y-bill w a (M d)-bill w a Z=2*w a b at U
      change bill avg 0 X+bill avg 0 Y-bill avg 0 (M d)-bill avg 0 Z=2*avg 0 d at V
      apply abs_le.mpr; constructor <;> linarith only [U,V,eq,lx,ly,lz,lm,ux,uy,uz,um]

end CutFair
