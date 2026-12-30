/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace InformationTheory

private def mark (b : Bool) : ℤ := if b then 1 else 0
private def single (a b c : Bool) : ℤ := if mark a+mark b+mark c=1 then 1 else 0

private theorem collapse {I : Type} [Fintype I] [DecidableEq I] (f : I → Bool) (i j : I)
    (ne : i ≠ j) (k : ℤ) (budget : ∑ l, mark (f l) = k) :
    (∑ l, if l=i ∨ l=j then 0 else single (f i) (f j) (f l)) =
      k + ((Fintype.card I:ℤ)-2*k-1)*(mark (f i)+mark (f j))+
        (3*k-2*Fintype.card I+2)*(mark (f i)*mark (f j)) := by
  have per (l : I) : (if l=i ∨ l=j then 0 else single (f i) (f j) (f l)) =
      single (f i) (f j) (f l) - (if l=i then single (f i) (f j) (f i) else 0) -
      (if l=j then single (f i) (f j) (f j) else 0) := by
    by_cases h : l=i; · subst l; simp [ne]
    by_cases g : l=j; · subst l; simp [h]
    simp [h,g]
  simp_rw [per]; rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]; simp only [Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  have ff (b : Bool) : single false false b=mark b := by cases b <;> decide
  have tf (b : Bool) : single true false b=1-mark b := by cases b <;> decide
  have ft (b : Bool) : single false true b=1-mark b := by cases b <;> decide
  have tt (b : Bool) : single true true b=0 := by cases b <;> decide
  dsimp only [mark] at budget
  cases e : f i <;> cases g : f j <;>
    simp only [ff,tf,ft,tt,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mark,Bool.false_eq_true,ite_false,ite_true,budget] <;> ring

private def ticket (s : Bool) (i : Fin 2 × Fin 3) (j : Fin 7) : Bool :=
  if j<2 then decide (j.val=i.1.val) else if j<4 then
    decide (j.val=2+(if s then 1-i.1.val else i.1.val)) else decide (j.val≠4+i.2.val)

/-- **A critical sampling density hides pair counts from every one-hit triple audit.**
Two fixed-budget samplers on the same finite roster use the same finite seed set. Each seed
selects exactly $k$ of the $n$ names. Suppose the samplers agree on the inclusion count of
each name and on the number of seeds hitting exactly one member of every distinct triple.
Then all pair inclusion counts agree unless $3k=2n-2$. At that density the exception is real:
two six-seed samplers of four out of seven can agree on all these audits yet disagree on a pair.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.50, p. 186, for selecting distinct elements from a finite roster.
Proved here: the exceptional density for one-hit audits and an explicit invisible pair switch.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem one_hit_triple_blind_density {I J : Type} [Fintype I] [Fintype J]
    (E F : J → I → Bool) (k : ℕ) :
    let b := fun x : Bool => if x then (1:ℤ) else 0
    let one := fun a c d : Bool => if b a+b c+b d=1 then (1:ℤ) else 0
    let pair := fun (G : J → I → Bool) i j => ∑ t,b (G t i)*b (G t j)
    ((∀ t,(∑ i,b (E t i))=k ∧ (∑ i,b (F t i))=k) → (∀ i,(∑ t,b (E t i))=∑ t,b (F t i)) →
      (∀ i j l, i≠j → i≠l → j≠l → (∑ t,one (E t i) (E t j) (E t l))=
        ∑ t,one (F t i) (F t j) (F t l)) → ∀ i j, i≠j →
        3*(k:ℤ)=2*Fintype.card I-2 ∨ pair E i j=pair F i j) ∧
      ∃ A B : (Fin 2 × Fin 3) → Fin 7 → Bool,
        (∀ t,(∑ i,b (A t i))=4 ∧ (∑ i,b (B t i))=4) ∧
        (∀ i,(∑ t,b (A t i))=∑ t,b (B t i)) ∧
        (∀ i j l, i<j → j<l → (∑ t,one (A t i) (A t j) (A t l))=
          ∑ t,one (B t i) (B t j) (B t l)) ∧
        (∑ t,b (A t 0)*b (A t 2))≠∑ t,b (B t 0)*b (B t 2) := by
  classical
  dsimp only; constructor
  · intro budget singles triples i j ne
    let R := (Fintype.card I:ℤ)-2*k-1; let C := 3*(k:ℤ)-2*Fintype.card I+2
    let S := fun (G : J → I → Bool) a => ∑ t,mark (G t a)
    let P := fun (G : J → I → Bool) => ∑ t,mark (G t i)*mark (G t j)
    let H := fun (G : J → I → Bool) l => ∑ t,single (G t i) (G t j) (G t l)
    have all (G : J → I → Bool) (size : ∀ t,(∑ i,mark (G t i))=k) :
        (∑ l, if l=i ∨ l=j then 0 else H G l) =
        (Fintype.card J:ℤ)*k+R*(S G i+S G j)+C*P G := by
      dsimp only [H]
      simp_rw [show ∀ l : I,(if l=i ∨ l=j then 0 else ∑ t,single (G t i) (G t j) (G t l))=
        ∑ t,if l=i ∨ l=j then 0 else single (G t i) (G t j) (G t l) by intro l; split_ifs <;> simp]
      rw [Finset.sum_comm]; simp_rw [collapse _ i j ne _ (size _)]
      simp [R,C,S,P,Finset.sum_add_distrib,← Finset.mul_sum]
    have eqn : (∑ l,if l=i ∨ l=j then 0 else H E l)=(∑ l,if l=i ∨ l=j then 0 else H F l) := by
      apply Finset.sum_congr rfl; intro l _; split_ifs with h; · rfl
      exact triples i j l ne (fun e => h (Or.inl e.symm)) (fun e => h (Or.inr e.symm))
    rw [all E (fun t => (budget t).1),all F (fun t => (budget t).2)] at eqn
    have s1 : S E i=S F i := singles i; have s2 : S E j=S F j := singles j
    rw [s1,s2] at eqn
    rcases mul_eq_zero.mp (show C*(P E-P F)=0 by linarith only [eqn]) with zero|zero
    · left; dsimp [C] at zero; linarith
    · exact Or.inr (sub_eq_zero.mp zero)
  · exact ⟨ticket false,ticket true,by decide +kernel⟩

end InformationTheory
