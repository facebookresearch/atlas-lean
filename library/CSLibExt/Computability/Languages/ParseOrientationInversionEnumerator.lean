/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Data.List.AdjacentInversion
public import Mathlib.Algebra.Free
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Inversions of leaf words under binary parse orientations

The inversions of a word are counted by `List.inversionCount`, the number of pairs of positions
whose earlier letter is strictly larger. Equal labels do not form inversions.
-/

@[expose] public section
namespace LeafFlip
open FreeMagma Finset

/-- **One orientation mask carries a bit at each fork, even if its children are identical.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
full binary parse shapes. This mask type is local. Defined here. -/
def Mask {A : Type*} : FreeMagma A → Type
  | .of _ => Unit | .mul l r => Bool × Mask l × Mask r

/-- **Recursive enumeration takes both fork choices and every positional pair of child masks.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary children. The mask enumeration is local. Defined here. -/
abbrev maskFin {A : Type*} : (t : FreeMagma A) → Fintype (Mask t)
  | .of _ => inferInstanceAs (Fintype Unit)
  | .mul l r => let _ := maskFin l; let _ := maskFin r
                 inferInstanceAs (Fintype (Bool × Mask l × Mask r))

/-- **The oriented leaf word concatenates the two child yields in the order set by the fork bit.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered binary children and terminal yields. Defined here. -/
def word {A : Type*} : (t : FreeMagma A) → Mask t → List A
  | .of a,_ => [a]
  | .mul l r,(b,u,v) => if b then word r v++word l u else word l u++word r v

/-- **The unflipped word reads leaves in their original order.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
ordered yields. Defined here. -/
def plain {A : Type*} : FreeMagma A → List A
  | .of a => [a] | .mul l r => plain l++plain r

/-- **Crossing pairs contribute an inversion when the earlier block has the larger letter.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered leaves. This cross-block statistic is local. Defined here. -/
def cross {A : Type*} [LinearOrder A] (l r : List A) := (l.map (fun a => r.countP (· < a))).sum

/-- **The minimum score adds the cheaper cross-pair cost at each fork.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary children. The recursion is local. Defined here. -/
def low {A : Type*} [LinearOrder A] : FreeMagma A → Nat
  | .of _ => 0 | .mul l r => low l+low r+min (cross (plain l) (plain r)) (cross (plain r) (plain l))

/-- **The partition sum counts each positional orientation with a power of the score marker.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse shapes. The weighted census is local. Defined here. -/
def gen {A : Type*} [LinearOrder A] (z : Nat) (t : FreeMagma A) :=
  (@univ _ (maskFin t)).sum (fun m => z^(word t m).inversionCount)

/-- **The tie count counts positional masks attaining the proposed minimum.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
terminal yields. The mask census is local. Defined here. -/
def wins {A : Type*} [LinearOrder A] (t : FreeMagma A) :=
  (@univ _ (maskFin t)).sum (fun m => if (word t m).inversionCount=low t then (1 : Nat) else 0)

/-- **Independent fork factors enumerate inversions and determine the optimal-mask count.**
Internal flips preserve child multisets and cannot alter the two cross-pair costs.
The generating function acquires a sum of two monomials. Each tied fork doubles the
number of optimal masks; each untied fork forces its unique cheaper orientation.
An inversion is a pair of positions whose earlier letter is strictly larger, so equal
labels do not form inversions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered binary trees. The inversion factorization is local. Proved here. -/
theorem enumerate {A : Type*} [LinearOrder A] (t : FreeMagma A) (z : Nat) :
    IsLeast {v | ∃ m : Mask t,(word t m).inversionCount=v} (low t) ∧
    match t with
    | .of _ => gen z t=1 ∧ wins t=1
    | .mul l r => let x := cross (plain l) (plain r); let y := cross (plain r) (plain l)
                  gen z t=gen z l*gen z r*(z^x+z^y) ∧
                    wins t=wins l*wins r*(if x=y then 2 else 1) := by
  classical
  have perm (s : FreeMagma A) (m : Mask s) : (word s m).Perm (plain s) := by
    induction s with
    | ih1 a => rfl
    | ih2 l r il ir => obtain ⟨b,u,v⟩ := m; cases b
                       · exact (il u).append (ir v)
                       · exact ((ir v).append (il u)).trans List.perm_append_comm
  have cat (l r : List A) : (l++r).inversionCount=l.inversionCount+r.inversionCount+cross l r := by
    induction l with
    | nil => simp [List.inversionCount,cross]
    | cons a s ih => simp [List.inversionCount,cross,List.countP_append,ih]; omega
  have invariant {a b c d : List A} (l : a.Perm b) (r : c.Perm d) : cross a c=cross b d := by
    rw [cross,cross]; simp_rw [r.countP_eq]; exact (l.map _).sum_eq
  have fork (l r : FreeMagma A) (b : Bool) (u : Mask l) (v : Mask r) :
      (word (.mul l r) (b,u,v)).inversionCount=(word l u).inversionCount+(word r v).inversionCount+
      (if b then cross (plain r) (plain l) else cross (plain l) (plain r)) := by
    cases b with
    | false => simp only [word,Bool.false_eq_true,ite_false,cat,invariant (perm l u) (perm r v)]
    | true => simp only [word,ite_true,cat,invariant (perm r v) (perm l u)]; omega
  have opt (s : FreeMagma A) : IsLeast {v | ∃ m : Mask s,(word s m).inversionCount=v} (low s) := by
    induction s with
    | ih1 a => refine ⟨⟨(),rfl⟩,?_⟩; rintro v ⟨m,e⟩; subst v; exact Nat.zero_le _
    | ih2 l r il ir =>
      obtain ⟨u,hu⟩ := il.1; obtain ⟨v,hv⟩ := ir.1
      let x := cross (plain l) (plain r); let y := cross (plain r) (plain l)
      change IsLeast _ (low l+low r+min x y); constructor
      · refine ⟨(decide (y < x),u,v),?_⟩
        have e := fork l r (decide (y < x)) u v
        change (word (l.mul r) (decide (y < x),u,v)).inversionCount=_
        apply e.trans; rw [hu,hv]
        change low l+low r+(if decide (y < x) then y else x)=low l+low r+min x y
        by_cases lt : y < x <;> simp [lt] <;> omega
      · rintro _ ⟨⟨b,u,v⟩,rfl⟩
        have a : low l ≤ (word l u).inversionCount := il.2 ⟨u,rfl⟩
        have c : low r ≤ (word r v).inversionCount := ir.2 ⟨v,rfl⟩
        apply le_of_le_of_eq _ (fork l r b u v).symm
        dsimp only [x,y]; cases b <;> simp <;> omega
  refine ⟨opt t,?_⟩
  cases t with
    | of a => change (∑ _ : Unit,z^([a].inversionCount))=1 ∧
                (∑ _ : Unit,if [a].inversionCount=0 then (1:Nat) else 0)=1
              simp [List.inversionCount]
    | mul l r =>
      let _ := maskFin l; let _ := maskFin r
      let x := cross (plain l) (plain r); let y := cross (plain r) (plain l)
      have liftSum (f : Mask (.mul l r) → Nat) :
          (@univ _ (maskFin (.mul l r))).sum f=∑ b : Bool,∑ u : Mask l,∑ v : Mask r,f (b,u,v) := by
        change (∑ w : Bool × (Mask l × Mask r),f w)=_
        rw [Fintype.sum_prod_type (fun w : Bool × (Mask l × Mask r) => f w)]
        exact sum_congr rfl (fun b _ => Fintype.sum_prod_type (fun uv => f (b,uv)))
      have sep (a : Mask l → Nat) (b : Mask r → Nat) (c : Nat) :
          (∑ u,∑ v,a u*b v*c)=(∑ u,a u)*(∑ v,b v)*c := by simp_rw [←sum_mul,←mul_sum,←sum_mul]
      constructor
      · change (@univ _ (maskFin (.mul l r))).sum _=_
        rw [liftSum,Fintype.sum_bool]
        simp_rw [fork,pow_add]
        rw [sep,sep]; change gen z l*gen z r*z^y+gen z l*gen z r*z^x=_; ring
      · have cn (s : FreeMagma A) :
            wins s=(@univ _ (maskFin s)).sum
              (fun m => if (word s m).inversionCount=low s then 1 else 0) := by
          rfl
        let bit (s : FreeMagma A) := fun m : Mask s =>
          if (word s m).inversionCount=low s then 1 else 0
        have local' (b : Bool) (u : Mask l) (v : Mask r) : bit (.mul l r) (b,u,v)=
            bit l u*bit r v*(if (if b then y else x)=min x y then 1 else 0) := by
          dsimp only [bit]; rw [fork]; change (if _=low l+low r+min x y then 1 else 0)=_
          have il := (opt l).2 ⟨u,rfl⟩; have ir := (opt r).2 ⟨v,rfl⟩
          change (if (word l u).inversionCount+(word r v).inversionCount+
            (if b then y else x)=_ then 1 else 0)=_
          split_ifs <;> omega
        rw [cn,liftSum,Fintype.sum_bool]; change (∑ u,∑ v,bit (.mul l r) (true,u,v))+
          (∑ u,∑ v,bit (.mul l r) (false,u,v))=_; simp_rw [local']; rw [sep,sep,cn l,cn r]
        let L := ∑ u,bit l u; let R := ∑ v,bit r v
        change L*R*(if y=min x y then 1 else 0)+L*R*(if x=min x y then 1 else 0)=
          L*R*(if x=y then 2 else 1)
        rcases lt_trichotomy x y with lt|eq|gt
        · simp [min_eq_left lt.le,lt.ne,Ne.symm lt.ne]
        · simp [eq]; omega
        · simp [min_eq_right gt.le,Ne.symm gt.ne]

end LeafFlip
