/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Binary parse weights observed only at a designated root -/

@[expose] public section
namespace ParseGauge

/-- **A tree evaluates to a state and a product of terminal and fork weights.**
The terminal and binary state operations are fixed across the two systems. A fork's
local weight may depend on both child states.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, terminal and binary rules, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the terminal and binary rule shapes. Defined here. -/
def run {A Q : Type*} (atom : A → Q) (join : Q → Q → Q) (u : A → ℚ) (v : Q → Q → ℚ) :
    FreeMagma A → Q × ℚ
  | .of a => (atom a,u a)
  | .mul l r => let x := run atom join u v l; let y := run atom join u v r
                (join x.1 y.1,x.2*y.2*v x.1 y.1)

set_option quotPrecheck false in
/-- The tree obtained by putting `t` into the hole of the context `c`: a left fold over the
siblings from innermost to outermost. For the flag `true` the sibling goes to the right of the
tree built so far, for `false` to its left. -/
local notation:max "plug(" c ", " t ")" => List.foldl
  (fun (s : FreeMagma _) (e : Bool × FreeMagma _) =>
    if e.1 then FreeMagma.mul s e.2 else FreeMagma.mul e.2 s) t c

/-- **Completed-root observations identify all positive weights up to a unique state factor.**
Every state must occur at a tree root and have a context completing it to the chosen
root. For all trees ending there, the two systems give the same weight exactly when
the second terminal weights are rescaled by a state factor. At every fork the two
child factors cancel against the parent factor. The designated root has factor one.
A context records the fixed siblings encountered while moving from a hole to the root.
Each entry gives the side of the sibling, right for `true` and left for `false`, and its
complete subtree. Entries are listed from innermost to outermost.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, terminal and binary rules, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary productions. The identifiability statement is local. Proved here. -/
theorem identify {A Q : Type*} (atom : A → Q) (join : Q → Q → Q) (u U : A → ℚ)
    (v V : Q → Q → ℚ) (hu : ∀ a, 0 < u a) (hU : ∀ a, 0 < U a)
    (hv : ∀ x y, 0 < v x y) (hV : ∀ x y, 0 < V x y) (o : Q) :
    let F := run atom join u v; let G := run atom join U V
    ∀ rep : Q → FreeMagma A,(∀ q,(F (rep q)).1=q) →
      (∀ q,∃ c,(F plug(c, rep q)).1=o) →
      ((∀ t,(F t).1=o → (G t).2=(F t).2) ↔ ∃! p : Q → ℚ,
        (∀ q, 0 < p q) ∧ p o=1 ∧ (∀ a,U a=p (atom a)*u a) ∧
        ∀ q r,V q r*(p q*p r)=p (join q r)*v q r) := by
  intro F G rep state close
  have basics (t) : (G t).1=(F t).1 ∧ 0 < (F t).2 ∧ 0 < (G t).2 := by
    induction t with
    | ih1 a => exact ⟨rfl,hu a,hU a⟩
    | ih2 l r il ir => exact ⟨congrArg₂ join il.1 ir.1,mul_pos (mul_pos il.2.1 ir.2.1) (hv ..),
        mul_pos (mul_pos il.2.2 ir.2.2) (hV ..)⟩
  have factor (w : A → ℚ) (v' : Q → Q → ℚ) (hw : ∀ a, 0 < w a) (h : ∀ x y, 0 < v' x y)
      (c : List (Bool × FreeMagma A)) (q : Q) :
      let T := run atom join w v'
      ∃ dest k, 0 < k ∧ ∀ t,(T t).1=q → (T plug(c, t)).1=dest ∧ (T plug(c, t)).2=k*(T t).2 := by
    intro T
    have pos (t) : 0 < (T t).2 := by
      induction t with
      | ih1 a => exact hw a
      | ih2 l r il ir => exact mul_pos (mul_pos il ir) (h ..)
    induction c generalizing q with
    | nil => exact ⟨q,1,zero_lt_one,fun _ e => ⟨e,(one_mul _).symm⟩⟩
    | cons entry c ih =>
      obtain ⟨b,s⟩ := entry; cases b
      · obtain ⟨dest,k,hk,step⟩ := ih (join (T s).1 q)
        refine ⟨dest,k*((T s).2*v' (T s).1 q),mul_pos hk (mul_pos (pos s) (h ..)),?_⟩
        intro t e; have z := step (.mul s t) (congrArg (join (T s).1) e)
        refine ⟨z.1,?_⟩; change (T plug(c, .mul s t)).2=_; rw [z.2]
        change k*((T s).2*(T t).2*v' (T s).1 (T t).1)=_; rw [e]; ring
      · obtain ⟨dest,k,hk,step⟩ := ih (join q (T s).1)
        refine ⟨dest,k*((T s).2*v' q (T s).1),mul_pos hk (mul_pos (pos s) (h ..)),?_⟩
        intro t e; have z := step (.mul t s) (congrArg (join · (T s).1) e)
        refine ⟨z.1,?_⟩; change (T plug(c, .mul t s)).2=_; rw [z.2]
        change k*((T t).2*(T s).2*v' (T t).1 (T s).1)=_; rw [e]; ring
  let law (p : Q → ℚ) := (∀ q, 0 < p q) ∧ p o=1 ∧ (∀ a,U a=p (atom a)*u a) ∧
    ∀ q r,V q r*(p q*p r)=p (join q r)*v q r
  have scale (p) (ok : law p) (t) : (G t).2=p (F t).1*(F t).2 := by
    induction t with
    | ih1 a => exact ok.2.2.1 a
    | ih2 l r il ir =>
      change (G l).2*(G r).2*V (G l).1 (G r).1=_
      rw [il,ir,(basics l).1,(basics r).1]; change _=p (join _ _)*(_*_ * v _ _)
      linear_combination (F l).2*(F r).2*ok.2.2.2 (F l).1 (F r).1
  constructor
  · intro obs; let p (q : Q) := (G (rep q)).2/(F (rep q)).2
    have sc (t) : (G t).2=p (F t).1*(F t).2 := by
      let q := (F t).1; obtain ⟨c,hc⟩ := close q
      obtain ⟨dest,k,hk,mulF⟩ := factor u v hu hv c q
      obtain ⟨_,j,hj,mulG⟩ := factor U V hU hV c q
      have ft := mulF t rfl; have fr := mulF (rep q) (state q)
      have gt := mulG t (basics t).1; have gr := mulG (rep q) ((basics _).1.trans (state q))
      have one := obs _ (ft.1.trans (fr.1.symm.trans hc)); have two := obs _ hc
      rw [gt.2,ft.2] at one; rw [gr.2,fr.2] at two
      change (G t).2=((G (rep q)).2 / (F (rep q)).2)*(F t).2
      rw [div_mul_eq_mul_div]; apply (eq_div_iff (basics _).2.1.ne').2
      change j*(G t).2=k*(F t).2 at one
      change j*(G (rep q)).2=k*(F (rep q)).2 at two
      apply (mul_left_cancel₀ hj.ne'); linear_combination (F (rep q)).2*one-(F t).2*two
    have hp : law p := by
      refine ⟨fun q => div_pos (basics _).2.2 (basics _).2.1,?_,fun a => sc (.of a),?_⟩
      · dsimp [p]; rw [obs _ (state o),div_self (basics _).2.1.ne']
      · intro q r; have h := sc (.mul (rep q) (rep r));
        change (G (rep q)).2*(G (rep r)).2*V _ _=p (join _ _)*((F _).2*(F _).2*v _ _) at h
        rw [sc (rep q),sc (rep r),(basics _).1,(basics _).1,state q,state r] at h
        have pos := mul_pos (basics (rep q)).2.1 (basics (rep r)).2.1
        apply (mul_left_cancel₀ pos.ne'); linear_combination h
    refine ⟨p,hp,?_⟩; intro other ok; funext q; have z := scale other ok (rep q)
    dsimp [p]; apply (eq_div_iff (basics _).2.1.ne').2; simpa [state] using z.symm
  · rintro ⟨p,ok,_⟩ t e; rw [scale p ok,e,ok.2.1,one_mul]

end ParseGauge
