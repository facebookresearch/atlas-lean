/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! # Statewise renamings for reversible clone transports -/

@[expose] public section
namespace CloneGauge

/-- **Path transport multiplies the successive edge labels in reading order.**
Take the group of permutations of the clone names for a lifted deterministic machine.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
labeled runs. Group-valued transport is local. Defined here. -/
def travel {Q A G : Type*} [Group G] (d : Q → A → Q) (v : Q → A → G) (q : Q) : List A → G
  | [] => 1 | a::w => v q a*travel d v (d q a) w

/-- **A compatible renaming intertwines every transport between its endpoint fibers.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic steps. The fiber equivalence is local. Defined here. -/
def Fits {Q A G : Type*} [Group G] (d : Q → A → Q) (v w : Q → A → G) (c : Q → G) :=
  ∀ q a,v q a*c (d q a)=c q*w q a

/-- **Root-normalized edge labels classify transports up to independent state-fiber renamings.**
Choose an access word from the root to each base state and the empty word at the
root. Comparing two transport tables then needs only one common intertwiner for all
normalized labels. Each root choice passing these edge tests extends to exactly one
renaming on the entire reachable machine.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
deterministic access words. The normalization and inverse are local. Proved here. -/
theorem identify {Q A G : Type*} [Group G] (d : Q → A → Q) (o : Q) (access : Q → List A)
    (root : access o = []) (hit : ∀ q, (access q).foldl d o = q) (v w : Q → A → G) :
    let V := fun q => travel d v o (access q)
    let W := fun q => travel d w o (access q)
    let norm := fun (p : Q → G) (t : Q → A → G) q a => p q*t q a*(p (d q a))⁻¹
    ∀ k : G,(∀ q a,norm V v q a*k=k*norm W w q a) ↔ ∃! c : Q → G,c o=k ∧ Fits d v w c := by
  intro V W norm k
  let extend := fun q => (V q)⁻¹*k*W q
  have forced (c : Q → G) (co : c o=k) (ok : Fits d v w c) : c=extend := by
    have path q s : travel d v q s*c (s.foldl d q)=c q*travel d w q s := by
      induction s generalizing q with
      | nil => simp [travel]
      | cons a s ih =>
        simp only [travel,List.foldl_cons]; rw [mul_assoc,ih,←mul_assoc,ok,mul_assoc]
    funext q; have e := path o (access q); rw [hit,co] at e
    change V q*c q=k*W q at e; dsimp [extend]; rw [mul_assoc,←e,inv_mul_cancel_left]
  constructor
  · intro good; refine ⟨extend,⟨by simp [extend,V,W,root,travel],?_⟩,fun c h => forced c h.1 h.2⟩
    intro q a; have e := congrArg (fun z => (V q)⁻¹*z*W (d q a)) (good q a)
    simpa [norm,extend,mul_assoc] using e
  · rintro ⟨c,⟨co,ok⟩,_⟩ q a; have eq := forced c co ok; rw [eq] at ok
    have e := congrArg (fun z => V q*z*(W (d q a))⁻¹) (ok q a)
    simpa [norm,extend,mul_assoc] using e

end CloneGauge
