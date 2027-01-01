/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Access-word defects and compatible phase clocks -/

@[expose] public section
namespace PhaseProbe
open Finset

/-- **Each transition compares the length of an extended access word with the next access length.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies access runs. The finite divisor test is local. Defined here. -/
def period {Q A : Type*} [Fintype Q] [Fintype A] (d : Q → A → Q) (w : Q → List A) :=
  (univ : Finset (Q × A)).gcd (fun p => ((w (d p.1 p.2)).length-(w p.1).length-1 : Int).natAbs)

/-- **The finite defect gcd classifies phase moduli independently of the chosen access words.**
Assume every state of a finite deterministic machine can reach its root and has a
specified access word from that root. A clock advancing once per letter exists
modulo a positive integer precisely when that integer divides every root-return
length. A normalized clock is unique modulo that integer, and gives the length
residue of every word reaching its state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
labeled transitions. This is the classical directed-graph period test. Proved here. -/
theorem spectrum {Q A : Type*} [Fintype Q] [Fintype A] (d : Q → A → Q) (o : Q) (w : Q → List A)
    (access : ∀ q, (w q).foldl d o = q) (back : ∀ q, ∃ v : List A, v.foldl d q = o) (m : Nat) :
    let clock := fun h : Q → Int => h o ≡ 0 [ZMOD (m:Int)] ∧
      ∀ q a,h q+1 ≡ h (d q a) [ZMOD (m:Int)]
    (m ∣ period d w ↔ ∀ v : List A,v.foldl d o=o → m ∣ v.length) ∧
      (m ∣ period d w ↔ ∃ h,clock h) ∧ ∀ h,clock h → ∀ v : List A,
        h (v.foldl d o) ≡ (v.length:Int) [ZMOD (m:Int)] := by
  intro clock
  have edges : m ∣ period d w ↔ ∀ q a,((w q).length:Int)+1 ≡ (w (d q a)).length [ZMOD (m:Int)] := by
    simp only [period,Finset.dvd_gcd_iff,mem_univ,true_implies,Prod.forall,
      ←Int.natCast_dvd,Int.modEq_iff_dvd,sub_add_eq_sub_sub]
  have walk (h : Q → Int) (step : ∀ q a,h q+1 ≡ h (d q a) [ZMOD (m:Int)]) q (v : List A) :
      h q+v.length ≡ h (v.foldl d q) [ZMOD (m:Int)] := by
    induction v generalizing q with
    | nil => simp
    | cons a v ih => have e := (step q a).add_right (v.length:Int)
                     simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.foldl_cons]
                     rw [show h q+((v.length:Int)+1)=h q+1+v.length by ring]
                     exact e.trans (ih (d q a))
  have exists' (h : m ∣ period d w) : ∃ p,clock p := by
    refine ⟨fun q => ((w q).length:Int)-(w o).length,by simp,?_⟩; intro q a
    convert ((edges.1 h q a).sub_right ((w o).length:Int)) using 1; ring
  have read' h (ok : clock h) (v : List A) : h (v.foldl d o) ≡ (v.length:Int) [ZMOD (m:Int)] := by
    have eq := (ok.1.add_right (v.length:Int)).symm.trans (walk h ok.2 o v); simpa using eq.symm
  have loops (p) (ok : clock p) (v : List A) (e : v.foldl d o=o) : m ∣ v.length := by
    have h := (read' p ok v).symm; rw [e] at h
    have z := Int.modEq_iff_dvd.mp (h.trans ok.1).symm
    simpa using (Int.natCast_dvd.mp (by simpa using z : (m:Int) ∣ (v.length:Int)))
  have suff (cycle : ∀ v : List A,v.foldl d o=o → m ∣ v.length) : m ∣ period d w := by
    apply edges.2; intro q a; obtain ⟨v,ret⟩ := back (d q a)
    have h := cycle ((w q++[a])++v) (by simp [List.foldl_append,access,ret])
    have t := cycle (w (d q a)++v) (by simp [List.foldl_append,access,ret])
    apply Int.modEq_iff_dvd.mpr
    have u : (m:Int) ∣ (((w q++[a])++v).length:Int) := by exact_mod_cast h
    have z : (m:Int) ∣ ((w (d q a)++v).length:Int) := by exact_mod_cast t
    convert dvd_sub z u using 1; simp; ring
  exact ⟨⟨fun h => by obtain ⟨p,ok⟩ := exists' h; exact loops p ok,suff⟩,
    ⟨exists',fun ⟨p,ok⟩ => suff (loops p ok)⟩,read'⟩

end PhaseProbe
