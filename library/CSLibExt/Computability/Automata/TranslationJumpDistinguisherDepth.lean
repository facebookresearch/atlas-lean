/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! # Jump depth for a machine with free state translations -/

@[expose] public section
namespace JumpIndex

/-- **A test may translate before every jump and translate once more before reading the output.**
Each list entry gives a state increment and the next jump label. Only jump entries
are charged to the depth; translations themselves have no depth cost.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic state updates. The translated experiment is local. Defined here. -/
def run {G J O : Type*} [AddCommGroup G] (color : G → O) (jump : J → G → G) :
    List (G × J) → G → G → O
  | [],last,x => color (x+last)
  | (s,j)::w,last,x => run color jump w last (jump j (x+s))

private def base {G O : Type*} [AddCommGroup G] (c : G → O) : AddSubgroup G where
  carrier := {h | ∀ x,c (x+h)=c x}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb x; rw [←add_assoc,hb,ha]
  neg_mem' := by intro a ha x; simpa [sub_eq_add_neg] using (ha (x-a)).symm

private def refineBy {G J : Type*} [AddCommGroup G] (j : J → G → G) (H : AddSubgroup G) :
    AddSubgroup G where
  carrier := {h | h ∈ H ∧ ∀ a x,j a (x+h)-j a x ∈ H}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,ma⟩ ⟨hb,mb⟩; refine ⟨H.add_mem ha hb,?_⟩; intro k x
    have v := H.add_mem (mb k (x+a)) (ma k x); rw [←add_assoc]; convert v using 1; abel
  neg_mem' := by
    rintro a ⟨ha,m⟩; refine ⟨H.neg_mem ha,?_⟩; intro k x
    have v := H.neg_mem (m k (x-a)); simpa [sub_eq_add_neg] using v

/-- **Logarithmically many charged jumps suffice to separate any distinguishable pair.**
The states form a finite additive commutative group. Outputs and jump maps are
arbitrary. Count increments preserving the output at every translated starting
state. If all translated tests through the base-two logarithm of that count agree,
then tests with arbitrarily many jumps agree. The bound is on charged jumps only.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic input transitions. The subgroup depth bound is local. Proved here. -/
theorem horizon {G J O : Type*} [AddCommGroup G] [Finite G] (color : G → O) (jump : J → G → G)
    (x y : G) :
    let m := Nat.card {h : G // ∀ z,color (z+h)=color z}
    (∀ w t,w.length≤Nat.log 2 m → run color jump w t x=run color jump w t y) ↔
      ∀ w t,run color jump w t x=run color jump w t y := by
  classical
  intro m; let H : Nat → AddSubgroup G := fun k => (refineBy jump)^[k] (base color)
  have succH k : H (k+1)=refineBy jump (H k) := Function.iterate_succ_apply' ..
  have sub k : H (k+1) ≤ H k := by rw [succH]; exact fun _ h => h.1
  have sem k (u v : G) : v-u ∈ H k ↔
      ∀ w t,w.length≤k → run color jump w t u=run color jump w t v := by
    induction k generalizing u v with
    | zero =>
      change (∀ z,color (z+(v-u))=color z) ↔ _; constructor
      · intro h w t z; obtain rfl : w=[] := List.length_eq_zero_iff.mp (by omega)
        change color (u+t)=color (v+t)
        exact (h (u+t)).symm.trans (congrArg color (show u+t+(v-u)=v+t by abel))
      · intro h z; have e := h [] (z-u) (by simp); dsimp [run] at e
        convert e.symm using 1 <;> congr 1 <;> abel
    | succ k ih =>
      rw [succH]; change (v-u ∈ H k ∧ ∀ a z,jump a (z+(v-u))-jump a z ∈ H k) ↔ _
      constructor
      · rintro ⟨old,more⟩ w t len; cases w with
        | nil => exact (ih ..).1 old [] t (by simp)
        | cons a w => have h := more a.2 (u+a.1)
                      rw [show u+a.1+(v-u)=v+a.1 by abel] at h
                      exact (ih ..).1 h w t (by simpa using len)
      · intro obs; refine ⟨(ih ..).2 (fun w t le => obs w t (by omega)),?_⟩
        intro a z; apply (ih ..).2; intro w t le
        have eq := obs ((z-u,a)::w) t (by simp; omega); dsimp [run] at eq
        rw [show u+(z-u)=z by abel,show v+(z-u)=z+(v-u) by abel] at eq; exact eq
  have drop k (ne : H k≠H (k+1)) : 2*Nat.card ↥(H (k+1))≤Nat.card ↥(H k) := by
    let A := H (k+1); let B := H k; have ab : A≤B := sub k
    have e := A.relIndex_mul_card B; rw [inf_eq_left.mpr ab] at e
    have one : A.relIndex B≠1 := fun h => ne (le_antisymm (AddSubgroup.relIndex_eq_one.mp h) ab)
    have pos : A.relIndex B≠0 := by
      intro zero; rw [zero,zero_mul] at e; have b : 0<Nat.card ↥B := Nat.card_pos; omega
    have low : 2≤A.relIndex B := by omega
    exact (Nat.mul_le_mul_right _ low).trans_eq e
  have found : ∃ k ≤ Nat.log 2 m,H k=H (k+1) := by
    by_contra! no
    have bound k (le : k≤Nat.log 2 m+1) : 2^k*Nat.card ↥(H k)≤m := by
      induction k with
      | zero => rw [pow_zero,Nat.one_mul]; exact le_rfl
      | succ k ih => have h := drop k (no k (by omega)); have v := Nat.mul_le_mul_left (2^k) h
                     rw [pow_succ,Nat.mul_assoc]; exact v.trans (ih (by omega))
    have h := bound _ le_rfl; have pos : 1≤Nat.card ↥(H (Nat.log 2 m+1)) := Nat.card_pos
    have b := Nat.mul_le_mul_left (2^(Nat.log 2 m+1)) pos
    have bad := Nat.lt_pow_succ_log_self (by decide : 1<2) m
    omega
  obtain ⟨k,small,eq⟩ := found
  have stable j : H (k+j)=H k := by induction j with
    | zero => rfl | succ j ih => rw [Nat.add_succ,succH,ih,←succH,←eq]
  constructor
  · intro obs w t; have mem := (sem k x y).2 (fun v s len => obs v s (by omega))
    apply (sem (k+w.length) x y).1 (stable w.length ▸ mem) w t (by omega)
  · intro all w t _; exact all w t

end JumpIndex
