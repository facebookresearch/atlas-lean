/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi

namespace InformationTheory

open Finset Set MulAction

/-- **Uniform input minimizes invariant convex functionals on a transitive alphabet.**
A finite group acts transitively on a finite nonempty alphabet. Averaging all translates of
any probability vector gives the uniform law, coordinate by coordinate. In particular, acting
on a fixed symbol with a uniformly chosen group element has uniform output. Every real-valued
convex functional of probability vectors that is unchanged by these translations therefore
has a minimum at the uniform vector.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.23(a,b), p. 551, states the uniform orbit law and the
minimality of the uniform law for a transitive action with an invariant group distribution;
with the averaged distribution of (19.13), p. 382 (not read; unverified), the law of $gX$ for an
independent $X \sim P_X$, part (a) gives the averaging identity. Here the group and the alphabet
are finite and the group element is uniform.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem transitive_uniform_minimum {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [Nonempty X] [DecidableEq X] [MulAction G X] [IsPretransitive G X] :
    let laws := {p : X → ℝ | (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1}
    let u := fun _ : X => 1 / (Fintype.card X : ℝ)
    (∀ p ∈ laws, ∀ x, (∑ g : G, p (g • x)) / Fintype.card G = u x) ∧
      (∀ x y : X, (∑ g : G, if g • x = y then (1 : ℝ) else 0) / Fintype.card G = u y) ∧
      ∀ F : (X → ℝ) → ℝ, ConvexOn ℝ laws F →
        (∀ g : G, ∀ p ∈ laws, F (fun x => p (g • x)) = F p) → IsLeast (F '' laws) (F u) := by
  classical
  intro laws u
  have gp : (0:ℝ)<Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have xp : (0:ℝ)<Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have perm (p : X → ℝ) (g : G) : (∑ x,p (g • x))=∑ x,p x := Equiv.sum_comp (MulAction.toPerm g) p
  have avg (p : X → ℝ) (h : p ∈ laws) (x : X) : (∑ g : G,p (g • x))/Fintype.card G=u x := by
    have eq (y : X) : (∑ g : G,p (g • y))=∑ g : G,p (g • x) := by
      obtain ⟨t,rfl⟩ := exists_smul_eq G x y
      simp_rw [← mul_smul]; exact Equiv.sum_comp (Equiv.mulRight t) (fun g => p (g • x))
    have H : (∑ y : X,∑ g : G,p (g • y)) = Fintype.card G := by
      rw [sum_comm]; simp_rw [perm,h.2]; simp
    simp_rw [eq] at H; simp only [sum_const,card_univ,nsmul_eq_mul] at H
    dsimp [u]; field_simp [gp.ne',xp.ne']; linarith
  have valid : u ∈ laws := ⟨fun _ => (one_div_pos.mpr xp).le,by simp [u,xp.ne']⟩
  refine ⟨avg,?_,?_⟩
  · intro x y; exact avg (fun t => if t=y then 1 else 0)
      ⟨fun t => by dsimp; split <;> norm_num,by simp⟩ x
  · intro F cv inv; refine ⟨⟨u,valid,rfl⟩,?_⟩; rintro _ ⟨p,hp,rfl⟩
    let a : ℝ := 1/Fintype.card G
    let v := fun (g : G) x => p (g • x)
    have vn g : v g ∈ laws := ⟨fun _ => hp.1 _,(perm p g).trans hp.2⟩
    have na : (∑ _ : G,a)=1 := by simp [a,gp.ne']
    have e : (∑ g : G,a • v g)=u := by
      funext x; rw [Finset.sum_apply]; simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]
      dsimp only [a,v]
      simpa only [div_eq_inv_mul,one_mul,mul_one] using avg p hp x
    have H := cv.map_sum_le (t := univ) (w := fun _ : G => a) (p := v)
      (fun _ _ => (one_div_pos.mpr gp).le) na (fun g _ => vn g)
    rw [e] at H; have val g : F (v g)=F p := inv g p hp
    simpa only [val,smul_eq_mul,← sum_mul,na,one_mul] using H

end InformationTheory
