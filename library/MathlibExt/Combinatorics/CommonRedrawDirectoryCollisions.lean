/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Collision-only calibration under a common bucket redraw

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash tables and collisions, pp. 66–67. Vadhan uses collision counts for static
hashing. The unobserved common redraw law and recovery from collision probabilities are derived
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CommonRedrawDirectoryCollisions
open Finset
variable {I A : Type*} [Fintype A] [DecidableEq A]

/-- **Collision between two independently read directory keys.** Each key returns its
named bucket with keep probability $t$, otherwise it redraws from the common bucket law
$p$. Repeating the same key means two independent reads, not reusing its first draw.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash tables and collisions, pp. 66–67. Vadhan uses equality of bucket addresses
for static hashing. The independent common-redraw collision response is defined here. -/
noncomputable def collide (d : I → A) (p : A → ℝ) (t : ℝ) (i j : I) :=
  ∑ a,((if d i=a then t else 0)+(1-t)*p a)*((if d j=a then t else 0)+(1-t)*p a)

private theorem expand (d : I → A) (p : A → ℝ) (t : ℝ) i j :
    collide d p t i j=(if d i=d j then t^2 else 0)+t*(1-t)*(p (d i)+p (d j))+
      (1-t)^2*∑ a,(p a)^2 := by
  classical
  dsimp only [collide]; simp_rw [add_mul,mul_add]; simp only [sum_add_distrib]
  have sq : (∑ a,(1-t)*p a*((1-t)*p a))=(1-t)^2*∑ a,(p a)^2 := by
    rw [mul_sum]; apply sum_congr rfl; intro a _; ring
  rw [sq]; simp [ite_mul,mul_ite,eq_comm]; split <;> ring

/-- **Collision readings identify occupied buckets and the common redraw law.**
Suppose every bucket occurs and at least two distinct buckets occur. Two directories on
the same finite bucket alphabet have interior keep probabilities and normalized background
laws. Their full collision tables (including repeated keys) agree exactly when the keep
probabilities agree and a single bijection transports both the directory and its background.
No bucket names are observed in the collision experiment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash tables and collisions, pp. 66–67. Vadhan investigates collisions in hashing.
The calibration of the keep rate and of an unseen background law is proved here. -/
theorem identify (d g : I → A) (p q : A → ℝ) (s t : ℝ) (hs : 0 < s ∧ s < 1)
    (ht : 0 < t ∧ t < 1) (ds : Function.Surjective d) (gs : Function.Surjective g)
    (diff : ∃ i j, d i ≠ d j) (pn : ∑ a, p a = 1) (qn : ∑ a, q a = 1) :
    (∀ i j,collide d p s i j=collide g q t i j) ↔ s=t ∧
      ∃ e : A ≃ A,(∀ i,g i=e (d i)) ∧ ∀ a,q (e a)=p a := by
  classical
  constructor
  · intro obs
    have dist i j : (if d i=d j then 0 else 2*s^2)=(if g i=g j then 0 else 2*t^2) := by
      have a := obs i i; have b := obs j j; have c := obs i j
      simp only [expand,ite_true] at a b c; split_ifs at * <;> linarith only [a,b,c]
    have part i j : d i=d j ↔ g i=g j := by
      have e := dist i j; split_ifs at e <;> simp_all [ne_of_gt hs.1,ne_of_gt ht.1]
    obtain ⟨i,j,ne⟩ := diff; have tne := mt (part i j).mpr ne
    have r := dist i j; simp only [ne,tne,ite_false] at r; have st : s=t := by nlinarith [hs.1,ht.1]
    subst t; choose pick hp using ds
    let e : A ≃ A := Equiv.ofBijective (fun a ↦ g (pick a)) (by
      constructor
      · intro a b same; simpa [hp] using (part _ _).mpr same
      · intro a; obtain ⟨k,rfl⟩ := gs a; exact ⟨d k,(part _ _).mp (hp _)⟩)
    have tag k : g k=e (d k) := ((part _ _).mp (hp (d k))).symm
    have diag a := obs (pick a) (pick a)
    have shift a b : q (e a)-p a=q (e b)-p b := by
      have x := diag a; have y := diag b; simp only [expand,hp,ite_true] at x y
      change _=s^2+s*(1-s)*(q (e a)+q (e a))+_ at x
      change _=s^2+s*(1-s)*(q (e b)+q (e b))+_ at y
      apply mul_left_cancel₀ (show 2*s*(1-s)≠0 from
        (mul_pos (mul_pos (by norm_num) hs.1) (sub_pos.mpr hs.2)).ne')
      linear_combination y-x
    have eq a : q (e a)=p a := by
      have h := sum_congr (s₁ := univ) rfl (fun b _ ↦ shift b a)
      rw [sum_sub_distrib,e.sum_comp,qn,pn] at h
      have many : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
      simpa [many.ne',sub_eq_zero] using h.symm
    exact ⟨rfl,e,tag,eq⟩
  · rintro ⟨rfl,e,tag,bg⟩ i j; unfold collide
    conv_rhs => rw [← e.sum_comp]
    apply sum_congr rfl; intro a _; simp [tag,bg]

end MathlibExt.Combinatorics.CommonRedrawDirectoryCollisions
