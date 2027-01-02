/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Set
open scoped Polynomial

/-- **Three rate assignments can hide in one interpolated completion-time law.**
Two independent exponential clocks with positive private rates start together. Report the first
finish plus a positive fraction of the gap to the second; the fraction is at most one when the
report interpolates between the two finishes. In effective rates $a,b$ (private rates divided by
that fraction) and total private rate $u$, the fraction is $u/(a+b)$. Away from cancellation every
parameter is identified up to exchanging the clocks. Four fixed positive discounts give the same
fit test as the entire transform. Against a two-stage exponential law the only canceled fits
average the two finishes or use identical private rates with either assignment of the observed
stages. All three possibilities can be physical.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies finite averaging over which independent
clock finishes first. The weighted completion-time ambiguity is proved here. -/
theorem interpolated_finish_pole_aliases :
    let M := fun a b : ℝ => (a+b)/2
    let K := fun u a b : ℝ => u*a*b/M a b
    let F := fun u a b t : ℝ => K u a b*(t+M a b)/((t+u)*(t+a)*(t+b))
    let same := fun a b A B : ℝ => (a=A ∧ b=B) ∨ (a=B ∧ b=A)
    (∀ u a b U A B : ℝ,0<u → 0<a → 0<b → 0<U → 0<A → 0<B →
      ((∀ j : Fin 4,F u a b (j.val+1)=F U A B (j.val+1)) ↔ ∀ t>0,F u a b t=F U A B t)) ∧
    (∀ u a b U A B : ℝ,0<u → 0<a → 0<b → 0<U → 0<A → 0<B → a≠b → u≠M a b →
      ((∀ t>0,F u a b t=F U A B t) ↔ u=U ∧ same a b A B)) ∧
      ∀ u a b A B : ℝ,0<u → 0<a → 0<b → 0<A → 0<B →
        ((∀ t>0,F u a b t=A*B/((t+A)*(t+B))) ↔
          (u=M a b ∧ same a b A B) ∨ (a=b ∧ same u a A B)) := by
  intro M K F same
  have pair a b A B (sum : a+b=A+B) (prod : a*b=A*B) : same a b A B := by
    have z : (a-A)*(a-B)=0 := by linear_combination a*sum-prod
    rcases mul_eq_zero.mp z with h|h <;> dsimp only [same]
    · exact Or.inl ⟨sub_eq_zero.mp h,by linarith only [sum,h]⟩
    · exact Or.inr ⟨sub_eq_zero.mp h,by linarith only [sum,h]⟩
  have crossed u a b U A B (pu : 0<u) (pa : 0<a) (pb : 0<b) (pU : 0<U) (pA : 0<A)
      (pB : 0<B) (fit : ∀ t>0,F u a b t=F U A B t) (z : ℝ) :
      K u a b*(z+M a b)*(z+U)*(z+A)*(z+B)=K U A B*(z+M A B)*(z+u)*(z+a)*(z+b) := by
    let P := fun k m v x y : ℝ => C k*(X+C m)*(X+C v)*(X+C x)*(X+C y)
    have val k m v x y t : (P k m v x y).eval t=k*(t+m)*(t+v)*(t+x)*(t+y) := by simp [P]
    have eq := eq_of_infinite_eval_eq (P (K u a b) (M a b) U A B) (P (K U A B) (M A B) u a b)
      (Set.Ioi_infinite (0:ℝ) |>.mono (fun t ht => by
        change (P _ _ _ _ _).eval t=(P _ _ _ _ _).eval t
        rw [val,val]; change 0<t at ht
        have e := (div_eq_div_iff (by positivity) (by positivity)).mp (fit t ht)
        linear_combination e))
    simpa only [val] using congrArg (fun f : ℝ[X] => f.eval z) eq
  have recover u a b U A B (pu : 0<u) (pa : 0<a) (pb : 0<b) (pU : 0<U) (pA : 0<A)
      (pB : 0<B) (ab : a≠b) (un : u≠M a b) (fit : ∀ t>0,F u a b t=F U A B t) :
      u=U ∧ same a b A B := by
    have pm : 0<M a b := by dsimp only [M]; positivity
    have pM : 0<M A B := by dsimp only [M]; positivity
    have pk : 0<K u a b := by dsimp only [K]; positivity
    have pK : 0<K U A B := by dsimp only [K]; positivity
    have atMid := crossed _ _ _ _ _ _ pu pa pb pU pA pB fit (-M a b)
    have left : -M a b+a≠0 := by dsimp [M]; intro h; apply ab; linarith only [h]
    have right : -M a b+b≠0 := by dsimp [M]; intro h; apply ab; linarith only [h]
    have mid : M A B=M a b := by
      rw [neg_add_cancel,mul_zero,zero_mul,zero_mul,zero_mul] at atMid
      rcases mul_eq_zero.mp atMid.symm with h|h
      · have z := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right left)).resolve_right
          (show -M a b+u≠0 by intro v; apply un; linarith only [v])
        have e := (mul_eq_zero.mp z).resolve_left pK.ne'; linarith only [e]
      · exact (right h).elim
    have eq t (pt : 0<t) : K u a b*((t+U)*(t+A)*(t+B))=K U A B*((t+u)*(t+a)*(t+b)) := by
      apply mul_left_cancel₀ (add_pos pt pm).ne'
      have h := crossed _ _ _ _ _ _ pu pa pb pU pA pB fit t
      rw [mid] at h; linear_combination h
    have g : K u a b=K U A B := by
      linear_combination (eq 4 (by norm_num)-3*eq 3 (by norm_num)
        +3*eq 2 (by norm_num)-eq 1 (by norm_num))/6
    have e t (pt : 0<t) : (t+U)*(t+A)*(t+B)=(t+u)*(t+a)*(t+b) := by
      have h := eq t pt; rw [←g] at h; exact mul_left_cancel₀ pk.ne' h
    have sums : U+A+B=u+a+b := by
      linear_combination (e 3 (by norm_num)-2*e 2 (by norm_num)+e 1 (by norm_num))/2
    have sum : a+b=A+B := by dsimp only [M] at mid; linarith only [mid]
    have first : u=U := by linarith only [sums,sum]
    subst U
    have prod : a*b=A*B := by
      have v := mul_left_cancel₀ (add_pos zero_lt_one pu).ne' (show
        (1+u)*((1+A)*(1+B))=(1+u)*((1+a)*(1+b)) by
          linear_combination e 1 (by norm_num))
      nlinarith only [v,sum]
    exact ⟨rfl,pair _ _ _ _ sum prod⟩
  have stage a b t (pa : 0<a) (pb : 0<b) (pt : 0<t) : F (M a b) a b t=a*b/((t+a)*(t+b)) := by
    dsimp only [F,K,M]; field_simp
  have equal u a t (pu : 0<u) (pa : 0<a) (pt : 0<t) : F u a a t=u*a/((t+u)*(t+a)) := by
    dsimp only [F,K,M]; field_simp; ring
  have factor a b A B (pa : 0<a) (pb : 0<b) (pA : 0<A) (pB : 0<B)
      (h : ∀ t>0,a*b/((t+a)*(t+b))=A*B/((t+A)*(t+B))) : same a b A B := by
    have cross t (pt : 0<t) := (div_eq_div_iff (by positivity) (by positivity)).mp (h t pt)
    have eq : a*b=A*B := by linear_combination (cross 2 (by norm_num)-2*cross 1 (by norm_num))/2
    have v := cross 1 (by norm_num); rw [←eq] at v; have e := mul_left_cancel₀ (mul_pos pa pb).ne' v
    apply pair _ _ _ _ _ eq; nlinarith only [e,eq]
  refine ⟨?_,?_⟩
  · intro u a b U A B pu pa pb pU pA pB; constructor
    · intro four
      let P := fun k m v x y : ℝ => C k*(X+C m)*(X+C v)*(X+C x)*(X+C y)
      let L := P (K u a b) (M a b) U A B; let R := P (K U A B) (M A B) u a b
      have ev k m v x y t : (P k m v x y).eval t=k*(t+m)*(t+v)*(t+x)*(t+y) := by simp [P]
      have zero : L-R=0 := by
        apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (L-R)
          (f := fun i : Fin 5 => (i.val:ℝ)) (fun i j eq => Fin.ext (Nat.cast_injective (R := ℝ) eq))
        · intro i; rw [eval_sub]; apply sub_eq_zero.mpr; dsimp only [L,R]; rw [ev,ev]
          induction i using Fin.cases with
          | zero =>
            simp only [Fin.val_zero,Nat.cast_zero,zero_add]; dsimp only [K,M]; field_simp
          | succ j =>
            have pos : 0<(j.val:ℝ)+1 := by positivity
            have e := (div_eq_div_iff (by positivity) (by positivity)).mp (four j)
            simp only [Fin.val_succ,Nat.cast_succ]; linear_combination e
        · dsimp only [L,R,P]; rw [Fintype.card_fin]; compute_degree; decide
      intro t pt; have eq := congrArg (eval t) (sub_eq_zero.mp zero)
      dsimp only [L,R] at eq; simp only [ev] at eq
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr; linear_combination eq
    · exact fun all j => all _ (by positivity)
  constructor
  · intro u a b U A B pu pa pb pU pA pB ab un; constructor
    · exact recover _ _ _ _ _ _ pu pa pb pU pA pB ab un
    · rintro ⟨rfl,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ t _
      · rfl
      · dsimp [F,K,M]; ring
  · intro u a b A B pu pa pb pA pB; constructor
    · intro fit; by_cases mid : u=M a b
      · subst u;
        exact Or.inl ⟨rfl,factor _ _ _ _ pa pb pA pB
          (fun t pt => (stage a b t pa pb pt).symm.trans (fit _ pt))⟩
      · by_cases ab : a=b
        · subst b
          exact Or.inr ⟨rfl,factor _ _ _ _ pu pa pA pB
            (fun t pt => (equal u a t pu pa pt).symm.trans (fit _ pt))⟩
        · have m : 0<M A B := by dsimp only [M]; positivity
          obtain ⟨first,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := recover _ _ _ _ _ _ pu pa pb m pA pB ab mid
            (fun t pt => (fit _ pt).trans (stage A B t pA pB pt).symm)
          all_goals exfalso; apply mid; dsimp only [M] at first ⊢; linarith only [first]
    · rintro (⟨rfl,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩|⟨rfl,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩) t pt
      · exact stage _ _ _ pa pb pt
      · rw [stage _ _ _ pa pb pt]; ring
      · exact equal _ _ _ pu pa pt
      · rw [equal _ _ _ pu pa pt]; ring

end MathlibExt.Probability
