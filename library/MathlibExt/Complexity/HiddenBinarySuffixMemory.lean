/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Finite memory of a binary hidden Markov model.**
The hidden state is one with probability $p$ at the start and then follows a time-homogeneous
Markov chain. Let $s,t$ be the probabilities that the next hidden state is one from states zero
and one, and $a,b$ their probabilities of emitting one. Each state emits a symbol before the chain
moves, and the emissions are independent given the hidden trajectory. All five probabilities are
strictly between zero and one. Write $P(h)$ for a prefix probability and $f(h)$ for the next-one
forecast. After prefixes $1h$ and $0h$, their forecast difference times $P(1h)P(0h)$ is
$p(1-p)(b-a)^2(t-s)^{|h|+1}$ times the product of the two emission probabilities for each symbol
of $h$. Thus if both pairs of parameters differ, no finite observation suffix determines every
next forecast. Equal emissions or equal transition rows instead make every forecast after a
nonempty prefix identical.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes a positive finite product law. The
two-state filtering identity and obstruction to finite observation memory are proved here. -/
theorem hidden_binary_suffix_memory (s t a b p : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let emit := fun (u : ℝ) (x : Bool) => if x then u else 1-u
    let step := fun (z : ℝ × ℝ) x =>
      (z.1*emit a x*(1-s)+z.2*emit b x*(1-t),z.1*emit a x*s+z.2*emit b x*t)
    let state := fun h : List Bool => h.foldl step (1-p,p)
    let P := fun h => (state h).1+(state h).2
    let f := fun h => P (h++[true])/P h
    (∀ h,0<P h) ∧ (∀ h,(f (true::h)-f (false::h))*P (true::h)*P (false::h)=
        p*(1-p)*(b-a)^2*(t-s)^(h.length+1)*(h.map fun x => emit a x*emit b x).prod) ∧
      ((∃ k : ℕ,∀ (h : List Bool),h.length=k → ∀ u v : List Bool,f (u++h)=f (v++h)) ↔
        a=b ∨ s=t) := by
  intro emit step state P f
  have ep u (h : u ∈ Set.Ioo (0 : ℝ) 1) x : 0<emit u x := by
    cases x
    · exact sub_pos.mpr h.2
    · exact h.1
  have positive (z : ℝ × ℝ) (l : 0<z.1) (r : 0<z.2) (h : List Bool) :
      0<(h.foldl step z).1 ∧ 0<(h.foldl step z).2 := by
    induction h generalizing z with
    | nil => exact ⟨l,r⟩
    | cons x h ih =>
      apply ih
      · exact add_pos (mul_pos (mul_pos l (ep a ha x)) (sub_pos.mpr hs.2)) (mul_pos (mul_pos r (ep
        b hb x)) (sub_pos.mpr ht.2))
      exact add_pos (mul_pos (mul_pos l (ep a ha x)) hs.1) (mul_pos (mul_pos r (ep b hb x)) ht.1)
  have prob h : 0<P h := by
    obtain ⟨l,r⟩ := positive (1-p,p) (sub_pos.mpr hp.2) hp.1 h; exact add_pos l r
  have next h : P (h++[true])=(state h).1*a+(state h).2*b := by
    simp [P,state,List.foldl_append,step,emit]; ring
  let cross := fun (u v : ℝ × ℝ) => u.2*v.1-u.1*v.2
  have det u v x : cross (step u x) (step v x)=cross u v*((t-s)*(emit a x*emit b x)) := by
    dsimp only [step,cross]; ring
  have walk (u v : ℝ × ℝ) (h : List Bool) : cross (h.foldl step u) (h.foldl step v)=
      cross u v*(t-s)^h.length*(h.map fun x => emit a x*emit b x).prod := by
    induction h generalizing u v with
    | nil => simp
    | cons x h ih => simp only [List.foldl_cons,ih,det,List.length_cons,List.map_cons,
      List.prod_cons,pow_succ]; ring
  have formula h : (f (true::h)-f (false::h))*P (true::h)*P (false::h)=
      p*(1-p)*(b-a)^2*(t-s)^(h.length+1)*(h.map fun x => emit a x*emit b x).prod := by
    let u := state (true::h); let v := state (false::h)
    have check : (f (true::h)-f (false::h))*P (true::h)*P (false::h)=(b-a)*cross u v := by
      dsimp only [f]; rw [next,next]; field_simp [(prob _).ne']; dsimp only [P,u,v,cross]; ring
    rw [check]; change (b-a)*cross (h.foldl step _) (h.foldl step _)=_; rw [walk,pow_succ]
    dsimp only [cross,step,emit]; simp only [Bool.false_eq_true,ite_false,ite_true]; ring
  refine ⟨prob,formula,?_⟩; constructor
  · rintro ⟨k,H⟩; by_contra! bad; let h := List.replicate k true
    have eq := H h (by simp [h]) [true] [false]; change f (true::h)=f (false::h) at eq
    have e := formula h; rw [eq,sub_self,zero_mul,zero_mul] at e
    have poslist (l : List Bool) : 0<(l.map fun x => emit a x*emit b x).prod := by
      induction l with
      | nil => simp
      | cons x l ih => exact mul_pos (mul_pos (ep a ha x) (ep b hb x)) ih
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp.1.ne' (sub_pos.mpr hp.2).ne')
      (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm bad.1)))) (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm
      bad.2)))) (poslist h).ne') e.symm
  · rintro (eq|eq)
    · have constant h : f h=a := by
        dsimp only [f]; rw [next]; apply (div_eq_iff (prob h).ne').mpr; dsimp only [P]; rw [←eq]
        ring
      exact ⟨0,fun h _ u v => (constant _).trans (constant _).symm⟩
    · have constant h x : f (h++[x])=(1-s)*a+s*b := by
        dsimp only [f]; rw [next]; apply (div_eq_iff (prob _).ne').mpr; dsimp only [state,P]
        rw [List.foldl_append]; simp only [List.foldl_cons,List.foldl_nil,step]; rw [←eq]; ring
      refine ⟨1,?_⟩; intro h size u v; obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp size
      exact (constant u x).trans (constant v x).symm

end MathlibExt.Probability
