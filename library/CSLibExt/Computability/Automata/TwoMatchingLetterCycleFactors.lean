/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.AgreementTriplePanelsForHiddenPairings
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Two matching letters below a cyclic tick -/

@[expose] public section
namespace MatchingTick

/-- **A matching letter is an involution that moves every state.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic transitions. The matching restriction is local. Defined here. -/
abbrev matching {Q : Type*} (f : Q → Q) := PairingPanels.pairing f

/-- **Matching factorizations pair different cycles and reflect both with the same phase.**
The product of the two letters advances every named cycle by one address. Neither
letter may fix a state. Reported first-letter moves prescribe a cycle partner and
a phase sum. A factorization exists if and only if the partners extend to a pairing
and within each pair all reported phase sums agree, including across directions.
An unreported pair has an arbitrary common phase. This holds for even and odd
circumferences, including a one-address cycle.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic state changes. The matching-letter reconstruction is local. Proved
here. -/
theorem factors {I K : Type*} (n : Nat) [NeZero n] (src dst : K → I × ZMod n) :
    let tick := fun x : I × ZMod n => (x.1,x.2+1)
    let pair := fun (s : I → I) => Function.Involutive s ∧ ∀ i,s i≠i
    let refl := fun (s : I → I) (a : I → ZMod n) (x : I × ZMod n) => (s x.1,a x.1-x.2)
    let fits := fun (f g : I × ZMod n → I × ZMod n) => matching f ∧ matching g ∧
      (∀ x,g (f x)=tick x) ∧ ∀ k,f (src k)=dst k
    (∀ f g,fits f g ↔ ∃ s a,pair s ∧ (∀ i,a (s i)=a i) ∧ f=refl s a ∧
      g=tick ∘ f ∧ ∀ k,f (src k)=dst k) ∧
      ((∃ f g,fits f g) ↔ ∃ s,pair s ∧ (∀ k,s (src k).1=(dst k).1) ∧
        ∀ k l,(src k).1=(src l).1 ∨ s (src k).1=(src l).1 →
          (dst k).2+(src k).2=(dst l).2+(src l).2) := by
  classical
  intro tick pair refl fits
  have halves (z : ZMod n) : ∃ t : ZMod n,z=t+t ∨ z+1=t+t := by
    let k := z.val; have cast : (k : ZMod n)=z := ZMod.natCast_zmod_val z
    by_cases even : k%2=0
    · refine ⟨(k/2 : Nat),Or.inl ?_⟩; rw [←cast,←Nat.cast_add]; congr 1; omega
    · refine ⟨((k+1)/2 : Nat),Or.inr ?_⟩; rw [←cast,←Nat.cast_add_one,←Nat.cast_add]; congr 1; omega
  have normal f g : fits f g ↔ ∃ s a,pair s ∧ (∀ i,a (s i)=a i) ∧ f=refl s a ∧
      g=tick ∘ f ∧ ∀ k,f (src k)=dst k := by
    constructor
    · rintro ⟨⟨ff,free⟩,⟨gg,move⟩,prod,reads⟩
      have gx x : g x=tick (f x) := by have h := prod (f x); rwa [ff] at h
      have h i (t : ZMod n) : tick (f (i,t+1))=f (i,t) := by
        change tick (f (tick (i,t)))=_; rw [←gx,←prod,gg]
      let s := fun i => (f (i,0)).1; let a := fun i => (f (i,0)).2
      have run i (k : Nat) : f (i,(k:ZMod n))=(s i,a i-k) := by
        induction k with
        | zero => simp [s,a]
        | succ k ih =>
          have e := (h i (k:ZMod n)).trans ih; rw [Nat.cast_succ]; apply Prod.ext
          · have h₁ := congrArg (fun q : I × ZMod n => q.1) e
            exact h₁
          · have v := congrArg Prod.snd e; change _+1=a i-k at v; linear_combination v
      have F : f=refl s a := by funext ⟨i,t⟩; simpa only [ZMod.natCast_zmod_val] using run i t.val
      have inv i := ff (i,0); simp only [F,refl,sub_zero,Prod.mk.injEq] at inv
      have si : Function.Involutive s := fun i => (inv i).1
      have ai i : a (s i)=a i := sub_eq_zero.mp (inv i).2
      have ds i : s i≠i := by
        intro e; obtain ⟨t,b|b⟩ := halves (a i)
        · apply free (i,t); rw [F]; exact Prod.ext e (by dsimp [refl]; linear_combination b)
        · apply move (i,t); rw [gx,F]; exact Prod.ext e (by dsimp [tick,refl]; linear_combination b)
      exact ⟨s,a,⟨si,ds⟩,ai,F,funext gx,reads⟩
    · rintro ⟨s,a,⟨si,no⟩,ai,rfl,rfl,reads⟩; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,reads⟩
      · rintro ⟨i,t⟩; simp [refl,si i,ai]
      · rintro ⟨i,t⟩ h; exact no i (congrArg Prod.fst h)
      · rintro ⟨i,t⟩; dsimp [refl,tick]; rw [si,ai]; congr 1; abel
      · rintro ⟨i,t⟩ h; exact no i (congrArg Prod.fst h)
      · rintro ⟨i,t⟩; simp [refl,tick,ai,si i]
  refine ⟨normal,?_⟩; constructor
  · rintro ⟨f,g,ok⟩; obtain ⟨s,a,p,ai,rfl,_,read⟩ := (normal _ _).1 ok
    have phase k : a (src k).1=(dst k).2+(src k).2 := by
      have e := congrArg Prod.snd (read k); dsimp [refl] at e; linear_combination e
    refine ⟨s,p,fun k => congrArg Prod.fst (read k),?_⟩; intro k l h; rw [←phase,←phase]
    rcases h with e|e; · rw [e]
    rw [←e,ai]
  · rintro ⟨s,ps,partner,agree⟩
    let offer := fun i t => ∃ k,((src k).1=i ∨ s (src k).1=i) ∧ (dst k).2+(src k).2=t
    have flip i t : offer (s i) t ↔ offer i t := by
      constructor <;> rintro ⟨k,h,v⟩ <;> refine ⟨k,?_,v⟩
      · rcases h with h|h
        · exact Or.inr ((congrArg s h).trans (ps.1 i))
        · exact Or.inl (ps.1.injective h)
      · rcases h with h|h
        · exact Or.inr (congrArg s h)
        · exact Or.inl ((ps.1 (src k).1).symm.trans (congrArg s h))
    let a := fun i => if h : ∃ t,offer i t then h.choose else 0
    have unique i x y (hx : offer i x) (hy : offer i y) : x=y := by
      obtain ⟨k,lk,rfl⟩ := hx; obtain ⟨l,ll,rfl⟩ := hy; apply agree
      rcases lk with e|e <;> rcases ll with g|g
      · exact Or.inl (e.trans g.symm)
      · exact Or.inr ((congrArg s (e.trans g.symm)).trans (ps.1 _))
      · exact Or.inr (e.trans g.symm)
      · exact Or.inl (ps.1.injective (e.trans g.symm))
    have ae i : a (s i)=a i := by
      dsimp only [a]; split_ifs with p q q
      · exact unique i _ _ ((flip ..).1 p.choose_spec) q.choose_spec
      · exact False.elim (q ⟨_,(flip ..).1 p.choose_spec⟩)
      · exact False.elim (p ⟨_,(flip ..).2 q.choose_spec⟩)
      · rfl
    have val k : a (src k).1=(dst k).2+(src k).2 := by
      have h : ∃ t,offer (src k).1 t := ⟨_,k,Or.inl rfl,rfl⟩
      dsimp only [a]; rw [dite_eq_left h]; obtain ⟨l,link,v⟩ := h.choose_spec
      exact v.symm.trans (agree _ _ link)
    have read k : refl s a (src k)=dst k := Prod.ext (partner k) (by dsimp [refl]; rw [val]; abel)
    exact ⟨refl s a,tick ∘ refl s a,(normal ..).2 ⟨s,a,ps,ae,rfl,rfl,read⟩⟩

end MatchingTick
