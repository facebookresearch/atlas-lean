/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-! # Ambiguity of unordered one- and two-tick state readings -/

@[expose] public section
namespace OrbitPair

/-- **A two-clock camera returns both successor names but hides their order.**
A reading is indexed by its start. Repeated names are allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
deterministic state transitions. The camera equivalence is local. Defined here. -/
def fits {I : Type*} (f g : I → I) := ∀ x,
  (g x=f x ∧ g (g x)=f (f x)) ∨ (g x=f (f x) ∧ g (g x)=f x)

/-- **Only two-cycle feeder switches and shallow three-cycle reversals cause ambiguity.**
A different update fits every camera exactly when some predecessor-free input
feeds a two-cycle, or some three-cycle has no incoming branch of depth two.
In the second case all immediate feeders may accompany the reversed cycle. A
longer incoming branch would expose the change two ticks before reaching it.
There are no assumptions on the transitions outside this component.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies unary transitions. The ambiguity classification is local. Proved here. -/
theorem obstruction {I : Type*} (f : I → I) :
    (∃ g,fits f g ∧ g≠f) ↔ (∃ x,(∀ z,f z≠x) ∧ f (f x)≠f x ∧ f (f (f x))=f x) ∨
      ∃ a,f a≠a ∧ f (f (f a))=a ∧
        let C := fun z => z=a ∨ z=f a ∨ z=f (f a)
        ∀ z,C (f (f z)) → C (f z) := by
  classical
  constructor
  · rintro ⟨g,ok,ne⟩
    obtain ⟨x,move⟩ : ∃ x,g x≠f x := by_contra (by push Not; exact fun e => ne (funext e))
    obtain ⟨gx,back⟩ := (ok x).resolve_left (fun e => move e.1)
    let a:=f x; let b:=f a; let c:=f b
    change g x=b at gx; rw [gx] at back; change g b=a at back
    have ba : b≠a := fun e => move (gx.trans e)
    by_cases ca : c=a
    · left; have ga : g a=b := by rcases ok b with h|h <;> grind
      refine ⟨x,?_,ba,ca⟩; intro z zx; rcases ok z with h|h
      · have e := h.2; rw [h.1,zx] at e; exact move e
      · have e := h.2; rw [h.1,zx] at e; change g a=x at e
        have xb : x=b := e.symm.trans ga; exact ba (gx.symm.trans (xb ▸ back))
    · right; have fc : f c=a := by rcases ok b with h|h <;> grind
      have ga : g a=c := by rcases ok b with h|h <;> grind
      have gc : g c=b := by rcases ok a with h|h <;> grind
      have cb : c≠b := by intro h; apply ba; exact h ▸ (by grind : c=a)
      let C := fun z => z=a ∨ z=b ∨ z=c
      have moves u (m : C u) : g u≠f u := by rcases m with rfl|rfl|rfl <;> grind
      have stays u (m : C u) : C (g u) := by rcases m with rfl|rfl|rfl <;> unfold C <;> grind
      refine ⟨a,ba,fc,?_⟩; change ∀ z,C (f (f z)) → C (f z); intro z hit
      rcases ok z with h|h
      · have e := h.2; rw [h.1] at e; have r := ok (f z)
        rcases hit with h₁|h₂|h₃ <;> rcases r with g₁|g₂ <;> exfalso <;> grind
      · have e:=h.2; rw [h.1] at e; exact e ▸ stays _ hit
  · rintro (⟨x,leaf,neq,loop⟩|⟨a,ne,cycle,shallow⟩)
    · let g := fun z => if z=x then f (f x) else f z
      refine ⟨g,?_,fun eq => neq (by simpa [g] using congrFun eq x)⟩; intro z
      by_cases zx : z=x
      · subst z; right; simp [g,leaf,loop]
      · left; simp [g,zx,leaf]
    · let C := fun z => z=a ∨ z=f a ∨ z=f (f a)
      have inside z (m : C z) : C (f z) ∧ f (f (f z))=z := by
        rcases m with rfl|rfl|rfl <;> dsimp [C] <;> grind
      let g := fun z => if C (f z) then f (f z) else f z
      refine ⟨g,?_,?_⟩
      · intro z; by_cases m : C (f z)
        · right; have k := inside _ (inside _ m).1; simp [g,m,k.1,(inside _ m).2]
        · left; have k : ¬C (f (f z)) := fun e => m (shallow z e); simp [g,m,k]
      · intro eq; have e := congrFun eq (f (f a)); have hit : C a := Or.inl rfl
        exact ne (by simpa [g,cycle,hit] using e)

end OrbitPair
