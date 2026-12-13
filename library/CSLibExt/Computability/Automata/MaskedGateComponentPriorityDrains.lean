/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

/-! # Componentwise priority reset with an unknown permanent gate mask -/

@[expose] public section
namespace MaskedDrain
open Equiv

/-- **A gate letter is either a transposition or a directed drain on its two endpoints.**
When its mask bit is on, a transposition exchanges the two states and a
drain sends its first endpoint to its second, leaving every other state
unchanged. An inactive ordered pair disables both sorts of letter on that pair.
The input mask stays fixed throughout the word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, finite deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic letter transitions. The masked exchange and drain alphabet is local.
Defined here. -/
inductive Letter (I : Type*) where
  | swap (a b : I)
  | drain (a b : I)

/-- **A gate word acts with the same mask at every step.**
The finite list is read in written order. The Boolean table records active
directed pairs; an inactive pair acts as the identity. Only the later
realization result assumes that reverse pairs have the same bit.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, finite deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word runs. This fixed-mask evaluation is local. Defined here. -/
def run {I : Type*} [DecidableEq I] (on : I → I → Bool) : List (Letter I) → I → I
  | [],x => x
  | .swap a b::w,x => run on w (if on a b then Equiv.swap a b x else x)
  | .drain a b::w,x => run on w (if on a b && x = a then b else x)

private theorem concat {I : Type*} [DecidableEq I] (on : I → I → Bool) (a b : List (Letter I)) (x) :
    run on (a++b) x = run on b (run on a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons l ls ih => cases l <;> exact ih _

private def sw {I : Type*} [DecidableEq I] (on : I → I → Bool) (p : I × I) : Perm I :=
  if on p.1 p.2 then Equiv.swap p.1 p.2 else 1
private def perm {I : Type*} [DecidableEq I] (on : I → I → Bool) : List (I × I) → Perm I
  | [] => 1
  | p::s => (sw on p).trans (perm on s)
private def swaps {I : Type*} (ps : List (I × I)) : List (Letter I) :=
  ps.map (fun p => .swap p.1 p.2)

private theorem go {I : Type*} [DecidableEq I] (on : I → I → Bool) (ps : List (I × I)) (x) :
    run on (swaps ps) x = perm on ps x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => obtain ⟨a,b⟩:=p; change run on (swaps ps) _ = perm on ps (sw on (a,b) x)
                    rw [ih]; congr 1; unfold sw; split_ifs <;> rfl

private theorem undo {I : Type*} [DecidableEq I] (on : I → I → Bool) (ps : List (I × I)) (x) :
    run on (swaps ps.reverse) (perm on ps x) = x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons,swaps,List.map_append,concat]; change run on [Letter.swap p.1 p.2] _ = _
    rw [show perm on (p::ps) x = perm on ps (sw on p x) by rfl,←swaps,ih]
    change (if on p.1 p.2 then Equiv.swap p.1 p.2 (sw on p x) else sw on p x) = x
    simp [sw]; split_ifs <;> simp

private theorem permFix {I : Type*} [DecidableEq I] (on : I → I → Bool) (ps : List (I × I))
    (t : I) (away : ∀ p ∈ ps, p.1 ≠ t ∧ p.2 ≠ t) : perm on ps t = t := by
  induction ps with
  | nil => rfl
  | cons p l ih =>
    have h:=away p (by simp); have f : sw on p t = t := by
      unfold sw; split_ifs; · exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h.1) (Ne.symm h.2)
      rfl
    change perm on l (sw on p t) = t; rw [f]; exact ih (fun p hp => away p (by simp [hp]))

/-- **An attempted drain undoes the exchange instructions in its approach list.**
The word makes the listed exchanges in order, names a final directed gate
from $a$ to $t$, and then lists the same exchanges in reverse. The list
itself may use arbitrary endpoints; the priority reset construction chooses
approaches avoiding the target and respecting the posted gate pairs.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, finite deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The reversible approach and terminal drain word is local.
Defined here. -/
def attempt {I : Type*} (p : List (I × I)) (a t : I) : List (Letter I) :=
  p.map (fun e => .swap e.1 e.2) ++ [.drain a t] ++ p.reverse.map (fun e => .swap e.1 e.2)

private theorem one {I : Type*} [DecidableEq I] (on : I → I → Bool) (p : List (I × I)) (a t x : I)
    (away : ∀ e ∈ p, e.1 ≠ t ∧ e.2 ≠ t) :
    run on (attempt p a t) x = x ∨ run on (attempt p a t) x = t := by
  let z:=perm on p x
  have u:=undo on p x
  have v:=undo on p t
  rw [permFix on p t away] at v
  simp only [attempt,concat]; change (run on (swaps p.reverse) (run on [.drain a t]
    (run on (swaps p) x)) = x) ∨
    (run on (swaps p.reverse) (run on [.drain a t] (run on (swaps p) x)) = t)
  rw [go on p x]; by_cases h : on a t = true ∧ perm on p x = a
  · right; simpa [run,h.1,h.2] using v
  · left; simpa [run,h] using u

private theorem keep {I : Type*} [DecidableEq I] (on : I → I → Bool)
    (sym : ∀ a b, on a b = on b a) (w : List (Letter I)) (x) :
    Relation.ReflTransGen (fun a b => on a b = true) x (run on w x) := by
  induction w generalizing x with
  | nil => exact .refl
  | cons l w ih =>
    cases l with
    | drain a b =>
      change Relation.ReflTransGen _ x (run on w (if on a b && x = a then b else x))
      by_cases e : on a b = true ∧ x = a
      · obtain ⟨e,rfl⟩:=e; simp only [e,decide_true,Bool.and_self,ite_true]
        exact (Relation.ReflTransGen.single (r := fun i j => on i j = true) e).trans (ih b)
      · simpa [e] using ih x
    | swap a b =>
      change Relation.ReflTransGen _ x (run on w (if on a b then Equiv.swap a b x else x))
      by_cases e : on a b = true
      · rw [ite_eq_left e]; by_cases xa : x = a
        · subst x; rw [Equiv.swap_apply_left]
          exact (Relation.ReflTransGen.single (r := fun i j => on i j = true) e).trans (ih _)
        by_cases xb : x = b
        · subst x; rw [Equiv.swap_apply_right]
          exact (Relation.ReflTransGen.single (r := fun i j => on i j = true)
            ((sym b a).trans e)).trans (ih _)
        · rw [Equiv.swap_apply_of_ne_of_ne xa xb]; exact ih _
      · rw [ite_eq_right e]; exact ih _

private def legal {I : Type*} (gate : I → I → Prop) : Letter I → Prop
  | .swap a b => gate a b
  | .drain a b => gate a b

private theorem makes {I : Type*} [DecidableEq I] (gate : I → I → Prop) (on : I → I → Bool)
    (sub : ∀ i j, on i j = true → gate i j) (x t : I)
    (reach : Relation.ReflTransGen (fun a b => on a b = true) x t) :
    ∃ w : List (Letter I), (∀ l ∈ w, legal gate l) ∧ run on w x = t ∧
      ∀ (mask : I → I → Bool) y, run mask w y = y ∨ run mask w y = t := by
  classical
  by_cases e : x = t
  · exact ⟨[],by simp,by simpa [run] using e,fun _ _ => Or.inl rfl⟩
  have path {y : I} (r : Relation.ReflTransGen (fun a b => on a b = true) x y) :
      (∃ p : List (I × I), (∀ f ∈ p, gate f.1 f.2 ∧ f.1 ≠ t ∧ f.2 ≠ t) ∧ perm on p x = y) ∨
      ∃ w : List (Letter I), (∀ l ∈ w, legal gate l) ∧ run on w x = t ∧
        ∀ (mask : I → I → Bool) v, run mask w v = v ∨ run mask w v = t := by
    induction r with
    | refl => exact Or.inl ⟨[],by simp,rfl⟩
    | @tail a b ra live ih =>
      rcases ih with ⟨p,ok,atA⟩|done
      · have non : a ≠ t := by
          intro same; exact e ((perm on p).injective ((atA.trans same).trans
            (permFix on p t (fun f hf => (ok f hf).2)).symm))
        by_cases eq : b = t
        · subst b; right; refine ⟨attempt p a t,?_,?_,
            fun mask y => one mask p a t y (fun f hf => (ok f hf).2)⟩
          · intro l h; simp only [attempt,List.mem_append,List.mem_singleton,List.mem_map,
              List.mem_reverse] at h
            rcases h with (⟨f,hf,rfl⟩|rfl)|⟨f,hf,rfl⟩
            · exact (ok f hf).1
            · exact sub a t live
            · exact (ok f hf).1
          · have back:=undo on p t; rw [permFix on p t (fun f hf => (ok f hf).2)] at back
            simp only [attempt,concat]
            change run on (swaps p.reverse) (run on [.drain a t] (run on (swaps p) x)) = t
            rw [go on p x,atA]; simpa [run,live] using back
        · left; refine ⟨p++[(a,b)],?_,?_⟩
          · intro f hf; rcases List.mem_append.mp hf with h|h
            · exact ok _ h
            · have eq : f = (a,b) := List.mem_singleton.mp h; subst f; exact ⟨sub _ _ live,non,eq⟩
          · rw [←go,swaps,List.map_append,concat]
            change run on [.swap a b] (run on (swaps p) x) = b
            rw [go,atA]; simp [run,live]
      · exact Or.inr done
  rcases path reach with ⟨p,ok,h⟩|done
  · exact (e ((perm on p).injective (h.trans (permFix on p t (fun f hf => (ok f hf).2)).symm))).elim
  · exact done


private theorem bothWays {I : Type*} (on : I → I → Bool) (sym : ∀ a b, on a b = on b a)
    {x y : I} (h : Relation.ReflTransGen (fun a b => on a b = true) x y) :
    Relation.ReflTransGen (fun a b => on a b = true) y x := by
  induction h with
  | refl => exact .refl
  | @tail a b _ e ih =>
    exact (Relation.ReflTransGen.single (r := fun i j => on i j = true)
            ((sym b a).trans e)).trans ih

private theorem collapse {I J : Type*} [DecidableEq I] (t : I) (on : I → I → Bool)
    (W : J → List (Letter I)) (d : ∀ j y, run on (W j) y = y ∨ run on (W j) y = t)
    (l : List J) :
    (∀ x, run on (l.flatMap W) x = x ∨ run on (l.flatMap W) x = t) ∧
    ∀ x i, i ∈ l → run on (W i) x = t → run on (l.flatMap W) x = t := by
  induction l with
  | nil => exact ⟨fun _ => Or.inl rfl,by simp⟩
  | cons j l ih =>
    simp only [List.flatMap_cons,concat]
    have fix : run on (l.flatMap W) t = t := (ih.1 t).elim id id
    constructor
    · intro x; rcases d j x with e|e
      · rw [e]; exact ih.1 x
      · rw [e,fix]; exact Or.inr rfl
    · intro x i mem hits; rcases List.mem_cons.mp mem with rfl|mem
      · rw [hits,fix]
      · rcases d j x with eq|eq
        · rw [eq]; exact ih.2 x i mem hits
        · rw [eq,fix]

private theorem stage {I J : Type*} [Finite I] [Finite J] [DecidableEq I]
    (gate : I → I → Prop) (on : J → I → I → Bool) (sym : ∀ j a b, on j a b = on j b a)
    (sub : ∀ j a b, on j a b = true → gate a b) (t : I) :
    ∃ w : List (Letter I), (∀ l ∈ w, legal gate l) ∧ ∀ j x,
      (Relation.ReflTransGen (fun a b => on j a b = true) x t → run (on j) w x = t) ∧
      (¬Relation.ReflTransGen (fun a b => on j a b = true) x t → run (on j) w x = x) := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  let link := fun j x => Relation.ReflTransGen (fun a b => on j a b = true) x t
  have build (p : J × I) : ∃ w : List (Letter I), (∀ l ∈ w, legal gate l) ∧
      (link p.1 p.2 → run (on p.1) w p.2 = t) ∧
      ∀ j x, run (on j) w x = x ∨ run (on j) w x = t := by
    by_cases h : link p.1 p.2
    · obtain ⟨w,g,goal,d⟩:=makes gate _ (sub p.1) _ _ h
      exact ⟨w,g,fun _ => goal,fun j => d (on j)⟩
    · exact ⟨[],by simp,fun eq => (h eq).elim,fun _ _ => Or.inl rfl⟩
  choose W ok hit mode using build
  let keys := (Finset.univ : Finset (J × I)).toList
  refine ⟨keys.flatMap W,?_,?_⟩
  · intro l hl; obtain ⟨p,_,hp⟩:=List.mem_flatMap.mp hl; exact ok p l hp
  · intro j x; have a:=collapse t (on j) W (fun p => mode p j) keys
    constructor
    · intro h; exact a.2 x (j,x) (by simp [keys]) (hit (j,x) h)
    · intro h; rcases a.1 x with eq|eq
      · exact eq
      · exact (h (eq ▸ keep (on j) (sym j) (keys.flatMap W) x)).elim

/-- **The first reachable priority state is the destination of a blind component reset.**
The gate mask is a fixed Boolean edge table. From the starting state return
itself when no listed target is reachable by a finite live path; otherwise
return the first reachable target in list order. Reachability includes a
path of length zero. Repeated target entries are harmless.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, finite deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic state paths. This priority selector is local. Defined here. -/
noncomputable def priority {I : Type*} (on : I → I → Bool) (x : I) : List I → I
  | [] => x
  | t::ts => by
    classical
    exact if Relation.ReflTransGen (fun a b => on a b = true) x t then t else priority on x ts

/-- **One posted word implements all live-component priority resets simultaneously.**
The state roster and the roster of possible masks are finite. Each mask is
symmetric and permits only posted gate pairs. The priority list is fixed
before the mask and starting state are known. A single exchange-and-drain
word, consisting entirely of posted gates, reaches the first accessible
priority target under every mask from every start, or leaves the start
unchanged if no listed target is accessible. In particular, a list of all
states in priority order sends each live component to its preferred state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, finite deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic letter runs. The simultaneous reset construction is local. Proved here. -/
theorem simultaneous {I J : Type*} [Finite I] [Finite J] [DecidableEq I]
    (gate : I → I → Prop) (on : J → I → I → Bool) (sym : ∀ j a b, on j a b = on j b a)
    (sub : ∀ j a b, on j a b = true → gate a b) (order : List I) :
    ∃ w : List (Letter I), (∀ l ∈ w, match l with | .swap a b | .drain a b => gate a b) ∧
      ∀ j x, run (on j) w x = priority (on j) x order := by
  classical
  induction order with
  | nil => exact ⟨[],by simp,fun _ _ => rfl⟩
  | cons t l ih =>
    obtain ⟨w,ok,res⟩:=ih; obtain ⟨endWord,endOK,dest⟩:=stage gate on sym sub t
    refine ⟨w++endWord,?_,?_⟩
    · intro a ha; exact (List.mem_append.mp ha).elim (ok a) (endOK a)
    · intro j x; rw [concat,priority]; let y:=run (on j) w x
      have xy:=keep (on j) (sym j) w x
      split_ifs with h
      · exact (dest j y).1 ((bothWays (on j) (sym j) xy).trans h)
      · exact ((dest j y).2 (fun yt => h (xy.trans yt))).trans (res j x)

end MaskedDrain
