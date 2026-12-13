/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! # Local arrival tomography from depot restart fees -/

@[expose] public section
namespace DepotFee

/-- **A seek can be replaced by the fee plus the travel from a designated depot.**
Each entry records a destination and its ordinary travel distance. Replacing a
leg never changes the endpoint of a later leg, so savings add. Distances and fees
are nonnegative integers. Entries of length zero leave no positive saving at any depot.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape addresses. The depot savings schedule is local. Defined here. -/
def save (L : List (ℤ × Nat)) (x : ℤ) (t : Nat) :=
  (L.map (fun e => max 0 ((e.2:ℤ)-t-|x-e.1|))).sum

/-- **Three depot curves recover long arrivals at their middle address.**
If two finite batches give identical savings for depot positions $x-1,x,x+1$
at every fee at least $k$, they have the same multiplicity of each length strictly
above $k$ at destination $x$. In fact equality of a single signed local stencil
at all such fees is necessary and sufficient. A center-only fee curve can hide a
change of both destination and length: moving a single positive arrival one cell
away and increasing its ordinary distance by one preserves every fee reading there.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
local head travel. The three-depot inverse and ambiguity are local. Proved here. -/
theorem localize (L M : List (ℤ × Nat)) (x : ℤ) (k : Nat) :
    let wave := fun B t => save B x t-save B (x-1) (t+1)-save B (x+1) (t+1)+save B x (t+2)
    let bins := fun B (t : Nat) => (List.count (x,t) B : ℤ)
    ((∀ t,k≤t → wave L t=wave M t) ↔ ∀ d,k<d → bins L d=bins M d) ∧
      ((∀ y : ℤ,|y-x|≤1 → ∀ t≥k,save L y t=save M y t) → ∀ d,k<d → bins L d=bins M d) ∧
      ∀ d t : Nat,save [(x,d)] x t=save [(x+1,d+1)] x t := by
  intro wave bins
  let term := fun (v : ℤ) (d t : Nat) =>
    if v=x then (if t+1=d then (1:ℤ) else if t+1 < d then 2 else 0) else 0
  have one v d t : wave [(v,d)] t=term v d t := by
    dsimp [wave,save,term]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]; split_ifs <;> omega
  have inc v d B t : wave ((v,d)::B) t=term v d t+wave B t := by
    rw [←one]; dsimp [wave,save]; simp; ring
  have delta B t : wave B t-wave B (t+1)=bins B (t+1)+bins B (t+2) := by
    induction B with
    | nil => simp [wave,save,bins]
    | cons e B ih =>
      obtain ⟨v,d⟩ := e; rw [inc,inc]
      dsimp only [bins] at ih ⊢; rw [List.count_cons,List.count_cons]; push_cast
      have edge : term v d t-term v d (t+1)=
          (if (v,d)=(x,t+1) then (1:ℤ) else 0)+(if (v,d)=(x,t+2) then 1 else 0) := by
        dsimp only [term]; simp only [Prod.mk.injEq]; split_ifs <;> omega
      simp only [beq_iff_eq] at *; omega
  let H := (L.map Prod.snd).sum + (M.map Prod.snd).sum + k + 2
  have zero B t (bound : (B.map Prod.snd).sum≤t) : wave B t=0 ∧ bins B (t+1)=0 := by
    induction B with
    | nil => simp [wave,save,bins]
    | cons e B ih =>
      obtain ⟨v,d⟩ := e; simp only [List.map_cons,List.sum_cons] at bound
      obtain ⟨w,b⟩ := ih (by omega); rw [inc,w]; dsimp only [bins,List.count_cons]
      have ne : (v,d)≠(x,t+1) := fun eq => by have := (Prod.mk.inj eq).2; omega
      change (B.count (x,t+1):ℤ)=0 at b
      constructor
      · simp [term,show t+1≠d by omega,show ¬t+1 < d by omega]
      · rw [List.count_cons]; simpa [beq_iff_eq,ne] using b
  have iff' : (∀ t,k≤t → wave L t=wave M t) ↔ ∀ d,k<d → bins L d=bins M d := by
    constructor
    · intro eq d gt; obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
      have down (n t : Nat) (kt : k≤t) (ht : H≤t+n) : bins L (t+1)=bins M (t+1) := by
        induction n generalizing t with
        | zero => rw [(zero L t (by dsimp [H] at ht; omega)).2,
                   (zero M t (by dsimp [H] at ht; omega)).2]
        | succ n ih => have next := ih (t+1) (by omega) (by omega)
                       linarith [delta L t,delta M t,eq t kt,eq (t+1) (by omega)]
      exact down H j (by omega) (by omega)
    · intro eq t kt
      have down (n t : Nat) (kt : k≤t) (ht : H≤t+n) : wave L t=wave M t := by
        induction n generalizing t with
        | zero => rw [(zero L t (by dsimp [H] at ht; omega)).1,
                   (zero M t (by dsimp [H] at ht; omega)).1]
        | succ n ih => have next := ih (t+1) (by omega) (by omega)
                       linarith [delta L t,delta M t,eq (t+1) (by omega),eq (t+2) (by omega)]
      exact down H t kt (by omega)
  refine ⟨iff',?_,?_⟩
  · intro eq; apply iff'.1; intro t kt; dsimp [wave]
    rw [eq x (by simp) t kt,eq (x-1) (by simp) _ (by omega),eq (x+1) (by simp) _ (by omega),
      eq x (by simp) _ (by omega)]
  · intro d t; simp [save]; omega

end DepotFee
