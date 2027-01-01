/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.FiniteStateConjugacy.LampAction
public import MathlibExt.GroupTheory.FiniteStateConjugacyProblem
public import Mathlib.Data.List.Zip
public import Mathlib.Logic.Equiv.List

/-!
# Finite continuations and changes of alphabet

After a delimiter, a continuation forgets the first block's state and restarts the original
map. On a product alphabet we can run a transformation on just the first track.
-/

@[expose] public section

namespace Cslib.FiniteStateConjugacy

open MathlibExt.GroupTheory.FiniteStateTree

variable {A B C : Type}

/-- A finite family suffices for all suffix actions after arbitrary prefixes. -/
def HasTails (f : List A → List A) : Prop :=
  ∃ (S : Type) (_ : Finite S) (g : S → List A → List A),
    ∀ x, ∃ s : S, ∀ y, f (x ++ y) = f x ++ g s y

private def resume (f g : List A → List A) (u : List A) : List (Option A) → List (Option A)
  | [] => (g u).map some
  | none :: xs => (g u).map some ++ none :: reset f xs
  | some a :: xs => resume f g (u ++ [a]) xs

private theorem resume_map (f g : List A → List A) (u v : List A) (xs : List (Option A)) :
    resume f g u (v.map some ++ xs) = resume f g (u ++ v) xs := by
  induction v generalizing u with
  | nil => simp
  | cons a v ih => simpa [resume] using ih (u ++ [a])

/-- A finite family of suffix actions extends through delimiter resets. -/
theorem HasTails.resetting {f : List A → List A} (hf : HasTails f) : HasTails (reset f) := by
  obtain ⟨S, hS, g, hg⟩ := hf
  refine ⟨S, hS, fun s => resume f (g s) [], ?_⟩
  intro x
  induction x using blocks_induction with
  | last u =>
    obtain ⟨s, hs⟩ := hg u
    refine ⟨s, fun y => ?_⟩
    dsimp only
    rw [reset_last]
    induction y using blocks_induction with
    | last v =>
      have h := resume_map f (g s) [] v []
      simp only [List.append_nil, List.nil_append, resume] at h
      rw [← List.map_append, reset_last, hs, List.map_append, h]
    | step v y _ =>
      rw [← List.append_assoc, ← List.map_append, reset_block, hs, List.map_append,
        resume_map, List.nil_append, resume, List.append_assoc]
  | step v x ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, fun y => ?_⟩
    rw [List.append_assoc, List.cons_append, reset_block, reset_block, hs,
      List.append_assoc, List.cons_append]

/-- Zip the transformed first track with the second, truncating to the shorter length. -/
def onFirst (f : List A → List A) (w : List (A × B)) : List (A × B) :=
  (f (w.map Prod.fst)).zip (w.map Prod.snd)

/-- By `List.map_fst_zip`, the first projection recovers the length-preserving action. -/
theorem first_onFirst {f : List A → List A} (hl : ∀ w, (f w).length = w.length)
    (w : List (A × B)) : (onFirst f w).map Prod.fst = f (w.map Prod.fst) :=
  List.map_fst_zip (by simp [hl])

/-- By `List.map_snd_zip`, a length-preserving action leaves the second track unchanged. -/
theorem second_onFirst {f : List A → List A} (hl : ∀ w, (f w).length = w.length)
    (w : List (A × B)) : (onFirst f w).map Prod.snd = w.map Prod.snd :=
  List.map_snd_zip (by simp [hl])

/-- By `List.length_zip`, adding a passive track preserves the length of a synchronous action. -/
theorem length_onFirst {f : List A → List A} (hl : ∀ w, (f w).length = w.length)
    (w : List (A × B)) : (onFirst f w).length = w.length := by
  simp [onFirst, hl]

/-- Copying a second track alongside a length-preserving map with finitely many
continuations still requires only finitely many continuation states. -/
theorem HasTails.onFirst {f : List A → List A} (hf : HasTails f)
    (hl : ∀ w, (f w).length = w.length) :
    HasTails (Cslib.FiniteStateConjugacy.onFirst (B := B) f) := by
  obtain ⟨S, hS, g, hg⟩ := hf
  refine ⟨S, hS, fun s => Cslib.FiniteStateConjugacy.onFirst (g s), fun x => ?_⟩
  obtain ⟨s, hs⟩ := hg (x.map Prod.fst)
  refine ⟨s, fun y => ?_⟩
  simp only [Cslib.FiniteStateConjugacy.onFirst, List.map_append, hs]
  exact List.zip_append (by simp [hl])

/-- Transport word permutations to the numbered alphabet, preserving products. -/
noncomputable def number [Fintype A] :
    Equiv.Perm (List A) ≃* Equiv.Perm (List (Fin (Fintype.card A))) :=
  (Equiv.listEquivOfEquiv (Fintype.equivFin A)).permCongrHom

/-- Numbering the alphabet preserves the finite-state property of a length-preserving
permutation with finitely many continuations. -/
theorem finite_number [Fintype A] {g : Equiv.Perm (List A)} (hl : ∀ x, (g x).length = x.length)
    (ht : HasTails g) : number g ∈ finiteStateAutomorphisms (Fintype.card A) := by
  let e := Fintype.equivFin A
  have he (x) : number g x = (g (x.map e.symm)).map e := rfl
  obtain ⟨S, hS, f, hf⟩ := ht
  rw [mem_finiteStateAutomorphisms_iff]
  constructor
  · intro u v
    obtain ⟨s, hs⟩ := hf (u.map e.symm)
    rw [he, he, List.map_append, hs, List.map_append]
    have hlen : ((g (u.map e.symm)).map e).length = u.length := by simp [hl]
    exact ⟨hlen, by rw [← hlen, List.take_left]⟩
  · apply (Set.finite_range (fun s : S => fun v => (f s (v.map e.symm)).map e)).subset
    rintro _ ⟨u, rfl⟩
    obtain ⟨s, hs⟩ := hf (u.map e.symm)
    refine ⟨s, ?_⟩
    funext v
    change _ = (number g (u ++ v)).drop u.length
    rw [he, List.map_append, hs, List.map_append]
    have hlen : ((g (u.map e.symm)).map e).length = u.length := by simp [hl]
    rw [← hlen, List.drop_left]

/-- A small translation or a toggle at the origin. -/
abbrev Step (C : Type) := Small ⊕ C

variable [DecidableEq C]

/-- The index permutation of an elementary step. -/
def action : Step C → Equiv.Perm (Index C)
  | .inl e => slide e.val
  | .inr c => toggle (0, c)

/-- The corresponding transformation on a single block. -/
def block : Step C → List (Digit C) → List (Digit C)
  | .inl e => probe (∅, e.val)
  | .inr c => probe ({(0, c)}, 0)

/-- Undo a step by negating its translation or repeating its toggle. -/
def back : Step C → Step C
  | .inl e => .inl ⟨-e.val, by
      have he := e.property
      simp only [Finset.mem_Icc, Prod.le_def, Prod.fst_neg, Prod.snd_neg] at he ⊢
      omega⟩
  | .inr c => .inr c

omit [DecidableEq C] in
/-- Reversing an elementary step twice returns it. -/
@[simp] theorem back_back (s : Step C) : back (back s) = s := by cases s <;> simp [back]

/-- The opposite step reverses the index permutation. -/
@[simp] theorem action_back (s : Step C) (i : Index C) : action (back s) (action s i) = i := by
  cases s <;> simp [back, action, slide_add]

/-- A step on the output of a probe realizes the corresponding change of index. -/
theorem block_action (s : Step C) (i : Index C) : block s ∘ probe i = probe (action s i) := by
  cases s with
  | inl e => exact probe_slide e.val i
  | inr c => exact probe_toggle (0, c) i

/-- A step on any single block preserves its length. -/
theorem length_block (s : Step C) (w : List (Digit C)) : (block s w).length = w.length := by
  cases s <;> simp [block]

/-- The reverse step cancels the forward transformation on all words. -/
theorem block_back (s : Step C) : block (back s) ∘ block s = id := by
  have h := block_action s home
  rw [probe_home, Function.comp_id] at h
  rw [h, block_action, action_back, probe_home]

/-- The block actions have finite continuation sets. -/
theorem tails_block (s : Step C) : HasTails (block s) := by
  cases s with
  | inl e =>
    exact ⟨Small, inferInstance, fun q => probe (∅, q.val), fun x =>
      ⟨⟨_, carry_small e (bits x)⟩, probe_slide_append e.val x⟩⟩
  | inr c =>
    refine ⟨Bool, inferInstance, fun b y => if b then probe ({(0, c)}, 0) y else y, fun x => ?_⟩
    refine ⟨decide (bits x = List.replicate (bits x).length 0), fun y => ?_⟩
    simpa only [block, decide_eq_true_eq] using probe_toggle_append c x y

end Cslib.FiniteStateConjugacy
