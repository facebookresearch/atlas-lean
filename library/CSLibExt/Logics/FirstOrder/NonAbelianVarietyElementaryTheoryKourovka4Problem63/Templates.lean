/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.NonAbelianVarietyElementaryTheoryKourovka4Problem63.Prenex
public import CSLibExt.Logics.FirstOrder.NonAbelianVarietyElementaryTheoryKourovka4Problem63.Registers

/-!
# The fixed templates for a counter program

Express the tests from the interpretation using commutation, connectives, and finite blocks of
quantifiers. The program is fixed before choosing the templates. Neither its instructions nor
the incidence tables are inputs to the resulting primitive recursive function.
-/

@[expose] public section

namespace Cslib.GroupInterpretation

open Prenex Tables Cslib.Decidability MathlibExt.GroupTheory.PrenexSentenceShared

variable {A : Type}

private theorem double_expr (a b : A) : Express (fun _ _ x ↦ Double (x a) (x b)) := by
  unfold Double
  apply Express.all
  exact (Express.comm none (some a)).imp (Express.comm none (some b))

private theorem overlap_expr (a b : A) : Express (fun _ _ x ↦ Overlap (x a) (x b)) := by
  unfold Overlap
  apply Express.all
  apply Express.all
  apply Express.ex
  apply Express.and
  · apply Express.not
    apply Express.all
    exact Express.comm none (some none)
  exact (double_expr (some (some (some a))) none).and
    ((double_expr (some (some (some b))) none).and
      ((Express.comm (some (some none)) none).and (Express.comm (some none) none)))

section Colors

variable {S : Type} [Finite S] (g : Option S → A) (s : S)

private theorem restricted_expr (a : A) :
    Express (fun _ _ x ↦ Restricted (x ∘ g) s (x a)) := by
  unfold Restricted
  apply Express.and
  · exact (overlap_expr a (g none)).not
  apply Express.finite
  intro t
  by_cases h : t = s
  · exact Express.falsum.not.congr fun _ _ _ ↦ by simp [h]
  · exact (overlap_expr a (g (some t))).not.congr fun _ _ _ ↦ by simp [h]

private theorem atom_expr (a : A) : Express (fun _ _ x ↦ Atom (x ∘ g) s (x a)) := by
  unfold Atom
  apply Express.and (restricted_expr g s a)
  apply Express.and (overlap_expr a a)
  apply Express.all
  apply Express.all
  let g' := fun i ↦ some (some (g i))
  exact (restricted_expr g' s (some none)).imp ((restricted_expr g' s none).imp
    ((overlap_expr (some (some a)) (some none)).imp
      ((overlap_expr (some (some a)) none).imp (overlap_expr (some none) none))))

end Colors

private theorem reads_expr {R : Type} {I : R → Type} [Finite R] [∀ r, Finite (I r)]
    (g : Option (Color I) → A) (r : R) (v : I r → A) :
    Express (fun _ _ x ↦ Reads (x ∘ g) r (x ∘ v)) := by
  unfold Reads
  apply Express.ex
  apply Express.and (atom_expr (some ∘ g) (some (.inl r)) none)
  apply Express.finite
  intro i
  apply Express.ex
  exact (atom_expr (some ∘ some ∘ g) (some (.inr ⟨r, i⟩)) none).and
    ((overlap_expr (some none) none).and (overlap_expr none (some (some (v i)))))

namespace Machine

variable {P : List CounterInstr} (g : Param P → A)

private theorem next_expr (a b : A) : Express (fun _ _ x ↦ Next (x ∘ g) (x a) (x b)) := by
  unfold Next
  apply Express.and (atom_expr g none b)
  refine (reads_expr (I := Args P) g none (fun i : Bool ↦ if i then b else a)).congr ?_
  intro H _ x
  have e : x ∘ (fun i : Bool ↦ if i then b else a) = fun i : Bool ↦ if i then x b else x a := by
    funext i; cases i <;> rfl
  exact iff_of_eq (congrArg (Reads (I := Args P) (x ∘ g) none) e)

private theorem reach_expr (pc : ℕ) (v : Reg P → A) :
    Express (fun _ _ x ↦ Reach (x ∘ g) pc (x ∘ v)) := by
  by_cases h : pc < P.length
  · exact (reads_expr (I := Args P) g (some ⟨pc, h⟩) v).congr fun _ _ _ ↦ by
      rw [Reach, dite_eq_left h]; rfl
  · exact Express.falsum.congr fun _ _ _ ↦ by simp [Reach, h]

private theorem update_expr (pc : ℕ) (v : Reg P → A) (r : Reg P) (a : A) :
    Express (fun _ _ x ↦ Reach (x ∘ g) pc (Function.update (x ∘ v) r (x a))) :=
  (reach_expr g pc (Function.update v r a)).congr fun _ _ _ ↦ by rw [Function.comp_update]

private theorem rule_expr (z : A) (pc : ℕ) (r : Reg P) (v : Reg P → A) (ins : CounterInstr) :
    Express (fun _ _ x ↦ Rule (x ∘ g) (x z) pc r (x ∘ v) ins) := by
  cases ins with
  | inc k =>
    simp only [Rule]
    apply Express.all
    exact (next_expr (some ∘ g) (some (v r)) none).imp
      (update_expr (some ∘ g) (pc + 1) (some ∘ v) r none)
  | dec k =>
    simp only [Rule]
    apply Express.and ((overlap_expr (v r) z).imp (reach_expr g (pc + 1) v))
    apply Express.all
    exact (atom_expr (some ∘ g) none none).imp
      ((next_expr (some ∘ g) none (some (v r))).imp
        (update_expr (some ∘ g) (pc + 1) (some ∘ v) r none))
  | jz k q =>
    simp only [Rule]
    apply Express.and ((overlap_expr (v r) z).imp (reach_expr g q v))
    apply Express.all
    exact (atom_expr (some ∘ g) none none).imp
      ((next_expr (some ∘ g) none (some (v r))).imp
        (reach_expr (some ∘ g) (pc + 1) (some ∘ v)))

private theorem legal_expr (z : A) : Express (fun _ _ x ↦ Legal (x ∘ g) (x z)) := by
  unfold Legal
  apply Express.and (atom_expr g none z)
  apply Express.and (overlap_expr z z)
  apply Express.and
  · apply Express.all
    apply Express.imp (atom_expr (some ∘ g) none none)
    apply Express.ex
    exact next_expr (some ∘ some ∘ g) (some none) none
  apply Express.finite
  intro i
  apply Express.tuple
  apply Express.imp
  · apply Express.finite
    intro j
    exact atom_expr (Sum.inl ∘ g) none (Sum.inr j)
  exact (reach_expr (Sum.inl ∘ g) i.val Sum.inr).imp
    (rule_expr (Sum.inl ∘ g) (.inl z) i.val (reg P i) Sum.inr P[i])

private theorem initial_expr (z y : A) :
    Express (fun _ _ x ↦ Reach (x ∘ g) 0 (initial P (x z) (x y))) := by
  refine (reach_expr g 0 (initial P z y)).congr ?_
  intro H _ x
  have e : x ∘ initial P z y = initial P (x z) (x y) := by
    funext j; simp [initial, apply_ite x]
  rw [e]

/-- A primitive recursive family of sentences saying that no interpretation admits a bad
path of the input length, with its starting vertex as zero. -/
theorem sentences (P : List CounterInstr) : ∃ f : ℕ → PrenexSentence, Primrec f ∧
    ∀ n (H : Type) [Group H], (f n).HoldsIn H ↔ ∀ (g : Param P → H) z, Avoid g z n z := by
  let F := fun (n : ℕ) (H : Type) [Group H] (v : Option (Param P) → H) ↦
    Avoid (v ∘ some) (v none) n
  let R := fun (H : Type) [Group H] (v : Option (Param P) → H) (x y : H) ↦
    ¬ Next (v ∘ some) x y
  obtain ⟨f, hf, he⟩ := Prenex.compile none F R
    (by
      simp only [F, Avoid]
      exact ((legal_expr (P := P) (some ∘ some) (some none)).and
        (initial_expr (some ∘ some) (some none) none)).not)
    (next_expr (P := P) (some ∘ some ∘ some) (some none) none).not
    (by intro n H _ v x; exact Iff.rfl)
  refine ⟨f, hf, fun n H _ ↦ (he n H).trans ⟨?_, ?_⟩⟩
  · intro h g z
    exact h (fun i ↦ i.elim z g)
  · intro h v
    exact h (v ∘ some) (v none)

end Machine

end Cslib.GroupInterpretation
