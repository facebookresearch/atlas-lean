/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.HilbertCalculus
import CSLibExt.Logics.Propositional.PropositionalCalculus

open FirstOrder Cslib.Logic

namespace HilbertCalculusTest

variable {L : Language} [Finite (Σ n, L.Functions n)] {imp : L.Functions 2}

private def mpRule (imp : L.Functions 2) : HilbertRule L :=
  ⟨[.var 0, imp.apply₂ (.var 0) (.var 1)], by simp, .var 1⟩

private def withMP (P : PropositionalCalculus imp) : HilbertCalculus L :=
  ⟨P.axioms, [mpRule imp]⟩

-- Compare the two ways of handling substitution at the rule x, x → y / y.
private theorem withMP_theoremSet (P : PropositionalCalculus imp) :
    (withMP P).theoremSet = P.theoremSet := by
  ext A
  constructor
  · intro h
    apply HilbertCalculus.Derives.mem_of_closed h
    · intro B hB σ
      simp only [Language.LHom.id_onTerm, id]
      exact PropositionalCalculus.Derives.subst σ (.axiom hB)
    · intro r hr σ steps
      obtain rfl : r = mpRule imp := List.mem_singleton.mp hr
      simp only [mpRule, Language.LHom.id_onTerm, id,
        Language.Term.subst, List.mem_cons, List.not_mem_nil, or_false] at steps ⊢
      have himp := steps _ (.inr rfl)
      rw [PropositionalCalculus.subst_imp] at himp
      exact PropositionalCalculus.Derives.mp (steps _ (.inl rfl)) himp
  · intro h
    change P.Derives A at h
    induction h with
    | @«axiom» B hB =>
      have hid : B.subst Language.Term.var = B := by
        clear hB
        induction B with
        | var => rfl
        | func _ _ ih => simp only [Language.Term.subst, ih]
      change HilbertCalculus.Derives _ _ _
      rw [← hid, ← id_eq B, ← Language.LHom.id_onTerm]
      exact .axiom hB _
    | @mp B D _ _ hB hBD =>
      refine HilbertCalculus.Derives.infer (r := mpRule imp) (List.mem_singleton_self _)
        (fun i ↦ if i = 0 then B else D) ?_
      intro F hF
      simp only [mpRule, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · exact hB
      · rw [Language.LHom.id_onTerm, id_eq, PropositionalCalculus.subst_imp]
        exact hBD
    | subst σ _ ih => exact HilbertCalculus.Derives.subst ih σ

private instance finiteConstants (α : Type) [Finite α] :
    Finite (Σ n, (Language.constantsOn α).Functions n) := by
  apply Finite.of_surjective (fun a : α ↦ ⟨0, a⟩)
  rintro ⟨_ | n, c⟩
  · exact ⟨c, rfl⟩
  · exact isEmptyElim c

private abbrev K := Language.constantsOn Bool
private def c (b : Bool) : K.Term ℕ := .func (L := K) (l := 0) b Fin.elim0

private theorem subst_c (b : Bool) (σ : ℕ → K.Term ℕ) : (c b).subst σ = c b :=
  congrArg (Language.Term.func (L := K) (l := 0) b) (Subsingleton.elim _ _)

-- The rule x / x cannot produce a second constant by changing substitutions mid-rule.
private def copy : HilbertCalculus K :=
  ⟨[c false], [⟨[.var 0], by simp, .var 0⟩]⟩

example : c false ∈ copy.theoremSet := by
  exact HilbertCalculus.Derives.infer (r := ⟨[.var 0], by simp, .var 0⟩)
    (List.mem_singleton_self _) (fun _ ↦ c false) (by
      intro A hA
      obtain rfl := List.mem_singleton.mp hA
      have h := HilbertCalculus.Derives.axiom (C := copy) (A := c false)
        (e := ⟨Language.LHom.id K, fun h ↦ h, fun h ↦ h⟩)
        (List.mem_singleton_self _) Language.Term.var
      rw [Language.LHom.id_onTerm, id_eq, subst_c] at h
      exact h)

example : c true ∉ copy.theoremSet := by
  intro h
  have hc := HilbertCalculus.Derives.mem_of_closed h (S := {c false})
    (by
      intro A hA σ
      obtain rfl := List.mem_singleton.mp hA
      rw [Language.LHom.id_onTerm, id_eq, subst_c]
      exact Set.mem_singleton _)
    (by
      intro r hr σ steps
      obtain rfl := List.mem_singleton.mp hr
      exact steps _ (List.mem_singleton_self _))
  change c true = c false at hc
  unfold c at hc
  cases hc

-- The extra constant is available to substitutions in the larger language.
private def incl : {φ : Language.constantsOn Unit →ᴸ K // φ.Injective} :=
  ⟨⟨fun {n} f ↦ by cases n with
        | zero => exact false
        | succ => exact isEmptyElim f,
      fun {_} r ↦ isEmptyElim r⟩,
    ⟨fun {n a b} _ ↦ by
        cases n with
        | zero => exact @Subsingleton.elim Unit _ a b
        | succ => exact isEmptyElim a,
      fun {_ a _} _ ↦ isEmptyElim a⟩⟩

private def atom : HilbertCalculus (Language.constantsOn Unit) := ⟨[.var 0], []⟩

example : atom.Derives incl (c true) := by
  -- The image of variable 0 is returned without substituting again at variable 1.
  have h : atom.Derives incl (.var 1) :=
    .axiom (A := .var 0) (List.mem_singleton_self _) (fun i ↦ if i = 0 then .var 1 else c false)
  exact h.subst (fun _ ↦ c true)

end HilbertCalculusTest
