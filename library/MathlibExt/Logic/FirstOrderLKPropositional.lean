/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.FirstOrderLK
public import MathlibExt.Logic.LKSoundness

/-!
# Propositional sequents in first-order LK

Interpret each propositional letter as a nullary predicate. The equivalence below compares
derivability, allowing a different proof tree for the same sequent.
-/

@[expose] public section

open MathlibExt.Logic.LKSoundness (PForm)

namespace MathlibExt.Logic.FirstOrderLK

/-- A language with a predicate for each natural number at arity zero and no other symbols. -/
def propositionalLanguage : FirstOrder.Language.{0, 0} :=
  ⟨fun _ ↦ Empty, fun n ↦ if n = 0 then ℕ else Empty⟩

/-- Embed propositional formulas by treating the letters as nullary atoms. -/
def ofPropositional : PForm → Formula propositionalLanguage
  | .atom i => .atom (n := 0) i Fin.elim0
  | .neg A => .neg (ofPropositional A)
  | .conj A B => .conj (ofPropositional A) (ofPropositional B)
  | .disj A B => .disj (ofPropositional A) (ofPropositional B)
  | .impl A B => .impl (ofPropositional A) (ofPropositional B)

private theorem wf (A : PForm) : (ofPropositional A).WellFormed := by
  have empty : (ofPropositional A).vars = ∅ := by
    induction A <;> simp [ofPropositional, Formula.vars, *]
  simp [Formula.WellFormed, empty]

private abbrev Form := Formula propositionalLanguage

-- Every adjacent transposition in a permutation is performed with its actual prefix.
private theorem perm {Γ Γ' Δ : List Form} (p : Γ.Perm Γ') (pre : List Form) :
    (Derives (pre ++ Γ) Δ → Derives (pre ++ Γ') Δ) ∧
    (Derives Δ (pre ++ Γ) → Derives Δ (pre ++ Γ')) := by
  induction p generalizing pre with
  | nil => exact ⟨id, id⟩
  | cons a _ ih => simpa using ih (pre ++ [a])
  | swap => exact ⟨Nonempty.map Deriv.exchL, Nonempty.map Deriv.exchR⟩
  | trans _ _ ih jh =>
    exact ⟨(jh pre).1 ∘ (ih pre).1, (jh pre).2 ∘ (ih pre).2⟩

private theorem permL {Γ Γ' Δ : List Form} (h : Derives Γ Δ) (p : Γ.Perm Γ') : Derives Γ' Δ :=
  (perm p []).1 h

private theorem permR {Γ Δ Δ' : List Form} (h : Derives Γ Δ) (p : Δ.Perm Δ') : Derives Γ Δ' :=
  (perm p []).2 h

private noncomputable def identity (A : PForm) :
    Deriv true [ofPropositional A] [ofPropositional A] := by
  induction A with
  | atom i => exact .ax (wf (.atom i))
  | neg A ih => exact .negR (.exchL (Γ := []) (.negL (Δ := []) ih))
  | conj A B ih jh =>
    exact .conjL (.conjR (Δ := []) (.exchL (Γ := []) (.weakL (wf B) ih)) (.weakL (wf A) jh))
  | disj A B ih jh =>
    exact .disjR (Δ := []) (.disjL (.weakR (wf B) ih) (.exchR (Δ := []) (.weakR (wf A) jh)))
  | impl A B ih jh =>
    exact .implR (Δ := []) (.exchL (Γ := []) (.implL
      (.exchR (Δ := []) (.weakR (wf B) ih)) (.exchL (Γ := []) (.weakL (wf A) jh))))

private theorem shared {A : PForm} (Γ Δ : List PForm) :
    Derives (ofPropositional A :: Γ.map ofPropositional)
      (ofPropositional A :: Δ.map ofPropositional) := by
  have aux : Derives (ofPropositional A :: Γ.map ofPropositional) [ofPropositional A] := by
    induction Γ with
    | nil => exact ⟨identity A⟩
    | cons B _ ih => exact permL (Nonempty.map (.weakL (wf B) ·) ih) (.swap _ _ _)
  induction Δ with
  | nil => exact aux
  | cons B _ ih =>
    exact permR (Nonempty.map (.weakR (wf B) ·) ih)
      ((List.perm_append_singleton _ _).trans (.swap _ _ _))

private theorem embed {Γ Δ : List PForm} (h : LKSoundness.Deriv Γ Δ) :
    Derives (Γ.map ofPropositional) (Δ.map ofPropositional) := by
  induction h with
  | @ax Γ Δ A ha hb =>
    classical
    exact permR (permL (shared (A := A) (Γ.erase A) (Δ.erase A))
      ((List.perm_cons_erase ha).map _).symm) ((List.perm_cons_erase hb).map _).symm
  | exchL _ p ih => exact permL ih (p.map _)
  | exchR _ p ih => exact permR ih (p.map _)
  | weakL _ ih => exact Nonempty.map (.weakL (wf _) ·) ih
  | weakR _ ih => exact permR (Nonempty.map (.weakR (wf _) ·) ih) (List.perm_append_singleton _ _)
  | contrL _ ih => exact Nonempty.map Deriv.contrL ih
  | contrR _ ih =>
    exact permR (Nonempty.map Deriv.contrR (permR ih (List.perm_append_comm (l₁ := [_, _]))))
      (List.perm_append_singleton _ _)
  | cut _ _ ih jh =>
    exact Nonempty.map2 (Deriv.cut rfl) (permR ih (List.perm_append_singleton _ _).symm) jh
  | negL _ ih => exact Nonempty.map Deriv.negL (permR ih (List.perm_append_singleton _ _).symm)
  | negR _ ih => exact permR (Nonempty.map Deriv.negR ih) (List.perm_append_singleton _ _)
  | conjL _ ih => exact Nonempty.map Deriv.conjL ih
  | conjR _ _ ih jh =>
    exact permR (Nonempty.map2 Deriv.conjR (permR ih (List.perm_append_singleton _ _).symm)
      (permR jh (List.perm_append_singleton _ _).symm)) (List.perm_append_singleton _ _)
  | disjL _ _ ih jh => exact Nonempty.map2 Deriv.disjL ih jh
  | disjR _ ih =>
    exact permR (Nonempty.map Deriv.disjR (permR ih (List.perm_append_comm (l₁ := [_, _]))))
      (List.perm_append_singleton _ _)
  | implL _ _ ih jh =>
    exact Nonempty.map2 Deriv.implL (permR ih (List.perm_append_singleton _ _).symm) jh
  | implR _ ih =>
    exact permR (Nonempty.map Deriv.implR (permR ih (List.perm_append_singleton _ _).symm))
      (List.perm_append_singleton _ _)

private def erase : Form → PForm
  | @Formula.atom _ 0 p _ => .atom p
  | @Formula.atom _ (_ + 1) p _ => Empty.elim p
  | .neg A => .neg (erase A)
  | .conj A B => .conj (erase A) (erase B)
  | .disj A B => .disj (erase A) (erase B)
  | .impl A B => .impl (erase A) (erase B)
  | .all _ A | .ex _ A => erase A

private theorem erase_inst (A : Form) (x : ℕ) (t : propositionalLanguage.Term ℕ) :
    erase (A.instantiate x t) = erase A := by
  induction A with
  | @atom n p ts => cases n <;> rfl
  | all | ex => simp only [Formula.instantiate, erase]; split <;> first | rfl | assumption
  | _ => simp only [Formula.instantiate, erase, *]

private theorem project {Γ Δ : List Form} {c} (d : Deriv c Γ Δ) :
    LKSoundness.Deriv (Γ.map erase) (Δ.map erase) := by
  induction d <;> simp only [List.map_append, List.map_cons, List.map_nil, erase, erase_inst] at *
  case ax => exact .ax (List.mem_singleton_self _) (List.mem_singleton_self _)
  case exchL ih => exact .exchL ih ((List.Perm.swap _ _ _).append_left _)
  case exchR ih => exact .exchR ih ((List.Perm.swap _ _ _).append_left _)
  case contrL ih => exact .contrL ih
  case contrR ih =>
    exact .exchR (.contrR (.exchR ih List.perm_append_comm)) (List.perm_append_singleton _ _).symm
  case weakL ih => exact .weakL ih
  case weakR ih => exact .exchR (.weakR ih) (List.perm_append_singleton _ _).symm
  case cut ih jh => exact .cut (.exchR ih (List.perm_append_singleton _ _)) jh
  case negL ih => exact .negL (.exchR ih (List.perm_append_singleton _ _))
  case negR ih => exact .exchR (.negR ih) (List.perm_append_singleton _ _).symm
  case conjL ih => exact .conjL ih
  case conjR ih jh =>
    exact .exchR (.conjR (.exchR ih (List.perm_append_singleton _ _))
      (.exchR jh (List.perm_append_singleton _ _))) (List.perm_append_singleton _ _).symm
  case disjL ih jh => exact .disjL ih jh
  case disjR ih =>
    exact .exchR (.disjR (.exchR ih List.perm_append_comm)) (List.perm_append_singleton _ _).symm
  case implL ih jh => exact .implL (.exchR ih (List.perm_append_singleton _ _)) jh
  case implR ih =>
    exact .exchR (.implR (.exchR ih (List.perm_append_singleton _ _)))
      (List.perm_append_singleton _ _).symm
  all_goals assumption

/-- A propositional sequent is derivable in the propositional LK of `LKSoundness` exactly
when its translation by nullary predicates is derivable in first-order LK with cut. -/
theorem derives_ofPropositional_iff (Γ Δ : List PForm) :
    Derives (Γ.map ofPropositional) (Δ.map ofPropositional) ↔ LKSoundness.Deriv Γ Δ := by
  refine ⟨fun ⟨d⟩ ↦ ?_, embed⟩
  have left : erase ∘ ofPropositional = id := by
    funext A
    induction A <;> simp_all only [Function.comp_apply, ofPropositional, erase, id_eq]
  simpa only [List.map_map, left, List.map_id] using project d

end MathlibExt.Logic.FirstOrderLK
