/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.VerificationCommandWeakestPreconditions

/-!
# Soundness of verification conditions

The syntactic weakest precondition of a loop-free verification command characterizes safe
partial correctness. In particular, validity of the verification condition is equivalent to
safety of the assumption/body/assertion harness in every store.
-/

public section

namespace Cslib.ProgramLogic.VerificationCommands

open FirstOrder FirstOrder.Language

variable {L : Language} {Var : Type*} [DecidableEq Var] [L.Structure ℤ]

/-- **Realization of an assignment's weakest precondition.** The substituted postcondition holds
in a store exactly when the original postcondition holds after updating the destination variable
with the value of the term in the original store. Substitution leaves bound variables unchanged.

Source: derived here from the assignment step in
[Valid verification conditions guarantee safe execution](https://github.com/facebookresearch/atlas-lean/blob/ee221ec2e8518dd062588f732b464a35f18be256/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/validity.md#L32).
The proof instantiates Mathlib's `FirstOrder.Language.BoundedFormula.realize_subst`.
The roadmap credits Frank Pfenning, *Weakest Preconditions and Strongest Postconditions*, §3,
for capture-avoiding assignment substitution. -/
theorem realize_wp_assign (x : Var) (e : L.Term Var) (Q : L.Formula Var) (s : Store Var) :
    (wp (.assign x e) Q).Realize s ↔ Q.Realize (Function.update s x (e.realize s)) := by
  rw [wp_assign]
  simp only [Formula.Realize, BoundedFormula.realize_subst]
  have h : (fun y => (Function.update Term.var x e y).realize s) =
      Function.update s x (e.realize s) := by
    funext y
    by_cases hy : y = x
    · subst y
      simp
    · simp [Function.update_of_ne hy]
  rw [h]

private theorem correct_seq (E : ExecutionSemantics L Var) (C D : Command L Var)
    (s : Store Var) (Q : Store Var → Prop) :
    E.correct (.seq C D) s Q ↔ E.correct C s (fun m => E.correct D m Q) := by
  simp only [E.correct_iff, E.safe_iff, E.seq_iff, reduceCtorEq,
    or_false, and_false, and_true]
  constructor
  · rintro ⟨hsafe, hpost⟩
    refine ⟨fun hfail => hsafe (.inr hfail), fun m hm => ⟨?_, ?_⟩⟩
    · exact fun hd => hsafe (.inl ⟨m, hm, hd⟩)
    · exact fun t ht => hpost t ⟨m, hm, ht⟩
  · rintro ⟨hsafe, hpost⟩
    refine ⟨?_, ?_⟩
    · rintro (⟨m, hm, hd⟩ | hf)
      · exact (hpost m hm).1 hd
      · exact hsafe hf
    · rintro t ⟨m, hm, ht⟩
      exact (hpost m hm).2 t ht

/-- **Weakest preconditions characterize safe partial correctness.** At an integer store, the
first-order weakest precondition for a loop-free verification command and postcondition holds
exactly when no execution fails and every successful final store satisfies the postcondition.
An infeasible path imposes no postcondition and need not have a successful alternative.

Source: derived here by the structural induction in
[Valid verification conditions guarantee safe execution](https://github.com/facebookresearch/atlas-lean/blob/ee221ec2e8518dd062588f732b464a35f18be256/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/validity.md#L28-L32). -/
theorem realize_wp_iff_correct (E : ExecutionSemantics L Var) (C : Command L Var)
    (Q : L.Formula Var) (s : Store Var) :
    (wp C Q).Realize s ↔ E.correct C s Q.Realize := by
  induction C generalizing Q s with
  | assign x e =>
    rw [realize_wp_assign]
    simp [E.correct_iff, E.safe_iff, E.assign_iff]
  | havoc x =>
    rw [realize_wp_havoc]
    simp only [E.correct_iff, E.safe_iff, E.havoc_iff, reduceCtorEq, exists_false,
      not_false_eq_true, true_and, Outcome.ok.injEq]
    exact ⟨fun h t ⟨n, ht⟩ => ht.symm ▸ h n, fun h n => h _ ⟨n, rfl⟩⟩
  | assert B =>
    rw [wp_assert, Formula.realize_inf]
    simp only [E.correct_iff, E.safe_iff, E.assert_iff, reduceCtorEq, and_false, false_or,
      and_true, or_false, Outcome.ok.injEq, not_not]
    exact ⟨fun ⟨hb, hq⟩ => ⟨hb, fun t ⟨_, ht⟩ => ht.symm ▸ hq⟩,
      fun ⟨hb, hq⟩ => ⟨hb, hq s ⟨hb, rfl⟩⟩⟩
  | assume B =>
    rw [wp_assume, Formula.realize_imp]
    simp only [E.correct_iff, E.safe_iff, E.assume_iff, reduceCtorEq, and_false, or_false,
      not_false_eq_true, true_and, Outcome.ok.injEq]
    exact ⟨fun h t ⟨hb, ht⟩ => ht.symm ▸ h hb, fun h hb => h s ⟨hb, rfl⟩⟩
  | seq C D ihC ihD =>
    rw [wp_seq, ihC, correct_seq]
    simp only [E.correct_iff, ihD]
  | choice C D ihC ihD =>
    rw [wp_choice, Formula.realize_inf, ihC, ihD]
    simp only [E.correct_iff, E.safe_iff, E.choice_iff]
    constructor
    · rintro ⟨⟨hc, hpc⟩, ⟨hd, hpd⟩⟩
      exact ⟨fun hf => hf.elim hc hd, fun t h => h.elim (hpc t) (hpd t)⟩
    · rintro ⟨hsafe, hpost⟩
      exact ⟨⟨fun h => hsafe (.inl h), fun t h => hpost t (.inl h)⟩,
        ⟨fun h => hsafe (.inr h), fun t h => hpost t (.inr h)⟩⟩

/-- **Valid verification conditions guarantee safe execution.** If the implication from the
precondition to the weakest precondition holds in every integer store, then from every store
satisfying the precondition no execution fails, and every successful final store satisfies the
postcondition. A discarded path has no postcondition obligation.

Source: as stated on the repository page
[Valid verification conditions guarantee safe execution](https://github.com/facebookresearch/atlas-lean/blob/ee221ec2e8518dd062588f732b464a35f18be256/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/validity.md#L3-L9),
which credits Peter Müller, *Building Deductive Program Verifiers*, §§2.1–2.2
(not read; unverified). -/
theorem safe_of_valid_wp (E : ExecutionSemantics L Var) (C : Command L Var)
    (P Q : L.Formula Var) (hvalid : ∀ s : Store Var, (P.imp (wp C Q)).Realize s) :
    ∀ s : Store Var, P.Realize s →
      ¬ E.exec C s .fail ∧ ∀ t : Store Var, E.exec C s (.ok t) → Q.Realize t := by
  intro s hP
  have hc := (realize_wp_iff_correct E C Q s).mp (Formula.realize_imp.mp (hvalid s) hP)
  obtain ⟨hs, hq⟩ := (E.correct_iff C s Q.Realize).mp hc
  exact ⟨(E.safe_iff C s).mp hs, hq⟩

/-- **Validity is equivalent to safety of the verification harness.** The verification condition
$P \Rightarrow W(C,Q)$ holds in every integer store if and only if no execution of
`assume P; C; assert Q` fails from any store. Infeasible paths impose no obligation.

Source: derived here from the harness described in
[Valid verification conditions guarantee safe execution](https://github.com/facebookresearch/atlas-lean/blob/ee221ec2e8518dd062588f732b464a35f18be256/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/validity.md#L11). -/
theorem valid_wp_iff_safe_harness (E : ExecutionSemantics L Var) (C : Command L Var)
    (P Q : L.Formula Var) :
    (∀ s : Store Var, (P.imp (wp C Q)).Realize s) ↔
      ∀ s : Store Var, E.safe (.seq (.assume P) (.seq C (.assert Q))) s := by
  have hpost (s : Store Var) : (wp C (Q ⊓ ⊤)).Realize s ↔ (wp C Q).Realize s := by
    rw [realize_wp_iff_correct, realize_wp_iff_correct, E.correct_iff, E.correct_iff]
    simp only [Formula.realize_inf, Formula.realize_top, and_true]
  constructor
  · intro hv s
    refine ((E.correct_iff _ _ _).mp ((realize_wp_iff_correct E _ (⊤ : L.Formula Var) s).mp ?_)).1
    simp only [wp_seq, wp_assume, wp_assert, Formula.realize_imp]
    exact fun hP => (hpost s).mpr (Formula.realize_imp.mp (hv s) hP)
  · intro hs s
    have htop : E.correct (.seq (.assume P) (.seq C (.assert Q))) s
        (⊤ : L.Formula Var).Realize :=
      (E.correct_iff _ _ _).mpr ⟨hs s, fun _ _ => Formula.realize_top.mpr trivial⟩
    have hwp := (realize_wp_iff_correct E _ _ s).mpr htop
    simp only [wp_seq, wp_assume, wp_assert, Formula.realize_imp] at hwp
    exact Formula.realize_imp.mpr fun hP => (hpost s).mp (hwp hP)

end Cslib.ProgramLogic.VerificationCommands
