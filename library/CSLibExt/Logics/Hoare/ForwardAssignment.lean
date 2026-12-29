/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.Syntax
public import Mathlib.Basic.Rel

/-!
# Strongest postcondition of first-order assignment

The relational image of the stores satisfying a formula under an assignment is defined by
an existential formula with a fresh variable for the old value.
-/

public section

namespace Cslib.StrongestPostcondition

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Function

/-- **Forward assignment with an old-value witness.** In a first-order structure with domain
$D$, let $P$ be a formula, $e$ a term and $z$ a variable distinct from $x$ and free in neither
$P$ nor $e$. A store $t$ lies in the image of the stores satisfying $P$ under the assignment
that updates only $x$ to the initial value of $e$ if and only if $t$ satisfies
$\exists z.\,(P[z/x] \land x=e[z/x])$. Both renamings change only free occurrences of $x$.

Source: Frank Pfenning, *Weakest Preconditions and Strongest Postconditions*, CMU 15-414,
lecture 11 (2022), §5, pp. L11.7–L11.8 and §6, pp. L11.8–L11.9 (not read; unverified). -/
theorem sp_assign {L : Language} {α D : Type*} [DecidableEq α] [L.Structure D]
    (P : L.Formula α) (e : L.Term α) (x z : α) (hxz : x ≠ z)
    (hP : z ∉ P.freeVarFinset) (he : z ∉ e.varFinset) (t : α → D) :
    let ρ := update id x z
    let bindZ : α → α ⊕ Fin 1 := update Sum.inl z (Sum.inr 0)
    t ∈ SetRel.image (graph fun s : α → D ↦ update s x (e.realize s)) {s | P.Realize s} ↔
      Formula.Realize ((rename ρ P ⊓ (Term.var (Sum.inl x)).bdEqual
        (renameTerm ρ (e.relabel Sum.inl))).relabel bindZ).ex t := by
  intro ρ bindZ
  -- Restoring the old value recovers precisely the possible predecessor stores.
  refine Iff.trans (b := ∃ a : D, P.Realize (update t x a) ∧
    t x = e.realize (update t x a)) ?_ ?_
  · simp only [SetRel.mem_image, Set.mem_ofPred_eq, mem_graph]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s x, by simpa only [update_idem, update_eq_self] using hs,
        by rw [update_self, update_idem, update_eq_self]⟩
    · rintro ⟨a, ha, hval⟩
      exact ⟨update t x a, ha, by rw [← hval, update_idem, update_eq_self]⟩
  rw [Formula.Realize, BoundedFormula.realize_ex]
  refine exists_congr fun a ↦ ?_
  -- Binding z gives the valuation t[z ↦ a].
  rw [BoundedFormula.realize_relabel, show bindZ = update Sum.inl z (Sum.inr 0) from rfl,
    comp_update, Sum.elim_comp_inl]
  have hsnoc : (Fin.snoc (default : Fin 0 → D) a : Fin 1 → D) = fun _ ↦ a := by
    funext i
    rw [show i = Fin.last 0 from Fin.fin_one_eq_zero i, Fin.snoc_last]
  rw [hsnoc, Subsingleton.elim ((fun _ : Fin 1 ↦ a) ∘ Fin.natAdd 1 : Fin 0 → D) default]
  simp only [Sum.elim_inr, comp_apply,
    BoundedFormula.realize_inf, realize_rename, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inl, update_of_ne hxz, renameTerm, Term.realize_relabel,
    Sum.elim_comp_map, comp_id, Sum.elim_comp_inl]
  have agree (y : α) (hy : y ≠ z) : (update t z a ∘ ρ) y = update t x a y := by
    by_cases h : y = x
    · simp [h, ρ]
    · simp [ρ, h, hy]
  have ht : e.realize (update t z a ∘ ρ) = e.realize (update t x a) :=
    (Term.realize_restrictVar (t := e) (f := id) (v := fun y ↦ (update t z a ∘ ρ) y)
      (update t z a ∘ ρ) (fun _ ↦ rfl)).symm.trans
    (Term.realize_restrictVar (update t x a) (fun y ↦ agree y (fun h ↦ he (h ▸ y.2))))
  rw [ht]
  exact and_congr (realize_congr (φ := P) (v := update t z a ∘ ρ) (v' := update t x a)
    (fun y hy ↦ agree y (fun h ↦ hP (h ▸ hy))) default).symm Iff.rfl

end Cslib.StrongestPostcondition
