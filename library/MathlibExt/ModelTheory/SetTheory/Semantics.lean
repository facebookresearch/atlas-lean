/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.SetTheory.Axioms

/-!
# Semantics of the material set axioms

The first-order sentences are checked against their ordinary membership
statements in arbitrary structures. No external well-foundedness or
transitivity of the universe is assumed.
-/

@[expose] public section

namespace FirstOrder.SetTheory

universe u
variable {M : Type u} [language.Structure M]

/-- Equality of two terms is equality of their values in the structure. -/
theorem realize_equal {n : ℕ} (x y : BoundedTerm n) (w : Empty → M) (v : Fin n → M) :
    (FirstOrder.Language.BoundedFormula.equal x y : BoundedFormula n).Realize w v ↔
      x.realize (Sum.elim w v) = y.realize (Sum.elim w v) := Iff.rfl

/-- The empty-set formula says exactly that its interpreted object has no members. -/
theorem realize_isEmpty {n : ℕ} (x : BoundedTerm n) (w : Empty → M) (v : Fin n → M) :
    (isEmpty x).Realize w v ↔
      ∀ z : M, ¬ Membership z (x.realize (Sum.elim w v)) := by
  simp only [isEmpty, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_not, realize_mem, realize_weakenTerm,
    bvar, FirstOrder.Language.Term.realize_var, Sum.elim_inr, Fin.snoc_last]

/-- The pair formula has exactly the two specified interpreted members. -/
theorem realize_isPair {n : ℕ} (x y p : BoundedTerm n) (w : Empty → M) (v : Fin n → M) :
    (isPair x y p).Realize w v ↔
      ∀ z : M, Membership z (p.realize (Sum.elim w v)) ↔
        z = x.realize (Sum.elim w v) ∨ z = y.realize (Sum.elim w v) := by
  simp only [isPair, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_iff, FirstOrder.Language.BoundedFormula.realize_sup,
    realize_equal, realize_mem, realize_weakenTerm,
    bvar, FirstOrder.Language.Term.realize_var, Sum.elim_inr, Fin.snoc_last]

/-- The relation p is the internally defined Kuratowski pair of x and y. -/
def IsOrderedPair (x y p : M) : Prop :=
  ∃ s t : M, (∀ z : M, Membership z s ↔ z = x ∨ z = x) ∧
    (∀ z : M, Membership z t ↔ z = x ∨ z = y) ∧
      ∀ z : M, Membership z p ↔ z = s ∨ z = t

/-- The ordered-pair formula realizes the internal Kuratowski definition. -/
theorem realize_isOrderedPair {n : ℕ} (x y p : BoundedTerm n) (w : Empty → M) (v : Fin n → M) :
    (isOrderedPair x y p).Realize w v ↔
      IsOrderedPair (x.realize (Sum.elim w v)) (y.realize (Sum.elim w v))
        (p.realize (Sum.elim w v)) := by
  simp only [isOrderedPair, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf, realize_isPair,
    realize_weakenTerm, bvar, FirstOrder.Language.Term.realize_var, Sum.elim_inr,
    Fin.snoc_castSucc, Fin.snoc_last, IsOrderedPair, and_assoc]

/-- Membership of an ordered pair is quantified over its internal set encoding. -/
theorem realize_orderedPairMem {n : ℕ} (x y c : BoundedTerm n) (w : Empty → M) (v : Fin n → M) :
    (orderedPairMem x y c).Realize w v ↔ ∃ p : M,
      IsOrderedPair (x.realize (Sum.elim w v)) (y.realize (Sum.elim w v)) p ∧
        Membership p (c.realize (Sum.elim w v)) := by
  simp only [orderedPairMem, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf, realize_isOrderedPair, realize_mem,
    realize_weakenTerm, bvar, FirstOrder.Language.Term.realize_var, Sum.elim_inr, Fin.snoc_last]

/-- The extensionality sentence describes the interpreted membership relation. -/
theorem realize_extensionality : M ⊨ extensionality ↔
    ∀ x y : M, (∀ z : M, Membership z x ↔ Membership z y) → x = y :=
  FirstOrder.Language.SetMembership.realize_extensionalitySentence M

/-- The empty-set sentence requires an object with no members. -/
theorem realize_emptySet : M ⊨ emptySet ↔ ∃ x : M, ∀ y : M, ¬ Membership y x :=
  FirstOrder.Language.SetMembership.realize_emptySentence M

/-- The pairing sentence requires a set with exactly the two prescribed members. -/
theorem realize_pairing : M ⊨ pairing ↔
    ∀ x y : M, ∃ p : M, ∀ z : M, Membership z p ↔ z = x ∨ z = y :=
  FirstOrder.Language.SetMembership.realize_pairingSentence M

/-- The union sentence describes membership through some member of the original set. -/
theorem realize_union : M ⊨ union ↔
    ∀ x : M, ∃ s : M, ∀ z : M, Membership z s ↔ ∃ y : M, Membership y x ∧ Membership z y :=
  FirstOrder.Language.SetMembership.realize_unionSentence M

/-- The power-set sentence describes exactly all internally included sets. -/
theorem realize_powerSet : M ⊨ powerSet ↔
    ∀ x : M, ∃ p : M, ∀ s : M, Membership s p ↔
      ∀ z : M, Membership z s → Membership z x :=
  FirstOrder.Language.SetMembership.realize_powersetSentence M

/-- Foundation is the internal regularity statement, without an external well-founded relation. -/
theorem realize_foundation : M ⊨ foundation ↔
    ∀ x : M, (∃ y : M, Membership y x) →
      ∃ y : M, Membership y x ∧ ∀ z : M, Membership z y → ¬ Membership z x := by
  simp [foundation, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_all, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf, FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_not, realize_mem, bvar, Fin.snoc]

/-- Infinity asks for an internally empty member and closure under the set successor operation. -/
theorem realize_infinity : M ⊨ infinity ↔ ∃ I e : M,
    ((∀ z : M, ¬ Membership z e) ∧ Membership e I) ∧
      ∀ x : M, Membership x I → ∃ s : M, Membership s I ∧
        ∀ z : M, Membership z s ↔ Membership z x ∨ z = x := by
  rw [infinity, FirstOrder.Language.SetMembership.realize_infinitySentence]
  simp only [Membership, membershipSymbol, FirstOrder.Language.SetMembership.memRel,
    and_comm, exists_and_right]

/-- Choice asserts exactly an internal graph with one selected member for every family element. -/
theorem realize_choice : M ⊨ choice ↔ ∀ a : M,
    (∀ x : M, Membership x a → ∃ y : M, Membership y x) →
      ∃ c : M, (∀ x : M, Membership x a → ∃ y : M,
        (Membership y x ∧ ∃ p : M, IsOrderedPair x y p ∧ Membership p c) ∧
          ∀ z : M, (Membership z x ∧ ∃ p : M, IsOrderedPair x z p ∧ Membership p c) → z = y) ∧
        ∀ p : M, Membership p c → ∃ x y : M,
          (Membership x a ∧ Membership y x) ∧ IsOrderedPair x y p := by
  simp [choice, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_ex, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_inf, FirstOrder.Language.BoundedFormula.realize_imp,
    realize_orderedPairMem, realize_isOrderedPair, realize_mem, realize_equal, bvar, Fin.snoc]


/-- A formula with no bound variables has the same meaning for every empty bound tuple. -/
theorem realize_formula_bound {α : Type*} (φ : language.Formula α) (v : α → M) (xs : Fin 0 → M) :
    FirstOrder.Language.BoundedFormula.Realize φ v xs ↔ φ.Realize v :=
  FirstOrder.Language.Formula.boundedFormula_realize_eq_realize φ v xs

/-- Parameter instantiation retains every parameter and the selected distinguished variable. -/
theorem realize_instantiateOne {n k : ℕ} (φ : language.Formula (Fin (n + 1)))
    (params : Fin n → Fin k) (x : Fin k) (w : Empty → M) (v : Fin k → M) :
    (instantiateOne φ params x).Realize w v ↔
      φ.Realize (Fin.lastCases (v x) (fun i => v (params i))) := by
  rw [instantiateOne, show w = (Empty.elim : Empty → M) from Subsingleton.elim _ _,
    FirstOrder.Language.SetMembership.realize_instantiateFormula]
  apply Iff.of_eq
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- Two-variable instantiation retains parameters and the ordered roles of x and y. -/
theorem realize_instantiateTwo {n k : ℕ} (φ : language.Formula (Fin (n + 2)))
    (params : Fin n → Fin k) (x y : Fin k) (w : Empty → M) (v : Fin k → M) :
    (instantiateTwo φ params x y).Realize w v ↔
      φ.Realize (Fin.lastCases (v y) (Fin.lastCases (v x) (fun i => v (params i)))) := by
  rw [instantiateTwo, show w = (Empty.elim : Empty → M) from Subsingleton.elim _ _,
    FirstOrder.Language.SetMembership.realize_instantiateFormula]
  apply Iff.of_eq
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

omit [language.Structure M] in
private theorem snoc_three_castAdd {n : ℕ} (v : Fin n → M) (a b c : M) (i : Fin n) :
    (Fin.snoc (Fin.snoc (Fin.snoc v a) b) c : Fin (n + 3) → M) (Fin.castAdd 3 i) = v i := by
  change (Fin.snoc (Fin.snoc (Fin.snoc v a) b) c : Fin (n + 3) → M)
    i.castSucc.castSucc.castSucc = v i
  simp

omit [language.Structure M] in
private theorem snoc_four_castAdd {n : ℕ} (v : Fin n → M) (a b c d : M) (i : Fin n) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) b) c) d : Fin (n + 4) → M)
      (Fin.castAdd 4 i) = v i := by
  change (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) b) c) d : Fin (n + 4) → M)
    i.castSucc.castSucc.castSucc.castSucc = v i
  simp

/-- Reindexing the existing separation predicate preserves all parameters and the element. -/
theorem realize_separation_relabel {n : ℕ} (φ : language.Formula (Fin (n + 1)))
    (params : Fin n → M) (x : M) :
    (FirstOrder.Language.Formula.relabel (separationVariables n).symm φ).Realize
      (Sum.elim params (fun _ => x)) ↔ φ.Realize (Fin.lastCases x params) := by
  rw [FirstOrder.Language.Formula.realize_relabel]
  apply Iff.of_eq
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := (separationVariables n).surjective i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    change params j = Fin.lastCases x params j.castSucc
    simp
  | inr j =>
    cases j
    change x = Fin.lastCases x params (Fin.last n)
    simp

/-- Reindexing the existing replacement predicate preserves parameters, input and output. -/
theorem realize_replacement_relabel {n : ℕ} (φ : language.Formula (Fin (n + 2)))
    (params : Fin n → M) (x y : M) :
    (FirstOrder.Language.Formula.relabel (replacementVariables n).symm φ).Realize
      (Sum.elim params ![x, y]) ↔
        φ.Realize (Fin.lastCases y (Fin.lastCases x params)) := by
  rw [FirstOrder.Language.Formula.realize_relabel]
  apply Iff.of_eq
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := (replacementVariables n).surjective i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    change params j = Fin.lastCases y (Fin.lastCases x params) j.castSucc.castSucc
    simp
  | inr j =>
    fin_cases j
    · change x = Fin.lastCases y (Fin.lastCases x params) (Fin.castSucc (Fin.last n))
      simp
    · change y = Fin.lastCases y (Fin.lastCases x params) (Fin.last (n + 1))
      simp

/-- Full separation retains its entire parameter tuple and arbitrary unbounded predicate. -/
theorem realize_separation (n : ℕ) (φ : language.Formula (Fin (n + 1))) :
    M ⊨ separation n φ ↔ ∀ params : Fin n → M, ∀ a : M, ∃ b : M,
      ∀ x : M, Membership x b ↔ Membership x a ∧ φ.Realize (Fin.lastCases x params) := by
  rw [separation, FirstOrder.Language.SetMembership.realize_separationSentence]
  simp only [realize_separation_relabel, Membership, membershipSymbol,
    FirstOrder.Language.SetMembership.memRel]

/-- Full replacement retains the predicate, its unique image variable, and every parameter. -/
theorem realize_replacement (n : ℕ) (φ : language.Formula (Fin (n + 2))) :
    M ⊨ replacement n φ ↔ ∀ params : Fin n → M, ∀ a : M,
      (∀ x : M, Membership x a → ∃! y : M,
        φ.Realize (Fin.lastCases y (Fin.lastCases x params))) →
      ∃ b : M, ∀ y : M, Membership y b ↔ ∃ x : M, Membership x a ∧
        φ.Realize (Fin.lastCases y (Fin.lastCases x params)) := by
  rw [replacement, FirstOrder.Language.SetMembership.realize_replacementSentence]
  simp only [realize_replacement_relabel, Membership, membershipSymbol,
    FirstOrder.Language.SetMembership.memRel, ExistsUnique]

/-- Witness-bounding collection keeps all parameters and bounds one witness for every member
of the source. It imposes no converse condition on members of the bounding set. -/
theorem realize_collection (n : ℕ) (φ : language.Formula (Fin (n + 2))) :
    M ⊨ collection n φ ↔ ∀ params : Fin n → M, ∀ a : M,
      (∀ x : M, Membership x a → ∃ y : M,
        φ.Realize (Fin.lastCases y (Fin.lastCases x params))) →
      ∃ b : M, ∀ x : M, Membership x a → ∃ y : M, Membership y b ∧
        φ.Realize (Fin.lastCases y (Fin.lastCases x params)) := by
  simp only [collection, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.BoundedFormula.realize_alls,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_imp, realize_mem, realize_instantiateTwo,
    bvar, FirstOrder.Language.Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, snoc_three_castAdd, snoc_four_castAdd]


end FirstOrder.SetTheory
