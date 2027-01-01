/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.ThreeValuedParaconsistent
public import MathlibExt.Logic.FormalInconsistency

/-!
# Paraconsistency of Pac and formal inconsistency of LFI1

The logic Pac is paraconsistent, agrees with classical logic on negation-free sequents, and has
no bottom particle, no finite trivial theory and no definable negation that is explosive, so it
is not a logic of formal inconsistency. LFI1 is a logic of formal inconsistency. Disjunctive
syllogism fails in LP and Pac, as it must in every paraconsistent consequence relation with
disjunction introduction.

## References

* [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§§2.3, 2.4 and
  3.3)][carnielli2005taxonomy] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Logic.ThreeValuedParaconsistent

open FirstOrder MathlibExt.Logic.FormalInconsistency NMatrix

variable {α : Type*}

/-! ### Properties of Pac -/

private theorem eval_positive_iff (x : ℕ → Fin 3)
    (t : (positiveLanguage (language PacSymbol) PacSymbol.neg).Term ℕ) :
    eval pacTable x ((positiveInclusion (L := language PacSymbol) PacSymbol.neg).onTerm t) ∈
        ({1, 2} : Set (Fin 3)) ↔
      eval classicalTable (fun i => decide (x i ≠ 0))
        ((positiveInclusion (L := language PacSymbol) PacSymbol.neg).onTerm t) = true := by
  induction t with
  | var i =>
    change x i ∈ ({1, 2} : Set (Fin 3)) ↔ decide (x i ≠ 0) = true
    generalize x i = a
    revert a
    decide
  | func s xs ih =>
    obtain ⟨s, hs, -⟩ := s
    cases s with
    | neg => exact absurd rfl hs
    | conj =>
      refine Iff.trans ?_ (((ih 0).and (ih 1)).trans (Bool.and_eq_true _ _ ▸ Iff.rfl))
      exact (by decide : ∀ a b : Fin 3, min a b ∈ ({1, 2} : Set (Fin 3)) ↔
        a ∈ ({1, 2} : Set (Fin 3)) ∧ b ∈ ({1, 2} : Set (Fin 3))) _ _
    | disj =>
      refine Iff.trans ?_ (((ih 0).or (ih 1)).trans (Bool.or_eq_true _ _ ▸ Iff.rfl))
      exact (by decide : ∀ a b : Fin 3, max a b ∈ ({1, 2} : Set (Fin 3)) ↔
        a ∈ ({1, 2} : Set (Fin 3)) ∨ b ∈ ({1, 2} : Set (Fin 3))) _ _
    | imp =>
      refine Iff.trans ?_ ((imp_congr (ih 0) (ih 1)).trans ?_)
      · exact (by decide : ∀ a b : Fin 3, (if a = 0 then 2 else b) ∈ ({1, 2} : Set (Fin 3)) ↔
          (a ∈ ({1, 2} : Set (Fin 3)) → b ∈ ({1, 2} : Set (Fin 3)))) _ _
      · exact (by decide : ∀ a b : Bool, (a = true → b = true) ↔ (!a || b) = true) _ _

/-- Pac and classical logic have the same consequences among negation-free sequents; in
particular, Pac validates all of positive classical logic. The connectives of a negation-free
formula are `∧`, `∨` and `→`, and the variables are indexed by `ℕ`.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
theorem pac_positivelyPreserving : PositivelyPreserving (L := language PacSymbol)
    (B := language PacSymbol) PacSymbol.neg pac.Entails PacSymbol.neg classical.Entails none
    (Language.LEquiv.refl _) := by
  intro Γ q
  have hid : (Language.LEquiv.refl (positiveLanguage (language PacSymbol)
      PacSymbol.neg)).onTerm (α := ℕ) = Equiv.refl _ := by
    ext t
    exact congrFun Language.LHom.id_onTerm t
  rw [hid]
  refine ofFunctions_entails_iff.trans (Iff.trans ?_ ofFunctions_entails_iff.symm)
  simp only [Set.forall_mem_image, Set.mem_singleton_iff, Function.comp_apply, Equiv.refl_apply]
  constructor
  · intro h b hΓ
    have hb : (fun i => decide ((if b i then 2 else 0 : Fin 3) ≠ 0)) = b := by
      funext i
      cases b i <;> rfl
    have he := eval_positive_iff fun i => if b i then 2 else 0
    rw [hb] at he
    exact (he q).1 (h _ fun p hp => (he p).2 (hΓ hp))
  · exact fun h x hΓ => (eval_positive_iff x q).2
      (h _ fun p hp => (eval_positive_iff x p).1 (hΓ hp))

/-- Every formula of Pac has the value `½` when all of its variables have the value `½`: so every
truth function definable in Pac returns `½` when all its arguments are `½`.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
theorem eval_pacTable_eq_one [DecidableEq α] {x : α → Fin 3} {t : Formula PacSymbol α}
    (h : ∀ i ∈ t.varFinset, x i = 1) : eval pacTable x t = 1 := by
  induction t with
  | var i => exact h i (by simp [Language.Term.varFinset])
  | func s xs ih =>
    have ih' : (fun i => eval pacTable x (xs i)) = fun _ => 1 := funext fun i =>
      ih i fun j hj => h j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩)
    change pacTable s _ = 1
    rw [ih']
    cases s <;> decide

private theorem not_trivial_of_eval {S : ℕ → Type} {op : ∀ {n : ℕ}, S n → (Fin n → Fin 3) → Fin 3}
    {Γ : Set (Formula S α)} (x : α → Fin 3)
    (h : ∀ p ∈ Γ, eval op x p ∈ ({1, 2} : Set (Fin 3))) {i : α} (hi : x i = 0) :
    ¬ TrivialTheory (ofFunctions {1, 2} op).Entails Γ := by
  intro ht
  have := ofFunctions_entails_iff.mp (ht (.var i)) x h
  simp [eval, hi] at this

/-- Pac is not finitely trivializable: over the variables indexed by `ℕ`, no finite set of formulas
entails every formula.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§§2.3 and
2.4)][carnielli2005taxonomy] (not read; unverified). -/
theorem pac_not_finitelyTrivializable :
    ¬ FinitelyTrivializable (F := Formula PacSymbol ℕ) pac.Entails := by
  rintro ⟨Γ, hΓ, ht⟩
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (hΓ.toFinset.biUnion fun p => p.varFinset)
  refine not_trivial_of_eval (fun j => if j = i then 0 else 1) (fun p hp => ?_)
    (ite_eq_left rfl) ht
  refine .inl (eval_pacTable_eq_one fun j hj => ite_eq_right ?_)
  rintro rfl
  exact hi (Finset.mem_biUnion.mpr ⟨p, hΓ.mem_toFinset.mpr hp, hj⟩)

/-- Pac is not explosive at any formula: over the variables indexed by `ℕ`, for no formula `a` do
`a` and `¬a` together entail every formula.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
theorem pac_not_trivial_of_contradiction (a : Formula PacSymbol ℕ) :
    ¬ TrivialTheory pac.Entails {a, .func PacSymbol.neg ![a]} := fun h =>
  pac_not_finitelyTrivializable ⟨_, Set.toFinite _, h⟩

/-- Pac is paraconsistent: some contradictory theory does not entail every formula.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
theorem pac_paraconsistent : Paraconsistent (F := Formula PacSymbol ℕ) pac.Entails
    fun a => .func PacSymbol.neg ![a] :=
  ⟨_, ⟨.var 0, fun _ _ h => h _ (by simp), fun _ _ h => h _ (by simp)⟩,
    pac_not_trivial_of_contradiction (.var 0)⟩

/-- Pac has no bottom particle: over the variables indexed by `ℕ`, no formula `c` is such that
every set of formulas containing `c` entails every formula.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§§2.3 and
2.4)][carnielli2005taxonomy] (not read; unverified). -/
theorem pac_not_isBottomParticle (c : Formula PacSymbol ℕ) :
    ¬ IsBottomParticle pac.Entails c := fun h =>
  pac_not_finitelyTrivializable ⟨_, Set.toFinite _, h ∅⟩

/-- No unary connective definable in Pac has the properties of classical negation: whatever the
formula `s` in one variable, and whatever the formula `a`, the set of `a` and `s(a)` does not
entail every formula, whereas `a` and its classical negation do.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
theorem pac_not_trivial_of_definable_negation (s : Formula PacSymbol Unit)
    (a : Formula PacSymbol ℕ) :
    ¬ TrivialTheory pac.Entails {a, s.subst fun _ => a} := fun h =>
  pac_not_finitelyTrivializable ⟨_, Set.toFinite _, h⟩

private theorem eval_subst {S : ℕ → Type} {β V : Type*} (op : ∀ {n : ℕ}, S n → (Fin n → V) → V)
    (x : β → V) (g : α → Formula S β) (t : Formula S α) :
    eval op x (t.subst g) = eval op (fun i => eval op x (g i)) t := by
  induction t with
  | var => rfl
  | func s xs ih => exact congrArg (op s) (funext ih)

/-- Pac is not a logic of formal inconsistency: no set `Δ` of formulas in one variable, finite or
infinite, makes every theory gently explosive.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
theorem pac_not_isLFI (Δ : Set (Formula PacSymbol Unit)) :
    ¬ IsLFI (L := language PacSymbol) PacSymbol.neg pac.Entails Δ := by
  intro h
  refine not_trivial_of_eval (fun j => if j = 1 then 0 else 1) ?_ (ite_eq_left rfl)
    ((h.2 ∅).2 (.var 0))
  rintro p (rfl | rfl | hp | ⟨s, -, rfl⟩)
  · exact .inl rfl
  · exact .inl rfl
  · exact hp.elim
  · exact .inl ((eval_subst _ _ _ _).trans (eval_pacTable_eq_one fun _ _ => rfl))

/-! ### LFI1 -/

/-- In LFI1, `∘a`, `a` and `¬a` never all have designated values: this is the sense in which `∘a`
expresses the consistency of `a`.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
theorem lfi1_not_all_designated {f : Formula LFI1Symbol α → Fin 3} (hf : lfi1.IsValuation f)
    (a : Formula LFI1Symbol α) :
    ¬ (f (.func .circ ![a]) ∈ lfi1.designated ∧ f a ∈ lfi1.designated ∧
      f (.func (.pac .neg) ![a]) ∈ lfi1.designated) := by
  have h₁ : f (.func .circ ![a]) = if f a = 1 then 0 else 2 := hf .circ ![a]
  have h₂ : f (.func (.pac .neg) ![a]) = (f a).rev := hf (.pac .neg) ![a]
  rw [h₁, h₂]
  change ¬ ((if f a = 1 then (0 : Fin 3) else 2) ∈ ({1, 2} : Set (Fin 3)) ∧
    f a ∈ ({1, 2} : Set (Fin 3)) ∧ (f a).rev ∈ ({1, 2} : Set (Fin 3)))
  generalize f a = b
  revert b
  decide

/-- LFI1 is a logic of formal inconsistency, with the consistency of `a` expressed by `∘a`:
unrestricted explosion fails, and every theory is gently explosive for the single schema `∘x`.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2.4)][carnielli2005taxonomy]
(not read; unverified). -/
theorem lfi1_isLFI : IsLFI (L := language LFI1Symbol) (.pac .neg) lfi1.Entails
    {.func LFI1Symbol.circ ![.var ()]} := by
  have hs (a : Formula LFI1Symbol ℕ) : schemaInstances (L := language LFI1Symbol)
      {.func LFI1Symbol.circ ![.var ()]} a = {.func LFI1Symbol.circ ![a]} := by
    refine Set.image_singleton.trans (congrArg _ (congrArg
      (Language.Term.func (L := language LFI1Symbol) LFI1Symbol.circ) (funext fun i => ?_)))
    rw [Subsingleton.elim i 0]
    rfl
  refine ⟨fun h => ?_, fun Γ => ⟨⟨.var 0, ?_, ?_⟩, fun a b f hf hΓ => ?_⟩⟩
  · refine not_trivial_of_eval (fun j => if j = 1 then 0 else 1) ?_ (ite_eq_left rfl) (h ∅ (.var 0))
    rintro p (rfl | rfl | hp)
    exacts [.inl rfl, .inl rfl, hp.elim]
  · rw [hs]
    refine not_trivial_of_eval (fun j => if j = 1 then 0 else 2) ?_ (ite_eq_left rfl)
    rintro p (rfl | rfl)
    exacts [.inr rfl, .inr rfl]
  · rw [hs]
    refine not_trivial_of_eval (fun _ => 0) ?_ (i := 0) rfl
    rintro p (rfl | rfl)
    exacts [.inr rfl, .inr rfl]
  · rw [hs] at hΓ
    exact (lfi1_not_all_designated hf a
      ⟨hΓ _ (.inr (.inr (.inr rfl))), hΓ _ (.inl rfl), hΓ _ (.inr (.inl rfl))⟩).elim

/-! ### Disjunctive syllogism -/

/-- Disjunctive syllogism fails in Pac: for distinct variables `i` and `j`, the formulas `i` and
`¬i ∨ j` do not entail `j`. -/
theorem pac_not_disjunctiveSyllogism {i j : α} (h : i ≠ j) :
    ¬ pac.Entails {.var i, .func .disj ![.func .neg ![.var i], .var j]} (.var j) := by
  classical
  intro he
  have hj := ofFunctions_entails_iff.mp he (fun k => if k = i then 1 else 0) (by
    rintro p (rfl | rfl) <;> refine .inl ?_
    · exact ite_eq_left rfl
    · change max (Fin.rev (if i = i then 1 else 0)) (if j = i then (1 : Fin 3) else 0) = 1
      rw [ite_eq_left rfl, ite_eq_right h.symm]
      rfl)
  simp [eval, h.symm] at hj

/-- Disjunctive syllogism fails in LP: for distinct variables `i` and `j`, the formulas `i` and
`¬i ∨ j` do not entail `j`. -/
theorem lp_not_disjunctiveSyllogism {i j : α} (h : i ≠ j) :
    ¬ lp.Entails {.var i, .func .disj ![.func .neg ![.var i], .var j]} (.var j) := by
  classical
  intro he
  have hj := ofFunctions_entails_iff.mp he (fun k => if k = i then 1 else 0) (by
    rintro p (rfl | rfl) <;> refine .inl ?_
    · exact ite_eq_left rfl
    · change max (Fin.rev (if i = i then 1 else 0)) (if j = i then (1 : Fin 3) else 0) = 1
      rw [ite_eq_left rfl, ite_eq_right h.symm]
      rfl)
  simp [eval, h.symm] at hj

/-- Disjunctive syllogism fails in every paraconsistent consequence relation with disjunction
introduction, in particular in every paraconsistent extension of positive classical or
intuitionistic logic. Suppose that from `Δ ⊢ a` and `Γ ∪ {a} ⊢ b` one may infer `Δ ∪ Γ ⊢ b`, and
that `Γ ⊢ a` gives `Γ ⊢ a ∨ b`. If `a` and `¬a ∨ b` entail `b` for all `a` and `b`, then every
theory that derives some formula and its negation derives every formula.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§3.3, Theorem
3.19)][carnielli2005taxonomy] (not read; unverified). -/
theorem not_paraconsistent_of_disjunctiveSyllogism {F : Type*} {entails : Set F → F → Prop}
    {neg : F → F} {disj : F → F → F}
    (contextualCut : ∀ (Γ Δ : Set F) (a b : F),
      entails Δ a → entails (insert a Γ) b → entails (Δ ∪ Γ) b)
    (disjIntro : ∀ (Γ : Set F) (a b : F), entails Γ a → entails Γ (disj a b))
    (disjunctiveSyllogism : ∀ a b : F, entails {a, disj (neg a) b} b) :
    ¬ Paraconsistent entails neg := by
  rintro ⟨Γ, ⟨a, ha, hna⟩, hn⟩
  refine hn fun b => ?_
  have h₁ := contextualCut {disj (neg a) b} Γ a b ha (disjunctiveSyllogism a b)
  have h₂ : entails (insert (disj (neg a) b) Γ) b := by simpa using h₁
  simpa using contextualCut Γ Γ _ b (disjIntro Γ (neg a) b hna) h₂

end Cslib.Logic.ThreeValuedParaconsistent
