/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.FirstOrder.BoundedArithmetic
public import CSLibExt.Logics.FirstOrder.Parikh
import Mathlib.Tactic.FinCases

/-!
# Arithmetic bounds in models of Buss's basic axioms

The order, common bounds and majorants required for a term-generated cut follow from the
basic axioms in arbitrary models, not only in the standard natural numbers. To transfer an
induction axiom to an initial segment, apply induction in the ambient model to the bounded
formula $x\le c\to\varphi(x)$, with an additional parameter $c$ from the segment. This also
works for polynomial induction because $\lfloor x/2\rfloor\le x$.

## References

- [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*
  (§5.1, Theorem 5.1.1)][Krajicek1995BoundedArithmetic] (not read; unverified).
- [S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*
  (§III.2)][CookNguyen2010ProofComplexity] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Logic.FOL.BoundedArithmetic

open FirstOrder Language

variable {M : Type*} [BussLanguage.Structure M]

private abbrev bz : M := Structure.funMap (L := BussLanguage) BussFunctions.zero ![]
private abbrev bs (x : M) : M := Structure.funMap (L := BussLanguage) BussFunctions.succ ![x]
private abbrev bl (x : M) : M := Structure.funMap (L := BussLanguage) BussFunctions.length ![x]
private abbrev bh (x : M) : M := Structure.funMap (L := BussLanguage) BussFunctions.half ![x]
private abbrev ba (x y : M) : M := Structure.funMap (L := BussLanguage) BussFunctions.add ![x, y]
private abbrev bm (x y : M) : M := Structure.funMap (L := BussLanguage) BussFunctions.mul ![x, y]
private abbrev bsm (x y : M) : M := Structure.funMap (L := BussLanguage) BussFunctions.smash ![x, y]

section Evaluation

variable {β : Type*} (v : β → M) (x y : BussLanguage.Term β)

private theorem evalZero : (tZero : BussLanguage.Term β).realize v = bz := by
  exact congrArg (Structure.funMap (L := BussLanguage) BussFunctions.zero)
    (Subsingleton.elim _ _)

private theorem evalSucc : (tSucc x).realize v = bs (x.realize v) := Term.realize_functions_apply₁
private theorem evalLength : (tLength x).realize v = bl (x.realize v) :=
  Term.realize_functions_apply₁
private theorem evalHalf : (tHalf x).realize v = bh (x.realize v) := Term.realize_functions_apply₁
private theorem evalAdd : (tAdd x y).realize v = ba (x.realize v) (y.realize v) :=
  Term.realize_functions_apply₂
private theorem evalMul : (tMul x y).realize v = bm (x.realize v) (y.realize v) :=
  Term.realize_functions_apply₂
private theorem evalSmash : (tSmash x y).realize v = bsm (x.realize v) (y.realize v) :=
  Term.realize_functions_apply₂

end Evaluation

private structure BasicLaws (M : Type*) [BussLanguage.Structure M] [LE M] : Prop where
  neSucc (a : M) : a ≠ bs a
  zeroLeast (a : M) : bz ≤ a
  succLe {a b : M} : a ≤ b ∧ a ≠ b ↔ bs a ≤ b
  total (a b : M) : a ≤ b ∨ b ≤ a
  anti (a b : M) : a ≤ b ∧ b ≤ a → a = b
  trans (a b c : M) : a ≤ b ∧ b ≤ c → a ≤ c
  lengthDouble (a : M) : a ≠ bz → bl (bm (bs (bs bz)) a) = bs (bl a)
  lengthMono (a b : M) : a ≤ b → bl a ≤ bl b
  smashLength (a b : M) : bl (bsm a b) = bs (bm (bl a) (bl b))
  addAbove (a b : M) : a ≤ ba a b
  addComm (a b : M) : ba a b = ba b a
  addZero (a : M) : ba a bz = a
  addSucc (a b : M) : ba a (bs b) = bs (ba a b)
  addOrder (a : M) {b c : M} : ba a b ≤ ba a c ↔ b ≤ c
  mulZero (a : M) : bm a bz = bz
  mulSucc (a b : M) : bm a (bs b) = ba (bm a b) a
  mulComm (a b : M) : bm a b = bm b a
  mulOrder (a : M) {b c : M} : bs bz ≤ a → (bm a b ≤ bm a c ↔ b ≤ c)
  half {a b : M} : a = bh b ↔ bm (bs (bs bz)) a = b ∨ bs (bm (bs (bs bz)) a) = b

private theorem laws (M : Type*) [BussLanguage.Structure M] [LE M] [BussLanguage.OrderedStructure M]
    (h : M ⊨ BASIC) : BasicLaws M := by
  delta BASIC at h
  simp only [Theory.model_insert_iff, Theory.model_singleton_iff] at h
  obtain ⟨_, h₂, h₃, h₄, _, h₆, h₇, h₈, _, h₁₀, _, h₁₂, h₁₃, _, _, _, _, _, h₁₉, _, h₂₁, h₂₂,
    h₂₃, _, h₂₅, h₂₆, h₂₇, h₂₈, _, h₃₀, _, h₃₂⟩ := h
  simp only [Sentence.Realize, BoundedFormula.realize_alls] at *
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_iff, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual,
    Term.realize_le, evalZero, evalSucc, evalLength, evalHalf, evalAdd, evalMul, evalSmash,
    Function.comp_apply, Term.realize_var, Sum.elim_inr] at *
  exact ⟨fun a ↦ h₂ ![a], fun a ↦ h₃ ![a], fun {a b} ↦ h₄ ![a, b], fun a b ↦ h₆ ![b, a],
    fun a b ↦ h₇ ![a, b], fun a b c ↦ h₈ ![a, b, c], fun a ha ↦ (h₁₀ ![a] ha).1,
    fun a b ↦ h₁₂ ![a, b], fun a b ↦ h₁₃ ![a, b], fun a b ↦ h₁₉ ![a, b], fun a b ↦ h₂₁ ![a, b],
    fun a ↦ h₂₂ ![a], fun a b ↦ h₂₃ ![a, b], fun a {b c} ↦ h₂₅ ![a, b, c], fun a ↦ h₂₆ ![a],
    fun a b ↦ h₂₇ ![a, b], fun a b ↦ h₂₈ ![a, b], fun a {b c} ↦ h₃₀ ![a, b, c],
    fun {a b} ↦ h₃₂ ![a, b]⟩

/-- **Universality of the basic axioms.** Each sentence of Buss's basic theory is the universal
closure of a quantifier-free matrix. -/
private instance instBasicIsUniversal : Theory.IsUniversal BASIC where
  isUniversal_of_mem := by
    intro σ hσ
    delta BASIC at hσ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    all_goals
      repeat' apply BoundedFormula.IsUniversal.all
      apply BoundedFormula.IsUniversal.of_isQF
      repeat' first
        | apply BoundedFormula.IsQF.imp
        | exact BoundedFormula.IsQF.falsum
        | exact .of_isAtomic (.equal _ _)
        | exact .of_isAtomic (.rel _ _)

private theorem linear_model (h : M ⊨ BASIC) : M ⊨ BussLanguage.linearOrderTheory := by
  let instLE := BussLanguage.leOfStructure M
  have H := laws M h
  simp only [linearOrderTheory, partialOrderTheory, preorderTheory, Theory.model_insert_iff,
    Theory.model_singleton_iff, Relations.realize_total, Relations.realize_antisymmetric,
    Relations.realize_reflexive, Relations.realize_transitive]
  exact ⟨⟨H.total⟩, ⟨fun a b hab hba ↦ H.anti a b ⟨hab, hba⟩⟩,
    ⟨fun a ↦ (H.total a a).elim id id⟩, ⟨fun a b c hab hbc ↦ H.trans a b c ⟨hab, hbc⟩⟩⟩

section Estimates

variable [LinearOrder M]

private theorem step_eq (H : BasicLaws M) (a : M) : ba a (bs bz) = bs a := by
  rw [H.addSucc, H.addZero]

private theorem le_step (H : BasicLaws M) (a : M) : a ≤ bs a := step_eq H a ▸ H.addAbove a (bs bz)

private theorem add_mono (H : BasicLaws M) {a b c d : M} (hab : a ≤ b) (hcd : c ≤ d) :
    ba a c ≤ ba b d := by
  calc
    ba a c = ba c a := H.addComm ..
    _ ≤ ba c b := (H.addOrder _).mpr hab
    _ = ba b c := H.addComm ..
    _ ≤ ba b d := (H.addOrder _).mpr hcd

private theorem mul_mono_right (H : BasicLaws M) (a : M) {b c : M} (hbc : b ≤ c) :
    bm a b ≤ bm a c := by
  by_cases ha : a = bz
  · rw [ha, H.mulComm bz b, H.mulComm bz c, H.mulZero, H.mulZero]
  · exact (H.mulOrder a (H.succLe.mp ⟨H.zeroLeast a, Ne.symm ha⟩)).mpr hbc

private theorem mul_mono (H : BasicLaws M) {a b c d : M} (hab : a ≤ b) (hcd : c ≤ d) :
    bm a c ≤ bm b d := by
  calc
    bm a c = bm c a := H.mulComm ..
    _ ≤ bm c b := mul_mono_right H c hab
    _ = bm b c := H.mulComm ..
    _ ≤ bm b d := mul_mono_right H b hcd

private theorem double_eq (H : BasicLaws M) (a : M) : bm (bs (bs bz)) a = ba a a := by
  rw [H.mulComm, H.mulSucc, H.mulSucc, H.mulZero, H.addComm bz a, H.addZero]

private theorem half_le (H : BasicLaws M) (a : M) : bh a ≤ a := by
  have hd : bh a ≤ bm (bs (bs bz)) (bh a) := (double_eq H (bh a)).symm ▸ H.addAbove _ _
  rcases (H.half (b := a)).mp rfl with he | ho
  · exact hd.trans_eq he
  · exact (le_trans hd (le_step H _)).trans_eq ho

private theorem succ_mono (H : BasicLaws M) {a b : M} (hab : a ≤ b) : bs a ≤ bs b := by
  rw [← step_eq H a, ← step_eq H b]
  exact add_mono H hab le_rfl

private theorem smash_bound (H : BasicLaws M) {a b c d : M} (hac : a ≤ c) (hbd : b ≤ d) :
    bsm a b ≤ bm (bs (bs bz)) (bs (bsm c d)) := by
  let z := bsm c d
  have hlen : bl (bsm a b) ≤ bl z := by
    rw [H.smashLength, show bl z = bs (bm (bl c) (bl d)) from H.smashLength c d]
    exact succ_mono H (mul_mono H (H.lengthMono a c hac) (H.lengthMono b d hbd))
  have hpos : bs z ≠ bz := by
    intro hz
    exact (H.neSucc z) (le_antisymm (le_step H z) (hz ▸ H.zeroLeast z))
  apply le_of_not_gt
  intro hgt
  have hbad := H.lengthMono _ _ hgt.le
  rw [H.lengthDouble _ hpos] at hbad
  have hle : bs (bl (bs z)) ≤ bl (bs z) :=
    le_trans hbad (le_trans hlen (H.lengthMono _ _ (le_step H z)))
  exact (H.succLe.mpr hle).2 rfl

end Estimates

private def majorTerm : {r : ℕ} → BussFunctions r → BussLanguage.Term (Fin r)
  | _, .zero => tZero
  | _, .succ => tSucc (.var 0)
  | _, .length => tLength (.var 0)
  | _, .half => .var 0
  | _, .add => tAdd (.var 0) (.var 1)
  | _, .mul => tMul (.var 0) (.var 1)
  | _, .smash => tMul (tSucc (tSucc tZero)) (tSucc (tSmash (.var 0) (.var 1)))

private theorem majorTerm_spec [LinearOrder M] (H : BasicLaws M) {r : ℕ} (f : BussFunctions r)
    (a b : Fin r → M) (hab : ∀ i, a i ≤ b i) :
    Structure.funMap (L := BussLanguage) f a ≤ (majorTerm f).realize b := by
  cases f with
  | zero =>
    rw [Subsingleton.elim a (![] : Fin 0 → M), majorTerm, evalZero]
  | succ =>
    rw [majorTerm, evalSucc, Term.realize_var, show a = ![a 0] by ext i; fin_cases i; rfl]
    exact succ_mono H (hab 0)
  | length =>
    rw [majorTerm, evalLength, Term.realize_var, show a = ![a 0] by ext i; fin_cases i; rfl]
    exact H.lengthMono _ _ (hab 0)
  | half =>
    rw [majorTerm, Term.realize_var, show a = ![a 0] by ext i; fin_cases i; rfl]
    exact (half_le H _).trans (hab 0)
  | add =>
    rw [majorTerm, evalAdd, show a = ![a 0, a 1] by ext i; fin_cases i <;> rfl]
    exact add_mono H (hab 0) (hab 1)
  | mul =>
    rw [majorTerm, evalMul, show a = ![a 0, a 1] by ext i; fin_cases i <;> rfl]
    exact mul_mono H (hab 0) (hab 1)
  | smash =>
    simp only [majorTerm, evalMul, evalSucc, evalZero, evalSmash, Term.realize_var]
    rw [show a = ![a 0, a 1] by ext i; fin_cases i <;> rfl]
    exact smash_bound H (hab 0) (hab 1)

/-- **Bounds from Buss's basic axioms.** In every theory extending the basic axioms, addition
bounds either input, and every function symbol is majorized by a term in bounds on its inputs.
In particular, if $a\le c$ and $b\le d$, then $a\mathbin{\#}b\le 2S(c\mathbin{\#}d)$. -/
private theorem hasArithmeticBounds_of_BASIC {T : BussLanguage.Theory} (hT : BASIC ⊆ T) :
    T.HasArithmeticBounds where
  constant := ⟨BussFunctions.zero⟩
  preorder M := by
    have instLinear := linear_model (M.is_model.mono hT)
    infer_instance
  pair := by
    refine ⟨tAdd (.var 0) (.var 1), fun M a i ↦ ?_⟩
    let instLE := BussLanguage.leOfStructure M
    have H := laws M (M.is_model.mono hT)
    rw [evalAdd]
    fin_cases i
    · exact H.addAbove ..
    · rw [H.addComm]
      exact H.addAbove ..
  majorant f := by
    classical
    refine ⟨majorTerm f, fun M a b hab ↦ ?_⟩
    have h := M.is_model.mono hT
    have instLinear := linear_model h
    let instOrder := BussLanguage.linearOrderOfModels M
    exact majorTerm_spec (laws M h) f a b hab

/-- **The induction steps respect initial segments.** In a model of the basic axioms,
$x\le x+1$ and $\lfloor x/2\rfloor\le x$. -/
private theorem induction_step_bounds (h : M ⊨ BASIC) (a : M) :
    (BussLanguage.leOfStructure M).le a (ba a (bs bz)) ∧
      (BussLanguage.leOfStructure M).le (bh a) a := by
  classical
  have instLinear := linear_model h
  let instOrder := BussLanguage.linearOrderOfModels M
  have H := laws M h
  exact ⟨H.addAbove .., half_le H a⟩

section Localization

variable {α β : Type*} {n i : ℕ}

private theorem rename_qf (f : α → β) {φ : BussLanguage.BoundedFormula α n} (h : φ.IsQF) :
    (rename f φ).IsQF := by
  induction h with
  | falsum => exact .falsum
  | of_isAtomic h => cases h <;> exact .of_isAtomic (by constructor)
  | imp _ _ ih ih' => exact .imp ih ih'

private theorem rename_guard (f : α → β) (t : BussLanguage.Term (α ⊕ Fin n)) :
    rename f ((&(Fin.last n)).le (t.relabel (Sum.map id Fin.castSucc))) =
      (&(Fin.last n)).le ((renameTerm f t).relabel (Sum.map id Fin.castSucc)) := by
  unfold Term.le Relations.boundedFormula₂ Relations.boundedFormula
  rw [rename_rel]
  congr 1
  ext j
  fin_cases j
  · rfl
  · change (t.relabel _).relabel _ = (t.relabel _).relabel _
    rw [Term.relabel_relabel, Term.relabel_relabel]
    congr 1
    funext x
    cases x <;> rfl

private theorem rename_allLE (f : α → β) (t : BussLanguage.Term (α ⊕ Fin n))
    (φ : BussLanguage.BoundedFormula α (n + 1)) :
    rename f (boundedAll t φ) = boundedAll (renameTerm f t) (rename f φ) := by
  delta boundedAll
  simp only [rename_all, rename_imp, rename_guard]

private theorem rename_exLE (f : α → β) (t : BussLanguage.Term (α ⊕ Fin n))
    (φ : BussLanguage.BoundedFormula α (n + 1)) :
    rename f (boundedEx t φ) = boundedEx (renameTerm f t) (rename f φ) := by
  change (∼(∀' (∼(∼((rename f _ ⟹ ∼(rename f φ))))))) = _
  rw [rename_guard]
  rfl

private theorem rename_length (f : α → β) (t : BussLanguage.Term (α ⊕ Fin n)) :
    renameTerm f (tLength t) = tLength (renameTerm f t) := by
  change Term.func (L := BussLanguage) BussFunctions.length _ = Term.func _ _
  congr 1
  ext j
  fin_cases j
  rfl

private theorem sharp_local (f : α → β) {φ : BussLanguage.BoundedFormula α n}
    (h : IsSharplyBounded φ) : φ.IsTermBounded ∧ IsSharplyBounded (rename f φ) := by
  induction h with
  | of_isQF h => exact ⟨.of_isQF h, .of_isQF (rename_qf f h)⟩
  | imp _ _ ih₁ ih₂ => exact ⟨.imp ih₁.1 ih₂.1, .imp ih₁.2 ih₂.2⟩
  | sharpAll s _ ih =>
    rw [rename_allLE, rename_length]
    exact ⟨.allLE _ ih.1, .sharpAll _ ih.2⟩
  | sharpEx s _ ih =>
    rw [rename_exLE, rename_length]
    exact ⟨.exLE _ ih.1, .sharpEx _ ih.2⟩

private theorem sigma_local (f : α → β) {φ : BussLanguage.BoundedFormula α n} (h : IsSigmaB i φ) :
    φ.IsTermBounded ∧ IsSigmaB i (rename f φ) := by
  apply IsSigmaB.recOn (motive_1 := fun j _ θ _ ↦ θ.IsTermBounded ∧ IsSigmaB j (rename f θ))
    (motive_2 := fun j _ θ _ ↦ θ.IsTermBounded ∧ IsPiB j (rename f θ)) h
  · intro _ θ hθ
    obtain ⟨hb, hr⟩ := sharp_local f hθ
    exact ⟨hb, .of_isSharplyBounded hr⟩
  · exact fun _ ih ↦ ⟨ih.1, .of_isPiB ih.2⟩
  · intro _ _ t _ _ ih
    rw [rename_exLE]
    exact ⟨.exLE t ih.1, .ex _ ih.2⟩
  · intro _ _ s _ _ ih
    rw [rename_allLE, rename_length]
    exact ⟨.allLE _ ih.1, .sharpAll _ ih.2⟩
  · exact fun _ _ ih₁ ih₂ ↦ ⟨.imp ih₁.1 ih₂.1, .imp ih₁.2 ih₂.2⟩
  · intro _ θ hθ
    obtain ⟨hb, hr⟩ := sharp_local f hθ
    exact ⟨hb, .of_isSharplyBounded hr⟩
  · exact fun _ ih ↦ ⟨ih.1, .of_isSigmaB ih.2⟩
  · intro _ _ t _ _ ih
    rw [rename_allLE]
    exact ⟨.allLE t ih.1, .all _ ih.2⟩
  · intro _ _ s _ _ ih
    rw [rename_exLE, rename_length]
    exact ⟨.exLE _ ih.1, .sharpEx _ ih.2⟩
  · exact fun _ _ ih₁ ih₂ ↦ ⟨.imp ih₁.1 ih₂.1, .imp ih₁.2 ih₂.2⟩

private theorem qf_levels {φ : BussLanguage.BoundedFormula α n} (h : φ.IsQF) (j : ℕ) :
    IsSigmaB j φ ∧ IsPiB j φ := by
  induction j with
  | zero => exact ⟨.of_isSharplyBounded (.of_isQF h), .of_isSharplyBounded (.of_isQF h)⟩
  | succ j ih => exact ⟨.of_isPiB ih.2, .of_isSigmaB ih.1⟩

private def localized {k : ℕ} (φ : BussLanguage.BoundedFormula (Fin k) 1) :
    BussLanguage.BoundedFormula (Fin (k + 1)) 1 :=
  (&0).le (Term.var (Sum.inl (Fin.last k))) ⟹ rename Fin.castSucc φ

private theorem localized_sigma {k : ℕ} {φ : BussLanguage.BoundedFormula (Fin k) 1}
    (h : IsSigmaB i φ) : IsSigmaB i (localized φ) := by
  have hr := (sigma_local Fin.castSucc h).2
  have hq : ((&0).le (Term.var (Sum.inl (Fin.last k))) :
      BussLanguage.BoundedFormula (Fin (k + 1)) 1).IsQF := .of_isAtomic (.rel _ _)
  cases i with
  | zero =>
    cases hr with
    | of_isSharplyBounded h' => exact .of_isSharplyBounded (.imp (.of_isQF hq) h')
  | succ j => exact .imp (qf_levels hq _).2 hr

private theorem realize_localized [LE M] [BussLanguage.OrderedStructure M] {k : ℕ}
    {φ : BussLanguage.BoundedFormula (Fin k) 1} {v : Fin k → M} {c a : M} :
    (localized φ).Realize (Fin.snoc v c) (fun _ ↦ a) ↔ a ≤ c → φ.Realize v (fun _ ↦ a) := by
  simp only [localized, BoundedFormula.realize_imp, Term.realize_le, Function.comp_apply,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, realize_rename,
    Fin.snoc_comp_castSucc]

private theorem realize_subst_one {k : ℕ} {φ : BussLanguage.BoundedFormula (Fin k) 1}
    {s : BussLanguage.Term (Fin k ⊕ Fin 1)} {v : Fin k → M} {a : M} :
    (substBoundFormula s φ).Realize v (fun _ ↦ a) ↔
      φ.Realize v (fun _ ↦ s.realize (Sum.elim v fun _ ↦ a)) := by
  rw [realize_substBoundFormula]
  apply Iff.of_eq
  apply congrArg (φ.Realize v)
  funext j
  rw [Fin.fin_one_eq_zero j, Function.update_self]

private theorem ind_iff {k : ℕ} {φ : BussLanguage.BoundedFormula (Fin k) 1} :
    M ⊨ indAxiom φ ↔ ∀ v : Fin k → M, φ.Realize v (fun _ ↦ bz) ∧
      (∀ a, φ.Realize v (fun _ ↦ a) → φ.Realize v (fun _ ↦ ba a (bs bz))) →
      ∀ a, φ.Realize v (fun _ ↦ a) := by
  delta indAxiom
  simp only [Sentence.Realize, BoundedFormula.realize_alls,
    Formula.realize_relabel_sumInr,
    Formula.realize_imp, Formula.realize_inf, realize_instantiate_formula, realize_all_formula,
    BoundedFormula.realize_imp, realize_subst_one, evalZero, evalSucc, evalAdd, Function.comp_apply,
    Term.realize_var, Sum.elim_inr]
  rfl

private theorem pind_iff {k : ℕ} {φ : BussLanguage.BoundedFormula (Fin k) 1} :
    M ⊨ pindAxiom φ ↔ ∀ v : Fin k → M, φ.Realize v (fun _ ↦ bz) ∧
      (∀ a, φ.Realize v (fun _ ↦ bh a) → φ.Realize v (fun _ ↦ a)) →
      ∀ a, φ.Realize v (fun _ ↦ a) := by
  delta pindAxiom
  simp only [Sentence.Realize, BoundedFormula.realize_alls,
    Formula.realize_relabel_sumInr,
    Formula.realize_imp, Formula.realize_inf, realize_instantiate_formula, realize_all_formula,
    BoundedFormula.realize_imp, realize_subst_one, evalZero, evalHalf, Function.comp_apply,
    Term.realize_var, Sum.elim_inr]
  rfl

private theorem coe_zero (S : BussLanguage.Substructure M) : ((bz : S) : M) = bz := by
  simpa only [evalZero] using
    (realize_term_substructure (S := S) (default : Empty → S) tZero).symm

private theorem coe_step (S : BussLanguage.Substructure M) (a : S) :
    ((ba a (bs bz) : S) : M) = ba (a : M) (bs bz) := by
  simpa only [evalAdd, evalSucc, evalZero, Term.realize_var, Function.comp_apply] using
    (realize_term_substructure (S := S) (fun _ : Unit ↦ a)
      (tAdd (.var ()) (tSucc tZero))).symm

private theorem coe_half (S : BussLanguage.Substructure M) (a : S) :
    ((bh a : S) : M) = bh (a : M) := by
  simpa only [evalHalf, Term.realize_var, Function.comp_apply] using
    (realize_term_substructure (S := S) (fun _ : Unit ↦ a) (tHalf (.var ()))).symm

private theorem cut_ind {k : ℕ} {φ : BussLanguage.BoundedFormula (Fin k) 1} (hφ : IsSigmaB i φ)
    (hB : M ⊨ BASIC) (hM : M ⊨ indAxiom (localized φ)) (S : BussLanguage.Substructure M)
    (hS : @IsLowerSet M (BussLanguage.leOfStructure M) (S : Set M)) : S ⊨ indAxiom φ := by
  classical
  have instLinear := linear_model hB
  let instOrder := BussLanguage.linearOrderOfModels M
  apply ind_iff.mpr
  rintro v ⟨hz, hs⟩ c
  let w := Subtype.val ∘ v
  have habs (b : S) : (φ.Realize w fun _ ↦ (b : M)) ↔ φ.Realize v (fun _ ↦ b) :=
    (sigma_local id hφ).1.realize_initialSegment hS (v := v) (xs := fun _ ↦ b)
  have hi := ind_iff.mp hM (Fin.snoc w (c : M))
  simp only [realize_localized] at hi
  apply (habs c).mp
  apply hi _ c le_rfl
  constructor
  · intro _
    rw [← coe_zero S]
    exact (habs bz).mpr hz
  · intro x hx hxc
    have hxle := (induction_step_bounds hB x).1.trans hxc
    let b : S := ⟨x, hS hxle c.property⟩
    have hnext := (habs (ba b (bs bz))).mpr (hs b ((habs b).mp (hx hxle)))
    simpa only [coe_step] using hnext

private theorem cut_pind {k : ℕ} {φ : BussLanguage.BoundedFormula (Fin k) 1} (hφ : IsSigmaB i φ)
    (hB : M ⊨ BASIC) (hM : M ⊨ pindAxiom (localized φ)) (S : BussLanguage.Substructure M)
    (hS : @IsLowerSet M (BussLanguage.leOfStructure M) (S : Set M)) : S ⊨ pindAxiom φ := by
  classical
  have instLinear := linear_model hB
  let instOrder := BussLanguage.linearOrderOfModels M
  apply pind_iff.mpr
  rintro v ⟨hz, hs⟩ c
  let w := Subtype.val ∘ v
  have habs (b : S) : (φ.Realize w fun _ ↦ (b : M)) ↔ φ.Realize v (fun _ ↦ b) :=
    (sigma_local id hφ).1.realize_initialSegment hS (v := v) (xs := fun _ ↦ b)
  have hi := pind_iff.mp hM (Fin.snoc w (c : M))
  simp only [realize_localized] at hi
  apply (habs c).mp
  apply hi _ c le_rfl
  constructor
  · intro _
    rw [← coe_zero S]
    exact (habs bz).mpr hz
  · intro x hx hxc
    let b : S := ⟨x, hS hxc c.property⟩
    apply (habs b).mpr
    apply hs b
    apply (habs (bh b)).mp
    rw [coe_half]
    exact hx ((induction_step_bounds hB x).2.trans hxc)

end Localization

private theorem cut_s2i (i : ℕ) [hM : M ⊨ S2i i] (S : BussLanguage.Substructure M)
    (hS : @IsLowerSet M (BussLanguage.leOfStructure M) (S : Set M)) : S ⊨ S2i i := by
  have hB : M ⊨ BASIC := hM.mono Set.subset_union_left
  have hbasic : S ⊨ BASIC := inferInstance
  refine hbasic.union ⟨?_⟩
  rintro _ ⟨k, φ, hφ, rfl⟩
  exact cut_pind hφ hB ((S2i i).realize_sentence_of_mem
    (Or.inr ⟨k + 1, localized φ, localized_sigma hφ, rfl⟩)) S hS

private theorem cut_t2i (i : ℕ) [hM : M ⊨ T2i i] (S : BussLanguage.Substructure M)
    (hS : @IsLowerSet M (BussLanguage.leOfStructure M) (S : Set M)) : S ⊨ T2i i := by
  have hB : M ⊨ BASIC := hM.mono Set.subset_union_left
  have hbasic : S ⊨ BASIC := inferInstance
  refine hbasic.union ⟨?_⟩
  rintro _ ⟨k, φ, hφ, rfl⟩
  exact cut_ind hφ hB ((T2i i).realize_sentence_of_mem
    (Or.inr ⟨k + 1, localized φ, localized_sigma hφ, rfl⟩)) S hS

private theorem buss_bound {T : BussLanguage.Theory} (hB : BASIC ⊆ T)
    (hc : ∀ (M : T.ModelType.{0, 0, 0}) (S : BussLanguage.Substructure M),
      @IsLowerSet M (BussLanguage.leOfStructure M) (S : Set M) → S ⊨ T)
    {k : ℕ} {φ : BussLanguage.BoundedFormula (Fin k) 1} (hφ : φ.IsTermBounded)
    (h : ProvesClosure T φ.ex) : ∃ t, ProvesClosure T (φ.existsLETerm t) := by
  obtain ⟨t, ht⟩ := Theory.exists_term_bound_of_initialSegments (hasArithmeticBounds_of_BASIC hB)
    hc hφ (provesClosure_iff_models.mp h)
  exact ⟨t, provesClosure_iff_models.mpr ht⟩

/-- **Parikh's theorem for polynomial induction.** For every $i\ge 0$, if $S_2^i$ proves that a
bounded formula has a witness for every input, one term bounds a witness provably in $S_2^i$. -/
theorem parikh_S2i (i : ℕ) {k : ℕ} {φ : BussLanguage.BoundedFormula (Fin k) 1}
    (hφ : φ.IsTermBounded) (h : ProvesClosure (S2i i) φ.ex) :
    ∃ t, ProvesClosure (S2i i) (φ.existsLETerm t) :=
  buss_bound (T := S2i i) Set.subset_union_left (fun M ↦ @cut_s2i M _ i M.is_model) hφ h

/-- **Parikh's theorem for ordinary bounded induction.** For every $i\ge 0$, if $T_2^i$ proves
that a bounded formula has a witness for every input, one term bounds a witness provably in
$T_2^i$. -/
theorem parikh_T2i (i : ℕ) {k : ℕ} {φ : BussLanguage.BoundedFormula (Fin k) 1}
    (hφ : φ.IsTermBounded) (h : ProvesClosure (T2i i) φ.ex) :
    ∃ t, ProvesClosure (T2i i) (φ.existsLETerm t) :=
  buss_bound (T := T2i i) Set.subset_union_left (fun M ↦ @cut_t2i M _ i M.is_model) hφ h

/-- **Parikh's theorem for the union of Buss's fragments.** If $S_2$ proves that a bounded
formula has a witness for every input, one term bounds a witness provably in $S_2$. -/
theorem parikh_S2 {k : ℕ} {φ : BussLanguage.BoundedFormula (Fin k) 1} (hφ : φ.IsTermBounded)
    (h : ProvesClosure S2 φ.ex) : ∃ t, ProvesClosure S2 (φ.existsLETerm t) := by
  apply buss_bound (Set.Subset.trans (Set.subset_union_left (t := PIND (IsSigmaB 0)))
    (Set.subset_iUnion S2i 0)) _ hφ h
  intro M S hS
  constructor
  intro σ hσ
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hσ
  have hM := M.is_model.mono (Set.subset_iUnion S2i i)
  have hcut := cut_s2i i S hS
  exact (S2i i).realize_sentence_of_mem hi

end Cslib.Logic.FOL.BoundedArithmetic
