/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.GodelNumbering
import Mathlib.Logic.Godel.GodelBetaFunction
import Mathlib.ModelTheory.Definability

/-!
# Tarski's undefinability of truth

No unary arithmetic formula agrees with truth in the standard model on every sentence code.

## References

- [A. Tarski, *Der Wahrheitsbegriff in den formalisierten Sprachen*
  (pp. 261–405)][tarski1936wahrheit] (not read; unverified)
- [H. B. Enderton, *A Mathematical Introduction to Logic* (§3.5)][enderton2001logic]
  (not read; unverified)
- [G. S. Boolos, J. P. Burgess and R. C. Jeffrey, *Computability and Logic*
  (§17.1)][boolos2007computability]
-/

namespace Cslib.Logic.TarskiWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL
open Cslib.Logic.ChurchWanted Arithmetic

private abbrev DefSet {α : Type} (p : (α → ℕ) → Prop) :=
  (∅ : Set ℕ).Definable ArithmeticLanguage {v | p v}

private abbrev DefFun {α : Type} (f : (α → ℕ) → ℕ) :=
  (∅ : Set ℕ).DefinableFun ArithmeticLanguage f

variable {α : Type} {f g : (α → ℕ) → ℕ}

private theorem defConst (n : ℕ) : DefFun (fun _ : α → ℕ ↦ n) := by
  have h := (Term.definableFun_realize (M := ℕ) ((numeral n).relabel (Empty.elim : Empty → α)))
  simpa only [Term.realize_relabel, realize_numeral] using h

private theorem defAdd (hf : DefFun f) (hg : DefFun g) : DefFun (fun v ↦ f v + g v) := by
  let h := Set.DefinableFun.fun_symbol (L := ArithmeticLanguage) (M := ℕ) ArithmeticFunctions.add
  exact h.comp (g := fun v ↦ ![f v, g v]) (by simp [Set.DefinableMap, hf, hg])

private theorem defMul (hf : DefFun f) (hg : DefFun g) : DefFun (fun v ↦ f v * g v) := by
  let h := Set.DefinableFun.fun_symbol (L := ArithmeticLanguage) (M := ℕ) ArithmeticFunctions.mul
  exact h.comp (g := fun v ↦ ![f v, g v]) (by simp [Set.DefinableMap, hf, hg])

private theorem defReindex {β : Type} (hf : DefFun f) (s : α → β) : DefFun (fun v ↦ f (v ∘ s)) :=
  Set.Definable.preimage_comp (Option.map s) hf

-- Project out one fresh coordinate, named `none`.
private theorem defExists {p : (α → ℕ) → ℕ → Prop}
    (hp : DefSet (fun v : Option α → ℕ ↦ p (v ∘ some) (v none))) :
    DefSet (fun v ↦ ∃ n, p v n) := by
  let s : Option α → α ⊕ Unit := fun o ↦ o.elim (.inr ()) Sum.inl
  have h := (hp.preimage_comp s).exists_of_finite
  convert h using 1
  ext v
  change (∃ n, p v n) ↔ ∃ u : Unit → ℕ, p _ _
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨fun _ ↦ n, hn⟩, fun ⟨u, hu⟩ ↦ ⟨u (), hu⟩⟩

private theorem defForall {p : (α → ℕ) → ℕ → Prop}
    (hp : DefSet (fun v : Option α → ℕ ↦ p (v ∘ some) (v none))) :
    DefSet (fun v ↦ ∀ n, p v n) := by
  have h := (defExists (p := fun v n ↦ ¬ p v n) hp.compl).compl
  convert h using 1
  ext v
  exact Classical.not_exists_not.symm

private theorem defLt (hf : DefFun f) (hg : DefFun g) : DefSet (fun v ↦ f v < g v) := by
  have hk := defAdd (ArithmeticLanguage.definableFun_var (M := ℕ) (none : Option α)) (defConst 1)
  have h := defExists (p := fun v k ↦ f v + (k + 1) = g v)
    ((defAdd (defReindex hf some) hk).ofPred_eq (defReindex hg some))
  convert h using 1
  ext v
  change f v < g v ↔ ∃ k, f v + (k + 1) = g v
  exact ⟨fun h ↦ ⟨g v - f v - 1, by omega⟩, fun ⟨k, hk⟩ ↦ by omega⟩

private theorem defPair (hf : DefFun f) (hg : DefFun g) : DefFun (fun v ↦ Nat.pair (f v) (g v)) :=
  (defAdd (defMul hg hg) hf).ite (defLt hf hg) (defAdd (defAdd (defMul hf hf) hf) hg)

-- The remainder is characterized by a strict bound and a quotient witness.
private theorem defRemSucc (hf : DefFun f) (hg : DefFun g) :
    DefFun (fun v ↦ f v % (g v + 1)) := by
  let m (w : Option α → ℕ) := g (w ∘ some) + 1
  have hm : DefFun m := defAdd (defReindex hg some) (defConst 1)
  have hr := ArithmeticLanguage.definableFun_var (M := ℕ) (none : Option α)
  have hx := defReindex hf some
  have hq := defExists (p := fun w q ↦ w none + m w * q = f (w ∘ some))
    ((defAdd (defReindex hr some) (defMul (defReindex hm some)
      (ArithmeticLanguage.definableFun_var none))).ofPred_eq (defReindex hx some))
  change (∅ : Set ℕ).Definable ArithmeticLanguage _
  convert (defLt hr hm).inter hq using 1
  ext w
  change f (w ∘ some) % m w = w none ↔ w none < m w ∧ ∃ q, w none + m w * q = f (w ∘ some)
  constructor
  · intro heq
    rw [← heq]
    exact ⟨Nat.mod_lt _ (Nat.zero_lt_succ _), _, Nat.mod_add_div _ _⟩
  · rintro ⟨hlt, q, hq⟩
    rw [← hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

-- We only need to quote a numeral in the guard of a one-variable formula.
private def guardNumeral (n : ℕ) : ArithmeticLanguage.Term (Empty ⊕ Fin 1) :=
  (numeral n).relabel Sum.inl

private def numCode (n : ℕ) := codeTerm (guardNumeral n)

private def succCode (t : ℕ) := Nat.pair 2 (Nat.pair 1 (Nat.pair 0 t))

private theorem numCode_succ (n : ℕ) : numCode (n + 1) = succCode (numCode n) := by
  rfl

private def entry (a b i : ℕ) := a % ((i + 1) * b + 1)

-- A pair of beta parameters records all numeral codes through the requested index.
private theorem numCode_iff (n r : ℕ) : numCode n = r ↔ ∃ a b,
    entry a b 0 = numCode 0 ∧ entry a b n = r ∧
    ∀ i < n, entry a b (i + 1) = succCode (entry a b i) := by
  constructor
  · rintro rfl
    let l := List.ofFn (fun i : Fin (n + 1) ↦ numCode i.val)
    let c := Nat.unbeta l
    have h (i : ℕ) (hi : i ≤ n) : entry c.unpair.1 c.unpair.2 i = numCode i := by
      have hlen : i < l.length := by simpa [l] using Nat.lt_succ_of_le hi
      calc
        _ = l[i] := Nat.beta_unbeta_coe l ⟨i, hlen⟩
        _ = numCode i := by simp only [l, List.getElem_ofFn]
    exact ⟨_, _, h 0 (Nat.zero_le _), h n le_rfl, fun i hi ↦ by
      rw [h (i + 1) hi, h i hi.le, numCode_succ]⟩
  · rintro ⟨a, b, h0, hr, hs⟩
    have h (i : ℕ) (hi : i ≤ n) : entry a b i = numCode i := by
      induction i with
      | zero => exact h0
      | succ i ih => rw [hs i hi, ih (Nat.le_of_succ_le hi), numCode_succ]
    exact (h n le_rfl).symm.trans hr

private theorem defEntry {a b i : (α → ℕ) → ℕ} (ha : DefFun a) (hb : DefFun b) (hi : DefFun i) :
    DefFun (fun v ↦ entry (a v) (b v) (i v)) :=
  defRemSucc ha (defMul (defAdd hi (defConst 1)) hb)

private theorem defSuccCode (hf : DefFun f) : DefFun (fun v ↦ succCode (f v)) :=
  defPair (defConst 2) (defPair (defConst 1) (defPair (defConst 0) hf))

private theorem defAnd {p q : (α → ℕ) → Prop} (hp : DefSet p) (hq : DefSet q) :
    DefSet (fun v ↦ p v ∧ q v) := hp.inter hq

private theorem defImp {p q : (α → ℕ) → Prop} (hp : DefSet p) (hq : DefSet q) :
    DefSet (fun v ↦ p v → q v) := hp.himp hq

private theorem defNumCode (i : α) : DefFun (fun v ↦ numCode (v i)) := by
  change DefSet (fun w : Option α → ℕ ↦ numCode (w (some i)) = w none)
  simp_rw [numCode_iff]
  apply defExists
  apply defExists
  refine defAnd ?_ (defAnd ?_ (defForall (defImp ?_ ?_)))
  · apply Set.DefinableFun.ofPred_eq (defEntry _ _ (defConst 0)) (defConst (numCode 0)) <;>
      exact ArithmeticLanguage.definableFun_var _
  · apply Set.DefinableFun.ofPred_eq (defEntry _ _ _) <;>
      exact ArithmeticLanguage.definableFun_var _
  · apply defLt <;> exact ArithmeticLanguage.definableFun_var _
  · apply Set.DefinableFun.ofPred_eq (defEntry _ _ (defAdd _ (defConst 1)))
      (defSuccCode (defEntry _ _ _)) <;> exact ArithmeticLanguage.definableFun_var _

-- Guarding a formula, instead of substituting through it, leaves its code intact as a subtree.
private def diagonal (φ : ArithmeticLanguage.BoundedFormula Empty 1) :
    ArithmeticLanguage.Sentence :=
  ((eqF (bvar 0) (guardNumeral (codeFormula φ))).imp φ).all

private def diagCode (n : ℕ) :=
  let guardCode := Nat.pair 1 (Nat.pair (codeTerm (bvar (0 : Fin 1))) (numCode n))
  Nat.pair 3 (Nat.pair 2 (Nat.pair guardCode n))

private theorem code_diagonal (φ : ArithmeticLanguage.BoundedFormula Empty 1) :
    codeSentence (diagonal φ) = diagCode (codeFormula φ) := rfl

private theorem defDiagCode (i : α) : DefFun (fun v ↦ diagCode (v i)) := by
  have hvar := defConst (α := α) (codeTerm (bvar (0 : Fin 1)))
  have hguard := defPair (defConst 1) (defPair hvar (defNumCode i))
  exact defPair (defConst 3) (defPair (defConst 2)
    (defPair hguard (ArithmeticLanguage.definableFun_var i)))

private theorem realize_diagonal (φ : ArithmeticLanguage.BoundedFormula Empty 1) :
    (ℕ ⊨ diagonal φ) ↔ φ.Realize Empty.elim (fun _ ↦ codeFormula φ) := by
  rw [sentence_realize_iff, diagonal, realize_all_formula]
  simp only [BoundedFormula.realize_imp]
  change (∀ a : ℕ, a = (guardNumeral (codeFormula φ)).realize _ → _) ↔ _
  simp only [guardNumeral, Term.realize_relabel, realize_numeral, forall_eq]

private theorem defRealize (τ : ArithmeticLanguage.BoundedFormula Empty 1) :
    DefSet (fun v : Fin 1 → ℕ ↦ τ.Realize Empty.elim v) := by
  apply Set.empty_definable_iff.mpr
  refine ⟨τ.toFormula.relabel (Sum.elim Empty.elim id), ?_⟩
  ext v
  change τ.Realize Empty.elim v ↔ Formula.Realize _ v
  rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
  exact iff_of_eq (congrArg (fun e ↦ τ.Realize e v) (Subsingleton.elim _ _))

private theorem exists_liar (τ : ArithmeticLanguage.BoundedFormula Empty 1) :
    ∃ σ : ArithmeticLanguage.Sentence, (ℕ ⊨ σ) ↔
      ¬ τ.Realize Empty.elim (fun _ ↦ codeSentence σ) := by
  have h : DefSet (fun v : Fin 1 → ℕ ↦ ¬ τ.Realize Empty.elim (fun _ ↦ diagCode (v 0))) :=
    (defRealize τ).compl.preimage_map (F := fun v _ ↦ diagCode (v 0)) (fun _ ↦ defDiagCode 0)
  obtain ⟨θ, hθ⟩ := Set.empty_definable_iff.mp h
  let φ : ArithmeticLanguage.BoundedFormula Empty 1 := BoundedFormula.relabel Sum.inr θ
  refine ⟨diagonal φ, (realize_diagonal φ).trans ?_⟩
  rw [code_diagonal, Formula.realize_relabel_sumInr]
  exact (Set.ext_iff.mp hθ (fun _ ↦ codeFormula φ)).symm

private theorem realize_instance (τ : ArithmeticLanguage.BoundedFormula Empty 1) (n : ℕ) :
    (ℕ ⊨ instantiate (numeral n) τ) ↔ τ.Realize Empty.elim (fun _ ↦ n) := by
  rw [sentence_realize_iff, realize_instantiate_formula, realize_numeral]

/-- Tarski's undefinability of truth: no formula `τ` with one free variable defines
truth for arithmetic sentences in the standard model `ℕ`, in the semantic sense that
`τ(⌜σ⌝)` holds in `ℕ` exactly when `σ` holds in `ℕ`, for every sentence `σ`. This is
the standard statement: a merely proof-theoretic version (PA proves every
biconditional `τ(⌜σ⌝) ↔ σ`) would not exclude a semantic truth predicate whose
biconditionals happen not to be provable in PA, so the semantic condition is the
one stated here.
The coding `⌜·⌝` is the concrete effective Gödel numbering
`Cslib.Logic.ChurchWanted.codeSentence` (pairing numbering with disjoint constructor
tags, primitive-recursive and computably decodable by unpairing), not an arbitrary
injective code: injectivity alone does not supply the effective substitution and
diagonal properties the proof needs. The proof goes through the diagonal lemma for
this coding to a liar sentence; the diagonal lemma is the missing step, not
formalized here.
Source: A. Tarski, "Der Wahrheitsbegriff in den formalisierten Sprachen", Studia
Philosophica 1 (1936), 261-405; see also H. Enderton, A Mathematical Introduction to
Logic, 2nd ed., Academic Press, 2001, §3.5, and G. Boolos, J. Burgess, R. Jeffrey,
Computability and Logic, 5th ed., Cambridge University Press, 2007, Chapter 19. -/
public theorem tarski_undefinability_of_truth
    (τ : ArithmeticLanguage.BoundedFormula Empty 1) :
    ¬ ∀ σ : ArithmeticLanguage.Sentence,
      ((ℕ ⊨ instantiate
        (Arithmetic.numeral (Cslib.Logic.ChurchWanted.codeSentence σ)) τ) ↔ (ℕ ⊨ σ)) := by
  intro h
  obtain ⟨σ, hσ⟩ := exists_liar τ
  have ht := (realize_instance τ (codeSentence σ)).symm.trans (h σ)
  exact iff_not_self (ht.trans hσ)

end Cslib.Logic.TarskiWanted
