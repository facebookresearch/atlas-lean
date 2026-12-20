/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.Arithmetic
public import CSLibExt.Logics.FirstOrder.Consistency
import MathlibExt.Computability.RE
import Mathlib.Computability.Halting
import Mathlib.Logic.Godel.GodelBetaFunction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Gödel's first incompleteness theorem for Peano arithmetic

The existential conclusion does not require naming a particular fixed point. In the standard
model, Gödel's β-function codes the finite traces of primitive recursion, so an arithmetic
formula can express the graph of the universal partial-recursive evaluator. If every true
sentence were provable, PA proofs of negated instances of the halting formula would recognize
the complement of the halting set.

To make this last step effective for the actual calculus, encode terms and formulas as postfix
words. A numerical proof certificate first establishes that its words have the required variable
bounds and syntactic sorts. It then checks the seven arithmetic axioms, parameterized induction,
and the eight natural-deduction rules. The stack decoder and substitution identities connect this
word checker to derivability with free variables in `ℕ`.

Source: K. Gödel, "Über formal unentscheidbare Sätze der Principia Mathematica und
verwandter Systeme I", Monatshefte für Mathematik und Physik 38 (1931), 173-198; see also
H. Enderton, A Mathematical Introduction to Logic, 2nd ed., Academic Press, 2001, §3.5, and
G. Boolos, J. Burgess, R. Jeffrey, Computability and Logic, 5th ed., Cambridge University
Press, 2007, Chapter 17.
-/

@[expose] public section

namespace Cslib.Logic.GodelFirstWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

/-- PA provability over the infinite free-variable type `ℕ`: PA's sentences, embedded
as formulas over `ℕ` by `Formula.relabel Empty.elim`, prove a sentence relabeled the
same way. Stating provability over the sentence type itself (`Provable PATheory`) would
instantiate the calculus's free-variable type as `Empty`, and `Derivable.allI` needs an
eigenvariable of that type, so universal introduction would be unavailable and the
relation would not be PA provability. The relabeled form is the repository's standard
provability for theories (`Completeness.lean`, `Provable.models`,
`provable_iff_models`), and it is sound and complete for semantic consequence over
`PATheory`. -/
abbrev PAProvable (σ : ArithmeticLanguage.Sentence) : Prop :=
  Provable (Formula.relabel (Empty.elim : Empty → ℕ) '' Arithmetic.PATheory)
    (Formula.relabel (Empty.elim : Empty → ℕ) σ)

/-- PA consistency, as `¬ PAProvable ⊥`: PA does not prove falsity (in the relabeled
calculus above). -/
abbrev PAConsistent : Prop := ¬ PAProvable ⊥

private theorem pa_sound {σ : ArithmeticLanguage.Sentence} (h : PAProvable σ) : ℕ ⊨ σ := by
  obtain ⟨Γ, hΓ, hd⟩ := h
  let v : ℕ → ℕ := id
  have hh : (σ.relabel (Empty.elim : Empty → ℕ)).Realize v := hd.sound v (by
    intro ψ hp
    obtain ⟨τ, ht, rfl⟩ := hΓ ψ hp
    rw [Formula.realize_relabel, Subsingleton.elim (v ∘ Empty.elim) (fun e : Empty ↦ e.elim)]
    exact (Arithmetic.sentence_realize_iff τ).mp (Arithmetic.nat_models_PA τ ht))
  apply (Arithmetic.sentence_realize_iff σ).mpr
  rwa [Formula.realize_relabel, Subsingleton.elim (v ∘ Empty.elim) (fun e : Empty ↦ e.elim)] at hh

private theorem independent_of_truth_gap
    (h : ¬ ∀ σ : ArithmeticLanguage.Sentence, (ℕ ⊨ σ) → PAProvable σ) :
    ∃ σ : ArithmeticLanguage.Sentence, (ℕ ⊨ σ) ∧ ¬ PAProvable σ ∧ ¬ PAProvable σ.not := by
  classical
  by_contra hn
  apply h
  intro σ hs
  by_contra hp
  exact hn ⟨σ, hs, hp, fun hneg ↦ (Formula.realize_not.mp (pa_sound hneg)) hs⟩

/-! ### Defining numerical relations in the standard model -/

private structure Ctx (X : Type) where
  Vars : Type
  env : X → Vars → ℕ

private def ext {X : Type} (C : Ctx X) : Ctx (X × ℕ) where
  Vars := C.Vars ⊕ Unit
  env x := Sum.elim (C.env x.1) (fun _ ↦ x.2)

private def DefP {X : Type} (C : Ctx X) (p : X → Prop) : Prop :=
  ∃ φ : ArithmeticLanguage.Formula C.Vars, ∀ x, φ.Realize (C.env x) ↔ p x

private def DefT {X : Type} (C : Ctx X) (f : X → ℕ) : Prop :=
  ∃ t : ArithmeticLanguage.Term C.Vars, ∀ x, t.realize (C.env x) = f x

private def DefV {X : Type} (C : Ctx X) (f : X → ℕ) : Prop :=
  DefP (ext C) (fun w ↦ w.2 = f w.1)

private def Rename {X Y : Type} (C : Ctx X) (D : Ctx Y) (u : Y → X) : Prop :=
  ∃ r : C.Vars → D.Vars, ∀ y i, D.env y (r i) = C.env (u y) i

private theorem dropVar {X : Type} {C : Ctx X} : Rename C (ext C) Prod.fst :=
  ⟨Sum.inl, fun _ _ ↦ rfl⟩

private theorem extendRename {X Y : Type} {C : Ctx X} {D : Ctx Y} {u : Y → X}
    (h : Rename C D u) : Rename (ext C) (ext D) (fun w ↦ (u w.1, w.2)) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨Sum.map r id, fun _ i ↦ by cases i with | inl i => exact hr _ i | inr _ => rfl⟩

private theorem swapVars {X : Type} {C : Ctx X} : Rename (ext (ext C)) (ext (ext C))
    (fun w ↦ ((w.1.1, w.2), w.1.2)) := by
  refine ⟨Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr), ?_⟩
  rintro _ ((i | i) | i) <;> rfl

private theorem pullP {X Y : Type} {C : Ctx X} {D : Ctx Y} {u : Y → X}
    (h : Rename C D u) {p : X → Prop} (hp : DefP C p) : DefP D (fun y ↦ p (u y)) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨φ, hφ⟩ := hp
  refine ⟨φ.relabel r, fun y ↦ ?_⟩
  rw [Formula.realize_relabel, show D.env y ∘ r = C.env (u y) from funext (hr y)]
  exact hφ _

private theorem wkT {X : Type} {C : Ctx X} {f : X → ℕ} (h : DefT C f) :
    DefT (ext C) (fun w ↦ f w.1) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t.relabel Sum.inl, fun w ↦ Term.realize_relabel.trans (ht w.1)⟩

private theorem varT {X : Type} {C : Ctx X} : DefT (ext C) Prod.snd :=
  ⟨.var (.inr ()), fun _ ↦ rfl⟩

private theorem equalP {X : Type} {C : Ctx X} {f g : X → ℕ} (hf : DefT C f) (hg : DefT C g) :
    DefP C (fun x ↦ f x = g x) := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨s, hs⟩ := hg
  exact ⟨t.equal s, fun x ↦ by rw [Formula.realize_equal, ht, hs]⟩

private theorem termV {X : Type} {C : Ctx X} {f : X → ℕ} (h : DefT C f) : DefV C f :=
  equalP varT (wkT h)

private theorem wkV {X : Type} {C : Ctx X} {f : X → ℕ} (h : DefV C f) :
    DefV (ext C) (fun w ↦ f w.1) := pullP (extendRename dropVar) h

private theorem iffP {X : Type} {C : Ctx X} {p q : X → Prop} (h : DefP C p)
    (e : ∀ x, p x ↔ q x) : DefP C q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun x ↦ (hφ x).trans (e x)⟩

private theorem andP {X : Type} {C : Ctx X} {p q : X → Prop} (h : DefP C p) (k : DefP C q) :
    DefP C (fun x ↦ p x ∧ q x) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := k
  exact ⟨φ ⊓ ψ, fun x ↦ by simp [hφ, hψ]⟩

private theorem impP {X : Type} {C : Ctx X} {p q : X → Prop} (h : DefP C p) (k : DefP C q) :
    DefP C (fun x ↦ p x → q x) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := k
  exact ⟨φ.imp ψ, fun x ↦ by rw [Formula.realize_imp, hφ, hψ]⟩

private theorem notP {X : Type} {C : Ctx X} {p : X → Prop} (h : DefP C p) :
    DefP C (fun x ↦ ¬ p x) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.not, fun x ↦ by rw [Formula.realize_not, hφ]⟩

private theorem exP {X : Type} {C : Ctx X} {p : X × ℕ → Prop}
    (h : DefP (ext C) p) : DefP C (fun x ↦ ∃ y, p (x, y)) := by
  classical
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.iExs Unit, fun x ↦ Formula.realize_iExs.trans ⟨?_, ?_⟩⟩
  · rintro ⟨v, hv⟩
    have h : (fun _ : Unit ↦ v ()) = v := funext (fun i ↦ by cases i; rfl)
    exact ⟨v (), (hφ (x, v ())).mp (by simpa only [ext, h] using hv)⟩
  · rintro ⟨y, hy⟩
    exact ⟨fun _ ↦ y, (hφ (x, y)).mpr hy⟩

private theorem allP {X : Type} {C : Ctx X} {p : X × ℕ → Prop}
    (h : DefP (ext C) p) : DefP C (fun x ↦ ∀ y, p (x, y)) :=
  iffP (notP (exP (notP h))) (by simp)

private theorem subP {X : Type} {C : Ctx X} {p : X × ℕ → Prop} {f : X → ℕ}
    (hp : DefP (ext C) p) (hf : DefV C f) : DefP C (fun x ↦ p (x, f x)) :=
  iffP (exP (andP hf hp)) (fun _ ↦ by simp)

private theorem subV {X : Type} {C : Ctx X} {g : X × ℕ → ℕ} {f : X → ℕ}
    (hg : DefV (ext C) g) (hf : DefV C f) : DefV C (fun x ↦ g (x, f x)) :=
  subP (pullP swapVars hg) (wkV hf)

private theorem binaryP {R : ℕ → ℕ → Prop}
    (h : ∀ {X : Type} {C : Ctx X}, DefP (ext (ext C)) (fun w ↦ R w.1.2 w.2))
    {X : Type} {C : Ctx X} {f g : X → ℕ} (hf : DefV C f) (hg : DefV C g) :
    DefP C (fun x ↦ R (f x) (g x)) := subP (subP h (wkV hg)) hf

private theorem binaryV {F : ℕ → ℕ → ℕ}
    (h : ∀ {X : Type} {C : Ctx X}, DefV (ext (ext C)) (fun w ↦ F w.1.2 w.2))
    {X : Type} {C : Ctx X} {f g : X → ℕ} (hf : DefV C f) (hg : DefV C g) :
    DefV C (fun x ↦ F (f x) (g x)) := subV (subV h (wkV hg)) hf

private theorem eqV {X : Type} {C : Ctx X} {f g : X → ℕ} (hf : DefV C f) (hg : DefV C g) :
    DefP C (fun x ↦ f x = g x) := binaryP (equalP (wkT varT) varT) hf hg

private theorem constV {X : Type} {C : Ctx X} (n : ℕ) : DefV C (fun _ ↦ n) := by
  refine termV ⟨(Arithmetic.numeral n).relabel Empty.elim, fun x ↦ ?_⟩
  rw [Term.realize_relabel, Arithmetic.realize_numeral]

private theorem addV {X : Type} {C : Ctx X} {f g : X → ℕ} (hf : DefV C f) (hg : DefV C g) :
    DefV C (fun x ↦ f x + g x) := binaryV (termV ⟨.func .add ![.var (.inl (.inr ())),
      .var (.inr ())], fun _ ↦ rfl⟩) hf hg

private theorem mulV {X : Type} {C : Ctx X} {f g : X → ℕ} (hf : DefV C f) (hg : DefV C g) :
    DefV C (fun x ↦ f x * g x) := binaryV (termV ⟨.func .mul ![.var (.inl (.inr ())),
      .var (.inr ())], fun _ ↦ rfl⟩) hf hg

private theorem ltV {X : Type} {C : Ctx X} {f g : X → ℕ} (hf : DefV C f) (hg : DefV C g) :
    DefP C (fun x ↦ f x < g x) := by
  apply iffP (exP (eqV (addV (addV (wkV hf) (termV varT)) (constV 1)) (wkV hg)))
  intro x
  change (∃ k, f x + k + 1 = g x) ↔ f x < g x
  constructor
  · rintro ⟨k, hk⟩
    omega
  · intro hlt
    exact ⟨g x - (f x + 1), by omega⟩

private theorem pairV {X : Type} {C : Ctx X} {f g : X → ℕ} (hf : DefV C f) (hg : DefV C g) :
    DefV C (fun x ↦ Nat.pair (f x) (g x)) := by
  have a := wkV hf
  have b := wkV hg
  have lt := ltV a b
  have lhs := eqV (termV varT) (addV (mulV b b) a)
  have rhs := eqV (termV varT) (addV (addV (mulV a a) a) b)
  refine iffP (andP (impP lt lhs) (impP (notP lt) rhs)) ?_
  intro w
  by_cases h : f w.1 < g w.1 <;> simp [Nat.pair, h, Nat.add_assoc]

private theorem leftV {X : Type} {C : Ctx X} {f : X → ℕ} (hf : DefV C f) :
    DefV C (fun x ↦ (f x).unpair.1) := by
  refine iffP (exP (eqV (pairV (wkV (termV varT)) (termV varT)) (wkV (wkV hf)))) ?_
  intro w
  constructor
  · rintro ⟨v, hv⟩; simpa using congrArg (fun n : ℕ ↦ n.unpair.1) hv
  · intro e; exact ⟨(f w.1).unpair.2, by simpa only [e] using Nat.pair_unpair (f w.1)⟩

private theorem rightV {X : Type} {C : Ctx X} {f : X → ℕ} (hf : DefV C f) :
    DefV C (fun x ↦ (f x).unpair.2) := by
  refine iffP (exP (eqV (pairV (termV varT) (wkV (termV varT))) (wkV (wkV hf)))) ?_
  intro w
  constructor
  · rintro ⟨v, hv⟩; simpa using congrArg (fun n : ℕ ↦ n.unpair.2) hv
  · intro e; exact ⟨(f w.1).unpair.1, by simpa only [e] using Nat.pair_unpair (f w.1)⟩

private theorem rem_iff (a b r : ℕ) (hb : 0 < b) :
    (∃ q, r + b * q = a ∧ r < b) ↔ r = a % b := by
  constructor
  · rintro ⟨q, rfl, hl⟩; simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
  · rintro rfl; exact ⟨a / b, Nat.mod_add_div _ _, Nat.mod_lt _ hb⟩

private theorem betaV {X : Type} {C : Ctx X} {c i : X → ℕ} (hc : DefV C c) (hi : DefV C i) :
    DefV C (fun x ↦ (c x).beta (i x)) := by
  have a := leftV hc
  have b := addV (mulV (addV hi (constV 1)) (rightV hc)) (constV 1)
  have r : DefV (ext C) Prod.snd := termV varT
  have eqn := eqV (addV (wkV r) (mulV (wkV (wkV b)) (termV varT))) (wkV (wkV a))
  exact iffP (exP (andP eqn (ltV (wkV r) (wkV (wkV b)))))
    (fun w ↦ by
      simpa only [Nat.beta.eq_1] using rem_iff (c w.1).unpair.1
        ((i w.1 + 1) * (c w.1).unpair.2 + 1) w.2 (Nat.zero_lt_succ _))

private def runRec (f g : ℕ → ℕ) (a : ℕ) : ℕ → ℕ :=
  Nat.rec (f a) (fun i r ↦ g (Nat.pair a (Nat.pair i r)))

private theorem rec_iff (f g : ℕ → ℕ) (a n r : ℕ) :
    (∃ c : ℕ, c.beta 0 = f a ∧ c.beta n = r ∧
      ∀ i < n, c.beta (i + 1) = g (Nat.pair a (Nat.pair i (c.beta i)))) ↔ r = runRec f g a n := by
  constructor
  · rintro ⟨c, hz, he, hs⟩
    have h (i : ℕ) (hi : i ≤ n) : c.beta i = runRec f g a i := by
      induction i with
      | zero => exact hz
      | succ i ih => rw [hs i (by omega), ih (by omega)]; rfl
    exact he.symm.trans (h n le_rfl)
  · rintro rfl
    let l := List.ofFn (fun i : Fin (n + 1) ↦ runRec f g a i)
    have h (i : ℕ) (hi : i ≤ n) : (Nat.unbeta l).beta i = runRec f g a i := by
      have hlen : i < l.length := by simpa [l] using Nat.lt_succ_of_le hi
      refine (Nat.beta_unbeta_coe l ⟨i, hlen⟩).trans ?_
      change (List.ofFn (fun j : Fin (n + 1) ↦ runRec f g a j))[i] = runRec f g a i
      rw [List.getElem_ofFn]
    exact ⟨(Nat.unbeta l), h 0 (by omega), h n le_rfl, fun i hi ↦ by
      rw [h _ (by omega), h _ (by omega)]; rfl⟩

private def ArithFun (f : ℕ → ℕ) : Prop :=
  ∀ {X : Type} {C : Ctx X} {v : X → ℕ}, DefV C v → DefV C (fun x ↦ f (v x))

private theorem arithPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) : ArithFun f := by
  induction hf with
  | zero => intro X C v _; exact constV 0
  | succ => intro X C v h; exact addV h (constV 1)
  | left => intro X C v h; exact leftV h
  | right => intro X C v h; exact rightV h
  | pair _ _ ih ig => intro X C v h; exact pairV (ih h) (ig h)
  | comp _ _ ih ig => intro X C v h; exact ih (ig h)
  | @prec f g _ _ ih ig =>
    intro X C v hv
    have a := leftV hv
    have n := rightV hv
    -- In the graph context the two newest variables are the output and the trace code.
    have c : DefV (ext (ext C)) Prod.snd := termV varT
    have a' := wkV (wkV a)
    have n' := wkV (wkV n)
    have r : DefV (ext (ext C)) (fun w ↦ w.1.2) := wkV (termV varT)
    have i : DefV (ext (ext (ext C))) Prod.snd := termV varT
    have trans := eqV (betaV (wkV c) (addV i (constV 1)))
      (ig (pairV (wkV a') (pairV i (betaV (wkV c) i))))
    refine iffP (exP (andP (eqV (betaV c (constV 0)) (ih a'))
      (andP (eqV (betaV c n') r) (allP (impP (ltV i (wkV n')) trans))))) ?_
    intro w
    simpa only [Nat.unpaired, runRec] using (rec_iff f g (v w.1).unpair.1 (v w.1).unpair.2 w.2)

private theorem codeGraph {X : Type} {C : Ctx X} (c : Nat.Partrec.Code) {x y : X → ℕ}
    (hx : DefV C x) (hy : DefV C y) : DefP C (fun w ↦ y w ∈ c.eval (x w)) := by
  let f (p : ℕ) := Encodable.encode (Nat.Partrec.Code.evaln p.unpair.1 c p.unpair.2)
  have hf : Primrec f := Primrec.encode.comp (Nat.Partrec.Code.primrec_evaln.comp
    (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.unpair) (Primrec.const c))
      (Primrec.snd.comp Primrec.unpair)))
  have he : Primrec (fun n : ℕ ↦ Encodable.encode (some n)) :=
    Primrec.encode.comp Primrec.option_some
  have h := exP (eqV (arithPrimrec (Primrec.nat_iff.mp hf) (pairV (termV varT) (wkV hx)))
    (arithPrimrec (Primrec.nat_iff.mp he) (wkV hy)))
  refine iffP h (fun w ↦ ?_)
  rw [Nat.Partrec.Code.evaln_complete]
  apply exists_congr
  intro k
  change Encodable.encode (Nat.Partrec.Code.evaln (Nat.pair k (x w)).unpair.1 c
    (Nat.pair k (x w)).unpair.2) = Encodable.encode (some (y w)) ↔ _
  rw [Nat.unpair_pair]
  exact Encodable.encode_injective.eq_iff

private def unary : Ctx ℕ := ⟨Unit, fun n _ ↦ n⟩

private theorem reToArithmetic {p : ℕ → Prop} (hp : REPred p) : DefP unary p := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hp
  have v : DefV unary id := termV ⟨.var (), fun _ ↦ rfl⟩
  refine iffP (exP (codeGraph c (wkV v) (termV varT))) (fun n ↦ ?_)
  change (∃ y, y ∈ c.eval n) ↔ p n
  rw [← Part.dom_iff_mem, hc]
  simp only [Encodable.decode_nat, Part.coe_some, Part.bind_some, Part.map_Dom]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, trivial⟩⟩

private def atNumeral (φ : ArithmeticLanguage.Formula Unit) (n : ℕ) : ArithmeticLanguage.Sentence :=
  let body : ArithmeticLanguage.BoundedFormula Empty 1 :=
    BoundedFormula.relabel (fun _ : Unit ↦ Sum.inr (0 : Fin 1)) φ
  ((Arithmetic.eqF (Arithmetic.bvar 0) ((Arithmetic.numeral n).relabel Sum.inl)).imp body).all

private theorem true_atNumeral (φ : ArithmeticLanguage.Formula Unit) (n : ℕ) :
    (ℕ ⊨ atNumeral φ n) ↔ φ.Realize (fun _ ↦ n) := by
  rw [Arithmetic.sentence_realize_iff, atNumeral, realize_all_formula]
  have step (a : ℕ) :
      ((Arithmetic.eqF (Arithmetic.bvar 0) ((Arithmetic.numeral n).relabel Sum.inl)).imp
        (BoundedFormula.relabel (fun _ : Unit ↦ Sum.inr (0 : Fin 1)) φ)).Realize
        (fun e : Empty ↦ (e.elim : ℕ)) (fun _ ↦ a) ↔ (a = n → φ.Realize (fun _ ↦ a)) := by
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_relabel, Arithmetic.eqF,
      BoundedFormula.Realize, Arithmetic.realize_bvar, Term.realize_relabel,
      Arithmetic.realize_numeral]
    exact imp_congr_right fun _ ↦ iff_of_eq (congrArg
      (BoundedFormula.Realize φ (fun _ ↦ a)) (Subsingleton.elim _ _))
  simp only [step, forall_eq]

private def haltsAtZero (n : ℕ) := ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom

private theorem haltsRE : REPred haltsAtZero :=
  Partrec.comp (g := Denumerable.ofNat Nat.Partrec.Code) (ComputablePred.halting_problem_re 0)
    (Computable.ofNat _)

private theorem notHaltsNotRE : ¬ REPred (fun n ↦ ¬ haltsAtZero n) := by
  intro hr
  apply ComputablePred.halting_problem_not_re 0
  have h : REPred (fun c : Nat.Partrec.Code ↦ ¬ haltsAtZero (Encodable.encode c)) :=
    hr.comp Computable.encode
  exact REPred.of_eq h fun c ↦ by
    change (¬ ((Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c)).eval 0).Dom) ↔ _
    rw [Denumerable.ofNat_encode]

private theorem truth_gap_of_re_instances (hcons : PAConsistent)
    (henum : ∀ φ : ArithmeticLanguage.Formula Unit,
      REPred (fun n ↦ PAProvable (atNumeral φ n).not)) :
    ¬ ∀ σ : ArithmeticLanguage.Sentence, (ℕ ⊨ σ) → PAProvable σ := by
  intro hfull
  obtain ⟨φ, hφ⟩ := reToArithmetic haltsRE
  apply notHaltsNotRE
  refine (henum φ).of_eq fun n ↦ ?_
  have ht : (ℕ ⊨ atNumeral φ n) ↔ haltsAtZero n := (true_atNumeral φ n).trans (hφ n)
  have hn : (ℕ ⊨ (atNumeral φ n).not) ↔ ¬ (ℕ ⊨ atNumeral φ n) := Formula.realize_not
  refine ⟨fun hp hhalts ↦ ?_, fun h ↦ hfull _ (hn.mpr (ht.not.mpr h))⟩
  have hpos := hfull _ (ht.mpr hhalts)
  apply hcons
  exact Provable.mp (φ := (atNumeral φ n).relabel (Empty.elim : Empty → ℕ))
    (ψ := ⊥) hp hpos

/-! ### Finite certificates for an enumerable system of inference rules -/

private def executeRules {α : Type} [DecidableEq α] {ι : Type}
    (rule : ι → List α × α) (steps : List ι) (initial : List α) : List α :=
  steps.foldr (fun i prior ↦ if (rule i).1 ⊆ prior then (rule i).2 :: prior else prior) initial

private def hasCertificate {α : Type} [DecidableEq α] {ι : Type}
    (rule : ι → List α × α) (a : α) : Prop := ∃ s : List ι, a ∈ executeRules rule s []

private theorem initial_subset {α : Type} [DecidableEq α] {ι : Type} (rule : ι → List α × α)
    (s : List ι) (l : List α) : l ⊆ executeRules rule s l := by
  induction s with
  | nil => exact fun _ h ↦ h
  | cons i s ih =>
    unfold executeRules at ih ⊢
    rw [List.foldr_cons]
    split
    · exact fun _ h ↦ List.mem_cons_of_mem _ (ih h)
    · exact ih

private theorem execute_mono {α : Type} [DecidableEq α] {ι : Type} (rule : ι → List α × α)
    (s : List ι) {l m : List α} (h : l ⊆ m) : executeRules rule s l ⊆ executeRules rule s m := by
  induction s with
  | nil => exact h
  | cons i s ih =>
    change List.Subset (if (rule i).1 ⊆ executeRules rule s l then _ else _)
      (if (rule i).1 ⊆ executeRules rule s m then _ else _)
    split <;> split
    · exact List.cons_subset_cons _ ih
    · rename_i ha hb; exact (hb (fun _ hx ↦ ih (ha hx))).elim
    · exact fun _ h ↦ List.mem_cons_of_mem _ (ih h)
    · exact ih

private theorem collect_certificates {α : Type} [DecidableEq α] {ι : Type}
    {rule : ι → List α × α} (l : List α) (hl : ∀ a ∈ l, hasCertificate rule a) :
    ∃ s : List ι, l ⊆ executeRules rule s [] := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨s, hs⟩ := hl a List.mem_cons_self
    obtain ⟨t, ht⟩ := ih (fun a ha ↦ hl a (List.mem_cons_of_mem _ ha))
    refine ⟨s ++ t, ?_⟩
    have hcat : executeRules rule (s ++ t) [] = executeRules rule s (executeRules rule t []) :=
      List.foldr_append
    rw [hcat]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact execute_mono rule s (List.nil_subset _) hs
    · exact initial_subset rule s _ (ht hx)

private theorem certificate_step {α : Type} [DecidableEq α] {ι : Type} {rule : ι → List α × α}
    (i : ι) (h : ∀ a ∈ (rule i).1, hasCertificate rule a) : hasCertificate rule (rule i).2 := by
  obtain ⟨s, hs⟩ := collect_certificates (rule i).1 h
  refine ⟨i :: s, ?_⟩
  change _ ∈ (if (rule i).1 ⊆ executeRules rule s [] then _ else _)
  rw [ite_eq_left hs]
  exact List.mem_cons_self

private theorem certificate_sound {α : Type} [DecidableEq α] {ι : Type} (rule : ι → List α × α)
    {P : α → Prop} (closed : ∀ i, (∀ a ∈ (rule i).1, P a) → P (rule i).2)
    {a : α} (h : hasCertificate rule a) : P a := by
  obtain ⟨s, hs⟩ := h
  induction s generalizing a with
  | nil => exact (List.not_mem_nil hs).elim
  | cons i s ih =>
    change a ∈ (if (rule i).1 ⊆ executeRules rule s [] then _ else _) at hs
    split at hs
    · rename_i hv
      rcases List.mem_cons.mp hs with rfl | hs
      · exact closed i (fun _ ha ↦ ih (hv ha))
      · exact ih hs
    · exact ih hs

private theorem certificate_re {α ι : Type} [Primcodable α] [Primcodable ι] [DecidableEq α]
    {rule : ι → List α × α} (hr : Primrec rule) : REPred (hasCertificate rule) := by
  let step (v : ι × List α) := if (rule v.1).1 ⊆ v.2 then (rule v.1).2 :: v.2 else v.2
  have mem : Primrec₂ (fun (l : List α) (a : α) ↦ decide (a ∈ l)) := by
    have hm := (Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.snd Primrec.fst)
      ((Primrec.list_length (α := α)).comp Primrec.fst)).decide
    exact hm.of_eq fun p ↦ by simp [List.idxOf_lt_length_iff]
  have hs : Primrec step := by
    have hall : Primrec fun v : ι × List α ↦ (rule v.1).1.all (fun x ↦ decide (x ∈ v.2)) :=
      Primrec.list_all ((Primrec.fst.comp hr).comp Primrec.fst)
        (mem.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    have test : PrimrecPred (fun v : ι × List α ↦ (rule v.1).1 ⊆ v.2) :=
      (hall.of_eq (g := fun v : ι × List α ↦ decide ((rule v.1).1 ⊆ v.2)) (fun v ↦ by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, decide_eq_true_eq]
        exact ⟨fun h _ hx ↦ h _ hx, fun h _ hx ↦ h hx⟩)).primrecPred
    exact Primrec.ite test (Primrec.list_cons.comp ((Primrec.snd.comp hr).comp Primrec.fst)
      Primrec.snd) Primrec.snd
  have hx : Primrec (fun s : List ι ↦ executeRules rule s []) :=
    Primrec.list_foldr Primrec.id (Primrec.const []) (hs.comp Primrec.snd).to₂
  have hmem : ComputablePred (fun w : α × List ι ↦ w.1 ∈ executeRules rule w.2 []) :=
    Computable.computablePred (mem.comp (hx.comp Primrec.snd) Primrec.fst).to_comp
  exact MetaMathlibExt.REPred.exists (R := fun a s ↦ a ∈ executeRules rule s []) hmem.to_re

private abbrev AF := ArithmeticLanguage.Formula ℕ
private abbrev AB := ArithmeticLanguage.BoundedFormula ℕ 1
private abbrev AT := ArithmeticLanguage.Term ℕ
private abbrev ASent := ArithmeticLanguage.Sentence

private def embed (s : ASent) : AF := s.relabel (Empty.elim : Empty → ℕ)

private inductive AxiomTag
  | one | two | three | four | five | six | seven
  | ind (k : ℕ) (body : ArithmeticLanguage.BoundedFormula (Fin k) 1)

private def axValue : AxiomTag → ASent
  | .one => Arithmetic.qAxiomOne
  | .two => Arithmetic.qAxiomTwo
  | .three => Arithmetic.qAxiomThree
  | .four => Arithmetic.qAxiomFour
  | .five => Arithmetic.qAxiomFive
  | .six => Arithmetic.qAxiomSix
  | .seven => Arithmetic.qAxiomSeven
  | .ind _ p => Arithmetic.inductionAxiom p

private theorem leafPA (a : AxiomTag) : axValue a ∈ Arithmetic.PATheory := by
  cases a with
  | ind k p => exact Or.inr (Set.mem_iUnion_of_mem k ⟨p, rfl⟩)
  | _ => exact Or.inl (by simp [axValue, Arithmetic.QTheory])

private theorem leafComplete {σ : ASent} (h : σ ∈ Arithmetic.PATheory) : ∃ a, axValue a = σ := by
  rcases h with h | h
  · simp only [Arithmetic.QTheory, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨.one, rfl⟩, ⟨.two, rfl⟩, ⟨.three, rfl⟩, ⟨.four, rfl⟩,
      ⟨.five, rfl⟩, ⟨.six, rfl⟩, ⟨.seven, rfl⟩]
  · obtain ⟨k, p, rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨.ind k p, rfl⟩

private inductive Claim
  | leaf (φ : AF)
  | seq (Γ : List AF) (φ : AF)
  | result (p : AF)

private inductive Action
  | leaf (a : AxiomTag)
  | ax (Γ : List AF) (φ : AF)
  | impI (Γ : List AF) (φ ψ : AF)
  | impE (Γ : List AF) (φ ψ : AF)
  | absurdity (Γ : List AF) (φ : AF)
  | allI (Γ : List AF) (φ : AB) (x : ℕ)
  | allE (Γ : List AF) (φ : AB) (t : AT)
  | refl (Γ : List AF) (t : AT)
  | subst (Γ : List AF) (φ : AB) (s t : AT)
  | finish (Γ : List AF) (p : AF)

private def sequent (l : List Claim) (c : Claim) (p : Prop) [Decidable p] : List Claim × Claim :=
  (if p then l else [c], c)

private def actionRule [DecidableEq AF] : Action → List Claim × Claim
  | .leaf a => ([], .leaf (embed (axValue a)))
  | .ax Γ φ => sequent [] (.seq Γ φ) (φ ∈ Γ)
  | .impI Γ φ ψ => ([.seq (φ :: Γ) ψ], .seq Γ (φ.imp ψ))
  | .impE Γ φ ψ => ([.seq Γ (φ.imp ψ), .seq Γ φ], .seq Γ ψ)
  | .absurdity Γ φ => ([.seq (φ.not :: Γ) ⊥], .seq Γ φ)
  | .allI Γ φ x => sequent [.seq Γ (instantiate (.var x) φ)] (.seq Γ φ.all)
      ((∀ ψ ∈ Γ, x ∉ ψ.freeVarFinset) ∧ x ∉ φ.freeVarFinset)
  | .allE Γ φ t => ([.seq Γ φ.all], .seq Γ (instantiate t φ))
  | .refl Γ t => ([], .seq Γ (t.equal t))
  | .subst Γ φ s t => ([.seq Γ (s.equal t), .seq Γ (instantiate s φ)], .seq Γ (instantiate t φ))
  | .finish Γ p => (.seq Γ p :: Γ.map Claim.leaf, .result p)

private def claimTruth : Claim → Prop
  | .leaf φ => φ ∈ embed '' Arithmetic.PATheory
  | .seq Γ φ => Derivable Γ φ
  | .result p => Provable (embed '' Arithmetic.PATheory) p

private theorem action_sound [DecidableEq AF] (a : Action)
    (h : ∀ c ∈ (actionRule a).1, claimTruth c) : claimTruth (actionRule a).2 := by
  cases a with
  | leaf a => exact ⟨axValue a, leafPA a, rfl⟩
  | ax Γ φ =>
    by_cases hg : φ ∈ Γ
    · exact Derivable.ax hg
    · exact h _ (by simp [actionRule, sequent, hg])
  | impI Γ φ ψ => exact Derivable.impI (h (.seq (φ :: Γ) ψ) List.mem_cons_self)
  | impE Γ φ ψ =>
    exact Derivable.impE (h (.seq Γ (φ.imp ψ)) List.mem_cons_self)
      (h (.seq Γ φ) (List.mem_cons_of_mem _ List.mem_cons_self))
  | absurdity Γ φ => exact Derivable.byContra (h (.seq (φ.not :: Γ) ⊥) List.mem_cons_self)
  | allI Γ φ x =>
    by_cases hg : (∀ ψ ∈ Γ, x ∉ ψ.freeVarFinset) ∧ x ∉ φ.freeVarFinset
    · exact Derivable.allI hg.1 hg.2 (h (.seq Γ (instantiate (.var x) φ))
        (by simp only [actionRule, sequent, ite_eq_left hg, List.mem_cons_self]))
    · exact h (.seq Γ φ.all) (by
        simp only [actionRule, sequent, ite_eq_right hg, List.mem_cons_self])
  | allE Γ φ t => exact Derivable.allE t (h (.seq Γ φ.all) List.mem_cons_self)
  | refl Γ t => exact Derivable.refl t
  | subst Γ φ s t =>
    exact Derivable.subst (φ := φ) (h (.seq Γ (s.equal t)) List.mem_cons_self)
      (h (.seq Γ (instantiate s φ)) (List.mem_cons_of_mem _ List.mem_cons_self))
  | finish Γ σ =>
    exact ⟨Γ, fun ψ hp ↦ h (.leaf ψ) (List.mem_cons_of_mem _ (List.mem_map_of_mem hp)),
      h (.seq Γ σ) List.mem_cons_self⟩

private theorem derivation_certificate [DecidableEq AF] [DecidableEq Claim]
    {Γ : List AF} {φ : AF} (d : Derivable Γ φ) : hasCertificate actionRule (.seq Γ φ) := by
  induction d with
  | @ax Γ φ h =>
    apply certificate_step (rule := actionRule) (.ax Γ φ)
    simp [actionRule, sequent, h]
  | @impI Γ φ ψ _ ih =>
    apply certificate_step (rule := actionRule) (.impI Γ φ ψ)
    simpa [actionRule] using ih
  | @impE Γ φ ψ _ _ ih₁ ih₂ =>
    apply certificate_step (rule := actionRule) (.impE Γ φ ψ)
    simpa [actionRule] using And.intro ih₁ ih₂
  | @byContra Γ φ _ ih =>
    apply certificate_step (rule := actionRule) (.absurdity Γ φ)
    simpa [actionRule] using ih
  | @allI Γ φ x hf hb _ ih =>
    have h : (∀ ψ ∈ Γ, x ∉ ψ.freeVarFinset) ∧ x ∉ φ.freeVarFinset := ⟨hf, hb⟩
    apply certificate_step (rule := actionRule) (.allI Γ φ x)
    simpa only [actionRule, sequent, ite_eq_left h, List.mem_singleton, forall_eq] using ih
  | @allE Γ φ t _ ih =>
    apply certificate_step (rule := actionRule) (.allE Γ φ t)
    simpa [actionRule] using ih
  | @refl Γ t =>
    apply certificate_step (rule := actionRule) (.refl Γ t)
    simp [actionRule]
  | @subst Γ φ s t _ _ ih₁ ih₂ =>
    apply certificate_step (rule := actionRule) (.subst Γ φ s t)
    simpa [actionRule] using And.intro ih₁ ih₂

private theorem pa_certificate_iff [DecidableEq AF] [DecidableEq Claim] (σ : ASent) :
    hasCertificate actionRule (.result (embed σ)) ↔ PAProvable σ := by
  refine ⟨certificate_sound (P := claimTruth) actionRule action_sound, ?_⟩
  rintro ⟨Γ, hΓ, hd⟩
  apply certificate_step (rule := actionRule) (.finish Γ (embed σ))
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact derivation_certificate hd
  · obtain ⟨ψ, hp, rfl⟩ := List.mem_map.mp hc
    obtain ⟨τ, ht, rfl⟩ := hΓ ψ hp
    obtain ⟨a, rfl⟩ := leafComplete ht
    apply certificate_step (rule := actionRule) (.leaf a)
    simp [actionRule]

private theorem independent_of_effective_rules (hcons : PAConsistent)
    {ι α : Type} [Primcodable ι] [Primcodable α]
    [DecidableEq α] (rule : ι → List α × α) (query : ASent → α) (hr : Primrec rule)
    (valid : ∀ σ, hasCertificate rule (query σ) ↔ PAProvable σ)
    (hq : ∀ φ : ArithmeticLanguage.Formula Unit, Computable (fun n ↦ query (atNumeral φ n).not)) :
    ∃ σ : ASent, (ℕ ⊨ σ) ∧ ¬ PAProvable σ ∧ ¬ PAProvable σ.not := by
  apply independent_of_truth_gap (truth_gap_of_re_instances hcons ?_)
  intro φ
  have h : REPred (fun n ↦ hasCertificate rule (query (atNumeral φ n).not)) :=
    (certificate_re hr).comp (hq φ)
  exact REPred.of_eq h (fun n ↦ valid _)

/-! ### Postfix syntax for the proof checker

De Bruijn levels, unlike relative indices, do not change under an inner binder. Instantiation is
therefore a token replacement, including beneath quantifiers.
-/

private abbrev Token := ℕ × ℕ
private abbrev Word := List Token

private def mark (k : ℕ) : Word := [(k, 0)]
private def freeW (i : ℕ) : Word := [(0, i)]
private def boundW (i : ℕ) : Word := [(1, i)]

private def termW {α : Type} (v : α → Word) : ArithmeticLanguage.Term α → Word
  | .var i => v i
  | .func .zero _ => mark 2
  | .func .succ t => termW v (t 0) ++ mark 3
  | .func .add t => termW v (t 0) ++ termW v (t 1) ++ mark 4
  | .func .mul t => termW v (t 0) ++ termW v (t 1) ++ mark 5

private def formulaW {α : Type} (fv : α → Word) (bv : ℕ → Word) :
    ∀ {n}, ArithmeticLanguage.BoundedFormula α n → Word
  | _, .falsum => mark 6
  | _, .equal t u => termW (Sum.elim fv (fun i ↦ bv i.val)) t ++
      termW (Sum.elim fv (fun i ↦ bv i.val)) u ++ mark 7
  | _, .rel r _ => r.elim
  | _, .imp p q => formulaW fv bv p ++ formulaW fv bv q ++ mark 8
  | _, .all p => formulaW fv bv p ++ mark 9

private theorem termW_relabel {α β : Type} (v : β → Word) (f : α → β)
    (t : ArithmeticLanguage.Term α) : termW v (t.relabel f) = termW (v ∘ f) t := by
  induction t with
  | var _ => rfl
  | func f ts ih => cases f <;> simp only [Term.relabel, termW, ih]

private def instWord (s w : Word) : Word := w.flatMap (fun p ↦
  if p.1 = 1 then if p.2 = 0 then s else boundW (p.2 - 1) else [p])

private theorem inst_append (s a b : Word) :
    instWord s (a ++ b) = instWord s a ++ instWord s b := List.flatMap_append ..

private theorem inst_mark (s : Word) {k : ℕ} (hk : k ≠ 1) : instWord s (mark k) = mark k := by
  simp [instWord, mark, hk]

private theorem word_instantiateTerm (s : AT) {m : ℕ}
    (t : ArithmeticLanguage.Term (ℕ ⊕ Fin (m + 1))) :
    termW (Sum.elim freeW (fun i ↦ boundW i.val)) (instantiateTerm s t) =
    instWord (termW freeW s) (termW (Sum.elim freeW (fun i ↦ boundW i.val)) t) := by
  induction t with
  | var i =>
    cases i with
    | inl i => simp [termW, freeW, instWord]
    | inr i =>
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [instantiateTerm_var_zero, termW_relabel]
        simp [termW, instWord, boundW, Function.comp_def]
      · simp [termW, instWord, boundW]
  | func f ts ih =>
    change termW _ (Term.func f (fun j ↦ instantiateTerm s (ts j))) = _
    cases f <;> simp only [termW, inst_append, ih,
      inst_mark _ (by decide : 2 ≠ 1), inst_mark _ (by decide : 3 ≠ 1),
      inst_mark _ (by decide : 4 ≠ 1), inst_mark _ (by decide : 5 ≠ 1)]

private theorem word_instantiate (s : AT) : ∀ {m : ℕ}
    (p : ArithmeticLanguage.BoundedFormula ℕ (m + 1)),
    formulaW freeW boundW (instantiate s p) =
      instWord (termW freeW s) (formulaW freeW boundW p)
  | _, .falsum => by
    rw [instantiate_falsum]
    change mark 6 = instWord (termW freeW s) (mark 6)
    exact (inst_mark _ (by decide : 6 ≠ 1)).symm
  | _, .equal t u => by
    simp only [instantiate_equal, formulaW, word_instantiateTerm, inst_append,
      inst_mark _ (by decide : 7 ≠ 1)]
  | _, .rel r _ => r.elim
  | _, .imp p q => by
    simp only [instantiate_imp, formulaW, word_instantiate s p, word_instantiate s q, inst_append,
      inst_mark _ (by decide : 8 ≠ 1)]
  | _, .all p => by
    simp only [instantiate_all, formulaW, word_instantiate s p, inst_append,
      inst_mark _ (by decide : 9 ≠ 1)]

private theorem instWordPR : Primrec₂ instWord := by
  have tag : Primrec (fun p : (Word × Word) × Token ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have ix : Primrec (fun p : (Word × Word) × Token ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  have single {X : Type} [Primcodable X] {f : X → Token} (h : Primrec f) :
      Primrec (fun x ↦ [f x]) := Primrec.list_cons.comp h (.const [])
  apply Primrec.list_flatMap Primrec.snd
  change Primrec (fun v : (Word × Word) × Token ↦ if v.2.1 = 1 then
    if v.2.2 = 0 then v.1.1 else boundW (v.2.2 - 1) else [v.2])
  exact Primrec.ite (Primrec.eq.comp tag (.const 1))
    (Primrec.ite (Primrec.eq.comp ix (.const 0)) (Primrec.fst.comp Primrec.fst)
      (single (Primrec.pair (.const 1) (Primrec.nat_sub.comp ix (.const 1)))))
    (single Primrec.snd)

/-! Reversing the postfix stack machine on actual syntax gives injectivity. Its defaults on
malformed programs are irrelevant: only its left-inverse property is used. -/

private inductive Shape where
  | atom (p : Token)
  | one (tag : ℕ) (s : Shape)
  | two (tag : ℕ) (s t : Shape)
  deriving Inhabited

private def stepStack (l : List Shape) (p : Token) : List Shape :=
  if p.1 = 3 ∨ p.1 = 9 then .one p.1 (l.headD default) :: l.tail
  else if p.1 = 4 ∨ p.1 = 5 ∨ p.1 = 7 ∨ p.1 = 8 then
    .two p.1 (l.tail.headD default) (l.headD default) :: l.tail.tail
  else .atom p :: l

private def shapeTerm {α : Type} (v : α → Shape) : ArithmeticLanguage.Term α → Shape
  | .var i => v i
  | .func .zero _ => .atom (2, 0)
  | .func .succ ts => .one 3 (shapeTerm v (ts 0))
  | .func .add ts => .two 4 (shapeTerm v (ts 0)) (shapeTerm v (ts 1))
  | .func .mul ts => .two 5 (shapeTerm v (ts 0)) (shapeTerm v (ts 1))

private theorem parseTerm {α : Type} (v : α → Word) (r : α → Shape)
    (h : ∀ i l, (v i).foldl stepStack l = r i :: l) (t : ArithmeticLanguage.Term α)
    (l : List Shape) : (termW v t).foldl stepStack l = shapeTerm r t :: l := by
  induction t generalizing l with
  | var i => exact h i l
  | func f ts ih => cases f <;> simp only [termW, shapeTerm, List.foldl_append, ih] <;> rfl

private def freeShape (x : ℕ) := Shape.atom (0, x)
private def boundShape {n : ℕ} (i : Fin n) := Shape.atom (1, i.val)

private def shapeFm : ∀ {n}, ArithmeticLanguage.BoundedFormula ℕ n → Shape
  | _, .falsum => .atom (6, 0)
  | _, .equal t u => .two 7 (shapeTerm (Sum.elim freeShape boundShape) t)
      (shapeTerm (Sum.elim freeShape boundShape) u)
  | _, .rel r _ => r.elim
  | _, .imp φ ψ => .two 8 (shapeFm φ) (shapeFm ψ)
  | _, .all φ => .one 9 (shapeFm φ)

private theorem parseFm {n : ℕ} (φ : ArithmeticLanguage.BoundedFormula ℕ n) (l : List Shape) :
    (formulaW freeW boundW φ).foldl stepStack l = shapeFm φ :: l := by
  have ht {m : ℕ} (t : ArithmeticLanguage.Term (ℕ ⊕ Fin m)) (s : List Shape) :=
    parseTerm (Sum.elim freeW (fun i ↦ boundW i.val)) (Sum.elim freeShape boundShape)
      (fun i l ↦ by cases i <;> rfl) t s
  induction φ generalizing l with
  | falsum => rfl
  | equal t u => simp only [formulaW, shapeFm, List.foldl_append, ht]; rfl
  | rel r _ => exact r.elim
  | imp _ _ ha hb => simp only [formulaW, shapeFm, List.foldl_append, ha, hb]; rfl
  | all _ ha => simp only [formulaW, shapeFm, List.foldl_append, ha]; rfl

private def readTm {α : Type} (v : Token → ArithmeticLanguage.Term α) : Shape →
    ArithmeticLanguage.Term α
  | .atom (2, _) => Arithmetic.zeroTerm
  | .atom p => v p
  | .one 3 s => .func .succ ![readTm v s]
  | .two 4 s t => .func .add ![readTm v s, readTm v t]
  | .two 5 s t => .func .mul ![readTm v s, readTm v t]
  | _ => Arithmetic.zeroTerm

private def readVar (n : ℕ) : Token → ArithmeticLanguage.Term (ℕ ⊕ Fin n)
  | (0, x) => .var (.inl x)
  | (1, i) => if h : i < n then .var (.inr ⟨i, h⟩) else Arithmetic.zeroTerm
  | _ => Arithmetic.zeroTerm

private theorem read_shapeTm {n : ℕ} (t : ArithmeticLanguage.Term (ℕ ⊕ Fin n)) :
    readTm (readVar n) (shapeTerm (Sum.elim freeShape boundShape) t) = t := by
  induction t with
  | var i => cases i <;> simp [shapeTerm, freeShape, boundShape, readTm, readVar]
  | func f ts ih =>
    cases f <;> simp only [shapeTerm, readTm, ih, Arithmetic.zeroTerm] <;>
      congr 1 <;> funext i <;> fin_cases i <;> rfl

private def readFm (n : ℕ) : Shape → ArithmeticLanguage.BoundedFormula ℕ n
  | .two 7 a b => .equal (readTm (readVar n) a) (readTm (readVar n) b)
  | .two 8 a b => .imp (readFm n a) (readFm n b)
  | .one 9 a => .all (readFm (n + 1) a)
  | _ => .falsum

private theorem read_shapeFm {n : ℕ} (φ : ArithmeticLanguage.BoundedFormula ℕ n) :
    readFm n (shapeFm φ) = φ := by
  induction φ with
  | falsum => rfl
  | equal t u => simp [shapeFm, readFm, read_shapeTm]
  | rel r _ => exact r.elim
  | imp _ _ h₁ h₂ => simp [shapeFm, readFm, h₁, h₂]
  | all _ h => simp [shapeFm, readFm, h]

private theorem word_injective {n : ℕ} : Function.Injective
    (formulaW freeW boundW (n := n)) := by
  intro φ ψ h
  have e := congrArg (fun w : Word ↦ w.foldl stepStack []) h
  rw [parseFm, parseFm] at e
  simpa only [read_shapeFm] using congrArg (readFm n) (List.cons.inj e).1

private theorem termRemap {α : Type} (u : Token → Word) (v : α → Word)
    (fix : ∀ k, 2 ≤ k → k ≤ 5 → u (k, 0) = mark k) (t : ArithmeticLanguage.Term α) :
    (termW v t).flatMap u = termW (fun i ↦ (v i).flatMap u) t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    cases f <;> simp [termW, List.flatMap_append, mark, ih, fix 2 (by decide) (by decide), fix 3
        (by decide) (by decide), fix 4 (by decide) (by decide), fix 5 (by decide) (by decide)]

private theorem formRemap {α : Type} (u : Token → Word) (v : α → Word) (b : ℕ → Word)
    (fix : ∀ k, 2 ≤ k → k ≤ 9 → u (k, 0) = mark k) {n : ℕ}
    (p : ArithmeticLanguage.BoundedFormula α n) :
    (formulaW v b p).flatMap u = formulaW (fun a ↦ (v a).flatMap u) (fun i ↦ (b i).flatMap u) p :=
        by
  have ht {m : ℕ} (t : ArithmeticLanguage.Term (α ⊕ Fin m)) :
      (termW (Sum.elim v (fun i ↦ b i.val)) t).flatMap u =
        termW (Sum.elim (fun a ↦ (v a).flatMap u) (fun i ↦ (b i.val).flatMap u)) t := by
    rw [termRemap u _ (fun k hk hi ↦ fix k hk (by omega))]
    congr 1; funext i; cases i <;> rfl
  induction p with
  | falsum => simp [formulaW, mark, fix 6 (by decide) (by decide)]
  | equal t s => simp [formulaW, ht, mark, fix 7 (by decide) (by decide)]
  | rel r _ => exact r.elim
  | imp _ _ h₁ h₂ => simp [formulaW, h₁, h₂, mark, fix 8 (by decide) (by decide)]
  | all _ h => simp [formulaW, h, mark, fix 9 (by decide) (by decide)]

private theorem termSub {α β : Type} (v : β → Word) (f : α → ArithmeticLanguage.Term β)
    (t : ArithmeticLanguage.Term α) : termW v (t.subst f) = termW (fun a ↦ termW v (f a)) t := by
  induction t with
  | var i => rfl
  | func f ts ih => cases f <;> simp only [Term.subst, termW, ih]

private theorem formInst {α : Type} (v : α → Word) (b : ℕ → Word) (s : ArithmeticLanguage.Term α) :
    ∀ {m} (p : ArithmeticLanguage.BoundedFormula α (m+1)),
    formulaW v b (instantiate s p) = formulaW v (fun i ↦ if i = 0 then termW v s else b (i-1)) p
  | _, .falsum => by rw [instantiate_falsum]; rfl
  | _, .equal t u => by
    have ht {m : ℕ} (r : ArithmeticLanguage.Term (α ⊕ Fin (m+1))) :
        termW (Sum.elim v (fun j ↦ b j.val)) (instantiateTerm s r) =
          termW (Sum.elim v (fun j ↦ if j.val = 0 then termW v s else b (j.val-1))) r := by
      rw [instantiateTerm, termSub]
      congr 1
      funext i
      cases i with
      | inl i => rfl
      | inr j =>
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · simp [termW_relabel, Function.comp_def]
        · simp [termW]
    simp only [instantiate_equal, formulaW, ht]
  | _, .rel r _ => r.elim
  | _, .imp p q => by simp only [instantiate_imp, formulaW, formInst v b s p, formInst v b s q]
  | _, .all p => by simp only [instantiate_all, formulaW, formInst v b s p]

private theorem formSucc {α : Type} (v : α → Word) (b : ℕ → Word) :
    ∀ {m} (p : ArithmeticLanguage.BoundedFormula α (m+1)),
    formulaW v b (substBoundFormula Arithmetic.succBvar p) =
      formulaW v (fun i ↦ if i = 0 then b 0 ++ mark 3 else b i) p
  | _, .falsum => by rw [substBoundFormula]; rfl
  | _, .equal t u => by
    have ht {m : ℕ} (r : ArithmeticLanguage.Term (α ⊕ Fin (m+1))) :
        termW (Sum.elim v (fun j ↦ b j.val)) (substBoundTerm Arithmetic.succBvar r) =
          termW (Sum.elim v (fun j ↦ if j.val = 0 then b 0 ++ mark 3 else b j.val)) r := by
      rw [substBoundTerm, termSub]
      congr 1; funext i
      cases i with
      | inl i => rfl
      | inr j => refine Fin.cases (by rfl) (fun j ↦ ?_) j; simp [termW]
    simp only [substBoundFormula, formulaW, ht]
  | _, .rel r _ => r.elim
  | _, .imp p q => by simp only [substBoundFormula, formulaW, formSucc v b p, formSucc v b q]
  | _, .all p => by simp only [substBoundFormula, formulaW, formSucc v b p]

private theorem relabelWords {α β : Type} {k n : ℕ} (v : β → Word) (b : ℕ → Word)
    (r : α → β ⊕ Fin k) (p : ArithmeticLanguage.BoundedFormula α n) :
    formulaW v b (p.relabel r) = formulaW (Sum.elim v (fun i ↦ b i.val) ∘ r) (fun i ↦ b (k+i))
        p := by
  have ht {n : ℕ} : (Sum.elim v (fun i : Fin (k+n) ↦ b i.val)) ∘ BoundedFormula.relabelAux r n =
      Sum.elim (Sum.elim v (fun i ↦ b i.val) ∘ r) (fun i : Fin n ↦ b (k+i.val)) := by
    funext i
    cases i with
    | inl i => cases h : r i <;> simp [BoundedFormula.relabelAux, Function.comp_def, h]
    | inr i => simp [BoundedFormula.relabelAux, Function.comp_def, Fin.natAdd]
  induction p with
  | falsum => rfl
  | equal t u =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, formulaW, termW_relabel, ht]
  | rel r _ => exact r.elim
  | imp _ _ h₁ h₂ => simp only [BoundedFormula.relabel_imp, formulaW, h₁, h₂]
  | all _ h => simp only [BoundedFormula.relabel_all, formulaW, h]

private theorem allWords {k : ℕ} (p : ArithmeticLanguage.BoundedFormula Empty k) :
    formulaW Empty.elim boundW p.alls = formulaW Empty.elim boundW p ++ List.replicate k (9,0) := by
  induction k with
  | zero => simp [BoundedFormula.alls]
  | succ k ih =>
    rw [BoundedFormula.alls, ih]; simp [formulaW, mark, List.replicate_succ, List.append_assoc]

private def impW (p q : Word) := p ++ q ++ mark 8
private def allW (p : Word) := p ++ mark 9
private def equalW (t u : Word) := t ++ u ++ mark 7
private def notW (p : Word) := impW p (mark 6)
private def paramW (k : ℕ) (w : Word) := w.flatMap (fun p ↦
  if p.1 = 0 then boundW p.2 else if p.1 = 1 then boundW (k+p.2) else [p])
private def succW (w : Word) := w.flatMap (fun p ↦ if p = (1,0) then boundW 0 ++ mark 3 else [p])
private def inductionW (k : ℕ) (w : Word) : Word :=
  impW (paramW k (instWord (mark 2) w))
    (impW (allW (impW (paramW k w) (paramW k (succW w)))) (allW (paramW k w)))
    ++ List.replicate k (9,0)

private theorem param_word {k n : ℕ} (p : ArithmeticLanguage.BoundedFormula (Fin k) n) :
    paramW k (formulaW (fun i : Fin k ↦ freeW i.val) boundW p) =
    formulaW (fun i : Fin k ↦ boundW i.val) (fun i ↦ boundW (k+i)) p := by
  unfold paramW
  rw [formRemap _ _ _ (fun a l h ↦ by simp [mark, show a ≠ 0 by omega, show a ≠ 1 by omega])]
  simp [freeW, boundW]

private theorem word_induction {k : ℕ} (p : ArithmeticLanguage.BoundedFormula (Fin k) 1) :
    formulaW Empty.elim boundW (Arithmetic.inductionAxiom p) =
      inductionW k (formulaW (fun i : Fin k ↦ freeW i.val) boundW p) := by
  let v : Fin k → Word := fun i ↦ freeW i.val
  have hbase : instWord (mark 2) (formulaW v boundW p) = formulaW v boundW
      (instantiate Arithmetic.zeroTerm p) := by
    rw [formInst, instWord, formRemap _ _ _ (fun a l h ↦ by simp [mark, show a ≠ 1 by omega])]
    simp [v, freeW, boundW, termW, Arithmetic.zeroTerm, mark]
  have hs : succW (formulaW v boundW p) =
      formulaW v boundW (substBoundFormula Arithmetic.succBvar p) := by
    rw [formSucc, succW, formRemap _ _ _ (fun a l h ↦ by simp [mark, show a ≠ 1 by omega])]
    simp [v, freeW, boundW, mark, Prod.ext_iff]
  change _ = inductionW k (formulaW v boundW p)
  rw [Arithmetic.inductionAxiom, allWords, inductionW, hbase, hs]
  have par {m : ℕ} (q : ArithmeticLanguage.BoundedFormula (Fin k) m) :
      paramW k (formulaW v boundW q) =
        formulaW (fun i : Fin k ↦ boundW i.val) (fun i ↦ boundW (k+i)) q := param_word q
  simp only [formulaW, relabelWords, impW, allW, par, Nat.add_zero, Function.comp_def, Sum.elim_inr]


private theorem embedded_word (s : ASent) : formulaW freeW boundW (embed s) =
    formulaW Empty.elim boundW s := by
  rw [embed, Formula.relabel, relabelWords]
  congr 1
  · exact Subsingleton.elim _ _
  · funext i; simp

private theorem tokenFreeTm {m : ℕ} (t : ArithmeticLanguage.Term (ℕ ⊕ Fin m)) (x : ℕ) :
    (0,x) ∈ termW (Sum.elim freeW (fun i ↦ boundW i.val)) t ↔ x ∈ t.varFinsetLeft := by
  induction t with
  | var i => cases i <;> simp [termW, freeW, boundW, Term.varFinsetLeft]
  | func f ts ih =>
    cases f <;> simp [termW, Term.varFinsetLeft, mark, ih, Fin.exists_fin_succ]

private theorem tokenFree {n : ℕ} (p : ArithmeticLanguage.BoundedFormula ℕ n) (x : ℕ) :
    (0,x) ∈ formulaW freeW boundW p ↔ x ∈ p.freeVarFinset := by
  induction p with
  | falsum => simp [formulaW, mark, BoundedFormula.freeVarFinset]
  | equal t u => simp [formulaW, mark, BoundedFormula.freeVarFinset, tokenFreeTm]
  | rel r _ => exact r.elim
  | imp _ _ h₁ h₂ => simp [formulaW, mark, BoundedFormula.freeVarFinset, h₁, h₂]
  | all _ h => simp [formulaW, mark, BoundedFormula.freeVarFinset, h]

private abbrev FV : ℕ → Type | 0 => ℕ | k+1 => Fin k
private abbrev vindex : ∀ {k}, FV k → ℕ | 0, i => i | _+1, i => i.val
private def vword (k : ℕ) (a : FV k) := freeW (vindex (k := k) a)
private def wt {k n : ℕ} := termW (Sum.elim (vword k) (fun i : Fin n ↦ boundW i.val))
private def wf {k n : ℕ} := @formulaW (FV k) (vword k) boundW n
private abbrev ofm {n : ℕ} := @formulaW ℕ freeW boundW n
private abbrev otm := @termW ℕ freeW

private abbrev Key := ℕ × ℕ × ℕ × List Word × Word
private instance : DecidableEq Key := fun a b ↦
  decidable_of_iff (Encodable.encode a = Encodable.encode b) Encodable.encode_injective.eq_iff
private def kt (k n : ℕ) (w : Word) : Key := (0,k,n,[],w)
private def kf (k n : ℕ) (w : Word) : Key := (1,k,n,[],w)
private def kc (g : List Word) : Key := (2,0,0,g,[])
private def kl (w : Word) : Key := (3,0,0,[],w)
private def ks (g : List Word) (w : Word) : Key := (4,0,0,g,w)
private def kr (w : Word) : Key := (5,0,0,[],w)

private def Good : Key → Prop
  | (0,k,n,_,w) => ∃ t : ArithmeticLanguage.Term (FV k ⊕ Fin n), wt t = w
  | (1,k,n,_,w) => ∃ p : ArithmeticLanguage.BoundedFormula (FV k) n, wf p = w
  | (2,_,_,g,_) => ∃ d : List AF, d.map ofm = g
  | (3,_,_,_,w) => ∃ p : AF, ofm p = w ∧ claimTruth (.leaf p)
  | (4,_,_,g,w) => ∃ (d : List AF) (p : AF), d.map ofm = g ∧ ofm p = w ∧ Derivable d p
  | (5,_,_,_,w) => ∃ p : AF, ofm p = w ∧ Provable (embed '' Arithmetic.PATheory) p
  | _ => False

private def encClaim : Claim → Key
  | .leaf p => kl (ofm p)
  | .seq g p => ks (g.map ofm) (ofm p)
  | .result p => kr (ofm p)

private theorem list_words_inj : Function.Injective (List.map (ofm (n := 0))) := by
  intro l m h
  induction l generalizing m with
  | nil => cases m <;> simp_all
  | cons a l ih =>
    cases m with
    | nil => simp at h
    | cons b m =>
      obtain ⟨hab, hlm⟩ := List.cons.inj h
      rw [word_injective hab, ih hlm]

private theorem good_claim (c : Claim) : Good (encClaim c) ↔ claimTruth c := by
  cases c with
  | leaf p =>
    refine ⟨?_, fun h ↦ ⟨p,rfl,h⟩⟩
    rintro ⟨q,e,h⟩; exact word_injective e ▸ h
  | seq d p =>
    refine ⟨?_, fun h ↦ ⟨d,p,rfl,rfl,h⟩⟩
    rintro ⟨e,q,he,hq,h⟩; exact list_words_inj he ▸ word_injective hq ▸ h
  | result s =>
    refine ⟨?_, fun h ↦ ⟨s,rfl,h⟩⟩
    rintro ⟨q,e,h⟩; exact word_injective e ▸ h

private theorem free_ok {k : ℕ} (i : FV k) : k = 0 ∨ vindex (k := k) i < k - 1 := by
  cases k with | zero => exact Or.inl rfl | succ k => exact Or.inr i.isLt

private theorem get_free {k i : ℕ} (h : k = 0 ∨ i < k - 1) : ∃ a : FV k, vindex (k := k) a = i := by
  cases k with | zero => exact ⟨i,rfl⟩ | succ k => exact ⟨⟨i, by omega⟩,rfl⟩

private abbrev SArg := ℕ × ℕ × ℕ × Word × Word × List Word
-- The syntax clauses produce terms and formulas indexed by their bounds. A zero free-variable
-- index selects all naturals; a successor selects a finite parameter type. Bound-variable
-- levels remain separate. The last two clauses certify lists of well-formed hypotheses.
private def makeSyn (op : Fin 12) (a : SArg) : List Key × Key :=
  let k := a.1
  let n := a.2.1
  let i := a.2.2.1
  let u := a.2.2.2.1
  let v := a.2.2.2.2.1
  let g := a.2.2.2.2.2
  ![if k = 0 ∨ i < k-1 then ([],kt k n (freeW i)) else ([],kt k n (mark 2)),
    if i < n then ([],kt k n (boundW i)) else ([],kt k n (mark 2)),
    ([],kt k n (mark 2)), ([kt k n u],kt k n (u ++ mark 3)),
    ([kt k n u,kt k n v],kt k n (u ++ v ++ mark 4)),
    ([kt k n u,kt k n v],kt k n (u ++ v ++ mark 5)),
    ([],kf k n (mark 6)), ([kt k n u, kt k n v],kf k n (equalW u v)),
    ([kf k n u,kf k n v],kf k n (impW u v)), ([kf k (n+1) u],kf k n (allW u)),
    ([],kc []), ([kf 0 0 u,kc g],kc (u :: g))] op

private theorem syn_sound (op : Fin 12) (a : SArg) (h : ∀ e ∈ (makeSyn op a).1, Good e) :
    Good (makeSyn op a).2 := by
  obtain ⟨k,n,i,u,v,g⟩ := a
  fin_cases op
  · by_cases b : k = 0 ∨ i < k-1
    · obtain ⟨x,hx⟩ := get_free b
      change Good (if _ then _ else _ : List Key × Key).2
      rw [ite_eq_left b]
      exact ⟨.var (.inl x), by change freeW (vindex (k := k) x) = freeW i; rw [hx]⟩
    · change Good (if _ then _ else _ : List Key × Key).2
      rw [ite_eq_right b]; exact ⟨Arithmetic.zeroTerm,rfl⟩
  · by_cases b : i < n
    · change Good (if _ then _ else _ : List Key × Key).2
      rw [ite_eq_left b]; exact ⟨.var (.inr ⟨i,b⟩),rfl⟩
    · change Good (if _ then _ else _ : List Key × Key).2
      rw [ite_eq_right b]; exact ⟨Arithmetic.zeroTerm,rfl⟩
  · exact ⟨Arithmetic.zeroTerm,rfl⟩
  · obtain ⟨t,rfl⟩ := h (kt k n u) List.mem_cons_self
    exact ⟨.func .succ ![t],rfl⟩
  · obtain ⟨s,rfl⟩ := h (kt k n u) List.mem_cons_self
    obtain ⟨t,rfl⟩ := h (kt k n v) (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨.func .add ![s,t],rfl⟩
  · obtain ⟨s,rfl⟩ := h (kt k n u) List.mem_cons_self
    obtain ⟨t,rfl⟩ := h (kt k n v) (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨.func .mul ![s,t],rfl⟩
  · exact ⟨.falsum,rfl⟩
  · obtain ⟨s,rfl⟩ := h (kt k n u) List.mem_cons_self
    obtain ⟨t,rfl⟩ := h (kt k n v) (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨.equal s t,rfl⟩
  · obtain ⟨p,rfl⟩ := h (kf k n u) List.mem_cons_self
    obtain ⟨q,rfl⟩ := h (kf k n v) (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨.imp p q,rfl⟩
  · obtain ⟨p,rfl⟩ := h (kf k (n+1) u) List.mem_cons_self
    exact ⟨.all p,rfl⟩
  · exact ⟨[],rfl⟩
  · obtain ⟨p,rfl⟩ := h (kf 0 0 u) List.mem_cons_self
    obtain ⟨d,rfl⟩ := h (kc g) (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨p :: d,rfl⟩

private theorem syn_term {P : Key → Prop} (h : ∀ i a, (∀ e ∈ (makeSyn i a).1, P e) → P (makeSyn i
    a).2)
    {k n : ℕ} (t : ArithmeticLanguage.Term (FV k ⊕ Fin n)) : P (kt k n (wt t)) := by
  induction t with
  | var j =>
    cases j with
    | inl j =>
      have hh := h 0 (k,n,vindex (k := k) j,[],[],[])
      simpa [makeSyn, free_ok j, wt, termW, vword] using hh
    | inr j =>
      have hh := h 1 (k,n,j.val,[],[],[])
      simpa [makeSyn, j.isLt, wt, termW] using hh
  | func f ts ih =>
    cases f with
    | zero => exact h 2 (k,n,0,[],[],[]) (by simp [makeSyn])
    | succ => exact h 3 (k,n,0,wt (ts 0),[],[]) (by simpa [makeSyn] using ih 0)
    | add =>
      exact h 4 (k,n,0,wt (ts 0),wt (ts 1),[]) (by simpa [makeSyn] using And.intro (ih 0) (ih 1))
    | mul =>
      exact h 5 (k,n,0,wt (ts 0),wt (ts 1),[]) (by simpa [makeSyn] using And.intro (ih 0) (ih 1))

private theorem syn_form {P : Key → Prop} (h : ∀ i a, (∀ e ∈ (makeSyn i a).1, P e) → P (makeSyn i
    a).2)
    {k n : ℕ} (p : ArithmeticLanguage.BoundedFormula (FV k) n) : P (kf k n (wf p)) := by
  induction p with
  | falsum => exact h 6 (k,_,0,[],[],[]) (by simp [makeSyn])
  | equal t u =>
    exact h 7 (k,_,0,wt t,wt u,[]) (by simpa [makeSyn] using And.intro (syn_term h t) (syn_term h
      u))
  | rel r _ => exact r.elim
  | imp p q ip iq => exact h 8 (k,_,0,wf p,wf q,[]) (by simpa [makeSyn] using And.intro ip iq)
  | all p ih => exact h 9 (k,_,0,wf p,[],[]) (by simpa [makeSyn] using ih)

private theorem syn_ctx {P : Key → Prop} (h : ∀ i a, (∀ e ∈ (makeSyn i a).1, P e) → P (makeSyn i
    a).2)
    (d : List AF) : P (kc (d.map ofm)) := by
  induction d with
  | nil => exact h 10 (0,0,0,[],[],[]) (by simp [makeSyn])
  | cons p d ih =>
    apply h 11 (0,0,0,ofm p,[],d.map ofm)
    have pp : P (kf 0 0 (ofm p)) := syn_form (k := 0) h p
    simpa [makeSyn] using And.intro pp ih

/-! Primitive-recursive operations used to form rule instances. Only a fixed finite number of
rule shapes is selected; the formula words and the list of hypotheses have no size bound. -/

attribute [local fun_prop] Primrec Primrec.id Primrec.const Primrec.fst Primrec.snd Primrec.pair
    Primrec.comp

@[local fun_prop] private theorem appPR {X A : Type} [Primcodable X] [Primcodable A]
    {f g : X → List A} (hf : Primrec f) (hg : Primrec g) : Primrec (fun x ↦ f x ++ g x) :=
  Primrec.list_append.comp hf hg
@[local fun_prop] private theorem consPR {X A : Type} [Primcodable X] [Primcodable A]
    {f : X → A} {g : X → List A} (hf : Primrec f) (hg : Primrec g) : Primrec (fun x ↦ f x :: g x) :=
  Primrec.list_cons.comp hf hg
@[local fun_prop] private theorem addPR {X : Type} [Primcodable X] {f g : X → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x ↦ f x + g x) := Primrec.nat_add.comp hf hg
@[local fun_prop] private theorem subPR {X : Type} [Primcodable X] {f g : X → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x ↦ f x - g x) := Primrec.nat_sub.comp hf hg
@[local fun_prop] private theorem itePR {X Y : Type} [Primcodable X] [Primcodable Y]
    {p : X → Prop} [DecidablePred p] {f g : X → Y} (h : Primrec (fun x ↦ decide (p x)))
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x ↦ if p x then f x else g x) := Primrec.ite
        h.primrecPred hf hg
@[local fun_prop] private theorem eqPR {X A : Type} [Primcodable X] [Primcodable A] [DecidableEq A]
    {f g : X → A} (hf : Primrec f) (hg : Primrec g) : Primrec (fun x ↦ decide (f x = g x)) :=
  (Primrec.eq.comp hf hg).decide
@[local fun_prop] private theorem ltPR {X : Type} [Primcodable X] {f g : X → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x ↦ decide (f x < g x)) :=
        (Primrec.nat_lt.comp hf hg).decide
@[local fun_prop] private theorem orPR {X : Type} [Primcodable X] {p q : X → Prop}
    [DecidablePred p] [DecidablePred q] (hp : Primrec (fun x ↦ decide (p x)))
    (hq : Primrec (fun x ↦ decide (q x))) : Primrec (fun x ↦ decide (p x ∨ q x)) :=
  (hp.primrecPred.or hq.primrecPred).decide
@[local fun_prop] private theorem memPR {X A : Type} [Primcodable X] [Primcodable A] [DecidableEq A]
    {f : X → A} {g : X → List A} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x ↦ decide (f x ∈ g x)) := by
  have h := (Primrec.nat_lt.comp (Primrec.list_idxOf.comp hf hg) (Primrec.list_length.comp
      hg)).decide
  exact h.of_eq fun x ↦ by simp [List.idxOf_lt_length_iff]
@[local fun_prop] private theorem ntPR {X : Type} [Primcodable X] {p : X → Prop}
    [DecidablePred p] (hp : Primrec (fun x ↦ decide (p x))) : Primrec (fun x ↦ decide (¬p x)) :=
  hp.primrecPred.not.decide
@[local fun_prop] private theorem andPR {X : Type} [Primcodable X] {p q : X → Prop}
    [DecidablePred p] [DecidablePred q] (hp : Primrec (fun x ↦ decide (p x)))
    (hq : Primrec (fun x ↦ decide (q x))) : Primrec (fun x ↦ decide (p x ∧ q x)) :=
  (hp.primrecPred.and hq.primrecPred).decide

private theorem finitePR {I X Y : Type} [Finite I] [Primcodable I] [Primcodable X] [Primcodable Y]
    [Inhabited Y] (f : I → X → Y) (hf : ∀ i, Primrec (f i)) :
    Primrec (fun p : I × X ↦ f p.1 p.2) := by
  classical
  let _ := Fintype.ofFinite I
  have h (s : Finset I) : Primrec (fun p : I × X ↦ if p.1 ∈ s then f p.1 p.2 else default) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Primrec.const (α := I × X) (default : Y))
    | @insert i s hi ih =>
      refine (Primrec.ite (Primrec.eq.comp Primrec.fst (.const i)) ((hf i).comp Primrec.snd)
          ih).of_eq ?_
      intro p; by_cases e : p.1 = i <;> simp [e]
  simpa using h Finset.univ

private theorem synPR : Primrec (fun p : Fin 12 × SArg ↦ makeSyn p.1 p.2) := by
  apply finitePR
  intro i
  fin_cases i <;> unfold makeSyn <;>
    dsimp [kt, kf, kc, freeW, boundW, equalW, impW, allW] <;> fun_prop

@[local fun_prop] private theorem instPR {X : Type} [Primcodable X] {s w : X → Word}
    (hs : Primrec s) (hw : Primrec w) : Primrec (fun x ↦ instWord (s x) (w x)) := instWordPR.comp
        hs hw

@[local fun_prop] private theorem scPR {X : Type} [Primcodable X] {w : X → Word} (hw : Primrec w) :
    Primrec (fun x ↦ succW (w x)) := by
  apply Primrec.list_flatMap hw
  change Primrec (fun p : X × Token ↦ if p.2 = (1,0) then boundW 0 ++ mark 3 else [p.2])
  fun_prop

@[local fun_prop] private theorem parPR {X : Type} [Primcodable X] {k : X → ℕ} {w : X → Word}
    (hk : Primrec k) (hw : Primrec w) : Primrec (fun x ↦ paramW (k x) (w x)) := by
  apply Primrec.list_flatMap hw
  change Primrec (fun p : X × Token ↦ if p.2.1 = 0 then [(1,p.2.2)] else
    if p.2.1 = 1 then [(1,k p.1 + p.2.2)] else [p.2])
  fun_prop (disch := assumption)

@[local fun_prop] private theorem repPR {X A : Type} [Primcodable X] [Primcodable A]
    {k : X → ℕ} (hk : Primrec k) (a : A) : Primrec (fun x ↦ List.replicate (k x) a) := by
  refine (Primrec.nat_iterate hk (Primrec.const ([] : List A))
    (Primrec.list_cons.comp (Primrec.const a) Primrec.snd).to₂).of_eq ?_
  intro x; generalize k x = n; induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ]

@[local fun_prop] private theorem axPR {X : Type} [Primcodable X] {k : X → ℕ} {w : X → Word}
    (hk : Primrec k) (hw : Primrec w) : Primrec (fun x ↦ inductionW (k x) (w x)) := by
  unfold inductionW impW allW
  fun_prop (disch := assumption)

private structure PEnv where
  k : ℕ
  x : ℕ
  g : List AF
  p : AF
  q : AF
  b : AB
  s : AT
  t : AT
  z : ArithmeticLanguage.BoundedFormula (Fin k) 1

private def emptyEnv (k : ℕ) : PEnv :=
  ⟨k,0,[],⊥,⊥,⊥,Arithmetic.zeroTerm,Arithmetic.zeroTerm,⊥⟩

private abbrev WEnv := ℕ × ℕ × List Word × Word × Word × Word × Word × Word × Word
private def packEnv (e : PEnv) : WEnv :=
  (e.k,e.x,e.g.map ofm,ofm e.p,ofm e.q,ofm e.b,otm e.s,otm e.t,wf (k := e.k+1) e.z)

-- Use one record shape for every deduction rule. Certifying even the unused fields makes
-- every admitted word record the image of a typed record; emptyEnv provides valid fillers.
private def guards (a : WEnv) : List Key :=
  let k := a.1
  let g := a.2.2.1
  let p := a.2.2.2.1
  let q := a.2.2.2.2.1
  let b := a.2.2.2.2.2.1
  let s := a.2.2.2.2.2.2.1
  let t := a.2.2.2.2.2.2.2.1
  let z := a.2.2.2.2.2.2.2.2
  [kc g,kf 0 0 p,kf 0 0 q,kf 0 1 b,kt 0 0 s,kt 0 0 t,kf (k+1) 1 z]

private theorem unscopedTerm (w : Word) (h : Good (kt 0 0 w)) : ∃ t : AT, otm t = w := by
  obtain ⟨t,rfl⟩ := h
  refine ⟨t.relabel (Sum.elim id Fin.elim0), ?_⟩
  unfold otm wt
  rw [termW_relabel]
  congr 1; funext i; cases i with | inl i => rfl | inr i => exact i.elim0

private theorem valid_guards (a : WEnv) (h : ∀ f ∈ guards a, Good f) : ∃ e, packEnv e = a := by
  obtain ⟨k,x,g,p,q,b,s,t,z⟩ := a
  obtain ⟨gg,rfl⟩ := h (kc g) (by simp [guards])
  obtain ⟨pp,rfl⟩ := h (kf 0 0 p) (by simp [guards])
  obtain ⟨qq,rfl⟩ := h (kf 0 0 q) (by simp [guards])
  obtain ⟨bb,rfl⟩ := h (kf 0 1 b) (by simp [guards])
  obtain ⟨ss,rfl⟩ := unscopedTerm s (h (kt 0 0 s) (by simp [guards]))
  obtain ⟨tt,rfl⟩ := unscopedTerm t (h (kt 0 0 t) (by simp [guards]))
  obtain ⟨zz,rfl⟩ := h (kf (k+1) 1 z) (by simp [guards])
  exact ⟨⟨k,x,gg,pp,qq,bb,ss,tt,zz⟩,rfl⟩

private def actOf (i : Fin 17) (e : PEnv) : Action :=
  ![.leaf .one,.leaf .two,.leaf .three,.leaf .four,.leaf .five,.leaf .six,.leaf .seven,
    .leaf (.ind e.k e.z),.ax e.g e.p,.impI e.g e.p e.q,.impE e.g e.p e.q,
    .absurdity e.g e.p,.allI e.g e.b e.x,.allE e.g e.b e.t,.refl e.g e.t,
    .subst e.g e.b e.s e.t,.finish e.g e.p] i

private theorem act_onto (a : Action) : ∃ i e, actOf i e = a := by
  cases a with
  | leaf a => cases a with
    | one => exact ⟨0,emptyEnv 0,rfl⟩
    | two => exact ⟨1,emptyEnv 0,rfl⟩
    | three => exact ⟨2,emptyEnv 0,rfl⟩
    | four => exact ⟨3,emptyEnv 0,rfl⟩
    | five => exact ⟨4,emptyEnv 0,rfl⟩
    | six => exact ⟨5,emptyEnv 0,rfl⟩
    | seven => exact ⟨6,emptyEnv 0,rfl⟩
    | ind k z => exact ⟨7,{ emptyEnv k with z := z },rfl⟩
  | ax g p => exact ⟨8,{ emptyEnv 0 with g := g,p := p },rfl⟩
  | impI g p q => exact ⟨9,{ emptyEnv 0 with g := g,p := p,q := q },rfl⟩
  | impE g p q => exact ⟨10,{ emptyEnv 0 with g := g,p := p,q := q },rfl⟩
  | absurdity g p => exact ⟨11,{ emptyEnv 0 with g := g,p := p },rfl⟩
  | allI g b x => exact ⟨12,{ emptyEnv 0 with g := g,b := b,x := x },rfl⟩
  | allE g b t => exact ⟨13,{ emptyEnv 0 with g := g,b := b,t := t },rfl⟩
  | refl g t => exact ⟨14,{ emptyEnv 0 with g := g,t := t },rfl⟩
  | subst g b s t => exact ⟨15,{ emptyEnv 0 with g := g,b := b,s := s,t := t },rfl⟩
  | finish g p => exact ⟨16,{ emptyEnv 0 with g := g,p := p },rfl⟩

private def seqW (l : List Key) (c : Key) (p : Prop) [Decidable p] : List Key × Key :=
  (if p then l else [c], c)
private def leafW (a : AxiomTag) := kl (ofm (embed (axValue a)))
private def coreRule (op : Fin 17) (a : WEnv) : List Key × Key :=
  let k := a.1
  let x := a.2.1
  let g := a.2.2.1
  let p := a.2.2.2.1
  let q := a.2.2.2.2.1
  let b := a.2.2.2.2.2.1
  let s := a.2.2.2.2.2.2.1
  let t := a.2.2.2.2.2.2.2.1
  let z := a.2.2.2.2.2.2.2.2
  ![([],leafW .one),([],leafW .two),([],leafW .three),([],leafW .four),([],leafW .five),
    ([],leafW .six),([],leafW .seven),([],kl (inductionW k z)),
    seqW [] (ks g p) (p ∈ g),
    ([ks (p :: g) q],ks g (impW p q)),([ks g (impW p q),ks g p],ks g q),
    ([ks (notW p :: g) (mark 6)],ks g p),
    seqW [ks g (instWord (freeW x) b)] (ks g (allW b)) ((0,x) ∉ g.flatten ∧ (0,x) ∉ b),
    ([ks g (allW b)],ks g (instWord t b)),([],ks g (equalW t t)),
    ([ks g (equalW s t),ks g (instWord s b)],ks g (instWord t b)),
    (ks g p :: g.map kl,kr p)] op

private def liftPair (a : List Claim × Claim) := (a.1.map encClaim,encClaim a.2)
private theorem eq_words (s t : AT) : ofm (s.equal t) = equalW (otm s) (otm t) := by
  simp only [Term.equal, Term.bdEqual, formulaW, termW_relabel, equalW]
  rfl
private theorem open_emb (s : ASent) : ofm (embed s) = formulaW Empty.elim boundW s :=
  embedded_word s
private theorem open_inst (t : AT) (b : AB) : ofm (instantiate t b) = instWord (otm t) (ofm b) :=
  word_instantiate t b
-- The two decision procedures need not reduce to the same implementation. Eliminate the
-- decisions themselves; agreement of the propositions is enough to transport the branch.
private theorem mapIf {p q : Prop} (d : Decidable p) (e : Decidable q)
    {x y : List Key} {k : Key} {s t : List Claim} {c : Claim} (hp : p ↔ q)
    (hx : x = s.map encClaim) (hy : y = t.map encClaim) (hk : k = encClaim c) :
    (@ite _ p d x y, k) = ((@ite _ q e s t).map encClaim, encClaim c) := by
  cases d with
  | isTrue h => cases e with
    | isTrue _ => exact Prod.ext hx hk
    | isFalse h' => exact (h' (hp.mp h)).elim
  | isFalse h => cases e with
    | isTrue h' => exact (h (hp.mpr h')).elim
    | isFalse _ => exact Prod.ext hy hk

private theorem core_map [DecidableEq AF] (i : Fin 17) (e : PEnv) :
    coreRule i (packEnv e) = liftPair (actionRule (actOf i e)) := by
  have hg : ofm e.p ∈ e.g.map ofm ↔ e.p ∈ e.g := by
    rw [List.mem_map]; exact ⟨fun ⟨a,ha,he⟩ ↦ word_injective he ▸ ha, fun h ↦ ⟨_,h,rfl⟩⟩
  have hv : ((0,e.x) ∉ (e.g.map ofm).flatten ∧ (0,e.x) ∉ ofm e.b) ↔
      ((∀ a ∈ e.g, e.x ∉ a.freeVarFinset) ∧ e.x ∉ e.b.freeVarFinset) := by
    simp [List.mem_flatten, tokenFree]
  fin_cases i
  all_goals try rfl
  · change ([], kl (inductionW e.k _)) = ([], kl (ofm (embed (Arithmetic.inductionAxiom e.z))))
    rw [open_emb, word_induction]
    rfl
  · change seqW [] _ (ofm e.p ∈ e.g.map ofm) = liftPair (sequent [] _ (e.p ∈ e.g))
    by_cases h : e.p ∈ e.g
    · simp [seqW, sequent, liftPair, h, hg.mpr h, encClaim, packEnv]
    · simp [seqW, sequent, liftPair, h, mt hg.mp h, encClaim, packEnv]
  · change seqW [_] _ _ = liftPair (sequent [_] _ _)
    unfold seqW liftPair sequent
    dsimp only [packEnv]
    refine mapIf _ _ ?_ ?_ ?_ ?_
    · exact hv
    · exact congrArg (fun w ↦ [ks (e.g.map ofm) w]) (open_inst (.var e.x) e.b).symm
    · rfl
    · rfl
  · change ([ks _ _], ks _ _) = ([ks _ _], ks _ (ofm (instantiate e.t e.b)))
    rw [open_inst]; rfl
  · change ([], ks _ _) = ([], ks _ (ofm (e.t.equal e.t)))
    rw [eq_words]; rfl
  · change ([ks _ _,ks _ _], ks _ _) = ([ks _ (ofm (e.s.equal e.t)),ks _ (ofm (instantiate e.s
      e.b))],
      ks _ (ofm (instantiate e.t e.b)))
    rw [eq_words, open_inst, open_inst]; rfl
  · change (ks _ _ :: (e.g.map ofm).map kl, _) = (ks _ _ :: (e.g.map Claim.leaf).map encClaim, _)
    rw [List.map_map, List.map_map]; rfl

-- A logical step can fire only after all syntactic guards and all actual premises have fired.
private def logicRule (a : Fin 17 × WEnv) : List Key × Key :=
  let r := coreRule a.1 a.2
  (guards a.2 ++ r.1,r.2)
private abbrev Index := (Fin 12 × SArg) ⊕ (Fin 17 × WEnv)
private instance : Primcodable Index := by
  unfold Index SArg WEnv Word Token
  infer_instance
private def rules : Index → List Key × Key := Sum.elim (fun a ↦ makeSyn a.1 a.2) logicRule
private abbrev Has := hasCertificate rules

private theorem syntax_step (i : Fin 12) (a : SArg) (h : ∀ f ∈ (makeSyn i a).1, Has f) :
    Has (makeSyn i a).2 := certificate_step (rule := rules) (.inl (i,a)) h

private theorem has_guards (e : PEnv) : ∀ a ∈ guards (packEnv e), Has a := by
  have ht (t : AT) : Has (kt 0 0 (otm t)) := by
    have h := syn_term (k := 0) (n := 0) syntax_step (t.relabel Sum.inl)
    have eq : wt (k := 0) (n := 0) (t.relabel Sum.inl) = otm t := by
      unfold wt otm
      rw [termW_relabel]; rfl
    rwa [eq] at h
  simp only [guards, packEnv, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
  exact And.intro (syn_ctx syntax_step e.g)
    ⟨syn_form (k := 0) syntax_step e.p,syn_form (k := 0) syntax_step e.q,
      syn_form (k := 0) syntax_step e.b,ht e.s,ht e.t,syn_form (k := e.k+1) syntax_step e.z⟩

private theorem numeric_sound {a : Key} (ha : Has a) : Good a := by
  classical
  apply certificate_sound rules _ ha
  rintro (⟨i,z⟩ | ⟨i,z⟩) h
  · exact syn_sound i z h
  · obtain ⟨e,rfl⟩ := valid_guards z (fun f hf ↦ h f (List.mem_append_left _ hf))
    change Good (coreRule i (packEnv e)).2
    rw [core_map]
    apply (good_claim _).mpr (action_sound _ ?_)
    intro c hc
    apply (good_claim c).mp
    apply h (encClaim c) (List.mem_append_right _ ?_)
    rw [core_map]
    exact List.mem_map_of_mem hc

private theorem map_certificate [DecidableEq AF] [DecidableEq Claim] {c : Claim}
    (hc : hasCertificate actionRule c) : Has (encClaim c) := by
  apply certificate_sound actionRule (P := fun c ↦ Has (encClaim c)) _ hc
  intro a ha
  obtain ⟨i,e,rfl⟩ := act_onto a
  have hcore := core_map i e
  have eq := congrArg Prod.snd hcore
  change _ = encClaim _ at eq
  rw [← eq]
  apply certificate_step (rule := rules) (.inr (i,packEnv e))
  intro f hf
  rcases List.mem_append.mp hf with hg | hp
  · exact has_guards e f hg
  · rw [hcore] at hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact ha c hc

private theorem result_iff (s : ASent) : Has (kr (ofm (embed s))) ↔ PAProvable s := by
  classical
  exact ⟨fun h ↦ (good_claim (.result (embed s))).mp (numeric_sound h),
    fun h ↦ map_certificate ((pa_certificate_iff s).mpr h)⟩

@[local fun_prop] private theorem elemPR {X A : Type} [Primcodable X] [Primcodable A]
    [BEq A] [LawfulBEq A] {f : X → A} {g : X → List A}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x ↦ List.elem (f x) (g x)) := by
  classical
  refine (memPR hf hg).of_eq fun x ↦ Bool.eq_iff_iff.mpr ?_
  have correct (P : Prop) (d : Decidable P) : (@decide P d = true) ↔ P := by
    cases d <;> simp_all
  apply (correct (f x ∈ g x) _).trans
  change f x ∈ g x ↔ (g x).contains (f x) = true
  simp
@[local fun_prop] private theorem flatPR {X A : Type} [Primcodable X] [Primcodable A]
    {g : X → List (List A)} (hg : Primrec g) : Primrec (fun x ↦ (g x).flatten) :=
  Primrec.list_flatten.comp hg
@[local fun_prop] private theorem mapLeafPR {X : Type} [Primcodable X] {g : X → List Word}
    (hg : Primrec g) : Primrec (fun x ↦ (g x).map kl) := by
  apply Primrec.list_map hg
  change Primrec (fun p : X × Word ↦ ((3,0,0,[],p.2) : Key))
  fun_prop

private theorem rulesPR : Primrec rules := by
  have cm : Primrec (fun a : Fin 17 × WEnv ↦ coreRule a.1 a.2) := by
    apply finitePR
    intro i
    fin_cases i <;> unfold coreRule <;> dsimp [seqW, ks, kl, kr, impW, equalW, allW, notW, freeW]
        <;> fun_prop
  have g : Primrec guards := by unfold guards; dsimp [kt, kf, kc]; fun_prop
  have lg : Primrec logicRule := Primrec.pair (Primrec.list_append.comp (g.comp Primrec.snd)
    (Primrec.fst.comp cm)) (Primrec.snd.comp cm)
  refine (Primrec.sumCasesOn (Primrec.id (α := Index)) (synPR.comp Primrec.snd).to₂
    (lg.comp Primrec.snd).to₂).of_eq ?_
  intro a; cases a <;> rfl

private theorem queryPR (φ : ArithmeticLanguage.Formula Unit) :
    Primrec (fun n ↦ kr (ofm (embed (atNumeral φ n).not))) := by
  let body : ArithmeticLanguage.BoundedFormula Empty 1 :=
    BoundedFormula.relabel (fun _ : Unit ↦ Sum.inr (0 : Fin 1)) φ
  have num (n : ℕ) : termW Empty.elim (Arithmetic.numeral n) =
      mark 2 ++ List.replicate n (3,0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change termW Empty.elim (Arithmetic.numeral n) ++ mark 3 = _
      rw [ih, List.replicate_succ', List.append_assoc]; rfl
  have hh : Primrec (fun n : ℕ ↦ kr (notW (allW (impW (equalW (boundW 0)
      (mark 2 ++ List.replicate n (3,0))) (formulaW Empty.elim boundW body))))) := by
    unfold kr notW allW impW equalW; fun_prop
  apply hh.of_eq
  intro n
  rw [open_emb]
  have hw : termW (Sum.elim Empty.elim (fun i : Fin 1 ↦ boundW i.val))
      ((Arithmetic.numeral n).relabel Sum.inl) = mark 2 ++ List.replicate n (3,0) := by
    rw [termW_relabel, ← num n]
    congr 1
  change _ = kr (notW (allW (impW (equalW (boundW 0) (termW _
    ((Arithmetic.numeral n).relabel Sum.inl))) (formulaW Empty.elim boundW body))))
  rw [hw]

/-- Gödel's first incompleteness theorem: if Peano arithmetic is consistent, there is a
sentence true in the standard model `ℕ` that PA neither proves nor refutes. The
sentence is the Gödel sentence, which asserts its own unprovability; its truth
follows from its unprovability together with soundness of PA in `ℕ`. Provability and
consistency are the relabeled relations `PAProvable` / `PAConsistent` above, over the
infinite free-variable type `ℕ`.
Source: K. Gödel, "Über formal unentscheidbare Sätze der Principia Mathematica und
verwandter Systeme I", Monatshefte für Mathematik und Physik 38 (1931), 173-198; see also
H. Enderton, A Mathematical Introduction to Logic, 2nd ed., Academic Press, 2001, §3.5, and
G. Boolos, J. Burgess, R. Jeffrey, Computability and Logic, 5th ed., Cambridge University
Press, 2007, Chapter 17. -/
public theorem godel_first_incompleteness
    (hcons : PAConsistent) :
    ∃ σ : ArithmeticLanguage.Sentence, (ℕ ⊨ σ) ∧ ¬ PAProvable σ ∧
      ¬ PAProvable σ.not := by
  exact independent_of_effective_rules hcons rules (fun s ↦ kr (ofm (embed s))) rulesPR
    result_iff (fun φ ↦ (queryPR φ).to_comp)

end Cslib.Logic.GodelFirstWanted
