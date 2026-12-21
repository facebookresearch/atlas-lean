/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.Arithmetic
public import Mathlib.Computability.Primrec.List

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Logic.HeytingArithmeticWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

/-- Primitive recursive presentations of arity `n`, as syntax trees: `zero` (arity `0`), `succ`
(arity `1`), the projection `get i` (arity `n`), the composition `comp f g` of `f` of arity `n`
with `g i` of arity `m` (arity `m`), and the primitive recursion `prec f g` with base `f` of
arity `n` and step `g` of arity `n + 2` (arity `n + 1`). `PRCode.denote` gives their meaning,
recursing on the first argument. Different presentations of the same function are different
elements of `PRCode n`. -/
inductive PRCode : ℕ → Type
  | zero : PRCode 0
  | succ : PRCode 1
  | get {n : ℕ} (i : Fin n) : PRCode n
  | comp {m n : ℕ} (f : PRCode n) (g : Fin n → PRCode m) : PRCode m
  | prec {n : ℕ} (f : PRCode n) (g : PRCode (n + 2)) : PRCode (n + 1)

def PRCode.denote {n : ℕ} : PRCode n → List.Vector ℕ n → ℕ
  | .zero, _ => 0
  | .succ, v => v.head.succ
  | .get i, v => v.get i
  | .comp f g, v => f.denote (List.Vector.ofFn fun i => (g i).denote v)
  | .prec f g, v => v.head.rec (f.denote v.tail)
      (fun y ih => g.denote (y ::ᵥ ih ::ᵥ v.tail))

theorem PRCode.primitive_recursive {n : ℕ} (c : PRCode n) : Nat.Primrec' c.denote := by
  induction c with
  | zero => exact .zero
  | succ => exact .succ
  | get i => exact .get i
  | comp f g hf hg => exact hf.comp _ hg
  | prec f g hf hg => exact hf.prec hg

/-- Every primitive recursive function has a presentation, without quotienting presentations. -/
theorem PRCode.represents {n : ℕ} (f : List.Vector ℕ n → ℕ) (hf : Nat.Primrec' f) :
    ∃ c : PRCode n, c.denote = f := by
  induction hf with
  | zero => exact ⟨.zero, rfl⟩
  | succ => exact ⟨.succ, rfl⟩
  | get i => exact ⟨.get i, rfl⟩
  | comp g hf hg ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    choose cg hcg using ihg
    refine ⟨.comp cf cg, ?_⟩
    funext v
    simp only [PRCode.denote, hcf, hcg]
  | prec hf hg ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    obtain ⟨cg, hcg⟩ := ihg
    refine ⟨.prec cf cg, ?_⟩
    funext v
    simp only [PRCode.denote, hcf, hcg]

def haLanguage : Language where
  Functions n := ArithmeticFunctions n ⊕ PRCode n
  Relations _ := Empty

/-- Formulas over a first-order language `L` in the free variables `Fin n`, built from `⊥` and
equations `s = t` between `L`-terms with `→`, `∧`, `∨`, `∀` and `∃`, each its own constructor
rather than defined from the others; relation symbols of `L` are not used. A quantifier binds
the last of the `n + 1` variables of its body. -/
inductive IFormula (L : Language) : ℕ → Type
  | falsum {n : ℕ} : IFormula L n
  | equal {n : ℕ} (s t : L.Term (Fin n)) : IFormula L n
  | imp {n : ℕ} (φ ψ : IFormula L n) : IFormula L n
  | and {n : ℕ} (φ ψ : IFormula L n) : IFormula L n
  | or {n : ℕ} (φ ψ : IFormula L n) : IFormula L n
  | all {n : ℕ} (φ : IFormula L (n + 1)) : IFormula L n
  | ex {n : ℕ} (φ : IFormula L (n + 1)) : IFormula L n

/-- Capture-avoiding simultaneous substitution, preserving the last variable under a binder. -/
def IFormula.subst {L : Language} {n m : ℕ} (σ : Fin n → L.Term (Fin m)) :
    IFormula L n → IFormula L m
  | .falsum => .falsum
  | .equal s t => .equal (s.subst σ) (t.subst σ)
  | .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | .all φ => .all (φ.subst (Fin.lastCases (.var (Fin.last m))
      (fun i => (σ i).relabel Fin.castSucc)))
  | .ex φ => .ex (φ.subst (Fin.lastCases (.var (Fin.last m))
      (fun i => (σ i).relabel Fin.castSucc)))

def IFormula.weaken {L : Language} {n : ℕ} (φ : IFormula L n) : IFormula L (n + 1) :=
  φ.subst fun i => .var i.castSucc

def IFormula.instanceAt {L : Language} {n : ℕ} (φ : IFormula L (n + 1))
    (t : L.Term (Fin n)) : IFormula L n :=
  φ.subst (Fin.lastCases t Term.var)

def IFormula.close {L : Language} : {n : ℕ} → IFormula L n → IFormula L 0
  | 0, φ => φ
  | _ + 1, φ => φ.all.close

def IFormula.liftClosed {L : Language} {n : ℕ} (φ : IFormula L 0) : IFormula L n :=
  φ.subst Fin.elim0

/-- Intuitionistic natural deduction with equality: derivability of the formula $\varphi$ in $n$
free variables from the hypotheses $\Gamma$ and the closed axioms $T$. It is the least relation
closed under the assumption rule, the use of an axiom of $T$, ex falso, introduction and
elimination of $\to$, $\wedge$ and $\vee$, $\forall$-introduction from a derivation in the
context weakened by a fresh last variable, $\forall$-elimination and $\exists$-introduction at
any term, $\exists$-elimination (from $\exists\varphi$, and the weakened $\psi$ derived from
$\varphi$ and the context weakened by a fresh last variable, infer $\psi$), $t = t$, and
$s=t\wedge\varphi[s]\to\varphi[t]$; it has no other rule, in particular no reductio ad absurdum. -/
inductive IDerivable {L : Language} (T : Set (IFormula L 0)) :
    {n : ℕ} → Set (IFormula L n) → IFormula L n → Prop
  | assumption {n : ℕ} {Γ : Set (IFormula L n)} {φ : IFormula L n} :
      φ ∈ Γ → IDerivable T Γ φ
  | theory {n : ℕ} {Γ : Set (IFormula L n)} {φ : IFormula L 0} :
      φ ∈ T → IDerivable T Γ φ.liftClosed
  | falseE {n : ℕ} {Γ : Set (IFormula L n)} {φ : IFormula L n} :
      IDerivable T Γ .falsum → IDerivable T Γ φ
  | impI {n : ℕ} {Γ : Set (IFormula L n)} {φ ψ : IFormula L n} :
      IDerivable T (insert φ Γ) ψ → IDerivable T Γ (.imp φ ψ)
  | impE {n : ℕ} {Γ : Set (IFormula L n)} {φ ψ : IFormula L n} :
      IDerivable T Γ (.imp φ ψ) → IDerivable T Γ φ → IDerivable T Γ ψ
  | andI {n : ℕ} {Γ : Set (IFormula L n)} {φ ψ : IFormula L n} :
      IDerivable T Γ φ → IDerivable T Γ ψ → IDerivable T Γ (.and φ ψ)
  | andEL {n : ℕ} {Γ : Set (IFormula L n)} {φ ψ : IFormula L n} :
      IDerivable T Γ (.and φ ψ) → IDerivable T Γ φ
  | andER {n : ℕ} {Γ : Set (IFormula L n)} {φ ψ : IFormula L n} :
      IDerivable T Γ (.and φ ψ) → IDerivable T Γ ψ
  | orIL {n : ℕ} {Γ : Set (IFormula L n)} {φ ψ : IFormula L n} :
      IDerivable T Γ φ → IDerivable T Γ (.or φ ψ)
  | orIR {n : ℕ} {Γ : Set (IFormula L n)} {φ ψ : IFormula L n} :
      IDerivable T Γ ψ → IDerivable T Γ (.or φ ψ)
  | orE {n : ℕ} {Γ : Set (IFormula L n)} {φ ψ χ : IFormula L n} :
      IDerivable T Γ (.or φ ψ) → IDerivable T (insert φ Γ) χ →
      IDerivable T (insert ψ Γ) χ → IDerivable T Γ χ
  | allI {n : ℕ} {Γ : Set (IFormula L n)} {φ : IFormula L (n + 1)} :
      IDerivable T (IFormula.weaken '' Γ) φ → IDerivable T Γ φ.all
  | allE {n : ℕ} {Γ : Set (IFormula L n)} {φ : IFormula L (n + 1)}
      (t : L.Term (Fin n)) :
      IDerivable T Γ φ.all → IDerivable T Γ (φ.instanceAt t)
  | exI {n : ℕ} {Γ : Set (IFormula L n)} {φ : IFormula L (n + 1)}
      (t : L.Term (Fin n)) :
      IDerivable T Γ (φ.instanceAt t) → IDerivable T Γ φ.ex
  | exE {n : ℕ} {Γ : Set (IFormula L n)} {φ : IFormula L (n + 1)} {ψ : IFormula L n} :
      IDerivable T Γ φ.ex → IDerivable T (insert φ (IFormula.weaken '' Γ)) ψ.weaken →
      IDerivable T Γ ψ
  | eqRefl {n : ℕ} {Γ : Set (IFormula L n)} (t : L.Term (Fin n)) :
      IDerivable T Γ (.equal t t)
  | eqSubst {n : ℕ} {Γ : Set (IFormula L n)} (s t : L.Term (Fin n))
      (φ : IFormula L (n + 1)) :
      IDerivable T Γ (.imp (.and (.equal s t) (φ.instanceAt s)) (φ.instanceAt t))

/-- The map from Mathlib's first-order formulas of the language of arithmetic, built from `⊥`,
equations, `→` and `∀`, to `IFormula`, sending each of these to the same connective; Mathlib's
`⊓`, `⊔` and `∃'`, defined from them, so become their classical encodings, not the
intuitionistic `and`, `or` and `ex`. -/
def fromPA : {n : ℕ} → ArithmeticLanguage.BoundedFormula Empty n →
    IFormula ArithmeticLanguage n
  | _, .falsum => .falsum
  | _, .equal s t => .equal (s.relabel (Sum.elim Empty.elim id))
      (t.relabel (Sum.elim Empty.elim id))
  | _, .rel r _ => r.elim
  | _, .imp φ ψ => .imp (fromPA φ) (fromPA ψ)
  | _, .all φ => .all (fromPA φ)

def embedTerm {α : Type} : ArithmeticLanguage.Term α → haLanguage.Term α
  | .var i => .var i
  | .func f ts => .func (.inl f) fun i => embedTerm (ts i)

def embed : {n : ℕ} → IFormula ArithmeticLanguage n → IFormula haLanguage n
  | _, .falsum => .falsum
  | _, .equal s t => .equal (embedTerm s) (embedTerm t)
  | _, .imp φ ψ => .imp (embed φ) (embed ψ)
  | _, .and φ ψ => .and (embed φ) (embed ψ)
  | _, .or φ ψ => .or (embed φ) (embed ψ)
  | _, .all φ => .all (embed φ)
  | _, .ex φ => .ex (embed φ)

def zero {L : Language} (a : L.Functions 0) {n : ℕ} : L.Term (Fin n) :=
  .func a Fin.elim0

def successor {L : Language} (a : L.Functions 1) {n : ℕ}
    (t : L.Term (Fin n)) : L.Term (Fin n) := .func a ![t]

/-- The induction formula `φ(0) → ∀x (φ(x) → φ(S x)) → ∀x φ(x)` for a formula `φ` in `n + 1`
variables, where `x` is the last variable, the other `n` variables are parameters left free,
and `0` and `S` are the given constant symbol `z` and unary function symbol `s`. -/
def inductionFormula {L : Language} (z : L.Functions 0) (s : L.Functions 1) {n : ℕ}
    (φ : IFormula L (n + 1)) : IFormula L n :=
  .imp (φ.instanceAt (zero z))
    (.imp (.all (.imp φ (φ.subst (Fin.lastCases
      (successor s (.var (Fin.last n))) (fun i => .var i.castSucc))))) φ.all)

def inductionTheory {L : Language} (z : L.Functions 0) (s : L.Functions 1) :
    Set (IFormula L 0) :=
  {ψ | ∃ n : ℕ, ∃ φ : IFormula L (n + 1), ψ = (inductionFormula z s φ).close}

/-- The predecessor axiom `∀x (x = 0 ∨ ∃y, x = S y)` in the language of arithmetic, written with
the intuitionistic disjunction and existential quantifier of `IFormula`. -/
def predecessorAxiom : IFormula ArithmeticLanguage 0 :=
  .all (.or (.equal (.var 0) (zero (L := ArithmeticLanguage) .zero))
    (.ex (.equal (.var 0) (successor (L := ArithmeticLanguage) .succ (.var 1)))))

def baseHATheory : Set (IFormula ArithmeticLanguage 0) :=
  fromPA '' Arithmetic.PATheory ∪ inductionTheory .zero .succ ∪ {predecessorAxiom}

def call {n m : ℕ} (c : PRCode m) (ts : Fin m → haLanguage.Term (Fin n)) :
    haLanguage.Term (Fin n) := .func (.inr c) ts

/-- The defining equations of the primitive recursive presentations, each universally closed,
where `⟨c⟩` is the function symbol of the presentation `c` and `0` and `S` are those of the
language of arithmetic: `⟨zero⟩ = 0`, `⟨succ⟩(x) = S x`, `⟨get i⟩(x⃗) = xᵢ`,
`⟨comp f g⟩(x⃗) = ⟨f⟩(⟨g 0⟩(x⃗), …, ⟨g (n - 1)⟩(x⃗))`, `⟨prec f g⟩(0, x⃗) = ⟨f⟩(x⃗)` and
`⟨prec f g⟩(S y, x⃗) = ⟨g⟩(y, ⟨prec f g⟩(y, x⃗), x⃗)`. -/
inductive DefiningEquation : IFormula haLanguage 0 → Prop
  | zero : DefiningEquation (.equal (call .zero Fin.elim0) (zero (L := haLanguage) (.inl .zero)))
  | succ : DefiningEquation (IFormula.close
      (.equal (call .succ ![.var (0 : Fin 1)]) (successor (L := haLanguage) (.inl .succ) (.var 0))))
  | get {n : ℕ} (i : Fin n) : DefiningEquation (IFormula.close
      (.equal (call (.get i) Term.var) (.var i)))
  | comp {m n : ℕ} (f : PRCode n) (g : Fin n → PRCode m) :
      DefiningEquation (IFormula.close (.equal (call (.comp f g) Term.var)
        (call f (fun i => call (g i) Term.var))))
  | precZero {n : ℕ} (f : PRCode n) (g : PRCode (n + 2)) :
      DefiningEquation (IFormula.close (.equal
        (call (.prec f g) (Fin.cons (zero (L := haLanguage) (.inl .zero)) Term.var))
        (call f Term.var)))
  | precSucc {n : ℕ} (f : PRCode n) (g : PRCode (n + 2)) :
      DefiningEquation (IFormula.close (.equal
        (call (.prec f g) (Fin.cons
          (successor (L := haLanguage) (.inl .succ) (.var (0 : Fin (n + 1))))
          (fun i => .var i.succ)))
        (call g (Fin.cons (.var 0) (Fin.cons (call (.prec f g) Term.var)
          (fun i => .var i.succ))))))

-- Heyting arithmetic in its primitive recursive expansion.
def haTheory : Set (IFormula haLanguage 0) :=
  embed '' baseHATheory ∪ inductionTheory (.inl .zero) (.inl .succ) ∪ {φ | DefiningEquation φ}

/-- Heyting arithmetic is first-order arithmetic with intuitionistic natural deduction and
equality, Peano axioms, induction for every formula (with parameters), and the defining equations
of primitive recursive function symbols. Its expansion by these symbols is conservative over
arithmetic without them: an arithmetic sentence is derivable in the expansion exactly when it is
derivable in the base theory. The expansion has one function symbol for each primitive
recursive code, that is, for each presentation of a primitive recursive function, so different
presentations of the same function are different symbols; every code denotes a primitive
recursive function and every primitive recursive function has a code, so the codes compute
exactly the primitive recursive functions. The base theory of Heyting arithmetic reuses the
theory of Peano arithmetic and supplies induction and the predecessor axiom with genuine
intuitionistic connectives.

Source: M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*,
University of Copenhagen lecture notes, May 1998, §11.4 (definition of HA). The source does not
prove the conservativity of the expansion. -/
theorem_wanted heytingArithmetic_holds :
  ∀ φ : IFormula ArithmeticLanguage 0,
    IDerivable haTheory ∅ (embed φ) ↔ IDerivable baseHATheory ∅ φ

end WantedExt.Logic.HeytingArithmeticWanted
