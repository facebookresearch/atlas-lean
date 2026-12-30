/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFormula
public import CSLibExt.Logics.Modal.MuCalculus

/-!
# Kozen's Hilbert calculus

Positive normal forms distinguish the two signs of a free letter. Entering a fixpoint body
adds one new, positive literal; an old literal remains distinct from it under every binder.
Thus the positivity condition is intrinsic to the arguments of the fixpoint rules.

## References

* [J. Bradfield and C. Stirling, *Modal mu-calculi* (authors' preprint, §6, items (i)–(iii),
  p. 21)][bradfield2007modal]
-/

@[expose] public section

namespace Cslib.Modal.Kozen

open Cslib.Complexity

universe u v

/-- **Labelled modal fixpoint formulas in positive normal form.** Over a literal alphabet $L$,
formulas are literals, Boolean constants, binary conjunctions and disjunctions, boxes and
diamonds indexed by actions, and least and greatest fixpoints. At a binary connective, modality
or binder the second (dual) operation is selected by a true flag. A binder's body has alphabet
$1+L$: the new literal is the positive bound variable, and the others retain their signs.
At the outermost level the alphabet consists of both signs of each free letter. -/
inductive Form (Action : Type u) : Type v → Type (max u (v + 1)) where
  /-- **Literal.** A leaf carries a literal of the current alphabet. -/
  | lit {L} (l : L) : Form Action L
  /-- **Constant.** The two truth values give $\bot$ and $\top$. -/
  | const {L} (value : Bool) : Form Action L
  /-- **Boolean connective.** A false flag gives $p\land q$; a true flag gives $p\lor q$. -/
  | binary {L} (disj : Bool) (left right : Form Action L) : Form Action L
  /-- **Labelled modality.** A false flag gives $[a]p$; a true flag gives $\langle a\rangle p$. -/
  | modal {L} (diamond : Bool) (a : Action) (arg : Form Action L) : Form Action L
  /-- **Fixpoint.** Bind the body's positive hole by $\mu$ for false or $\nu$ for true. -/
  | fix {L} (greatest : Bool) (body : Form Action (Option L)) : Form Action L

namespace Form

variable {A : Type u} {L M N : Type v}

/-- **Renaming with optional dualization.** Replace each free literal $l$ by $f(l)$. When
dualizing, also exchange truth with falsity, meet with join, box with diamond, and least with
greatest fixpoint. Under a binder the new positive literal is fixed and $f$ acts on old ones. -/
def transform {L M : Type v} (d : Bool) (f : L → M) : Form A L → Form A M
  | .lit l => .lit (f l)
  | .const b => .const (b ^^ d)
  | .binary b p q => .binary (b ^^ d) (p.transform d f) (q.transform d f)
  | .modal b a p => .modal (b ^^ d) a (p.transform d f)
  | .fix b p => .fix (b ^^ d) (p.transform d (Option.map f))

/-- **Capture-avoiding literal substitution.** Replace each literal $l$ by its assigned formula
$\sigma(l)$, commuting with every connective. Under a binder, keep its new variable and rename
all free literals in each replacement into the old part of the extended alphabet. -/
def substitute {L M : Type v} (σ : L → Form A M) : Form A L → Form A M
  | .lit l => σ l
  | .const b => .const b
  | .binary b p q => .binary b (p.substitute σ) (q.substitute σ)
  | .modal b a p => .modal b a (p.substitute σ)
  | .fix b p => .fix b (p.substitute (fun l => l.elim (.lit none) fun x =>
      (σ x).transform false some))

/-- **Opening a positive body.** In $F[B/X]$, replace the distinguished bound literal $X$ by
$B$ and leave each other free literal unchanged, avoiding capture under inner binders. -/
def plug (F : Form A (Option L)) (B : Form A L) : Form A L :=
  F.substitute (fun l => l.elim B .lit)

private theorem twice (p : Form A L) (f : L → M) (g : M → L) (h : ∀ l, g (f l) = l) :
    (p.transform true f).transform true g = p := by
  induction p generalizing M with
  | lit l => exact congrArg lit (h l)
  | const b => cases b <;> rfl
  | binary b p q ihp ihq => cases b <;> exact congrArg₂ (binary _) (ihp f g h) (ihq f g h)
  | modal b a p ih => cases b <;> exact congrArg (modal _ a) (ih f g h)
  | fix b p ih =>
    have hb := ih (Option.map f) (Option.map g) (fun l => by cases l <;> simp [h])
    cases b <;> exact congrArg (fix _) hb

private theorem weaken_dual_aux {K : Type v} (p : Form A L) (f : L → M) (g : L → N)
    (f' : N → K) (g' : M → K) (h : ∀ l, g' (f l) = f' (g l)) :
    (p.transform false f).transform true g' = (p.transform true g).transform false f' := by
  induction p generalizing M N K with
  | lit l => exact congrArg lit (h l)
  | const b => cases b <;> rfl
  | binary b p q ihp ihq =>
    cases b <;> exact congrArg₂ (binary _) (ihp f g f' g' h) (ihq f g f' g' h)
  | modal b a p ih => cases b <;> exact congrArg (modal _ a) (ih f g f' g' h)
  | fix b p ih =>
    have hb := ih (Option.map f) (Option.map g) (Option.map f') (Option.map g')
      (fun l => by cases l <;> simp [h])
    cases b <;> exact congrArg (fix _) hb

private theorem dual_substitute {K : Type v} (p : Form A L) (f : L → M) (g : N → K)
    (σ : L → Form A N) (τ : M → Form A K) (h : ∀ l, (σ l).transform true g = τ (f l)) :
    (p.substitute σ).transform true g = (p.transform true f).substitute τ := by
  induction p generalizing M N K with
  | lit l => exact h l
  | const b => rfl
  | binary b p q ihp ihq => exact congrArg₂ (binary _) (ihp f g σ τ h) (ihq f g σ τ h)
  | modal b a p ih => exact congrArg (modal _ a) (ih f g σ τ h)
  | fix b p ih =>
    apply congrArg (fix (b ^^ true))
    apply ih
    intro l
    cases l with
    | none => rfl
    | some x =>
      exact (weaken_dual_aux (σ x) some g some (Option.map g) (fun _ => rfl)).trans
        (congrArg (transform false some) (h x))

end Form

/-- **Formulas with signed free letters.** A formula over $P$ has two literals for each $p\in P$:
$(0,p)$ means $p$, and $(1,p)$ means $\neg p$. Both signs are available even for open formulas. -/
abbrev Formula (A : Type u) (P : Type v) := Form A (Bool × P)

namespace Formula

variable {A : Type u} {P : Type v}

local notation "signFlip" => Prod.map Bool.not id

/-- **Boolean negation.** Negating a formula swaps all dual connectives and complements every
free literal. A bound literal keeps its sign when its own binder changes from $\mu$ to $\nu$
or conversely. In particular $\neg X$ is distinct from $X$ for a free letter $X$. -/
def neg (p : Formula A P) : Formula A P := p.transform true signFlip

/-- **Material implication.** The formula $p\to q$ is $\neg p\lor q$. -/
def imp (p q : Formula A P) : Formula A P := .binary true (neg p) q

/-- **Capture-avoiding substitution for a free variable.** In a formula over $\{X\}+P$,
replace $X$ by $B$ and $\neg X$ by $\neg B$, preserving both signs of the remaining letters.
The replacements are lifted through every intervening binder. -/
def substVar (F : Formula A (Option P)) (B : Formula A P) : Formula A P :=
  F.substitute fun (s, x) => x.elim (if s then neg B else B) fun p => .lit (s, p)

/-- **Viewing a positive hole as a free variable.** Replace the body's hole by the positive
literal $X$ and include the remaining signed letters from $P$ into $\{X\}+P$. -/
def openVariable (G : Form A (Option (Bool × P))) : Formula A (Option P) :=
  G.transform false (fun l => l.elim (false, none) fun q => (q.1, some q.2))

/-- **Positivity in a distinguished free variable.** With free letters $\{X\}+P$, the formula
is positive in $X$ if it comes from a body over one positive hole and signed literals of $P$:
opening the hole as $X$ must recover the formula, without introducing $\neg X$. Equivalently,
$X$ has no negative occurrence in its negation normal form. -/
def PositiveIn (F : Formula A (Option P)) : Prop := ∃ G, openVariable G = F

private theorem subst_rename {L M N : Type v} (p : Form A L) (f : L → M)
    (σ : M → Form A N) (τ : L → Form A N) (h : ∀ l, σ (f l) = τ l) :
    (p.transform false f).substitute σ = p.substitute τ := by
  induction p generalizing M N with
  | lit l => exact h l
  | const b => cases b <;> rfl
  | binary b p q ihp ihq =>
    cases b <;> exact congrArg₂ (Form.binary _) (ihp f σ τ h) (ihq f σ τ h)
  | modal b a p ih => cases b <;> exact congrArg (Form.modal _ a) (ih f σ τ h)
  | fix b p ih =>
    have hb : (p.transform false (Option.map f)).substitute _ = p.substitute _ :=
      ih (Option.map f) (fun l => l.elim (.lit none) fun x => (σ x).transform false some)
        (fun l => l.elim (.lit none) fun x => (τ x).transform false some) (fun l => by
          cases l with
          | none => rfl
          | some x => exact congrArg (Form.transform false some) (h x))
    cases b <;> exact congrArg (Form.fix _) hb

/-- **Substitution agrees with opening a positive body.** If the positive hole of $G$ is
first read as a free letter $X$, then substituting $B$ for that letter gives exactly $G[B/X]$.
Thus the intrinsic positive bodies in the rules use ordinary capture-avoiding substitution. -/
theorem substVar_openVariable (G : Form A (Option (Bool × P))) (B : Formula A P) :
    substVar (openVariable G) B = G.plug B :=
  subst_rename G _ _ _ (fun l => by cases l <;> rfl)

private theorem neg_neg (p : Formula A P) : neg (neg p) = p :=
  Form.twice p signFlip signFlip (fun l => by rcases l with ⟨b, x⟩; cases b <;> rfl)

private theorem neg_plug (F : Form A (Option (Bool × P))) (B : Formula A P) :
    neg (F.plug B) = (F.transform true (Option.map signFlip)).plug (neg B) :=
  Form.dual_substitute F (Option.map signFlip) signFlip _ _ (fun l => by cases l <;> rfl)

/-- **Substitution into a propositional scheme.** Interpret a finite Boolean formula by replacing
input $i$ by its assigned modal formula, preserving $\bot,\top,\land,\lor$ and interpreting
Boolean complementation as formula negation. -/
def instanceOf {n : ℕ} (σ : Fin n → Formula A P) : BooleanFormula n → Formula A P
  | .input i => σ i
  | .const b => .const b
  | .and p q => .binary false (instanceOf σ p) (instanceOf σ q)
  | .or p q => .binary true (instanceOf σ p) (instanceOf σ q)
  | .not p => neg (instanceOf σ p)

/-- **Embedding the one-action positive syntax.** Preserve connective, binder, and atom signs,
and label every modality by the unique action. Bound indices become their enclosing binder's
positive literal; unbound indices become positive free letters, distinct from the atoms. -/
def ofMuFormula (p : MuCalculus.MuFormula P) : Formula Unit (P ⊕ ℕ) :=
  encode (fun b x => (b, Sum.inl x)) (fun n => (false, Sum.inr n)) p
where
  /-- **Embedding under enclosing binders.** Translate atoms and indices through their current
  literal maps. At either fixpoint, index zero becomes the new hole and the old indices shift
  by one; both signs of every atom move into the old part of the enlarged alphabet. -/
  encode {L : Type v} (atoms : Bool → P → L) (vars : ℕ → L) : MuCalculus.MuFormula P → Form Unit L
    | .atom x => .lit (atoms false x)
    | .natom x => .lit (atoms true x)
    | .var n => .lit (vars n)
    | .bot => .const false
    | .top => .const true
    | .and s t => .binary false (encode atoms vars s) (encode atoms vars t)
    | .or s t => .binary true (encode atoms vars s) (encode atoms vars t)
    | .box s => .modal false () (encode atoms vars s)
    | .dia s => .modal true () (encode atoms vars s)
    | .mu s => .fix false (encode (fun b x => some (atoms b x)) (Nat.casesOn · none
        (fun n => some (vars n))) s)
    | .nu s => .fix true (encode (fun b x => some (atoms b x)) (Nat.casesOn · none
        (fun n => some (vars n))) s)

end Formula

open Cslib.Modal.Kozen.Formula

/-- **Kozen's proof system for the modal $\mu$-calculus.** A proof is a finite derivation from
no assumptions. Its axioms are substitutions of arbitrary formulas in classical propositional
tautologies, $[a](p\to q)\to([a]p\to[a]q)$ for each action $a$, and
$F[(\mu X.F)/X]\to\mu X.F$. Its rules are modus ponens, necessitation for each action, and
inference of $\mu X.F\to B$ from $F[B/X]\to B$. In both fixpoint clauses $F$ is a body with
only a positive hole for $X$; its other free letters can have either sign.

Source: [J. Bradfield and C. Stirling, *Modal mu-calculi* (authors' preprint, §6, items (i)–(iii),
p. 21)][bradfield2007modal]. -/
inductive KozenProvable {A : Type u} {P : Type v} : Formula A P → Prop where
  /-- **Propositional axiom.** Substitute arbitrary formulas in a classical tautology. -/
  | tautology {n : ℕ} (t : BooleanFormula n) (h : ∀ v, t.eval v = true)
      (σ : Fin n → Formula A P) : KozenProvable (instanceOf σ t)
  /-- **Distribution.** For each action, infer $[a](p\to q)\to([a]p\to[a]q)$ without premises. -/
  | K (a : A) (p q : Formula A P) : KozenProvable
      (imp (.modal false a (imp p q)) (imp (.modal false a p) (.modal false a q)))
  /-- **Necessitation.** From a theorem $p$ infer $[a]p$ for any action $a$. -/
  | necessitate (a : A) {p} : KozenProvable p → KozenProvable (.modal false a p)
  /-- **Modus ponens.** From theorems $p$ and $p\to q$ infer $q$. -/
  | mp {p q} : KozenProvable p → KozenProvable (imp p q) → KozenProvable q
  /-- **Least-fixpoint unfolding.** Infer $F[(\mu X.F)/X]\to\mu X.F$ for a positive body. -/
  | muAxiom (F : Form A (Option (Bool × P))) : KozenProvable (imp (F.plug (.fix false F))
      (.fix false F))
  /-- **Least-fixpoint induction.** From $F[B/X]\to B$ infer $\mu X.F\to B$ for a positive body. -/
  | muRule (F : Form A (Option (Bool × P))) (B : Formula A P) :
      KozenProvable (imp (F.plug B) B) → KozenProvable (imp (.fix false F) B)

variable {A : Type u} {P : Type v}

private theorem contrapose {p q : Formula A P} (h : KozenProvable (imp p q)) :
    KozenProvable (imp (neg q) (neg p)) := by
  let x : BooleanFormula 2 := .input 0
  let y : BooleanFormula 2 := .input 1
  let t : BooleanFormula 2 := .or (.not (.or x y)) (.or y x)
  have ht (v : Fin 2 → Bool) : t.eval v = true := by
    cases hvx : v 0 <;> cases hvy : v 1 <;> simp [t, x, y, BooleanFormula.eval, hvx, hvy]
  have hswap : KozenProvable (imp (imp p q) (.binary true q (neg p))) :=
    .tautology t ht (fun i => if i = 0 then neg p else q)
  change KozenProvable (.binary true (neg (neg q)) (neg p))
  rw [Formula.neg_neg]
  exact KozenProvable.mp h hswap

/-- **Greatest-fixpoint unfolding in Kozen's calculus.** For every body $F$ positive in $X$,
$\nu X.F\to F[(\nu X.F)/X]$ is derivable without premises. The result is derived here by
contraposition of least-fixpoint unfolding for the Boolean dual body.

Source: [J. Bradfield and C. Stirling, *Modal mu-calculi* (authors' preprint, §6, item (ii),
p. 21)][bradfield2007modal]. -/
theorem kozen_nu_axiom (F : Form A (Option (Bool × P))) :
    KozenProvable (imp (.fix true F) (F.plug (.fix true F))) := by
  have h : KozenProvable (imp (neg (F.plug (.fix true F))) (neg (.fix true F))) := by
    rw [Formula.neg_plug]
    exact .muAxiom _
  simpa only [Formula.neg_neg] using contrapose h

/-- **Greatest-fixpoint coinduction in Kozen's calculus.** For every body $F$ positive in $X$
and every formula $B$, a derivation of $B\to F[B/X]$ yields a derivation of $B\to\nu X.F$,
both without premises. Contraposition converts the premise into least-fixpoint induction
for the dual body at $\neg B$.

Source: [J. Bradfield and C. Stirling, *Modal mu-calculi* (authors' preprint, §6, item (iii),
p. 21)][bradfield2007modal]. -/
theorem kozen_nu_rule (F : Form A (Option (Bool × P))) (B : Formula A P)
    (h : KozenProvable (imp B (F.plug B))) : KozenProvable (imp B (.fix true F)) := by
  have hc := contrapose h
  rw [Formula.neg_plug] at hc
  have hm : KozenProvable (imp (neg (.fix true F)) (neg B)) := .muRule _ _ hc
  simpa only [Formula.neg_neg] using contrapose hm

end Cslib.Modal.Kozen
