/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.LKSoundness
public import Mathlib.Data.Set.Defs

/-! # Bounded-depth Frege proofs -/

public section

namespace Cslib.Logic.BoundedDepthFrege

open MathlibExt.Logic.LKSoundness (PForm)

/-- The PK fragment of the existing propositional syntax uses atoms, binary conjunction and
 disjunction, and unary negation, but no implication. -/
def IsPKFormula : PForm → Bool
  | .atom _ => true
  | .impl _ _ => false
  | .conj a b | .disj a b => IsPKFormula a && IsPKFormula b
  | .neg a => IsPKFormula a

/-- The logical depth of a formula is its tree height, with atoms at height zero. -/
def logicalDepth : PForm → Nat
  | .atom _ => 0
  | .neg a => logicalDepth a + 1
  | .conj a b | .disj a b | .impl a b => max (logicalDepth a) (logicalDepth b) + 1

/-- The number of atom and connective occurrences in the formula tree. -/
def formulaSize : PForm → Nat
  | .atom _ => 1
  | .neg a => formulaSize a + 1
  | .conj a b | .disj a b | .impl a b => formulaSize a + formulaSize b + 1

private def changeGate (previous : Option Bool) (gate : Bool) : Nat :=
  if previous = some (!gate) then 1 else 0

private def alternations (previous : Option Bool) : PForm → Nat
  | .atom _ => 0
  | .neg a => alternations previous a
  | .conj a b =>
    changeGate previous true + max (alternations (some true) a) (alternations (some true) b)
  | .disj a b | .impl a b =>
    changeGate previous false + max (alternations (some false) a) (alternations (some false) b)

/-- **Alternation depth in PK.** For the implication-free fragment, one plus the maximum
number of changes between AND and OR along a path, ignoring negations. Outside that fragment
an implication is treated as an OR gate (its negation of the antecedent adds no gate).

Source: [Y. Filmus, T. Pitassi and R. Santhanam, *Exponential Lower Bounds for AC₀-Frege Imply
Superpolynomial Frege Lower Bounds* (§2, authors' PDF p. 6)][filmus2011frege]. -/
def depth (a : PForm) : Nat := alternations none a + 1

/-- An ordered derivation trace with at least one line. Each premise is an index strictly
before the line that uses it, and the premise list records repeated uses. -/
structure Trace (Line : Type*) where
  /-- The last line's index; the trace has `last + 1` lines. -/
  last : Nat
  /-- The lines of the derivation in their recorded order. -/
  lines : Fin (last + 1) → Line
  /-- The ordered list of premise indices of each line, with repetitions retained. -/
  premises (i : Fin (last + 1)) : List (Fin i.val)

/-- The earlier lines referenced by the premise list of a line. -/
def Trace.inputs {Line : Type*} (p : Trace Line) (i : Fin (p.last + 1)) : List Line :=
  (p.premises i).map fun j ↦ p.lines (j.castLE (Nat.le_of_lt i.isLt))

/-- The number of references to a line in the whole derivation. -/
def Trace.uses {Line : Type*} (p : Trace Line) (j : Fin (p.last + 1)) : Nat :=
  ((List.ofFn fun i ↦ (p.premises i).map Fin.val).flatten).count j.val

/-- A PK sequent is a pair of lists: its antecedent and its succedent. -/
abbrev Sequent := List PForm × List PForm

/-- The PK rule for one line with specified premises. Its label is `some a` exactly for a
cut with cut formula `a`, and `none` for axioms, structural and logical rules.

Source: [Y. Filmus, T. Pitassi and R. Santhanam, *Exponential Lower Bounds for AC₀-Frege Imply
Superpolynomial Frege Lower Bounds* (Appendix A, authors' PDF pp. 14–15)][filmus2011frege]. -/
inductive PKStep : Option PForm → List Sequent → Sequent → Prop where
  | ax (a : PForm) : PKStep none [] ([a], [a])
  | weakL (a : PForm) (Γ Δ : List PForm) : PKStep none [(Γ, Δ)] (a :: Γ, Δ)
  | weakR (a : PForm) (Γ Δ : List PForm) : PKStep none [(Γ, Δ)] (Γ, a :: Δ)
  | contrL (a : PForm) (Γ Δ : List PForm) : PKStep none [(a :: a :: Γ, Δ)] (a :: Γ, Δ)
  | contrR (a : PForm) (Γ Δ : List PForm) : PKStep none [(Γ, a :: a :: Δ)] (Γ, a :: Δ)
  | exchL {Γ Γ' Δ : List PForm} (h : Γ.Perm Γ') : PKStep none [(Γ, Δ)] (Γ', Δ)
  | exchR {Γ Δ Δ' : List PForm} (h : Δ.Perm Δ') : PKStep none [(Γ, Δ)] (Γ, Δ')
  | negL (a : PForm) (Γ Δ : List PForm) : PKStep none [(Γ, a :: Δ)] (.neg a :: Γ, Δ)
  | negR (a : PForm) (Γ Δ : List PForm) : PKStep none [(a :: Γ, Δ)] (Γ, .neg a :: Δ)
  | conjL (a b : PForm) (Γ Δ : List PForm) :
      PKStep none [(a :: b :: Γ, Δ)] (.conj a b :: Γ, Δ)
  | conjR (a b : PForm) (Γ Δ : List PForm) :
      PKStep none [(Γ, a :: Δ), (Γ, b :: Δ)] (Γ, .conj a b :: Δ)
  | disjL (a b : PForm) (Γ Δ : List PForm) :
      PKStep none [(a :: Γ, Δ), (b :: Γ, Δ)] (.disj a b :: Γ, Δ)
  | disjR (a b : PForm) (Γ Δ : List PForm) :
      PKStep none [(Γ, a :: b :: Δ)] (Γ, .disj a b :: Δ)
  | cut (a : PForm) (Γ Δ : List PForm) : PKStep (some a) [(Γ, a :: Δ), (a :: Γ, Δ)] (Γ, Δ)

/-- A Frege proof of `a` in the PK presentation: an ordered trace of PK steps whose formulas
are implication-free and whose last sequent is `[] ⇒ [a]`. -/
structure PKProof (a : PForm) extends Trace Sequent where
  /-- The cut formula of each cut step, and `none` on all other lines. -/
  cutFormula : Fin (toTrace.last + 1) → Option PForm
  /-- Each line is justified by the recorded rule label and earlier premises. -/
  justified (i : Fin (toTrace.last + 1)) :
    PKStep (cutFormula i) (toTrace.inputs i) (toTrace.lines i)
  /-- No formula uses the extra implication connective of the ambient syntax. -/
  formulaOk (i : Fin (toTrace.last + 1)) (f : PForm) :
    f ∈ (toTrace.lines i).1 ++ (toTrace.lines i).2 → IsPKFormula f = true
  /-- The last line asserts the conclusion without hypotheses. -/
  concludes : toTrace.lines (Fin.last toTrace.last) = ([], [a])

/-- **Cut-depth Frege proof.** The PK proof has cut-depth at most `k` when every recorded cut
formula has alternation depth at most `k`. Formulas that are not cut formulas are unrestricted.

Source: [Y. Filmus, T. Pitassi and R. Santhanam, *Exponential Lower Bounds for AC₀-Frege Imply
Superpolynomial Frege Lower Bounds* (§2, authors' PDF p. 6)][filmus2011frege]. -/
def PKProof.IsCutDepth {a : PForm} (p : PKProof a) (k : Nat) : Prop :=
  ∀ i f, p.cutFormula i = some f → depth f ≤ k

/-- **Bounded-depth Frege proof.** In the all-formula presentation, every antecedent and
succedent formula on every line of the PK proof has alternation depth at most `k`.

Source: [Y. Filmus, T. Pitassi and R. Santhanam, *Exponential Lower Bounds for AC₀-Frege Imply
Superpolynomial Frege Lower Bounds* (Appendix A, authors' PDF p. 15)][filmus2011frege]. -/
def PKProof.IsBoundedDepth {a : PForm} (p : PKProof a) (k : Nat) : Prop :=
  ∀ i f, f ∈ (p.lines i).1 ++ (p.lines i).2 → depth f ≤ k

/-- A PK proof is tree-like when each line is referenced at most once as a premise. -/
def PKProof.IsTreeLike {a : PForm} (p : PKProof a) : Prop :=
  ∀ i, p.toTrace.uses i ≤ 1

/-- The sum of the sizes of all formula occurrences, on both sides of every proof line. -/
def PKProof.size {a : PForm} (p : PKProof a) : Nat :=
  (List.ofFn fun i ↦ (((p.lines i).1 ++ (p.lines i).2).map formulaSize).sum).sum

/-- A family has polynomial-size bounded-depth PK proofs if one depth bound, one exponent,
and one multiplicative size constant work for every member. -/
def HasPolynomialSizeProofs (family : Nat → PForm) : Prop :=
  ∃ d c C : Nat, ∀ n, ∃ p : PKProof (family n),
    p.IsBoundedDepth d ∧ p.size ≤ C * formulaSize (family n) ^ c

/-- Formulas of the refutation presentation with primitive negation and unbounded OR.
The empty disjunction is FALSE. -/
inductive OrFormula : Type where
  | atom (n : Nat) : OrFormula
  | neg (a : OrFormula) : OrFormula
  | disj (args : List OrFormula) : OrFormula

mutual
  private def orAlternations (negated : Bool) (previous : Option Bool) : OrFormula → Nat
    | .atom _ => 0
    | .neg a => orAlternations (!negated) previous a
    | .disj xs => changeGate previous negated + orAlternationsList negated (some negated) xs

  private def orAlternationsList (negated : Bool) (previous : Option Bool) : List OrFormula → Nat
    | [] => 0
    | a :: xs => max (orAlternations negated previous a) (orAlternationsList negated previous xs)
end

/-- One plus the maximum number of AND/OR changes after pushing negations to the atoms.
In the NOT/OR presentation, an OR under an odd number of negations is an AND in that normal form. -/
def OrFormula.depth (a : OrFormula) : Nat := orAlternations false none a + 1

mutual
  /-- The number of atom and connective occurrences in the NOT/OR formula tree. -/
  def OrFormula.size : OrFormula → Nat
    | .atom _ => 1
    | .neg a => a.size + 1
    | .disj xs => OrFormula.listSize xs + 1

  private def OrFormula.listSize : List OrFormula → Nat
    | [] => 0
    | a :: xs => a.size + OrFormula.listSize xs
end

/-- A binary disjunction in the NOT/OR syntax. -/
abbrev OrFormula.or₂ (a b : OrFormula) : OrFormula := .disj [a, b]

open OrFormula (or₂)

/-- The merge relation: all three lists present finite sets of disjuncts, and the result
presents exactly their union. The order of the enumeration is immaterial. -/
def IsDisjunctUnion (xs ys zs : List OrFormula) : Prop :=
  xs.Nodup ∧ ys.Nodup ∧ zs.Nodup ∧ ∀ a, a ∈ zs ↔ a ∈ xs ∨ a ∈ ys

/-- The formula `a` is a disjunction `⋁ X` of the finite set `X` that `xs` lists: an OR gate whose
inputs are exactly the members of `X`, in any order and with any repetitions, or, when `X = {a}`,
the formula `a` itself. The source takes disjunctions of sets of formulas. If `⋁ {a}` did not count
as `a`, the rules would not relate the two formulas, and there would be tautologies whose negation
has no refutation. -/
def OrFormula.IsDisjunctionOf (a : OrFormula) (xs : List OrFormula) : Prop :=
  (∃ args, a = .disj args ∧ ∀ b, b ∈ args ↔ b ∈ xs) ∨ xs = [a]

/-- The five schemes of the NOT/OR presentation, together with use of a hypothesis.
Merging and unmerging use finite unions of disjuncts; the cut formula is any formula.
Merging derives `⋁ (X ∪ Y)` from `⋁ X ∨ ⋁ Y` and unmerging is its converse, where a disjunction
of a set is any formula allowed by `OrFormula.IsDisjunctionOf`.

Source: [R. Impagliazzo and N. Segerlind, *Constant-Depth Frege Systems with Counting Axioms
Polynomially Simulate Nullstellensatz Refutations*
(§2.1, arXiv version p. 4)][impagliazzo2006counting]. -/
inductive OrStep (H : Set OrFormula) : List OrFormula → OrFormula → Prop where
  | hyp {a : OrFormula} : a ∈ H → OrStep H [] a
  | ax (a : OrFormula) : OrStep H [] (or₂ a (.neg a))
  | weak (a b : OrFormula) : OrStep H [a] (or₂ a b)
  | cut (a b c : OrFormula) : OrStep H [or₂ a b, or₂ (.neg a) c] (or₂ b c)
  | merge {a b c : OrFormula} {xs ys zs : List OrFormula} (ha : a.IsDisjunctionOf xs)
      (hb : b.IsDisjunctionOf ys) (hc : c.IsDisjunctionOf zs) (h : IsDisjunctUnion xs ys zs) :
      OrStep H [or₂ a b] c
  | unmerge {a b c : OrFormula} {xs ys zs : List OrFormula} (ha : a.IsDisjunctionOf xs)
      (hb : b.IsDisjunctionOf ys) (hc : c.IsDisjunctionOf zs) (h : IsDisjunctUnion xs ys zs) :
      OrStep H [c] (or₂ a b)

/-- A derivation of `a` from the hypotheses `H` in the NOT/OR presentation. An ordinary
proof has no hypotheses; a refutation ends at the empty disjunction. -/
structure OrDerivation (H : Set OrFormula) (a : OrFormula) extends Trace OrFormula where
  /-- Each recorded formula follows from the indicated earlier formulas. -/
  justified (i : Fin (toTrace.last + 1)) : OrStep H (toTrace.inputs i) (toTrace.lines i)
  /-- The last line is the designated conclusion. -/
  concludes : toTrace.lines (Fin.last toTrace.last) = a

/-- A refutation of `H` is a derivation of FALSE. -/
abbrev OrRefutation (H : Set OrFormula) := OrDerivation H (.disj [])

/-- The total number of atom and connective occurrences on the lines. -/
def OrDerivation.size {H : Set OrFormula} {a : OrFormula} (p : OrDerivation H a) : Nat :=
  (List.ofFn fun i ↦ (p.lines i).size).sum

/-- A NOT/OR derivation is bounded-depth if every line has depth at most `d`. -/
def OrDerivation.IsBoundedDepth {H : Set OrFormula} {a : OrFormula}
    (p : OrDerivation H a) (d : Nat) : Prop :=
  ∀ i, (p.lines i).depth ≤ d

/-- A family has polynomial-size bounded-depth refutations of its negations if one depth
bound, exponent, and size constant work for all members; a refutation of a member's negation
uses that negation as its sole hypothesis. -/
def HasPolynomialSizeRefutations (family : Nat → OrFormula) : Prop :=
  ∃ d c C : Nat, ∀ n, ∃ p : OrRefutation {.neg (family n)},
    p.IsBoundedDepth d ∧ p.size ≤ C * (family n).size ^ c

end Cslib.Logic.BoundedDepthFrege
