/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CookReckhowProperties
public import Cslib.Computability.Circuit.Boolean.Basic

/-!
# Proof complexity generators and their τ-formulas

For a propositional proof system `P` in the sense of Cook and Reckhow, a set of tautologies is
hard for `P` when it is infinite and, for every `c ≥ 1`, only finitely many of its members have
`P`-proofs of length at most `|τ|ᶜ`. A proof complexity generator is a function
`g : {0,1}* → {0,1}*` stretching inputs of length `n` to length `m(n) > n`, whose restriction
`gₙ` is computed by Boolean circuits `Cₙ` of size `m^{O(1)}`. For every `b ∈ {0,1}^m` the
τ-formula `τ(g)_b` encodes `Cₙ(x) ≠ b` as in the NP-completeness proof of SAT, with one atom for
each input and one auxiliary atom for each gate of `Cₙ`; it is a tautology exactly when `b` lies
outside the range of `gₙ` (`isTautology_tauFormula_iff`). The generator is hard for `P` when the
τ-formulas of the strings outside its range form a hard set, and `⋁`-hard when only finitely many
valid disjunctions of τ-formulas on pairwise disjoint atoms have short proofs.

## Main definitions

* `IsTautology`, `HasProofWithin`, `IsHardFor`: tautologies, proofs of bounded length and hard
  sets of tautologies for a propositional proof system.
* `tauFormula C b`: the τ-formula of a Boolean circuit `C` and a string `b`, and
  `tauDisjunction C bs`: the disjunction of the τ-formulas of the strings in `bs`, with each
  disjunct on its own atoms.
* `Generator`: a function with its output length and circuits; `Generator.IsHardFor` and
  `Generator.IsDisjunctionHardFor`: hardness and `⋁`-hardness for a proof system.
* `StrongGeneratorConjecture`: the conjecture that some polynomial-time function stretching
  each input by one bit has a range meeting every infinite NP set, and `IsNPImmune`.

## Main results

* `isTautology_tauFormula_iff`: `τ(C)_b` is a tautology iff `b` is not an output of `C`.
* `forall_meets_range_iff_isNPImmune_compl`: for a function stretching each input by one bit,
  its range meets every infinite NP set iff the complement of its range is NP-immune.

## References

* J. Krajíček, *On the existence of strong proof complexity generators*, Bulletin of Symbolic
  Logic (2023), doi:10.1017/bsl.2023.40, arXiv:2208.11642v4, Section 1, Conjecture 1.1 and
  Definition 3.1.
-/

@[expose] public section

namespace Cslib.Complexity.ProofComplexityGenerators

open MetaMathlibExt MetaMathlibExt.ComplexityTheory Cslib.Circuits
open Cslib.Logic.LegacyPL (Proposition)

/-- Propositional formulas over the atoms `0, 1, 2, …` and a distinguished atom `⊥` read as
false, the formula language of `Cslib.Complexity.PropositionalProofSystem`. -/
abbrev Formula := Proposition (WithBot ℕ)

/-- **Tautologies.** A formula is a tautology when it is true under every Boolean valuation of
its atoms that sends `⊥` to false. -/
def IsTautology (φ : Formula) : Prop :=
  ∀ v : WithBot ℕ → Bool, v ⊥ = false → φ.evalBool v = true

/-! ### Hard sets of tautologies -/

section HardSets

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [BitstringEncoding Γ] [BitstringEncoding Δ]
  {e : Computability.Encoding Formula Δ}

/-- **Proofs of bounded length.** For a propositional proof system `P` with formula encoding `e`,
the formula `φ` has a `P`-proof of length at most `k`: a proof word `π`, of at most `k` symbols,
that `P` maps to the encoding of `φ`. That is, `s_P(φ) ≤ k` for the lengths-of-proofs function
`s_P`. -/
def HasProofWithin (P : PropositionalProofSystem Γ e) (φ : Formula) (k : ℕ) : Prop :=
  ∃ π : List Γ, P.prove π = e.encode φ ∧ π.length ≤ k

/-- **Hard sets of tautologies.** For a propositional proof system `P` with formula encoding `e`,
a set `H` of formulas is hard for `P` when it is an infinite set of tautologies and, for every
`c ≥ 1`, only finitely many `τ ∈ H` have a `P`-proof of length at most `|τ|ᶜ`, where `|τ|` is the
length of the encoding of `τ`.

Source: J. Krajíček, *On the existence of strong proof complexity generators*, Bulletin of
Symbolic Logic (2023), arXiv:2208.11642v4, Section 1. -/
def IsHardFor (P : PropositionalProofSystem Γ e) (H : Set Formula) : Prop :=
  H ⊆ {φ | IsTautology φ} ∧ H.Infinite ∧
    ∀ c : ℕ, 1 ≤ c → {τ ∈ H | HasProofWithin P τ ((e.encode τ).length ^ c)}.Finite

end HardSets

/-! ### τ-formulas of Boolean circuits -/

/-- The constant false formula, the atom `⊥`. -/
def falsum : Formula := .atom ⊥

/-- The constant true formula `⊥ → ⊥`. -/
def verum : Formula := .imp (.atom ⊥) (.atom ⊥)

/-- Negation `φ → ⊥`. -/
def neg (φ : Formula) : Formula := .imp φ (.atom ⊥)

/-- Equivalence `(φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : Formula) : Formula := .and (.imp φ ψ) (.imp ψ φ)

/-- The atom numbered `k`. -/
def var (k : ℕ) : Formula := .atom (some k)

/-- The disjunction of a list of formulas, nested to the right; the empty disjunction is
`falsum`. -/
def bigOr : List Formula → Formula
  | [] => falsum
  | [φ] => φ
  | φ :: ψ :: l => .or φ (bigOr (ψ :: l))

/-- The atom of a wire of a circuit with `n` inputs: input `i` is the atom `i`, and gate `j` is
the auxiliary atom `n + j`. -/
def wireAtom {n s : ℕ} : Wire n s → ℕ := Wire.elim (fun i => i.val) (fun j => n + j.val)

/-- The formula computing a De Morgan operation from formulas for its arguments. -/
def opFormula : (op : Boolean.Op) → (Fin (Boolean.signature.Arity op) → Formula) → Formula
  | .const true, _ => verum
  | .const false, _ => falsum
  | .not, a => neg (a 0)
  | .and, a => .and (a 0) (a 1)
  | .or, a => .or (a 0) (a 1)

/-- The formula computing a gate from the atoms of its argument wires. -/
def lineFormula {n s : ℕ} (line : Line Boolean.signature n s) : Formula :=
  opFormula line.op fun k => var (wireAtom (line.wires k))

/-- The formula stating that the auxiliary atom of every gate of a program has the value the gate
computes from its argument wires: the conjunction, over the gates `j`, of
`y_j ↔ op_j(arguments)`. -/
def defFormula {n : ℕ} : {s : ℕ} → Program Boolean.signature n s → Formula
  | 0, .empty => verum
  | s + 1, .gate p line => .and (defFormula p) (iff (var (n + s)) (lineFormula line))

/-- The literal stating that a wire differs from the bit `b`: the negated atom of the wire if `b`
is true, and the atom itself otherwise. -/
def neqLiteral {n s : ℕ} (w : Wire n s) (b : Bool) : Formula :=
  if b then neg (var (wireAtom w)) else var (wireAtom w)

/-- **τ-formulas.** For a Boolean circuit `C` in the De Morgan basis with `n` inputs and `m`
outputs and a string `b ∈ {0,1}^m`, the formula `τ(C)_b` encoding `C(x) ≠ b` as in the
NP-completeness proof of SAT. Its atoms are the inputs `x_0, …, x_{n-1}` (atoms `0, …, n - 1`)
and one auxiliary atom `y_j` for each gate `j` (atom `n + j`). It is the implication
`Def_C(x, y) → ⋁_{k < m} (out_k ≠ b_k)`, where `Def_C` is the conjunction over the gates of
`y_j ↔ op_j(arguments)` (`defFormula`), and the literal `out_k ≠ b_k` is the atom of the `k`-th
output wire, negated when `b_k` is true. Constants are `⊥ → ⊥` and `⊥`, and negation is `· → ⊥`.
It is a tautology exactly when `b` is not an output of `C` (`isTautology_tauFormula_iff`).

Source: J. Krajíček, *On the existence of strong proof complexity generators*, Bulletin of
Symbolic Logic (2023), arXiv:2208.11642v4, Section 1, where the encoding is described as the
natural one from the NP-completeness proof of SAT. -/
def tauFormula {n m : ℕ} (C : Circuit Boolean.signature n m) (b : Fin m → Bool) : Formula :=
  .imp (defFormula C.program) (bigOr (List.ofFn fun k => neqLiteral (C.outputs k) (b k)))

/-- The formula `φ` with every atom `k` renamed to `k + d`; `⊥` is kept. -/
def shift (d : ℕ) (φ : Formula) : Formula :=
  φ.subst fun a => .atom (a.map (· + d))

/-- **Disjunctions of τ-formulas.** For a Boolean circuit `C` with `n` inputs and strings
`b_1, …, b_r`, the disjunction `τ(C)_{b_1} ∨ ⋯ ∨ τ(C)_{b_r}` in which the copies use pairwise
disjoint sets of atoms: the `i`-th copy (counting from `0`) has every atom, input or auxiliary,
moved up by `i (n + |C|)`, where `|C|` is the number of gates.

Source: J. Krajíček, *On the existence of strong proof complexity generators*, Bulletin of
Symbolic Logic (2023), arXiv:2208.11642v4, Definition 3.1, with disjuncts on different inputs as
in the proof of Lemma 3.3. -/
def tauDisjunction {n m : ℕ} (C : Circuit Boolean.signature n m) (bs : List (Fin m → Bool)) :
    Formula :=
  bigOr (bs.mapIdx fun i b => shift (i * (n + C.size)) (tauFormula C b))

section Evaluation

variable {v : WithBot ℕ → Bool}

/-- The truth value of `bigOr l` is the disjunction of the truth values of the members of `l`,
when `⊥` is false. -/
theorem evalBool_bigOr (hv : v ⊥ = false) :
    ∀ l : List Formula, (bigOr l).evalBool v = true ↔ ∃ φ ∈ l, φ.evalBool v = true
  | [] => by simp [bigOr, falsum, hv]
  | [φ] => by simp [bigOr]
  | φ :: ψ :: l => by
    rw [bigOr, Cslib.Logic.LegacyPL.Proposition.evalBool, Bool.or_eq_true, evalBool_bigOr hv]
    simp

/-- The truth value of the formula of a De Morgan operation is the operation applied to the truth
values of its arguments, when `⊥` is false. -/
theorem evalBool_opFormula (hv : v ⊥ = false) (op : Boolean.Op)
    (a : Fin (Boolean.signature.Arity op) → Formula) :
    (opFormula op a).evalBool v = Boolean.interpretation op fun k => (a k).evalBool v := by
  cases op with
  | const b =>
    cases b <;>
      simp [opFormula, verum, falsum, Boolean.interpretation,
        Cslib.Logic.LegacyPL.Proposition.evalBool, hv]
  | not => simp [opFormula, neg, Boolean.interpretation,
      Cslib.Logic.LegacyPL.Proposition.evalBool, hv]
  | and => simp [opFormula, Boolean.interpretation, Cslib.Logic.LegacyPL.Proposition.evalBool]
  | or => simp [opFormula, Boolean.interpretation, Cslib.Logic.LegacyPL.Proposition.evalBool]

/-- The atom of a wire takes the value of the wire when the auxiliary atoms take the values of
the gates. -/
theorem evalBool_var_wireAtom {n s : ℕ} (gates : Fin s → Bool)
    (hg : ∀ j : Fin s, v (some (n + j)) = gates j) (w : Wire n s) :
    (var (wireAtom w)).evalBool v = Wire.elim (fun i => v (some i.val)) gates w := by
  cases w with
  | input i => rfl
  | gate j => exact hg j

/-- **The definition formula of a program.** When `⊥` is false, `Def(x, y)` is true exactly when
every auxiliary atom `y_j` has the value of gate `j` on the input `x_i = v(i)`. -/
theorem evalBool_defFormula (hv : v ⊥ = false) {n : ℕ} :
    ∀ {s : ℕ} (p : Program Boolean.signature n s),
      (defFormula p).evalBool v = true ↔
        ∀ j : Fin s, v (some (n + j)) = p.eval Boolean.interpretation (fun i => v (some i.val)) j
  | 0, .empty => by simp [defFormula, verum, Cslib.Logic.LegacyPL.Proposition.evalBool, hv]
  | s + 1, .gate p line => by
    have ih := evalBool_defFormula hv p
    have hline : ∀ (_ : ∀ j : Fin s,
        v (some (n + j)) = p.eval Boolean.interpretation (fun i => v (some i.val)) j),
        (lineFormula line).evalBool v =
          line.eval Boolean.interpretation (fun i => v (some i.val))
            (p.eval Boolean.interpretation (fun i => v (some i.val))) := by
      intro hg
      rw [lineFormula, evalBool_opFormula hv, Line.eval]
      congr 1
      funext k
      exact evalBool_var_wireAtom _ hg _
    rw [Fin.forall_fin_succ']
    simp only [Program.eval_gate_castSucc, Program.eval_gate_last, Fin.val_castSucc, Fin.val_last]
    rw [defFormula, Cslib.Logic.LegacyPL.Proposition.evalBool, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hg, hi⟩
      refine ⟨hg, ?_⟩
      rw [← hline hg]
      simp only [iff, var, Cslib.Logic.LegacyPL.Proposition.evalBool] at hi ⊢
      revert hi
      cases v (some (n + s)) <;> cases (lineFormula line).evalBool v <;> simp
    · rintro ⟨hg, hl⟩
      refine ⟨hg, ?_⟩
      rw [← hline hg] at hl
      simp only [iff, var, Cslib.Logic.LegacyPL.Proposition.evalBool, hl]
      cases (lineFormula line).evalBool v <;> simp

end Evaluation

/-- **τ-formulas express non-membership in the range.** For a Boolean circuit `C` with `n`
inputs and `m` outputs and a string `b ∈ {0,1}^m`, the τ-formula `τ(C)_b` is a tautology exactly
when `b` is not an output of `C`. -/
theorem isTautology_tauFormula_iff {n m : ℕ} (C : Circuit Boolean.signature n m)
    (b : Fin m → Bool) :
    IsTautology (tauFormula C b) ↔ b ∉ Set.range (C.eval Boolean.interpretation) := by
  set p := C.program
  -- The literal `out_k ≠ b_k` is true exactly when the value of output wire `k` differs from
  -- `b_k`.
  have hlit : ∀ (v : WithBot ℕ → Bool) (hv : v ⊥ = false) (k : Fin m),
      (neqLiteral (C.outputs k) (b k)).evalBool v = true ↔
        (var (wireAtom (C.outputs k))).evalBool v ≠ b k := by
    intro v hv k
    unfold neqLiteral
    cases hb : b k <;>
      simp [neg, Cslib.Logic.LegacyPL.Proposition.evalBool, hv]
  have heval : ∀ (v : WithBot ℕ → Bool) (x : Fin n → Bool),
      (∀ i : Fin n, v (some i.val) = x i) →
      (∀ j : Fin C.size, v (some (n + j)) = p.eval Boolean.interpretation x j) →
      ∀ k, (var (wireAtom (C.outputs k))).evalBool v = C.eval Boolean.interpretation x k := by
    intro v x hx hg k
    rw [evalBool_var_wireAtom _ hg, Circuit.eval, Function.comp_apply, Program.trace]
    congr 1
    funext i
    exact hx i
  constructor
  · rintro htaut ⟨x, hx⟩
    let v : WithBot ℕ → Bool := fun a => match a with
      | none => false
      | some k => if h : k < n then x ⟨k, h⟩ else
          if h' : k - n < C.size then p.eval Boolean.interpretation x ⟨k - n, h'⟩ else false
    have hv : v ⊥ = false := rfl
    have hxv : ∀ i : Fin n, v (some i.val) = x i := fun i => by simp [v, i.isLt]
    have hgv : ∀ j : Fin C.size, v (some (n + j)) = p.eval Boolean.interpretation x j := by
      intro j
      simp [v, j.isLt]
    have hdef : (defFormula p).evalBool v = true := by
      rw [evalBool_defFormula hv]
      intro j
      rw [hgv j]
      congr 1
      funext i
      exact (hxv i).symm
    have h := htaut v hv
    rw [tauFormula, Cslib.Logic.LegacyPL.Proposition.evalBool, hdef, Bool.not_true,
      Bool.false_or, evalBool_bigOr hv] at h
    obtain ⟨φ, hφ, hφv⟩ := h
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).mp hφ
    rw [hlit v hv k, heval v x hxv hgv k, hx] at hφv
    exact hφv rfl
  · intro hb v hv
    rw [tauFormula, Cslib.Logic.LegacyPL.Proposition.evalBool, Bool.or_eq_true]
    by_cases hdef : (defFormula p).evalBool v = true
    · right
      have hg := (evalBool_defFormula hv p).mp hdef
      have hne : C.eval Boolean.interpretation (fun i => v (some i.val)) ≠ b :=
        fun h => hb ⟨_, h⟩
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
      rw [evalBool_bigOr hv]
      refine ⟨_, (List.mem_ofFn' _ _).mpr ⟨k, rfl⟩, ?_⟩
      rw [hlit v hv k, heval v _ (fun _ => rfl) hg k]
      exact hk
    · left
      simpa using hdef

/-! ### Proof complexity generators -/

/-- **Proof complexity generators.** A function `g : {0,1}* → {0,1}*` that maps every input of
length `n` to an output of length `m(n) > n`, given with circuits `Cₙ` in the De Morgan basis of
size `m^{O(1)}` (at most `c · m(n)ᶜ` gates for a constant `c`) computing its restrictions
`gₙ = g|_{{0,1}ⁿ}`.

Source: J. Krajíček, *On the existence of strong proof complexity generators*, Bulletin of
Symbolic Logic (2023), arXiv:2208.11642v4, Section 1. -/
structure Generator where
  /-- The function `g`. -/
  toFun : List Bool → List Bool
  /-- The output length `m(n)` on inputs of length `n`. -/
  outputLength : ℕ → ℕ
  /-- Every input is stretched: `n < m(n)`. -/
  lt_outputLength : ∀ n, n < outputLength n
  /-- The circuit `Cₙ` computing `gₙ`. -/
  circuit : (n : ℕ) → Circuit Boolean.signature n (outputLength n)
  /-- The circuits have size `m^{O(1)}`. -/
  size_le : ∃ c : ℕ, ∀ n, (circuit n).size ≤ c * outputLength n ^ c
  /-- `Cₙ` computes `g` on the inputs of length `n`. -/
  toFun_ofFn : ∀ n (x : Fin n → Bool),
    toFun (List.ofFn x) = List.ofFn ((circuit n).eval Boolean.interpretation x)

namespace Generator

variable (g : Generator)

/-- The range `rng(gₙ) ⊆ {0,1}^{m(n)}` of the restriction of `g` to the inputs of length `n`. -/
def range (n : ℕ) : Set (Fin (g.outputLength n) → Bool) :=
  Set.range ((g.circuit n).eval Boolean.interpretation)

/-- The τ-formulas `τ(g)_b` of the strings `b ∈ {0,1}^{m(n)} \ rng(gₙ)`, over all `n ≥ 1`. -/
def tauFormulas : Set Formula :=
  {φ | ∃ n, 1 ≤ n ∧ ∃ b, b ∉ g.range n ∧ φ = tauFormula (g.circuit n) b}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [BitstringEncoding Γ] [BitstringEncoding Δ]
  {e : Computability.Encoding Formula Δ}

/-- **Generators hard for a proof system.** A generator `g` is hard for a propositional proof
system `P` when the set `⋃_{n ≥ 1} {τ(g)_b : b ∈ {0,1}^{m(n)} \ rng(gₙ)}` is hard for `P`.

Source: J. Krajíček, *On the existence of strong proof complexity generators*, Bulletin of
Symbolic Logic (2023), arXiv:2208.11642v4, Section 1. -/
def IsHardFor (P : PropositionalProofSystem Γ e) : Prop :=
  ProofComplexityGenerators.IsHardFor P g.tauFormulas

/-- **`⋁`-hard generators.** A generator `g` is `⋁`-hard for a propositional proof system `P`
when, for every `c ≥ 1`, only finitely many valid disjunctions
`τ(gₙ)_{b_1} ∨ ⋯ ∨ τ(gₙ)_{b_r}`, with `n, r ≥ 1`, arbitrary `b_1, …, b_r ∈ {0,1}^{m(n)}` and the
disjuncts on pairwise disjoint atoms (`tauDisjunction`), have a `P`-proof of length at most
`m(n)ᶜ`.

Source: J. Krajíček, *On the existence of strong proof complexity generators*, Bulletin of
Symbolic Logic (2023), arXiv:2208.11642v4, Definition 3.1. -/
def IsDisjunctionHardFor (P : PropositionalProofSystem Γ e) : Prop :=
  ∀ c : ℕ, 1 ≤ c → {φ | ∃ n, 1 ≤ n ∧ ∃ bs : List (Fin (g.outputLength n) → Bool), bs ≠ [] ∧
    φ = tauDisjunction (g.circuit n) bs ∧ IsTautology φ ∧
      HasProofWithin P φ (g.outputLength n ^ c)}.Finite

end Generator

/-! ### The conjecture -/

/-- **NP-immune sets.** A set of bitstrings is NP-immune when it is infinite and every NP set it
contains is finite. -/
def IsNPImmune (S : Set (List Bool)) : Prop :=
  S.Infinite ∧ ∀ L ∈ NP, {x | L x = true} ⊆ S → {x | L x = true}.Finite

/-- **Conjecture: a generator hard for all proof systems.** There is a polynomial-time function
`g : {0,1}* → {0,1}*` stretching each input by one bit whose range meets every infinite NP set.
By `forall_meets_range_iff_isNPImmune_compl`, the last condition says that the complement of the
range of `g` is NP-immune.

Source: J. Krajíček, *On the existence of strong proof complexity generators*, Bulletin of
Symbolic Logic (2023), arXiv:2208.11642v4, Section 1, Conjecture 1.1. -/
def StrongGeneratorConjecture : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧ (∀ x, (g x).length = x.length + 1) ∧
    ∀ L ∈ NP, {x | L x = true}.Infinite → ∃ x, L (g x) = true

/-- A function stretching each input by one bit misses a string of every length `n + 1`, so the
complement of its range is infinite. -/
theorem infinite_compl_range_of_length_eq {g : List Bool → List Bool}
    (hg : ∀ x, (g x).length = x.length + 1) : (Set.range g)ᶜ.Infinite := by
  have hmiss : ∀ n : ℕ, ∃ y : List Bool, y.length = n + 1 ∧ y ∉ Set.range g := by
    intro n
    by_contra! hall
    let f : (Fin n → Bool) → (Fin (n + 1) → Bool) := fun x k => (g (List.ofFn x)).getD k false
    have hf : Function.Surjective f := by
      intro y
      obtain ⟨x', hx'⟩ := hall (List.ofFn y) (by simp)
      have hlen : x'.length = n := by
        have := congrArg List.length hx'
        rw [hg, List.length_ofFn] at this
        omega
      refine ⟨fun i => x'.get (i.cast hlen.symm), ?_⟩
      have hofFn : List.ofFn (fun i : Fin n => x'.get (i.cast hlen.symm)) = x' := by
        apply List.ext_get (by simp [hlen])
        intro i h₁ h₂
        simp
      funext k
      simp only [f, hofFn, hx']
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    have := Fintype.card_le_of_surjective f hf
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    have h2 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_succ (by decide)
    omega
  choose y hy using hmiss
  refine Set.infinite_of_injective_forall_mem (f := y) ?_ fun n => (hy n).2
  intro a b hab
  have := congrArg List.length hab
  rw [(hy a).1, (hy b).1] at this
  omega

/-- **Meeting every infinite NP set is NP-immunity of the complement.** For a function `g`
stretching each input by one bit, its range meets every infinite NP set exactly when the
complement of its range is NP-immune. -/
theorem forall_meets_range_iff_isNPImmune_compl {g : List Bool → List Bool}
    (hg : ∀ x, (g x).length = x.length + 1) :
    (∀ L ∈ NP, {x | L x = true}.Infinite → ∃ x, L (g x) = true) ↔
      IsNPImmune (Set.range g)ᶜ := by
  constructor
  · intro h
    refine ⟨infinite_compl_range_of_length_eq hg, fun L hL hsub => ?_⟩
    by_contra hinf
    obtain ⟨x, hx⟩ := h L hL hinf
    exact hsub hx ⟨x, rfl⟩
  · rintro ⟨-, h⟩ L hL hinf
    by_contra! hno
    refine hinf (h L hL ?_)
    rintro y hy ⟨x, rfl⟩
    exact absurd hy (by simp [hno x])

end Cslib.Complexity.ProofComplexityGenerators
