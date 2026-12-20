/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.TimedIMP.BigStep
public import Mathlib.Algebra.Order.Monoid.WithTop

/-!
# Quantitative Hoare logic for time bounds

Quantitative validity and derivability over integer-state IMP with the timed big-step
semantics, following Haslbeck and Nipkow.
-/

@[expose] public section

namespace Cslib.TimedIMP.QuantitativeHoare

/-- **Potentials over integer states.** A potential maps every state `s : String → Int`
to an extended natural number, `⊤` standing for infinity. Addition, `1` and `≤` are
pointwise, so `P + 1` is `s ↦ P s + 1`. -/
abbrev Potential := (String → Int) → WithTop ℕ

/-- **Lifting of a state predicate (Haslbeck and Nipkow, AFP `emb`).** `liftPred B` maps
`s` to `0` when `B s` holds and to `⊤` otherwise. -/
def liftPred (B : (String → Int) → Bool) : Potential :=
  fun s => if B s then 0 else ⊤

/-- **Lifting of a guard.** `liftGuard b` maps `s` to `0` when `b` evaluates to true in
`s` and to `⊤` otherwise. -/
def liftGuard (b : BExp) : Potential :=
  liftPred fun s => b.eval s

/-- **Closure under the six quantitative rules.**
Write `R(P,c,Q)` for membership of a triple. Potentials are ordered and added pointwise.
Write `↑b` for the potential that is zero where `b` holds and infinity elsewhere.
Closure means that the following hold for every choice of the indicated data:

* Skip: `R(P+1, skip, P)`.
* Assignment: `R(s ↦ P(s[x ↦ a(s)])+1, x := a, P)`, evaluating `a` in the old state `s`.
* Sequence: `R(P,c₁,S)` and `R(S,c₂,Q)` imply `R(P,c₁;c₂,Q)`.
* Conditional: `R(P+↑b,c₁,Q)` and `R(P+↑(¬b),c₂,Q)` imply `R(P+1,if b then c₁ else c₂,Q)`.
* Loop: `R(I+↑b,c,I+1)` implies `R(I+1,while b do c,I+↑(¬b))`.
* Consequence: `R(P,c,Q)`, `P ≤ P′` and `Q′ ≤ Q` imply `R(P′,c,Q′)`. -/
structure RulesClosed (R : Potential → Cmd → Potential → Prop) : Prop where
  skip (P : Potential) : R (P + 1) .skip P
  assign (P : Potential) (x : String) (a : AExp) :
    R (fun s => P (Function.update s x (a.eval s)) + 1) (.assign x a) P
  seq (P₁ P₂ P₃ : Potential) (c₁ c₂ : Cmd) :
    R P₁ c₁ P₂ → R P₂ c₂ P₃ → R P₁ (.seq c₁ c₂) P₃
  ite (P Q : Potential) (b : BExp) (c₁ c₂ : Cmd) :
    R (P + liftGuard b) c₁ Q → R (P + liftGuard (.not b)) c₂ Q →
      R (P + 1) (.ite b c₁ c₂) Q
  whileLoop (I : Potential) (b : BExp) (c : Cmd) :
    R (I + liftGuard b) c (I + 1) →
      R (I + 1) (.while b c) (I + liftGuard (.not b))
  consequence (P P' Q Q' : Potential) (c : Cmd) :
    R P c Q → P ≤ P' → Q' ≤ Q → R P' c Q'

/-- **Quantitative Hoare logic for time bounds.** `valid` is quantitative validity `⊨₂`:
every state of finite prepotential reaches a state `t` in time `p` with
`↑p + Q t ≤ P s`. `derivable` is the least relation closed under the six rules of
`RulesClosed`, that is, derivability `⊢₂`. -/
structure Logic where
  valid : Potential → Cmd → Potential → Prop
  valid_iff (P : Potential) (c : Cmd) (Q : Potential) :
    valid P c Q ↔ ∀ (s : String → Int), P s < ⊤ →
      ∃ (t : String → Int) (p : Nat),
        BigStep c s p t ∧ (p : WithTop ℕ) + Q t ≤ P s
  derivable : Potential → Cmd → Potential → Prop
  rules : RulesClosed derivable
  least (R : Potential → Cmd → Potential → Prop) (hR : RulesClosed R)
    (P : Potential) (c : Cmd) (Q : Potential) :
    derivable P c Q → R P c Q

/-- **Quantitative Hoare logic for time bounds.** The validity notion `⊨₂` and the proof
system `⊢₂` over integer-state IMP with the timed big-step semantics `BigStep`: states
map strings to integers, potentials map states to `ℕ ∪ {∞}`, and the six rules are skip,
assignment, sequence, conditional, loop and consequence. A finite prepotential guarantees
termination, and the difference between pre- and postpotential bounds the running time.

Source: M. P. L. Haslbeck and T. Nipkow, “Hoare Logics for Time Bounds: A Study in Meta Theory”,
TACAS 2018, LNCS 10805, pp. 155–171, §3.2, Fig. 3. <https://doi.org/10.1007/978-3-319-89960-2_9>

Source: M. P. L. Haslbeck and T. Nipkow, “Hoare Logics for Time Bounds”, Archive of Formal Proofs,
6 February 2026, §§5.1–5.2 and the preceding definition of `emb` (`hoare2_valid`, `hoare2`).
<https://www.isa-afp.org/entries/Hoare_Time.html>. -/
def_wanted quantitativeHoareLogic : Logic

end Cslib.TimedIMP.QuantitativeHoare
