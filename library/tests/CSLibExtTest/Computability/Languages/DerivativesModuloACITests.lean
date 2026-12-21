/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.DerivativesModuloACI

@[expose] public section

/-!
# Tests for derivatives modulo ACI

Derivatives by words; the derivatives of `a*` by the words `aⁿ` (Nipkow and Traytel,
Section 4.1), pairwise distinct as expressions, while those by `a a`, `a a a` and `a a a a` are
ACI-equivalent; the derivatives of `a* · b` by `a`, `b` and `a a`, states of the derivative
automaton modulo ACI of their Figure 1, and its loop on `a` at the class of
`((0 · a* + 1 · a*) · b + 0) + 0`; ACI equivalence on examples, an invariant that it preserves and
so two expressions with the same language that it does not relate, and its minimality; and the
automaton of `a* · b` and the comparison of derivative automata on concrete words.
-/

namespace RegularExpression.DerivativesModuloACITests

/-- `a*`. -/
abbrev aStar : RegularExpression Char := star (char 'a')

/-- Nipkow and Traytel's running example `a* · b`. -/
abbrev exampleExpr : RegularExpression Char := aStar * char 'b'

/-! ## Derivatives by words -/

example (r : RegularExpression Char) : ([] : List Char).foldl deriv r = r := rfl

example (r : RegularExpression Char) (w : List Char) (a : Char) :
    (w ++ [a]).foldl deriv r = (w.foldl deriv r).deriv a := by
  simp

/-! ## The derivatives of `a*` by the words `aⁿ` -/

example : ([] : List Char).foldl deriv aStar = aStar := rfl

example : (List.replicate 1 'a').foldl deriv aStar = 1 * aStar := rfl

example : (List.replicate 2 'a').foldl deriv aStar = 0 * aStar + 1 * aStar := rfl

example : (List.replicate 3 'a').foldl deriv aStar = 0 * aStar + (0 * aStar + 1 * aStar) :=
  rfl

/-- Without the quotient, the derivatives by `a a` and `a a a` differ. -/
example : (List.replicate 2 'a').foldl deriv aStar ≠ (List.replicate 3 'a').foldl deriv aStar :=
  (injective_foldl_deriv_replicate_star_char 'a').ne (by decide)

/-- Modulo ACI, the derivative by `a a a` is that by `a a`: `x + (x + y) ∼ (x + x) + y ∼ x + y`. -/
example : ACIEquiv ((List.replicate 3 'a').foldl deriv aStar)
    ((List.replicate 2 'a').foldl deriv aStar) :=
  (ACIEquiv.add_assoc _ _ _).trans (.add (.add_idem _) (.refl _))

/-- So the derivatives by `a a a a` and `a a` have the same class, as derivatives preserve ACI
equivalence. -/
example : Quot.mk ACIEquiv ((List.replicate 4 'a').foldl deriv aStar) =
    Quot.mk ACIEquiv ((List.replicate 2 'a').foldl deriv aStar) := by
  refine Quot.sound (ACIEquiv.trans ?_ ((ACIEquiv.add_assoc _ _ _).trans
    (.add (.add_idem _) (.refl _))))
  rw [show List.replicate 4 'a' = List.replicate 3 'a' ++ ['a'] from rfl, List.foldl_append]
  exact ((ACIEquiv.add_assoc _ _ _).trans (.add (.add_idem _) (.refl _))).deriv 'a'

/-- The classes of the derivatives of `a*` are finitely many. -/
example : (Set.range fun w : List Char ↦ Quot.mk ACIEquiv (w.foldl deriv aStar)).Finite :=
  finite_range_quot_mk_foldl_deriv aStar

/-! ## Figure 1: the derivative automaton modulo ACI of `a* · b` -/

example : ['a'].foldl deriv exampleExpr = 1 * aStar * char 'b' + 0 := rfl

example : ['b'].foldl deriv exampleExpr = 0 * aStar * char 'b' + 1 := rfl

example : ['a', 'a'].foldl deriv exampleExpr = (0 * aStar + 1 * aStar) * char 'b' + 0 + 0 :=
  rfl

example : ['a', 'a', 'a'].foldl deriv exampleExpr =
    (0 * aStar + (0 * aStar + 1 * aStar)) * char 'b' + 0 + 0 + 0 :=
  rfl

/-- The loop on `a` at the class of `((0 · a* + 1 · a*) · b + 0) + 0`. -/
example :
    ACIEquiv (['a', 'a', 'a'].foldl deriv exampleExpr) (['a', 'a'].foldl deriv exampleExpr) := by
  have hx : ACIEquiv (0 * aStar + (0 * aStar + 1 * aStar)) (0 * aStar + 1 * aStar) :=
    (ACIEquiv.add_assoc _ _ _).trans (.add (.add_idem _) (.refl _))
  refine (ACIEquiv.add (.add (.add (.mul hx (.refl _)) (.refl _)) (.refl _)) (.refl _)).trans ?_
  exact (ACIEquiv.add_assoc _ _ _).symm.trans (.add (.refl _) (.add_idem _))

/-! ## ACI equivalence -/

example : ACIEquiv (char 'a' + char 'b') (char 'b' + char 'a') := .add_comm _ _

example : ACIEquiv (char 'a' + (char 'b' + char 'a')) (char 'a' + char 'b') :=
  (ACIEquiv.add (.refl _) (.add_comm _ _)).trans
    ((ACIEquiv.add_assoc _ _ _).trans
      ((ACIEquiv.add (.add_idem _) (.refl _))))

example : ACIEquiv (star (char 'a' + char 'a')) aStar := .star (.add_idem _)

example : (char 'a' + char 'b' : RegularExpression Char).matches' =
    (char 'b' + char 'a').matches' :=
  (ACIEquiv.add_comm _ _).matches'_eq

/-- Different letters are not ACI-equivalent: their languages differ. -/
example : ¬ ACIEquiv (char 'a') (char 'b') := fun h ↦ by
  have hmem : ['a'] ∈ (char 'a' : RegularExpression Char).matches' := by decide
  rw [h.matches'_eq] at hmem
  exact absurd hmem (by decide)

/-- Whether a regular expression contains a concatenation. -/
def hasMul : RegularExpression Char → Bool
  | 0 => false
  | 1 => false
  | char _ => false
  | p + q => hasMul p || hasMul q
  | _ * _ => true
  | star p => hasMul p

/-- ACI equivalence preserves `hasMul`. -/
theorem hasMul_eq_of_aciEquiv {r s : RegularExpression Char} (h : ACIEquiv r s) :
    hasMul r = hasMul s := by
  induction h with
  | add_assoc r s t => simp [hasMul, Bool.or_assoc]
  | add_comm r s => simp [hasMul, Bool.or_comm]
  | add_idem r => simp [hasMul]
  | refl r => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih₁ ih₂ => simp [hasMul, ih₁, ih₂]
  | mul _ _ _ _ => rfl
  | star _ ih => simpa [hasMul] using ih

/-- `0` and `0 · 0` have the same language, the empty one, but are not ACI-equivalent. -/
example : (0 : RegularExpression Char).matches' = (0 * 0 : RegularExpression Char).matches' := by
  simp

example : ¬ ACIEquiv (0 : RegularExpression Char) (0 * 0) := fun h ↦
  absurd (hasMul_eq_of_aciEquiv h) (by decide)

/-- ACI equivalence is contained in every relation that contains the three equations and is
closed under the six rules. -/
example (R : RegularExpression Char → RegularExpression Char → Prop)
    (assoc : ∀ r s t, R (r + (s + t)) (r + s + t)) (comm : ∀ r s, R (r + s) (s + r))
    (idem : ∀ r, R (r + r) r) (refl : ∀ r, R r r) (symm : ∀ {r s}, R r s → R s r)
    (trans : ∀ {r s t}, R r s → R s t → R r t)
    (add : ∀ {r₁ r₂ s₁ s₂}, R r₁ s₁ → R r₂ s₂ → R (r₁ + r₂) (s₁ + s₂))
    (mul : ∀ {r₁ r₂ s₁ s₂}, R r₁ s₁ → R r₂ s₂ → R (r₁ * r₂) (s₁ * s₂))
    (star : ∀ {r s}, R r s → R r.star s.star) {r s : RegularExpression Char}
    (h : ACIEquiv r s) : R r s := by
  induction h with
  | add_assoc => exact assoc _ _ _
  | add_comm => exact comm _ _
  | add_idem => exact idem _
  | refl => exact refl _
  | symm _ ih => exact symm ih
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂
  | add _ _ ih₁ ih₂ => exact add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact mul ih₁ ih₂
  | star _ ih => exact star ih

example : ACIEquiv (((char 'a' + char 'a') * aStar).deriv 'a') ((char 'a' * aStar).deriv 'a') :=
  (ACIEquiv.mul (.add_idem _) (.refl _)).deriv 'a'

/-! ## The automaton and the comparison of derivative automata -/

/-- The automaton of `a* · b` accepts `a a b` and rejects `b a`. -/
example : ∃ M : DFA Char
      (Set.range fun w : List Char ↦ Quot.mk ACIEquiv (w.foldl deriv exampleExpr)),
    ['a', 'a', 'b'] ∈ M.accepts ∧ ['b', 'a'] ∉ M.accepts := by
  obtain ⟨M, -, -, -, hM⟩ := (finite_derivatives_modulo_aci exampleExpr).2.2.2.1
  exact ⟨M, by rw [hM]; decide, by rw [hM]; decide⟩

/-- `a*` and `a* · b` differ, as the derivatives by the empty word, which is shorter than the
bound, disagree on `matchEpsilon`. -/
example : aStar.matches' ≠ exampleExpr.matches' := by
  intro h
  have hlt : 0 < (Set.range fun w : List Char ↦ Quot.mk ACIEquiv (w.foldl deriv aStar)).ncard *
      (Set.range fun w : List Char ↦ Quot.mk ACIEquiv (w.foldl deriv exampleExpr)).ncard :=
    Nat.mul_pos ((Set.ncard_pos (finite_range_quot_mk_foldl_deriv aStar)).2 ⟨_, [], rfl⟩)
      ((Set.ncard_pos (finite_range_quot_mk_foldl_deriv exampleExpr)).2 ⟨_, [], rfl⟩)
  have := ((finite_derivatives_modulo_aci aStar).2.2.2.2.2 exampleExpr).1 h [] hlt
  exact absurd this (by decide)

end RegularExpression.DerivativesModuloACITests
