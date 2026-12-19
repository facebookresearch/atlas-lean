/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.AntimirovPartialDerivatives

@[expose] public section

/-!
# Tests for Antimirov partial derivatives

The partial derivatives of Nipkow and Traytel's running example `a* · b` (their Figure 4): from
`a* · b`, the letter `a` leads to `(1 · a*) · b`, which `a` leads to itself, and `b` leads from
either to `1`, which has no partial derivatives. The sets reached along words, a sum that the
partial derivatives split where the Brzozowski derivative keeps one expression, both branches
of the concatenation case, the characteristic property and the automaton on concrete words.
-/

namespace RegularExpression.AntimirovPartialDerivativesTests

/-- The running example `a* · b`. -/
abbrev exampleExpr : RegularExpression Char := star (char 'a') * char 'b'

/-- Its partial derivative by `a`, `(1 · a*) · b`. -/
abbrev exampleExprA : RegularExpression Char := 1 * star (char 'a') * char 'b'

/-! ## Values of `pder` -/

example : exampleExpr.pder 'a' = {exampleExprA} := by decide

example : exampleExpr.pder 'b' = {1} := by decide

example : exampleExprA.pder 'a' = {exampleExprA} := by decide

example : exampleExprA.pder 'b' = {1} := by decide

example : (1 : RegularExpression Char).pder 'a' = ∅ := by decide

example : (0 : RegularExpression Char).pder 'a' = ∅ := by decide

/-- A letter that does not occur gives no partial derivatives. -/
example : exampleExpr.pder 'c' = ∅ := by decide

/-- The left factor of `a · b` does not match the empty word, so the partial derivatives by
`b` of the right factor do not count. -/
example : (char 'a' * char 'b').pder 'b' = ∅ := by decide

example : (char 'a' * char 'b').pder 'a' = {1 * char 'b'} := by decide

/-- Partial derivatives split a sum into a set of two expressions, where the Brzozowski
derivative is one sum. -/
example : (char 'a' * char 'b' + char 'a' * char 'c').pder 'a' = {1 * char 'b', 1 * char 'c'} := by
  decide

example : (char 'a' * char 'b' + char 'a' * char 'c').deriv 'a' = 1 * char 'b' + 1 * char 'c' := by
  decide

/-- The same partial derivative from both summands is kept once. -/
example : (char 'a' + char 'a').pder 'a' = {1} := by decide

example : (star (char 'a' + char 'b')).pder 'b' = {1 * star (char 'a' + char 'b')} := by decide

/-! ## The sets reached along words -/

/-- The set reached from `{r}` along `w`, as in `finite_range_foldl_biUnion_pder`. -/
abbrev reached (r : RegularExpression Char) (w : List Char) : Finset (RegularExpression Char) :=
  w.foldl (fun R a ↦ R.biUnion (·.pder a)) {r}

example : reached exampleExpr [] = {exampleExpr} := by decide

example : reached exampleExpr ['a'] = {exampleExprA} := by decide

example : reached exampleExpr ['a', 'a', 'a'] = {exampleExprA} := by decide

example : reached exampleExpr ['a', 'b'] = {1} := by decide

example : reached exampleExpr ['b'] = {1} := by decide

example : reached exampleExpr ['b', 'a'] = ∅ := by decide

example : reached (char 'a' * char 'b' + char 'a' * char 'c') ['a'] =
    {1 * char 'b', 1 * char 'c'} := by
  decide

example : (Set.range (reached exampleExpr)).Finite := finite_range_foldl_biUnion_pder exampleExpr

/-! ## The empty word and the characteristic property -/

example : [] ∈ (star (char 'a')).matches' := (matchEpsilon_iff _).1 rfl

example : [] ∉ exampleExpr.matches' := fun h ↦ absurd ((matchEpsilon_iff _).2 h) (by decide)

/-- The word `b` is in the left quotient of `L(a* · b)` by `a`, through its partial derivative
`(1 · a*) · b`. -/
example : ['b'] ∈ exampleExpr.matches'.leftQuotient ['a'] := by
  rw [← iSup_matches'_pder_eq_leftQuotient]
  simp only [Language.mem_iSup]
  exact ⟨exampleExprA, by decide, by decide⟩

/-- The word `a` is not in the left quotient of `L(a* · b)` by `b`, whose only partial
derivative is `1`. -/
example : ['a'] ∉ exampleExpr.matches'.leftQuotient ['b'] := by
  rw [← iSup_matches'_pder_eq_leftQuotient]
  simp only [Language.mem_iSup, not_exists]
  intro s hs
  rw [show exampleExpr.pder 'b' = {1} by decide, Finset.mem_singleton] at hs
  subst hs
  decide

example : (exampleExpr.deriv 'a').matches' = ⨆ s ∈ exampleExpr.pder 'a', s.matches' :=
  (iSup_matches'_pder exampleExpr 'a').symm

/-! ## The partial derivative automaton -/

/-- The automaton of `a* · b` accepts `a a b`. -/
example : ['a', 'a', 'b'] ∈
    ({ step := fun s a ↦ ↑(s.pder a), start := {exampleExpr}, accept := {s | s.matchEpsilon} } :
      NFA Char (RegularExpression Char)).accepts := by
  rw [(pder_automaton_accepts_and_finite exampleExpr).1]
  decide

/-- The deterministic automaton of `a* · b` rejects `b a`. -/
example : ['b', 'a'] ∉
    ({ step := fun s a ↦ ↑(s.pder a), start := {exampleExpr}, accept := {s | s.matchEpsilon} } :
      NFA Char (RegularExpression Char)).toDFA.accepts := by
  rw [(pder_automaton_accepts_and_finite exampleExpr).2.2.1]
  decide

example : (Set.range
    ({ step := fun s a ↦ ↑(s.pder a), start := {exampleExpr}, accept := {s | s.matchEpsilon} } :
      NFA Char (RegularExpression Char)).toDFA.eval).Finite :=
  (pder_automaton_accepts_and_finite exampleExpr).2.2.2

end RegularExpression.AntimirovPartialDerivativesTests
