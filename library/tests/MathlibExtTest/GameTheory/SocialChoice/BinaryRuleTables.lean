/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.BinaryRuleTables

namespace MathlibExtTest.GameTheory.SocialChoice.BinaryRuleTables

open MathlibExt.GameTheory.SocialChoice.BinaryRuleTables

/-! ### Encodings -/

-- Voter `i` ranking `true` first sets bit `i` of the profile code.
example : profileCode ![true, false, true] = 5 := by decide +kernel
example : profileOfCode 6 = ![false, true, true] := by decide +kernel

-- The enumeration lists 256 distinct tables and the codes round-trip on every one.
example : allTables.length = 256 := length_allTables
example : ∀ k : Fin 256, indexOfTable (tableOfIndex k) = k := by decide +kernel
example : tableOfIndex 232 = majorityTable := by decide +kernel

-- In the course's most-significant-bit-first display, voter 1 is Lean index 2.
-- The low-bit projection (Lean index 0) has a different truth table.
example : indexOfTable (ruleTableEquiv (dictator 2)) = 240 ∧
    indexOfTable (ruleTableEquiv (dictator 0)) = 170 := by decide +kernel

-- An asymmetric rule and its relabelling by `swap 0 1` stay two distinct rules and tables.
private def firstNotSecond : Rule (Fin 3) := fun p => p 0 && !p 1

example : indexOfTable (ruleTableEquiv firstNotSecond) = 34 := by decide +kernel
example : indexOfTable (ruleTableEquiv fun p => firstNotSecond (p ∘ Equiv.swap 0 1)) = 68 := by
  decide +kernel
example : firstNotSecond ≠ fun p => firstNotSecond (p ∘ Equiv.swap 0 1) := fun h =>
  absurd (congrArg ruleTableEquiv h) (by decide +kernel)
example : firstNotSecond ∈ allRules := mem_allRules _

/-! ### Census of the search space -/

-- Anonymous rules depend only on the number of `true` ballots (0 to 3): `2 ^ 4` of them.
example : (allTables.filter checkAnonymous).length = 16 := by decide +kernel
-- Neutral rules are fixed by their values on the four profiles where voter `0` ranks `false`.
example : (allTables.filter checkNeutral).length = 16 := by decide +kernel
example : (allTables.filter checkMonotone).length = 20 := by decide +kernel

-- Each pair of axioms leaves rules other than majority, so no axiom can be dropped.
-- Anonymous and neutral: anti-majority, parity, anti-parity and majority.
example : (allTables.filter fun t => checkAnonymous t && checkNeutral t).map indexOfTable =
    [23, 105, 150, 232] := by decide +kernel
-- Anonymous and monotone: the two constants, unanimity for either alternative, and majority.
example : (allTables.filter fun t => checkAnonymous t && checkMonotone t).map indexOfTable =
    [0, 128, 232, 254, 255] := by decide +kernel
-- Neutral and monotone: the three dictators and majority.
example : (allTables.filter fun t => checkNeutral t && checkMonotone t).map indexOfTable =
    [170, 204, 232, 240] := by decide +kernel

/-! ### Independence witnesses, checked semantically -/

-- The constant rule is anonymous and monotone but not neutral.
private def alwaysTrue : Rule (Fin 3) := fun _ => true

example : Anonymous alwaysTrue := fun _ _ => rfl
example : OneVoteMonotone alwaysTrue := fun _ _ => rfl
example : ¬ Neutral alwaysTrue := fun h => absurd (h Equiv.boolNot ![true, true, true]) (by decide)

-- The parity rule is anonymous and neutral but not monotone: voter `1` joining the winner
-- `true` at profile `(true, false, false)` makes `false` win.
private def parity : Rule (Fin 3) := fun p => xor (p 0) (xor (p 1) (p 2))

example : Anonymous parity := by
  rw [← ruleTableEquiv.symm_apply_apply parity, ← checkAnonymous_iff]
  decide +kernel
example : Neutral parity := by
  rw [← ruleTableEquiv.symm_apply_apply parity, ← checkNeutral_iff]
  decide +kernel
example : parity ![true, false, false] = true ∧
    parity (Function.update ![true, false, false] 1 true) = false := by decide +kernel
example : ¬ OneVoteMonotone parity := fun h =>
  absurd (h ![true, false, false] 1) (by decide +kernel)

-- A named voter is neutral and monotone, yet a transposition involving that voter moves the
-- outcome.
example : Neutral (dictator (1 : Fin 3)) := dictator_neutral 1
example : OneVoteMonotone (dictator (1 : Fin 3)) := dictator_oneVoteMonotone 1
example : ¬ Anonymous (dictator (1 : Fin 3)) := not_anonymous_dictator (j := 0) (by decide)
example : check (ruleTableEquiv (dictator 2)) = false := by decide +kernel

-- Invariance under one transposition is not anonymity: voter `2`'s projection ignores
-- `swap 0 1` but not `swap 0 2`.
example : ∀ p : Fin 3 → Bool, dictator 2 (p ∘ Equiv.swap 0 1) = dictator 2 p := by
  decide +kernel
example : dictator (2 : Fin 3) (![true, false, false] ∘ Equiv.swap 0 2) ≠
    dictator 2 ![true, false, false] := by decide +kernel

/-! ### Certificate and uniqueness -/

-- Majority elects `true` exactly when at least two of the three voters rank it first.
example : majority ![true, true, false] = true ∧ majority ![false, false, true] = false := by
  decide +kernel

-- Flipping any single row of the majority table fails the checker.
example : ∀ r : Fin 8, check (Function.update majorityTable r (!majorityTable r)) = false := by
  decide +kernel

-- Client: any anonymous, neutral, one-vote monotone three-voter rule elects `true` when voters
-- `0` and `2` rank it first.
example (f : Rule (Fin 3)) (hA : Anonymous f) (hN : Neutral f) (hM : OneVoteMonotone f) :
    f ![true, false, true] = true := by
  rw [(axioms_iff_eq_majority f).mp ⟨hA, hN, hM⟩]
  decide +kernel

example : ∃! f : Rule (Fin 3), Anonymous f ∧ Neutral f ∧ OneVoteMonotone f := existsUnique_axioms

/-! ### Boundary: the search is for three voters -/

-- With two voters the same `majority` breaks ties toward `false`, so it is not neutral.
example : majority ![true, false] = false ∧ majority ![false, true] = false := by decide +kernel
example : ¬ Neutral (majority : Rule (Fin 2)) := fun h =>
  absurd (h Equiv.boolNot ![true, false]) (by decide +kernel)

-- The dictator lemma is not tied to three voters.
example : ¬ Anonymous (dictator (3 : Fin 5)) := not_anonymous_dictator (j := 0) (by decide)

end MathlibExtTest.GameTheory.SocialChoice.BinaryRuleTables
