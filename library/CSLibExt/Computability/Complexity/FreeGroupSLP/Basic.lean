/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Straight-line programs over free groups
-/
module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Straight-line programs over free groups

A straight-line program over the free group on `ℕ` is a list of rules. Each rule is a finite
product of factors, and each factor is a generator of the free group or the value of an earlier
rule, raised to the power `1` or `-1`. Earlier rules are addressed relative to the rule that uses
them: the factor `(d, true, s)` of rule `i` is the value of rule `i - d`. The value of a program
is the value of its last rule.

Such programs describe group elements whose reduced words can be exponentially longer than the
program. The compressed word problem asks whether a program evaluates to the identity.
-/

@[expose] public section

namespace Cslib.Complexity.FreeGroupSLP

/-- **Factors of a rule.** A factor `(x, r, s)` stands for the value of the rule `x` places
earlier when `r` is true, and for the generator `x` of the free group on `ℕ` when `r` is false;
it is inverted when `s` is false. -/
abbrev Factor := ℕ × Bool × Bool

/-- **Straight-line programs.** A straight-line program is a list of rules, each a list of
factors. -/
abbrev Program := List (List Factor)

/-- **The entry `x` places from the end** of the list `l`: the last entry for `x = 1`, and `d` when
`l` has no such entry. -/
def back {α : Type*} (l : List α) (x : ℕ) (d : α) : α :=
  if x ≤ l.length then l.getD (l.length - x) d else d

/-- **The value of a factor.** Given the values `vs` of the rules before the current one, oldest
first, the factor `(x, true, s)` takes the value of the rule `x` places back, and the identity when
there is no such rule; the factor `(x, false, s)` is the generator `x`. The value is inverted when
`s` is false. -/
def factorValue (vs : List (FreeGroup ℕ)) (f : Factor) : FreeGroup ℕ :=
  let g := if f.2.1 then back vs f.1 1 else FreeGroup.of f.1
  if f.2.2 then g else g⁻¹

/-- **The value of a rule**: the product, in order, of the values of its factors. -/
def ruleValue (vs : List (FreeGroup ℕ)) (r : List Factor) : FreeGroup ℕ :=
  (r.map (factorValue vs)).prod

/-- **The values of the rules of a program**, oldest first. -/
def values (p : Program) : List (FreeGroup ℕ) :=
  p.foldl (fun vs r => vs ++ [ruleValue vs r]) []

/-- **The value of a program**: the value of its last rule, and the identity for the empty
program. -/
def value (p : Program) : FreeGroup ℕ :=
  (values p).getLastD 1

theorem values_append (p q : Program) :
    values (p ++ q) = q.foldl (fun vs r => vs ++ [ruleValue vs r]) (values p) := by
  simp [values, List.foldl_append]

theorem values_snoc (p : Program) (r : List Factor) :
    values (p ++ [r]) = values p ++ [ruleValue (values p) r] := by
  simp [values_append]

theorem value_snoc (p : Program) (r : List Factor) :
    value (p ++ [r]) = ruleValue (values p) r := by
  simp [value, values_snoc]

end Cslib.Complexity.FreeGroupSLP
