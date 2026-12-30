/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.AntimirovPartialDerivatives

/-!
# Partial derivatives are normalized Brzozowski derivatives

The finite-set normalization `RegularExpression.pset` takes the Brzozowski derivative of a
regular expression by a letter to the set of Antimirov partial derivatives by that letter.
-/

@[expose] public section

namespace RegularExpression

variable {α : Type*} [DecidableEq α]

/-- Finite-set normalization of regular expressions over an alphabet with decidable equality.
The empty expression gives the empty set. The empty-word expression, a letter, and a starred
expression each give their singleton. A sum gives the union of the normalizations of its
summands; a concatenation normalizes its left factor and appends the unchanged right factor
to each element.

Source: T. Nipkow and D. Traytel, *Unified decision procedures for regular expression equivalence*,
ITP 2014, LNCS 8558 (Section 4.2, p. 9 of the authors' copy, recursion for $\mathrm{pset}$). -/
def pset : RegularExpression α → Finset (RegularExpression α)
  | 0 => ∅
  | 1 => {1}
  | char b => {char b}
  | r + s => pset r ∪ pset s
  | r * s => (pset r).image (· * s)
  | star r => {star r}

/-- **Partial derivatives are normalized Brzozowski derivatives.** For a regular expression $r$
over an alphabet with decidable equality and a letter $a$ in that alphabet, applying the
finite-set normalization $\mathrm{pset}$ to the Brzozowski derivative $\partial_a r$ gives
exactly the Antimirov partial derivative set $\mathrm{pder}_a r$.

Source: T. Nipkow and D. Traytel, *Unified decision procedures for regular expression equivalence*,
ITP 2014, LNCS 8558 (Section 4.2, p. 9 of the authors' copy, identity relating $\mathrm{pset}$,
$\partial_a$ and $\mathrm{pder}$). -/
theorem pset_deriv (r : RegularExpression α) (a : α) : pset (r.deriv a) = r.pder a := by
  induction r with
  | zero | epsilon => rfl
  | char b =>
    rw [pder_char]
    change pset (if b = a then 1 else 0) = _
    split <;> rfl
  | plus r s hr hs =>
    change pset (r.deriv a) ∪ pset (s.deriv a) = r.pder a ∪ s.pder a
    rw [hr, hs]
  | comp r s hr hs =>
    rw [comp_def, pder_mul]
    change pset (if r.matchEpsilon then r.deriv a * s + s.deriv a else r.deriv a * s) = _
    split <;> simp only [pset, hr, hs]
  | star r hr =>
    change (pset (r.deriv a)).image (· * star r) = (r.pder a).image (· * star r)
    rw [hr]

end RegularExpression
