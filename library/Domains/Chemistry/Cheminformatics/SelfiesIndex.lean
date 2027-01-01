/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Branch and ring index encoding in SELFIES

An active branch or ring symbol of a SELFIES string reads its argument from the symbols that
follow it: each is mapped to a hexadecimal digit by a fixed table, missing symbols count as the
digit zero, and the digits are read as one number. Whether a branch or ring symbol is active
depends only on the derivation state at which it is met.
-/

public section

namespace Domains.Chemistry.Cheminformatics.SelfiesIndex

/-- **The SELFIES index table.** The hexadecimal digit $c(s)$ of a SELFIES symbol $s$:
$c([\mathrm{C}]) = 0$, $c([\mathrm{Ring1}]) = 1$, $c([\mathrm{Ring2}]) = 2$,
$c([\mathrm{Branch1}]) = 3$, $c([=\mathrm{Branch1}]) = 4$, $c([\#\mathrm{Branch1}]) = 5$,
$c([\mathrm{Branch2}]) = 6$, $c([=\mathrm{Branch2}]) = 7$, $c([\#\mathrm{Branch2}]) = 8$,
$c([\mathrm{O}]) = 9$, $c([\mathrm{N}]) = 10$, $c([=\mathrm{N}]) = 11$, $c([=\mathrm{C}]) = 12$,
$c([\#\mathrm{C}]) = 13$, $c([\mathrm{S}]) = 14$ and $c([\mathrm{P}]) = 15$, every other symbol
taking $c(s) = 0$. Symbols are written as strings, such as `"[Ring1]"`.

Sources:
- [A. Lo, R. Pollice, A. Nigam, A. D. White, M. Krenn and A. Aspuru-Guzik, *Recent advances in the
  Self-Referencing Embedded Strings (SELFIES) library* (Section 3.4, Table 3 and its
  footnote)][lo2023recent] (not read; unverified)
- the pinned release `selfies` 2.1.1 (PyPI source distribution `selfies-2.1.1.tar.gz`),
  `selfies/grammar_rules.py`, `get_index_from_selfies` with the index alphabet (not read;
  unverified) -/
def indexDigit (s : String) : ℕ :=
  match s with
  | "[C]" => 0
  | "[Ring1]" => 1
  | "[Ring2]" => 2
  | "[Branch1]" => 3
  | "[=Branch1]" => 4
  | "[#Branch1]" => 5
  | "[Branch2]" => 6
  | "[=Branch2]" => 7
  | "[#Branch2]" => 8
  | "[O]" => 9
  | "[N]" => 10
  | "[=N]" => 11
  | "[=C]" => 12
  | "[#C]" => 13
  | "[S]" => 14
  | "[P]" => 15
  | _ => 0

/-- **Popping $\ell$ index digits with zero padding.** The next $\ell$ symbols $s_1, \dots, s_\ell$
of a queue $q$ are popped in order of retrieval, giving the digits $c_k = c(s_k)$
(`indexDigit`); a missing symbol, past the end of $q$, gives the digit $0$. The result is the
list $(c_1, \dots, c_\ell)$ together with the rest of the queue.

Source: introduced here, for every $\ell \in \mathbb{N}$, of [A. Lo, R. Pollice, A. Nigam,
A. D. White, M. Krenn and A. Aspuru-Guzik, *Recent advances in the Self-Referencing Embedded
Strings (SELFIES) library* (Section 3.4, the sentences on popping $\ell$ symbols with missing
indices set to $0$)][lo2023recent], which is defined there for $\ell \in \{1, 2, 3\}$
(not read; unverified). -/
def popDigits (ℓ : ℕ) (q : List String) : List ℕ × List String :=
  (List.ofFn fun k : Fin ℓ ↦ (q[k.val]?.map indexDigit).getD 0, q.drop ℓ)

/-- **The branch and ring index.** For a symbol carrying $\ell$ that is active, with the popped
digits $c_1, \dots, c_\ell$ of the queue $q$ (`popDigits`), the index is

$$
N = 1 + \sum_{k=1}^{\ell} 16^{\,\ell-k} c_k .
$$

Sources:
- introduced here, for every $\ell \in \mathbb{N}$, of [A. Lo, R. Pollice, A. Nigam, A. D. White,
  M. Krenn and A. Aspuru-Guzik, *Recent advances in the Self-Referencing Embedded Strings
  (SELFIES) library* (Section 3.4, Eq. (19))][lo2023recent], which is defined there for
  $\ell \in \{1, 2, 3\}$ (not read; unverified)
- the pinned release `selfies` 2.1.1 (PyPI source distribution `selfies-2.1.1.tar.gz`),
  `selfies/grammar_rules.py`, `get_index_from_selfies` (not read; unverified) -/
def index (ℓ : ℕ) (q : List String) : ℕ :=
  1 + ∑ k : Fin ℓ, 16 ^ (ℓ - 1 - k.val) * (popDigits ℓ q).1.getD k.val 0

/-- **Active branch symbols.** Derivation states are written as in the SELFIES chain grammar:
`none` for the start state $\mathbf{S}$ and `some j` for $\mathbf{X}_{j+1}$. Activity is decided
by the derivation state before any argument is read: a branch symbol met at $\mathbf{S}$ or at
$\mathbf{X}_1$ is skipped without consuming arguments, so a branch symbol is active exactly at
$\mathbf{X}_i$ with $i \ge 2$.

Source: introduced here, for states $\mathbf{X}_i$ of every $i \ge 1$, of [A. Lo, R. Pollice,
A. Nigam, A. D. White, M. Krenn and A. Aspuru-Guzik, *Recent advances in the Self-Referencing
Embedded Strings (SELFIES) library* (Section 3.4, Eq. (18))][lo2023recent], which is defined
there for the states of a fixed derivation (not read; unverified). -/
def IsActiveBranch (n : Option ℕ) : Prop :=
  ∃ j, n = some j ∧ 1 ≤ j

/-- **Active ring symbols.** With derivation states written as for `IsActiveBranch` (`none` for
$\mathbf{S}$, `some j` for $\mathbf{X}_{j+1}$), a ring symbol met at $\mathbf{S}$ is skipped
without consuming arguments, so a ring symbol is active exactly at the states $\mathbf{X}_i$.

Source: introduced here, for states $\mathbf{X}_i$ of every $i \ge 1$, of [A. Lo, R. Pollice,
A. Nigam, A. D. White, M. Krenn and A. Aspuru-Guzik, *Recent advances in the Self-Referencing
Embedded Strings (SELFIES) library* (Section 3.5, Eq. (22) and the sentence that a ring symbol
at $S$ is skipped)][lo2023recent], which is defined there for the states of a fixed derivation
(not read; unverified). -/
def IsActiveRing (n : Option ℕ) : Prop :=
  n ≠ none

end Domains.Chemistry.Cheminformatics.SelfiesIndex
