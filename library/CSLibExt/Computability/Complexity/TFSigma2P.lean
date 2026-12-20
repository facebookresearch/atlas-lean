/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.SearchProblems

/-!
# Total search at the second level of the polynomial hierarchy

Definition of `TFSigma2P` on bitstring search relations.
-/

public section

namespace Cslib.SearchProblemsWanted

open Cslib.Complexity

/-- **The total search class TFΣ₂P.** A relation $R$ on pairs of bitstrings belongs to
$\mathrm{TF}\Sigma_2\mathrm{P}$ if there are a polynomial $p$ with natural coefficients and a
polynomial-time Boolean test $V$ on triples of bitstrings satisfying both conditions:

* For each $x$, some $y$ of length at most $p(|x|)$ satisfies $R(x,y)$.
* For all $x,y$, without a length restriction on $y$, $R(x,y)$ holds exactly when $V(x,y,z)$
  accepts every string $z$ of length exactly $p(|x|)$. At length zero this tests the empty string.

Time is measured on the canonical encoding of the triple $(x,(y,z))$.

Source: [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2,
Definition 1, p. 7)][korten2021hardest]. -/
def TFSigma2P : Set SearchRel :=
  {R | ∃ p : Polynomial ℕ, ∃ V : List Bool × List Bool × List Bool → Bool,
    IsPolyTime V ∧ (∀ x : List Bool, ∃ y : List Bool, y.length ≤ p.eval x.length ∧ R x y = true) ∧
      ∀ x y, R x y = true ↔ ∀ z : List Bool, z.length = p.eval x.length → V (x, y, z) = true}

theorem mem_tfSigma2P_iff (R : SearchRel) :
    R ∈ TFSigma2P ↔ ∃ p : Polynomial ℕ, ∃ V : List Bool × List Bool × List Bool → Bool,
      IsPolyTime V ∧ (∀ x : List Bool, ∃ y : List Bool, y.length ≤ p.eval x.length ∧ R x y = true) ∧
        ∀ x y, R x y = true ↔ ∀ z : List Bool, z.length = p.eval x.length → V (x, y, z) = true :=
  Iff.rfl

end Cslib.SearchProblemsWanted
