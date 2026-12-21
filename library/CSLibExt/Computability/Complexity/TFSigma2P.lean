/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.SearchProblems

/-!
# Polynomially balanced total search at the second level of the polynomial hierarchy

Definition of `TFSigma2P` on bitstring search relations.
-/

public section

namespace Cslib.SearchProblemsWanted

open Cslib.Complexity MetaMathlibExt.BitstringEncoding

/-- **The total search class TFΣ₂P.** A bitstring relation $R$ belongs to
$\mathrm{TF}\Sigma_2\mathrm{P}$ under the polynomial balance convention if:

* Each input $x$ has at least one answer $y$ with $R(x,y)$.
* There is one polynomial $p$ with natural coefficients such that every answer $y$ to every
  input $x$ satisfies $|y|\le p(|x|)$, including when $x$ is empty.
* The language of canonically encoded pairs $(x,y)$ satisfying $R(x,y)$ belongs to
  $\mathrm{coNP}$. Malformed encodings are rejected.

Source: [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2,
Definition 1, p. 7)][korten2021hardest] for the related short-witness formulation. The
convention here bounds every answer, not just one per input. -/
def TFSigma2P : Set SearchRel :=
  {R | (∀ x, ∃ y, R x y = true) ∧
    (∃ p : Polynomial ℕ, ∀ x y : List Bool, R x y = true → y.length ≤ p.eval x.length) ∧
    (fun s => match bitDecode (α := List Bool × List Bool) s with
      | some (x, y) => R x y
      | none => false) ∈ coNP}

theorem mem_tfSigma2P_iff (R : SearchRel) :
    R ∈ TFSigma2P ↔ (∀ x, ∃ y, R x y = true) ∧
      (∃ p : Polynomial ℕ, ∀ x y : List Bool, R x y = true → y.length ≤ p.eval x.length) ∧
      (fun s => match bitDecode (α := List Bool × List Bool) s with
        | some (x, y) => R x y
        | none => false) ∈ coNP :=
  Iff.rfl

end Cslib.SearchProblemsWanted
