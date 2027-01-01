/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# A totally ramified quadratic lift in Dittmann's construction

Over a complete field of characteristic zero with a normalized discrete valuation and uniformizer
`p`, adjoining a square root of `p (1 + 4b)`, for `b` in the valuation ring whose residue `a`
makes `X² - X - a` irreducible over the residue field, gives a totally ramified extension of
degree two, whose residue field is the residue field of the base.

## References

* [P. Dittmann, *Two examples concerning existential undecidability in
  fields*][dittmann2022twoexamples]
-/

public section

open Polynomial

namespace WantedExt.Logic.TotallyRamifiedQuadraticLiftWanted

/-- **A quadratic lift that preserves the residue field.** Let $p$ be a prime and $F$ a field of
characteristic zero with an additive valuation $v$ (`v`, with values in `WithTop ℚ`, so that
$v(0) = +\infty$ is `⊤`, $v(xy) = v(x) + v(y)$ and $v(x + y) \ge \min(v(x), v(y))$) taking the
nonzero elements of $F$ onto $\mathbb Z$, with $v(p) = 1$. Assume that $F$ is complete for
$d(x, y) = 2^{-v(x - y)}$: every sequence $(s_m)$ with $v(s_m - s_{m'}) \to +\infty$ as
$m, m' \to \infty$ has a limit $L \in F$ with $v(s_m - L) \to +\infty$. Let
$\mathcal O_F = \{x \in F : v(x) \ge 0\}$ be its valuation ring and $K$ its residue field, and
let $b \in \mathcal O_F$ have a residue $a \in K$ for which $X^2 - X - a$ is irreducible in
$K[X]$. In the algebraic closure of $F$, let $\beta$ satisfy $\beta^2 = p(1 + 4b)$ and put
$E = F(\beta)$. Then $[E : F] = 2$; $v$ has a unique extension $w$ to $E$, with values in
`WithTop ℚ`; the values of $w$ on the nonzero elements of $E$ form $\tfrac12\mathbb Z$; and the
residue map induced by $F \subseteq E$ is onto the residue field of $w$: every $y \in E$ with
$w(y) \ge 0$ is congruent modulo the maximal ideal $\{z \in E : w(z) > 0\}$ to an element of
$\mathcal O_F$.

Source: [P. Dittmann, *Two examples concerning existential undecidability in fields* (§5, proof
of Theorem 5.1, p. 8)][dittmann2022twoexamples], where it is the total ramification of the
extension in that proof; published in J. Symb. Log. 90(2) (2025), 552–563 (not read;
unverified). -/
theorem_wanted totallyRamified_adjoin_sqrt {F : Type*} [Field F] [CharZero F] (p : ℕ)
    (hp : p.Prime) (v : AddValuation F (WithTop ℚ))
    (hv : ∀ x : F, x ≠ 0 → ∃ k : ℤ, v x = ((k : ℚ) : WithTop ℚ))
    (hv_onto : ∀ k : ℤ, ∃ x : F, v x = ((k : ℚ) : WithTop ℚ))
    (hvp : v (p : F) = 1)
    (hcomplete : ∀ s : ℕ → F,
      (∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, ∀ m' ≥ N, ((k : ℚ) : WithTop ℚ) ≤ v (s m - s m')) →
        ∃ L : F, ∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, ((k : ℚ) : WithTop ℚ) ≤ v (s m - L))
    (b : (AddValuation.toValuation v).valuationSubring)
    (hirr : Irreducible (X ^ 2 - X - C (IsLocalRing.residue _ b) :
      (IsLocalRing.ResidueField (AddValuation.toValuation v).valuationSubring)[X]))
    (β : AlgebraicClosure F)
    (hβ : β ^ 2 = algebraMap F (AlgebraicClosure F) (p * (1 + 4 * (b : F)))) :
    let E := IntermediateField.adjoin F {β}
    let IsExtension : AddValuation E (WithTop ℚ) → Prop :=
      fun w ↦ ∀ x : F, w (algebraMap F E x) = v x
    Module.finrank F E = 2 ∧ (∃! w, IsExtension w) ∧
      ∀ w, IsExtension w →
        {q | ∃ y : E, y ≠ 0 ∧ w y = q} = Set.range (fun k : ℤ ↦ (((k : ℚ) / 2 : ℚ) : WithTop ℚ)) ∧
          ∀ y : E, 0 ≤ w y → ∃ x : F, 0 ≤ v x ∧ 0 < w (y - algebraMap F E x)

end WantedExt.Logic.TotallyRamifiedQuadraticLiftWanted
