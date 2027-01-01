/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth
public import CSLibExt.Logics.Propositional.CNF.SupercriticalTradeoffs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# A gap reduction from 3-SAT to the length of resolution refutations

The claim of the repository page on the Atserias–Müller reduction, for the CNF formulas,
satisfiability (`Cslib.Logic.LegacyPL.CNFSat`) and resolution refutations
(`Cslib.Logic.LegacyPL.CNF.IsResolutionRefutation`) of the library, the 3-CNF test
`Cslib.Complexity.Karp.is3`, polynomial-time computability
`MetaMathlibExt.ComplexityTheory.IsPolyTime` and the formula size
`MathlibExt.Logic.SupercriticalTradeoffsWanted.formulaSize`:

* `exists_polyTime_resolution_gap_reduction`: some polynomial-time map sends satisfiable 3-CNF
  formulas to formulas with resolution refutations of length polynomial in their size, and
  unsatisfiable ones to formulas all of whose refutations are exponentially long in a root of
  their size; the exponents can be taken arbitrarily close to `1` and `2`.
-/

public section

namespace MathlibExt.Logic.AtseriasMullerReductionWanted

open Cslib.Logic.LegacyPL
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MathlibExt.Logic.SupercriticalTradeoffsWanted (formulaSize)

/-- **A polynomial-time gap reduction from 3-SAT to resolution refutation length.** The
repository page states that there are constants $c, d > 0$ and a polynomial-time map $G$ from
$3$-CNF formulas to CNF formulas such that, for a $3$-CNF formula $F$, writing $r$ for the size
of $G(F)$ and $s$ for the length of a shortest resolution refutation of $G(F)$, with
$s = \infty$ when $G(F)$ is satisfiable, if $F$ is satisfiable then $s < r^{c}$ (in particular
$G(F)$ is unsatisfiable), and if $F$ is unsatisfiable then $s > 2^{r^{1/d}}$; and that the
constants can be chosen as $c = 1 + \epsilon$ and $d = 2 + \epsilon$ for every $\epsilon > 0$,
with a different map.

The following readings are introduced here. A CNF formula is a list of clauses, each a list of
literals over variables numbered by the natural numbers; a clause has at most three literals
when its list has at most three entries, and the size of a clause is its number of distinct
literals. A map is polynomial-time when it is computable in polynomial time on the canonical
binary encodings of formulas; it is a map on all CNF formulas, and the properties are required
of its values on $3$-CNF formulas. A resolution refutation is a list of clauses, each a clause
of the formula, the resolvent of two earlier lines on a variable or a weakening of an earlier
line, whose last clause is empty. The bound $s < X$ is read as the existence of a refutation of
length less than $X$, and the bound $s > X$ as every refutation having length greater than $X$,
which holds when $G(F)$ is satisfiable; the unsatisfiability of $G(F)$ in the first case is
stated as a conclusion of its own. The constants are real numbers and the powers are real
powers.

The readings of a $3$-CNF formula as one whose clauses have at most three literals, of the size
of a formula as the sum of the sizes of its clauses, and of the length of a refutation as its
number of lines follow
[A. Atserias and M. Müller, arXiv:1904.02991 (Section 2, pp. 5–6)][atserias2019automating]
(not read; unverified).

The condition that the size of $G(F)$ is at least the size of $F$ is introduced here.

Source: as stated on the repository page
[The Atserias–Müller reduction from SAT to resolution proof size](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Logic/proof-theory/proof-complexity/automatability-of-proof-systems/am-reduction-formula.md),
which credits A. Atserias and M. Müller, *Automating resolution is NP-hard*, FOCS (2019) and
Journal of the ACM 67 (2020), with locators from its [preprint version, arXiv:1904.02991 (2019)
(Theorem 2, Lemmas 4, 10 and 11, Sections 6 and 7)][atserias2019automating]
(not read; unverified). -/
theorem_wanted exists_polyTime_resolution_gap_reduction :
    (∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∃ G : CNF → CNF, IsPolyTime G ∧
      ∀ F : CNF, Cslib.Complexity.Karp.is3 F = true →
        formulaSize F ≤ formulaSize (G F) ∧
        (CNFSat F → ¬ CNFSat (G F) ∧ ∃ π : List CNFClause, (G F).IsResolutionRefutation π ∧
          (π.length : ℝ) < (formulaSize (G F) : ℝ) ^ c) ∧
        (¬ CNFSat F → ∀ π : List CNFClause, (G F).IsResolutionRefutation π →
          (2 : ℝ) ^ ((formulaSize (G F) : ℝ) ^ (1 / d)) < π.length)) ∧
    -- The constants `c = 1 + ε` and `d = 2 + ε`, each with its own map: this sharpens the first
    -- conclusion, which the page states first.
    ∀ ε : ℝ, 0 < ε → ∃ G : CNF → CNF, IsPolyTime G ∧
      ∀ F : CNF, Cslib.Complexity.Karp.is3 F = true →
        formulaSize F ≤ formulaSize (G F) ∧
        (CNFSat F → ¬ CNFSat (G F) ∧ ∃ π : List CNFClause, (G F).IsResolutionRefutation π ∧
          (π.length : ℝ) < (formulaSize (G F) : ℝ) ^ (1 + ε)) ∧
        (¬ CNFSat F → ∀ π : List CNFClause, (G F).IsResolutionRefutation π →
          (2 : ℝ) ^ ((formulaSize (G F) : ℝ) ^ (1 / (2 + ε))) < π.length)

end MathlibExt.Logic.AtseriasMullerReductionWanted
