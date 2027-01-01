/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth
public import CSLibExt.Logics.Propositional.CNF.SupercriticalTradeoffs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Supercritical trade-offs in resolution: targets

Target statements for the folder on resolution separations and supercritical trade-offs, for the
CNF formulas, satisfiability (`Cslib.Logic.LegacyPL.CNFSat`), resolution refutations
(`Cslib.Logic.LegacyPL.CNF.IsResolutionRefutation`) and their width
(`Cslib.Logic.LegacyPL.CNF.derivationWidth`), tree-like derivations
(`Cslib.Logic.LegacyPL.CNF.ResolutionTree`) with their width and size
(`Cslib.Logic.LegacyPL.CNF.ResolutionTree.proofWidth`,
`Cslib.Logic.LegacyPL.CNF.ResolutionTree.proofSize`) of the library, and the decision-tree
refutation `MathlibExt.Logic.SupercriticalTradeoffsWanted.decisionTreeRefutation`:

* `razborov_width_treelike_size_tradeoff`: Razborov's supercritical trade-off between the width
  and the size of tree-like resolution refutations.
-/

public section

namespace MathlibExt.Logic.SupercriticalTradeoffsWanted

open Cslib.Logic.LegacyPL
open Filter

/-- **Razborov: supercritical trade-off between width and tree-like size.** Let $\varepsilon > 0$
be a constant. There are real numbers $C > 0$ and $c > 0$ and a natural number $K_0$ such that for
every parameter $k = k(n) \ge 4$ there are unsatisfiable $k$-CNF formulas $\tau_n$ on $n$
variables with the following properties for all sufficiently large $n$:
* $\tau_n$ has a resolution refutation of width at most $C k$, that is, of width $O(k)$;
* every tree-like resolution refutation of $\tau_n$ of width at most $n^{1-\varepsilon}/k$ has
  size at least $\exp(n^{c k})$, that is, size $\exp(n^{\Omega(k)})$;
* when $k$ is a constant at least $K_0$, every such refutation has size greater than
  $2^{n+1}$, and so greater than the size of the decision-tree refutation of $\tau_n$
  (`decisionTreeRefutation`, which gives every unsatisfiable CNF on $n$ variables a tree-like
  refutation of size at most $2^{n+1} - 1$).

The readings are the following. A CNF formula is a list of clauses, each a list of literals over
variables numbered by the natural numbers, and the width of a clause is its number of distinct
literals. A $k$-CNF has clauses of width at most $k$ (`CNF.maxClauseWidth`), and "on $n$
variables" means that exactly $n$ distinct variables occur in it. Resolution refutations and
tree-like refutations use the resolution rule and the weakening rule; the width of a refutation
is the largest width of one of its lines, and the size of a tree-like refutation is its number of
nodes. The constants $C$, $c$ and $K_0$ depend only on $\varepsilon$; the threshold beyond which
$n$ counts as sufficiently large may depend on $\varepsilon$ and on the function $k$. Powers are
real powers and $\exp$ is the real exponential. The page's further remark that the width allowed
in the lower bound is far above the minimum width is not stated here.

Source: as stated on the repository page *Razborov: supercritical trade-off between width and
tree-like size*, which credits A. A. Razborov, *A new kind of tradeoffs in propositional proof
complexity*, Journal of the ACM 63 (2016). -/
theorem_wanted razborov_width_treelike_size_tradeoff (ε : ℝ) (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K₀ : ℕ,
      ∀ k : ℕ → ℕ, (∀ n, 4 ≤ k n) →
        ∃ τ : ℕ → CNF,
          (∀ n, ¬ CNFSat (τ n) ∧ (τ n).vars.card = n ∧ (τ n).maxClauseWidth ≤ k n) ∧
          ∀ᶠ n in atTop,
            (∃ π : List CNFClause, (τ n).IsResolutionRefutation π ∧
              (CNF.derivationWidth π : ℝ) ≤ C * k n) ∧
            ∀ t : (τ n).ResolutionTree [],
              (t.proofWidth : ℝ) ≤ (n : ℝ) ^ (1 - ε) / k n →
                Real.exp ((n : ℝ) ^ (c * k n)) ≤ t.proofSize ∧
                ((∀ m, k m = k 0) → K₀ ≤ k 0 →
                  2 ^ (n + 1) < t.proofSize ∧
                    ∀ h : ¬ CNFSat (τ n), (decisionTreeRefutation (τ n) h).1.proofSize <
                      t.proofSize)

end MathlibExt.Logic.SupercriticalTradeoffsWanted
