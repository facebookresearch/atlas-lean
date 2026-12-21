/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import Mathlib.Data.Sym.Sym2
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.GameTheory.FairDivision.PartialEFXAllocation

/-!
# Deciding whether an EFX orientation exists

This module states the two parts of NP-completeness for simple graphs with symmetric additive
valuations. For each fixed heavy weight the problem belongs to NP. For some fixed heavy weight
larger than one, SAT reduces to it in polynomial time. The weight is not part of the input.

The reduction in [G. Christodoulou, A. Fiat, E. Koutsoupias and A. Sgouritsa, *EFX Allocations
on Graphs* (§3, Theorem 2 and Figure 2, pp. 4–6)][christodoulou2025efxGraphs] starts from circuit
satisfiability and uses light and heavy edges. The authors do not prescribe a bit encoding or a
numerical heavy weight. We use a bit per edge for its type, take the fixed weight to be a natural
number, and state hardness using the library's CNF SAT language.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EFXOrientation

open MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
open scoped NNReal

open Classical in
/-- **EFX orientation with two edge weights.** For a fixed natural number $h$, decode the input
using `BitstringEncoding` for `ℕ × List (ℕ × ℕ × Bool)`: an agent count $n$ and a list of triples
$(a,b,t)$ with binary endpoints and a one-bit flag. Each list position is a good, an edge with
distinct endpoints $0 \le a,b < n$. No unordered pair may occur twice. Decoding failures and
invalid graphs are rejected.

Both endpoints value an edge at $h$ if its flag is true and at $1$ otherwise. Each agent's value
$v_i$ for a bundle is the sum of the weights of its incident edges in the bundle. Accept exactly
when all edges can be partitioned into bundles $X_i$ so that each edge goes to an endpoint and
$v_i(X_i) \ge v_i(X_j \setminus \{g\})$ for all agents $i,j$ and every $g \in X_j$. An empty edge
list is accepted even if $n=0$.

The endpoint map and valuation profile follow `exists_graphical_not_efx_orientation` in
`MathlibExt.GameTheory.FairDivision.EFXGraphicalValuations`. The input fixes both: the map must
recover the listed endpoints, and the profile must give the specified sums on all bundles.

Source: [G. Christodoulou, A. Fiat, E. Koutsoupias and A. Sgouritsa, *EFX Allocations on Graphs*
(§2 and §3, Definition 1 and proof of Theorem 2, pp. 3–6)][christodoulou2025efxGraphs]. -/
noncomputable def efxOrientationDec (heavy : ℕ) : Cslib.Complexity.DecisionProblem := fun x =>
  match BitstringEncoding.bitDecode (α := ℕ × List (ℕ × ℕ × Bool)) x with
  | none => false
  | some (n, es) =>
    let w (e : Fin es.length) : ℝ≥0 := if (es.get e).2.2 then heavy else 1
    decide (∃ (ends : Fin es.length → Sym2 (Fin n)) (v : ValuationProfile (Fin n) (Fin es.length)),
      (∀ e, (ends e).map Fin.val = s((es.get e).1, (es.get e).2.1)) ∧
      (∀ e, ¬ (ends e).IsDiag) ∧ Function.Injective ends ∧
      (∀ i S, v.val i S = ∑ e ∈ S.filter (fun e => i ∈ ends e), w e) ∧
      ∃ X : PartialAllocation (Fin n) (Fin es.length), IsComplete X ∧
        (∀ i, ∀ e ∈ X.val i, i ∈ ends e) ∧ (partialEFXPredicate v X).val)

/-- **EFX orientation belongs to NP.** Fix a natural number $h$. For simple graphs with symmetric
additive edge weights in $\{1,h\}$, the existence of an EFX orientation has polynomially bounded
certificates verifiable in polynomial time. The source states NP-completeness without specifying
a verifier for the bit encoding used here.

Source: [G. Christodoulou, A. Fiat, E. Koutsoupias and A. Sgouritsa, *EFX Allocations on Graphs*
(§3, Theorem 2, pp. 4–6)][christodoulou2025efxGraphs]. -/
theorem_wanted efxOrientation_mem_NP (heavy : ℕ) :
    efxOrientationDec heavy ∈ Cslib.Complexity.NP

/-- **SAT reduces to EFX orientation even with symmetric weights.** For some natural number
$h > 1$ fixed independently of the input, SAT reduces in polynomial time to deciding whether a
simple graph with symmetric additive edge weights in $\{1,h\}$ admits an EFX orientation. This
many-one reduction preserves the answer on every bit string, including malformed inputs. The
source reduces from circuit satisfiability; here SAT uses formulas in conjunctive normal form.

Source: [G. Christodoulou, A. Fiat, E. Koutsoupias and A. Sgouritsa, *EFX Allocations on Graphs*
(§3, Theorem 2 and its proof, pp. 4–6)][christodoulou2025efxGraphs]. -/
theorem_wanted exists_heavy_satDec_polyManyOneRed_efxOrientation :
    ∃ heavy : ℕ, 1 < heavy ∧
      Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (efxOrientationDec heavy)

end MetaMathlibExt.Complexity.NPComplete.EFXOrientation
