/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.UnionClosedOrderly

/-!
# Frankl's union-closed sets conjecture

Records Frankl's union-closed sets conjecture (optimization constant `6a`, $C_6 = 1/2$) as a
`theorem_wanted` target reusing `MetaMathlibExt.IsUnionClosed`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FranklUnionClosedConjectureWanted

/-- **Frankl's union-closed sets conjecture.** Let $U$ be a finite union-closed family of subsets
of $\{0, \dots, n - 1\}$ (`MetaMathlibExt.IsUnionClosed n U`) containing at least one nonempty
set. Then there exists an element $x \in \{0, \dots, n - 1\}$ that belongs to at least half of
the members of $U$, written in exact integer form as $|U| \le 2 |\{A \in U : x \in A\}|$.

The family $U = \{\emptyset, \{0\}\}$ on $n = 1$ achieves equality $1/2$, giving the upper
bound $C_6 \le 1/2$. As of 13 December 2026, *Optimization Constants in Mathematics* (entry 6a,
constant $C_6$, commit `e43a740f04d2439fee8818e1def909ad3f679ae9`) records the
breakthrough lower bounds $0.01$ (Gilmer, 2022), $(3 - \sqrt{5})/2 \approx 0.381966$ (Alweiss,
Huang and Sellke; Chase and Lovett; Pebody; Sawin, 2022), $0.38234$ (Cambie; Yu, 2022), Liu's
unconditional improvement $> 0.3823455$ and conditional $0.38271$ (2023), and 2026 unrefereed
preprints proving $0.382709$ and $0.382885$ (Costa and Sadhu, arXiv:2610.02295; Jiang,
arXiv:2609.08291) and $3556098190011/8890000000000 > 0.400011$ (Qian, 13 December 2026), while
Frankl's conjecture $C_6 = 1/2$ remains open; this `theorem_wanted` target neither proves nor
assumes it.

Source: P. Frankl, *Extremal set systems*, Handbook of Combinatorics **2** (1995), 1293–1329;
H. Bruhn and O. Schaudt, *The journey of the union-closed sets conjecture*, Graphs Combin.
**31**(6) (2015), 2043–2074; J. Gilmer, *A constant lower bound for the union-closed sets
conjecture*, arXiv:2211.09055 (2022); R. Alweiss, B. Huang and M. Sellke, *Improved lower bound
for the union-closed sets conjecture*, arXiv:2211.11731 (2022); J. Liu, *Improving the lower bound
for the union-closed sets conjecture via conditionally IID coupling*, arXiv:2306.08824 (2023);
Y. Jiang, *Entropy bounds and global couplings for union-closed families*, arXiv:2609.08291 (2026,
preprint); S. Costa and A. Sadhu, *Beyond Liu's 0.382709 threshold for the union-closed sets
conjecture*, arXiv:2610.02295 (2026, preprint); J. Qian, *A second posterior resampling bound for
union-closed families* (unrefereed, 13 December 2026),
https://github.com/Civitasmass/union-closed-two-fifths/tree/8b80292fe3978a38fb3e022b0badb44c69d27171;
D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026),
constant 6a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/6a.md. -/
public theorem_wanted franklUnionClosedConjecture (n : ℕ)
    (U : Finset (Finset (Fin n))) (hUC : MetaMathlibExt.IsUnionClosed n U)
    (hNonempty : ∃ A ∈ U, A.Nonempty) :
    ∃ x : Fin n, U.card ≤ 2 * (U.filter fun A => x ∈ A).card

end MathlibExt.Combinatorics.Enumerative.FranklUnionClosedConjectureWanted
