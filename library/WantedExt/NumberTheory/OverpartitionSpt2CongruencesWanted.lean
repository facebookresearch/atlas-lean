/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
public import MathlibExt.NumberTheory.OverpartitionSpt2
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPhiDissection
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi
public import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
public import MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionRatioFourOne
public import MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionCube

/-!
# Congruences for `spt2‾(n)` (statements)

Statement-only targets from Robson da Silva, *Extending Congruences for the Number of Smallest Parts
in Overpartitions with Smallest Part Even*, INTEGERS 26 (2026), Article A62.
`spt2‾(n)` is the number of smallest parts in the overpartitions of `n` whose smallest part is even
and not overlined, counted over the repo's `Nat.Overpartition`. The q-series dissections are
stated with `f_k = (q^k;q^k)_∞ = qPochhammerInfRaw (q^k) (q^k)` for complex `‖q‖ < 1`, with
Ramanujan's `ψ(q) = f_2^2/f_1`, `ψ(-q) = f_1 f_4/f_2`, `φ(-q) = f_1^2/f_2` substituted.
The dissection `qPochhammer_three_dissection_ratio_four_one` is proved in
`MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionRatioFourOne`.
The dissection `qPochhammer_three_dissection_cube` is proved in
`MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionCube`.
-/

namespace MetaMathlibExt

@[expose] public section

/--
**Three congruences modulo 4 for $\overline{\mathrm{spt2}}$.** Let $\overline{\mathrm{spt2}}(n)$
be the number of smallest parts in the overpartitions of $n$ whose smallest part is even and not
overlined. For every natural number $n$, each of $\overline{\mathrm{spt2}}(36n + 30)$,
$\overline{\mathrm{spt2}}(48n + 34)$ and $\overline{\mathrm{spt2}}(72n + 42)$ is divisible by $4$.

Source: Robson da Silva, *Extending Congruences for the Number of Smallest Parts in
Overpartitions with Smallest Part Even*, INTEGERS 26 (2026), Article A62, Theorem 1.
-/
public theorem_wanted overpartitionSpt2_basic_congruences (n : ℕ) :
    overpartitionSpt2 (36 * n + 30) % 4 = 0 ∧
      overpartitionSpt2 (48 * n + 34) % 4 = 0 ∧
      overpartitionSpt2 (72 * n + 42) % 4 = 0

/--
**Congruences modulo 4 for $\overline{\mathrm{spt2}}$ along powers of 2.** Let
$\overline{\mathrm{spt2}}(N)$ be the number of smallest parts in the overpartitions of $N$ whose
smallest part is even and not overlined. For all natural numbers $j$ and $n$,
$\overline{\mathrm{spt2}}(N)$ is divisible by $4$ for each of the six values
$N = 2^{j+4} n + 7 \cdot 2^{j+1}$, $N = 2^{j+2} \cdot 9 n + 15 \cdot 2^{j+1}$,
$N = 2^{j+4} \cdot 3 n + 17 \cdot 2^{j+1}$, $N = 2^{j+3} \cdot 9 n + 21 \cdot 2^{j+1}$,
$N = 2^{j+4} \cdot 5 n + 17 \cdot 2^{j+1}$ and $N = 2^{j+4} \cdot 5 n + 33 \cdot 2^{j+1}$.

Source: Robson da Silva, *Extending Congruences for the Number of Smallest Parts in
Overpartitions with Smallest Part Even*, INTEGERS 26 (2026), Article A62, Theorem 2.
-/
public theorem_wanted overpartitionSpt2_dyadic_congruences (j n : ℕ) :
    overpartitionSpt2 (2 ^ (j + 4) * n + 7 * 2 ^ (j + 1)) % 4 = 0 ∧
      overpartitionSpt2 (2 ^ (j + 2) * 9 * n + 15 * 2 ^ (j + 1)) % 4 = 0 ∧
      overpartitionSpt2 (2 ^ (j + 4) * 3 * n + 17 * 2 ^ (j + 1)) % 4 = 0 ∧
      overpartitionSpt2 (2 ^ (j + 3) * 9 * n + 21 * 2 ^ (j + 1)) % 4 = 0 ∧
      overpartitionSpt2 (2 ^ (j + 4) * 5 * n + 17 * 2 ^ (j + 1)) % 4 = 0 ∧
      overpartitionSpt2 (2 ^ (j + 4) * 5 * n + 33 * 2 ^ (j + 1)) % 4 = 0

end

end MetaMathlibExt
