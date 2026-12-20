/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting

/-!
# NP-hardness of leakage-minimizing data splitting

Theorem 1 of Joeres, Blumenthal and Kalinina for the (k, R, C)-DataSAIL problem of
`Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting`: for all fixed $k \ge 2$,
$R \ge 1$ and $C \ge 1$, the problem is NP-hard (`dataSAILDec_npHard`).

An optimization problem is NP-hard here through its threshold decision version: given a dataset
with $R$ entity types and $C$ classes, rational similarities, rational split fractions and
tolerances, and a rational threshold $B$, is there a split into $k$ folds that satisfies the
size and stratification constraints and has leakage at most $B$? This decision problem is
`dataSAILDec k R C`. Instances are decoded from bitstrings with the repository's canonical
`MetaMathlibExt.BitstringEncoding`; undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

NP-hardness is `Cslib.Complexity.NPHard`: every decision problem in canonical NP has a
polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) to the problem.
Membership in NP is not claimed. The answer-preserving map from PARTITION, a language proved
NP-complete in the repository, is proved in the model module
(`Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting.dataSAILDec_fromPartition`,
for $k \ge 2$ and $R \ge 1$); its polynomial-time computability on bitstrings is not.

## References

* R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information leakage
  with DataSAIL*, Nature Communications 16 (2025), 3337,
  <https://doi.org/10.1038/s41467-025-58606-8>, PMCID PMC11978981: section
  "The (k, R, C)-DataSAIL problem", Eqs. (2)–(6) and Theorem 1, and Methods, section
  "Proof of Theorem 1".
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.LeakageMinimizingDataSplittingWanted

open Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting

/-- **NP-hardness of leakage-minimizing data splitting** (Joeres, Blumenthal and Kalinina,
Theorem 1). Let $k \ge 2$, $R \ge 1$ and $C \ge 1$ be natural numbers. The (k, R, C)-DataSAIL
problem takes finitely many data elements $x$ with entity types $t(x) \in \{0, \dots, R - 1\}$,
cardinalities $\kappa(x) \ge 1$ and sets of classes $\sigma(x) \subseteq \{0, \dots, C - 1\}$, a
similarity $\mathrm{sim}$, split fractions $s_0, \dots, s_{k-1} \in (0, 1)$ with
$\sum_i s_i = 1$ and tolerances $\epsilon \in [0, 1)$ and $\delta \in [0, 1]$, and asks to
minimize the leakage

$$L(\pi) = \sum_{x < x'} [\pi(x) \ne \pi(x')]\, \mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x')$$

over the splits $\pi$ of the elements into $k$ folds $\mathcal{D}_i^\pi = \pi^{-1}(i)$ that
satisfy, for every fold $i$, entity type $r$ and class $c$, the size constraints

$$\sum_{x \in \mathcal{D}_i^\pi,\ t(x) = r} \kappa(x) \ge (1 - \epsilon)\, s_i\, n_r$$

and the stratification constraints

$$\sum_{x \in \mathcal{D}_i^\pi,\ t(x) = r,\ c \in \sigma(x)} \kappa(x) \ge
(1 - \delta)\, s_i\, n_r^c,$$

where $n_r$ and $n_r^c$ are the total cardinalities of the elements of type $r$ and of the
elements of type $r$ in class $c$. Then the threshold decision version of this problem over the
canonical bitstring encoding of instances with rational data (`dataSAILDec k R C`: is there such
a split with $L(\pi) \le B$ for a given rational $B$?) is NP-hard (`Cslib.Complexity.NPHard`):
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, section
"The (k, R, C)-DataSAIL problem", Eqs. (2)–(6) and Theorem 1; the proof is in Methods, section
"Proof of Theorem 1". -/
public theorem_wanted dataSAILDec_npHard (k R C : ℕ) (hk : 2 ≤ k) (hR : 1 ≤ R) (hC : 1 ≤ C) :
    Cslib.Complexity.NPHard (dataSAILDec k R C)

end WantedExt.Biology.ComputationalBiology.LeakageMinimizingDataSplittingWanted
