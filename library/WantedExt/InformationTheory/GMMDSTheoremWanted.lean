/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.GMMDSZeroPatterns
public import CSLibExt.Coding.ReedSolomon

/-!
# The GM-MDS theorem
-/

public section

namespace Cslib.CodingTheory.GMMDS

/-- **GM-MDS theorem.** The repository page [GM-MDS theorem (Lovett;
Yildiz-Hassibi)](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/InformationTheory/error-correcting-codes/list-decoding-bounds/generic-reed-solomon-list-decoding-capacity/gm-mds-theorem.md)
states that if $(Z_1, \dots, Z_k)$ is a zero pattern for $k \times n$ matrices satisfying the
GM-MDS condition and $\mathbb{F}_q$ has size $q \ge n + k - 1$, then there exist distinct
$\alpha_1, \dots, \alpha_n \in \mathbb{F}_q$ and a generator matrix of the Reed-Solomon code
$\mathrm{RS}_k(\alpha_1, \dots, \alpha_n)$ attaining the pattern. Here $1 \le k \le n$, the
setting of the GM-MDS zero patterns, and a matrix attains the pattern when in each row $i$ its
entries in the columns of $Z_i$ are zero, additional zeros being permitted.

Source: as stated on the repository page [GM-MDS theorem (Lovett;
Yildiz-Hassibi)](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/InformationTheory/error-correcting-codes/list-decoding-bounds/generic-reed-solomon-list-decoding-capacity/gm-mds-theorem.md),
which credits [Shachar Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*
(arXiv:1803.02523)][lovett2018mds] (not read; unverified) and [Hikmet Yildiz, Babak Hassibi,
*Optimum linear codes with support-constrained generator matrices over small fields*
(arXiv:1803.03752)][yildiz2019optimum] (not read; unverified). -/
theorem_wanted exists_reedSolomon_generator_of_isAdmissible (F : Type*) [Field F] [Fintype F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hq : n + k - 1 ≤ Fintype.card F)
    (Z : Fin k → Finset (Fin n)) (hZ : IsAdmissible Z) :
    ∃ α : Fin n → F, Function.Injective α ∧ ∃ G : Matrix (Fin k) (Fin n) F,
      (∀ i, ∀ j ∈ Z i, G i j = 0) ∧ LinearCode.ofGenerator G = ReedSolomon.code α k

end Cslib.CodingTheory.GMMDS
