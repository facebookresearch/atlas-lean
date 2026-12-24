/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import Domains.Biology.Phylogenetics.PerfectPhylogenyMixtureCount

/-!
# Counting solutions of the perfect phylogeny mixture problem is #P-complete

Qi, Pradhan and El-Kebir prove that counting the solutions of the perfect phylogeny mixture (PPM)
problem is #P-complete even with two samples (their Theorem 11). This file states the result for
the number of solutions of two-sample instances whose frequencies are rationals `a / b`, encoded
as the instances of the two-state, two-sample perfect phylogeny mixture deconvolution problem.

## References

* Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic deconvolution
  of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019), article 19,
  <https://doi.org/10.1186/s13015-019-0155-6>.
-/

@[expose] public section

namespace WantedExt.Biology.PerfectPhylogenyMixtureCountWanted

open Domains.Biology.Phylogenetics.PerfectPhylogenyMixtureCount

-- The source proves this through parsimonious reductions (its Lemmas 12 and 13): from counting the
-- one-in-three satisfying assignments of a monotone formula to counting Subset Sum solutions, and
-- from counting Subset Sum solutions to counting the solutions of two-sample instances.
/-- **Counting PPM solutions with two samples is #P-complete.** Let $N$ send a bitstring
that decodes, under the canonical bitstring encoding, to two lists of pairs $(a, b)$ of natural
numbers of the same length $n$, with $0 < b$ and $a \le b$ for every pair, read as the frequencies
$a / b$ of $n$ mutations in two samples, to the number of solutions of the perfect phylogeny
mixture (PPM) problem for the $2 \times n$ frequency matrix $F$ of those frequencies, and every
other bitstring to $0$. A solution is a spanning arborescence of the ancestry graph $G_F$, the
directed graph on the mutations with an edge $(c, d)$ exactly when $c \ne d$ and the frequency of
$c$ is at least that of $d$ in both samples, that satisfies the sum condition: in both samples,
the frequency of every mutation is at least the sum of the frequencies of its children. Then $N$
is $\#\mathrm{P}$-complete: it lies in $\#\mathrm{P}$, and every function in $\#\mathrm{P}$ is
computed from $N$ by a polynomial-time oracle machine.

Source: Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic
deconvolution of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019),
article 19, Theorem 11, which counts the solutions of its Problem 2, identified there with these
spanning arborescences by its Theorem 2. -/
public theorem_wanted twoSampleSolutionCount_sharpPComplete :
    Cslib.Complexity.Classes.SharpPComplete twoSampleSolutionCount

end WantedExt.Biology.PerfectPhylogenyMixtureCountWanted
