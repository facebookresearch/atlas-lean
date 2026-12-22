/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring.Random
public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring.Support
public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring.Nibble
public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring.Partition
public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring.Leftover
public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring.Main

/-!
# Colouring small edges outside the reservoir

This module collects the proofs of Lemmas 8.1–8.3 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku
and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023),
537–618 (arXiv:2101.04698), each from the results of Sections 4 and 7 it uses, taken as
hypotheses.

* `NibbleColouring.Random`: uniform random maps, McDiarmid's two-sided bound for weighted
  counts, and the union bound.
* `NibbleColouring.Support`: Corollary 4.3 for hypergraphs using only part of the vertex type.
* `NibbleColouring.Nibble`: Lemma 8.1 (`lemma_8_1`), from Corollary 4.3.
* `NibbleColouring.Partition`: random partitions with controlled degrees.
* `NibbleColouring.Leftover`: Lemma 8.3 (`lemma_8_3`), from Theorem 4.6′ and Lemma 7.11.
* `NibbleColouring.Main`: Lemma 8.2 (`lemma_8_2_of_lemma_8_1`, `lemma_8_2`), from Lemmas 8.1,
  7.6 and 7.7.
-/
