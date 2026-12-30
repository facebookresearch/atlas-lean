/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace WantedExt.Biology.SufficientGeneTreesForAstralWanted

open scoped BigOperators

open Classical in
/-- **Sufficient number of gene trees for exact ASTRAL.** Consider a binary species tree on
$n\ge 4$ labeled leaves. Suppress the root, adding its two branch lengths, and let $f>0$
be the shortest resulting branch length in coalescent units. An arbitrary reference leaf
orients the edge splits without changing the unrooted topology.

Draw $m$ gene trees independently and observe them without error. Their common law is a
probability distribution on unrooted binary trees on the same leaves. It suffices that it
have the multispecies-coalescent quartet probabilities: if the internal edge of an induced
species quartet has length $d$, its resolution has probability $1-\frac{2}{3}e^{-d}$ and
each alternative has probability $\frac{1}{3}e^{-d}$. No independence between quartets of
one tree is required.

Exact ASTRAL maximizes the total number of quartet agreements with the gene trees. For
$f<\log(\sqrt{2})$ and $\epsilon>0$, every rule for choosing a maximizer returns the true
unrooted topology with probability at least $1-\epsilon$ whenever
$m>\frac{9}{2}\log\!\left(\frac{4\binom{n}{4}}{\epsilon}\right)/(1-e^{-f})^2$.

Shubhanshu Shekhar, Sebastien Roch and Siavash Mirarab, “Species Tree Estimation Using
ASTRAL: How Many Genes Are Enough?”, IEEE/ACM Transactions on Computational Biology and
Bioinformatics 15 (2018), 1738–1747, doi:10.1109/TCBB.2017.2757930; arXiv:1704.06831. -/
theorem_wanted astralStar_recovery_of_geneTreeCount
    (n m : ℕ) (_hn : 4 ≤ n) (r : Fin n) (f ε : ℝ)
    (_hf : 0 < f) (_hshort : f < Real.log (Real.sqrt 2)) (_hε : 0 < ε)
    (_hm : (9 / 2 : ℝ) * Real.log ((4 * (Nat.choose n 4 : ℝ)) / ε) /
      (1 - Real.exp (-f)) ^ 2 < (m : ℝ)) :
    -- Record each edge by its side away from r. A full binary tree has the
    -- maximum possible number of nonempty, pairwise nested or disjoint sides.
    let Tree := {C : Finset (Finset (Fin n)) //
      C.card = 2 * n - 3 ∧
      (∀ A ∈ C, A.Nonempty ∧ r ∉ A) ∧
      ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B}
    let Four := {q : Fin 4 → Fin n // StrictMono q}
    -- Resolution j pairs the first taxon with taxon j + 1. Either side of
    -- the split can contain this pair.
    let resolves (A : Finset (Fin n)) (q : Four) (j : Fin 3) : Prop :=
      ∀ k : Fin 3, (q.val 0 ∈ A ↔ q.val k.succ ∈ A) ↔ k = j
    let displays (T : Tree) (q : Four) (j : Fin 3) : Prop :=
      ∃ A ∈ T.val, resolves A q j
    let score (g : Fin m → Tree) (T : Tree) : ℕ :=
      ∑ q : Four, ∑ i : Fin m,
        if ∃ j : Fin 3, displays T q j ∧ displays (g i) q j then 1 else 0
    ∀ (S : Tree) (ℓ : Finset (Fin n) → ℝ)
      (_hmin : (∀ A ∈ S.val, f ≤ ℓ A) ∧ ∃ A ∈ S.val, ℓ A = f)
      (p : Tree → ℝ) (_hnonneg : ∀ T, 0 ≤ p T) (_hnorm : (∑ T : Tree, p T) = 1)
      (_hMSC : ∀ (q : Four) (j : Fin 3), displays S q j →
        let d := ∑ A ∈ S.val, if resolves A q j then ℓ A else 0
        ∀ k : Fin 3,
          (∑ T : Tree, if displays T q k then p T else 0) =
            (if k = j then 1 - (2 / 3 : ℝ) * Real.exp (-d)
             else (1 / 3 : ℝ) * Real.exp (-d)))
      (astral : (Fin m → Tree) → Tree)
      (_hmax : ∀ (g : Fin m → Tree) (T : Tree), score g T ≤ score g (astral g)),
      1 - ε ≤ ∑ g ∈ (Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset Tree)) :
          Finset (Fin m → Tree)),
        if astral g = S then ∏ i : Fin m, p (g i) else 0

end WantedExt.Biology.SufficientGeneTreesForAstralWanted
