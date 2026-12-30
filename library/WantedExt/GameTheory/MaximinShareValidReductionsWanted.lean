/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Monotone.Basic
public import MathlibExt.GameTheory.FairDivision.AlphaMaximinShare
public import MathlibExt.GameTheory.FairDivision.Indivisible

/-!
# Valid reductions preserving maximin shares (wanted)

In an ordered instance of indivisible goods with a common order of the goods and every agent's
maximin share normalized to $1$, the three single-agent reduction steps of Garg and Taki, giving
one agent $\{g_1\}$, $\{g_n, g_{n+1}\}$ or $\{g_{2n-1}, g_{2n}, g_{2n+1}\}$, preserve the maximin
shares of the remaining agents, so assigning any such bundle valued at least $\alpha$ is a valid
reduction for $\alpha$-MMS, stated as wanted.
-/

@[expose] public section

namespace WantedExt.GameTheory.MaximinShareValidReductionsWanted

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- **Valid reductions preserving maximin shares.** Let $N$ be a finite set of $n$ agents and let
the goods be $g_1, \dots, g_m$. Let each agent $k$ value each good $g$ at $v_k(g) \ge 0$ and each
bundle $B$ of goods at $v_k(B) = \sum_{g \in B} v_k(g)$, with
$v_k(g_1) \ge v_k(g_2) \ge \dots \ge v_k(g_m)$ for every agent $k$ (an ordered instance with a
common order), and suppose the instance is normalized so that every agent's maximin share equals
$1$. Let $X$ be an allocation giving agent $i$ exactly the bundle $S$, where $S$ is one of
$\{g_1\}$ with $m \ge 1$, $\{g_n, g_{n+1}\}$ with $m \ge n + 1$, or
$\{g_{2n-1}, g_{2n}, g_{2n+1}\}$ with $m \ge 2n + 1$. For each agent $j \ne i$, let $\mu_j'$ be the
maximin share of $j$ for the goods outside $S$ and the $n - 1$ agents other than $i$. Then
$\mu_j \le \mu_j'$ for every agent $j \ne i$; moreover, for every $\alpha$ with
$0 < \alpha \le 1$, if $v_i(S) \ge \alpha$ and $v_j(X_j) \ge \alpha\mu_j'$ for every agent
$j \ne i$, then $X$ is $\alpha$-MMS. In the statement the goods are indexed from $0$, the good
$g_r$ having index $r - 1$.

Source: J. Garg and S. Taki, *An improved approximation algorithm for maximin shares*, Artificial
Intelligence 300 (2021), 103547 (numbering of arXiv:1903.00029v2, the version read): Section 3.1,
Lemma 4 with its proof, for the bundles $S_1$, $S_2$ and $S_3$, stated there for ordered instances
with additive valuations normalized so that every maximin share is $1$; and the remark after
Definition 1 that an $\alpha$-MMS allocation of the reduced instance gives one of the original
instance. For $S = \{g_1\}$ also M. Ghodsi, M. HajiAghayi, M. Seddighin, S. Seddighin and
H. Yami, *Fair allocation of indivisible goods: improvements and generalizations*, EC 2018
(numbering of arXiv:1704.00222v3, the version read): the proof of Lemma 3.1 (Appendix B). -/
theorem_wanted maximinShare_validReductions_normalized {ι : Type*} {m : ℕ}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (v : ι → Fin m → ℝ) (hv : ∀ k g, 0 ≤ v k g)
    (hord : ∀ k, Antitone (v k))
    (hnorm : ∀ i, maximinShare v i = 1)
    (X : Fin m → ι) (i : ι)
    (hX : (0 < m ∧ ∀ g : Fin m, X g = i ↔ (g : ℕ) = 0) ∨
      (Fintype.card ι < m ∧ ∀ g : Fin m, X g = i ↔
        (g : ℕ) = Fintype.card ι - 1 ∨ (g : ℕ) = Fintype.card ι) ∨
      (2 * Fintype.card ι < m ∧ ∀ g : Fin m, X g = i ↔ (g : ℕ) = 2 * Fintype.card ι - 2 ∨
        (g : ℕ) = 2 * Fintype.card ι - 1 ∨ (g : ℕ) = 2 * Fintype.card ι)) :
    (∀ j (hji : j ≠ i),
      haveI : Nonempty ↥(Finset.univ.erase i) :=
        ⟨⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩⟩⟩;
      maximinShare v j ≤ maximinShare
        (fun (k : ↥(Finset.univ.erase i)) (g : {g : Fin m // X g ∈ Finset.univ.erase i}) =>
          v (k : ι) (g : Fin m))
        ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩⟩) ∧
    ∀ α : ℝ, 0 < α → α ≤ 1 → α * maximinShare v i ≤ value v X i →
      (∀ j (hji : j ≠ i),
        haveI : Nonempty ↥(Finset.univ.erase i) :=
          ⟨⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩⟩⟩;
        α * maximinShare
          (fun (k : ↥(Finset.univ.erase i)) (g : {g : Fin m // X g ∈ Finset.univ.erase i}) =>
            v (k : ι) (g : Fin m))
          ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩⟩ ≤ value v X j) →
      (alphaMMSPredicates v).1.1 α X

end WantedExt.GameTheory.MaximinShareValidReductionsWanted
