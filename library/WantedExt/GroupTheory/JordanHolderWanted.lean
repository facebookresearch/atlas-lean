/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.GroupTheory.AlternatingSpectrumCompositionFactorsKourovka16Problem27Wanted

/-!
# Jordan–Hölder theorem

Any two composition series of a group have the same length and, up to a permutation, isomorphic
factors. Composition series are given by the predicate `IsCompositionSeries` of the module
`WantedExt.GroupTheory.AlternatingSpectrumCompositionFactorsKourovka16Problem27Wanted`: chains
`⊥ = s₀ ≤ s₁ ≤ ⋯ ≤ s_m = ⊤` of subgroups, each normal in the next with simple quotient.
-/

@[expose] public section

namespace WantedExt.GroupTheory.JordanHolderWanted

open MathlibExt.GroupTheory.AlternatingSpectrumCompositionFactorsKourovka16Problem27Wanted
  (IsCompositionSeries)

/-- **Jordan–Hölder theorem.** Let $G$ be a group with two composition series
$1 = s_0 \trianglelefteq s_1 \trianglelefteq \cdots \trianglelefteq s_m = G$ and
$1 = t_0 \trianglelefteq t_1 \trianglelefteq \cdots \trianglelefteq t_n = G$: each subgroup is
normal in the next and each quotient $s_{i+1}/s_i$, $t_{j+1}/t_j$ is simple. Then $m = n$, and
there is a bijection $\sigma$ of $\{0, \ldots, m - 1\}$ onto $\{0, \ldots, n - 1\}$ (a permutation,
as $m = n$) with $s_{i+1}/s_i \cong t_{\sigma(i)+1}/t_{\sigma(i)}$ for every $i$. So the
composition factors of $G$, counted with multiplicity, do not depend on the composition series.

No finiteness of $G$ is assumed: the statement is for any group with two finite composition
series, and so covers every finite group. The quotients are groups because each term is normal in
the next; the isomorphism is asked for under these normality facts.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Theorem 6.2 and Remark 6.3(a),
pp. 88–89 (not read; unverified). -/
public theorem_wanted jordan_holder {G : Type} [Group G] {m n : ℕ}
    {s : Fin (m + 1) → Subgroup G} {t : Fin (n + 1) → Subgroup G}
    (hs : IsCompositionSeries s) (ht : IsCompositionSeries t) :
    m = n ∧ ∃ σ : Fin m ≃ Fin n, ∀ (i : Fin m)
      (_ : ((s i.castSucc).subgroupOf (s i.succ)).Normal)
      (_ : ((t (σ i).castSucc).subgroupOf (t (σ i).succ)).Normal),
      Nonempty (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ) ≃*
        t (σ i).succ ⧸ (t (σ i).castSucc).subgroupOf (t (σ i).succ))

end WantedExt.GroupTheory.JordanHolderWanted
