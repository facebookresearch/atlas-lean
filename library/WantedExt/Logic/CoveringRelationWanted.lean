/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.SetTheory.Ordinal.CantorNormalForm
public import Mathlib.SetTheory.Ordinal.Veblen

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Logic.CoveringRelationWanted

open Ordinal

/-- **The covering relation from standard fundamental sequences.** Let $\omega$ be the first
infinite ordinal and $\varepsilon_0$ the least positive fixed point of $\xi\mapsto\omega^\xi$.
Every nonzero limit ordinal $\gamma<\varepsilon_0$ has Cantor normal form
$\gamma=P+\omega^\eta$ with $\eta>0$, where $P$ is the sum of all terms before the last (with
repeated terms written separately; an empty $P$ is $0$). Its standard fundamental sequence is
defined by $\gamma[n]=P+\omega^\delta\cdot(n+1)$ when $\eta=\delta+1$ and by
$\gamma[n]=P+\omega^{\eta[n]}$ when $\eta$ is a nonzero limit ordinal, for each natural number
$n$ starting at $0$, all in ordinal arithmetic. For $\beta,\gamma<\varepsilon_0$, the covering
relation $\beta\,R\,\gamma$ holds exactly when $\gamma=\beta+1$ or $\gamma$ is a nonzero limit
ordinal with $\beta=\gamma[n]$ for some $n$.

Source: F. N. Pakhomov, *On elementary theories of ordinal notation systems based on reflection
principles*, *Proceedings of the Steklov Institute of Mathematics* 289(1):194–212, 2015,
doi:10.1134/S0081543815040124; arXiv:1312.3002v1, Section 4 (definitions of the standard cofinal
sequences and $R$, p. 20). -/
def_wanted coveringRelation :
    { R : Ordinal → Ordinal → Prop //
      ∃ fundSeq : Ordinal → ℕ → Ordinal,
        (∀ γ : Ordinal, γ ≠ 0 → Order.IsSuccLimit γ → γ < epsilon 0 →
          ∃ P η : Ordinal, γ = P + omega0 ^ η ∧ 0 < η ∧
            (∀ p ∈ CNF omega0 P, η ≤ p.1) ∧
            (∀ δ : Ordinal, η = δ + 1 →
              ∀ n : ℕ, fundSeq γ n = P + omega0 ^ δ * (↑n + 1)) ∧
            (η ≠ 0 → Order.IsSuccLimit η →
              ∀ n : ℕ, fundSeq γ n = P + omega0 ^ fundSeq η n)) ∧
        ∀ β γ : Ordinal, β < epsilon 0 → γ < epsilon 0 →
          (R β γ ↔ γ = β + 1 ∨
            (γ ≠ 0 ∧ Order.IsSuccLimit γ ∧ ∃ n : ℕ, β = fundSeq γ n)) }

end WantedExt.Logic.CoveringRelationWanted
