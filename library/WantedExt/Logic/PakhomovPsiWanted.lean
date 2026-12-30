/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.SetTheory.Ordinal.Exponential

@[expose] public section

namespace WantedExt.Logic.PakhomovPsiWanted

universe u

/-- **Pakhomov psi function.** The function $\psi$ on ordinals defined by
$\psi(0) = \omega$, where $\omega$ is the first infinite ordinal, and for a nonzero
ordinal $\beta$ with Cantor normal form $\beta = \omega^{\beta_1} + \cdots +
\omega^{\beta_k}$ with $k \ge 1$ and $\beta_1 \ge \cdots \ge \beta_k$ by
$\psi(\beta) = \omega^{\beta_1} + \cdots + \omega^{\beta_{k-1}} + \omega^{\beta_k + 1}$,
where the sum preceding the last term is $0$ when $k = 1$ and all arithmetic is ordinal
arithmetic.

Source: F. N. Pakhomov, "On elementary theories of ordinal notation systems based on
reflection principles," Proceedings of the Steklov Institute of Mathematics 289(1):194–212
(2015), doi:10.1134/S0081543815040124; arXiv:1312.3002v1, Section 4, definition of $\psi$,
p. 17. -/
def_wanted psi : { f : Ordinal.{u} → Ordinal.{u} //
  f 0 = Ordinal.omega0 ∧
  ∀ β : Ordinal.{u}, β ≠ 0 →
    ∃ (init : List Ordinal.{u}) (last : Ordinal.{u}),
      List.Pairwise (· ≥ ·) (init ++ [last]) ∧
      β = (init ++ [last]).foldr (fun e r ↦ Ordinal.omega0 ^ e + r) 0 ∧
      f β = init.foldr (fun e r ↦ Ordinal.omega0 ^ e + r) 0 +
        Ordinal.omega0 ^ (last + 1) }

end WantedExt.Logic.PakhomovPsiWanted
