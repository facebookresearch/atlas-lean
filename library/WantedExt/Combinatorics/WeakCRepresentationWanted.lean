/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

namespace WantedExt.Combinatorics.WeakCRepresentationWanted

/-- **Weak $c$-representations relative to a matroid basis.**
For a matroid $M$ with finite ground set $E$, a basis $B$ of $M$, a field $F$,
an $F$-vector space $V$, and an integer $c \in \mathbb{N}$ with $c \ge 1$,
the predicate $P$ on arrangements $A=(A_e)_{e\in E}$ of subspaces of $V$
is characterized as follows. Write
$r_A^c(X)=\dim_F(\sum_{e\in X}A_e)/c \in \mathbb{Q}$ for $X\subseteq E$.
Then $P(A)$ holds if and only if $\dim_F A_e=c$ for every $e\in E$,
$r_A^c(X)\le r_M(X)$ for every $X\subseteq E$, and
$r_A^c(Y)=r_M(Y)$ for every $Y\subseteq E$ with $|Y\setminus B|\le 1$.

Source: L. Kühne and G. Yashfe, “Representability of matroids by
$c$-arrangements is undecidable”, *Israel Journal of Mathematics* 252 (2022),
95–147, https://doi.org/10.1007/s11856-022-2345-z;
arXiv:1912.06123v2, Definitions 3.1(a)–(c), 3.3(b), and 3.5(a)–(b). -/
public def_wanted weakCRepresentation
    {α : Type*} (M : Matroid α) [M.Finite] (B : Set α) (hB : M.IsBase B)
    (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V]
    (c : ℕ) (hc : 1 ≤ c) :
    {P : (M.E → Submodule F V) → Prop //
      ∀ A : M.E → Submodule F V,
        let rA : Set M.E → ℚ := fun X =>
          (Module.finrank F (⨆ e ∈ X, A e : Submodule F V) : ℚ) / (c : ℚ)
        P A ↔
          (∀ e : M.E, Module.finrank F (A e) = c) ∧
          (∀ X : Set M.E, rA X ≤ ((M.eRk (Subtype.val '' X)).toNat : ℚ)) ∧
          (∀ Y : Set M.E, (Subtype.val '' Y \ B).encard ≤ 1 →
            rA Y = ((M.eRk (Subtype.val '' Y)).toNat : ℚ))}

end WantedExt.Combinatorics.WeakCRepresentationWanted
