/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Set.Basic
public import WantedExt.GroupTheory.GoldenRatioThompsonEmbedWanted

@[expose] public noncomputable section

namespace WantedExt.Geometry.ClearyIntervalSubgroupWanted

open MathlibExt.GroupTheory.GoldenRatioThompsonEmbedWanted

/-- **Interval subgroups of Cleary's group.** Let $F_\tau$ be Cleary's golden-ratio Thompson
group acting on $[0,1]$, with breakpoints in $\mathbb{Z}[\tau]$ for $\tau=(1+\sqrt{5})/2$ and
slopes in $\{\tau^k : k \in \mathbb{Z}\}$. The source writes the breakpoint ring as
$\mathbb{Z}[r]$ with $r=(\sqrt{5}-1)/2$; since $r=\tau-1$, $\mathbb{Z}[r]=\mathbb{Z}[\tau]$.
For $a,b \in \mathbb{Z}[\tau]$ with $0<a<b<1$, the interval subgroup $F_\tau[a,b]$ is the
subgroup $H$ of permutations of $\mathbb{R}$ such that
$f \in H \iff (f \in F_\tau \land \forall x \in [0,1], x \notin [a,b] \to f(x)=x)$.

Source: J. Burillo, B. Nucinkis and L. Reeves, *An irrational-slope Thompson's group*,
§1 (the parameter $r$) and Definition 6.1, https://arxiv.org/pdf/1806.00108v4#page=17. -/
public def_wanted intervalSubgroup (a b : ℝ) (ha : IsGoldenInteger a) (hb : IsGoldenInteger b)
    (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) :
    { H : Subgroup (Equiv.Perm ℝ) //
      ∀ f, f ∈ H ↔
        (f ∈ clearyFTau ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, x ∉ Set.Icc a b → f x = x) }

end WantedExt.Geometry.ClearyIntervalSubgroupWanted
