/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Sylow

/-!
# Frattini's argument in product form

We commute the join in `Sylow.normalizer_sup_eq_top` so the normal subgroup comes first,
then use its normality to factor each element.
-/

/-- **Frattini's argument.** Let $H$ be a normal subgroup of a finite group $G$ and $p$ a prime.
For any Sylow $p$-subgroup $P$ of $H$, each $g \in G$ factors as $g = hn$ with $h \in H$
and $n$ in the normalizer of $P$ in $G$.

Source: [J. S. Milne, *Group Theory* (version 4.01, Proposition 6.22, p. 96)][milne2025gt]. -/
public theorem Sylow.frattini_argument {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] {p : ℕ} [Fact p.Prime] (P : Sylow p H) (g : G) :
    ∃ h ∈ H, ∃ n ∈ Subgroup.normalizer (P.map H.subtype), h * n = g := by
  rw [← Subgroup.mem_sup_of_normal_left, sup_comm, P.normalizer_sup_eq_top]
  exact Subgroup.mem_top g
