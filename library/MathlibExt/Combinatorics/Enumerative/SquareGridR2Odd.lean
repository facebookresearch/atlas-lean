/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridReflectionTilings

/-!
# Square-grid tilings fixed by the half-turn for odd $n$

For positive odd $n$, a finite set $T$ of tile designs with decidable equality and a
permutation $\sigma$ of $T$ with $\sigma^2=1$, `MetaMathlibExt.squareGrid_r2_odd` counts the
tilings of the $n \times n$ grid fixed by the half-turn and $\sigma$. The nonfixed cells form
pairs, and the unique fixed cell must carry a tile fixed by $\sigma$.

The proof applies `fixedTilingCount_of_involution` to the half-turn.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 20 (p. 12) and
  Theorem 24, Equation (8) (p. 15).
-/

namespace MetaMathlibExt

/-- **Square-grid tilings fixed by the half-turn for odd $n$.** Let $n$ be an odd positive
integer, let $T$ be a finite set, let $\sigma$ be a permutation of $T$ with $\sigma^2 = 1$, and
write $t_\sigma$ for the number of elements $t \in T$ with $\sigma(t) = t$. Let $r^2$ be the
half-turn of the grid $(\mathbb{Z}/n\mathbb{Z})^2$ given by $r^2(x, y) = (-1 - x, -1 - y)$.
Then the number of maps $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r^2(c)) = \sigma(F(c))$
for every cell $c$ is $|T|^{(n^2 - 1)/2} \cdot t_\sigma$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r2_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hodd : Odd n) :
    fixedTilingCount (cellR2 n n) σ =
      Fintype.card T ^ ((n ^ 2 - 1) / 2) * tileFixedCount σ 1 := by
  have hφ : Function.Involutive (cellR2 n n) := fun c => by simp [cellR2]
  -- The fixed cell is unique.
  let x₀ : ZMod n := -(((n + 1) / 2 : ℕ) : ZMod n)
  have hx (x : ZMod n) : -1 - x = x ↔ x = x₀ := by
    simpa [eq_comm, x₀] using Set.ext_iff.mp (reflection_shift_solutions_odd n 0 hodd) x
  have hfixed (c : ZMod n × ZMod n) : cellR2 n n c = c ↔ c = (x₀, x₀) := by
    simp only [cellR2, Prod.ext_iff, hx]
  rw [fixedTilingCount_of_involution _ hφ σ hσ, Fintype.card_congr
    (Equiv.subtypeEquivRight hfixed), Fintype.card_subtype_eq, Fintype.card_prod, ZMod.card,
    pow_two, pow_one]

end MetaMathlibExt
