/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridReflectionTilings

/-!
# Square-grid tilings fixed by diagonal reflections

Each diagonal reflection fixes `n` cells and exchanges the remaining cells in pairs.
For an involutive permutation of tile designs, choose any tile on one representative of each
pair and a fixed tile on each fixed cell.

## References

Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24, equations (12)–(13),
pp. 15–16. <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Cell map of the diagonal reflection rf.** For a natural number $n$, the diagonal reflection
$rf$ acts on the pairs $(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (for
$n \ge 1$, the cells of the $n \times n$ grid) by $(x, y) \mapsto (y, x)$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
public def cellRF (n : ℕ) (c : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (c.2, c.1)

/-- **Cell map of the antidiagonal reflection r³f.** For a natural number $n$, the antidiagonal
reflection $r^3 f$ acts on the pairs
$(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (for $n \ge 1$, the cells of the
$n \times n$ grid) by $(x, y) \mapsto (-1 - y, -1 - x)$, that is,
$(x, y) \mapsto (n - 1 - y, n - 1 - x)$ modulo $n$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
public def cellR3F (n : ℕ) (c : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (-1 - c.2, -1 - c.1)

/-- **Square-grid tilings fixed by the diagonal reflection $rf$.** Let $n$ be a positive integer,
let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$. Let $rf$ be the cell map $(x, y) \mapsto (y, x)$ of the $n \times n$ grid
$(\mathbb{Z}/n\mathbb{Z})^2$. Then the number of tilings $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$
with $F(rf(c)) = \sigma(F(c))$ for every cell $c$ equals $|T|^{(n^2-n)/2} \, t^n$, where $t$ is
the number of designs in $T$ fixed by $\sigma$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_rf {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    fixedTilingCount (cellRF n) σ =
      Fintype.card T ^ ((n ^ 2 - n) / 2) * tileFixedCount σ 1 ^ n := by
  classical
  have hφ : Function.Involutive (cellRF n) := fun ⟨_, _⟩ => rfl
  let e : {c // cellRF n c = c} ≃ ZMod n :=
    { toFun := fun c => c.1.1
      invFun := fun x => ⟨(x, x), rfl⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ => by
        have he : y = x := congrArg Prod.fst h
        subst y
        rfl
      right_inv := fun _ => rfl }
  rw [fixedTilingCount_of_involution _ hφ σ hσ, Fintype.card_congr e, Fintype.card_prod,
    ZMod.card, pow_two]

/-- **Square-grid tilings fixed by the diagonal reflection $r^3f$.** Let $n$ be a positive
integer, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$. Let $r^3f$ be the cell map $(x, y) \mapsto (-1-y, -1-x)$ of the $n \times n$ grid
$(\mathbb{Z}/n\mathbb{Z})^2$. Then the number of tilings $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$
with $F(r^3f(c)) = \sigma(F(c))$ for every cell $c$ equals $|T|^{(n^2-n)/2} \, t^n$, where $t$ is
the number of designs in $T$ fixed by $\sigma$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r3f {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    fixedTilingCount (cellR3F n) σ =
      Fintype.card T ^ ((n ^ 2 - n) / 2) * tileFixedCount σ 1 ^ n := by
  classical
  have hφ : Function.Involutive (cellR3F n) := fun ⟨x, y⟩ => by simp [cellR3F]
  let e : {c // cellR3F n c = c} ≃ ZMod n :=
    { toFun := fun c => c.1.1
      invFun := fun x => ⟨(x, -1 - x), by simp [cellR3F]⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ => by
        have he : -1 - x = y := congrArg Prod.snd h
        subst y
        rfl
      right_inv := fun _ => rfl }
  rw [fixedTilingCount_of_involution _ hφ σ hσ, Fintype.card_congr e, Fintype.card_prod,
    ZMod.card, pow_two]

end
end MetaMathlibExt
