/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Sum

/-!
# Reflection-fixed tilings of a rectangular grid

`fixedTilingCount_of_involution` counts the tilings fixed by any involution of the cells.
`rectangularGrid_f_even` counts fixed tilings by choosing one tile per reflected pair of cells.
For odd width, `rectangularGrid_f_odd` also counts the reflection-invariant tiles on the axis.

## References

Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
Journal of Integer Sequences 27 (2024), Article 24.6.1, pp. 13–15, Theorems 22 and 24.
The rectangular reflection counts are equation (4) of Theorem 22. The proof of `squareGrid_f_odd`
follows the paper's derivation of equation (9) in Theorem 24 by setting `m = n` in Theorem 22.

The count of representatives for an involution follows the argument in `rectangularGrid_r2_odd`.
-/

namespace MetaMathlibExt

/-- **Cell map of the reflection f.** For natural numbers $n$ and $m$, the reflection $f$ acts on
the pairs $(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ (for $n, m \ge 1$, the
cells of the $n \times m$ grid) by $(x, y) \mapsto (-1 - x, y)$, that is,
$(x, y) \mapsto (n - 1 - x, y)$ with the first coordinate taken modulo $n$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
@[expose] public def cellF (n m : ℕ) (c : ZMod n × ZMod m) : ZMod n × ZMod m :=
  (-1 - c.1, c.2)

/-- **Tile designs fixed by a power of a permutation.** For a finite set $T$ of tile designs, a
permutation $\sigma$ of $T$ and a natural number $k$, this is the number of designs $d \in T$ with
$\sigma^k(d) = d$.

When $\sigma$ is the action of a symmetry $g$ on tile designs, this is the paper's $t_{g^k}$; for
$k = 0$ it is $t_{\mathrm{id}} = |T|$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
@[expose] public def tileFixedCount {T : Type*} [Fintype T] [DecidableEq T]
    (σ : Equiv.Perm T) (k : ℕ) : ℕ :=
  Fintype.card {d : T // (σ ^ k) d = d}

/-- For involutions on cells and tile designs, a fixed tiling is determined by one arbitrary
design on each two-cycle and one fixed design on each fixed cell. -/
public theorem fixedTilingCount_of_involution {α T : Type*}
    [Fintype α] [DecidableEq α] [Fintype T] [DecidableEq T]
    (φ : α → α) (hφ : Function.Involutive φ) (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    fixedTilingCount φ σ =
      Fintype.card T ^ ((Fintype.card α - Fintype.card {c // φ c = c}) / 2) *
        tileFixedCount σ 1 ^ Fintype.card {c // φ c = c} := by
  classical
  let label := Fintype.equivFin α
  let p (c : α) : Prop := label c < label (φ c)
  let q (c : α) : Prop := label (φ c) < label c
  have hfixed (c) (h : φ c = c) : ¬ p c := by simp [p, h]
  have hflip (c) (h : φ c ≠ c) : p (φ c) ↔ ¬ p c := by
    simp only [p, hφ c, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left fun he => h (label.injective he))
  have hpaired : Fintype.card (Subtype p) = Fintype.card (Subtype q) :=
    Fintype.card_congr ((hφ.toPerm φ).subtypeEquiv fun c => by
      change label c < label (φ c) ↔ label (φ (φ c)) < label (φ c)
      rw [hφ c])
  have hdisjoint : Disjoint p q := fun _ hp hq c hc =>
    (lt_asymm (hp c hc) (hq c hc)).elim
  have hmoving (c : α) : φ c ≠ c ↔ p c ∨ q c := by
    change (φ c ≠ c) ↔ label c < label (φ c) ∨ label (φ c) < label c
    rw [← ne_iff_lt_or_gt, label.injective.ne_iff, ne_comm]
  have hcount : Fintype.card α - Fintype.card {c // φ c = c} =
      Fintype.card (Subtype p) + Fintype.card (Subtype p) := calc
    _ = Fintype.card {c // φ c ≠ c} := (Fintype.card_subtype_compl (fun c => φ c = c)).symm
    _ = Fintype.card {c // p c ∨ q c} := Fintype.card_congr (Equiv.subtypeEquivRight hmoving)
    _ = _ := by rw [Fintype.card_subtype_or_disjoint p q hdisjoint, ← hpaired]
  have hreps : Fintype.card (Subtype p) =
      (Fintype.card α - Fintype.card {c // φ c = c}) / 2 := by rw [hcount]; omega
  have htiles : Function.Involutive σ := fun t => by
    simpa [sq] using DFunLike.congr_fun hσ t
  rw [fixedTilingCount, Fintype.card_congr (fixedTilingsEquiv φ hφ p hfixed hflip σ htiles),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hreps]
  simp only [tileFixedCount, pow_one]

/-- **Rectangular-grid tilings fixed by the reflection $f$, $n$ even.** Let $n$ and $m$ be
positive integers with $n$ even, let $T$ be a finite set of tiles and let $\sigma$ be a
permutation of $T$ with $\sigma^2 = 1$. Let $f$ be the reflection of
$\mathbb{Z}/n \times \mathbb{Z}/m$ given by $f(x, y) = (-1 - x, y)$. Then the number of tilings
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(f(c)) = \sigma(F(c))$ for every cell $c$
equals $|T|^{nm/2}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 22. -/
public theorem rectangularGrid_f_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (heven : Even n) :
    fixedTilingCount (cellF n m) σ = Fintype.card T ^ (n * m / 2) := by
  have hφ : Function.Involutive (cellF n m) := fun c => by simp [cellF]
  have hfixed : Fintype.card {c // cellF n m c = c} = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun c =>
    Set.eq_empty_iff_forall_notMem.mp (reflection_shift_solutions_even_even n 0 heven (by simp))
      c.1.1 (by simpa [cellF] using (congrArg Prod.fst c.2).symm)⟩
  rw [fixedTilingCount_of_involution _ hφ σ hσ, hfixed, Nat.sub_zero, pow_zero, mul_one,
    Fintype.card_prod, ZMod.card, ZMod.card]

/-- **Rectangular-grid tilings fixed by the reflection $f$, $n$ odd.** Let $n$ and $m$ be positive
integers with $n$ odd, let $T$ be a finite set of tiles, let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$, and let $t$ be the number of tiles $d \in T$ with $\sigma(d) = d$. Let $f$ be the
reflection of $\mathbb{Z}/n \times \mathbb{Z}/m$ given by $f(x, y) = (-1 - x, y)$. Then the number
of tilings $F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(f(c)) = \sigma(F(c))$ for every
cell $c$ equals $|T|^{m(n-1)/2} \, t^m$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 22. -/
public theorem rectangularGrid_f_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hodd : Odd n) :
    fixedTilingCount (cellF n m) σ =
      Fintype.card T ^ (m * (n - 1) / 2) * tileFixedCount σ 1 ^ m := by
  have hφ : Function.Involutive (cellF n m) := fun c => by simp [cellF]
  -- The fixed cells are those of the unique fixed column.
  let x₀ : ZMod n := -(((n + 1) / 2 : ℕ) : ZMod n)
  have hfixed (c : ZMod n × ZMod m) : cellF n m c = c ↔ c.1 = x₀ := by
    simpa [cellF, Prod.ext_iff, eq_comm, x₀] using
      Set.ext_iff.mp (reflection_shift_solutions_odd n 0 hodd) c.1
  rw [fixedTilingCount_of_involution _ hφ σ hσ, Fintype.card_congr
    ((Equiv.subtypeEquivRight hfixed).trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· = x₀)))),
    Fintype.card_prod, Fintype.card_prod, Fintype.card_subtype_eq, ZMod.card, ZMod.card, one_mul,
    Nat.mul_sub_one, Nat.mul_comm m n]

/-- **Square-grid tilings fixed by the reflection $f$ for odd $n$.** Let $n$ be an odd positive
integer, let $T$ be a finite set, let $\sigma$ be a permutation of $T$ with $\sigma^2 = 1$, and
write $t_\sigma$ for the number of elements $t \in T$ with $\sigma(t) = t$. Let $f$ be the
reflection of the grid $(\mathbb{Z}/n\mathbb{Z})^2$ given by $f(x, y) = (-1 - x, y)$. Then the
number of maps $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(f(c)) = \sigma(F(c))$ for every
cell $c$ is $|T|^{(n^2 - n)/2} \cdot t_\sigma^{\,n}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_f_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hodd : Odd n) :
    fixedTilingCount (cellF n n) σ =
      Fintype.card T ^ ((n ^ 2 - n) / 2) * tileFixedCount σ 1 ^ n := by
  have hnum : n * (n - 1) = n ^ 2 - n := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, pow_two]
  rw [rectangularGrid_f_odd n n σ hσ hodd, hnum]

end MetaMathlibExt
