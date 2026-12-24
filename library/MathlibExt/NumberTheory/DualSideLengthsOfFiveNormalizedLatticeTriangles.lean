/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Dual side lengths of five normalized lattice triangles -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def sort3 (a b c : ℕ) : List ℕ :=
  [min a (min b c), max (min a b) (min (max a b) c), max a (max b c)]

private def vtx (a b h : ℕ) : Fin 3 → ℤ × ℤ :=
  ![(1, 0), (1, a), (1 - (h : ℤ), -(b : ℤ))]

private def edge (v : Fin 3 → ℤ × ℤ) (i : Fin 3) : ℤ × ℤ :=
  v (i + 1) - v i

private def len (x : ℤ × ℤ) : ℕ :=
  Nat.gcd x.1.natAbs x.2.natAbs

private def area (x y : ℤ × ℤ) : ℤ :=
  x.1 * y.2 - x.2 * y.1

private def heightOne (v : Fin 3 → ℤ × ℤ) : Prop :=
  ∀ i : Fin 3, (len (edge v i) : ℤ) = area (v i) (v (i + 1))

private def prim (v : Fin 3 → ℤ × ℤ) (i : Fin 3) : ℤ × ℤ :=
  let x := edge v i;
  (x.1 / (len x : ℤ), x.2 / (len x : ℤ))

private def sizes (v : Fin 3 → ℤ × ℤ) : List ℕ :=
  sort3 (len (edge v 0)) (len (edge v 1)) (len (edge v 2))

private def types : Fin 5 → List ℕ :=
  ![[1, 1, 1], [1, 1, 2], [1, 2, 3], [2, 2, 4], [3, 3, 3]]

private def duals : Fin 5 → List ℕ :=
  ![[3, 3, 3], [2, 2, 4], [1, 2, 3], [1, 1, 2], [1, 1, 1]]

private instance decH (v : Fin 3 → ℤ × ℤ) : Decidable (heightOne v) := by
  unfold heightOne
  infer_instance

private def cond (a b c h : ℕ) : Prop :=
  (heightOne (vtx a b h) ↔ b ∣ h ∧ c ∣ h) ∧
    (heightOne (vtx a b h) ↔ ∃ i : Fin 5, types i = sort3 a b c) ∧
      (heightOne (vtx a b h) →
        ∃! i : Fin 5, sizes (vtx a b h) = types i ∧ sizes (prim (vtx a b h)) = duals i)

private def valid (u : Fin 10) : Prop :=
  ∀ v w z : Fin 10,
    0 < u.val →
      0 < v.val →
        0 < w.val →
          u.val * z.val = u.val + v.val + w.val →
            u.val + v.val + w.val ≤ 9 → cond u.val v.val w.val z.val

private theorem cut0 : valid 0 := by unfold valid cond ExistsUnique; decide +kernel

private theorem cut1 : valid 1 := by unfold valid cond ExistsUnique; decide +kernel

private theorem cut2 : valid 2 := by unfold valid cond ExistsUnique; decide +kernel

private theorem cut3 : valid 3 := by unfold valid cond ExistsUnique; decide +kernel

private theorem cut4 : valid 4 := by unfold valid cond ExistsUnique; decide +kernel

private theorem cut5 : valid 5 := by unfold valid cond ExistsUnique; decide +kernel

private theorem cut6 : valid 6 := by unfold valid cond ExistsUnique; decide +kernel

private theorem cut7 : valid 7 := by unfold valid cond ExistsUnique; decide +kernel

private theorem cut8 : valid 8 := by unfold valid cond ExistsUnique; decide +kernel

private theorem cut9 : valid 9 := by unfold valid cond ExistsUnique; decide +kernel

private theorem checked (a : Fin 10) : valid a := by
  fin_cases a
  · exact cut0
  · exact cut1
  · exact cut2
  · exact cut3
  · exact cut4
  · exact cut5
  · exact cut6
  · exact cut7
  · exact cut8
  · exact cut9

/-- **Dual side lengths of five normalized lattice triangles**

Consider the lattice triangle with vertices $(1,0),(1,a),(1-h,-b)$, where $a,b,h>0$ and
$c=ah-a-b>0$. Assume $a+b+c\le9$. Its three side lengths equal the corresponding
oriented determinants precisely when $b$ and $c$ both divide $h$. Equivalently the sorted
determinants form one of five triples.

The side lengths $1,1,1$ and $3,3,3$ are dual to each other, as are $1,1,2$ and $2,2,4$.
The lengths $1,2,3$ are self-dual. Each case occurs. Dual lengths are computed by taking
differences between consecutive primitive side steps and then the gcd of their coordinates.

Source: Bjorn Poonen and Fernando Rodriguez-Villegas, [Lattice polygons and the number 12](https://math.mit.edu/~poonen/papers/lattice12.pdf#page=3),
authors' version dated May 12, 1999, §2 p. 1 and §5 pp. 3–4. The authors ask to pair the
polygons of their Figure 2 with their duals. The reduction of arbitrary legal triangles to the
form above, the equivalence of the determinant condition with legality, and the pairing up to
equivalence are not proved here. -/
public theorem dual_side_lengths_of_five_normalized_lattice_triangles :
    let sort3 (a b c : ℕ) : List ℕ :=
      [min a (min b c), max (min a b) (min (max a b) c), max a (max b c)]
    let vtx (a b h : ℕ) : Fin 3 → ℤ × ℤ := ![(1, 0), (1, a), (1 - (h : ℤ), -(b : ℤ))]
    let edge (v : Fin 3 → ℤ × ℤ) (i : Fin 3) : ℤ × ℤ := v (i + 1) - v i
    let len (x : ℤ × ℤ) : ℕ := Nat.gcd x.1.natAbs x.2.natAbs
    let area (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1
    let heightOne (v : Fin 3 → ℤ × ℤ) : Prop :=
      ∀ i : Fin 3, (len (edge v i) : ℤ) = area (v i) (v (i + 1))
    let prim (v : Fin 3 → ℤ × ℤ) (i : Fin 3) : ℤ × ℤ :=
      let x := edge v i;
      (x.1 / (len x : ℤ), x.2 / (len x : ℤ))
    let sizes (v : Fin 3 → ℤ × ℤ) : List ℕ :=
      sort3 (len (edge v 0)) (len (edge v 1)) (len (edge v 2))
    let types : Fin 5 → List ℕ := ![[1, 1, 1], [1, 1, 2], [1, 2, 3], [2, 2, 4], [3, 3, 3]]
    let duals : Fin 5 → List ℕ := ![[3, 3, 3], [2, 2, 4], [1, 2, 3], [1, 1, 2], [1, 1, 1]]
    (∀ a b c h : ℕ,
        0 < a →
          0 < b →
            0 < c →
              a * h = a + b + c →
                a + b + c ≤ 9 →
                  (heightOne (vtx a b h) ↔ b ∣ h ∧ c ∣ h) ∧
                    (heightOne (vtx a b h) ↔ ∃ i : Fin 5, types i = sort3 a b c) ∧
                      (heightOne (vtx a b h) →
                        ∃! i : Fin 5,
                          sizes (vtx a b h) = types i ∧ sizes (prim (vtx a b h)) = duals i)) ∧
      ∀ i : Fin 5,
        ∃ a b c h : ℕ,
          0 < a ∧
            0 < b ∧
              0 < c ∧
                a * h = a + b + c ∧
                  a + b + c ≤ 9 ∧
                    heightOne (vtx a b h) ∧
                      sizes (vtx a b h) = types i ∧ sizes (prim (vtx a b h)) = duals i := by
  intro sort3 vtx edge len area heightOne prim sizes types duals
  constructor
  · intro a b c h ha hb hc eq lim;
    have eh : h ≤ 9 := le_trans (Nat.le_mul_of_pos_left _ ha) (by omega)
    exact checked ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨h, by omega⟩ ha hb hc eq lim
  · intro i; fin_cases i
    · refine ⟨1, 1, 1, 3, ?_⟩;
      change
        0 < 1 ∧
          0 < 1 ∧ 0 < 1 ∧ _ ∧ _ ∧ MetaMathlibExt.heightOne (MetaMathlibExt.vtx 1 1 3) ∧ _;
      decide +kernel
    · refine ⟨1, 1, 2, 4, ?_⟩;
      change
        0 < 1 ∧
          0 < 1 ∧ 0 < 2 ∧ _ ∧ _ ∧ MetaMathlibExt.heightOne (MetaMathlibExt.vtx 1 1 4) ∧ _;
      decide +kernel
    · refine ⟨1, 2, 3, 6, ?_⟩;
      change
        0 < 1 ∧
          0 < 2 ∧ 0 < 3 ∧ _ ∧ _ ∧ MetaMathlibExt.heightOne (MetaMathlibExt.vtx 1 2 6) ∧ _;
      decide +kernel
    · refine ⟨2, 2, 4, 4, ?_⟩;
      change
        0 < 2 ∧
          0 < 2 ∧ 0 < 4 ∧ _ ∧ _ ∧ MetaMathlibExt.heightOne (MetaMathlibExt.vtx 2 2 4) ∧ _;
      decide +kernel
    · refine ⟨3, 3, 3, 3, ?_⟩;
      change
        0 < 3 ∧
          0 < 3 ∧ 0 < 3 ∧ _ ∧ _ ∧ MetaMathlibExt.heightOne (MetaMathlibExt.vtx 3 3 3) ∧ _;
      decide +kernel

end MetaMathlibExt
