/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Sharp edge boundaries in the projective Lubotzky graph over eleven -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def gens : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod 11) :=
  ![!![1, 3; 0, 1], !![1, -3; 0, 1], !![1, 0; 3, 1], !![1, 0; -3, 1]]

private def image (i : Fin 12) (s : Fin 4) : Fin 12 :=
  let m := gens s;
  let x : ZMod 11 := if i = 11 then 1 else i.val;
  let y : ZMod 11 := if i = 11 then 0 else 1;
  let a := m 0 0 * x + m 0 1 * y;
  let b := m 1 0 * x + m 1 1 * y;
  if b = 0 then 11 else Fin.ofNat 12 ((a * b⁻¹).val)

private def boundary (W : Finset (Fin 12)) : ℕ :=
  ∑ x ∈ W, ((univ : Finset (Fin 4)).filter (fun s ↦ image x s ∉ W)).card

private def lo : Fin 6 → ℕ :=
  ![2, 4, 4, 6, 6, 6]

private def multiplicity : Fin 6 → ℕ :=
  ![2, 7, 2, 18, 12, 8]

private def best : Finset (Finset (Fin 12)) :=
  {({0, 1, 2, 3, 5, 8} : Finset (Fin 12)), ({0, 1, 3, 6, 8, 9} : Finset (Fin 12)),
    ({0, 2, 3, 5, 8, 10} : Finset (Fin 12)), ({0, 3, 6, 8, 9, 10} : Finset (Fin 12)),
    ({ 1, 2, 4, 5, 7, 11 } : Finset (Fin 12)), ({ 1, 4, 6, 7, 9, 11 } : Finset (Fin 12)),
    ({ 2, 4, 5, 7, 10, 11 } : Finset (Fin 12)), ({ 4, 6, 7, 9, 10, 11 } : Finset (Fin 12))}

private def adj : Fin 12 → Fin 4 → Fin 12 :=
  ![![3, 8, 0, 0], ![4, 9, 3, 5], ![5, 10, 5, 4], ![6, 0, 8, 1], ![7, 1, 2, 11],
    ![8, 2, 1, 2], ![9, 3, 9, 10], ![10, 4, 11, 9], ![0, 5, 10, 3], ![1, 6, 7, 6],
    ![2, 7, 6, 8], ![11, 11, 4, 7]]

private def bnd (W : Finset (Fin 12)) :=
  ∑ x ∈ W, ((univ : Finset (Fin 4)).filter (fun s ↦ adj x s ∉ W)).card

private theorem rep : boundary = bnd := by
  have e : image = adj := by
    funext i s
    exact (by decide +kernel : ∀ i : Fin 12, ∀ s : Fin 4, image i s = adj i s) i s
  unfold boundary bnd; rw [e]

private def sets (k : Fin 6) :=
  (univ : Finset (Fin 12)).powersetCard (k.val + 1)

private def stats (k : Fin 6) : Prop :=
  (∀ w ∈ sets k, lo k ≤ bnd w) ∧
    ((sets k).filter (fun w ↦ bnd w = lo k)).card = multiplicity k ∧
      (∀ w ∈ sets k, bnd w = w.card ↔ w ∈ best)

private def cert (k : Fin 6) :=
  (((sets k).filter
        (fun w ↦
          decide (bnd w < lo k) || (decide (bnd w = w.card) != decide (w ∈ best)))).card,
    ((sets k).filter (fun w ↦ bnd w = lo k)).card)

private theorem sound (k : Fin 6) (q : cert k = (0, multiplicity k)) : stats k := by
  have z := congrArg Prod.fst q; change ((sets k).filter _).card = 0 at z;
  have c := congrArg Prod.snd q; have no := filter_eq_empty_iff.mp (card_eq_zero.mp z);
  refine ⟨?_, c, ?_⟩
  · intro w hw; have h := no hw; by_contra! bad; simp [bad] at h
  · intro w hw; have h := no hw;
    by_cases a : bnd w = w.card <;> by_cases b : w ∈ best <;> simp_all

private theorem stat0 : stats 0 :=
  sound _ (by decide +kernel)

private theorem stat1 : stats 1 :=
  sound _ (by decide +kernel)

private theorem stat2 : stats 2 :=
  sound _ (by decide +kernel)

private theorem stat3 : stats 3 :=
  sound _ (by decide +kernel)

private theorem stat4 : stats 4 :=
  sound _ (by decide +kernel)

private theorem stat5 : stats 5 :=
  sound _ (by decide +kernel)

private theorem verify (k : Fin 6) : stats k := by
  fin_cases k
  · exact stat0
  · exact stat1
  · exact stat2
  · exact stat3
  · exact stat4
  · exact stat5

/-- **Sharp edge boundaries in the projective Lubotzky graph over eleven**

Let $U=\begin{pmatrix}1&3\\0&1\end{pmatrix}$ and $L=\begin{pmatrix}1&0\\3&1\end{pmatrix}$ act
on $\mathbb P^1(\mathbb F_{11})$. Use coordinates $x=[x:1]$ and $\infty=[1:0]$.
For a subset $W$, let $b(W)$ count pairs $(x,g)$ with $x\in W$, $gx\notin W$, and
$g\in\{U,U^{-1},L,L^{-1}\}$. Parallel edges contribute with multiplicity; loops do not cross.
For sizes one through six the minimum of $b(W)$ is $2,4,4,6,6,6$, attained by
$2,7,2,18,12,8$ sets respectively. The minimum of $b(W)/|W|$ is one. Its eight
minimizers are $\{0,1,2,3,5,8\}$, $\{0,1,3,6,8,9\}$, $\{0,2,3,5,8,10\}$,
$\{0,3,6,8,9,10\}$, and their complements.

Source: Emmanuel Kowalski, [An introduction to expander graphs](https://people.math.ethz.ch/~kowalski/expander-graphs.pdf#page=44),
§2.3, Definition 3.1.1 on p. 40 and Example 6.4.7 on p. 171. The exact boundary profile
for this finite action is derived here. -/
public theorem sharp_edge_boundaries_of_the_projective_lubotzky_graph_over_eleven :
    let gens : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod 11) :=
      ![!![1, 3; 0, 1], !![1, -3; 0, 1], !![1, 0; 3, 1], !![1, 0; -3, 1]]
    let image (i : Fin 12) (s : Fin 4) : Fin 12 :=
      let m := gens s;
      let x : ZMod 11 := if i = 11 then 1 else i.val;
      let y : ZMod 11 := if i = 11 then 0 else 1;
      let a := m 0 0 * x + m 0 1 * y;
      let b := m 1 0 * x + m 1 1 * y;
      if b = 0 then 11 else Fin.ofNat 12 ((a * b⁻¹).val)
    let boundary (W : Finset (Fin 12)) : ℕ :=
      ∑ x ∈ W, ((univ : Finset (Fin 4)).filter (fun s ↦ image x s ∉ W)).card
    let lo : Fin 6 → ℕ := ![2, 4, 4, 6, 6, 6]
    let multiplicity : Fin 6 → ℕ := ![2, 7, 2, 18, 12, 8]
    let best : Finset (Finset (Fin 12)) :=
      {({0, 1, 2, 3, 5, 8} : Finset (Fin 12)), ({0, 1, 3, 6, 8, 9} : Finset (Fin 12)),
        ({0, 2, 3, 5, 8, 10} : Finset (Fin 12)), ({0, 3, 6, 8, 9, 10} : Finset (Fin 12)),
        ({ 1, 2, 4, 5, 7, 11 } : Finset (Fin 12)), ({ 1, 4, 6, 7, 9, 11 } : Finset (Fin 12)),
        ({ 2, 4, 5, 7, 10, 11 } : Finset (Fin 12)),
        ({ 4, 6, 7, 9, 10, 11 } : Finset (Fin 12))}
    (∀ k : Fin 6,
        (∀ W : Finset (Fin 12), W.card = k.val + 1 → lo k ≤ boundary W) ∧
          ((((univ : Finset (Fin 12)).powersetCard (k.val + 1)).filter
                (fun W ↦ boundary W = lo k)).card =
            multiplicity k)) ∧
      best.card = 8 ∧
        ∀ W : Finset (Fin 12),
          0 < W.card → W.card ≤ 6 → W.card ≤ boundary W ∧ (boundary W = W.card ↔ W ∈ best) := by
  intro gens image boundary lo multiplicity best
  constructor
  · intro k; obtain ⟨a, b, _⟩ := verify k; constructor
    · intro W hw; change _ ≤ MetaMathlibExt.boundary W; rw [rep];
      exact a W (mem_powersetCard.mpr ⟨subset_univ _, hw⟩)
    · change
        ((sets k).filter (fun W ↦ MetaMathlibExt.boundary W = MetaMathlibExt.lo k)).card = _;
      rw [rep]; exact b
  · refine ⟨by decide, ?_⟩; intro W p h; let k : Fin 6 := ⟨W.card - 1, by omega⟩;
    have hw : W.card = k.val + 1 := by dsimp [k]; omega
    have mem : W ∈ sets k := mem_powersetCard.mpr ⟨subset_univ _, hw⟩
    have l : k.val + 1 ≤ MetaMathlibExt.lo k :=
      (by
    decide +kernel : ∀ i : Fin 6, i.val + 1 ≤ MetaMathlibExt.lo i) k
    change W.card ≤ MetaMathlibExt.boundary W ∧ (MetaMathlibExt.boundary W = W.card ↔ _);
    rw [rep]; exact ⟨hw ▸ le_trans l ((verify k).1 W mem), (verify k).2.2 W mem⟩

end MetaMathlibExt
