/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.RootSymmetry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Outside the root's own six prescribed retention cells, at least one of the row or
column indices moves in an orbit of linear size. Hence the maximum influence saves a full
factor of $n$ over the total budget. -/

@[expose] public section

namespace FourFiveColouring

namespace RootInitialization

open Finset MarkedTriangleIncidence AlternatingSquare RelabelSquares

private theorem fixed {V C : Type*} (p : Equiv.Perm V) (q : Equiv.Perm C)
    (e : Label V C) (hv : ∀ v ∈ e.triangle, p v = v) (h₁ : q e.primary = e.primary)
    (h₂ : q e.secondary = e.secondary) : send p q e = e := by
  classical
  have tri : e.triangle.map p.toEmbedding = e.triangle := by
    rw [map_eq_image]
    exact (image_congr (g := id) hv).trans image_id
  have m := hv e.mark e.inside
  cases e; simp_all [send]

/- The largest single cell influence is at most $96R/n$ for $R$ rooted catalogue rows.
This includes the clamped cells (influence zero), arbitrary colour coincidences among the
other labels, and all orientations of the alternating square. -/
private theorem max_influence {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (e : Label V C) (z : V × C) (hn : 12 ≤ Fintype.card V)
    (hk : Fintype.card V ≤ 2 * Fintype.card C) :
    Fintype.card V * influence e z ≤ 96 * (rows e).card := by
  classical
  obtain ⟨v,i⟩ := z
  have orbit (O : Finset (V × C)) (size : Fintype.card V ≤ 4 * O.card)
      (agree : ∀ y ∈ O, influence e y = influence e (v,i)) :
      Fintype.card V * influence e (v,i) ≤ 96 * (rows e).card := by
    have a := sum_le_sum_of_subset_of_nonneg (subset_univ O)
      (fun z _ _ => Nat.zero_le (influence e z))
    rw [sum_congr rfl agree, sum_const, nsmul_eq_mul] at a
    calc
      _ ≤ (4*O.card) * influence e (v,i) := Nat.mul_le_mul_right _ size
      _ = 4 * (O.card * influence e (v,i)) := Nat.mul_assoc ..
      _ ≤ _ := (Nat.mul_le_mul_left 4 (a.trans (total e))).trans_eq (by ring)
  by_cases hv : v ∈ e.triangle
  · by_cases hi : i ∈ ({e.primary,e.secondary} : Finset C)
    · have emp : ((rows e).filter (fun S => (v,i) ∈ reads e S)) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun S h => (mem_sdiff.mp (mem_filter.mp h).2).2
          (mem_product.mpr ⟨hv, hi⟩)
      simp [influence, emp]
    · let F := (univ : Finset C) \ {e.primary, e.secondary}
      let O := F.image fun j => (v,j)
      apply orbit O
      · have eq : O.card = F.card := card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
        rw [eq, show F.card = _ from card_sdiff_of_subset (subset_univ _),
          card_univ, card_pair e.different]
        omega
      · intro y hy; obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        have out := (mem_sdiff.mp hj).2
        let q := Equiv.swap i j
        have stays (x : C) (hx : x ∈ ({e.primary,e.secondary} : Finset C)) : q x = x :=
          Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ hx)) (fun h => out (h ▸ hx))
        have fix := fixed (Equiv.refl V) q e (fun _ _ => rfl) (stays _ (mem_insert_self ..))
          (stays _ (mem_insert_of_mem (mem_singleton_self _)))
        have h := influence_symm (Equiv.refl V) q e (v,i)
        simpa [fix, q] using h
  · let F := (univ : Finset V) \ e.triangle
    let O := F.image fun u => (u,i)
    apply orbit O
    · have eq : O.card = F.card := card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
      rw [eq, show F.card = _ from card_sdiff_of_subset (subset_univ _), card_univ, e.three]; omega
    · intro y hy; obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      let p := Equiv.swap v u
      have fix := fixed p (Equiv.refl C) e (fun a ha => Equiv.swap_apply_of_ne_of_ne
        (fun h => hv (h ▸ ha)) (fun h => (mem_sdiff.mp hu).2 (h ▸ ha))) rfl rfl
      have h := influence_symm p (Equiv.refl C) e (v,i)
      simpa [fix, p] using h

/-- **Initial number of squares at a root.** If $n>0$ and there are at most $n$ colours, the
unrestricted number of original square rows at any root is at most $L_0n^9$, where
$L_0=16\cdot9^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem rows_bound {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (e : Label V C) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) : (rows e).card ≤ SquareCodegrees.constant * Fintype.card V^9 := by
  have h := SquareCodegrees.pinned_squares univ {e} hk hn (by simp) (by simp)
  simpa only [rows, DuplicateDiagrams.link, singleton_subset_iff, card_singleton,
    SquareCodegrees.exponent,
    ite_true, SquareCodegrees.constant] using h

/-- **Squared influences of an original square count.** For $n\geq12$ and $n/2\leq k\leq n$, the
sum of squared cell influence bounds at any root is at most $2304L_0^2n^{17}$ with
$L_0=16\cdot9^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem sq_budget {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (e : Label V C) (hn : 12 ≤ Fintype.card V)
    (hk₀ : Fintype.card V ≤ 2 * Fintype.card C) (hk₁ : Fintype.card C ≤ Fintype.card V) :
    (∑ z, (influence e z : ℝ)^2) ≤
      2304 * (SquareCodegrees.constant : ℝ)^2 * (Fintype.card V : ℝ)^17 := by
  let n := Fintype.card V
  let R := (rows e).card
  let L := SquareCodegrees.constant
  have row : (R : ℝ) ≤ (L : ℝ)*(n : ℝ)^9 := by exact_mod_cast rows_bound e hk₁ (by omega)
  have max (z : V × C) : (n : ℝ) * influence e z ≤ 96 * (R : ℝ) := by
    exact_mod_cast max_influence e z hn hk₀
  have tot : (∑ z, (influence e z : ℝ)) ≤ (R : ℝ) * 24 := by exact_mod_cast total e
  have pos : 0 < (n : ℝ) := by dsimp [n]; exact_mod_cast (show 0 < Fintype.card V by omega)
  apply le_of_mul_le_mul_left (a := (n : ℝ)) _ pos
  calc
    _ = ∑ z, (n : ℝ) * influence e z * influence e z := by rw [mul_sum]; simp only [sq, mul_assoc]
    _ ≤ ∑ z, (96 * (R : ℝ)) * influence e z := sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_right (max z) (Nat.cast_nonneg _)
    _ ≤ 96 * (R : ℝ) * (R * 24) := by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left tot (by positivity)
    _ ≤ 2304 * ((L : ℝ)*(n : ℝ)^9)^2 := by
      rw [show (96 : ℝ)*R*(R*24) = 2304*(R : ℝ)^2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) row 2) (by norm_num)
    _ = _ := by dsimp [L,n]; ring

end RootInitialization

end FourFiveColouring
