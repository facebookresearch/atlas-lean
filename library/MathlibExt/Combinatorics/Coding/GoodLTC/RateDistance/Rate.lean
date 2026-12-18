/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import MathlibExt.Combinatorics.Coding.GoodLTC.RateDistance.SquareAPI

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rate of the left-right Cayley expander code

Let `S` be a labelled symmetric generating family of size `r` of a finite group `G` and let
`C ⊆ 𝔽₂^r` have dimension `k`. By Lemma 3.3 of Dinur–Evra–Livne–Lubotzky–Mozes, a function on
squares lies in the square code exactly when every edge view lies in `C`: for each left edge
`{g, gen i * g}` the row `j ↦ f [g, i, j]`, and for each right edge `{g, g * gen j}` the column
`i ↦ f [g, i, j]`. The rooted left edge `(g, i)` and the rooted left edge `(gen i * g, invLabel i)`
give the same row, so it suffices to impose the rows with `i < invLabel i`, and likewise for
columns. As `invLabel` is a fixed-point-free involution, there are `r / 2` such labels, hence
`|G| r` edge constraints of codimension `r - k` each, and
$$\#\text{squares} \le \dim(\text{square code}) + \lvert G\rvert\, r\, (r - k).$$
Combined with `|G| r² = 4 · #squares` this gives
`dim(square code) ≥ (4 k / r - 3) · #squares`.

## Main results

* `SymmGen.card_square_le_finrank_add`: `#squares ≤ dim(square code) + |G| r (r - dim C)`.
* `SymmGen.rate_le_finrank_squareCode`: `(4 dim C / r - 3) · #squares ≤ dim(square code)`.

## References

* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929, Lemma 3.3, Remark 3.4 and Proposition 3.5.
-/

namespace MathlibExt.Combinatorics.GoodLTC.SymmGen

open Finset Module

variable {G : Type*} [Group G] {r : ℕ} (S : SymmGen G r)

/-- The *positive labels*: the labels `i` with `i < invLabel i`. Each pair `{i, invLabel i}`
contains exactly one of them. -/
private def PosLabel := {i : Fin r // i < S.invLabel i}

private instance : Fintype S.PosLabel := Subtype.fintype _

/-- Twice the number of positive labels is `r`. -/
private theorem two_mul_card_posLabel : 2 * Fintype.card S.PosLabel = r := by
  classical
  have hcard : Fintype.card S.PosLabel = #{i | i < S.invLabel i} := Fintype.card_subtype _
  have hneg : (univ.filter fun i => ¬ i < S.invLabel i) =
      univ.filter fun i => S.invLabel i < i := by
    ext i
    simp only [mem_filter, mem_univ, true_and, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (S.invLabel_ne i), le_of_lt⟩
  have hbij : #{i | S.invLabel i < i} = #{i | i < S.invLabel i} := by
    refine card_nbij' S.invLabel S.invLabel ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [S.invLabel_invLabel]
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) fun i => i < S.invLabel i
  rw [hneg, hbij, card_univ, Fintype.card_fin] at this
  omega

/-- Either `i` or `invLabel i` is a positive label. -/
private theorem lt_invLabel_or_invLabel_lt (i : Fin r) :
    i < S.invLabel i ∨ S.invLabel i < S.invLabel (S.invLabel i) := by
  rw [S.invLabel_invLabel]
  exact lt_or_gt_of_ne (S.invLabel_ne i).symm

/-- The row `i` of the local view at `g`, `f ↦ (j ↦ f [g, i, j])`, as a linear map. -/
private def rowMap (g : G) (i : Fin r) : (S.Square → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
  LinearMap.pi fun j => LinearMap.proj (S.mkSquare g i j)

/-- The column `j` of the local view at `g`, `f ↦ (i ↦ f [g, i, j])`, as a linear map. -/
private def colMap (g : G) (j : Fin r) : (S.Square → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
  LinearMap.pi fun i => LinearMap.proj (S.mkSquare g i j)

private theorem rowMap_apply (g : G) (i : Fin r) (f : S.Square → ZMod 2) :
    S.rowMap g i f = S.localView f g i :=
  rfl

private theorem colMap_apply (g : G) (j : Fin r) (f : S.Square → ZMod 2) :
    S.colMap g j f = fun i => S.localView f g i j :=
  rfl

/-- **Edge constraints.** For each vertex `g` and positive label `i`, the classes modulo `C` of
the row `i` and of the column `i` of the local view of `f` at `g`. -/
private def constraintMap (C : Submodule (ZMod 2) (Fin r → ZMod 2)) :
    (S.Square → ZMod 2) →ₗ[ZMod 2]
      (G × S.PosLabel → (Fin r → ZMod 2) ⧸ C) × (G × S.PosLabel → (Fin r → ZMod 2) ⧸ C) :=
  LinearMap.prod (LinearMap.pi fun p => C.mkQ ∘ₗ S.rowMap p.1 p.2.1)
    (LinearMap.pi fun p => C.mkQ ∘ₗ S.colMap p.1 p.2.1)

/-- A function on squares whose rows and columns with positive labels lie in `C` at every vertex
lies in the square code: the row `i` at `g` is the row `invLabel i` at `gen i * g`, and the column
`j` at `g` is the column `invLabel j` at `g * gen j`. -/
private theorem ker_constraintMap_le (C : Submodule (ZMod 2) (Fin r → ZMod 2)) :
    LinearMap.ker (S.constraintMap C) ≤ S.squareCode C := by
  intro f hf
  rw [LinearMap.mem_ker] at hf
  have hrow : ∀ p : G × S.PosLabel, S.rowMap p.1 p.2.1 f ∈ C := fun p => by
    have := congrFun (congrArg Prod.fst hf) p
    simpa [constraintMap, Submodule.Quotient.mk_eq_zero] using this
  have hcol : ∀ p : G × S.PosLabel, S.colMap p.1 p.2.1 f ∈ C := fun p => by
    have := congrFun (congrArg Prod.snd hf) p
    simpa [constraintMap, Submodule.Quotient.mk_eq_zero] using this
  intro g
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases S.lt_invLabel_or_invLabel_lt i with h | h
    · exact hrow (g, ⟨i, h⟩)
    · have := hrow (S.gen i * g, ⟨S.invLabel i, h⟩)
      rw [rowMap_apply] at this
      convert this using 1
      ext j
      simp
  · rcases S.lt_invLabel_or_invLabel_lt j with h | h
    · exact hcol (g, ⟨j, h⟩)
    · have := hcol (g * S.gen j, ⟨S.invLabel j, h⟩)
      rw [colMap_apply] at this
      convert this using 1
      ext i
      simp

variable [Fintype G]

/-- **Counting the constraints of the left-right Cayley expander code.** Let $G$ be a finite group,
$(g_i)_{i < r}$ a labelled symmetric generating family of $G$, $C \subseteq \mathbb{F}_2^r$ a
linear code, $C'$ the left-right Cayley expander code of $C$ and $N$ the number of squares of the
left-right Cayley complex. Then $N \le \dim C' + |G|\, r\, (r - \dim C)$. -/
theorem card_square_le_finrank_add (C : Submodule (ZMod 2) (Fin r → ZMod 2)) :
    Fintype.card S.Square ≤
      finrank (ZMod 2) (S.squareCode C) + Fintype.card G * r * (r - finrank (ZMod 2) C) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (S.constraintMap C)
  rw [finrank_fintype_fun_eq_card] at h1
  have h2 := Submodule.finrank_le (LinearMap.range (S.constraintMap C))
  have h3 := Submodule.finrank_mono (S.ker_constraintMap_le C)
  have hq : finrank (ZMod 2) ((Fin r → ZMod 2) ⧸ C) = r - finrank (ZMod 2) C := by
    have := Submodule.finrank_quotient_add_finrank C
    rw [finrank_fin_fun] at this
    omega
  rw [finrank_prod, finrank_pi_fintype] at h2
  simp only [hq, sum_const, card_univ, Fintype.card_prod, smul_eq_mul] at h2
  have h4 := S.two_mul_card_posLabel
  have : Fintype.card G * Fintype.card S.PosLabel * (r - finrank (ZMod 2) C) +
      Fintype.card G * Fintype.card S.PosLabel * (r - finrank (ZMod 2) C) =
      Fintype.card G * r * (r - finrank (ZMod 2) C) := by
    calc _ = Fintype.card G * (2 * Fintype.card S.PosLabel) * (r - finrank (ZMod 2) C) := by
          ring
      _ = _ := by rw [h4]
  omega

/-- **Rate of the left-right Cayley expander code.** Let $G$ be a finite group, $(g_i)_{i < r}$ a
labelled symmetric generating family of $G$, $C \subseteq \mathbb{F}_2^r$ a linear code, $C'$ the
left-right Cayley expander code of $C$ and $N$ the number of squares of the left-right Cayley
complex. Then $(4 \dim C / r - 3)\, N \le \dim C'$. -/
theorem rate_le_finrank_squareCode (C : Submodule (ZMod 2) (Fin r → ZMod 2)) :
    (4 * (finrank (ZMod 2) C : ℝ) / r - 3) * Fintype.card S.Square ≤
      finrank (ZMod 2) (S.squareCode C) := by
  have h1 := S.card_square_le_finrank_add C
  have h2 := S.card_mul_sq_eq_four_mul_card_square
  have hk : finrank (ZMod 2) C ≤ r := by
    simpa using Submodule.finrank_le C
  have h1' : (Fintype.card S.Square : ℝ) ≤ finrank (ZMod 2) (S.squareCode C) +
      Fintype.card G * r * (r - finrank (ZMod 2) C) := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    push_cast [Nat.cast_sub hk] at this
    exact this
  have h2' : (Fintype.card G : ℝ) * r ^ 2 = 4 * Fintype.card S.Square := by exact_mod_cast h2
  have hk' : (finrank (ZMod 2) C : ℝ) ≤ r := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp only [CharP.cast_eq_zero, div_zero, zero_sub]
    have : (0 : ℝ) ≤ Fintype.card S.Square := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ finrank (ZMod 2) (S.squareCode C) := Nat.cast_nonneg _
    nlinarith
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  -- `(4 k / r - 3) Q = Q - (r - k) (4 Q / r)` and `|G| r ≤ 4 Q / r`
  have key : (4 * (finrank (ZMod 2) C : ℝ) / r - 3) * Fintype.card S.Square =
      Fintype.card S.Square - (r - finrank (ZMod 2) C) * (4 * Fintype.card S.Square / r) := by
    field_simp
    ring
  have hb : (Fintype.card G : ℝ) * r ≤ 4 * Fintype.card S.Square / r := by
    rw [le_div_iff₀ hr']
    nlinarith
  have : (r - finrank (ZMod 2) C : ℝ) * (Fintype.card G * r) ≤
      (r - finrank (ZMod 2) C) * (4 * Fintype.card S.Square / r) :=
    mul_le_mul_of_nonneg_left hb (by linarith)
  rw [key]
  nlinarith

end MathlibExt.Combinatorics.GoodLTC.SymmGen

end
