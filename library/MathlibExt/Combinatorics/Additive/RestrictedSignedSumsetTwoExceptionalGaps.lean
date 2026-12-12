/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Chain
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetWitnessCount

/-! # Fourfold signed sums with two exceptional gaps

A certificate lists thirteen positive signed sums in increasing order. Negating them
then gives thirteen more. The two exceptional gap positions and the side of `2 * a 0`
on which each lies determine which list works. In a row name `p`, `m`, and `o` denote
coefficients +1, −1, and 0, respectively, from the smallest input to the largest.
-/

namespace MetaMathlibExt

private inductive Row where
  | mmmop | mmopp | mmpop | mmppo | mompp | mopmp | moppm | moppp
  | mpmop | mpmpo | mpomp | mpopm | mpopp | mppmo | mppop | mpppo
  | ommpp | ompmp | omppm | omppp | opmmp | opmpp | opppp | pmmop
  | pmmpo | pmopp | pmpop | pmppo | pompp | popmp | poppm | poppp
  | ppmop | ppmpo | ppomp | ppopm | pppmo | pppom | pppop | ppppo

private def Row.coeffs : Row → Fin 5 → ℤ
  | .mmmop => ![-1, -1, -1, 0, 1]
  | .mmopp => ![-1, -1, 0, 1, 1]
  | .mmpop => ![-1, -1, 1, 0, 1]
  | .mmppo => ![-1, -1, 1, 1, 0]
  | .mompp => ![-1, 0, -1, 1, 1]
  | .mopmp => ![-1, 0, 1, -1, 1]
  | .moppm => ![-1, 0, 1, 1, -1]
  | .moppp => ![-1, 0, 1, 1, 1]
  | .mpmop => ![-1, 1, -1, 0, 1]
  | .mpmpo => ![-1, 1, -1, 1, 0]
  | .mpomp => ![-1, 1, 0, -1, 1]
  | .mpopm => ![-1, 1, 0, 1, -1]
  | .mpopp => ![-1, 1, 0, 1, 1]
  | .mppmo => ![-1, 1, 1, -1, 0]
  | .mppop => ![-1, 1, 1, 0, 1]
  | .mpppo => ![-1, 1, 1, 1, 0]
  | .ommpp => ![0, -1, -1, 1, 1]
  | .ompmp => ![0, -1, 1, -1, 1]
  | .omppm => ![0, -1, 1, 1, -1]
  | .omppp => ![0, -1, 1, 1, 1]
  | .opmmp => ![0, 1, -1, -1, 1]
  | .opmpp => ![0, 1, -1, 1, 1]
  | .opppp => ![0, 1, 1, 1, 1]
  | .pmmop => ![1, -1, -1, 0, 1]
  | .pmmpo => ![1, -1, -1, 1, 0]
  | .pmopp => ![1, -1, 0, 1, 1]
  | .pmpop => ![1, -1, 1, 0, 1]
  | .pmppo => ![1, -1, 1, 1, 0]
  | .pompp => ![1, 0, -1, 1, 1]
  | .popmp => ![1, 0, 1, -1, 1]
  | .poppm => ![1, 0, 1, 1, -1]
  | .poppp => ![1, 0, 1, 1, 1]
  | .ppmop => ![1, 1, -1, 0, 1]
  | .ppmpo => ![1, 1, -1, 1, 0]
  | .ppomp => ![1, 1, 0, -1, 1]
  | .ppopm => ![1, 1, 0, 1, -1]
  | .pppmo => ![1, 1, 1, -1, 0]
  | .pppom => ![1, 1, 1, 0, -1]
  | .pppop => ![1, 1, 1, 0, 1]
  | .ppppo => ![1, 1, 1, 1, 0]

private def Row.eval (a : Fin 5 → ℤ) (r : Row) : ℤ := ∑ i, r.coeffs i * a i

private theorem row_mem (a : Fin 5 → ℤ) (ha : StrictMono a) (r : Row) :
    r.eval a ∈ restrictedSignedSumset 4 (orderedFinset a) := by
  apply mem_restrictedSignedSumset_of_fin_coefficients ha.injective r.coeffs
  · cases r <;> decide
  · cases r <;> decide

private theorem chain_bound (a : Fin 5 → ℤ) (ha : StrictMono a) (rs : List Row)
    (hlen : rs.length = 13) (hc : (0 :: rs.map (Row.eval a)).IsChain (· < ·)) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  obtain ⟨hpos, hsorted⟩ := List.pairwise_cons.mp hc.pairwise
  have hmem : ∀ x ∈ rs.map (Row.eval a), x ∈ restrictedSignedSumset 4 (orderedFinset a) := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact row_mem a ha r
  have hcard := card_restrictedSignedSumset_ge_twice_length (hsorted.imp (fun h => ne_of_lt h))
    hpos hmem
  simp only [List.length_map, hlen, Nat.reduceMul] at hcard
  exact_mod_cast hcard

-- Adding the four neighbors explicitly keeps each subsequent check linear in the input.
private def Ordered (a : Fin 5 → ℤ) : Prop :=
  a 0 < a 1 ∧ a 1 < a 2 ∧ a 2 < a 3 ∧ a 3 < a 4

local macro "certify_chain" : tactic => `(tactic|
  (simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.IsChain.singleton,
      and_true, Row.eval, Row.coeffs, Fin.sum_univ_five]
   norm_num
   repeat' apply And.intro
   all_goals omega))

private theorem gaps01 (a : Fin 5 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hs : Ordered a)
    (g0 : a 1 - a 0 ≠ 2 * a 0)
    (g1 : a 2 - a 1 ≠ 2 * a 0)
    (g2 : a 3 - a 2 = 2 * a 0)
    (g3 : a 4 - a 3 = 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  obtain ⟨ha01, ha12, ha23, ha34⟩ := hs
  rcases lt_or_gt_of_ne g0 with h | h <;> rcases lt_or_gt_of_ne g1 with h' | h'
  · apply chain_bound a ha
      [.ppopm, .poppm, .mpmpo, .mopmp, .mmppo, .popmp, .mmpop,
       .mompp, .mmopp, .pompp, .opmpp, .mpopp, .moppp] rfl
    certify_chain
  · apply chain_bound a ha
      [.omppm, .moppm, .poppm, .ompmp, .mopmp, .popmp, .ommpp,
       .mompp, .mmpop, .mmopp, .mppop, .mpopp, .omppp] rfl
    certify_chain
  · apply chain_bound a ha
      [.mpopm, .moppm, .ppopm, .poppm, .mpmpo, .mopmp, .mmppo,
       .popmp, .mmpop, .mompp, .mmopp, .pompp, .pmopp] rfl
    certify_chain
  · apply chain_bound a ha
      [.mpopm, .ppopm, .moppm, .poppm, .mopmp, .popmp, .mmppo,
       .mmpop, .mmopp, .pmopp, .mpppo, .mppop, .mpopp] rfl
    certify_chain

private theorem gaps02 (a : Fin 5 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hs : Ordered a)
    (g0 : a 1 - a 0 ≠ 2 * a 0)
    (g1 : a 2 - a 1 = 2 * a 0)
    (g2 : a 3 - a 2 ≠ 2 * a 0)
    (g3 : a 4 - a 3 = 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  obtain ⟨ha01, ha12, ha23, ha34⟩ := hs
  rcases lt_or_gt_of_ne g0 with h | h <;> rcases lt_or_gt_of_ne g2 with h' | h'
  · apply chain_bound a ha
      [.moppm, .mpmpo, .mpomp, .mpmop, .mopmp, .mmppo, .mompp,
       .mmpop, .mmopp, .opmpp, .pmopp, .mpopp, .omppp] rfl
    certify_chain
  · apply chain_bound a ha
      [.moppm, .mpomp, .ompmp, .mopmp, .mpmop, .mmppo, .ommpp,
       .mompp, .mmopp, .opmpp, .pmopp, .mpopp, .omppp] rfl
    certify_chain
  · apply chain_bound a ha
      [.mpopm, .mppmo, .moppm, .mpmpo, .mpomp, .mpmop, .mopmp,
       .mmppo, .mompp, .mmpop, .mmopp, .pmpop, .pmopp] rfl
    certify_chain
  · apply chain_bound a ha
      [.mpopm, .moppm, .mpomp, .mpmpo, .mpmop, .mmppo, .mmpop,
       .mompp, .mmopp, .pmopp, .opmpp, .omppp, .mpopp] rfl
    certify_chain

private theorem gaps03 (a : Fin 5 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hs : Ordered a)
    (g0 : a 1 - a 0 ≠ 2 * a 0)
    (g1 : a 2 - a 1 = 2 * a 0)
    (g2 : a 3 - a 2 = 2 * a 0)
    (g3 : a 4 - a 3 ≠ 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  obtain ⟨ha01, ha12, ha23, ha34⟩ := hs
  rcases lt_or_gt_of_ne g0 with h | h <;> rcases lt_or_gt_of_ne g3 with h' | h'
  · apply chain_bound a ha
      [.omppm, .moppm, .mpmpo, .mopmp, .ppmpo, .popmp, .mmppo,
       .mmpop, .pmppo, .mmopp, .opmpp, .mppop, .ppppo] rfl
    certify_chain
  · apply chain_bound a ha
      [.opmmp, .mmmop, .mpomp, .ompmp, .mopmp, .popmp, .ommpp,
       .mmpop, .mmopp, .opmpp, .mppop, .mpopp, .omppp] rfl
    certify_chain
  · apply chain_bound a ha
      [.mppmo, .mpopm, .pppmo, .moppm, .mpmpo, .mopmp, .ppmpo,
       .popmp, .mmppo, .mmpop, .pmppo, .mmopp, .pmopp] rfl
    certify_chain
  · apply chain_bound a ha
      [.mppmo, .pppmo, .mpmpo, .mpomp, .mopmp, .popmp, .mmpop,
       .mmopp, .pmopp, .opmpp, .mppop, .mpopp, .moppp] rfl
    certify_chain

private theorem gaps12 (a : Fin 5 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hs : Ordered a)
    (g0 : a 1 - a 0 = 2 * a 0)
    (g1 : a 2 - a 1 ≠ 2 * a 0)
    (g2 : a 3 - a 2 ≠ 2 * a 0)
    (g3 : a 4 - a 3 = 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  obtain ⟨ha01, ha12, ha23, ha34⟩ := hs
  rcases lt_or_gt_of_ne g1 with h | h <;> rcases lt_or_gt_of_ne g2 with h' | h'
  · apply chain_bound a ha
      [.moppm, .ppopm, .mpmpo, .mpomp, .mopmp, .ppomp, .popmp,
       .pmpop, .pmopp, .mpppo, .mppop, .mpopp, .moppp] rfl
    certify_chain
  · apply chain_bound a ha
      [.moppm, .ppopm, .ompmp, .mpomp, .mopmp, .ppomp, .mpmop,
       .ommpp, .mompp, .mmopp, .pompp, .pmopp, .opmpp] rfl
    certify_chain
  · apply chain_bound a ha
      [.mppmo, .ppopm, .mpmpo, .mpomp, .mpmop, .ppomp, .mopmp,
       .mmppo, .mmpop, .mmopp, .pmpop, .pmopp, .mpppo] rfl
    certify_chain
  · apply chain_bound a ha
      [.omppm, .moppm, .ompmp, .mopmp, .popmp, .mmppo, .mmpop,
       .pmpop, .mpppo, .mppop, .pppop, .mpopp, .omppp] rfl
    certify_chain

private theorem gaps13 (a : Fin 5 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hs : Ordered a)
    (g0 : a 1 - a 0 = 2 * a 0)
    (g1 : a 2 - a 1 ≠ 2 * a 0)
    (g2 : a 3 - a 2 = 2 * a 0)
    (g3 : a 4 - a 3 ≠ 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  obtain ⟨ha01, ha12, ha23, ha34⟩ := hs
  rcases lt_or_gt_of_ne g1 with h | h <;> rcases lt_or_gt_of_ne g3 with h' | h'
  · apply chain_bound a ha
      [.pmmop, .ompmp, .mpomp, .mopmp, .mpmop, .ommpp, .mmpop,
       .mompp, .mmopp, .pompp, .pmopp, .mpppo, .mppop] rfl
    certify_chain
  · apply chain_bound a ha
      [.mmmop, .opmmp, .pmmop, .ompmp, .mpomp, .mopmp, .mpmop,
       .ommpp, .mmpop, .mompp, .mmopp, .pompp, .pmopp] rfl
    certify_chain
  · apply chain_bound a ha
      [.mpopm, .pppmo, .mpomp, .mpmpo, .mpmop, .ppmpo, .ppmop,
       .ommpp, .mmppo, .mmpop, .pmppo, .mmopp, .pmopp] rfl
    certify_chain
  · apply chain_bound a ha
      [.mmmop, .pmmop, .mpomp, .ompmp, .mopmp, .ommpp, .mompp,
       .mmpop, .mmopp, .pmopp, .mppop, .mpopp, .omppp] rfl
    certify_chain

private theorem gaps23 (a : Fin 5 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hs : Ordered a)
    (g0 : a 1 - a 0 = 2 * a 0)
    (g1 : a 2 - a 1 = 2 * a 0)
    (g2 : a 3 - a 2 ≠ 2 * a 0)
    (g3 : a 4 - a 3 ≠ 2 * a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  obtain ⟨ha01, ha12, ha23, ha34⟩ := hs
  rcases lt_or_gt_of_ne g2 with h | h <;> rcases lt_or_gt_of_ne g3 with h' | h'
  · apply chain_bound a ha
      [.mpopm, .pppom, .moppm, .mopmp, .ppmop, .mmppo, .mmpop,
       .mmopp, .pmpop, .opmpp, .mpppo, .mppop, .mpopp] rfl
    certify_chain
  · apply chain_bound a ha
      [.opmmp, .pmmop, .mpomp, .mpmop, .mopmp, .ppmop, .mompp,
       .mmpop, .mmopp, .pmpop, .opmpp, .mppop, .mpopp] rfl
    certify_chain
  · apply chain_bound a ha
      [.pmmpo, .pmmop, .mpmpo, .mpmop, .ppmpo, .ppmop, .mmppo,
       .mmpop, .pmppo, .pmpop, .mpppo, .mppop, .ppppo] rfl
    certify_chain
  · apply chain_bound a ha
      [.opmmp, .mmmop, .pmmop, .mpmop, .ppmop, .ommpp, .mompp,
       .mmopp, .opmpp, .mpopp, .moppp, .poppp, .opppp] rfl
    certify_chain

/-- **Restricted signed fourfold sumsets when exactly two gaps differ from twice the least
element.** Let $a_1 < a_2 < a_3 < a_4 < a_5$ be integers with $a_1 > 0$, let
$A = \{a_1, \ldots, a_5\}$ and let $4^{\wedge}_{\pm} A$ be the restricted signed sumset of $A$. If
exactly two of the four gaps $a_{i+1} - a_i$ ($1 \le i \le 4$) differ from $2a_1$, then
$|4^{\wedge}_{\pm} A| \ge 26$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Lemma 4. -/
public theorem card_restrictedSignedSumset_four_ge_of_two_exceptional_gaps
    (a : Fin 5 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hgaps : (Finset.univ.filter fun i : Fin 4 =>
      a i.succ - a i.castSucc ≠ 2 * a 0).card = 2) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have hs : Ordered a := ⟨ha (by decide), ha (by decide), ha (by decide), ha (by decide)⟩
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_four] at hgaps
  by_cases g0 : a 1 - a 0 = 2 * a 0
  all_goals by_cases g1 : a 2 - a 1 = 2 * a 0
  all_goals by_cases g2 : a 3 - a 2 = 2 * a 0
  all_goals by_cases g3 : a 4 - a 3 = 2 * a 0
  all_goals first
    | exact gaps01 a ha hpos hs (by assumption) (by assumption) g2 g3
    | exact gaps02 a ha hpos hs (by assumption) g1 (by assumption) g3
    | exact gaps03 a ha hpos hs (by assumption) g1 g2 (by assumption)
    | exact gaps12 a ha hpos hs g0 (by assumption) (by assumption) g3
    | exact gaps13 a ha hpos hs g0 (by assumption) g2 (by assumption)
    | exact gaps23 a ha hpos hs g0 g1 (by assumption) (by assumption)
    | exfalso
      change ((if a 1 - a 0 ≠ 2 * a 0 then 1 else 0) +
        (if a 2 - a 1 ≠ 2 * a 0 then 1 else 0) +
        (if a 3 - a 2 ≠ 2 * a 0 then 1 else 0) +
        (if a 4 - a 3 ≠ 2 * a 0 then 1 else 0) : ℕ) = 2 at hgaps
      simp [*] at hgaps

end MetaMathlibExt
