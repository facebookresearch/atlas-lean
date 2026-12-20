/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Stereoisomer counts of the open-chain aldoses

`aldose_stereoisomer_counts` proves the counts of chirality centres, stereoisomers and D,L pairs
of the open-chain aldoses with three to six carbons, following McMurry's *Organic Chemistry*
(OpenStax, 2023), §§25.3–25.4. The theorem keeps the full name of the wanted statement that this
module proves, so the page that links it is unchanged.
-/

namespace WantedExt.Biology.AldoseStereoisomerCount

section Proof

/-- The internal carbons `1, …, n + 1` of a chain of `n + 3` carbons, numbered from zero, are
`n + 1` in number. -/
private theorem card_centre (n : ℕ) :
    Fintype.card {i : Fin (n + 3) // 0 < i.val ∧ i.val < n + 2} = n + 1 := by
  rw [← Fintype.card_fin (n + 1)]
  refine Fintype.card_congr
    { toFun := fun i => ⟨i.1.val - 1, by omega⟩
      invFun := fun j => ⟨⟨j.val + 1, by omega⟩, by simp, by simp⟩
      left_inv := fun i => by
        ext
        simp only
        omega
      right_inv := fun j => by
        ext
        simp }

/-- Functions to `Bool` that are `true` at a given point are half of all such functions. -/
private theorem two_mul_card_apply_eq_true {C : Type*} [Fintype C] [DecidableEq C] (c : C) :
    2 * Fintype.card {d : C → Bool // d c = true} = 2 ^ Fintype.card C := by
  have hneg : Fintype.card {d : C → Bool // d c = true} =
      Fintype.card {d : C → Bool // ¬ d c = true} :=
    Fintype.card_congr
      { toFun := fun d => ⟨fun i => !d.1 i, by simp [d.2]⟩
        invFun := fun d => ⟨fun i => !d.1 i, by simpa using d.2⟩
        left_inv := fun d => by ext; simp
        right_inv := fun d => by ext; simp }
  have htot := Fintype.card_subtype_compl (fun d : C → Bool => d c = true)
  rw [Fintype.card_fun, Fintype.card_bool] at htot
  have hle : Fintype.card {d : C → Bool // d c = true} ≤ 2 ^ Fintype.card C := by
    rw [← Fintype.card_bool, ← Fintype.card_fun]
    exact Fintype.card_subtype_le _
  omega

end Proof

/-- The open-chain aldoses with `k + 3` carbons, for `k : Fin 4`, are the aldotrioses,
aldotetroses, aldopentoses, and aldohexoses. In a standard Fischer projection, carbon
positions are indexed from zero, with the aldehyde at the top and the terminal `CH₂OH` at
the bottom. The chirality centres are exactly the internal carbons. A stereoisomer is
specified by the side of each internal hydroxyl group (`true` for right, `false` for left;
hydrogen is on the other side). At the centre farthest from the aldehyde, right is the R
configuration of D-glyceraldehyde, making the sugar D; left makes it L. A D,L pair has D
first and L second, with opposite configurations at every centre.

There are `k + 1` chirality centres, `2 ^ (k + 1)` stereoisomers, and `2 ^ k` D,L pairs,
giving respectively `(1, 2, 1)`, `(2, 4, 2)`, `(3, 8, 4)`, and `(4, 16, 8)`. Each D sugar
and each L sugar has exactly one partner in these pairs. Ketoses and cyclic forms are
excluded.

Source: J. McMurry, *Organic Chemistry*, OpenStax (2023), §25.3, “D, L Sugars”,
https://openstax.org/books/organic-chemistry/pages/25-3-d-l-sugars, and §25.4,
“Configurations of the Aldoses”, Fig. 25.4 and the Fischer projection construction,
https://openstax.org/books/organic-chemistry/pages/25-4-configurations-of-the-aldoses. -/
public theorem aldose_stereoisomer_counts (k : Fin 4) :
    let Centre := {i : Fin (k.val + 3) // 0 < i.val ∧ i.val < k.val + 2}
    let Configuration := Centre → Bool
    let farthest : Centre :=
      ⟨⟨k.val + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩,
        Nat.zero_lt_succ _, Nat.lt_succ_self _⟩
    let IsPair : Configuration × Configuration → Prop := fun (d, l) =>
      d farthest = true ∧ l farthest = false ∧ ∀ i, l i = !(d i)
    Fintype.card Centre = k.val + 1 ∧
      Fintype.card Configuration = 2 ^ (k.val + 1) ∧
      Fintype.card {p // IsPair p} = 2 ^ k.val ∧
      (∀ d, d farthest = true → ∃! l, IsPair (d, l)) ∧
      (∀ l, l farthest = false → ∃! d, IsPair (d, l)) := by
  intro Centre Configuration farthest IsPair
  have hC : Fintype.card Centre = k.val + 1 := card_centre k.val
  have hpair :
      Fintype.card {p // IsPair p} = Fintype.card {d : Configuration // d farthest = true} :=
    Fintype.card_congr
      { toFun := fun p => ⟨p.1.1, p.2.1⟩
        invFun := fun d => ⟨(d.1, fun i => !d.1 i), d.2, by simp [d.2], fun i => rfl⟩
        left_inv := fun p => by
          obtain ⟨⟨d, l⟩, hd, hl, hdl⟩ := p
          ext
          · rfl
          · exact (hdl _).symm
        right_inv := fun d => rfl }
  have hhalf := two_mul_card_apply_eq_true (C := Centre) farthest
  rw [hC] at hhalf
  refine ⟨hC, by rw [Fintype.card_fun, Fintype.card_bool, hC], ?_, ?_, ?_⟩
  · rw [hpair]
    rw [pow_succ, mul_comm (2 ^ k.val) 2] at hhalf
    exact Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two hhalf
  · intro d hd
    refine ⟨fun i => !d i, ⟨hd, by simp [hd], fun i => rfl⟩, fun l hl => ?_⟩
    funext i
    exact hl.2.2 i
  · intro l hl
    refine ⟨fun i => !l i, ⟨by simp [hl], hl, fun i => by simp⟩, fun d hd => ?_⟩
    funext i
    rw [hd.2.2 i, Bool.not_not]

end WantedExt.Biology.AldoseStereoisomerCount
