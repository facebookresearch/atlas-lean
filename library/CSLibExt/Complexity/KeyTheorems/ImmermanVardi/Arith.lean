/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Definable
public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Arith.Bits

/-!
# Immerman-Vardi: arithmetic and the machine input in FO + LFP

On ordered graphs with `n` vertices, a `d`-tuple of vertices stands for the number below `n ^ d`
with those base-`n` digits (`tupleVal`). This file shows that comparisons of such numbers, adding
a constant, the largest value `n ^ d - 1`, the number of vertices, the length of the machine
input `inputWord G` and its bits (counted from the end) are all FO + LFP definable.

The statements `length_inputWord`, `isDef_card_ge`, `isDef_card_eq`, `isDef_val_eq_const`,
`isDef_tupleVal_eq_const` and `isDef_tupleVal_add_const` are proved in the modules under `Arith/`
imported here, because the later constructions there use them; the remaining statements are
proved below.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

variable {k d : ℕ}

theorem isDef_tupleVal_lt (σ τ : Fin d → Fin k) :
    IsDef k fun _ v => tupleVal (v ∘ σ) < tupleVal (v ∘ τ) := by
  induction d with
  | zero => exact (isDef_false k).congr fun _ _ v => by simp [tupleVal_zero_dim]
  | succ d ih =>
    refine ((ih (fun i => σ i.succ) (fun i => τ i.succ)).or
      ((isDef_tupleVal_eq (fun i => σ i.succ) (fun i => τ i.succ)).and
        (isDef_lt (σ 0) (τ 0)))).congr fun G _ v => ?_
    rw [tupleVal_comp_succ v σ, tupleVal_comp_succ v τ,
      digit_lt_iff (v (σ 0)).isLt (v (τ 0)).isLt]
    rfl

theorem isDef_tupleVal_eq_max (σ : Fin d → Fin k) :
    IsDef k fun G v => tupleVal (v ∘ σ) + 1 = G.1 ^ d := by
  induction d with
  | zero => exact (isDef_true k).congr fun _ _ v => by simp [tupleVal_zero_dim]
  | succ d ih =>
    refine ((isDef_isMax (σ 0)).and (ih fun i => σ i.succ)).congr fun G _ v => ?_
    rw [tupleVal_comp_succ v σ, pow_succ', digit_max_iff (v (σ 0)).isLt]

theorem isDef_tupleVal_eq_length_inputWord (σ : Fin d → Fin k) :
    IsDef k fun G v => tupleVal (v ∘ σ) = (inputWord G).length := by
  have h := isDef_exists_tuple 3
    ((isDef_tupleVal_mul_add 1 0 (Fin.castAdd k) (Fin.natAdd 3 ∘ σ)).and
      ((isDef_val_eq_mul_size_add (Fin.castAdd k 0) 6 3).and
        ((isDef_val_eq_const (Fin.castAdd k 1) 0).and
          (isDef_val_eq_const (Fin.castAdd k 2) 9))))
  have hinv : TableInvariant fun G v => tupleVal (v ∘ σ) = (inputWord G).length := by
    intro G G' v v' hn hT hv h
    rw [← inputWord_congr hn hT, ← tupleVal_congr (v ∘ σ) (v' ∘ σ) hn fun i => hv (σ i)]
    exact h
  refine isDef_of_eventually 64 hinv h fun G v hn => ?_
  rw [length_inputWord]
  simp only [Fin.append_comp_castAdd, append_comp_natAdd, Fin.append_left]
  have hs := size_bound hn
  have hb := cube_bound (x := 6 * G.1.size + 3) hn hs
  constructor
  · intro h
    obtain ⟨w, hw⟩ := exists_tupleVal_eq (n := G.1) (by omega) (d := 3)
      (N := 6 * G.1.size + 3 + 9 * (G.1 * G.1)) hb
    have := (tupleVal_three_eq_iff w _ 9 hs).1 hw
    exact ⟨w, by omega, this.1, this.2.1, this.2.2⟩
  · rintro ⟨w, h1, h2, h3, h4⟩
    have := (tupleVal_three_eq_iff w _ 9 hs).2 ⟨h2, h3, h4⟩
    omega

theorem isDef_inputWord_reverse_getElem? (σ : Fin d → Fin k) (b : Bool) :
    IsDef k fun G v => (inputWord G).reverse[tupleVal (v ∘ σ)]? = some b := by
  have h := isDef_exists_tuple 3 (isDef_fintype_or (ι := Bool) fun e =>
    (isDef_encBit (Fin.castAdd k) e).and
      (((isDef_tupleVal_mul_add 3 0 (Fin.castAdd k) (Fin.natAdd 3 ∘ σ)).and
        (isDef_const _ (b = false))).or
        (((isDef_tupleVal_mul_add 3 1 (Fin.castAdd k) (Fin.natAdd 3 ∘ σ)).and
          (isDef_const _ (b = e))).or
          ((isDef_tupleVal_mul_add 3 2 (Fin.castAdd k) (Fin.natAdd 3 ∘ σ)).and
            (isDef_const _ (b = true))))))
  have hinv : TableInvariant fun G v =>
      (inputWord G).reverse[tupleVal (v ∘ σ)]? = some b := by
    intro G G' v v' hn hT hv h
    rw [← inputWord_congr hn hT, ← tupleVal_congr (v ∘ σ) (v' ∘ σ) hn fun i => hv (σ i)]
    exact h
  refine isDef_of_eventually 64 hinv h fun G v hn => ?_
  rw [inputWord_reverse_getElem?_iff]
  simp only [Fin.append_comp_castAdd, append_comp_natAdd]
  constructor
  · rintro ⟨q, e, he, h⟩
    have hq := (List.getElem?_eq_some_iff.1 he).1
    rw [List.length_reverse, length_encodedGraph] at hq
    have hb := cube_bound (x := 2 * G.1.size + 1) hn (by have := size_bound hn; omega)
    obtain ⟨w, hw⟩ := exists_tupleVal_eq (n := G.1) (by omega) (d := 3) (N := q) (by omega)
    refine ⟨w, e, by rw [hw]; exact he, ?_⟩
    rw [hw]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)
  · rintro ⟨w, e, he, h⟩
    refine ⟨tupleVal w, e, he, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)

theorem isDef_small (c : ℕ) (Q : List Bool → Prop) :
    IsDef 0 fun G _ => G.1 = c ∧ Q (canonTable G) := by
  refine isDef_card_eq_and (P := fun G _ => Q (canonTable G)) ?_ c
  intro G G' _ _ _ hT _ h
  rwa [← hT]

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi
