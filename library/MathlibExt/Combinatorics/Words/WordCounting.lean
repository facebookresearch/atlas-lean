/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Counting words of a fixed length

Counting arguments for the words `Fin n → α` of length `n` over a finite alphabet `α`: sums and
averages over all words of a function of the letters at the positions of an embedding
`Fin p ↪ Fin n`, the number of words with two equal blocks at different starts, and the
number of distinct values of a sequence that is monotone on `{0, …, m}`.
-/

namespace MetaMathlibExt.WordCounting

@[expose] public section

open Finset
open scoped BigOperators

variable {α : Type*}

/-- For an embedding `e : Fin p ↪ Fin n` of positions and a function `g` of words of
length `p` over a finite alphabet `α`, the sum of `g (s ∘ e)` over the words `s` of length
`n` is `(Fintype.card α) ^ (n - p)` times the sum of `g` over the words of length `p`. -/
theorem sum_comp_embedding [Fintype α] {n p : ℕ} (e : Fin p ↪ Fin n)
    (g : (Fin p → α) → ℝ) :
    ∑ s : Fin n → α, g (s ∘ e) = (Fintype.card α : ℝ) ^ (n - p) * ∑ c : Fin p → α, g c := by
  classical
  set T : Finset (Fin n) := Finset.univ.map e
  let E := Equiv.piEquivPiSubtypeProd (fun x => x ∈ T) (fun _ => α)
  have hι : Function.Bijective (fun j : Fin p => (⟨e j, by simp [T]⟩ : {x // x ∈ T})) := by
    constructor
    · intro a b h
      exact e.injective (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨j, rfl⟩
  let ιe := Equiv.ofBijective _ hι
  rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
  have hinner : ∀ u : {x // x ∈ T} → α, ∀ v : {x // x ∉ T} → α,
      g (E.symm (u, v) ∘ e) = g (u ∘ ιe) := by
    intro u v
    congr 1
    funext j
    simp [E, ιe, T, Equiv.piEquivPiSubtypeProd_symm_apply]
  simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card ({x // x ∉ T} → α) = Fintype.card α ^ (n - p) := by
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  rw [← Finset.mul_sum, hcard]
  push_cast
  congr 1
  exact Fintype.sum_equiv (Equiv.arrowCongr ιe (Equiv.refl α)).symm _ _ (fun u => by
    congr 1)

/-- For an embedding `e : Fin p ↪ Fin n` of positions and a function `g` of words of
length `p` over a finite nonempty alphabet `α`, the average of `g (s ∘ e)` over the words
`s` of length `n` is the average of `g` over the words of length `p`. -/
theorem expect_comp_embedding [Fintype α] [Nonempty α] {n p : ℕ}
    (e : Fin p ↪ Fin n) (g : (Fin p → α) → ℝ) :
    𝔼 s : Fin n → α, g (s ∘ e) = 𝔼 c : Fin p → α, g c := by
  have hpn : p ≤ n := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpn
  have hσ : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.card_univ, sum_comp_embedding, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add]
  field_simp

/-- For positions `x < y` with `y + t ≤ n`, at most `(Fintype.card α) ^ (n - t)` words `s` of
length `n` over a finite alphabet `α` have equal blocks of length `t` at `x` and `y`, that is
`s (x + j) = s (y + j)` for every `j < t`. -/
theorem card_blocks_eq_le [Fintype α] {n t x y : ℕ} (hxy : x < y) (hy : y + t ≤ n) :
    Nat.card {s : Fin n → α // ∀ j : Fin t, ∀ h₁ h₂, s ⟨x + j, h₁⟩ = s ⟨y + j, h₂⟩} ≤
      Fintype.card α ^ (n - t) := by
  classical
  let g : Fin (n - t) → Fin n := fun q =>
    if h : (q : ℕ) < y then ⟨q, by omega⟩ else ⟨q + t, by omega⟩
  rw [Nat.card_eq_fintype_card]
  have hinj : Function.Injective (fun s : {s : Fin n → α //
      ∀ j : Fin t, ∀ h₁ h₂, s ⟨x + j, h₁⟩ = s ⟨y + j, h₂⟩} => fun q => s.1 (g q)) := by
    intro s s' hss
    apply Subtype.ext
    have key : ∀ v : ℕ, ∀ hv : v < n, s.1 ⟨v, hv⟩ = s'.1 ⟨v, hv⟩ := by
      intro v
      induction v using Nat.strong_induction_on with
      | _ v ih =>
        intro hv
        by_cases h1 : v < y
        · have := congrFun hss ⟨v, by omega⟩
          simpa [g, h1] using this
        by_cases h2 : y + t ≤ v
        · have := congrFun hss ⟨v - t, by omega⟩
          have hg : g ⟨v - t, by omega⟩ = ⟨v, hv⟩ := by
            simp only [g, show ¬ (v - t < y) by omega, ↓reduceDIte]
            ext
            simp only
            omega
          simpa [hg] using this
        · have e1 : s.1 ⟨x + (v - y), by omega⟩ = s.1 ⟨y + (v - y), by omega⟩ :=
            s.2 ⟨v - y, by omega⟩ _ _
          have e2 : s'.1 ⟨x + (v - y), by omega⟩ = s'.1 ⟨y + (v - y), by omega⟩ :=
            s'.2 ⟨v - y, by omega⟩ _ _
          have hp : (⟨v, hv⟩ : Fin n) = ⟨y + (v - y), by omega⟩ := Fin.ext (by simp; omega)
          rw [hp, ← e1, ← e2]
          exact ih _ (by omega) _
    funext p
    exact key p.1 p.2
  simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

/-- If `a i ≤ a (i + 1)` for every `i < m`, then `a` takes
`1 + #{i < m | a i ≠ a (i + 1)}` distinct values on `{0, …, m}`. -/
theorem card_image_range_succ (a : ℕ → ℕ) (m : ℕ) (ha : ∀ i < m, a i ≤ a (i + 1)) :
    ((range (m + 1)).image a).card = 1 + ((range m).filter (fun i => a i ≠ a (i + 1))).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun i hi => ha i (by omega))
    have hmono : ∀ j ≤ m, a j ≤ a m := by
      intro j hj
      have key : ∀ d, j + d ≤ m → a j ≤ a (j + d) := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ihd => intro hd; exact (ihd (by omega)).trans (ha _ (by omega))
      simpa [Nat.add_sub_cancel' hj] using key (m - j) (by omega)
    have hmem : a (m + 1) ∈ (range (m + 1)).image a ↔ a m = a (m + 1) := by
      constructor
      · intro hx
        obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
        have := hmono j (by simp at hj; omega)
        have := ha m (by omega)
        omega
      · intro hx
        exact Finset.mem_image.mpr ⟨m, by simp, hx⟩
    have hf : (range (m + 1)).filter (fun i => a i ≠ a (i + 1)) =
        if a m ≠ a (m + 1) then insert m ((range m).filter (fun i => a i ≠ a (i + 1)))
        else (range m).filter (fun i => a i ≠ a (i + 1)) := by
      rw [Finset.range_add_one, Finset.filter_insert]
    rw [Finset.range_add_one (n := m + 1), Finset.image_insert, hf]
    by_cases hm : a m = a (m + 1)
    · rw [Finset.card_insert_of_mem (hmem.mpr hm), ih']
      simp [hm]
    · rw [Finset.card_insert_of_notMem (fun hx => hm (hmem.mp hx)), ih']
      simp only [ne_eq, hm, not_false_eq_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
      ring

end

end MetaMathlibExt.WordCounting
