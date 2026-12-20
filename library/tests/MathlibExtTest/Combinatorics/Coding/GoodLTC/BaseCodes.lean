/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.GoodLTC.BaseCodes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for the good base codes and their ingredients

The incidence structure of the complete graph on four vertices and the dimension of its Tanner
code, Tanner codes with the whole space and the zero code as inner codes, the linear
Gilbert–Varshamov bound at small lengths, the common tensor codeword of agreeing arrays, short
checks and smoothness of a code of length one, and `exists_good_base_codes` applied to
`ε = 1 / 2`.
-/

open MathlibExt.Combinatorics.GoodLTC MathlibExt.Combinatorics.GoodLTC.BaseCodes
open MathlibExt.Combinatorics.Coding.TannerCode
open MathlibExt.Combinatorics.Coding.LinearGilbertVarshamov

namespace MathlibExtTest.Combinatorics.Coding.GoodLTC.BaseCodes

/-! ### The incidence structure of the complete graph on four vertices -/

/-- The complete graph on four vertices is `3`-regular. -/
theorem top_fin4_regular : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
  simpa using SimpleGraph.IsRegularOfDegree.top (V := Fin 4)

/-- `K₄` is `3`-regular with `6` edges: `2 |E| = 3 · 4`. -/
theorem card_edgeFinset_top_fin4 : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by
  have := (RegularIncidence.ofSimpleGraph (⊤ : SimpleGraph (Fin 4)) top_fin4_regular).two_mul_card
  simp only [Fintype.card_fin] at this
  omega

/-- Every edge of `K₄` is attached to exactly two vertices. -/
example (e : Fin (⊤ : SimpleGraph (Fin 4)).edgeFinset.card) :
    ((RegularIncidence.ofSimpleGraph ⊤ top_fin4_regular).ends e).card = 2 :=
  RegularIncidence.card_ends_eq _ e

/-- Every vertex of `K₄` is attached to exactly three edges. -/
example (v : Fin 4) : ((RegularIncidence.ofSimpleGraph ⊤ top_fin4_regular).inc v).card = 3 :=
  RegularIncidence.card_inc _ v

/-- With the whole space of length `3` as inner code, the Tanner code on `K₄` has dimension at
least `6 - 4 · (3 - 3) = 6`. -/
example : 6 ≤ Module.finrank (ZMod 2) ((RegularIncidence.ofSimpleGraph ⊤ top_fin4_regular).code
    (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) := by
  have h := (RegularIncidence.ofSimpleGraph (⊤ : SimpleGraph (Fin 4)) top_fin4_regular).finrank_code
    ⊤
  simp only [Fintype.card_fin, card_edgeFinset_top_fin4, finrank_top, Module.finrank_fin_fun] at h
  norm_num at h
  exact_mod_cast h

/-! ### Tanner codes with trivial inner codes -/

section Tanner

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] {d : ℕ}

/-- With the whole space as inner code, the Tanner code is the whole space. -/
example (T : RegularIncidence ι V d) : T.code ⊤ = ⊤ :=
  eq_top_iff.mpr fun _ _ => T.mem_code.mpr fun _ => Submodule.mem_top

/-- With the zero inner code, no nonzero word is a codeword. -/
example (T : RegularIncidence ι V d) {x : ι → ZMod 2} (hx : x ≠ 0) : x ∉ T.code ⊥ := by
  intro hxC
  obtain ⟨e, he⟩ := Function.ne_iff.mp hx
  obtain ⟨v, hv⟩ := T.exists_mem_inc e
  obtain ⟨t, rfl⟩ := T.mem_inc.mp hv
  have h0 := (Submodule.mem_bot _).mp (T.mem_code.mp hxC v)
  exact he (congrFun h0 t)

end Tanner

/-! ### The linear Gilbert–Varshamov bound -/

/-- A code with covering radius below `1`, as `exists_submodule_covering` gives for `D = 1`, is
the whole space. -/
example (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hcov : ∀ x, ∃ c ∈ C, hammingNorm (x - c) < 1) : C = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨c, hc, hxc⟩ := hcov x
  have : x - c = 0 := hammingNorm_eq_zero.mp (by omega)
  rwa [sub_eq_zero.mp this]

/-- Rate `1/2` at length `10`: a binary linear code of dimension at least `5` and linear
distance. -/
example : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : Submodule (ZMod 2) (Fin 10 → ZMod 2),
    5 ≤ Module.finrank (ZMod 2) C ∧ ∀ c ∈ C, c ≠ 0 → δ₀ * 10 ≤ hammingNorm c := by
  obtain ⟨δ₀, hδ₀, -, h⟩ := exists_linear_code_rate_dist (ε := 1 / 2) (by norm_num)
  obtain ⟨C, hdim, hdist⟩ := h 10
  refine ⟨δ₀, hδ₀, C, ?_, by exact_mod_cast hdist⟩
  norm_num at hdim
  exact hdim

/-- With `K = univ`, restriction to `K` is injective on every code, so arrays with rows and with
columns in `C` that agree everywhere have a common tensor codeword equal to them on every column. -/
example {r : ℕ} (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (f h : Fin r → Fin r → ZMod 2)
    (hf : ∀ i, f i ∈ C) (hh : ∀ j, (fun i => h i j) ∈ C) (hfh : f = h) :
    ∃ w, InTensor C w ∧ ∀ j, (fun i => w i j) = fun i => h i j := by
  obtain ⟨w, hw, hwh⟩ := exists_inTensor_extension C Finset.univ Finset.univ
    (fun c _ hc => funext fun i => hc i (Finset.mem_univ i)) f h hf hh (fun i _ j _ => by rw [hfh])
  exact ⟨w, hw, fun j => hwh j (Finset.mem_univ j)⟩

/-! ### Short checks and smoothness -/

/-- The zero vector is a short check of every code, of every degree. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Submodule (ZMod 2) (ι → ZMod 2)) (D : ℕ) :
    IsShortCheck C D 0 :=
  ⟨fun c _ => dotProduct_zero c, by simp⟩

/-- The whole space of length `1` is smooth with parameters `(0, 0, 0, 1)`. -/
theorem isSmooth_top_one : IsSmooth (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) 0 0 0 1 := by
  intro I hI
  have hI0 : I = ∅ := by simpa using hI
  subst hI0
  refine ⟨∅, subset_rfl, by simp, fun x _ => ?_⟩
  by_cases h0 : x 0 = 0
  · left
    intro i _
    rwa [Subsingleton.elim i 0]
  · right
    rw [Fintype.card_fin, Nat.cast_one, mul_one, Nat.one_le_cast]
    exact Finset.card_pos.mpr ⟨0, by simp [h0]⟩

/-- By smoothness, the nonzero word of the whole space of length `1` has weight at least `1`. -/
example (c : Fin 1 → ZMod 2) (hc : c ≠ 0) : 1 ≤ hammingNorm c := by
  have := isSmooth_top_one.le_hammingNorm le_rfl Submodule.mem_top hc
  simpa using this

/-- The agreement testability constant is positive for positive parameters. -/
example : 0 < agreementConst 1 1 1 1 1 := agreementConst_pos one_pos one_pos one_pos one_pos one_pos

/-! ### Good base codes -/

/-- `exists_good_base_codes` gives, for `ε = 1/2`, a code of length at least `100` and rate at least
`1/2`. -/
example : ∃ r ≥ 100, ∃ C : Submodule (ZMod 2) (Fin r → ZMod 2),
    (1 - 1 / 2 : ℝ) * r ≤ Module.finrank (ZMod 2) C := by
  obtain ⟨δ₁, σ₁, -, -, h⟩ := exists_good_base_codes (1 / 2) (by norm_num)
  obtain ⟨r, hr, -, C, hdim, -, -⟩ := h 100
  exact ⟨r, hr, C, hdim⟩

end MathlibExtTest.Combinatorics.Coding.GoodLTC.BaseCodes

end
