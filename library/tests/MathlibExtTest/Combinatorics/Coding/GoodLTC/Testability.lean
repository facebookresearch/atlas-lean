/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.GoodLTC.Testability
public import MathlibExtTest.Combinatorics.Coding.GoodLTC.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for the local testability of the left-right Cayley expander code

On the family `cyc3` (`±1` in the cyclic group of order `3`, with a repeated label), which is a
`1 / 2`-expander, and the zero code of length `4`, which is agreement testable with every
constant: `squareCode_testable_of_isExpander` applies with `σ = 2`, and for the indicator of one
square both sides of its inequality are positive.

On the family `cyc9` of all eight non-identity elements of the cyclic group of order `9`, which is
a `1 / 8`-expander, and the repetition code of length `8`, which is agreement testable with
constant `1 / 2`: `squareCode_testable_of_isExpander` applies with `σ = 1 / 2`, and the square
code is nonzero.

The existential statement `squareCode_testable` hides its expansion constant `λ₀`, so it cannot be
applied to a concrete family without knowing `λ₀`; the explicit form fixes `λ₀ = σ / 4`.
-/

open MathlibExt.Combinatorics.GoodLTC MathlibExtTest.Combinatorics.Coding.GoodLTC.Basic

namespace MathlibExtTest.Combinatorics.Coding.GoodLTC.Testability

/-- The zero code of length `4`. -/
def zero4 : Submodule (ZMod 2) (Fin 4 → ZMod 2) := ⊥

/-- The zero code is agreement testable with every constant `σ`: its row words and column words
are zero, so `w = 0` agrees with both. -/
theorem zero4_agreementTestable (σ : ℝ) : AgreementTestable zero4 σ := by
  intro f h hf hh
  refine ⟨0, ⟨fun _ => zero4.zero_mem, fun _ => zero4.zero_mem⟩, ?_⟩
  have hf0 : ∀ i, f i = 0 := fun i => (Submodule.mem_bot _).1 (hf i)
  have hh0 : ∀ j, (fun i => h i j) = 0 := fun j => (Submodule.mem_bot _).1 (hh j)
  have e1 : (Finset.univ.filter fun i => f i ≠ (0 : Fin 4 → Fin 4 → ZMod 2) i) = ∅ := by
    simp [hf0]
  have e2 : (Finset.univ.filter fun j =>
      (fun i => h i j) ≠ fun i => (0 : Fin 4 → Fin 4 → ZMod 2) i j) = ∅ := by
    simp only [Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_not]
    intro j
    rw [hh0 j]
    rfl
  rw [e1, e2]
  simp

/-- `squareCode_testable_of_isExpander` with `σ = 2` applies to `cyc3`, a `2 / 4`-expander, and
the zero code. -/
theorem cyc3_testable (f : cyc3.Square → ZMod 2) :
    min 2 1 / (36 * ((4 : ℕ) + 1 : ℝ)) *
        ((cyc3.distToCode (cyc3.squareCode zero4) f : ℝ) / Fintype.card cyc3.Square) ≤
      (cyc3.rejectCount zero4 f : ℝ) / Fintype.card (Multiplicative (ZMod 3)) :=
  cyc3.squareCode_testable_of_isExpander (by norm_num)
    (by convert cyc3_isExpander using 1; norm_num) (zero4_agreementTestable 2) f

open Classical in
/-- The indicator of the square `[1, 0, 0]`. -/
noncomputable def oneSquare : cyc3.Square → ZMod 2 :=
  fun q => if q = cyc3.mkSquare 1 0 0 then 1 else 0

/-- The vertex test rejects the indicator of one square at the vertex `1`: row `0` of its local
view there is nonzero, so it is not in the zero code. -/
theorem not_inTensor_oneSquare : ¬ InTensor zero4 (cyc3.localView oneSquare 1) := by
  intro h
  have h0 := congrFun ((Submodule.mem_bot _).1 (h.1 0)) 0
  simp [SymmGen.localView, oneSquare] at h0

/-- Non-vacuity: some vertex rejects the indicator of one square. -/
theorem rejectCount_oneSquare_pos : 0 < cyc3.rejectCount zero4 oneSquare := by
  unfold SymmGen.rejectCount
  exact Finset.card_pos.2 ⟨1, by simp [not_inTensor_oneSquare]⟩

/-- Non-vacuity: the indicator of one square is not in the square code of the zero code, so its
distance to that code is positive. -/
theorem distToCode_oneSquare_pos : 0 < cyc3.distToCode (cyc3.squareCode zero4) oneSquare := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hne : {d | ∃ c ∈ cyc3.squareCode zero4, hammingNorm (oneSquare - c) = d}.Nonempty :=
    ⟨_, 0, (cyc3.squareCode zero4).zero_mem, rfl⟩
  obtain ⟨c, hc, hd⟩ := Nat.sInf_mem hne
  rw [SymmGen.distToCode] at h0
  rw [h0, hammingNorm_eq_zero, sub_eq_zero] at hd
  exact not_inTensor_oneSquare (hd ▸ hc 1)

/-! ### A non-degenerate instance -/

section NonDegenerate

open Finset

/-- The eight non-identity elements of the cyclic group of order `9`, written multiplicatively:
label `i` carries `i + 1`, and its inverse label is `7 - i` (`Fin.rev`). -/
def cyc9 : SymmGen (Multiplicative (ZMod 9)) 8 where
  gen i := .ofAdd (((i : ℕ) + 1 : ℕ) : ZMod 9)
  invLabel := Fin.rev
  invLabel_invLabel := Fin.rev_rev
  invLabel_ne := by decide
  gen_invLabel := by decide
  gen_ne_one := by decide

/-- The Cayley operator of `cyc9` sums a function over the eight vertices other than `g`. -/
theorem sum_gen_mul_cyc9 (f : Multiplicative (ZMod 9) → ℝ) (g : Multiplicative (ZMod 9)) :
    ∑ i, f (cyc9.gen i * g) = ∑ h, f h - f g := by
  have himg : univ.image cyc9.gen = univ.erase 1 := by decide
  have hinj : Function.Injective cyc9.gen := by decide
  rw [← Fintype.sum_equiv (Equiv.mulRight g) (fun h => f (h * g)) f (fun _ => rfl),
    ← sum_erase_add _ _ (mem_univ (1 : Multiplicative (ZMod 9))), one_mul, add_sub_cancel_right,
    ← himg, sum_image fun a _ b _ hab => hinj hab]

/-- `cyc9` is a two-sided `1 / 8`-expander: for `∑ f = 0`, `(M f)(g) = -f g`, so
`‖M f‖ = ‖f‖ = (1 / 8) · 8 · ‖f‖`. -/
theorem cyc9_isExpander : cyc9.IsExpander (1 / 8) := by
  intro f hf
  simp only [sum_gen_mul_cyc9, hf, zero_sub, neg_sq]
  norm_num

/-- The binary repetition code of length `8`, spanned by the all-ones word. -/
noncomputable def rep8 : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  Submodule.span (ZMod 2) {fun _ => 1}

/-- The repetition code of length `8` is agreement testable with constant `1 / 2`. Rows of `f`
and columns of `h` are constant, say with `p` rows and `q` columns equal to `1`, so they disagree
on at least `p (8 - q) + (8 - p) q` entries; the tensor codeword `0` (when `p + q ≤ 8`) or `1`
(otherwise) differs from them in `p + q` or `16 - p - q` rows and columns. -/
theorem rep8_agreementTestable : AgreementTestable rep8 (1 / 2) := by
  intro f h hf hh
  choose a ha using fun i => Submodule.mem_span_singleton.1 (hf i)
  choose b hb using fun j => Submodule.mem_span_singleton.1 (hh j)
  have hfa : ∀ i, f i = fun _ => a i := fun i => by rw [← ha i]; funext; simp
  have hhb : ∀ j, (fun i => h i j) = fun _ => b j := fun j => by rw [← hb j]; funext; simp
  have h0 : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by decide
  set P := univ.filter fun i => a i = 1
  set Q := univ.filter fun j => b j = 1
  have hdis : #P * #Qᶜ + #Pᶜ * #Q ≤ #{p : Fin 8 × Fin 8 | f p.1 p.2 ≠ h p.1 p.2} := by
    rw [← card_product, ← card_product, ← card_union_of_disjoint]
    · refine card_le_card fun x hx => ?_
      simp only [mem_union, mem_product, mem_compl, mem_filter, mem_univ, true_and, P, Q] at hx ⊢
      rw [congrFun (hfa x.1) x.2, show h x.1 x.2 = b x.2 from congrFun (hhb x.2) x.1]
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fun e => h2 (e ▸ h1)
      · exact fun e => h1 (e ▸ h2)
    · exact disjoint_left.2 fun x h1 h2 => (mem_compl.1 (mem_product.1 h2).1) (mem_product.1 h1).1
  have hrow : ∀ c : ZMod 2, (univ.filter fun i => f i ≠ fun _ => c) =
      univ.filter fun i => a i ≠ c := fun c => by
    ext i
    simp only [mem_filter, mem_univ, true_and, hfa]
    exact ⟨fun hne e => hne (by rw [e]), fun hne e => hne (congrFun e 0)⟩
  have hcol : ∀ c : ZMod 2, (univ.filter fun j => (fun i => h i j) ≠ fun _ => c) =
      univ.filter fun j => b j ≠ c := fun c => by
    ext j
    simp only [mem_filter, mem_univ, true_and, hhb]
    exact ⟨fun hne e => hne (by rw [e]), fun hne e => hne (congrFun e 0)⟩
  have hP : (#P : ℝ) + #Pᶜ = 8 := by exact_mod_cast (card_add_card_compl P).trans (by simp)
  have hQ : (#Q : ℝ) + #Qᶜ = 8 := by exact_mod_cast (card_add_card_compl Q).trans (by simp)
  have hD : (#P : ℝ) * #Qᶜ + #Pᶜ * #Q ≤ #{p : Fin 8 × Fin 8 | f p.1 p.2 ≠ h p.1 p.2} := by
    exact_mod_cast hdis
  have hp := (#P).cast_nonneg (α := ℝ)
  have hq := (#Q).cast_nonneg (α := ℝ)
  have hp' := (#Pᶜ).cast_nonneg (α := ℝ)
  have hq' := (#Qᶜ).cast_nonneg (α := ℝ)
  by_cases hpq : (#P : ℝ) + #Q ≤ 8
  · refine ⟨fun _ _ => 0, ⟨fun _ => rep8.zero_mem, fun _ => rep8.zero_mem⟩, ?_⟩
    have e1 : (univ.filter fun i => a i ≠ 0) = P := by
      ext i; simp only [mem_filter, mem_univ, true_and, P, h0]
    have e2 : (univ.filter fun j => b j ≠ 0) = Q := by
      ext j; simp only [mem_filter, mem_univ, true_and, Q, h0]
    rw [hrow, hcol, e1, e2]
    push_cast
    nlinarith [sq_nonneg ((#P : ℝ) - #Q), mul_nonneg (add_nonneg hp hq) (sub_nonneg.2 hpq)]
  · refine ⟨fun _ _ => 1, ⟨fun _ => Submodule.subset_span rfl,
      fun _ => Submodule.subset_span rfl⟩, ?_⟩
    have e1 : (univ.filter fun i => a i ≠ 1) = Pᶜ := by
      ext i; simp [P]
    have e2 : (univ.filter fun j => b j ≠ 1) = Qᶜ := by
      ext j; simp [Q]
    rw [hrow, hcol, e1, e2]
    push_cast
    have hpq' : (#Pᶜ : ℝ) + #Qᶜ ≤ 8 := by linarith
    nlinarith [sq_nonneg ((#Pᶜ : ℝ) - #Qᶜ), mul_nonneg (add_nonneg hp' hq') (sub_nonneg.2 hpq')]

/-- The all-ones word on squares lies in the square code of `rep8`. -/
theorem one_mem_squareCode_rep8 : (fun _ => 1) ∈ cyc9.squareCode rep8 := by
  have h1 : (fun _ : Fin 8 => (1 : ZMod 2)) ∈ rep8 := Submodule.subset_span rfl
  exact fun _ => ⟨fun _ => h1, fun _ => h1⟩

/-- Non-vacuity: the square code of `rep8` on `cyc9` is not the zero code. -/
theorem squareCode_rep8_ne_bot : cyc9.squareCode rep8 ≠ ⊥ := by
  intro hbot
  have h := one_mem_squareCode_rep8
  rw [hbot, Submodule.mem_bot] at h
  exact absurd (congrFun h (cyc9.mkSquare 1 0 0)) (by decide)

/-- `squareCode_testable_of_isExpander` with `σ = 1 / 2` applies to `cyc9`, a
`(1 / 2) / 4`-expander, and `rep8`, whose square code is nonzero. -/
theorem cyc9_testable (f : cyc9.Square → ZMod 2) :
    min (1 / 2) 1 / (36 * ((8 : ℕ) + 1 : ℝ)) *
        ((cyc9.distToCode (cyc9.squareCode rep8) f : ℝ) / Fintype.card cyc9.Square) ≤
      (cyc9.rejectCount rep8 f : ℝ) / Fintype.card (Multiplicative (ZMod 9)) :=
  cyc9.squareCode_testable_of_isExpander (by norm_num)
    (by convert cyc9_isExpander using 1; norm_num) rep8_agreementTestable f

end NonDegenerate

end MathlibExtTest.Combinatorics.Coding.GoodLTC.Testability

end
