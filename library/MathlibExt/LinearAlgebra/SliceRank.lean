/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Slice rank of a trilinear coefficient array

A slice is an array `T : X → Y → Z → F` that is the product of a function of one of the three
variables and a function of the other two. The slice rank of an array is the least number of
slices with that sum.

* `HasSliceRankAtMost T r`: the array `T` is a sum of at most `r` slices.
* `sliceRank T`: the slice rank of `T`, for a finite first index type.
* `hasSliceRankAtMost_sum_monomials`: a sum of products of functions of one variable each has slice
  rank at most `3 |L|` when each term with a nonzero coefficient uses a function labelled in `L`.
* `card_le_of_hasSliceRankAtMost`: over a field, a diagonal array on a finite type `ι` with
  nonzero diagonal entries has slice rank at least `|ι|`.

Sources: T. Tao, *A symmetric formulation of the Croot-Lev-Pach-Ellenberg-Gijswijt capset bound*,
blog note (2016) (not read; unverified); T. Tao and W. Sawin, *Notes on the slice rank of
tensors* (2016) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.SliceRank

open Finset

variable {F X Y Z : Type*}

/-- **Slice rank at most `r`.** An array `T : X → Y → Z → F` over a semiring `F` has slice rank at
most `r` when it is a sum of `a + b + c ≤ r` arrays, of which `a` have the form `f x * g y z`, `b`
the form `f y * g x z` and `c` the form `f z * g x y`. -/
def HasSliceRankAtMost [Semiring F] (T : X → Y → Z → F) (r : ℕ) : Prop :=
  ∃ a b c : ℕ, a + b + c ≤ r ∧
    ∃ (f₁ : Fin a → X → F) (g₁ : Fin a → Y → Z → F) (f₂ : Fin b → Y → F) (g₂ : Fin b → X → Z → F)
      (f₃ : Fin c → Z → F) (g₃ : Fin c → X → Y → F),
      ∀ x y z, T x y z =
        ∑ i, f₁ i x * g₁ i y z + ∑ i, f₂ i y * g₂ i x z + ∑ i, f₃ i z * g₃ i x y

/-- **Monotonicity of slice rank bounds.** If an array `T` over a semiring has slice rank at most
`r` and `r ≤ s`, then `T` has slice rank at most `s`. -/
theorem HasSliceRankAtMost.mono [Semiring F] {T : X → Y → Z → F} {r s : ℕ}
    (h : HasSliceRankAtMost T r) (hrs : r ≤ s) : HasSliceRankAtMost T s := by
  obtain ⟨a, b, c, habc, h⟩ := h
  exact ⟨a, b, c, habc.trans hrs, h⟩

/-- **Slice rank from slices indexed by finite types.** Let `A`, `B`, `C` be finite types. If an
array `T` over a semiring is the sum of slices `f x * g y z` indexed by `A`, slices `f y * g x z`
indexed by `B` and slices `f z * g x y` indexed by `C`, then `T` has slice rank at most
`|A| + |B| + |C|`. -/
theorem HasSliceRankAtMost.of_fintype [Semiring F] {A B C : Type*} [Fintype A] [Fintype B]
    [Fintype C] {T : X → Y → Z → F} (f₁ : A → X → F) (g₁ : A → Y → Z → F) (f₂ : B → Y → F)
    (g₂ : B → X → Z → F) (f₃ : C → Z → F) (g₃ : C → X → Y → F)
    (h : ∀ x y z, T x y z =
      ∑ i, f₁ i x * g₁ i y z + ∑ i, f₂ i y * g₂ i x z + ∑ i, f₃ i z * g₃ i x y) :
    HasSliceRankAtMost T (Fintype.card A + Fintype.card B + Fintype.card C) := by
  refine ⟨_, _, _, le_rfl, fun i => f₁ ((Fintype.equivFin A).symm i),
    fun i => g₁ ((Fintype.equivFin A).symm i), fun i => f₂ ((Fintype.equivFin B).symm i),
    fun i => g₂ ((Fintype.equivFin B).symm i), fun i => f₃ ((Fintype.equivFin C).symm i),
    fun i => g₃ ((Fintype.equivFin C).symm i), fun x y z => ?_⟩
  rw [h, (Fintype.equivFin A).symm.sum_comp fun i => f₁ i x * g₁ i y z,
    (Fintype.equivFin B).symm.sum_comp fun i => f₂ i y * g₂ i x z,
    (Fintype.equivFin C).symm.sum_comp fun i => f₃ i z * g₃ i x y]

/-- **Slice rank under substitution.** If an array `T` over a semiring has slice rank at most `r`,
then for all functions `u`, `v`, `w` into its three index types so has the array
`T (u x) (v y) (w z)`. -/
theorem HasSliceRankAtMost.comp [Semiring F] {X' Y' Z' : Type*} {T : X → Y → Z → F} {r : ℕ}
    (h : HasSliceRankAtMost T r) (u : X' → X) (v : Y' → Y) (w : Z' → Z) :
    HasSliceRankAtMost (fun x y z => T (u x) (v y) (w z)) r := by
  obtain ⟨a, b, c, habc, f₁, g₁, f₂, g₂, f₃, g₃, h⟩ := h
  exact ⟨a, b, c, habc, fun i x => f₁ i (u x), fun i y z => g₁ i (v y) (w z),
    fun i y => f₂ i (v y), fun i x z => g₂ i (u x) (w z), fun i z => f₃ i (w z),
    fun i x y => g₃ i (u x) (v y), fun x y z => h _ _ _⟩

/-- **Trivial upper bound on the slice rank.** An array over a semiring whose first index type `X`
is finite has slice rank at most `|X|`. -/
theorem hasSliceRankAtMost_card [Semiring F] [Finite X] (T : X → Y → Z → F) :
    HasSliceRankAtMost T (Nat.card X) := by
  classical
  have := Fintype.ofFinite X
  have h := HasSliceRankAtMost.of_fintype (T := T) (A := X) (B := Empty) (C := Empty)
    (fun i x => if x = i then 1 else 0) (fun i y z => T i y z) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) (fun x y z => by simp)
  simpa [Nat.card_eq_fintype_card] using h

/-- **Slice rank.** The slice rank of an array `T : X → Y → Z → F` over a semiring `F`, for a
finite type `X`, is the least `r` such that `T` is a sum of at most `r` arrays each of the form
`f x * g y z`, `f y * g x z` or `f z * g x y`. Such an `r` exists because `|X|` slices suffice. -/
noncomputable def sliceRank [Semiring F] [Finite X] (T : X → Y → Z → F) : ℕ := by
  classical
  exact Nat.find ⟨_, hasSliceRankAtMost_card T⟩

/-- **Slice rank bounds via the slice rank.** For a finite type `X`, an array `T : X → Y → Z → F`
over a semiring has slice rank at most `r` if and only if its slice rank, the least number of slices
with sum `T`, is at most `r`. -/
theorem sliceRank_le_iff [Semiring F] [Finite X] {T : X → Y → Z → F} {r : ℕ} :
    sliceRank T ≤ r ↔ HasSliceRankAtMost T r := by
  classical
  refine ⟨fun h => ?_, fun h => Nat.find_min' ⟨_, hasSliceRankAtMost_card T⟩ h⟩
  exact (Nat.find_spec ⟨_, hasSliceRankAtMost_card T⟩ : HasSliceRankAtMost T _).mono h

/-- **Slice rank of a sum of monomials.** Over a commutative semiring, let `u`, `v`, `w` be families
of functions of `x`, `y` and `z` labelled by a type `K`, and let `L` be a finite set of labels. Let
`s` range over a finite type, with coefficients `c s` and labels `α s`, `β s`, `γ s`. If every `s`
with `c s ≠ 0` has one of its three labels in `L`, then the array
`∑ s, c s * (u (α s) x * v (β s) y * w (γ s) z)` has slice rank at most `3 |L|`. -/
theorem hasSliceRankAtMost_sum_monomials [CommSemiring F] {S K : Type*} [Fintype S] (L : Finset K)
    (α β γ : S → K) (c : S → F) (u : K → X → F) (v : K → Y → F) (w : K → Z → F)
    (h : ∀ s, c s ≠ 0 → α s ∈ L ∨ β s ∈ L ∨ γ s ∈ L) :
    HasSliceRankAtMost (fun x y z => ∑ s, c s * (u (α s) x * v (β s) y * w (γ s) z))
      (3 * #L) := by
  classical
  have key := HasSliceRankAtMost.of_fintype
    (T := fun x y z => ∑ s, c s * (u (α s) x * v (β s) y * w (γ s) z)) (A := L) (B := L) (C := L)
    (fun k x => u k x)
    (fun k y z => ∑ s, if α s = k then c s * (v (β s) y * w (γ s) z) else 0)
    (fun k y => v k y)
    (fun k x z => ∑ s, if α s ∉ L ∧ β s = k then c s * (u (α s) x * w (γ s) z) else 0)
    (fun k z => w k z)
    (fun k x y => ∑ s, if α s ∉ L ∧ β s ∉ L ∧ γ s = k then c s * (u (α s) x * v (β s) y) else 0)
    (fun x y z => by
      simp only [mul_sum]
      rw [sum_comm (s := (univ : Finset L)), sum_comm (s := (univ : Finset L)),
        sum_comm (s := (univ : Finset L)), ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      have hsum (p : K) (t : K → F) (ht : ∀ k ∈ L, k ≠ p → t k = 0) :
          ∑ k : L, t k = if p ∈ L then t p else 0 := by
        rw [sum_coe_sort L t]
        split_ifs with hp
        · exact sum_eq_single_of_mem p hp ht
        · exact sum_eq_zero fun k hk => ht k hk fun hkp => hp (hkp ▸ hk)
      rw [hsum (α s) (fun k => u k x * if α s = k then c s * (v (β s) y * w (γ s) z) else 0)
          (fun k _ hk => by simp [hk.symm]),
        hsum (β s) (fun k => v k y * if α s ∉ L ∧ β s = k then c s * (u (α s) x * w (γ s) z) else 0)
          (fun k _ hk => by simp [hk.symm]),
        hsum (γ s) (fun k => w k z * if α s ∉ L ∧ β s ∉ L ∧ γ s = k then
            c s * (u (α s) x * v (β s) y) else 0) (fun k _ hk => by simp [hk.symm])]
      by_cases hα : α s ∈ L
      · simp only [hα, ite_true, not_true_eq_false, false_and, ite_false, mul_zero, ite_self,
          add_zero]
        ring
      by_cases hβ : β s ∈ L
      · simp only [hα, hβ, ite_true, not_true_eq_false, false_and, and_false, ite_false, mul_zero,
          ite_self, add_zero, zero_add, not_false_eq_true, true_and]
        ring
      by_cases hγ : γ s ∈ L
      · simp only [hα, hβ, hγ, ite_true, ite_false, zero_add, not_false_eq_true, true_and]
        ring
      · have hc : c s = 0 := by
          by_contra hc
          rcases h s hc with h | h | h <;> contradiction
        simp [hα, hβ, hγ, hc])
  refine key.mono (le_of_eq ?_)
  rw [Fintype.card_coe]
  ring

/-- **Tao's slice rank bound for diagonal arrays.** Over a field, let `ι` be a finite type with
decidable equality and let `d i ≠ 0` for every `i : ι`. If the diagonal array with value `d i` at
`(i, i, i)` and `0` elsewhere has slice rank at most `r`, then `|ι| ≤ r`.

Source: T. Tao, *A symmetric formulation of the Croot-Lev-Pach-Ellenberg-Gijswijt capset bound*,
blog note (2016) (not read; unverified). -/
theorem card_le_of_hasSliceRankAtMost [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → F} (hd : ∀ i, d i ≠ 0) {r : ℕ}
    (h : HasSliceRankAtMost (fun i j k : ι => if i = j ∧ j = k then d i else 0) r) :
    Fintype.card ι ≤ r := by
  classical
  obtain ⟨a, b, c, habc, f₁, g₁, f₂, g₂, f₃, g₃, h⟩ := h
  -- A vector orthogonal to the functions `f₁ i`, with support as large as possible.
  obtain ⟨S, hS, hmax⟩ := (univ.filter fun S : Finset ι =>
    ∃ v : ι → F, (∀ l, ∑ i, v i * f₁ l i = 0) ∧ ∀ i, i ∈ S ↔ v i ≠ 0).exists_max_image card
      ⟨∅, by
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨0, by simp, by simp⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hS hmax
  obtain ⟨v, hv, hvS⟩ := hS
  -- Its support has at least `|ι| - a` elements.
  have hcard : Fintype.card ι ≤ #S + a := by
    by_contra hlt
    push Not at hlt
    let M : (ι → F) →ₗ[F] (Fin a → F) × (S → F) :=
      (Matrix.mulVecLin (Matrix.of f₁)).prod (LinearMap.funLeft F F (Subtype.val : S → ι))
    have hker : LinearMap.ker M ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
        Fintype.card_coe]
      omega)
    obtain ⟨w, hwker, hw⟩ := (Submodule.ne_bot_iff _).1 hker
    have hM : M w = 0 := hwker
    have hw₁ (l : Fin a) : ∑ i, w i * f₁ l i = 0 := by
      have := congr_fun (congr_arg Prod.fst hM) l
      simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
    have hw₂ (i : ι) (hi : i ∈ S) : w i = 0 := by
      simpa [M] using congr_fun (congr_arg Prod.snd hM) ⟨i, hi⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
    have hjS : j ∉ S := fun hjS => hj (by simpa using hw₂ j hjS)
    have hle := hmax (univ.filter fun i => v i + w i ≠ 0) ⟨fun i => v i + w i, fun l => by
      simp [add_mul, sum_add_distrib, hv l, hw₁ l], by simp⟩
    have hsub : insert j S ⊆ univ.filter fun i => v i + w i ≠ 0 := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and]
      rcases mem_insert.1 hi with rfl | hi
      · have : v i = 0 := by
          by_contra hvi
          exact hjS ((hvS i).2 hvi)
        simpa [this] using hj
      · rw [hw₂ i hi, add_zero]
        exact (hvS i).1 hi
    have := card_le_card hsub
    rw [card_insert_of_notMem hjS] at this
    omega
  -- Contracting the first variable with `v` gives a diagonal matrix of rank at most `b + c`.
  let P : Matrix ι (Fin b ⊕ Fin c) F := fun j => Sum.elim (fun l => f₂ l j)
    fun l => ∑ i, v i * g₃ l i j
  let Q : Matrix (Fin b ⊕ Fin c) ι F := fun s k => Sum.elim (fun l => ∑ i, v i * g₂ l i k)
    (fun l => f₃ l k) s
  have hPQ : Matrix.diagonal (fun j => v j * d j) = P * Q := by
    ext j k
    have hjk : ∑ i, v i * (if i = j ∧ j = k then d i else 0) =
        ∑ l, f₂ l j * ∑ i, v i * g₂ l i k + ∑ l, (∑ i, v i * g₃ l i j) * f₃ l k := by
      have hsum : ∑ i, v i * ∑ l, f₁ l i * g₁ l j k = 0 := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_eq_zero fun l _ => ?_
        simp only [← mul_assoc]
        rw [← sum_mul, hv l, zero_mul]
      simp only [h, mul_add, sum_add_distrib, hsum, zero_add]
      congr 1
      · simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
      · simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
    have hdiag : ∑ i, v i * (if i = j ∧ j = k then d i else 0) =
        Matrix.diagonal (fun j => v j * d j) j k := by
      rw [sum_eq_single_of_mem j (mem_univ j) fun i _ hi => by simp [hi], Matrix.diagonal_apply]
      simp
    rw [← hdiag, hjk, Matrix.mul_apply, Fintype.sum_sum_type]
    rfl
  have hrank : #S ≤ b + c := by
    calc #S = Fintype.card {i // v i * d i ≠ 0} := by
          rw [Fintype.card_subtype]
          congr 1
          ext i
          simp [hvS i, hd i]
      _ = (Matrix.diagonal fun j => v j * d j).rank := (Matrix.rank_diagonal _).symm
      _ ≤ P.rank := by rw [hPQ]; exact Matrix.rank_mul_le_left P Q
      _ ≤ Fintype.card (Fin b ⊕ Fin c) := P.rank_le_card_width
      _ = b + c := by simp
  omega

end MathlibExt.LinearAlgebra.SliceRank
