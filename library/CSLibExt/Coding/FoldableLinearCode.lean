/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Foldable linear codes

At each level both the message length and the codeword length double. The next encoder mixes
pairs of coordinates of two lower-level codewords by two distinct scalar coefficients per
coordinate. Subtracting the two outputs and dividing by the coefficient difference inverts
that mixing; this also propagates injectivity of the base encoder to every level.

## References

* Hadas Zeilberger, Binyi Chen, and Ben Fisch, *BaseFold: Efficient Field-Agnostic Polynomial
  Commitment Schemes from Foldable Codes*, CRYPTO 2024, pp. 138–169, Definition 5 (p. 145)
  and §4, pp. 150–151 (coordinate interpolation). The block-ordered presentation here works
  over arbitrary fields, not just the finite fields of the source.
-/

@[expose] public section

namespace Cslib.CodingTheory

open Matrix LinearCode

local macro "splitFin[" b:term ", " i:term "]" : term =>
  `(finSumFinEquiv.trans (finCongr (show $b * 2 ^ $i + $b * 2 ^ $i = $b * 2 ^ ($i + 1)
    from by rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two])))

/-- **Foldable linear codes.** For a field `F`, positive natural numbers `c` and `k₀`, and
natural depth `d`, this is a family of generators `Gᵢ`, `0 ≤ i ≤ d`, of sizes
`kᵢ × nᵢ`, where `kᵢ = k₀ * 2^i` and `nᵢ = c * kᵢ`. The code at a level is
`LinearCode.ofGenerator Gᵢ`. The base encoder is injective. At every `i < d` there are
coordinate scalings `tᵢ` and `tᵢ'` on the `nᵢ` columns, distinct at each coordinate, and
`Gᵢ₊₁ = [Gᵢ, Gᵢ; Gᵢ diag(tᵢ), Gᵢ diag(tᵢ')]` in the contiguous block order. Neither
individual diagonal need be invertible; their difference is invertible. At depth zero
there is only the base generator, with no folding condition.

Source: Hadas Zeilberger, Binyi Chen, and Ben Fisch, *BaseFold: Efficient Field-Agnostic
Polynomial Commitment Schemes from Foldable Codes*, CRYPTO 2024, Definition 5 (p. 145).
Generators are given in the stated block row order, and the field need not be finite. -/
structure FoldableLinearCode (F : Type*) [Field F] (c k₀ d : ℕ) where
  /-- The inverse rate is positive. -/
  rate_pos : 0 < c
  /-- The base message has positive length. -/
  base_pos : 0 < k₀
  /-- Level `i` has `k₀ * 2^i` rows and `(c * k₀) * 2^i` columns. -/
  generator (i : Fin (d + 1)) : Matrix (Fin (k₀ * 2 ^ i.val)) (Fin ((c * k₀) * 2 ^ i.val)) F
  /-- The base generator has full row rank. -/
  base_rank : (generator 0).rank = k₀
  /-- Diagonal entries used in the left half of the next generator. -/
  leftScale (i : Fin d) : Fin ((c * k₀) * 2 ^ i.val) → F
  /-- Diagonal entries used in the right half of the next generator. -/
  rightScale (i : Fin d) : Fin ((c * k₀) * 2 ^ i.val) → F
  /-- The two diagonal entries at every coordinate differ. -/
  scale_ne (i : Fin d) (j : Fin ((c * k₀) * 2 ^ i.val)) : leftScale i j ≠ rightScale i j
  /-- Splitting contiguous rows and columns gives the recursive block matrix. -/
  blocks (i : Fin d) :
    let G : Matrix (Fin (k₀ * 2 ^ i.val)) (Fin ((c * k₀) * 2 ^ i.val)) F := generator i.castSucc
    (generator i.succ).submatrix splitFin[k₀, i.val] splitFin[c * k₀, i.val] =
      fromBlocks G G (G * diagonal (leftScale i)) (G * diagonal (rightScale i))

namespace FoldableLinearCode

variable {F : Type*} [Field F] {c k₀ d : ℕ}

/-- **Invertible difference of the folding diagonals.** At any step of a foldable family over
an arbitrary field, the difference of its two diagonal matrices is a unit. -/
theorem isUnit_diagonal_sub (C : FoldableLinearCode F c k₀ d) (i : Fin d) :
    IsUnit (diagonal (C.leftScale i) - diagonal (C.rightScale i)) := by
  rw [diagonal_sub, isUnit_diagonal, Pi.isUnit_iff]
  exact fun j => (sub_ne_zero.mpr (C.scale_ne i j)).isUnit

/-- **Encoding the two halves.** Split a message at level `i+1` into its contiguous halves
and let `u` and `v` be their encodings by `Gᵢ`. For each `j < nᵢ`, the entries of the new
encoding at `j` and `j+nᵢ` are `uⱼ+vⱼtᵢⱼ` and `uⱼ+vⱼtᵢ'ⱼ`, respectively. -/
theorem encode_pair (C : FoldableLinearCode F c k₀ d) (i : Fin d)
    (m : Fin (k₀ * 2 ^ i.succ.val) → F) (j : Fin ((c * k₀) * 2 ^ i.val)) :
    let r := splitFin[k₀, i.val]
    let s := splitFin[c * k₀, i.val]
    let u := encode (C.generator i.castSucc) (m ∘ r ∘ Sum.inl) j
    let v := encode (C.generator i.castSucc) (m ∘ r ∘ Sum.inr) j
    let w := encode (C.generator i.succ) m
    (w (s (.inl j)), w (s (.inr j))) =
      (u + v * C.leftScale i j, u + v * C.rightScale i j) := by
  dsimp only
  let r := splitFin[k₀, i.val]
  let s := splitFin[c * k₀, i.val]
  let G : Matrix (Fin (k₀ * 2 ^ i.val)) (Fin ((c * k₀) * 2 ^ i.val)) F := C.generator i.castSucc
  have h : (m ∘ r) ᵥ* (C.generator i.succ).submatrix r s =
      (m ᵥ* C.generator i.succ) ∘ s := by
    rw [submatrix_vecMul_equiv]
    congr 2
    funext x
    exact congrArg m (r.apply_symm_apply x)
  have hblocks : (C.generator i.succ).submatrix r s =
      fromBlocks G G (G * diagonal (C.leftScale i)) (G * diagonal (C.rightScale i)) := C.blocks i
  rw [hblocks, vecMul_fromBlocks] at h
  have hl := (congrFun h (Sum.inl j)).symm
  have hr := (congrFun h (Sum.inr j)).symm
  change ((m ᵥ* C.generator i.succ) (s (.inl j)), (m ᵥ* C.generator i.succ) (s (.inr j))) =
    ((((m ∘ r) ∘ Sum.inl) ᵥ* G) j + (((m ∘ r) ∘ Sum.inr) ᵥ* G) j * C.leftScale i j,
      (((m ∘ r) ∘ Sum.inl) ᵥ* G) j + (((m ∘ r) ∘ Sum.inr) ᵥ* G) j * C.rightScale i j)
  exact Prod.ext
    (by simpa only [Function.comp_apply, Sum.elim_inl, Pi.add_apply,
        ← vecMul_vecMul, vecMul_diagonal] using hl)
    (by simpa only [Function.comp_apply, Sum.elim_inr, Pi.add_apply,
        ← vecMul_vecMul, vecMul_diagonal] using hr)

private theorem unmix_pair (u v t t' : F) (hne : t ≠ t') :
    let a := u + v * t
    let b := u + v * t'
    let v' := (a - b) / (t - t')
    (a - v' * t, v') = (u, v) := by
  have hv : (u + v * t - (u + v * t')) / (t - t') = v := by
    apply (div_eq_iff (sub_ne_zero.mpr hne)).2
    ring
  dsimp only
  rw [hv]
  simp

/-- **Recover the lower-level coordinates.** For any foldable family over a field, let `a,b`
be the entries `j,j+nᵢ` of the encoding of a level `i+1` message. Then
`v = (a-b)/(tᵢⱼ-tᵢ'ⱼ)` and `a-v*tᵢⱼ` are exactly the `j`th entries of the right and left
message halves' lower-level encodings. The divisor is nonzero, so identical pairs of higher
coordinates give identical lower coordinates, regardless of the rest of the word. -/
theorem recover_pair (C : FoldableLinearCode F c k₀ d) (i : Fin d)
    (m : Fin (k₀ * 2 ^ i.succ.val) → F) (j : Fin ((c * k₀) * 2 ^ i.val)) :
    let r := splitFin[k₀, i.val]
    let s := splitFin[c * k₀, i.val]
    let w := encode (C.generator i.succ) m
    let a := w (s (.inl j))
    let b := w (s (.inr j))
    let v := (a - b) / (C.leftScale i j - C.rightScale i j)
    (a - v * C.leftScale i j, v) =
      (encode (C.generator i.castSucc) (m ∘ r ∘ Sum.inl) j,
        encode (C.generator i.castSucc) (m ∘ r ∘ Sum.inr) j) := by
  dsimp only
  obtain ⟨ha, hb⟩ := Prod.mk.inj (C.encode_pair i m j)
  rw [ha, hb]
  exact unmix_pair _ _ _ _ (C.scale_ne i j)

/-- **Injectivity of every foldable encoder.** For a foldable family over a field, equality
of encoded words implies equality of the messages at every level, including the base. -/
theorem encode_injective (C : FoldableLinearCode F c k₀ d) (i : Fin (d + 1)) :
    Function.Injective (encode (C.generator i)) := by
  induction i using Fin.induction with
  | zero =>
    unfold encode
    rw [vecMul_injective_iff, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row, C.base_rank]
    simp
  | succ i ih =>
    intro m m' h
    let r := splitFin[k₀, i.val]
    have hpair (j : Fin ((c * k₀) * 2 ^ i.val)) :
        (encode (C.generator i.castSucc) (m ∘ r ∘ Sum.inl) j,
          encode (C.generator i.castSucc) (m ∘ r ∘ Sum.inr) j) =
        (encode (C.generator i.castSucc) (m' ∘ r ∘ Sum.inl) j,
          encode (C.generator i.castSucc) (m' ∘ r ∘ Sum.inr) j) := by
      rw [← C.recover_pair i m j, ← C.recover_pair i m' j, h]
    have hl := ih (funext fun j => congrArg Prod.fst (hpair j))
    have hr := ih (funext fun j => congrArg Prod.snd (hpair j))
    funext x
    obtain ⟨j, rfl⟩ := r.surjective x
    cases j with
    | inl j => exact congrFun hl j
    | inr j => exact congrFun hr j

/-- **Dimension at each level.** The code generated by level `i` of a foldable family over a
field has dimension `k₀ * 2^i`. -/
theorem finrank_ofGenerator (C : FoldableLinearCode F c k₀ d) (i : Fin (d + 1)) :
    Module.finrank F (ofGenerator (C.generator i)) = k₀ * 2 ^ i.val := by
  rw [ofGenerator, LinearMap.finrank_range_of_inj (C.encode_injective i), Module.finrank_fin_fun]

end FoldableLinearCode

end Cslib.CodingTheory
