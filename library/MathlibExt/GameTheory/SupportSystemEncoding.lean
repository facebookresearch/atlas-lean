/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SupportEnumeration
public import MathlibExt.GameTheory.ExplicitGame
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Sum
import MathlibExt.GameTheory.MixedNashExistence
import MathlibExt.Analysis.Convex.RationalLinearFeasibility
import Mathlib.Tactic

/-!
# Support systems as nonnegative linear systems

For payoff matrices `A B : M → N → K` and outer supports `I`, `J`, the support system
`SupportSystem A B I J x y u v` of `MathlibExt.GameTheory.SupportEnumeration` has free signed
levels `u`, `v`, equalities on the supports and inequalities everywhere. This file writes it as a
standard-form system `E z = r`, `z ≥ 0`, and uses that form for rational witnesses.

* Variables (`Col M N`): the weights `x`, `y`, the four level parts `u⁺, u⁻, v⁺, v⁻` and one
  slack per row (`sA`) and per column (`sB`).
* Equations (`Row M N`): `Σ x = 1`, `Σ y = 1`; for every row `i`,
  `Σⱼ D Aᵢⱼ yⱼ - D u⁺ + D u⁻ + D sAᵢ = 0`; for every column `j`,
  `Σᵢ D Bᵢⱼ xᵢ - D v⁺ + D v⁻ + D sBⱼ = 0`; and for every row `i` the single equation
  `sAᵢ = 0` if `i ∈ I`, `xᵢ = 0` otherwise (likewise `sBⱼ = 0` or `yⱼ = 0` for columns). The
  scale `D ≠ 0` lets rational data be cleared to integers.

## Main results

* `encode_nonneg`, `encMatrix_mulVec_encode`: a solution `(x, y, u, v)` gives a nonnegative
  solution of the linear system, over any linearly ordered field.
* `decode_encode`: decoding inverts encoding.
* `supportSystem_decode`: every nonnegative solution decodes, with `u = u⁺ - u⁻` and
  `v = v⁺ - v⁻`, to a solution of the support system. Zero weights inside the supports are
  allowed in both directions.
* `exists_rat_supportSystem_of_real`: a support system with rational payoffs that has a real
  solution has a rational solution, for the same outer supports.
* `exists_rat_isBimatrixNash_of_isBimatrixNash`: a bimatrix game with rational payoffs that has
  a real Nash equilibrium has one with rational weights, supported inside the original supports.
* `exists_isBimatrixNash`, `exists_rat_isBimatrixNash`: every bimatrix game with finite nonempty
  strategy sets has a mixed Nash equilibrium (two-player case of
  `MixedNashExistence.exists_isMixedNash`), and one with rational weights when its payoffs are
  rational.
* `intMatrix`, `intRhs`: for an explicit bimatrix game `G` the scale is the product `commonDen G`
  of all payoff denominators, so the system has integer data. `intMatrix_mulVec_encode` and
  `supportSystem_decode_int` are the forward and reverse directions over any linearly ordered
  field, in particular `ℚ` and `ℝ`.
* `card_row_le`, `card_col_le`, `abs_intMatrix_le`, `abs_intRhs_le`: the system has at most
  `4 * G.size + 2` equations and `4 * G.size + 4` variables, and every coefficient has absolute
  value at most `2 ^ G.size`, so binary length at most `G.size + 1`.
* `size_sub_le`: if each level part has absolute numerator and denominator of at most `k` bits,
  then each decoded difference `u⁺ - u⁻` or `v⁺ - v⁻` has an absolute numerator of at most
  `2 * k + 1` bits and a denominator of at most `2 * k` bits.

These are statements about feasibility and about the size of the encoded system. They make no
claim about the running time of any procedure, and the real-to-rational bridge by itself gives no
bound on the denominators of the rational solution: such a bound needs a bound for integer linear
systems, which this file does not prove.

## References

* R. Savani and B. von Stengel, *Hard-to-solve bimatrix games*, Econometrica 74 (2006), 397–429,
  Section 2 (support systems).
* M. X. Goemans, *Linear Programming*, MIT 18.415/6.854 (1994), §11.2, Theorem 15 (rational basic
  solutions), used through `MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq`.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SupportSystemEncoding

open MathlibExt.GameTheory.SupportEnumeration MathlibExt.GameTheory.LemkeHowsonWanted Convexity
open scoped Matrix

/-- The two normalization equations: total weight of the row player and of the column player. -/
inductive Total
  /-- `Σ x = 1`. -/
  | x
  /-- `Σ y = 1`. -/
  | y
  deriving DecidableEq

instance : Fintype Total := ⟨{.x, .y}, fun t => by cases t <;> simp⟩

/-- The four nonnegative parts of the two free levels: `u = u⁺ - u⁻` and `v = v⁺ - v⁻`. -/
inductive Level
  /-- `u⁺`. -/
  | uPos
  /-- `u⁻`. -/
  | uNeg
  /-- `v⁺`. -/
  | vPos
  /-- `v⁻`. -/
  | vNeg
  deriving DecidableEq

instance : Fintype Level := ⟨{.uPos, .uNeg, .vPos, .vNeg}, fun l => by cases l <;> simp⟩

/-- Variables of the encoded system: `x`, `y`, the level parts, the row slacks `sA` and the
column slacks `sB`. -/
abbrev Col (M N : Type*) := M ⊕ N ⊕ Level ⊕ M ⊕ N

/-- Equations of the encoded system: the two totals, one payoff equation per row and per column,
and one support equation per row and per column. -/
abbrev Row (M N : Type*) := Total ⊕ M ⊕ N ⊕ M ⊕ N

variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

section Ring

variable {K : Type*} [CommRing K]

/-- The coefficient matrix for the support system, with scaled payoff matrices `A` and `B`.
In each row payoff equation the coefficients of `uPos` and `uNeg` are `-D` and `D`; in each
column payoff equation the coefficients of `vPos` and `vNeg` are `-D` and `D`. The matching
slack has coefficient `D` in each payoff equation. -/
def encMatrix (A B : M → N → K) (I : Finset M) (J : Finset N) (D : K) :
    Matrix (Row M N) (Col M N) K :=
  Matrix.of fun r c =>
    match r, c with
    | .inl .x, .inl _ => 1
    | .inl .y, .inr (.inl _) => 1
    | .inr (.inl i), .inr (.inl j) => A i j
    | .inr (.inl _), .inr (.inr (.inl .uPos)) => -D
    | .inr (.inl _), .inr (.inr (.inl .uNeg)) => D
    | .inr (.inl i), .inr (.inr (.inr (.inl i'))) => if i = i' then D else 0
    | .inr (.inr (.inl j)), .inl i => B i j
    | .inr (.inr (.inl _)), .inr (.inr (.inl .vPos)) => -D
    | .inr (.inr (.inl _)), .inr (.inr (.inl .vNeg)) => D
    | .inr (.inr (.inl j)), .inr (.inr (.inr (.inr j'))) => if j = j' then D else 0
    | .inr (.inr (.inr (.inl i))), .inl i' => if i = i' then (if i ∈ I then 0 else 1) else 0
    | .inr (.inr (.inr (.inl i))), .inr (.inr (.inr (.inl i'))) =>
        if i = i' then (if i ∈ I then 1 else 0) else 0
    | .inr (.inr (.inr (.inr j))), .inr (.inl j') =>
        if j = j' then (if j ∈ J then 0 else 1) else 0
    | .inr (.inr (.inr (.inr j))), .inr (.inr (.inr (.inr j'))) =>
        if j = j' then (if j ∈ J then 1 else 0) else 0
    | _, _ => 0

/-- The right-hand side of the encoded system: `1` for the two totals, `0` elsewhere. -/
def encRhs : Row M N → K
  | .inl _ => 1
  | .inr _ => 0

/-- The value of every equation of the encoded system at a vector `z`. -/
def rowVal (A B : M → N → K) (I : Finset M) (J : Finset N) (D : K) (z : Col M N → K) :
    Row M N → K
  | .inl .x => ∑ i, z (.inl i)
  | .inl .y => ∑ j, z (.inr (.inl j))
  | .inr (.inl i) => ∑ j, A i j * z (.inr (.inl j)) - D * z (.inr (.inr (.inl .uPos))) +
      D * z (.inr (.inr (.inl .uNeg))) + D * z (.inr (.inr (.inr (.inl i))))
  | .inr (.inr (.inl j)) => ∑ i, B i j * z (.inl i) - D * z (.inr (.inr (.inl .vPos))) +
      D * z (.inr (.inr (.inl .vNeg))) + D * z (.inr (.inr (.inr (.inr j))))
  | .inr (.inr (.inr (.inl i))) => if i ∈ I then z (.inr (.inr (.inr (.inl i)))) else z (.inl i)
  | .inr (.inr (.inr (.inr j))) =>
      if j ∈ J then z (.inr (.inr (.inr (.inr j)))) else z (.inr (.inl j))

/-- Helper: the sum over the four level parts. -/
private theorem sum_level {β : Type*} [AddCommMonoid β] (f : Level → β) :
    ∑ l, f l = f .uPos + f .uNeg + f .vPos + f .vNeg := by
  change ∑ l ∈ {.uPos, .uNeg, .vPos, .vNeg}, f l = _
  simp [add_assoc]

/-- For finite row and column action sets over a commutative ring, multiplying the coefficient
matrix `encMatrix A B I J D` by `z` gives `rowVal A B I J D z`, the vector of equation values. -/
theorem encMatrix_mulVec (A B : M → N → K) (I : Finset M) (J : Finset N) (D : K)
    (z : Col M N → K) : encMatrix A B I J D *ᵥ z = rowVal A B I J D z := by
  funext r
  rcases r with (_ | _) | i | j | i | j
  · simp [encMatrix, rowVal, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [encMatrix, rowVal, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [encMatrix, rowVal, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_level,
      ite_mul, Finset.sum_ite_eq]
    ring
  · simp [encMatrix, rowVal, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_level,
      ite_mul, Finset.sum_ite_eq]
    ring
  · by_cases hi : i ∈ I <;>
      simp [encMatrix, rowVal, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        ite_mul, Finset.sum_ite_eq, hi]
  · by_cases hj : j ∈ J <;>
      simp [encMatrix, rowVal, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        ite_mul, Finset.sum_ite_eq, hj]

omit [Fintype M] [Fintype N] in
/-- Over a field `K` of characteristic zero, casting `encMatrix A B I J D` entrywise from `ℚ`
gives the coefficient matrix formed by casting `A`, `B` and `D` to `K` and keeping `I`, `J`. -/
theorem encMatrix_map_ratCast {K : Type*} [Field K] [CharZero K] (A B : M → N → ℚ)
    (I : Finset M) (J : Finset N) (D : ℚ) :
    (encMatrix A B I J D).map (Rat.cast : ℚ → K) =
      encMatrix (fun i j => (A i j : K)) (fun i j => (B i j : K)) I J (D : K) := by
  ext r c
  rcases r with (_ | _) | i | j | i | j <;> rcases c with i' | j' | (_ | _ | _ | _) | i' | j' <;>
    simp [encMatrix, apply_ite (Rat.cast : ℚ → K)]

omit [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N] in
/-- For a field `K` of characteristic zero, the pointwise cast of the rational right-hand side
`encRhs` to `K` equals `encRhs` over `K`: both give `1` on the normalization rows and `0`
elsewhere. -/
theorem encRhs_ratCast {K : Type*} [Field K] [CharZero K] :
    (fun r => ((encRhs r : ℚ) : K)) = (encRhs : Row M N → K) := by
  funext r
  rcases r with _ | _ <;> simp [encRhs]

end Ring

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The vector encoding a candidate `(x, y, u, v)`. It splits each payoff level into positive and
negative parts and adds slacks `u - (Ay)ᵢ` and `v - (Bᵀx)ⱼ`. If the candidate solves the support
system, the encoded vector is nonnegative. -/
def encode (A B : M → N → K) (x : M → K) (y : N → K) (u v : K) : Col M N → K
  | .inl i => x i
  | .inr (.inl j) => y j
  | .inr (.inr (.inl .uPos)) => max u 0
  | .inr (.inr (.inl .uNeg)) => max (-u) 0
  | .inr (.inr (.inl .vPos)) => max v 0
  | .inr (.inr (.inl .vNeg)) => max (-v) 0
  | .inr (.inr (.inr (.inl i))) => u - ∑ j, A i j * y j
  | .inr (.inr (.inr (.inr j))) => v - ∑ i, x i * B i j

/-- The row weights of a vector of the encoded system. -/
def decodeX (z : Col M N → K) : M → K := fun i => z (.inl i)

/-- The column weights of a vector of the encoded system. -/
def decodeY (z : Col M N → K) : N → K := fun j => z (.inr (.inl j))

/-- The row level `u = u⁺ - u⁻` of a vector of the encoded system. -/
def decodeU (z : Col M N → K) : K := z (.inr (.inr (.inl .uPos))) - z (.inr (.inr (.inl .uNeg)))

/-- The column level `v = v⁺ - v⁻` of a vector of the encoded system. -/
def decodeV (z : Col M N → K) : K := z (.inr (.inr (.inl .vPos))) - z (.inr (.inr (.inl .vNeg)))

variable {A B : M → N → K} {I : Finset M} {J : Finset N} {x : M → K} {y : N → K} {u v : K}

omit [DecidableEq M] [DecidableEq N] in
/-- Decoding inverts encoding: the weights are read back and `u⁺ - u⁻ = u`, `v⁺ - v⁻ = v`. -/
theorem decode_encode :
    decodeX (encode A B x y u v) = x ∧ decodeY (encode A B x y u v) = y ∧
      decodeU (encode A B x y u v) = u ∧ decodeV (encode A B x y u v) = v :=
  ⟨rfl, rfl, max_zero_sub_max_neg_zero_eq_self u, max_zero_sub_max_neg_zero_eq_self v⟩

omit [DecidableEq M] [DecidableEq N] in
/-- The encoding of a solution is nonnegative. -/
theorem encode_nonneg (h : SupportSystem A B I J x y u v) : 0 ≤ encode A B x y u v := by
  obtain ⟨hx0, -, -, hy0, -, -, -, hAle, -, hBle⟩ := h
  rintro (i | j | (_ | _ | _ | _) | i | j) <;> simp only [encode, Pi.zero_apply]
  · exact hx0 i
  · exact hy0 j
  all_goals first
    | exact le_max_right _ _
    | exact sub_nonneg.mpr (hAle i)
    | exact sub_nonneg.mpr (hBle j)

/-- **Forward direction.** The encoding of a solution of the support system solves the encoded
system with scale `D`, whose payoff equations carry `A' = D • A` and `B' = D • B`. -/
theorem encMatrix_mulVec_encode {A' B' : M → N → K} {D : K} (hA : ∀ i j, A' i j = D * A i j)
    (hB : ∀ i j, B' i j = D * B i j) (h : SupportSystem A B I J x y u v) :
    encMatrix A' B' I J D *ᵥ encode A B x y u v = encRhs := by
  obtain ⟨-, hx1, hxI, -, hy1, hyJ, hAu, -, hBv, -⟩ := h
  rw [encMatrix_mulVec]
  funext r
  rcases r with (_ | _) | i | j | i | j
  · simpa [rowVal, encode, encRhs] using hx1
  · simpa [rowVal, encode, encRhs] using hy1
  · simp only [rowVal, encode, encRhs, hA]
    have hm := max_zero_sub_max_neg_zero_eq_self u
    have hs : ∑ j, D * A i j * y j = D * ∑ j, A i j * y j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs]
    linear_combination (-D) * hm
  · simp only [rowVal, encode, encRhs, hB]
    have hm := max_zero_sub_max_neg_zero_eq_self v
    have hs : ∑ i, D * B i j * x i = D * ∑ i, x i * B i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs]
    linear_combination (-D) * hm
  · simp only [rowVal, encode, encRhs]
    split_ifs with hi
    · rw [hAu i hi, sub_self]
    · exact hxI i hi
  · simp only [rowVal, encode, encRhs]
    split_ifs with hj
    · rw [hBv j hj, sub_self]
    · exact hyJ j hj

/-- **Reverse direction.** Every nonnegative solution of the encoded system with a nonzero scale
decodes to a solution of the support system, with `u = u⁺ - u⁻` and `v = v⁺ - v⁻`. -/
theorem supportSystem_decode {A' B' : M → N → K} {D : K} (hD : D ≠ 0)
    (hA : ∀ i j, A' i j = D * A i j) (hB : ∀ i j, B' i j = D * B i j) {z : Col M N → K}
    (hz : 0 ≤ z) (h : encMatrix A' B' I J D *ᵥ z = encRhs) :
    SupportSystem A B I J (decodeX z) (decodeY z) (decodeU z) (decodeV z) := by
  rw [encMatrix_mulVec] at h
  have row := fun r => congrFun h r
  have pay : ∀ i, ∑ j, A i j * decodeY z j - decodeU z + z (.inr (.inr (.inr (.inl i)))) = 0 := by
    intro i
    have h1 := row (.inr (.inl i))
    simp only [rowVal, encRhs, hA] at h1
    have hs : ∑ j, D * A i j * z (.inr (.inl j)) = D * ∑ j, A i j * decodeY z j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [decodeY]; ring
    rw [hs] at h1
    have : D * (∑ j, A i j * decodeY z j - decodeU z + z (.inr (.inr (.inr (.inl i))))) = 0 := by
      rw [← h1, decodeU]; ring
    exact (mul_eq_zero.mp this).resolve_left hD
  have payB : ∀ j, ∑ i, decodeX z i * B i j - decodeV z + z (.inr (.inr (.inr (.inr j)))) = 0 := by
    intro j
    have h1 := row (.inr (.inr (.inl j)))
    simp only [rowVal, encRhs, hB] at h1
    have hs : ∑ i, D * B i j * z (.inl i) = D * ∑ i, decodeX z i * B i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [decodeX]; ring
    rw [hs] at h1
    have : D * (∑ i, decodeX z i * B i j - decodeV z + z (.inr (.inr (.inr (.inr j))))) = 0 := by
      rw [← h1, decodeV]; ring
    exact (mul_eq_zero.mp this).resolve_left hD
  have suppA : ∀ i, (if i ∈ I then z (.inr (.inr (.inr (.inl i)))) else z (.inl i)) = 0 :=
    fun i => by simpa [rowVal, encRhs] using row (.inr (.inr (.inr (.inl i))))
  have suppB : ∀ j, (if j ∈ J then z (.inr (.inr (.inr (.inr j)))) else z (.inr (.inl j))) = 0 :=
    fun j => by simpa [rowVal, encRhs] using row (.inr (.inr (.inr (.inr j))))
  refine ⟨fun i => hz (.inl i), by simpa [rowVal, encRhs, decodeX] using row (.inl .x),
    fun i hi => by simpa [hi, decodeX] using suppA i, fun j => hz (.inr (.inl j)),
    by simpa [rowVal, encRhs, decodeY] using row (.inl .y),
    fun j hj => by simpa [hj, decodeY] using suppB j, fun i hi => ?_, fun i => ?_,
    fun j hj => ?_, fun j => ?_⟩
  · have hs : z (.inr (.inr (.inr (.inl i)))) = 0 := by simpa [hi] using suppA i
    linear_combination pay i - hs
  · have h0 : 0 ≤ z (.inr (.inr (.inr (.inl i)))) := hz _
    linarith [pay i]
  · have hs : z (.inr (.inr (.inr (.inr j)))) = 0 := by simpa [hj] using suppB j
    linear_combination payB j - hs
  · have h0 : 0 ≤ z (.inr (.inr (.inr (.inr j)))) := hz _
    linarith [payB j]

end Field

/-! ### Rational witnesses -/

omit [DecidableEq M] [DecidableEq N] in
/-- **Real-to-rational bridge.** A support system with rational payoffs `A`, `B` and outer
supports `I`, `J` that has a real solution has a rational solution, for the same `I` and `J`. -/
theorem exists_rat_supportSystem_of_real {A B : M → N → ℚ} {I : Finset M} {J : Finset N}
    {x : M → ℝ} {y : N → ℝ} {u v : ℝ}
    (h : SupportSystem (realMatrix A) (realMatrix B) I J x y u v) :
    ∃ (x' : M → ℚ) (y' : N → ℚ) (u' v' : ℚ), SupportSystem A B I J x' y' u' v' := by
  classical
  have hz := encode_nonneg h
  have hE := encMatrix_mulVec_encode (A' := realMatrix A) (B' := realMatrix B) (D := 1)
    (fun i j => (one_mul _).symm) (fun i j => (one_mul _).symm) h
  have hmap : (encMatrix A B I J (1 : ℚ)).map (Rat.cast : ℚ → ℝ) =
      encMatrix (realMatrix A) (realMatrix B) I J 1 := by
    rw [encMatrix_map_ratCast, Rat.cast_one]
    rfl
  rw [← hmap, ← encRhs_ratCast] at hE
  obtain ⟨q, hq, hEq⟩ := MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq
    (encMatrix A B I J (1 : ℚ)) encRhs hz hE
  exact ⟨_, _, _, _, supportSystem_decode one_ne_zero (fun i j => (one_mul _).symm)
    (fun i j => (one_mul _).symm) hq hEq⟩

omit [DecidableEq M] [DecidableEq N] in
/-- **Rational equilibria.** If a bimatrix game with rational payoffs has a real Nash
equilibrium `(σ, τ)`, it has a Nash equilibrium with rational weights whose supports lie inside
those of `σ` and `τ`. -/
theorem exists_rat_isBimatrixNash_of_isBimatrixNash {A B : M → N → ℚ} {σ : StdSimplex ℝ M}
    {τ : StdSimplex ℝ N} (h : IsBimatrixNash (realMatrix A) (realMatrix B) σ τ) :
    ∃ (x : M → ℚ) (y : N → ℚ) (σ' : StdSimplex ℝ M) (τ' : StdSimplex ℝ N),
      (⇑σ'.weights = fun i => (x i : ℝ)) ∧ (⇑τ'.weights = fun j => (y j : ℝ)) ∧
      IsBimatrixNash (realMatrix A) (realMatrix B) σ' τ' ∧
      σ'.weights.support ⊆ σ.weights.support ∧ τ'.weights.support ⊆ τ.weights.support := by
  obtain ⟨u, v, hs⟩ := (isBimatrixNash_iff_exists_supportSystem _ _ σ τ).mp h
  obtain ⟨x, y, u', v', hq⟩ := exists_rat_supportSystem_of_real hs
  obtain ⟨σ', τ', hσ, hτ, hN⟩ := hq.ratCast.exists_isBimatrixNash
  obtain ⟨-, -, hxI, -, -, hyJ, -⟩ := hq
  refine ⟨x, y, σ', τ', hσ, hτ, hN, fun i hi => ?_, fun j hj => ?_⟩
  · by_contra hc
    exact (Finsupp.mem_support_iff.mp hi) (by rw [hσ]; simp [hxI i hc])
  · by_contra hc
    exact (Finsupp.mem_support_iff.mp hj) (by rw [hτ]; simp [hyJ j hc])

/-! ### Existence of equilibria and of rational equilibria -/

section Existence

/-- The action types of the two-player game of a bimatrix game: player `false` picks a row and
player `true` a column. -/
private def bimatrixActions (M N : Type) : Bool → Type
  | false => M
  | true => N

private instance bimatrixActions_fintype (M N : Type) [Fintype M] [Fintype N] (b : Bool) :
    Fintype (bimatrixActions M N b) := by
  cases b
  · exact (inferInstance : Fintype M)
  · exact (inferInstance : Fintype N)

private instance bimatrixActions_nonempty (M N : Type) [Nonempty M] [Nonempty N] (b : Bool) :
    Nonempty (bimatrixActions M N b) := by
  cases b
  · exact (inferInstance : Nonempty M)
  · exact (inferInstance : Nonempty N)

/-- The payoffs of the two-player game of the bimatrix game `(A, B)`. -/
private def bimatrixPayoffs {M N : Type} (A B : M → N → ℝ) :
    Bool → (∀ b, bimatrixActions M N b) → ℝ
  | false, a => A (a false) (a true)
  | true, a => B (a false) (a true)

/-- Pure profiles of the two-player game are pairs of actions. -/
private def bimatrixProfileEquiv (M N : Type) : (∀ b, bimatrixActions M N b) ≃ M × N where
  toFun a := (a false, a true)
  invFun p := fun b => match b with
    | false => p.1
    | true => p.2
  left_inv a := by
    funext b
    cases b <;> rfl
  right_inv p := by
    cases p
    rfl

/-- Helper: expected payoffs of the two-player game are the bilinear payoffs. -/
private theorem expectedPayoff_bimatrix {M N : Type} [Fintype M] [Fintype N] (A B : M → N → ℝ)
    (σ : ∀ b, StdSimplex ℝ (bimatrixActions M N b)) (b : Bool) :
    MixedNashExistence.expectedPayoff (bimatrixPayoffs A B) σ b =
      bilinPayoff (fun i j => bimatrixPayoffs A B b ((bimatrixProfileEquiv M N).symm (i, j)))
        (σ false) (σ true) := by
  unfold MixedNashExistence.expectedPayoff bilinPayoff
  rw [Fintype.sum_equiv (bimatrixProfileEquiv M N) _
    (fun x => (σ false).weights x.1 * bimatrixPayoffs A B b
      ((bimatrixProfileEquiv M N).symm x) * (σ true).weights x.2) (fun a => ?_),
    Fintype.sum_prod_type]
  · rfl
  · rw [Fintype.prod_bool]
    have : (bimatrixProfileEquiv M N).symm (bimatrixProfileEquiv M N a) = a :=
      (bimatrixProfileEquiv M N).symm_apply_apply a
    simp only [this]
    change (σ true).weights (a true) * (σ false).weights (a false) * _ =
      (σ false).weights (a false) * _ * (σ true).weights (a true)
    ring

/-- **Nash's theorem for bimatrix games.** Every bimatrix game with finite nonempty strategy sets
has a mixed Nash equilibrium. This is the two-player case of
`MixedNashExistence.exists_isMixedNash`. -/
theorem exists_isBimatrixNash {M N : Type} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]
    (A B : M → N → ℝ) : ∃ (σ : StdSimplex ℝ M) (τ : StdSimplex ℝ N), IsBimatrixNash A B σ τ := by
  obtain ⟨σ, hσ⟩ := MixedNashExistence.exists_isMixedNash (bimatrixPayoffs A B)
  refine ⟨σ false, σ true,
    (isBimatrixNash_iff_forall_pure_deviation_le A B _ _).2 ⟨fun i => ?_, fun j => ?_⟩⟩
  · have h := hσ false (StdSimplex.single i)
    rw [expectedPayoff_bimatrix, expectedPayoff_bimatrix, Function.update_self,
      Function.update_of_ne (by decide : (true : Bool) ≠ false)] at h
    exact h
  · have h := hσ true (StdSimplex.single j)
    rw [expectedPayoff_bimatrix, expectedPayoff_bimatrix, Function.update_self,
      Function.update_of_ne (by decide : (false : Bool) ≠ true)] at h
    exact h

/-- **Rational equilibria exist.** Every bimatrix game with rational payoffs and finite nonempty
strategy sets has a Nash equilibrium whose weights are rational. No bound on their size is
claimed here. -/
theorem exists_rat_isBimatrixNash {M N : Type} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]
    (A B : M → N → ℚ) :
    ∃ (x : M → ℚ) (y : N → ℚ) (σ : StdSimplex ℝ M) (τ : StdSimplex ℝ N),
      (⇑σ.weights = fun i => (x i : ℝ)) ∧ (⇑τ.weights = fun j => (y j : ℝ)) ∧
      IsBimatrixNash (realMatrix A) (realMatrix B) σ τ := by
  obtain ⟨σ, τ, h⟩ := exists_isBimatrixNash (realMatrix A) (realMatrix B)
  obtain ⟨x, y, σ', τ', hσ, hτ, hN, -⟩ := exists_rat_isBimatrixNash_of_isBimatrixNash h
  exact ⟨x, y, σ', τ', hσ, hτ, hN⟩

end Existence

/-! ### Integer data for an explicit bimatrix game -/

section Explicit

open ExplicitGame (ratBitLength)

/-- For any commutative ring `K`, casting every entry of the integer matrix `encMatrix A B I J D`
to `K` gives the coefficient matrix formed from the cast payoff matrices and scale, with the same
outer supports `I`, `J`. -/
theorem encMatrix_map_intCast {M N : Type*} [DecidableEq M] [DecidableEq N] {K : Type*}
    [CommRing K] (A B : M → N → ℤ) (I : Finset M) (J : Finset N) (D : ℤ) :
    (encMatrix A B I J D).map (Int.cast : ℤ → K) =
      encMatrix (fun i j => (A i j : K)) (fun i j => (B i j : K)) I J (D : K) := by
  ext r c
  rcases r with (_ | _) | i | j | i | j <;> rcases c with i' | j' | (_ | _ | _ | _) | i' | j' <;>
    simp [encMatrix, apply_ite (Int.cast : ℤ → K)]

/-- `D • q` as an integer when `q.den ∣ D`: `q.num * (D / q.den)`. -/
def scaleInt (D : ℕ) (q : ℚ) : ℤ := q.num * ((D / q.den : ℕ) : ℤ)

theorem scaleInt_cast {D : ℕ} {q : ℚ} (h : q.den ∣ D) : (scaleInt D q : ℚ) = D * q := by
  obtain ⟨k, rfl⟩ := h
  have hk : q.den * k / q.den = k := Nat.mul_div_cancel_left k q.den_pos
  simp only [scaleInt, hk, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  rw [mul_comm (q.den : ℚ), mul_assoc, Rat.den_mul_eq_num, mul_comm]

theorem abs_scaleInt_le (D : ℕ) (q : ℚ) : |scaleInt D q| ≤ q.num.natAbs * D := by
  rw [scaleInt, abs_mul, Int.abs_natCast, Int.abs_eq_natAbs]
  exact_mod_cast Nat.mul_le_mul_left _ (Nat.div_le_self D q.den)

variable (G : ExplicitBimatrix)

/-- The common denominator of all payoffs: the product of all their denominators. -/
def commonDen : ℕ := ∏ i, ∏ j, (G.rowPayoff i j).den * (G.colPayoff i j).den

theorem commonDen_pos : 0 < commonDen G :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    Nat.mul_pos (G.rowPayoff i j).den_pos (G.colPayoff i j).den_pos

theorem den_rowPayoff_dvd (i : Fin G.rows) (j : Fin G.cols) :
    (G.rowPayoff i j).den ∣ commonDen G :=
  (dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (G.rowPayoff i j).den * (G.colPayoff i j).den)
      (Finset.mem_univ i)))

theorem den_colPayoff_dvd (i : Fin G.rows) (j : Fin G.cols) :
    (G.colPayoff i j).den ∣ commonDen G :=
  (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (G.rowPayoff i j).den * (G.colPayoff i j).den)
      (Finset.mem_univ i)))

/-- The integer coefficient matrix of the encoded support system of `G` at the outer supports
`I`, `J`: the payoff equations carry `D • A` and `D • B` for the common denominator `D`. -/
def intMatrix (I : Finset (Fin G.rows)) (J : Finset (Fin G.cols)) :
    Matrix (Row (Fin G.rows) (Fin G.cols)) (Col (Fin G.rows) (Fin G.cols)) ℤ :=
  encMatrix (fun i j => scaleInt (commonDen G) (G.rowPayoff i j))
    (fun i j => scaleInt (commonDen G) (G.colPayoff i j)) I J (commonDen G : ℤ)

/-- The integer right-hand side of the encoded support system of `G`. -/
def intRhs : Row (Fin G.rows) (Fin G.cols) → ℤ := encRhs

variable {G}
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem intMatrix_map (I : Finset (Fin G.rows)) (J : Finset (Fin G.cols)) :
    (intMatrix G I J).map (Int.cast : ℤ → K) =
      encMatrix (fun i j => (commonDen G : K) * (G.rowPayoff i j : K))
        (fun i j => (commonDen G : K) * (G.colPayoff i j : K)) I J (commonDen G : K) := by
  rw [intMatrix, encMatrix_map_intCast]
  have hA : ∀ (q : ℚ), q.den ∣ commonDen G →
      ((scaleInt (commonDen G) q : ℤ) : K) = (commonDen G : K) * (q : K) := by
    intro q hq
    have := congrArg (Rat.cast : ℚ → K) (scaleInt_cast hq)
    push_cast at this
    exact this
  congr 1
  · funext i j; exact hA _ (den_rowPayoff_dvd G i j)
  · funext i j; exact hA _ (den_colPayoff_dvd G i j)
  · simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem intRhs_map : (fun r => ((intRhs G r : ℤ) : K)) = encRhs := by
  funext r
  rcases r with _ | _ <;> simp [intRhs, encRhs]

/-- **Forward feasibility with integer data.** A solution `(x, y, u, v)` over `K` of the support
system of `G` (payoffs cast to `K`) gives a nonnegative solution of the integer system. -/
theorem intMatrix_mulVec_encode {I : Finset (Fin G.rows)} {J : Finset (Fin G.cols)}
    {x : Fin G.rows → K} {y : Fin G.cols → K} {u v : K}
    (h : SupportSystem (fun i j => (G.rowPayoff i j : K)) (fun i j => (G.colPayoff i j : K))
      I J x y u v) :
    0 ≤ encode (fun i j => (G.rowPayoff i j : K)) (fun i j => (G.colPayoff i j : K)) x y u v ∧
      (intMatrix G I J).map (Int.cast : ℤ → K) *ᵥ
        encode (fun i j => (G.rowPayoff i j : K)) (fun i j => (G.colPayoff i j : K)) x y u v =
        fun r => (intRhs G r : K) := by
  rw [intMatrix_map, intRhs_map]
  exact ⟨encode_nonneg h, encMatrix_mulVec_encode (fun _ _ => rfl) (fun _ _ => rfl) h⟩

/-- **Reverse feasibility with integer data.** Every nonnegative solution over `K` of the integer
system decodes to a solution of the support system of `G` over `K`. -/
theorem supportSystem_decode_int {I : Finset (Fin G.rows)} {J : Finset (Fin G.cols)}
    {z : Col (Fin G.rows) (Fin G.cols) → K} (hz : 0 ≤ z)
    (h : (intMatrix G I J).map (Int.cast : ℤ → K) *ᵥ z = fun r => (intRhs G r : K)) :
    SupportSystem (fun i j => (G.rowPayoff i j : K)) (fun i j => (G.colPayoff i j : K)) I J
      (decodeX z) (decodeY z) (decodeU z) (decodeV z) := by
  rw [intMatrix_map, intRhs_map] at h
  exact supportSystem_decode (by exact_mod_cast (commonDen_pos G).ne') (fun _ _ => rfl)
    (fun _ _ => rfl) hz h

/-! #### Size bounds -/

variable (G)

/-- The table part of the size of `G`: the sum of the sizes of all payoff entries. -/
private def tableSize : ℕ :=
  ∑ i, ∑ j, (ratBitLength (G.rowPayoff i j) + ratBitLength (G.colPayoff i j))

private theorem tableSize_le_size : tableSize G ≤ G.size := by
  rw [ExplicitBimatrix.size_eq, tableSize]
  omega

/-- Every payoff table has `rows * cols` cells, each contributing at least `4` to the size. -/
theorem four_mul_rows_mul_cols_le_size : 4 * (G.rows * G.cols) ≤ G.size := by
  refine le_trans ?_ (tableSize_le_size G)
  have h : ∀ i j, 4 ≤ ratBitLength (G.rowPayoff i j) + ratBitLength (G.colPayoff i j) :=
    fun i j => by
      have := ExplicitGame.two_le_ratBitLength (G.rowPayoff i j)
      have := ExplicitGame.two_le_ratBitLength (G.colPayoff i j)
      omega
  calc 4 * (G.rows * G.cols) = ∑ _i : Fin G.rows, ∑ _j : Fin G.cols, 4 := by
        simp [Finset.sum_const, Finset.card_univ]; ring
    _ ≤ tableSize G := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

theorem rows_le_size : G.rows ≤ G.size := by
  have := four_mul_rows_mul_cols_le_size G
  have := Nat.le_mul_of_pos_right G.rows G.cols_pos
  omega

theorem cols_le_size : G.cols ≤ G.size := by
  have := four_mul_rows_mul_cols_le_size G
  have := Nat.le_mul_of_pos_left G.cols G.rows_pos
  omega

/-- The encoded system has `2 + 2 * rows + 2 * cols` equations. -/
theorem card_row :
    Fintype.card (Row (Fin G.rows) (Fin G.cols)) = 2 + 2 * G.rows + 2 * G.cols := by
  have : Fintype.card Total = 2 := rfl
  simp only [Row, Fintype.card_sum, Fintype.card_fin, this]
  ring

/-- The encoded system has `4 + 2 * rows + 2 * cols` variables. -/
theorem card_col :
    Fintype.card (Col (Fin G.rows) (Fin G.cols)) = 4 + 2 * G.rows + 2 * G.cols := by
  have : Fintype.card Level = 4 := rfl
  simp only [Col, Fintype.card_sum, Fintype.card_fin, this]
  ring

theorem card_row_le : Fintype.card (Row (Fin G.rows) (Fin G.cols)) ≤ 4 * G.size + 2 := by
  rw [card_row]; have := rows_le_size G; have := cols_le_size G; omega

theorem card_col_le : Fintype.card (Col (Fin G.rows) (Fin G.cols)) ≤ 4 * G.size + 4 := by
  rw [card_col]; have := rows_le_size G; have := cols_le_size G; omega

/-- Helper: a natural number is below two to the power of its binary length. -/
private theorem le_two_pow_size (n : ℕ) : n ≤ 2 ^ n.size := (Nat.lt_size_self n).le

/-- The sum of the binary lengths of all denominators. -/
private def denSize : ℕ :=
  ∑ i, ∑ j, ((G.rowPayoff i j).den.size + (G.colPayoff i j).den.size)

private theorem commonDen_le : commonDen G ≤ 2 ^ denSize G := by
  rw [commonDen, denSize, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod fun j _ => ?_
  rw [pow_add]
  exact Nat.mul_le_mul (le_two_pow_size _) (le_two_pow_size _)

private theorem numSize_add_denSize_le (q : ℚ)
    (hq : ∃ i j, q = G.rowPayoff i j ∨ q = G.colPayoff i j) :
    q.num.natAbs.size + denSize G ≤ tableSize G := by
  obtain ⟨i₀, j₀, hq⟩ := hq
  have key : ∀ i j, (G.rowPayoff i j).den.size + (G.colPayoff i j).den.size +
      ((G.rowPayoff i j).num.natAbs.size + (G.colPayoff i j).num.natAbs.size) ≤
      ratBitLength (G.rowPayoff i j) + ratBitLength (G.colPayoff i j) := by
    intro i j; simp only [ratBitLength]; omega
  have hsum : denSize G + ∑ i, ∑ j, ((G.rowPayoff i j).num.natAbs.size +
      (G.colPayoff i j).num.natAbs.size) ≤ tableSize G := by
    rw [denSize, tableSize, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => key i j
  have hsingle : q.num.natAbs.size ≤ ∑ i, ∑ j, ((G.rowPayoff i j).num.natAbs.size +
      (G.colPayoff i j).num.natAbs.size) := by
    have h1 : q.num.natAbs.size ≤ (G.rowPayoff i₀ j₀).num.natAbs.size +
        (G.colPayoff i₀ j₀).num.natAbs.size := by rcases hq with rfl | rfl <;> omega
    refine h1.trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i₀))
    exact Finset.single_le_sum (f := fun j => (G.rowPayoff i₀ j).num.natAbs.size +
      (G.colPayoff i₀ j).num.natAbs.size) (fun j _ => Nat.zero_le _) (Finset.mem_univ j₀)
  omega

private theorem abs_scaleInt_payoff_le (q : ℚ)
    (hq : ∃ i j, q = G.rowPayoff i j ∨ q = G.colPayoff i j) :
    |scaleInt (commonDen G) q| ≤ 2 ^ G.size := by
  refine (abs_scaleInt_le _ q).trans ?_
  have h1 : q.num.natAbs * commonDen G ≤ 2 ^ (q.num.natAbs.size + denSize G) := by
    rw [pow_add]; exact Nat.mul_le_mul (le_two_pow_size _) (commonDen_le G)
  have h2 : 2 ^ (q.num.natAbs.size + denSize G) ≤ 2 ^ G.size :=
    Nat.pow_le_pow_right (by norm_num)
      ((numSize_add_denSize_le G q hq).trans (tableSize_le_size G))
  exact_mod_cast h1.trans h2

private theorem commonDen_le_two_pow_size : commonDen G ≤ 2 ^ G.size := by
  refine (commonDen_le G).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have := numSize_add_denSize_le G (G.rowPayoff ⟨0, G.rows_pos⟩ ⟨0, G.cols_pos⟩)
    ⟨_, _, Or.inl rfl⟩
  have := tableSize_le_size G
  omega

/-- **Coefficient bound.** The absolute value of every coefficient of the integer system is at
most `2 ^ G.size`. This upper bound is exponential in `G.size`; the absolute value of each
coefficient needs at most `G.size + 1` bits. -/
theorem abs_intMatrix_le (I : Finset (Fin G.rows)) (J : Finset (Fin G.cols)) (r c) :
    |intMatrix G I J r c| ≤ 2 ^ G.size := by
  have hD : |(commonDen G : ℤ)| ≤ 2 ^ G.size := by
    rw [Int.abs_natCast]; exact_mod_cast commonDen_le_two_pow_size G
  have h1 : (1 : ℤ) ≤ 2 ^ G.size := one_le_pow₀ (by norm_num)
  rcases r with (_ | _) | i | j | i | j <;> rcases c with i' | j' | (_ | _ | _ | _) | i' | j' <;>
    simp only [intMatrix, encMatrix, Matrix.of_apply] <;>
    (try split_ifs) <;>
    first
      | (simp; done)
      | simpa using h1
      | simpa using hD
      | exact abs_scaleInt_payoff_le G _ ⟨_, _, Or.inl rfl⟩
      | exact abs_scaleInt_payoff_le G _ ⟨_, _, Or.inr rfl⟩

/-- Every right-hand side of the integer system has absolute value at most `2 ^ G.size`. -/
theorem abs_intRhs_le (r) : |intRhs G r| ≤ 2 ^ G.size := by
  have h1 : (1 : ℤ) ≤ 2 ^ G.size := one_le_pow₀ (by norm_num)
  rcases r with _ | _
  · simpa [intRhs, encRhs] using h1
  · simp [intRhs, encRhs]

end Explicit

/-! ### Bit lengths of decoded differences -/

/-- **Bit length of a difference.** Suppose the absolute numerators and denominators of the
reduced fractions `a` and `b` each use at most `k` bits. In lowest terms, the absolute numerator
of `a - b` uses at most `2 * k + 1` bits and the denominator uses at most `2 * k` bits. -/
theorem size_sub_le {a b : ℚ} {k : ℕ} (ha : a.num.natAbs.size ≤ k) (ha' : a.den.size ≤ k)
    (hb : b.num.natAbs.size ≤ k) (hb' : b.den.size ≤ k) :
    (a - b).num.natAbs.size ≤ 2 * k + 1 ∧ (a - b).den.size ≤ 2 * k := by
  rw [Nat.size_le] at ha ha' hb hb'
  have hden : (a - b).den ≤ a.den * b.den := by
    have := Rat.add_den_dvd a (-b)
    rw [Rat.neg_den, ← sub_eq_add_neg] at this
    exact Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) this
  refine ⟨Nat.size_le.mpr ?_, Nat.size_le.mpr ?_⟩
  · -- `|num (a - b)| = |a - b| * den (a - b) ≤ (|a| + |b|) * da * db = |na| db + |nb| da`
    have hq : ((a - b).num.natAbs : ℚ) = |a - b| * (a - b).den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.den_mul_eq_num, abs_mul, mul_comm,
        Nat.abs_cast]
    have hna : (a.num.natAbs : ℚ) = |a| * a.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.den_mul_eq_num, abs_mul, mul_comm, Nat.abs_cast]
    have hnb : (b.num.natAbs : ℚ) = |b| * b.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.den_mul_eq_num, abs_mul, mul_comm, Nat.abs_cast]
    have hle : ((a - b).num.natAbs : ℚ) ≤ a.num.natAbs * b.den + b.num.natAbs * a.den := by
      rw [hq, hna, hnb]
      have h1 : |a - b| ≤ |a| + |b| := abs_sub _ _
      have h2 : ((a - b).den : ℚ) ≤ a.den * b.den := by exact_mod_cast hden
      have h0 : (0 : ℚ) ≤ |a - b| := abs_nonneg _
      calc |a - b| * ((a - b).den : ℚ) ≤ (|a| + |b|) * (a.den * b.den) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = |a| * a.den * b.den + |b| * b.den * a.den := by ring
    have hlt : a.num.natAbs * b.den + b.num.natAbs * a.den < 2 ^ (2 * k + 1) := by
      have e : 2 ^ (2 * k + 1) = 2 ^ k * 2 ^ k + 2 ^ k * 2 ^ k := by ring
      rw [e]
      exact Nat.add_lt_add (Nat.mul_lt_mul'' ha hb') (Nat.mul_lt_mul'' hb ha')
    have hlt' : ((a.num.natAbs : ℚ) * b.den + b.num.natAbs * a.den) < (2 : ℚ) ^ (2 * k + 1) := by
      exact_mod_cast hlt
    have hfin : ((a - b).num.natAbs : ℚ) < (2 : ℚ) ^ (2 * k + 1) := hle.trans_lt hlt'
    exact_mod_cast hfin
  · calc (a - b).den ≤ a.den * b.den := hden
      _ < 2 ^ k * 2 ^ k := Nat.mul_lt_mul'' ha' hb'
      _ = 2 ^ (2 * k) := by ring

end MathlibExt.GameTheory.SupportSystemEncoding
