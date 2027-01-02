/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.LinearCombination

/-!
# Prescribing binary values on Laurent binomials

At primitive roots of odd order we count zeros minus poles modulo two. On odd positive
binomials the resulting vectors form a divisibility matrix. A largest-index argument
gives independence, so a linear functional can prescribe all those values at once.
-/

noncomputable section

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel

/-- The field of two elements. -/
public abbrev F := ZMod 2

/-- The rational function field over the algebraic closure of the binary field. -/
public abbrev K := RatFunc (AlgebraicClosure F)

/-- The Laurent binomial of signed index `n`. -/
@[expose] public def bin (n : ℤ) : K := 1 + RatFunc.X ^ n

private abbrev E := AlgebraicClosure F
private abbrev J := {n : ℕ // Odd n}

/-- Apply `HasEnoughRootsOfUnity.exists_isPrimitiveRoot` at an odd order. -/
private theorem root (i : J) : ∃ z : E, IsPrimitiveRoot z i.val := by
  have hi : (i.val : F) = 1 := by
    rw [CharTwo.natCast_eq_ite, ite_eq_right (Nat.not_even_iff_odd.mpr i.prop)]
  let : NeZero (i.val : F) := ⟨hi ▸ one_ne_zero⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot E i.val

private def z (i : J) : E := (root i).choose

private def B (n : ℕ) : (Polynomial E) := 1 + Polynomial.X ^ n

private def mult (x : K) (i : J) : F :=
  (x.num.rootMultiplicity (z i) : F) - x.denom.rootMultiplicity (z i)

private theorem mult_mul (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    mult (x * y) = mult x + mult y := by
  funext i
  have hn := RatFunc.num_ne_zero (mul_ne_zero hx hy)
  have hnx := RatFunc.num_ne_zero hx
  have hny := RatFunc.num_ne_zero hy
  have e := congrArg (Polynomial.rootMultiplicity (z i)) (RatFunc.num_denom_mul x y)
  simp only [Polynomial.rootMultiplicity_mul (mul_ne_zero hn
      (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y))),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hnx hny) (RatFunc.denom_ne_zero
      (x * y))),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.denom_ne_zero x)
      (RatFunc.denom_ne_zero y)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hnx hny)] at e
  have ee := congrArg (Nat.cast (R := F)) e
  simp only [Nat.cast_add] at ee
  simp only [mult, Pi.add_apply]
  linear_combination ee

/-- For positive indices the characteristic-two binomial is nonzero by
`Polynomial.X_pow_sub_C_ne_zero`. -/
private theorem B_ne {n : ℕ} (hn : n ≠ 0) : B n ≠ 0 := by
  simpa only [B, map_one, CharTwo.sub_eq_add, add_comm] using
    Polynomial.X_pow_sub_C_ne_zero (R := E) (Nat.pos_of_ne_zero hn) 1

private theorem count (i j : J) :
    (B j.val).rootMultiplicity (z i) = if i.val ∣ j.val then 1 else 0 := by
  have hz : IsPrimitiveRoot (z i) i.val := (root i).choose_spec
  have hi : i.val ≠ 0 := by have := i.prop; rintro h; simp [h] at this
  have hj : j.val ≠ 0 := by have := j.prop; rintro h; simp [h] at this
  have hnj : (j.val : E) = 1 := by
    rw [CharTwo.natCast_eq_ite, ite_eq_right (Nat.not_even_iff_odd.mpr j.prop)]
  have hr : Polynomial.IsRoot (B j.val) (z i) ↔ i.val ∣ j.val := by
    rw [Polynomial.IsRoot.def, B, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, add_eq_zero_iff_neg_eq,
      CharTwo.neg_eq, eq_comm, hz.pow_eq_one_iff_dvd]
  split_ifs with h
  · have hp := (Polynomial.rootMultiplicity_pos (B_ne hj)).2 (hr.mpr h)
    have hd : ¬ Polynomial.IsRoot (Polynomial.derivative (B j.val)) (z i) := by
      simp [Polynomial.IsRoot.def, B, Polynomial.derivative_X_pow, hnj,
         pow_ne_zero _ (hz.ne_zero hi)]
    have hl := mt (Polynomial.one_lt_rootMultiplicity_iff_isRoot (B_ne hj)).mp
      (fun h => hd h.2)
    omega
  · exact Polynomial.rootMultiplicity_eq_zero (hr.not.mpr h)

private def v (j : J) := mult (algebraMap (Polynomial E) K (B j.val))

private theorem v_apply (j i : J) : v j i = if i.val ∣ j.val then 1 else 0 := by
  have h : (1 : (Polynomial E)).rootMultiplicity (z i) = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp)
  simp [v, mult, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, count, h]

private theorem indep : LinearIndependent F v := by
  classical
  rw [linearIndependent_iff']
  intro s g h i hi
  by_contra hgi
  let r := s.filter fun j => g j ≠ 0
  have hr : r.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  let k := r.max' hr
  obtain ⟨hk, hkg⟩ := Finset.mem_filter.mp (show k ∈ r from r.max'_mem hr)
  have e := congrFun h k
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem k hk] at e
  · simp [v_apply, hkg] at e
  · intro j hj hjk
    by_cases hz : g j = 0
    · simp [hz]
    have hjk' : j ≤ k := Finset.le_max' r j (Finset.mem_filter.mpr ⟨hj, hz⟩)
    have hd : ¬ k.val ∣ j.val := by
      intro hd
      have hjp : 0 < j.val := Nat.pos_of_ne_zero (by have := j.prop; rintro he; simp [he] at this)
      exact hjk (le_antisymm hjk' (show k.val ≤ j.val from Nat.le_of_dvd hjp hd))
    simp [v_apply, hd]

private theorem prescribe (b : J → F) : ∃ L : (J → F) →ₗ[F] F, ∀ j, L (v j) = b j := by
  obtain ⟨L, hL⟩ := ((Finsupp.linearCombination F b).comp indep.repr).exists_extend
  refine ⟨L, fun j => ?_⟩
  let w : Submodule.span F (Set.range v) := ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  have e := LinearMap.congr_fun hL w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, indep.repr_eq_single j w rfl,
    Finsupp.linearCombination_single, one_smul] at e
  exact e

private theorem bin_nat (n : ℕ) :
    bin n = algebraMap (Polynomial E) K (B n) := by
  simp [bin, B, RatFunc.algebraMap_X]

private theorem bin_neg (n : ℤ) : bin (-n) = RatFunc.X ^ (-n) * bin n := by
  rw [bin, bin, mul_add, mul_one, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel,
    zpow_zero, add_comm]

/-- Every Laurent binomial of nonzero index is nonzero. -/
public theorem bin_ne {n : ℤ} (hn : n ≠ 0) : bin n ≠ 0 := by
  have hn' (m : ℕ) (hm : m ≠ 0) : bin m ≠ 0 := by
    rw [bin_nat]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective E)).mpr (B_ne hm)
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact hn' m (by omega)
  · rw [bin_neg]
    exact mul_ne_zero (zpow_ne_zero _ RatFunc.X_ne_zero) (hn' m (by omega))

private theorem mult_X (d : ℤ) : mult (RatFunc.X ^ d) = 0 := by
  have h₁ : mult 1 = 0 := by
    simpa using (mult_mul 1 1 one_ne_zero one_ne_zero).symm
  have hX : mult RatFunc.X = 0 := by
    funext i
    have hi : i.val ≠ 0 := by have := i.prop; rintro h; simp [h] at this
    have h : (Polynomial.X : Polynomial E).rootMultiplicity (z i) = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by
        simpa [Polynomial.IsRoot.def, z] using ((root i).choose_spec.ne_zero hi))
    have e : (1 : Polynomial E).rootMultiplicity (z i) = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp)
    simp [mult, ← RatFunc.algebraMap_X, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, h, e]
  have hn (m : ℕ) : mult (RatFunc.X ^ m) = 0 := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [pow_succ, mult_mul _ _ (pow_ne_zero _ RatFunc.X_ne_zero) RatFunc.X_ne_zero, ih, hX,
        add_zero]
  obtain ⟨m, rfl | rfl⟩ := d.eq_nat_or_neg
  · simpa using hn m
  · have he := mult_mul _ _ (zpow_ne_zero (-(m : ℤ)) (RatFunc.X_ne_zero (K := E)))
      (zpow_ne_zero (m : ℤ) RatFunc.X_ne_zero)
    rw [← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, h₁, zpow_natCast, hn,
      add_zero] at he
    exact he.symm

/-- A binary logarithm, additive on nonzero products and trivial on powers of `X`,
with the prescribed values `A` on nonzero-index binomials. -/
public structure Bit (A : ℤ → F) where
  val : K → F
  product : ∀ {x y}, x ≠ 0 → y ≠ 0 → val (x * y) = val x + val y
  power : ∀ d : ℤ, val (RatFunc.X ^ d) = 0
  value : ∀ {n}, n ≠ 0 → val (bin n) = A n

/-- Every sign-invariant binary prescription vanishing on even indices is realizable. -/
public theorem bit_exists (A : ℤ → F) (hs : ∀ n, A (-n) = A n)
    (he : ∀ n, Even n → A n = 0) : Nonempty (Bit A) := by
  obtain ⟨L, hL⟩ := prescribe fun j => A j.val
  have hn (m : ℕ) (hm : (m : ℤ) ≠ 0) : L (mult (bin m)) = A m := by
    by_cases h : Even m
    · obtain ⟨k, rfl⟩ := h
      have hk : (k : ℤ) ≠ 0 := by omega
      have e : bin (↑(k + k)) = bin k * bin k := by
        rw [bin, bin, Nat.cast_add, zpow_add₀ RatFunc.X_ne_zero, CharTwo.add_mul_self, one_mul]
      rw [e, mult_mul _ _ (bin_ne hk) (bin_ne hk), map_add, CharTwo.add_self_eq_zero,
        he _ ⟨k, Nat.cast_add ..⟩]
    · rw [bin_nat]
      exact hL ⟨m, Nat.not_even_iff_odd.mp h⟩
  refine ⟨⟨fun x => L (mult x), ?_, ?_, ?_⟩⟩
  · intro x y hx hy
    rw [mult_mul x y hx hy, map_add]
  · intro d
    rw [mult_X, map_zero]
  · intro n h
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact hn m h
    · have hm : (m : ℤ) ≠ 0 := by omega
      rw [bin_neg, mult_mul _ _ (zpow_ne_zero _ RatFunc.X_ne_zero) (bin_ne hm),
        mult_X, zero_add, hn m hm, hs]

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel
