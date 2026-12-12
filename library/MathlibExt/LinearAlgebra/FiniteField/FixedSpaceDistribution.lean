/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import MathlibExt.Combinatorics.Enumerative.SubspaceCount

/-!
# Fixed-space dimension in the finite general linear group

The general linear group acts transitively on independent frames of a given length.
Double counting fixed frames gives the Gaussian-binomial moments of the fixed-space dimension.
Inversion over subspace dimensions recovers the proportion at each individual dimension.
-/

namespace LinearEquiv.FixedSpaceCount

private theorem frame_card (K V : Type*) [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (s : ℕ) :
    Nat.card {v : Fin s → V // LinearIndependent K v} =
      MathlibExt.gaussBinom (Nat.card K) (Module.finrank K V) s *
        Nat.card (Matrix.GeneralLinearGroup (Fin s) K) := by
  classical
  let := Fintype.ofFinite K
  have : Finite V := Module.finite_of_finite K
  let Frame := {v : Fin s → V // LinearIndependent K v}
  let S (v : Frame) := Submodule.span K (Set.range v.1)
  have dim (v : Frame) : Module.finrank K (S v) = s := by simp [S, finrank_span_eq_card v.2]
  let := Fintype.ofFinite {W : Submodule K V // Module.finrank K W = s}
  have fiber (W : {W : Submodule K V // Module.finrank K W = s}) :
      Nat.card {v : Frame // S v = W.val} = Nat.card (Matrix.GeneralLinearGroup (Fin s) K) := by
    let e : {v : Frame // S v = W.val} ≃ {w : Fin s → W.val // LinearIndependent K w} := {
      toFun := fun ⟨v, hv⟩ ↦ ⟨_, v.2.codRestrict W.val fun i ↦
        hv ▸ (Submodule.subset_span (Set.mem_range_self i) : v.1 i ∈ S v)⟩
      invFun := fun ⟨w, hw⟩ ↦ by
        let v : Frame := ⟨W.val.subtype ∘ w, hw.map' _ W.val.ker_subtype⟩
        refine ⟨v, Submodule.eq_of_le_of_finrank_eq ?_ ((dim v).trans W.property.symm)⟩
        exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (w i).property)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, card_linearIndependent (K := K) (V := W.val) W.property.ge,
      W.property, Matrix.card_GL_field]
  have count := Nat.card_congr (Equiv.sigmaSubtypeFiberEquiv S (fun W ↦ Module.finrank K W = s) dim)
  rw [Nat.card_sigma, Finset.sum_const_nat (fun W _ ↦ fiber W), Finset.card_univ,
    Fintype.card_eq_nat_card, Submodule.card_submodule_finrank_eq_gaussBinom] at count
  exact count.symm

section Moments

open Module MulAction

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {s : ℕ}

private abbrev Frame (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] (s : ℕ) :=
  {v : Fin s → V // LinearIndependent K v}

private abbrev fixed (g : V ≃ₗ[K] V) := LinearMap.ker (g.toLinearMap - LinearMap.id)

local instance frameAction : MulAction (V ≃ₗ[K] V) (Frame K V s) where
  smul g x := ⟨g ∘ x.val, x.property.map' g.toLinearMap g.ker⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private lemma frame_pretransitive [FiniteDimensional K V] :
    IsPretransitive (V ≃ₗ[K] V) (Frame K V s) where
  exists_smul_eq x y := by
    let bx := Basis.span x.property
    let by' := Basis.span y.property
    obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (bx.equiv by' (Equiv.refl _))
    refine ⟨g, Subtype.ext (funext fun i ↦ ?_)⟩
    change g (x.val i) = y.val i
    have h := (hg (bx i)).symm
    rw [Basis.equiv_apply] at h
    simpa only [Equiv.refl_apply, bx, by', Basis.coe_span_apply] using h

private lemma mem_fixed_iff (g : V ≃ₗ[K] V) (v : V) : v ∈ fixed g ↔ g v = v := by
  change g v - v = 0 ↔ _
  exact sub_eq_zero

/-- A fixed frame is precisely a frame in the fixed subspace. -/
private def fixedFrameEquiv (g : V ≃ₗ[K] V) : fixedBy (Frame K V s) g ≃ Frame K (fixed g) s where
  toFun x :=
    ⟨fun i ↦ ⟨x.val.val i, (mem_fixed_iff g _).mpr (congrFun (congrArg Subtype.val x.property) i)⟩,
      LinearIndependent.of_comp (fixed g).subtype x.val.property⟩
  invFun y :=
    ⟨⟨(fixed g).subtype ∘ y.val, y.property.map' _ (Submodule.ker_subtype _)⟩,
      Subtype.ext (funext fun i ↦ (mem_fixed_iff g _).mp (y.val i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (K) {n : ℕ}

private lemma frame_nonempty (hs : s ≤ n) : Nonempty (Frame K (Fin n → K) s) :=
  ⟨⟨_, (Pi.basisFun K (Fin n)).linearIndependent.comp (Fin.castLE hs) (Fin.castLE_injective hs)⟩⟩

variable [Finite K]

local instance [Finite V] : Finite (V ≃ₗ[K] V) :=
  Finite.of_injective (fun g : V ≃ₗ[K] V ↦ (g : V → V)) DFunLike.coe_injective

attribute [local instance] Fintype.ofFinite

/-- For a fixed frame length `s ≤ n`, counting fixed ordered `s`-frames over all
automorphisms gives the order of the group. -/
private theorem sum_card_frames_fixed (hs : s ≤ n) :
    (∑ g : (Fin n → K) ≃ₗ[K] (Fin n → K),
      Nat.card {v : Fin s → fixed g // LinearIndependent K v}) =
        Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) := by
  classical
  let G := (Fin n → K) ≃ₗ[K] (Fin n → K)
  let X := Frame K (Fin n → K) s
  let : Nonempty X := frame_nonempty K hs
  let : Unique (orbitRel.Quotient G X) :=
    ((pretransitive_iff_unique_quotient_of_nonempty G X).mp frame_pretransitive).some
  calc
    _ = ∑ g : G, Fintype.card (fixedBy X g) := Finset.sum_congr rfl fun g _ ↦ by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr (fixedFrameEquiv g).symm
    _ = _ := by simpa [Nat.card_eq_fintype_card, G] using
        sum_card_fixedBy_eq_card_orbits_mul_card_group G X

/-- The ordered-frame moment, using the Gaussian count of frames in each subspace. -/
private theorem orderedFrame_fixedSpace_moment (hs : s ≤ n) :
    (∑ g : (Fin n → K) ≃ₗ[K] (Fin n → K),
      MathlibExt.gaussBinom (Nat.card K) (Module.finrank K (fixed g)) s *
        Nat.card (Matrix.GeneralLinearGroup (Fin s) K)) =
      Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) := by
  simpa only [frame_card] using sum_card_frames_fixed K hs

end Moments

open MathlibExt

private def weight (q : ℚ) (i : ℕ) : ℚ := (-1 : ℚ) ^ i * q ^ i.choose 2

private theorem weight_succ (q : ℚ) (i : ℕ) :
    weight q (i + 1) = -q ^ i * weight q i := by
  rw [weight, weight, pow_succ (-1 : ℚ), Nat.choose_succ_succ' i 1, Nat.choose_one_right,
    pow_add]
  ring

/-- Terms beyond `m` vanish, so the alternating sum may stop at any `t ≥ m`. -/
private theorem gauss_weight_sum (q : ℚ) (m t : ℕ) (hmt : m ≤ t) :
    (∑ i ∈ Finset.range (t + 1), gaussBinom q m i * weight q i) =
      if m = 0 then 1 else 0 := by
  cases m with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp [weight]
    · intro i _ hi
      rw [gaussBinom_eq_zero_of_lt q 0 i (by omega), zero_mul]
    · simp
  | succ m =>
    -- The q-Pascal recursion cancels all but the last term of each partial sum.
    have partialSum (s : ℕ) :
        (∑ i ∈ Finset.range (s + 1), gaussBinom q (m + 1) i * weight q i) =
          q ^ s * gaussBinom q m s * weight q s := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Finset.sum_range_succ, ih, gaussBinom_succ_succ, weight_succ]
        ring
    rw [partialSum, gaussBinom_eq_zero_of_lt q m t (by omega)]
    simp

private theorem poch_ne_zero (q : ℚ) (hq : 1 < q) (m : ℕ) : qPochFin q m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qPochFin_succ]
    exact mul_ne_zero ih (sub_ne_zero.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero m)).ne)

/-- Count a flag by choosing either its smaller or its larger subspace first. -/
private theorem gauss_flag (q : ℚ) (hq : 1 < q) (d k i : ℕ) (hkd : k ≤ d) :
    gaussBinom q (k + i) k * gaussBinom q d (k + i) =
      gaussBinom q d k * gaussBinom q (d - k) i := by
  by_cases hi : k + i ≤ d
  · have ratio (a b : ℕ) (h : b ≤ a) :
        gaussBinom q a b = qPochFin q a / (qPochFin q b * qPochFin q (a - b)) := by
      apply (eq_div_iff (mul_ne_zero (poch_ne_zero q hq _) (poch_ne_zero q hq _))).2
      rw [← mul_assoc, gaussBinom_mul_qPochFin_mul_qPochFin q a b h]
    rw [ratio (k + i) k (by omega), ratio d (k + i) hi, ratio d k hkd,
      ratio (d - k) i (by omega), show k + i - k = i by omega, Nat.sub_sub]
    field_simp [poch_ne_zero q hq]
  · rw [gaussBinom_eq_zero_of_lt q d (k + i) (by omega),
      gaussBinom_eq_zero_of_lt q (d - k) i (by omega), mul_zero, mul_zero]

private theorem gauss_kernel (q n d k : ℕ) (hq : 1 < q) (hdn : d ≤ n) :
    (∑ i ∈ Finset.range (n - k + 1),
      ((-1 : ℚ) ^ i * (q : ℚ) ^ i.choose 2 * gaussBinom (q : ℚ) (k + i) k) *
        gaussBinom (q : ℚ) d (k + i)) = if d = k then 1 else 0 := by
  by_cases hkd : k ≤ d
  · have hq' : 1 < (q : ℚ) := by exact_mod_cast hq
    change (∑ i ∈ Finset.range (n - k + 1), weight q i * _ * _) = _
    calc
      _ = ∑ i ∈ Finset.range (n - k + 1),
            gaussBinom (q : ℚ) d k * (gaussBinom (q : ℚ) (d - k) i * weight q i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc, gauss_flag (q : ℚ) hq' d k i hkd]
        ac_rfl
      _ = _ := by
        rw [← Finset.mul_sum, gauss_weight_sum (q : ℚ) (d - k) (n - k) (by omega)]
        by_cases h : d = k
        · subst d; simp
        · simp [h, show d - k ≠ 0 by omega]
  · simp only [show d ≠ k by omega, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro i _
    rw [gaussBinom_eq_zero_of_lt (q : ℚ) d (k + i) (by omega), mul_zero]

open Finset MathlibExt

private abbrev factorProd (q : ℚ) (s : ℕ) : ℚ :=
  ∏ j ∈ range s, (q ^ (j + 1) - 1)

private lemma choose_two_succ (s : ℕ) : (s + 1).choose 2 = s.choose 2 + s := by
  simpa [Nat.add_comm] using Nat.choose_succ_succ s 1

private lemma choose_two_add (k i : ℕ) :
    (k + i).choose 2 = k.choose 2 + i.choose 2 + k * i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, choose_two_succ, ih, choose_two_succ, Nat.mul_succ]
    omega

private lemma pow_prod_range (q : ℚ) (s : ℕ) :
    ∏ j ∈ range s, q ^ j = q ^ s.choose 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [prod_range_succ, ih, choose_two_succ, pow_add]

/-- Factor the order of the general linear group into its triangular field-size power
and the product of the positive factors `q ^ (j + 1) - 1`. -/
private lemma card_GL_rat_factor (K : Type*) [Field K] [Finite K] (s : ℕ) :
    (Nat.card (GL (Fin s) K) : ℚ) =
      (Nat.card K : ℚ) ^ s.choose 2 * factorProd (Nat.card K) s := by
  classical
  let := Fintype.ofFinite K
  let q := Nat.card K
  have hq : 1 ≤ q := Nat.card_pos
  rw [Matrix.card_GL_field, ← Nat.card_eq_fintype_card,
    ← Finset.prod_range (fun j => q ^ s - q ^ j), Nat.cast_prod]
  change (∏ j ∈ range s, ((q ^ s - q ^ j : ℕ) : ℚ)) = _
  calc
    _ = ∏ j ∈ range s, (q : ℚ) ^ j * ((q : ℚ) ^ (s - 1 - j + 1) - 1) := by
      apply prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [Nat.cast_sub (Nat.pow_le_pow_right hq (by omega : j ≤ s))]
      push_cast
      rw [mul_sub, ← pow_add, show j + (s - 1 - j + 1) = s by omega, mul_one]
    _ = _ := by
      rw [prod_mul_distrib, pow_prod_range,
        prod_range_reflect (fun j => (q : ℚ) ^ (j + 1) - 1)]

private lemma gaussBinom_mul_factorProd (q : ℚ) (k i : ℕ) :
    gaussBinom q (k + i) k * factorProd q k * factorProd q i = factorProd q (k + i) := by
  have hs (s : ℕ) : qPochFin q s = (-1 : ℚ) ^ s * factorProd q s := by
    induction s with
    | zero => simp [factorProd]
    | succ s ih =>
      rw [qPochFin_succ, ih, pow_succ, show factorProd q (s + 1) =
        factorProd q s * (q ^ (s + 1) - 1) from prod_range_succ ..]
      ring
  have h := gaussBinom_mul_qPochFin_mul_qPochFin q (k + i) k (by omega)
  simp only [Nat.add_sub_cancel_left, hs, pow_add] at h
  apply mul_left_cancel₀ (pow_ne_zero (k + i) (by norm_num : (-1 : ℚ) ≠ 0))
  rw [pow_add]
  linear_combination h

/-- Normalization of the general-linear-group coefficient in the fixed-space distribution. -/
private theorem glOrder_coefficient (K : Type*) [Field K] [Finite K] (k i : ℕ) :
    (-1 : ℚ) ^ i * (Nat.card K : ℚ) ^ i.choose 2 * gaussBinom (Nat.card K : ℚ) (k + i) k /
        (Nat.card (GL (Fin (k + i)) K) : ℚ) =
      (Nat.card (GL (Fin k) K) : ℚ)⁻¹ *
        ((-1 : ℚ) ^ i / ((Nat.card K : ℚ) ^ (k * i) *
          ∏ j ∈ range i, ((Nat.card K : ℚ) ^ (j + 1) - 1))) := by
  let q : ℚ := Nat.card K
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast (Finite.one_lt_card (α := K))
  have hP (s : ℕ) : factorProd q s ≠ 0 := by
    apply ne_of_gt
    exact prod_pos fun j _ => sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero j))
  have hGL (s : ℕ) : (Nat.card (GL (Fin s) K) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := GL (Fin s) K)).ne'
  change (-1 : ℚ) ^ i * q ^ i.choose 2 * gaussBinom q (k + i) k / _ =
    _ * ((-1 : ℚ) ^ i / (q ^ (k * i) * factorProd q i))
  rw [← one_div, div_mul_div_comm, one_mul]
  apply (div_eq_div_iff (hGL _) (mul_ne_zero (hGL _) (mul_ne_zero
    (pow_ne_zero _ (lt_trans zero_lt_one hq).ne') (hP _)))).2
  rw [card_GL_rat_factor K (k + i), card_GL_rat_factor K k, choose_two_add, pow_add, pow_add]
  change _ = (-1 : ℚ) ^ i * (q ^ k.choose 2 * q ^ i.choose 2 * q ^ (k * i) * factorProd q (k + i))
  linear_combination ((-1 : ℚ) ^ i * q ^ i.choose 2 * q ^ k.choose 2 * q ^ (k * i)) *
    gaussBinom_mul_factorProd q k i

open scoped Classical in
private theorem invert_moments {E : Type*} [Fintype E] [Nonempty E] (dim : E → ℕ)
    (k len : ℕ) (weight : ℕ → ℚ) (obs : ℕ → E → ℚ) (size : ℕ → ℚ)
    (hs : ∀ i ∈ Finset.range len, size i ≠ 0)
    (hm : ∀ i ∈ Finset.range len, (∑ g : E, obs i g) * size i = Nat.card E)
    (hk : ∀ g, (∑ i ∈ Finset.range len, weight i * obs i g) = if dim g = k then 1 else 0) :
    (Nat.card {g : E // dim g = k} : ℚ) / Nat.card E =
      ∑ i ∈ Finset.range len, weight i / size i := by
  classical
  have hcard : (Nat.card E : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := E)).ne'
  have hsum : (Nat.card {g : E // dim g = k} : ℚ) =
      ∑ i ∈ Finset.range len, weight i * ∑ g : E, obs i g := by
    calc
      _ = ∑ g : E, if dim g = k then 1 else 0 := by
        rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ = ∑ g : E, ∑ i ∈ Finset.range len, weight i * obs i g := Finset.sum_congr rfl fun g _ =>
        (hk g).symm
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  rw [hsum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← div_eq_mul_inv, div_eq_div_iff hcard (hs i hi), mul_assoc, hm i hi]

open Module Matrix

private abbrev autEquiv (K : Type*) [Field K] (n : ℕ) :
    GL (Fin n) K ≃ ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K))).toEquiv

private def fixed_dim_equiv (K : Type*) [Field K] {n : ℕ} (k : ℕ) :
    {A : GL (Fin n) K // finrank K (LinearMap.ker (A.val.toLin' - LinearMap.id)) = k} ≃
      {g : (Fin n → K) ≃ₗ[K] (Fin n → K) // finrank K (fixed g) = k} := by
  refine (autEquiv K n).subtypeEquiv ?_
  intro A
  have h : (autEquiv K n A).toLinearMap = A.val.toLin' := rfl
  exact (congrArg (fun f : End K (Fin n → K) => finrank K (LinearMap.ker (f - LinearMap.id)) = k)
    h.symm).to_iff

private theorem cast_gauss (q n s : ℕ) : ((MathlibExt.gaussBinom q n s : ℕ) : ℚ) =
    MathlibExt.gaussBinom (q : ℚ) n s := by
  induction n generalizing s <;> cases s <;> simp_all [MathlibExt.gaussBinom_succ_succ]

end LinearEquiv.FixedSpaceCount

namespace Matrix.GeneralLinearGroup

open LinearEquiv.FixedSpaceCount Module MathlibExt

/-- **Distribution of fixed-space dimension in the finite general linear group.** For
$0\le k\le n$, the fraction of matrices $A\in\mathrm{GL}_n(\mathbb F_q)$ for which
$\ker(A-I)$ has dimension exactly $k$ is

$$\frac{1}{|\mathrm{GL}_k(q)|}\sum_{i=0}^{n-k}
\frac{(-1)^i}{q^{ki}\prod_{j=1}^i(q^j-1)}.$$

The denominator of the fraction on the left is the order of the general linear group.
At $k=0$ this counts automorphisms fixing no nonzero vector. At $k=n$ it counts only the
identity, including in dimension zero.

Source: J. Fulman and D. Stanton, *On the Distribution of the Number of Fixed Vectors for the
Finite Classical Groups*, Annals of Combinatorics 20 (2016), no. 4, 755–773,
[DOI](https://doi.org/10.1007/s00026-016-0336-7), read in
[arXiv:1505.06383v1](https://arxiv.org/pdf/1505.06383v1), §1, (2), p. 2, and §2,
Theorem 2.1(1), p. 3. They attribute the finite distribution to Rudvalis and Shinoda [RS].
The group order given just before the theorem cancels $q^{\binom i2}$ from their summand,
yielding the product above. The proof is given here. -/
public theorem proportion_finrank_fixedSpace (K : Type*) [Field K] [Finite K] (n k : ℕ)
    (hk : k ≤ n) :
    let q := (Nat.card K : ℚ)
    (Nat.card {A : GL (Fin n) K //
      Module.finrank K (LinearMap.ker (A.val.toLin' - LinearMap.id)) = k} : ℚ) /
      Nat.card (GL (Fin n) K) = (Nat.card (GL (Fin k) K) : ℚ)⁻¹ *
        ∑ i ∈ Finset.range (n - k + 1), (-1 : ℚ) ^ i /
          (q ^ (k * i) * ∏ j ∈ Finset.range i, (q ^ (j + 1) - 1)) := by
  classical
  let V := Fin n → K
  let E := V ≃ₗ[K] V
  have : Finite E := Finite.of_equiv (GL (Fin n) K) (autEquiv K n)
  let _ := Fintype.ofFinite E
  let q := Nat.card K
  let d (g : E) := finrank K (fixed g)
  let C (i : ℕ) := (-1 : ℚ) ^ i * (q : ℚ) ^ i.choose 2 * gaussBinom (q : ℚ) (k + i) k
  let B (i : ℕ) (g : E) := gaussBinom (q : ℚ) (d g) (k + i)
  let L (i : ℕ) : ℚ := Nat.card (GL (Fin (k + i)) K)
  have hL (i : ℕ) : L i ≠ 0 := by
    dsimp only [L]
    exact_mod_cast (Nat.card_pos (α := GL (Fin (k + i)) K)).ne'
  have hm (i : ℕ) (hi : i ∈ Finset.range (n - k + 1)) : (∑ g : E, B i g) * L i = Nat.card E := by
    have hi' := Finset.mem_range.mp hi
    have hsi : k + i ≤ n := by omega
    have hnat := orderedFrame_fixedSpace_moment K hsi
    have hrat := congrArg (Nat.cast : ℕ → ℚ) hnat
    rw [Finset.sum_mul]
    dsimp only [B, d, L, q]
    simp only [Nat.cast_sum, Nat.cast_mul, cast_gauss] at hrat
    exact hrat
  have hh (g : E) : (∑ i ∈ Finset.range (n - k + 1), C i * B i g) = if d g = k then 1 else 0 := by
    have hd : d g ≤ n := by simpa only [V, finrank_fin_fun] using (fixed g).finrank_le
    exact gauss_kernel q n (d g) k Finite.one_lt_card hd
  dsimp only
  rw [Nat.card_congr (fixed_dim_equiv K k), Nat.card_congr (autEquiv K n)]
  refine (invert_moments d k (n - k + 1) C B L (fun i _ => hL i) hm hh).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact glOrder_coefficient K k i

end Matrix.GeneralLinearGroup
