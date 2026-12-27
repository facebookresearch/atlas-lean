/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.FiniteTensor
import Mathlib.Analysis.Subadditive
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Strassen's asymptotic spectrum of finite tensors

Diagonal restrictions have bounded size: flattening a restriction onto a diagonal gives a
factorization of an identity matrix. Taking products of restriction certificates makes rank
submultiplicative and subrank supermultiplicative on powers. Fekete's lemma therefore supplies
the two limits, without any appeal to spectral duality.
-/

set_option autoImplicit false

open scoped NNReal BigOperators TensorProduct Topology
open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent
open Filter

public section

namespace Cslib.Complexity.Algebraic.AsymptoticSpectrum

universe u

/-- **Asymptotic spectrum and asymptotic rank data.** The data the asymptotic spectrum of tensors
specifies over a field `K`: the spectrum, as a set of maps from tensors to `ℝ≥0`, the subrank, and
the asymptotic rank and subrank, each with its defining property. Maps on isomorphism classes are
represented by maps constant on factorwise linear isomorphisms. -/
structure AsymptoticSpectrumData (K : Type u) [Field K] where
  spectrum : Set (FiniteTensor K → ℝ≥0)
  spectrum_spec : ∀ f : FiniteTensor K → ℝ≥0, f ∈ spectrum ↔
    (∀ S T, IsIsomorphic S T → f S = f T) ∧
    (∀ S T, IsRestriction S T → f S ≤ f T) ∧
    (∀ S T, f (tensorProduct S T) = f S * f T) ∧
    (∀ S T, f (tensorDirectSum S T) = f S + f T) ∧
    (∀ r : ℕ, f (diagonalTensor K r) = r)
  subrank : FiniteTensor K → ℕ
  subrank_spec : ∀ T,
    IsRestriction (diagonalTensor K (subrank T)) T ∧
      ∀ r : ℕ, IsRestriction (diagonalTensor K r) T → r ≤ subrank T
  asymptoticRank : FiniteTensor K → ℝ≥0
  asymptoticRank_spec : ∀ T,
    Filter.Tendsto
      (fun n : ℕ ↦ Real.rpow (tensorRank (tensorPower T (n + 1)).value : ℝ)
        (1 / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (asymptoticRank T : ℝ))
  asymptoticSubrank : FiniteTensor K → ℝ≥0
  asymptoticSubrank_spec : ∀ T,
    Filter.Tendsto
      (fun n : ℕ ↦ Real.rpow (subrank (tensorPower T (n + 1)) : ℝ)
        (1 / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (asymptoticSubrank T : ℝ))

variable {K : Type u} [Field K]

private abbrev Cell (T : FiniteTensor K) := Fin T.leftDim × Fin T.middleDim × Fin T.rightDim

private noncomputable abbrev coeff (T : FiniteTensor K) (p : Cell T) : K :=
  trilinearTensorCoefficients K _ _ _ T.value p.1 p.2.1 p.2.2

private noncomputable abbrev basisTensor (T : FiniteTensor K) (p : Cell T) :
    TrilinearTensor K (Fin T.leftDim) (Fin T.middleDim) (Fin T.rightDim) :=
  (Pi.single p.1 (1 : K) ⊗ₜ[K] Pi.single p.2.1 (1 : K)) ⊗ₜ[K] Pi.single p.2.2 (1 : K)

private theorem expansion (T : FiniteTensor K) :
    T.value = ∑ p : Cell T, coeff T p • basisTensor T p := by
  classical
  apply (trilinearTensorCoefficients K _ _ _).injective
  ext i j k
  simp [basisTensor, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
    mul_ite, coeff]

private abbrev EntryMap (m n : ℕ) := Matrix (Fin m) (Fin n) K

private def MapsTo (S T : FiniteTensor K)
    (a : EntryMap (K := K) S.leftDim T.leftDim) (b : EntryMap (K := K) S.middleDim T.middleDim)
    (c : EntryMap (K := K) S.rightDim T.rightDim) : Prop :=
  ∀ p : Cell S, coeff S p = ∑ q : Cell T,
    coeff T q * (a p.1 q.1 * b p.2.1 q.2.1 * c p.2.2 q.2.2)

private theorem mapped_coeff (S T : FiniteTensor K)
    (a : (Fin T.leftDim → K) →ₗ[K] (Fin S.leftDim → K))
    (b : (Fin T.middleDim → K) →ₗ[K] (Fin S.middleDim → K))
    (c : (Fin T.rightDim → K) →ₗ[K] (Fin S.rightDim → K)) (p : Cell S) :
    trilinearTensorCoefficients K _ _ _ (TensorProduct.map (TensorProduct.map a b) c T.value)
        p.1 p.2.1 p.2.2 = ∑ q : Cell T, coeff T q *
          (a (Pi.single q.1 1) p.1 * b (Pi.single q.2.1 1) p.2.1 *
            c (Pi.single q.2.2 1) p.2.2) := by
  conv_lhs => rw [expansion T]
  simp [basisTensor, Finset.sum_apply, Pi.smul_apply]

private theorem restriction_iff (S T : FiniteTensor K) :
    IsRestriction S T ↔ ∃ a b c, MapsTo S T a b c := by
  constructor
  · rintro ⟨a, b, c, h⟩
    refine ⟨fun i j ↦ a (Pi.single j 1) i, fun i j ↦ b (Pi.single j 1) i,
      fun i j ↦ c (Pi.single j 1) i, fun p ↦ ?_⟩
    have hp := mapped_coeff S T a b c p
    rw [h] at hp
    exact hp
  · rintro ⟨a, b, c, h⟩
    refine ⟨a.mulVecLin, b.mulVecLin, c.mulVecLin, ?_⟩
    apply (trilinearTensorCoefficients K _ _ _).injective
    ext i j k
    exact (mapped_coeff S T _ _ _ (i, j, k)).trans (by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using (h (i, j, k)).symm)

private def delta (r : ℕ) (p : Fin r × Fin r × Fin r) : K :=
  if p.1 = p.2.1 ∧ p.2.1 = p.2.2 then 1 else 0

private theorem diag_coeff (r : ℕ) (p : Cell (diagonalTensor K r)) :
    coeff (diagonalTensor K r) p = delta r p := diagonalTensor_coeff K r p.1 p.2.1 p.2.2

private theorem diag_one_coeff (p : Cell (diagonalTensor K 1)) :
    coeff (diagonalTensor K 1) p = 1 :=
  (diag_coeff 1 p).trans (ite_eq_left ⟨Subsingleton.elim (α := Fin 1) _ _,
    Subsingleton.elim (α := Fin 1) _ _⟩)

private theorem diag_zero_restricts (T : FiniteTensor K) :
    IsRestriction (diagonalTensor K 0) T :=
  (restriction_iff _ _).2 ⟨0, 0, 0, fun p ↦ Fin.elim0 p.1⟩

-- The diagonal slices at (j, j) are the coordinate vectors: the first map factors the identity.
private theorem diag_bound {r : ℕ} {T : FiniteTensor K}
    (h : IsRestriction (diagonalTensor K r) T) : r ≤ T.leftDim := by
  classical
  obtain ⟨a, b, c, h⟩ := (restriction_iff _ _).1 h
  let A : Matrix (Fin r) (Fin T.leftDim) K := a
  let B : Matrix (Fin T.leftDim) (Fin r) K := fun x j ↦
    ∑ y, ∑ z, coeff T (x, y, z) * (b j y * c j z)
  have hab : A * B = 1 := by
    ext i j
    have hj := h (i, j, j)
    rw [diag_coeff] at hj
    change (if i = j ∧ j = j then (1 : K) else 0) = _ at hj
    simp only [and_true, eq_self] at hj
    rw [Matrix.mul_apply, Matrix.one_apply, hj]
    simp only [B, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ by dsimp [A]; ring
  simpa [hab] using (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

private noncomputable def subrank (T : FiniteTensor K) : ℕ := by
  classical
  exact Nat.findGreatest (fun r ↦ IsRestriction (diagonalTensor K r) T) T.leftDim

private theorem subrank_spec (T : FiniteTensor K) :
    IsRestriction (diagonalTensor K (subrank T)) T ∧
      ∀ r, IsRestriction (diagonalTensor K r) T → r ≤ subrank T := by
  classical
  unfold subrank
  exact ⟨Nat.findGreatest_spec (P := fun r ↦ IsRestriction (diagonalTensor K r) T) (m := 0)
    (Nat.zero_le _) (diag_zero_restricts T),
    fun _ h ↦ Nat.le_findGreatest (diag_bound h) h⟩

-- Grouping the coordinates using explicit equivalences avoids dependent casts in powers.
private def pairCells {S T U : FiniteTensor K}
    (a : Fin S.leftDim × Fin T.leftDim ≃ Fin U.leftDim)
    (b : Fin S.middleDim × Fin T.middleDim ≃ Fin U.middleDim)
    (c : Fin S.rightDim × Fin T.rightDim ≃ Fin U.rightDim) : Cell S × Cell T ≃ Cell U where
  toFun z := (a (z.1.1, z.2.1), b (z.1.2.1, z.2.2.1), c (z.1.2.2, z.2.2.2))
  invFun p := (((a.symm p.1).1, (b.symm p.2.1).1, (c.symm p.2.2).1),
    ((a.symm p.1).2, (b.symm p.2.1).2, (c.symm p.2.2).2))
  left_inv z := by simp
  right_inv p := by simp

private structure Packing (S T U : FiniteTensor K) where
  left : Fin S.leftDim × Fin T.leftDim ≃ Fin U.leftDim
  mid : Fin S.middleDim × Fin T.middleDim ≃ Fin U.middleDim
  right : Fin S.rightDim × Fin T.rightDim ≃ Fin U.rightDim
  factor : ∀ p q, coeff U (pairCells left mid right (p, q)) = coeff S p * coeff T q

private def canonicalPacking (S T : FiniteTensor K) : Packing S T (tensorProduct S T) where
  left := finProdFinEquiv
  mid := finProdFinEquiv
  right := finProdFinEquiv
  factor p q := tensorProduct_coeff S T p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2

private theorem delta_pair {r s : ℕ} (p : Fin r × Fin r × Fin r) (q : Fin s × Fin s × Fin s) :
    delta (K := K) (r * s) (finProdFinEquiv (p.1, q.1), finProdFinEquiv (p.2.1, q.2.1),
      finProdFinEquiv (p.2.2, q.2.2)) = delta r p * delta s q := by
  simp only [delta, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

private noncomputable def diagonalPacking (K : Type u) [Field K] (r s : ℕ) :
    Packing (diagonalTensor K r) (diagonalTensor K s) (diagonalTensor K (r * s)) where
  left := finProdFinEquiv
  mid := finProdFinEquiv
  right := finProdFinEquiv
  factor p q := (diag_coeff _ _).trans ((delta_pair (K := K) p q).trans
    (congrArg₂ (· * ·) (diag_coeff r p).symm (diag_coeff s q).symm))

private def regroup {α β γ βγ αβ : Type} (e : α × β ≃ αβ) (f : β × γ ≃ βγ)
    {δ : Type} (g : αβ × γ ≃ δ) : α × βγ ≃ δ :=
  ((Equiv.prodCongr (Equiv.refl _) f.symm).trans (Equiv.prodAssoc _ _ _).symm).trans
    ((Equiv.prodCongr e (Equiv.refl _)).trans g)

private theorem regroup_pair {α β γ βγ αβ δ : Type} (e : α × β ≃ αβ) (f : β × γ ≃ βγ)
    (g : αβ × γ ≃ δ) (x : α) (y : β) (z : γ) :
    regroup e f g (x, f (y, z)) = g (e (x, y), z) := by
  change g (e (x, (f.symm (f (y, z))).1), (f.symm (f (y, z))).2) = _
  rw [Equiv.symm_apply_apply]

private def appendPacking {S T X : FiniteTensor K} (h : Packing S T X) (U : FiniteTensor K) :
    Packing S (tensorProduct T U) (tensorProduct X U) where
  left := regroup h.left finProdFinEquiv finProdFinEquiv
  mid := regroup h.mid finProdFinEquiv finProdFinEquiv
  right := regroup h.right finProdFinEquiv finProdFinEquiv
  factor p q := by
    obtain ⟨⟨v, w⟩, rfl⟩ := (pairCells (canonicalPacking T U).left (canonicalPacking T U).mid
      (canonicalPacking T U).right).surjective q
    rw [(canonicalPacking T U).factor]
    convert ((canonicalPacking X U).factor (pairCells h.left h.mid h.right (p, v)) w).trans
      (by rw [h.factor, mul_assoc]) using 1
    simp only [pairCells, Equiv.coe_fn_mk, canonicalPacking]
    apply congrArg (coeff _)
    exact congrArg₂ Prod.mk (regroup_pair _ _ _ _ _ _)
      (congrArg₂ Prod.mk (regroup_pair _ _ _ _ _ _) (regroup_pair _ _ _ _ _ _))

private noncomputable def powerPacking (T : FiniteTensor K) (m : ℕ) :
    (n : ℕ) → Packing (tensorPower T m) (tensorPower T n) (tensorPower T (m + n))
  | 0 => {
      left := Equiv.prodUnique _ (Fin 1)
      mid := Equiv.prodUnique _ (Fin 1)
      right := Equiv.prodUnique _ (Fin 1)
      factor := fun p q ↦ by
        change coeff (tensorPower T m) p = _ * coeff (diagonalTensor K 1) q
        exact (mul_one _).symm.trans (congrArg (_ * ·) (diag_one_coeff (K := K) q).symm) }
  | n + 1 => appendPacking (powerPacking T m n) T

private def pairMatrix {α β γ α' β' γ' : Type} (e : α × β ≃ γ) (f : α' × β' ≃ γ')
    (a : Matrix α α' K) (b : Matrix β β' K) : Matrix γ γ' K := fun i j ↦
  a (e.symm i).1 (f.symm j).1 * b (e.symm i).2 (f.symm j).2

private theorem pack_restricts {S T U S' T' U' : FiniteTensor K}
    (t : Packing S T U) (s : Packing S' T' U')
    (hS : IsRestriction S S') (hT : IsRestriction T T') : IsRestriction U U' := by
  classical
  obtain ⟨a, b, c, h⟩ := (restriction_iff _ _).1 hS
  obtain ⟨a', b', c', h'⟩ := (restriction_iff _ _).1 hT
  refine (restriction_iff _ _).2 ⟨pairMatrix t.left s.left a a', pairMatrix t.mid s.mid b b',
    pairMatrix t.right s.right c c', ?_⟩
  intro p
  obtain ⟨⟨v, w⟩, rfl⟩ := (pairCells t.left t.mid t.right).surjective p
  rw [t.factor, h v, h' w]
  let F (q : Cell U') := coeff U' q *
    (pairMatrix t.left s.left a a' (t.left (v.1, w.1)) q.1 *
     pairMatrix t.mid s.mid b b' (t.mid (v.2.1, w.2.1)) q.2.1 *
     pairMatrix t.right s.right c c' (t.right (v.2.2, w.2.2)) q.2.2)
  change _ = ∑ q, F q
  conv_rhs => rw [← (pairCells s.left s.mid s.right).sum_comp F, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [s.factor]
  simp [pairMatrix, pairCells, mul_assoc, mul_left_comm, mul_comm]

private theorem subrank_pack {S T U : FiniteTensor K} (h : Packing S T U) :
    subrank S * subrank T ≤ subrank U :=
  (subrank_spec U).2 _ (pack_restricts (diagonalPacking K _ _) h
    (subrank_spec S).1 (subrank_spec T).1)

private theorem sum_diagonal (r : ℕ) (f : Fin r → Fin r → Fin r → K) :
    (∑ q : Cell (diagonalTensor K r), coeff (diagonalTensor K r) q * f q.1 q.2.1 q.2.2) =
      ∑ i, f i i i := by
  simp_rw [diag_coeff]
  change (∑ q : Fin r × Fin r × Fin r, delta r q * f q.1 q.2.1 q.2.2) = _
  simp [delta, Fintype.sum_prod_type, ite_and, ite_mul]

-- Restricting a diagonal is precisely a decomposition into as many rank-one summands.
private theorem from_diagonal (T : FiniteTensor K) (r : ℕ) :
    IsRestriction T (diagonalTensor K r) ↔
      ∃ terms : Fin r → RankOneTrilinearTerm K (Fin T.leftDim) (Fin T.middleDim) (Fin T.rightDim),
        ∀ p : Cell T, coeff T p = ∑ i, (terms i).eval p.1 p.2.1 p.2.2 := by
  classical
  rw [restriction_iff]
  constructor
  · rintro ⟨a, b, c, h⟩
    refine ⟨fun i ↦ ⟨fun x ↦ a x i, fun y ↦ b y i, fun z ↦ c z i⟩, fun p ↦ ?_⟩
    exact (h p).trans (sum_diagonal r (fun i j k ↦ a p.1 i * b p.2.1 j * c p.2.2 k))
  · rintro ⟨terms, h⟩
    refine ⟨fun x i ↦ (terms i).left x, fun y i ↦ (terms i).middle y,
      fun z i ↦ (terms i).right z, fun p ↦ ?_⟩
    exact (h p).trans (sum_diagonal r (fun i j k ↦
      (terms i).left p.1 * (terms j).middle p.2.1 * (terms k).right p.2.2)).symm

private theorem rank_le_of_restrict {T : FiniteTensor K} {r : ℕ}
    (hr : IsRestriction T (diagonalTensor K r)) : tensorRank T.value ≤ r := by
  classical
  obtain ⟨terms, h⟩ := (from_diagonal T r).1 hr
  apply trilinearRank_le
  refine ⟨List.ofFn terms, by simp, fun i j k ↦ ?_⟩
  simpa [List.map_ofFn, Function.comp_def, Fin.sum_ofFn] using h (i, j, k)

private theorem restrict_rank (T : FiniteTensor K) :
    IsRestriction T (diagonalTensor K (tensorRank T.value)) := by
  classical
  obtain ⟨terms, hlen, h⟩ := trilinearRank_spec (trilinearTensorCoefficients K _ _ _ T.value)
  have he : terms.length = tensorRank T.value :=
    le_antisymm hlen (trilinearRank_le ⟨terms, le_rfl, h⟩)
  rw [← he, from_diagonal]
  refine ⟨terms.get, fun p ↦ ?_⟩
  have hp := h p.1 p.2.1 p.2.2
  conv_rhs at hp => rw [← List.ofFn_get terms, List.map_ofFn]
  simpa [Fin.sum_ofFn, Function.comp_def] using hp

private theorem rank_pack {S T U : FiniteTensor K} (h : Packing S T U) :
    tensorRank U.value ≤ tensorRank S.value * tensorRank T.value :=
  rank_le_of_restrict (pack_restricts h (diagonalPacking K _ _) (restrict_rank S) (restrict_rank T))

private theorem subrank_pos {T : FiniteTensor K} (p : Cell T) (hp : coeff T p ≠ 0) :
    0 < subrank T := by
  classical
  apply (subrank_spec T).2 1
  refine (restriction_iff _ _).2 ⟨fun _ i ↦ if i = p.1 then (coeff T p)⁻¹ else 0,
    fun _ j ↦ if j = p.2.1 then 1 else 0, fun _ k ↦ if k = p.2.2 then 1 else 0, ?_⟩
  rintro ⟨i, j, k⟩
  rw [diag_one_coeff]
  simp [Fintype.sum_prod_type, mul_ite, hp]

private theorem subrank_zero_of_coeff {T : FiniteTensor K} (h : ∀ p, coeff T p = 0) :
    subrank T = 0 := by
  by_contra hn
  have i : Fin (subrank T) := ⟨0, Nat.pos_of_ne_zero hn⟩
  obtain ⟨a, b, c, habc⟩ := (restriction_iff _ _).1 (subrank_spec T).1
  have := habc (i, i, i)
  simp [diag_coeff, delta, h] at this

private theorem leftDim_power (T : FiniteTensor K) (n : ℕ) :
    (tensorPower T n).leftDim = T.leftDim ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => change (tensorPower T n).leftDim * T.leftDim = _; rw [ih, pow_succ]

private theorem rank_limit (T : FiniteTensor K) : ∃ x : ℝ≥0,
    Tendsto (fun n : ℕ ↦ Real.rpow (tensorRank (tensorPower T (n + 1)).value : ℝ)
      (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (x : ℝ)) := by
  let R (n : ℕ) : ℝ := tensorRank (tensorPower T n).value
  have h : Submultiplicative R := fun m n ↦ by
    dsimp only [R]
    exact_mod_cast rank_pack (powerPacking T m n)
  have hR (n : ℕ) : 0 ≤ R n := Nat.cast_nonneg _
  have ht := h.tendsto_lim hR
  refine ⟨⟨h.lim, le_of_tendsto_of_tendsto' tendsto_const_nhds ht
    (fun n ↦ Real.rpow_nonneg (hR n) _)⟩, ?_⟩
  change Tendsto (fun n : ℕ ↦ R (n + 1) ^ (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 h.lim)
  simpa only [one_div, Function.comp_def] using ht.comp (tendsto_add_atTop_nat 1)

private theorem subrank_limit (T : FiniteTensor K) : ∃ x : ℝ≥0,
    Tendsto (fun n : ℕ ↦ Real.rpow (subrank (tensorPower T (n + 1)) : ℝ)
      (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (x : ℝ)) := by
  classical
  by_cases hz : ∀ p, coeff T p = 0
  · refine ⟨0, ?_⟩
    have zero (n : ℕ) : subrank (tensorPower T (n + 1)) = 0 := by
      apply subrank_zero_of_coeff
      intro p
      let h := canonicalPacking (tensorPower T n) T
      obtain ⟨⟨v, w⟩, rfl⟩ := (pairCells h.left h.mid h.right).surjective p
      exact (h.factor v w).trans (by rw [hz w, mul_zero])
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr
    intro n
    rw [zero, Nat.cast_zero]
    exact (Real.zero_rpow (by positivity : 1 / ((n + 1 : ℕ) : ℝ) ≠ 0)).symm
  obtain ⟨p, hp⟩ := not_forall.mp hz
  have hpos (n : ℕ) : 0 < subrank (tensorPower T n) := by
    induction n with
    | zero =>
      let z : Cell (diagonalTensor K 1) := ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1))
      exact subrank_pos z ((diag_one_coeff z).trans_ne one_ne_zero)
    | succ n ih =>
      exact (Nat.mul_pos ih (subrank_pos p hp)).trans_le
        (subrank_pack (canonicalPacking (tensorPower T n) T))
  -- On nonzero tensors, negative log turns supermultiplicativity into subadditivity.
  let Q (n : ℕ) : ℝ := subrank (tensorPower T n)
  have hQ (n : ℕ) : 0 < Q n := by dsimp only [Q]; exact_mod_cast hpos n
  have h : Subadditive (fun n ↦ -Real.log (Q n)) := by
    intro m n
    have hmul : Q m * Q n ≤ Q (m + n) := by
      dsimp only [Q]
      exact_mod_cast subrank_pack (powerPacking T m n)
    have hlog := Real.log_le_log (mul_pos (hQ m) (hQ n)) hmul
    rw [Real.log_mul (hQ m).ne' (hQ n).ne'] at hlog
    linarith
  let d : ℕ := max 1 T.leftDim
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast le_max_left 1 T.leftDim
  have hb : BddBelow (Set.range (fun n : ℕ ↦ -Real.log (Q n) / n)) := by
    refine ⟨-Real.log d, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using Real.log_nonneg hd
    have hr : Q n ≤ (d : ℝ) ^ n := by
      have := diag_bound (subrank_spec (tensorPower T n)).1
      rw [leftDim_power] at this
      dsimp only [Q]
      exact_mod_cast this.trans (Nat.pow_le_pow_left (le_max_right 1 _) n)
    have hlog := Real.log_le_log (hQ n) hr
    rw [Real.log_pow] at hlog
    apply (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).2
    linarith
  refine ⟨⟨Real.exp (-h.lim), (Real.exp_pos _).le⟩, ?_⟩
  have ht := ((Real.continuous_exp.tendsto _).comp (h.tendsto_lim hb).neg).comp
    (tendsto_add_atTop_nat 1)
  apply ht.congr
  intro n
  change Real.exp (-(-Real.log (Q (n + 1)) / ((n + 1 : ℕ) : ℝ))) =
    Q (n + 1) ^ (1 / ((n + 1 : ℕ) : ℝ))
  rw [Real.rpow_def_of_pos (hQ _)]
  congr 1
  ring

/-- Strassen's asymptotic spectrum consists of the nonnegative real-valued maps on
isomorphism classes of finite-dimensional tensors over a field that are monotone under
restriction, multiplicative under tensor product, additive under direct sum, and send the
diagonal tensor with `r` summands to `r`. Subrank is the largest diagonal tensor restricting
to a tensor. Asymptotic rank and asymptotic subrank are the limits of the positive tensor
powers' ranks and subranks, respectively, raised to the reciprocal of the power.

Sources: V. Strassen, "The asymptotic spectrum of tensors", Journal für die reine und
angewandte Mathematik 384 (1988), 102–152; M. Christandl, P. Vrana and J. Zuiddam,
"Universal points in the asymptotic spectrum of tensors", Journal of the American
Mathematical Society 36 (2023), arXiv:1709.07851. -/
noncomputable def strassenAsymptoticSpectrum (K : Type u) [Field K] : AsymptoticSpectrumData K where
  spectrum := {f | (∀ S T, IsIsomorphic S T → f S = f T) ∧
    (∀ S T, IsRestriction S T → f S ≤ f T) ∧
    (∀ S T, f (tensorProduct S T) = f S * f T) ∧
    (∀ S T, f (tensorDirectSum S T) = f S + f T) ∧
    (∀ r : ℕ, f (diagonalTensor K r) = r)}
  spectrum_spec _ := Iff.rfl
  subrank := subrank
  subrank_spec := subrank_spec
  asymptoticRank T := (rank_limit T).choose
  asymptoticRank_spec T := (rank_limit T).choose_spec
  asymptoticSubrank T := (subrank_limit T).choose
  asymptoticSubrank_spec T := (subrank_limit T).choose_spec

/-- The subrank of a diagonal tensor with `r` summands is `r`, including the empty diagonal.

Sources: M. Christandl, P. Vrana and J. Zuiddam, "Universal points in the asymptotic spectrum
of tensors", arXiv:1709.07851, §§1.1–1.2 (subrank and the restriction order on unit tensors). -/
theorem AsymptoticSpectrumData.subrank_diagonal (D : AsymptoticSpectrumData K) (r : ℕ) :
    D.subrank (diagonalTensor K r) = r := by
  refine le_antisymm (diag_bound (D.subrank_spec _).1) ((D.subrank_spec _).2 r ?_)
  exact ⟨LinearMap.id, LinearMap.id, LinearMap.id, by simp [TensorProduct.map_id]⟩

end Cslib.Complexity.Algebraic.AsymptoticSpectrum
