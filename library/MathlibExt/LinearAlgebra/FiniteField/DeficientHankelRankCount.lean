/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Hankel
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.LinearRecurrence
import Mathlib.LinearAlgebra.Matrix.Block
import MathlibExt.LinearAlgebra.Matrix.RankManifold
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-!
# Rank-deficient Hankel matrices over finite fields

Stratify by the largest nonsingular leading block. Column elimination turns the residuals
of its fitted recurrence into a trailing Hankel block: a first nonzero residual gives an
invertible anti-triangular minor. Comparing level sizes with the unrestricted moment words
of length twice the rank bound avoids a separate full-rank enumeration.
-/

namespace Matrix.HankelDeficient

private def residual {K : Type*} [Field K] {k : ℕ} (s : ℕ → K) (c : Fin k → K) (i : ℕ) :=
  s (k + i) - ∑ j : Fin k, s (i + j.val) * c j

/-- An entry in the correction for column `j` comes from a strictly earlier column. -/
private def shiftIndex {k t : ℕ} (j : Fin t) (hj : k ≤ j.val) (a : Fin k) : Fin t :=
  ⟨j.val - k + a.val, by have := a.isLt; have := j.isLt; omega⟩

private def correction {K : Type*} [Field K] {k t : ℕ} (c : Fin k → K)
    (j : Fin t) (hj : k ≤ j.val) : Fin t → K :=
  ∑ a : Fin k, Pi.single (shiftIndex j hj a) (c a)

private theorem correction_zero {K : Type*} [Field K] {k t : ℕ} (c : Fin k → K)
    {i j : Fin t} (hj : k ≤ j.val) (hij : j ≤ i) : correction c j hj i = 0 := by
  rw [correction, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  apply Pi.single_eq_of_ne
  apply Fin.ne_of_val_ne
  change i.val ≠ j.val - k + a.val
  have := a.isLt
  change j.val ≤ i.val at hij
  omega

/-- The simultaneous column operations are given by an upper unitriangular matrix. -/
private def elimCol {K : Type*} [Field K] {k t : ℕ} (c : Fin k → K) (j : Fin t) : Fin t → K :=
  if hj : k ≤ j.val then Pi.single j 1 - correction c j hj else Pi.single j 1

private theorem det_elim {K : Type*} [Field K] {k t : ℕ} (c : Fin k → K) :
    Matrix.det (fun i j : Fin t => elimCol c j i) = 1 := by
  let U : Matrix (Fin t) (Fin t) K := fun i j => elimCol c j i
  change U.det = 1
  have hu : U.IsUpperTriangular := by
    intro i j h
    change j < i at h
    by_cases hj : k ≤ j.val <;>
      simp [U, elimCol, hj, Pi.single_eq_of_ne h.ne', correction_zero c _ h.le]
  rw [det_of_isUpperTriangular hu]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : k ≤ i.val <;> simp [U, elimCol, hi, correction_zero c _ (le_refl i)]

/-- Reverse the rows of the residual block. It becomes triangular, with constant diagonal. -/
private theorem residualBlock_det_iff {K : Type*} [Field K] {k d : ℕ} (r : ℕ → K)
    (hz : ∀ i, i < k + d → r i = 0) :
    Matrix.det (fun i j : Fin (d + 1) => r (k + i.val + j.val)) ≠ 0 ↔ r (k + d) ≠ 0 := by
  let D : Matrix (Fin (d + 1)) (Fin (d + 1)) K := fun i j => r (k + i.val + j.val)
  let R := D.submatrix Fin.revPerm id
  have hu : R.IsUpperTriangular := by
    intro i j h
    change j.val < i.val at h
    change r (k + (i.rev).val + j.val) = 0
    apply hz
    rw [Fin.val_rev]
    omega
  have hd (i : Fin (d + 1)) : R.diag i = r (k + d) := by
    change r (k + i.rev.val + i.val) = _
    rw [Fin.val_rev]
    congr 1
    omega
  have he : R.det ≠ 0 ↔ D.det ≠ 0 := by
    change (D.submatrix Fin.revPerm id).det ≠ 0 ↔ _
    rw [det_permute]
    have hs := ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (d + 1)))).isUnit.map
      (Int.castRingHom K)).ne_zero
    exact mul_ne_zero_iff_left hs
  change D.det ≠ 0 ↔ _
  rw [← he, hu.det_ne_zero_iff]
  simp only [hd, forall_const]

private theorem elim_blocks {K : Type*} [Field K] {k m : ℕ} (s : ℕ → K) (c : Fin k → K)
    (hz : ∀ i < k + m - 1, residual s c i = 0) :
    let H := hankelFin (k + m) s
    let U : Matrix (Fin (k + m)) (Fin (k + m)) K := fun i j => elimCol c j i
    let C : Matrix (Fin m) (Fin k) K := fun i j => s (k + i.val + j.val)
    (H * U).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (hankelFin k s) 0 C (hankelFin m (fun i => residual s c (k + i))) := by
  let H := hankelFin (k + m) s
  let U : Matrix (Fin (k + m)) (Fin (k + m)) K := fun i j => elimCol c j i
  have hleft (i : Fin (k + m)) (j : Fin k) :
      (H * U) i (Fin.castAdd m j) = s (i.val + j.val) := by
    change H i ⬝ᵥ elimCol c (Fin.castAdd m j) = _
    have hj : ¬ k ≤ (Fin.castAdd m j).val := Nat.not_le_of_lt j.isLt
    rw [elimCol, dite_eq_right hj, dotProduct_single_one]
    rfl
  have hright (i : Fin (k + m)) (j : Fin m) :
      (H * U) i (Fin.natAdd k j) = residual s c (i.val + j.val) := by
    change H i ⬝ᵥ elimCol c (Fin.natAdd k j) = _
    have hj : k ≤ (Fin.natAdd k j).val := by change k ≤ k + j.val; omega
    rw [elimCol, dite_eq_left hj]
    simp only [dotProduct_sub, correction, dotProduct_sum,
      dotProduct_single, mul_one, H, hankelFin_apply, shiftIndex, Fin.val_natAdd,
      Nat.add_sub_cancel_left, residual, Nat.add_assoc]
    congr 2
    omega
  ext (i | i) (j | j)
  · exact hleft _ _
  · change (H * U) (i.castAdd m) (Fin.natAdd k j) = 0
    rw [hright]
    apply hz
    change i.val + j.val < k + m - 1
    omega
  · exact hleft _ _
  · change (H * U) (Fin.natAdd k i) (Fin.natAdd k j) = residual s c (k + (i.val + j.val))
    simpa only [Fin.val_natAdd, Nat.add_assoc] using hright (Fin.natAdd k i) j

private theorem next_det_iff {K : Type*} [Field K] {k t : ℕ} (hkt : k < t)
    (s : ℕ → K) (c : Fin k → K) (hk : (Matrix.hankelFin k s).det ≠ 0)
    (hz : ∀ i, i < t - 1 → residual s c i = 0) :
    (Matrix.hankelFin t s).det ≠ 0 ↔ residual s c (t - 1) ≠ 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, t = k + (d + 1) := ⟨t - k - 1, by omega⟩
  let H := hankelFin (k + (d + 1)) s
  have he := elim_blocks s c (m := d + 1) hz
  let U : Matrix (Fin (k + (d + 1))) (Fin (k + (d + 1))) K := fun i j => elimCol c j i
  let C : Matrix (Fin (d + 1)) (Fin k) K := fun i j => s (k + i.val + j.val)
  let D := hankelFin (d + 1) (fun i => residual s c (k + i))
  have hdet := congrArg Matrix.det he
  change ((H * U).submatrix finSumFinEquiv finSumFinEquiv).det =
    (fromBlocks (hankelFin k s) 0 C D).det at hdet
  rw [det_submatrix_equiv_self, det_mul, det_elim c, mul_one, det_fromBlocks_zero₁₂] at hdet
  change H.det ≠ 0 ↔ _
  rw [hdet, mul_ne_zero_iff_left hk]
  change (Matrix.det (fun i j : Fin (d + 1) => residual s c (k + (i.val + j.val))) ≠ 0) ↔ _
  simpa only [Nat.add_assoc, Nat.add_succ_sub_one] using
    (residualBlock_det_iff (k := k) (d := d) (residual s c) (by intro i hi; apply hz; omega))


/-- After the zero antidiagonals, the first nonzero one exhibits an invertible trailing minor. -/
private theorem trailing_rank_iff {K : Type*} [Field K] (g : ℕ → K) {m b : ℕ} (hb : b < m)
    (h₀ : ∀ i < m - 1, g i = 0) :
    (hankelFin m g).rank ≤ b ↔ ∀ i < 2 * m - b - 1, g i = 0 := by
  classical
  constructor
  · intro hr i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      by_cases h : i < m - 1
      · exact h₀ _ h
      let a := i + 1 - m
      let d := m - a - 1
      have hsum : (a + a) + d = i := by dsimp [a, d]; omega
      let ix (j : Fin (d + 1)) : Fin m := ⟨a + j.val, by dsimp [a, d] at *; omega⟩
      by_contra hn
      let D := (hankelFin m g).submatrix ix ix
      have hD : D = fun u v : Fin (d + 1) => g (a + a + u.val + v.val) := by
        ext u v; change g ((a + u.val) + (a + v.val)) = _; congr 1; omega
      have hdet : D.det ≠ 0 := by
        rw [hD, residualBlock_det_iff g (by intro j hj; rw [hsum] at hj; exact ih _ hj (by omega)),
          hsum]; exact hn
      have hle := (hankelFin m g).rank_submatrix_le ix ix
      change D.rank ≤ _ at hle
      rw [rank_of_det_ne_zero hdet, Fintype.card_fin] at hle
      dsimp [a, d] at hle; omega
  · intro hz
    let ix (j : Fin b) : Fin m := ⟨m - b + j.val, by omega⟩
    let T := Finset.univ.image ix
    have hsize : T.card ≤ b := by
      simpa [T] using (Finset.card_image_le (f := ix) (s := Finset.univ))
    apply le_trans ((hankelFin m g).rank_le_card_of_support_subset T ?_) hsize
    rw [Function.support_subset_iff']
    intro i hi
    have hlow : i.val < m - b := by
      by_contra! hn
      exact hi (Finset.mem_image.mpr ⟨⟨i.val - (m - b), by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp [ix]; omega)⟩)
    funext j; exact hz (i.val + j.val) (by omega)

private theorem rank_at_level {K : Type*} [Field K] {n k r : ℕ} (hk : k ≤ r) (hr : r < n)
    (s : ℕ → K) (c : Fin k → K) (hdet : (hankelFin k s).det ≠ 0)
    (hz : ∀ i < n, residual s c i = 0) :
    (hankelFin n s).rank ≤ r ↔ ∀ i < 2 * n - r - 1, residual s c i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  let H := hankelFin (k + m) s
  let U : Matrix (Fin (k + m)) (Fin (k + m)) K := fun i j => elimCol c j i
  let g (i : ℕ) := residual s c (k + i)
  let C : Matrix (Fin m) (Fin k) K := fun i j => s (k + i.val + j.val)
  have he := elim_blocks s c (m := m) (fun i hi => hz i (by omega))
  have hRank := congrArg Matrix.rank he
  change ((H * U).submatrix finSumFinEquiv finSumFinEquiv).rank =
    (fromBlocks (hankelFin k s) 0 C (hankelFin m g)).rank at hRank
  have hU : U.det ≠ 0 := by rw [show U.det = 1 from det_elim c]; exact one_ne_zero
  rw [rank_submatrix, rank_mul_eq_left_of_det_ne_zero U H hU,
    rank_fromBlocks_of_isUnit_det _ _ _ _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.mul_zero, sub_zero, Fintype.card_fin] at hRank
  change H.rank ≤ r ↔ _
  rw [hRank, show k + (hankelFin m g).rank ≤ r ↔ (hankelFin m g).rank ≤ r - k by omega,
    trailing_rank_iff g (by omega)]
  · constructor
    · intro h i hi
      by_cases hl : i < k
      · exact hz _ (by omega)
      · have hh := h (i - k) (by omega); simpa [g, Nat.add_sub_of_le (Nat.le_of_not_gt hl)] using hh
    · intro h i hi; exact h (k + i) (by omega)
  · intro i hi; exact hz _ (by omega)

private def moment {K : Type*} [Zero K] {l : ℕ} (v : Fin l → K) (i : ℕ) : K :=
  if h : i < l then v ⟨i, h⟩ else 0

section Prefixes

variable {K : Type*} [Field K] {n k : ℕ}

omit [Field K] in
private theorem hankel_congr_prefix {s t : ℕ → K} (h : ∀ a < 2 * k, s a = t a) :
    Matrix.hankelFin k s = Matrix.hankelFin k t := by
  ext i j
  exact h (i.val + j.val) (by omega)

private theorem residual_congr_prefix {s t : ℕ → K} (c : Fin k → K) (i : ℕ)
    (h : ∀ a ≤ k + i, s a = t a) : residual s c i = residual t c i := by
  unfold residual
  rw [h _ le_rfl]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h (i + j.val) (by omega)]

/-- The first `k` residual equations form one nonsingular Hankel system. -/
private theorem unique_coeff (s : ℕ → K) (hd : (Matrix.hankelFin k s).det ≠ 0) :
    ∃! c : Fin k → K, ∀ i < k, residual s c i = 0 := by
  let A := Matrix.hankelFin k s
  let b : Fin k → K := fun i ↦ s (k + i.val)
  have hu : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
  have he (c : Fin k → K) : (∀ i < k, residual s c i = 0) ↔ A.mulVec c = b := by
    constructor
    · intro h
      funext i
      exact (sub_eq_zero.mp (h i.val i.isLt)).symm
    · intro h i hi
      exact sub_eq_zero.mpr (congrFun h ⟨i, hi⟩).symm
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu b
  exact ⟨c, (he c).mpr hc, fun d hd' ↦
    Matrix.mulVec_injective_iff_isUnit.mpr hu (((he d).mp hd').trans hc.symm)⟩

/-- Agreement propagates from `k` initial values across any finite run of equations. -/
private theorem agree_until {s t : ℕ → K} {m : ℕ} (c : Fin k → K)
    (h₀ : ∀ a < k, s a = t a) (hs : ∀ i < m, residual s c i = 0)
    (ht : ∀ i < m, residual t c i = 0) : ∀ a < k + m, s a = t a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    by_cases h : a < k
    · exact h₀ a h
    · let i := a - k
      have hi : i < m := by dsimp [i]; omega
      have hai : k + i = a := by dsimp [i]; omega
      have es := sub_eq_zero.mp (hs i hi)
      have et := sub_eq_zero.mp (ht i hi)
      rw [← hai, es, et]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ih (i + j.val) (by omega) (by omega)]

private abbrev Prefix (K : Type*) [Field K] (k : ℕ) :=
  {w : Fin (2 * k) → K // (Matrix.hankelFin k (moment w)).det ≠ 0}

private abbrev Fiber (K : Type*) [Field K] (n k L : ℕ) :=
  {v : Fin (2 * n) → K // (Matrix.hankelFin k (moment v)).det ≠ 0 ∧
    ∃ c : Fin k → K, ∀ i, i < L → residual (moment v) c i = 0}

private def takePrefix (hkn : k < n) (v : Fin (2 * n) → K) : Fin (2 * k) → K :=
  fun a ↦ v ⟨a.val, by omega⟩

private theorem moment_takePrefix (hkn : k < n) (v : Fin (2 * n) → K) (a : ℕ)
    (ha : a < 2 * k) : moment (takePrefix hkn v) a = moment v a := by
  simp [moment, takePrefix, ha, show a < 2 * n by omega]

private def splitMoments {L : ℕ} (hkn : k < n) (hlen : k + L ≤ 2 * n) (v : Fiber K n k L) :
    Prefix K k × (Fin (2 * n - (k + L)) → K) :=
  (⟨takePrefix hkn v.val, by
    rw [hankel_congr_prefix (moment_takePrefix hkn v.val)]
    exact v.property.1⟩, fun j ↦ v.val ⟨k + L + j.val, by omega⟩)

private theorem splitMoments_injective {L : ℕ} (hkn : k < n) (hkL : k ≤ L) (hlen : k + L ≤ 2 * n) :
    Function.Injective (splitMoments (K := K) hkn hlen) := by
  intro v w h
  have hp : takePrefix hkn v.val = takePrefix hkn w.val := congrArg (fun x ↦ x.1.val) h
  have ht : (splitMoments hkn hlen v).2 = (splitMoments hkn hlen w).2 := congrArg Prod.snd h
  have hp' (a : ℕ) (ha : a < 2 * k) : moment v.val a = moment w.val a := by
    rw [← moment_takePrefix hkn v.val a ha, hp, moment_takePrefix hkn w.val a ha]
  obtain ⟨c, hc⟩ := v.property.2
  obtain ⟨d, hd⟩ := w.property.2
  obtain ⟨e, _, he⟩ := unique_coeff _ v.property.1
  have hce := he c fun i hi ↦ hc i (by omega)
  have hde := he d fun i hi ↦ by
    rw [residual_congr_prefix d i (fun a ha ↦ hp' a (by omega))]
    exact hd i (by omega)
  have hcd : c = d := hce.trans hde.symm
  rw [← hcd] at hd
  have hrun := agree_until c (fun a ha ↦ hp' a (by omega)) hc hd
  apply Subtype.ext
  funext a
  by_cases ha : a.val < k + L
  · simpa [moment, a.isLt] using hrun a.val ha
  · let j : Fin (2 * n - (k + L)) := ⟨a.val - (k + L), by omega⟩
    have hj : k + L + j.val = a.val := by dsimp [j]; omega
    simpa [splitMoments, hj] using congrFun ht j

private theorem splitMoments_surjective {L : ℕ} (hkn : k < n) (hkL : k ≤ L) (hlen : k + L ≤ 2 * n) :
    Function.Surjective (splitMoments (K := K) hkn hlen) := by
  rintro ⟨w, tail⟩
  obtain ⟨c, hc, _⟩ := unique_coeff _ w.property
  let E : LinearRecurrence K := ⟨k, c⟩
  let init : Fin k → K := fun i ↦ moment w.val i.val
  let s := E.mkSol init
  have hs (i : ℕ) : residual s c i = 0 := by
    apply sub_eq_zero.mpr
    simpa only [E, Nat.add_comm i k, mul_comm] using E.is_sol_mkSol init i
  have h₀ (a : ℕ) (ha : a < k) : s a = moment w.val a :=
    E.mkSol_eq_init init ⟨a, ha⟩
  have hpre (a : ℕ) (ha : a < 2 * k) : s a = moment w.val a :=
    agree_until c h₀ (fun i _ ↦ hs i) hc a (by omega)
  let v : Fin (2 * n) → K := fun a ↦
    if h : a.val < k + L then s a.val else tail ⟨a.val - (k + L), by omega⟩
  have hv (a : ℕ) (ha : a < k + L) : moment v a = s a := by
    simp [moment, v, show a < 2 * n by omega, ha]
  have hvw (a : ℕ) (ha : a < 2 * k) : moment v a = moment w.val a :=
    (hv a (by omega)).trans (hpre a ha)
  have hdet : (Matrix.hankelFin k (moment v)).det ≠ 0 := by
    rw [hankel_congr_prefix hvw]
    exact w.property
  have hrec (i : ℕ) (hi : i < L) : residual (moment v) c i = 0 := by
    rw [residual_congr_prefix c i (fun a ha ↦ hv a (by omega)), hs]
  refine ⟨⟨v, hdet, c, hrec⟩, Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    funext a
    simpa [moment, takePrefix, a.isLt, show a.val < 2 * n by omega, splitMoments] using
      hvw a.val a.isLt
  · funext j
    change v ⟨k + L + j.val, _⟩ = tail j
    simp [v, Nat.not_lt_of_ge (Nat.le_add_right (k + L) j.val)]

private theorem run_card (K : Type*) [Field K] {n k L : ℕ} (hkn : k < n) (hkL : k ≤ L)
    (hlen : k + L ≤ 2 * n) : Nat.card (Fiber K n k L) = Nat.card (Prefix K k) *
      Nat.card K ^ (2 * n - (k + L)) := by
  let e := Equiv.ofBijective (splitMoments (K := K) hkn hlen)
    ⟨splitMoments_injective hkn hkL hlen, splitMoments_surjective hkn hkL hlen⟩
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin] using Nat.card_congr e

end Prefixes

private def level {K : Type*} [Field K] (s : ℕ → K) (n k : ℕ) : Prop :=
  (hankelFin k s).det ≠ 0 ∧ ∀ t, k < t → t ≤ n → (hankelFin t s).det = 0

private theorem level_iff {K : Type*} [Field K]
    (s : ℕ → K) {n k : ℕ} (hkn : k < n) : level s n k ↔
      (hankelFin k s).det ≠ 0 ∧ ∃ c : Fin k → K, ∀ i, i < n → residual s c i = 0 := by
  constructor
  · rintro ⟨hk, hmax⟩
    obtain ⟨c, hc, _⟩ := unique_coeff s hk
    refine ⟨hk, c, ?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hin
      by_cases hik : i < k
      · exact hc i hik
      · have hkt : k < i + 1 := by omega
        have step := next_det_iff hkt s c hk (fun j hj ↦ ih j (by omega) (by omega))
        by_contra hne
        exact (step.mpr (by simpa using hne)) (hmax _ hkt (by omega))
  · rintro ⟨hk, c, hc⟩
    refine ⟨hk, ?_⟩
    intro t hkt htn
    have hlast : t - 1 < n := (Nat.sub_le_sub_right htn 1).trans_lt (Nat.sub_one_lt_of_lt hkn)
    have step := next_det_iff hkt s c hk (fun j hj ↦ hc j (hj.trans hlast))
    by_contra hne
    exact (step.mp hne) (hc _ hlast)

private theorem hankelFin_eq_iff {K : Type*} {n : ℕ} (hn : 0 < n) {s u : ℕ → K} :
    Matrix.hankelFin n s = Matrix.hankelFin n u ↔ ∀ t < 2 * n - 1, s t = u t := by
  constructor
  · intro h t ht
    let i : Fin n := ⟨min t (n - 1), by omega⟩
    let j : Fin n := ⟨t - i.val, by dsimp [i]; omega⟩
    have hij : i.val + j.val = t := by dsimp [i, j]; omega
    simpa only [Matrix.hankelFin_apply, hij] using congrArg (fun A => A i j) h
  · intro h
    ext i j
    exact h (i.val + j.val) (by have := i.isLt; have := j.isLt; omega)

private theorem prefix_vs_matrix (K : Type*) [Field K] (n : ℕ) (hn : 0 < n)
    (P : Matrix (Fin n) (Fin n) K → Prop) :
    Nat.card {v : Fin (2 * n) → K // P (Matrix.hankelFin n (moment v))} =
      Nat.card {A : Matrix (Fin n) (Fin n) K // (∃ s : ℕ → K, A = Matrix.hankelFin n s) ∧ P A} *
        Nat.card K := by
  let last : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  rw [← Nat.card_prod]
  apply Nat.card_eq_of_bijective (fun v =>
    (⟨Matrix.hankelFin n (moment v.val), ⟨moment v.val, rfl⟩, v.property⟩, v.val last))
  constructor
  · intro v w h
    apply Subtype.ext
    funext t
    by_cases ht : t.val < 2 * n - 1
    · have hm : Matrix.hankelFin n (moment v.val) = Matrix.hankelFin n (moment w.val) :=
        congrArg (fun p => p.1.val) h
      have he := (hankelFin_eq_iff hn).mp hm t ht
      simpa [moment, t.isLt] using he
    · have e : t = last := Fin.ext (by dsimp [last]; omega)
      exact e ▸ congrArg Prod.snd h
  · rintro ⟨⟨A, ⟨s, rfl⟩, hP⟩, x⟩
    let v (t : Fin (2 * n)) : K := if t.val < 2 * n - 1 then s t.val else x
    have he : Matrix.hankelFin n (moment v) = Matrix.hankelFin n s := by
      apply (hankelFin_eq_iff hn).mpr
      intro t ht
      simp [moment, v, ht, show t < 2 * n by omega]
    refine ⟨⟨v, he.symm ▸ hP⟩, Prod.ext (Subtype.ext he) ?_⟩
    simp [v, last]



private noncomputable def last {K : Type*} [Field K] (n : ℕ) (s : ℕ → K) : ℕ :=
  open scoped Classical in Nat.findGreatest (fun k => (hankelFin k s).det ≠ 0) n

private theorem last_spec {K : Type*} [Field K] (n : ℕ) (s : ℕ → K) :
    last n s ≤ n ∧ level s n (last n s) := by
  classical
  have h₀ : (hankelFin 0 s).det ≠ 0 := by simp
  refine ⟨Nat.findGreatest_le _, ?_, ?_⟩
  · exact Nat.findGreatest_spec (P := fun k => (hankelFin k s).det ≠ 0) (Nat.zero_le n) h₀
  · exact fun t ht htn => not_not.mp (Nat.findGreatest_is_greatest ht htn)

private theorem level_unique {K : Type*} [Field K] {n k : ℕ} {s : ℕ → K} (hkn : k ≤ n)
    (hk : level s n k) : last n s = k := by
  classical
  apply le_antisymm _ (Nat.le_findGreatest hkn hk.1)
  by_contra! h
  exact (last_spec n s).2.1 (hk.2 _ h (last_spec n s).1)

private theorem level_sum {K : Type*} [Field K] [Finite K] {n r : ℕ} (hr : r ≤ n)
    (P : (Fin (2 * n) → K) → Prop) (hp : ∀ v, P v → last n (moment v) ≤ r) :
    Nat.card {v // P v} = ∑ k : Fin (r + 1), Nat.card {v // P v ∧ level (moment v) n k} := by
  let e : {v // P v} ≃ Σ k : Fin (r + 1), {v // P v ∧ level (moment v) n k} := {
    toFun := fun v => ⟨⟨_, Nat.lt_succ_of_le (hp v.val v.prop)⟩, v.val, v.prop,
      (last_spec n (moment v.val)).2⟩
    invFun := fun x => ⟨x.2.val, x.2.prop.1⟩
    left_inv := fun _ => rfl
    right_inv := fun ⟨⟨k,hk⟩, ⟨v,hv,hl⟩⟩ => by
      obtain rfl := level_unique (by omega : k ≤ n) hl
      rfl }
  rw [Nat.card_congr e, Nat.card_sigma]

private theorem level_rank_le {K : Type*} [Field K] {n k : ℕ} (hkn : k ≤ n) {s : ℕ → K}
    (hk : level s n k) : k ≤ (hankelFin n s).rank := by
  let ix (i : Fin k) : Fin n := ⟨i.val, by omega⟩
  have h := (hankelFin n s).rank_submatrix_le ix ix
  change (hankelFin k s).rank ≤ _ at h
  simpa only [rank_of_det_ne_zero hk.1, Fintype.card_fin] using h

private theorem bounded_word_count (K : Type*) [Field K] [Finite K] (n r : ℕ) (hr : r < n) :
    Nat.card {v : Fin (2 * n) → K // (hankelFin n (moment v)).rank ≤ r} =
      Nat.card K ^ (2 * r) * Nat.card K := by
  let q := Nat.card K
  have hs := level_sum (K := K) (n := r) (r := r) le_rfl (fun _ => True)
    (fun v _ => (last_spec r (moment v)).1)
  simp only [Nat.card_subtype_true, Nat.card_fun, Nat.card_fin, true_and] at hs
  rw [level_sum hr.le (fun v => (hankelFin n (moment v)).rank ≤ r) (fun v hv =>
    (level_rank_le (last_spec n (moment v)).1 (last_spec n (moment v)).2).trans hv),
    hs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hkr : k.val ≤ r := Nat.le_of_lt_succ k.isLt
  have hkn := hkr.trans_lt hr
  let L := 2 * n - r - 1
  have ea (v : Fin (2 * n) → K) :
      (hankelFin n (moment v)).rank ≤ r ∧ level (moment v) n k ↔
      (hankelFin k (moment v)).det ≠ 0 ∧ ∃ c : Fin k → K, ∀ i < L, residual (moment v) c i = 0 := by
    rw [level_iff _ hkn]
    constructor
    · rintro ⟨hA, hd, c, hc⟩
      exact ⟨hd, c, (rank_at_level hkr hr _ c hd hc).mp hA⟩
    · rintro ⟨hd, c, hc⟩
      have hz (i : ℕ) (hi : i < n) := hc i (show i < L by dsimp [L]; omega)
      exact ⟨(rank_at_level hkr hr _ c hd hz).mpr hc, hd, c, hz⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight ea)]
  change Nat.card (Fiber K n k L) = _
  rw [run_card K hkn (by dsimp [L]; omega) (by dsimp [L]; omega)]
  have he : 2 * n - (k.val + L) = r - k.val + 1 := by dsimp [L]; omega
  rw [he, pow_succ, ← mul_assoc]
  congr 1
  by_cases hk : k.val = r
  · rw [hk, Nat.sub_self, pow_zero, mul_one]
    apply Nat.card_congr (Equiv.subtypeEquivRight _)
    intro v; exact ⟨fun hd => ⟨hd, fun t ht htr => False.elim (by omega)⟩, And.left⟩
  · have hk' : k.val < r := by omega
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun v : Fin (2 * r) → K =>
      level_iff (moment v) hk')]
    have hh := run_card K (n := r) (k := k.val) (L := r) hk' hkr (by omega)
    rw [show 2 * r - (k.val + r) = r - k.val by omega] at hh
    exact hh.symm

end Matrix.HankelDeficient

namespace Matrix

open HankelDeficient

/-- **Deficient ranks of Hankel matrices.** If $0\le r<n$ and $K$ is a finite field of order $q$,
exactly $q^{2r}$ distinct $n\times n$ Hankel matrices over $K$ have rank at most $r$.
When $1\le r<n$,
exactly $q^{2r-2}(q^2-1)$ have rank $r$. These count matrices, not choices of an infinite
sequence representing the entries. In particular the counts do not depend on $n$ once $n>r$.

Source: M. García-Armas, S. R. Ghorpade and S. Ram, *Relatively Prime Polynomials and
Nonsingular Hankel Matrices over Finite Fields*, Journal of Combinatorial Theory, Series A
118 (2011), no. 3, 819–828, [DOI](https://doi.org/10.1016/j.jcta.2010.11.005), read in
[arXiv:1011.1760v1](https://arxiv.org/pdf/1011.1760v1#page=6), §5, Theorem 5.1, (9), p. 6,
Lemmas 5.2–5.3 and 5.5, Corollaries 5.4 and 5.6, pp. 7–10. They give the two counts by
stratifying according to the last nonsingular leading block and the recurrence it determines.
Their introduction (p. 1) traces the Hankel nonsingularity count and a more general result to
Daykin [3]. -/
public theorem natCard_deficient_hankel_rank {K : Type*} [Field K] [Finite K] {n r : ℕ}
    (hr : r < n) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // (∃ s : ℕ → K, A = hankelFin n s) ∧ A.rank ≤ r} =
        Nat.card K ^ (2 * r) ∧
      (0 < r → Nat.card {A : Matrix (Fin n) (Fin n) K //
        (∃ s : ℕ → K, A = hankelFin n s) ∧ A.rank = r} =
        Nat.card K ^ (2 * r - 2) * (Nat.card K ^ 2 - 1)) := by
  classical
  let H (A : Matrix (Fin n) (Fin n) K) := ∃ s : ℕ → K, A = hankelFin n s
  have cumulative (t : ℕ) (ht : t < n) : Nat.card {A // H A ∧ A.rank ≤ t} = Nat.card K ^ (2*t) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := K))
    rw [← prefix_vs_matrix K n (by omega) (fun A => A.rank ≤ t)]
    exact bounded_word_count K n t ht
  refine ⟨cumulative _ hr, ?_⟩
  intro hrpos
  obtain ⟨t,rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  let T := {A : Matrix (Fin n) (Fin n) K | H A ∧ A.rank ≤ t + 1}
  let S := {A : Matrix (Fin n) (Fin n) K | H A ∧ A.rank ≤ t}
  have hs : S ⊆ T := fun _ h => ⟨h.1, h.2.trans (Nat.le_succ _)⟩
  have he : {A : Matrix (Fin n) (Fin n) K | H A ∧ A.rank = t + 1} = T \ S := by
    ext A; change _ ↔ (_ ∧ A.rank ≤ t + 1) ∧ ¬(_ ∧ A.rank ≤ t); constructor
    · rintro ⟨h,ht⟩; exact ⟨⟨h, ht.le⟩, fun hh => by omega⟩
    · rintro ⟨⟨h,ht⟩,hh⟩; exact ⟨h, by by_contra! hn; exact hh ⟨h, by omega⟩⟩
  change Set.ncard {A : Matrix (Fin n) (Fin n) K | H A ∧ A.rank = t + 1} = _
  rw [he, Set.ncard_sdiff hs, show T.ncard = _ from cumulative _ hr,
    show S.ncard = _ from cumulative _ (by omega)]
  rw [show 2 * (t + 1) - 2 = 2 * t by omega, show 2 * (t + 1) = 2 * t + 2 by omega, pow_add,
    Nat.mul_sub_one]

end Matrix
