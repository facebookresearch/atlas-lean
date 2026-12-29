/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
import MathlibExt.LinearAlgebra.Matrix.ConjInvariantMultilinear
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NoncommRing
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chern--Weil classes do not depend on the connection

Let `C` and `D` be smooth connections on the same smooth complex vector bundle over a smooth
manifold, and let `P` and `Q` be closed smooth real forms whose values are the normalized
Chern--Weil values of `C` and of `D` in the same positive degree `2 (q + 1)`
(`ChernWeilFormSource`). Then `P` and `Q` have the same class in the closed/exact de Rham quotient
(`native_chernWeil_class_independence`): their difference is the exterior derivative of a global
smooth `(2 q + 1)`-form. The chart exterior derivative is assumed to satisfy the basic laws
`ExteriorTheory`; the manifold need not be Hausdorff or second countable.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open Finset Function
open MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open scoped ContDiff Manifold Matrix.Norms.Elementwise Polynomial Topology

/-! ### Signed sums over permutations of the arguments -/

section SignedSum

variable {ι V A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]

/-- The signed sum of a function of `ι`-tuples over all permutations of the arguments. -/
private def signedSum (g : (ι → V) → A) (v : ι → V) : A :=
  ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • g (v ∘ σ)

private theorem signedSum_add (g h : (ι → V) → A) (v : ι → V) :
    signedSum (fun w ↦ g w + h w) v = signedSum g v + signedSum h v := by
  simp only [signedSum, smul_add, sum_add_distrib]

private theorem signedSum_sum {κ : Type*} (s : Finset κ) (g : κ → (ι → V) → A) (v : ι → V) :
    signedSum (fun w ↦ ∑ k ∈ s, g k w) v = ∑ k ∈ s, signedSum (g k) v := by
  simp only [signedSum, smul_sum]
  exact sum_comm

private theorem signedSum_comp_perm (π : Equiv.Perm ι) (g : (ι → V) → A) (v : ι → V) :
    signedSum (fun w ↦ g (w ∘ π)) v = Equiv.Perm.sign π • signedSum g v := by
  simp only [signedSum, smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ ↦ ?_
  rw [Equiv.coe_mulRight, Equiv.Perm.sign_mul, smul_smul, mul_comm (Equiv.Perm.sign σ),
    ← mul_assoc, Int.units_mul_self, one_mul, Equiv.Perm.coe_mul, comp_assoc]

/-- Antisymmetrizing a function in two of its arguments doubles its signed sum. -/
private theorem two_nsmul_signedSum {i j : ι} (hij : i ≠ j) (g : (ι → V) → A) (v : ι → V) :
    2 • signedSum g v = signedSum (fun w ↦ g w - g (w ∘ Equiv.swap i j)) v := by
  have h := signedSum_comp_perm (Equiv.swap i j) g v
  simp only [signedSum, smul_sub, sum_sub_distrib] at h ⊢
  rw [h, Equiv.Perm.sign_swap hij, Units.neg_smul, one_smul, sub_neg_eq_add, two_nsmul]

/-- If `g w + g (w ∘ π) + g (w ∘ π ∘ π)` vanishes for all `w`, for an even permutation `π`, then so
does the signed sum of `g`. -/
private theorem signedSum_eq_zero_of_cyclic (π : Equiv.Perm ι) (hπ : Equiv.Perm.sign π = 1)
    (g : (ι → V) → ℂ) (h : ∀ w, g w + g (w ∘ π) + g (w ∘ π ∘ π) = 0) (v : ι → V) :
    signedSum g v = 0 := by
  have h1 := signedSum_comp_perm π g v
  have h2 := signedSum_comp_perm (π * π) g v
  have h0 : signedSum (fun w ↦ g w + g (w ∘ π) + g (w ∘ π ∘ π)) v = 0 := by
    simp [h, signedSum]
  rw [signedSum_add, signedSum_add] at h0
  simp only [Equiv.Perm.sign_mul, hπ, one_smul, mul_one, Equiv.Perm.coe_mul] at h1 h2
  rw [h1, h2, ← two_mul] at h0
  linear_combination (1 / 3 : ℂ) * h0

/-- A signed sum over the permutations of `m + 1` arguments is the alternating sum, over the
argument `v i` that comes first, of signed sums over the permutations of the other `m`. -/
private theorem sum_neg_one_pow_smul_signedSum {m : ℕ} (g : V → (Fin m → V) → A)
    (v : Fin (m + 1) → V) :
    ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • signedSum (g (v i)) (i.removeNth v) =
      signedSum (fun w ↦ g (w 0) (Fin.tail w)) v := by
  let e : Fin (m + 1) × Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1)) := fun p ↦
    p.1.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, p.2)
  have he0 (p) : e p 0 = p.1 := by simp [e]
  have hes (p k) : e p (Fin.succ k) = p.1.succAbove (p.2 k) := by simp [e]
  have he : Injective e := by
    rintro ⟨i, σ⟩ ⟨j, τ⟩ h
    obtain rfl : i = j := by simpa [he0] using congrArg (· 0) h
    refine Prod.ext rfl (Equiv.ext fun k ↦ ?_)
    simpa [hes] using congrArg (· k.succ) h
  have hbij : Bijective e := (Fintype.bijective_iff_injective_and_card e).2
    ⟨he, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  simp only [signedSum, smul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_bijective e hbij _ _ fun p ↦ ?_
  have h0 : (v ∘ e p) 0 = v p.1 := by simp [he0]
  have h1 : Fin.tail (v ∘ e p) = p.1.removeNth v ∘ p.2 := by
    ext1 k
    simp [Fin.tail, hes, Fin.removeNth]
  have hs : Equiv.Perm.sign (e p) = (-1) ^ (p.1 : ℕ) * Equiv.Perm.sign p.2 := by
    simp [e, Equiv.Perm.decomposeFin.symm_sign]
  rw [h0, h1, hs, mul_smul]
  congr 1

end SignedSum

/-! ### The polarized sum of principal minors -/

section MinorSum

variable {r k : ℕ}

/-- The multilinear function `(X₁, …, X_k) ↦ ∑_f ∑_τ sign τ ∏ₐ Xₐ (f a) (f (τ a))` of `k` matrices,
over all maps `f : Fin k → Fin r` and permutations `τ` of `Fin k`. -/
private def minorSum (r k : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ Matrices r) ℂ :=
  ∑ f : Fin k → Fin r, ∑ τ : Equiv.Perm (Fin k), Equiv.Perm.sign τ •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap fun a ↦
      (Matrix.entryLinearMap ℂ ℂ (f a) (f (τ a))).toContinuousLinearMap

private theorem minorSum_apply (X : Fin k → Matrices r) :
    minorSum r k X = ∑ f : Fin k → Fin r, ∑ τ : Equiv.Perm (Fin k),
      Equiv.Perm.sign τ • ∏ a, X a (f a) (f (τ a)) := by
  simp [minorSum, sum_apply]

/-- In `minorSum`, the maps `f` that are not injective contribute zero. -/
private theorem minorSum_eq_sum_embedding (X : Fin k → Matrices r) :
    minorSum r k X = ∑ f : Fin k ↪ Fin r, ∑ τ : Equiv.Perm (Fin k),
      Equiv.Perm.sign τ • ∏ a, X a (f a) (f (τ a)) := by
  rw [minorSum_apply]
  refine (Fintype.sum_of_injective (fun f : Fin k ↪ Fin r ↦ (f : Fin k → Fin r))
    DFunLike.coe_injective _ _ (fun f hf ↦ ?_) fun f ↦ rfl).symm
  have hinj : ¬ Injective f := fun h ↦ hf ⟨⟨f, h⟩, rfl⟩
  simp only [Injective, not_forall] at hinj
  obtain ⟨a, b, hab, hne⟩ := hinj
  have h := Matrix.det_zero_of_row_eq (M := Matrix.of fun b a ↦ X a (f a) (f b)) hne
    (funext fun c ↦ by simp [hab])
  rwa [Matrix.det_apply] at h

/-- `minorSum` is symmetric. -/
private theorem minorSum_comp_perm (π : Equiv.Perm (Fin k)) (X : Fin k → Matrices r) :
    minorSum r k (X ∘ π) = minorSum r k X := by
  have h (X : Fin k → Matrices r) : minorSum r k X =
      ∑ f : Fin k → Fin r, (Matrix.of fun b a ↦ X a (f a) (f b)).det := by
    simp only [minorSum_apply, Matrix.det_apply, Matrix.of_apply]
  rw [h, h]
  refine Fintype.sum_equiv (π.arrowCongr (Equiv.refl _)) _ _ fun f ↦ ?_
  conv_rhs => rw [← Matrix.det_submatrix_equiv_self π]
  congr 1
  ext a b
  simp

/-- `minorSum` is invariant under simultaneous conjugation. -/
private theorem minorSum_conj {g h : Matrices r} (hgh : g * h = 1) (X : Fin k → Matrices r) :
    minorSum r k (fun a ↦ h * X a * g) = minorSum r k X := by
  have key (τ : Equiv.Perm (Fin k)) (Y : Fin k → Matrices r) :
      ∑ f : Fin k → Fin r, ∏ a, (h * Y a) (f a) (f (τ a)) =
        ∑ f : Fin k → Fin r, ∏ a, (Y a * h) (f a) (f (τ a)) := by
    simp only [Matrix.mul_apply, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun c _ ↦ ?_
    refine Fintype.sum_equiv (τ.symm.arrowCongr (Equiv.refl _)) _ _ fun f ↦ ?_
    rw [mul_comm]
    congr 1
    simpa using (Equiv.prod_comp τ fun a ↦ h (f a) (c a)).symm
  simp only [minorSum_apply]
  rw [sum_comm, sum_comm (t := univ (α := Equiv.Perm (Fin k)))]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp only [← smul_sum, Matrix.mul_assoc h, key]
  simp only [Matrix.mul_assoc, hgh, Matrix.mul_one]

/-- Adding to the variations `T a` the commutators `[Y, S a]` does not change the first variation of
`minorSum` at `S`. -/
private theorem sum_minorSum_update_add_commutator (S T : Fin k → Matrices r) (Y : Matrices r) :
    ∑ a, minorSum r k (update S a (T a)) =
      ∑ a, minorSum r k (update S a (T a + (Y * S a - S a * Y))) := by
  have h := MultilinearMap.sum_update_commutator_eq_zero_of_conj_invariant
    (minorSum r k).toMultilinearMap (fun C v ↦ minorSum_conj (by simp) v) Y S
  simp only [ContinuousMultilinearMap.map_update_add, sum_add_distrib]
  exact (add_eq_left.2 h).symm

end MinorSum

/-! ### The algebraic transgression identity -/

section Slots

variable {V : Type*} {r q : ℕ}

/-- The matrices `b w₀, F w₁ w₂, …, F w_{2q-1} w_{2q}`. -/
private def oddSlots (b : V → Matrices r) (F : V → V → Matrices r) (w : Fin (2 * q + 1) → V) :
    Fin (q + 1) → Matrices r :=
  Fin.cons (b (w 0)) fun m : Fin q ↦ F (w ⟨2 * m + 1, by omega⟩) (w ⟨2 * m + 2, by omega⟩)

/-- The matrices `F w₀ w₁, …, F w_{2q} w_{2q+1}`. -/
private def evenSlots (F : V → V → Matrices r) (w : Fin (2 * q + 1 + 1) → V) :
    Fin (q + 1) → Matrices r :=
  fun m ↦ F (w ⟨2 * m, by omega⟩) (w ⟨2 * m + 1, by omega⟩)

/-- The `q + 1` slots contribute equally to the signed sum of the first variation of
`minorSum (F, …, F)` in the direction `G`. -/
private theorem signedSum_evenSlots (F G : V → V → Matrices r) (v : Fin (2 * q + 1 + 1) → V) :
    signedSum (fun w ↦ ∑ k, minorSum r (q + 1) (update (evenSlots F w) k (evenSlots G w k))) v =
      (q + 1) • signedSum
        (fun w ↦ minorSum r (q + 1) (update (evenSlots F w) 0 (evenSlots G w 0))) v := by
  rw [signedSum_sum]
  suffices h : ∀ k : Fin (q + 1),
      signedSum (fun w ↦ minorSum r (q + 1) (update (evenSlots F w) k (evenSlots G w k))) v =
        signedSum (fun w ↦ minorSum r (q + 1) (update (evenSlots F w) 0 (evenSlots G w 0))) v by
    rw [sum_congr rfl fun k _ ↦ h k, sum_const, card_univ, Fintype.card_fin]
  intro k
  -- `π` exchanges the blocks `0` and `k`.
  let i₀ : Fin (2 * q + 1 + 1) := ⟨2 * k, by omega⟩
  let i₁ : Fin (2 * q + 1 + 1) := ⟨2 * k + 1, by omega⟩
  let π : Equiv.Perm (Fin (2 * q + 1 + 1)) := Equiv.swap 0 i₀ * Equiv.swap 1 i₁
  have hπ : Equiv.Perm.sign π = 1 := by
    simp only [π, i₀, i₁, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap', Fin.ext_iff, Fin.val_zero,
      Fin.val_one]
    split_ifs <;> first | rfl | omega
  rw [← one_smul ℤˣ (signedSum (fun w ↦ minorSum r (q + 1) (update _ k _)) v), ← hπ,
    ← signedSum_comp_perm]
  congr 1
  funext w
  have hslot (H : V → V → Matrices r) : evenSlots H (w ∘ π) = evenSlots H w ∘ Equiv.swap 0 k := by
    funext m
    have h0 : π ⟨2 * m, by omega⟩ = ⟨2 * (Equiv.swap 0 k m : Fin (q + 1)), by omega⟩ := by
      simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_def, i₀, i₁, Fin.ext_iff]
      split_ifs <;> simp_all <;> omega
    have h1 : π ⟨2 * m + 1, by omega⟩ = ⟨2 * (Equiv.swap 0 k m : Fin (q + 1)) + 1, by omega⟩ := by
      simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_def, i₀, i₁, Fin.ext_iff]
      split_ifs <;> simp_all <;> omega
    simp only [evenSlots, Function.comp_apply, h0, h1]
  rw [← minorSum_comp_perm (Equiv.swap 0 k), hslot, hslot, update_comp_equiv, comp_assoc,
    ← Equiv.coe_trans]
  simp

/-- If the cyclic sums of `G` vanish, then so does the signed sum of `minorSum (b, F, …, F)` with
one of the slots `F` replaced by `G w₀`. -/
private theorem signedSum_update_succ_eq_zero (b : V → Matrices r) (F : V → V → Matrices r)
    (G : V → V → V → Matrices r) (hG : ∀ u v w, G u v w + G v w u + G w u v = 0)
    (b' : V → V → Matrices r) (m : Fin q) (v : Fin (2 * q + 1 + 1) → V) :
    signedSum (fun w ↦ minorSum r (q + 1) (update (oddSlots b F (Fin.tail w)) m.succ
      (oddSlots (b' (w 0)) (G (w 0)) (Fin.tail w) m.succ))) v = 0 := by
  -- `π` is the three-cycle of the positions `0`, `2 m + 2`, `2 m + 3`.
  let i₁ : Fin (2 * q + 1 + 1) := ⟨2 * m + 2, by omega⟩
  let i₂ : Fin (2 * q + 1 + 1) := ⟨2 * m + 3, by omega⟩
  have h01 : (0 : Fin (2 * q + 1 + 1)) ≠ i₁ := by simp [i₁, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have h02 : (0 : Fin (2 * q + 1 + 1)) ≠ i₂ := by simp [i₂, Fin.ext_iff]
  let π : Equiv.Perm (Fin (2 * q + 1 + 1)) := Equiv.swap 0 i₁ * Equiv.swap i₁ i₂
  have hπ0 : π 0 = i₁ := by simp [π, Equiv.swap_apply_of_ne_of_ne h01 h02]
  have hπ1 : π i₁ = i₂ := by simp [π, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have hπ2 : π i₂ = 0 := by simp [π]
  have hπ (i) (h0 : i ≠ 0) (h1 : i ≠ i₁) (h2 : i ≠ i₂) : π i = i := by
    simp [π, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hsucc (b : V → Matrices r) (F : V → V → Matrices r) (w : Fin (2 * q + 1 + 1) → V)
      (j : Fin q) : oddSlots b F (Fin.tail w) j.succ =
        F (w ⟨2 * j + 2, by omega⟩) (w ⟨2 * j + 3, by omega⟩) := rfl
  have hslot (w : Fin (2 * q + 1 + 1) → V) (Y : Matrices r) :
      update (oddSlots b F (Fin.tail (w ∘ π))) m.succ Y =
        update (oddSlots b F (Fin.tail w)) m.succ Y := by
    refine funext fun j ↦ ?_
    rcases eq_or_ne j m.succ with rfl | hj
    · simp only [update_self]
    rw [update_of_ne hj, update_of_ne hj]
    revert hj
    refine Fin.cases (fun _ ↦ ?_) (fun j hj ↦ ?_) j
    · refine congrArg b (congrArg w (hπ 1 ?_ ?_ ?_)) <;> simp [i₁, i₂, Fin.ext_iff]
    · have hj' : (j : ℕ) ≠ m := fun h ↦ hj (by rw [Fin.ext h])
      rw [hsucc, hsucc, Function.comp_apply, Function.comp_apply, hπ, hπ] <;>
        simp [i₁, i₂, Fin.ext_iff] <;> omega
  refine signedSum_eq_zero_of_cyclic π ?_ _ (fun w ↦ ?_) v
  · simp only [π, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12,
      Int.units_mul_self]
  · simp only [← comp_assoc, hslot, hsucc]
    rw [← ContinuousMultilinearMap.map_update_add, ← ContinuousMultilinearMap.map_update_add]
    change minorSum r (q + 1) (update _ _ (G (w 0) (w i₁) (w i₂) +
      G (w (π 0)) (w (π i₁)) (w (π i₂)) + G (w (π (π 0))) (w (π (π i₁))) (w (π (π i₂))))) = 0
    rw [hπ0, hπ1, hπ2, hπ0, hG]
    exact (minorSum r (q + 1)).map_coord_zero m.succ (update_self ..)

/-- **Algebraic transgression identity.** Let `db u v` and `dF u v w` stand for the derivatives of
`b v` and `F v w` in the direction `u`, and suppose that `F`, `dF` satisfy the Bianchi identity `hF`
with respect to `a`. Then `2 (q + 1)` times the signed sum of the derivative of
`minorSum (b, F, …, F)` is the signed sum of the first variation of `minorSum (F, …, F)` in the
direction `db + a ∧ b + b ∧ a`. -/
private theorem signedSum_transgression (a b : V → Matrices r) (F db : V → V → Matrices r)
    (dF : V → V → V → Matrices r)
    (hF : ∀ u v w, dF u v w + (a u * F v w - F v w * a u) +
      (dF v w u + (a v * F w u - F w u * a v)) + (dF w u v + (a w * F u v - F u v * a w)) = 0)
    (v : Fin (2 * q + 1 + 1) → V) :
    (2 * (q + 1)) • signedSum (fun w ↦ ∑ k, minorSum r (q + 1)
      (update (oddSlots b F (Fin.tail w)) k (oddSlots (db (w 0)) (dF (w 0)) (Fin.tail w) k))) v =
    signedSum (fun w ↦ ∑ k, minorSum r (q + 1) (update (evenSlots F w) k
      (evenSlots (fun u v ↦ db u v + (a u * b v - b v * a u) -
        (db v u + (a v * b u - b u * a v))) w k))) v := by
  have h (w : Fin (2 * q + 1 + 1) → V) : ∑ k, minorSum r (q + 1)
      (update (oddSlots b F (Fin.tail w)) k (oddSlots (db (w 0)) (dF (w 0)) (Fin.tail w) k)) =
      minorSum r (q + 1) (update (evenSlots F w) 0
        (db (w 0) (w 1) + (a (w 0) * b (w 1) - b (w 1) * a (w 0)))) +
      ∑ m : Fin q, minorSum r (q + 1) (update (oddSlots b F (Fin.tail w)) m.succ
        (oddSlots (db (w 0)) (fun u v ↦ dF (w 0) u v + (a (w 0) * F u v - F u v * a (w 0)))
          (Fin.tail w) m.succ)) := by
    rw [sum_minorSum_update_add_commutator _ _ (a (w 0)), Fin.sum_univ_succ]
    congr 2
    refine funext fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j
    · simp only [update_self]
      rfl
    · rw [update_of_ne (Fin.succ_ne_zero j), update_of_ne (Fin.succ_ne_zero j)]
      rfl
  simp only [h]
  rw [signedSum_add, signedSum_sum, sum_eq_zero fun m _ ↦ signedSum_update_succ_eq_zero b F
    (fun u v w ↦ dF u v w + (a u * F v w - F v w * a u)) hF db m v, add_zero,
    signedSum_evenSlots, mul_comm, mul_smul,
    two_nsmul_signedSum (Fin.zero_ne_one (n := 2 * q))]
  congr 2
  funext w
  have hw : update (evenSlots F (w ∘ Equiv.swap 0 1)) 0 = update (evenSlots F w) 0 := by
    refine funext fun Y ↦ funext fun j ↦ Fin.cases (by simp only [update_self]) (fun j ↦ ?_) j
    rw [update_of_ne (Fin.succ_ne_zero j), update_of_ne (Fin.succ_ne_zero j)]
    simp only [evenSlots, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
  rw [hw, ← ContinuousMultilinearMap.map_update_sub]
  rfl

end Slots

/-! ### Curvature of matrix-valued one-forms on a normed space -/

section Curvature

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {r : ℕ}

namespace MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry

/-- Multiplication of complex square matrices of size `r` as a continuous real bilinear map. -/
def mulBilin (r : ℕ) : Matrices r →L[ℝ] Matrices r →L[ℝ] Matrices r :=
  (LinearMap.mul ℝ (Matrices r)).toContinuousBilinearMap

private theorem mulBilin_apply (X Y : Matrices r) : mulBilin r X Y = X * Y := rfl

/-- If `f` and `g` have real Fréchet derivatives `f'` and `g'` at `z`, their matrix product
has derivative `u ↦ f z * g' u + f' u * g z` there. -/
theorem hasFDerivAt_mul {f g : E → Matrices r} {f' g' : E →L[ℝ] Matrices r} {z : E}
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) :
    HasFDerivAt (fun y ↦ f y * g y)
      ((mulBilin r).precompR E (f z) g' + (mulBilin r).precompL E f' (g z)) z :=
  (mulBilin r).hasFDerivAt_of_bilinear hf hg

/-- If two complex matrix fields on a real normed space are smooth at `z`, so is their product. -/
theorem contDiffAt_mul {f g : E → Matrices r} {z : E} (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) : ContDiffAt ℝ ∞ (fun y ↦ f y * g y) z :=
  ((mulBilin r).contDiff.contDiffAt.comp z hf).clm_apply hg

end MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry

/-- The curvature `da + a ∧ a` of a matrix-valued one-form `a`. -/
private def curvatureForm (a : E → E →L[ℝ] Matrices r) (z : E) : E →L[ℝ] E →L[ℝ] Matrices r :=
  fderiv ℝ a z + (mulBilin r).bilinearComp (a z) (a z) -
    (fderiv ℝ a z + (mulBilin r).bilinearComp (a z) (a z)).flip

private theorem curvatureForm_apply (a : E → E →L[ℝ] Matrices r) (z u v : E) :
    curvatureForm a z u v =
      fderiv ℝ a z u v + a z u * a z v - (fderiv ℝ a z v u + a z v * a z u) :=
  rfl

private theorem contDiffAt_curvatureForm [FiniteDimensional ℝ E] {a : E → E →L[ℝ] Matrices r}
    {z : E} (ha : ContDiffAt ℝ ∞ a z) : ContDiffAt ℝ ∞ (curvatureForm a) z := by
  have hd (u v : E) : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ a y u v) z :=
    ((ha.fderiv_right (by simp)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have ha' (u : E) : ContDiffAt ℝ ∞ (fun y ↦ a y u) z := ha.clm_apply contDiffAt_const
  refine contDiffWithinAt_clm_apply.2 fun u ↦ contDiffWithinAt_clm_apply.2 fun v ↦ ?_
  exact ((hd u v).add (contDiffAt_mul (ha' u) (ha' v))).sub
    ((hd v u).add (contDiffAt_mul (ha' v) (ha' u)))

/-- The Bianchi identity `dF + a ∧ F - F ∧ a = 0` for the curvature `F` of `a`. -/
private theorem curvatureForm_bianchi [FiniteDimensional ℝ E] {a : E → E →L[ℝ] Matrices r} {z : E}
    (ha : ContDiffAt ℝ ∞ a z) (u v w : E) :
    fderiv ℝ (curvatureForm a) z u v w +
        (a z u * curvatureForm a z v w - curvatureForm a z v w * a z u) +
      (fderiv ℝ (curvatureForm a) z v w u +
        (a z v * curvatureForm a z w u - curvatureForm a z w u * a z v)) +
      (fderiv ℝ (curvatureForm a) z w u v +
        (a z w * curvatureForm a z u v - curvatureForm a z u v * a z w)) = 0 := by
  have hd := ((ha.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have ha0 := (ha.differentiableAt (by simp)).hasFDerivAt
  have key (w u v : E) : fderiv ℝ (curvatureForm a) z w u v =
      fderiv ℝ (fderiv ℝ a) z w u v + (a z u * fderiv ℝ a z w v + fderiv ℝ a z w u * a z v) -
      (fderiv ℝ (fderiv ℝ a) z w v u +
        (a z v * fderiv ℝ a z w u + fderiv ℝ a z w v * a z u)) := by
    have hF := (((contDiffAt_curvatureForm ha).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const u z)).clm_apply (hasFDerivAt_const v z)
    have hd' (u v : E) := (hd.clm_apply (hasFDerivAt_const u z)).clm_apply (hasFDerivAt_const v z)
    have ha' (u : E) := ha0.clm_apply (hasFDerivAt_const u z)
    have h := hF.unique (((hd' u v).add (hasFDerivAt_mul (ha' u) (ha' v))).sub
      ((hd' v u).add (hasFDerivAt_mul (ha' v) (ha' u))))
    simpa [mulBilin_apply] using congrArg (· w) h
  have hs := (ha.isSymmSndFDerivAt (by simp)).eq
  simp only [key, curvatureForm_apply]
  rw [hs v u, hs w u, hs w v]
  noncomm_ring

/-- Change of frame: if `g b = a g + dg` near `z`, then the curvatures of `a` and `b` satisfy
`g F_b = F_a g` at `z`. -/
private theorem mul_curvatureForm_of_gauge {a b : E → E →L[ℝ] Matrices r} {g : E → Matrices r}
    {z : E} (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z) (hg : ContDiffAt ℝ ∞ g z)
    (h : ∀ᶠ y in 𝓝 z, ∀ u, g y * b y u = a y u * g y + fderiv ℝ g y u) (u v : E) :
    g z * curvatureForm b z u v = curvatureForm a z u v * g z := by
  have hdg := ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hg0 := (hg.differentiableAt (by simp)).hasFDerivAt
  have ha0 := (ha.differentiableAt (by simp)).hasFDerivAt
  have hb0 := (hb.differentiableAt (by simp)).hasFDerivAt
  have key (u v : E) : g z * fderiv ℝ b z u v + fderiv ℝ g z u * b z v =
      a z v * fderiv ℝ g z u + fderiv ℝ a z u v * g z + fderiv ℝ (fderiv ℝ g) z u v := by
    have h1 := hasFDerivAt_mul hg0 (hb0.clm_apply (hasFDerivAt_const v z))
    have h2 := (hasFDerivAt_mul (ha0.clm_apply (hasFDerivAt_const v z)) hg0).add
      (hdg.clm_apply (hasFDerivAt_const v z))
    have h3 := h1.unique (h2.congr_of_eventuallyEq (h.mono fun y hy ↦ hy v))
    simpa [mulBilin_apply] using congrArg (· u) h3
  have hs := (hg.isSymmSndFDerivAt (by simp)).eq v u
  have hz := h.self_of_nhds
  simp only [curvatureForm_apply]
  linear_combination (norm := noncomm_ring) key u v - key v u - hs + hz u * b z v +
    a z u * hz v - hz v * b z u - a z v * hz u

/-- The curvature of the pullback of `a` along `ψ` is the pullback of the curvature of `a`. -/
private theorem curvatureForm_pullback {a : E' → E' →L[ℝ] Matrices r}
    {c : E → E →L[ℝ] Matrices r} {ψ : E → E'} {z : E} (ha : ContDiffAt ℝ ∞ a (ψ z))
    (hψ : ContDiffAt ℝ ∞ ψ z) (h : ∀ᶠ y in 𝓝 z, c y = (a (ψ y)).comp (fderiv ℝ ψ y)) (u v : E) :
    curvatureForm c z u v = curvatureForm a (ψ z) (fderiv ℝ ψ z u) (fderiv ℝ ψ z v) := by
  have hdψ := ((hψ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hc := (((ha.differentiableAt (by simp)).hasFDerivAt.comp z
    (hψ.differentiableAt (by simp)).hasFDerivAt).clm_comp hdψ).congr_of_eventuallyEq h
  have key (u v : E) : fderiv ℝ c z u v = fderiv ℝ a (ψ z) (fderiv ℝ ψ z u) (fderiv ℝ ψ z v) +
      a (ψ z) (fderiv ℝ (fderiv ℝ ψ) z u v) := by
    rw [hc.fderiv]
    simp [add_comm]
  rw [curvatureForm_apply, curvatureForm_apply, key, key, h.self_of_nhds,
    (hψ.isSymmSndFDerivAt (by simp)).eq v u]
  simp only [ContinuousLinearMap.comp_apply]
  abel

end Curvature

/-! ### The transgression form -/

section Transgression

variable {E E' G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G] {r q : ℕ}

/-- Each argument enters linearly in exactly one of the odd slots. -/
private theorem exists_oddSlots_update (b : E →L[ℝ] Matrices r) (F : E →L[ℝ] E →L[ℝ] Matrices r)
    (w : Fin (2 * q + 1) → E) (k : Fin (2 * q + 1)) :
    ∃ (s : Fin (q + 1)) (L : E →L[ℝ] Matrices r), ∀ x, oddSlots b (F · ·) (update w k x) =
      update (oddSlots b (F · ·) w) s (L x) := by
  have hne (x : E) {i j : Fin (2 * q + 1)} (h : (i : ℕ) ≠ j) : update w j x i = w i :=
    update_of_ne (fun h' ↦ h (congrArg Fin.val h')) _ _
  have hj {m : ℕ} {hm : m < q} {j : Fin q} (h : j ≠ ⟨m, hm⟩) : (j : ℕ) ≠ m :=
    fun h' ↦ h (Fin.ext h')
  obtain ⟨k, hk⟩ := k
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rcases m with _ | m
    · refine ⟨0, b, fun x ↦ funext fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j⟩
      · rw [update_self]
        exact congrArg b (update_self ..)
      · rw [update_of_ne (Fin.succ_ne_zero j)]
        exact congrArg₂ (F · ·) (hne x (by simp)) (hne x (by simp))
    · have hmq : m < q := by omega
      refine ⟨Fin.succ ⟨m, hmq⟩, F (w ⟨2 * m + 1, by omega⟩), fun x ↦ funext fun j ↦
        Fin.cases ?_ (fun j ↦ ?_) j⟩
      · rw [update_of_ne (Fin.succ_ne_zero _).symm]
        exact congrArg b (hne x (by simp))
      · rcases eq_or_ne j ⟨m, hmq⟩ with rfl | h
        · rw [update_self]
          exact congrArg₂ (F · ·) (hne x (by dsimp only; omega)) (update_self ..)
        · rw [update_of_ne ((Fin.succ_injective _).ne h)]
          have := hj h
          exact congrArg₂ (F · ·) (hne x (by dsimp only; omega)) (hne x (by dsimp only; omega))
  · have hmq : m < q := by omega
    refine ⟨Fin.succ ⟨m, hmq⟩, F.flip (w ⟨2 * m + 2, by omega⟩), fun x ↦ funext fun j ↦
      Fin.cases ?_ (fun j ↦ ?_) j⟩
    · rw [update_of_ne (Fin.succ_ne_zero _).symm]
      exact congrArg b (hne x (by simp))
    · rcases eq_or_ne j ⟨m, hmq⟩ with rfl | h
      · rw [update_self]
        exact congrArg₂ (F · ·) (update_self ..) (hne x (by simp))
      · rw [update_of_ne ((Fin.succ_injective _).ne h)]
        have := hj h
        exact congrArg₂ (F · ·) (hne x (by dsimp only; omega)) (hne x (by dsimp only; omega))

/-- `minorSum (b w₀, F w₁ w₂, …)` as a continuous multilinear map in `w`. -/
private def oddMinorSum (q : ℕ) (b : E →L[ℝ] Matrices r) (F : E →L[ℝ] E →L[ℝ] Matrices r) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (2 * q + 1) ↦ E) ℂ where
  toMultilinearMap := .mk' (fun w ↦ minorSum r (q + 1) (oddSlots b (F · ·) w))
    (fun w k x y ↦ by
      obtain ⟨s, L, h⟩ := exists_oddSlots_update b F w k
      rw [h, h, h, map_add, ContinuousMultilinearMap.map_update_add])
    (fun w k c x ↦ by
      obtain ⟨s, L, h⟩ := exists_oddSlots_update b F w k
      rw [h, h, map_smul]
      exact ((minorSum r (q + 1)).restrictScalars ℝ).map_update_smul _ _ _ _)
  cont := by
    refine (minorSum r (q + 1)).cont.comp (continuous_pi fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j)
    · exact b.continuous.comp (continuous_apply _)
    · exact (F.continuous.comp (continuous_apply _)).clm_apply (continuous_apply _)

/-- The real alternating form `l (∑_σ sign σ minorSum (b w_σ₀, F w_σ₁ w_σ₂, …))`, for a
real-linear functional `l` on `ℂ`. -/
private def transgressionForm (l : ℂ →L[ℝ] ℝ) (q : ℕ) (b : E →L[ℝ] Matrices r)
    (F : E →L[ℝ] E →L[ℝ] Matrices r) : E [⋀^Fin (2 * q + 1)]→L[ℝ] ℝ :=
  l.compContinuousAlternatingMap (oddMinorSum q b F).alternatization

private theorem transgressionForm_apply (l : ℂ →L[ℝ] ℝ) (b : E →L[ℝ] Matrices r)
    (F : E →L[ℝ] E →L[ℝ] Matrices r) (v : Fin (2 * q + 1) → E) : transgressionForm l q b F v =
      l (signedSum (fun w ↦ minorSum r (q + 1) (oddSlots b (F · ·) w)) v) := by
  simp only [transgressionForm, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, ContinuousMultilinearMap.alternatization_apply_apply]
  rfl

/-- A family of alternating maps on a finite-dimensional space is smooth at a point if all its
values are. -/
private theorem contDiffAt_alternatingMap_of_apply [FiniteDimensional ℝ E] {p : ℕ}
    {f : E' → E [⋀^Fin p]→L[ℝ] G} {z : E'} (h : ∀ v, ContDiffAt ℝ ∞ (fun y ↦ f y v) z) :
    ContDiffAt ℝ ∞ f z := by
  induction p with
  | zero =>
    convert (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E G (Fin 0)).contDiff.contDiffAt.comp z
      (h 0) using 1
    ext y v
    exact congrArg (f y) (Subsingleton.elim _ _)
  | succ p ih =>
    have h1 : ContDiffAt ℝ ∞ (fun y ↦ (f y).curryLeft) z :=
      contDiffWithinAt_clm_apply.2 fun x ↦ ih fun v ↦ h (Matrix.vecCons x v)
    convert ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E G).contDiff.contDiffAt.comp z
      h1).const_smul ((p + 1 : ℝ)⁻¹) using 1
    ext1 y
    simp only [Function.comp_def, ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add_one,
      inv_mul_cancel₀ (by positivity : (p : ℝ) + 1 ≠ 0), one_smul]

private theorem contDiffAt_transgressionForm [FiniteDimensional ℝ E] (l : ℂ →L[ℝ] ℝ)
    {b : E → E →L[ℝ] Matrices r} {F : E → E →L[ℝ] E →L[ℝ] Matrices r} {z : E}
    (hb : ContDiffAt ℝ ∞ b z) (hF : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (fun y ↦ transgressionForm l q (b y) (F y)) z := by
  refine contDiffAt_alternatingMap_of_apply fun v ↦ ?_
  simp only [transgressionForm_apply]
  refine l.contDiff.contDiffAt.comp z (ContDiffAt.sum fun σ _ ↦ ContDiffAt.const_smul _ ?_)
  refine ((minorSum r (q + 1)).restrictScalars ℝ).contDiff.contDiffAt.comp z
    (contDiffAt_pi.2 fun k ↦ Fin.cases ?_ (fun j ↦ ?_) k)
  · exact hb.clm_apply contDiffAt_const
  · exact (hF.clm_apply contDiffAt_const).clm_apply contDiffAt_const

/-- The derivative of a signed sum of values of `minorSum` at differentiable matrices. -/
private theorem hasFDerivAt_signedSum_minorSum {V : Type*} {m k : ℕ}
    {S : E → (Fin m → V) → Fin k → Matrices r} {S' : (Fin m → V) → Fin k → E →L[ℝ] Matrices r}
    {z : E} (h : ∀ w j, HasFDerivAt (fun y ↦ S y w j) (S' w j) z) (v : Fin m → V) :
    ∃ L : E →L[ℝ] ℂ, HasFDerivAt (fun y ↦ signedSum (fun w ↦ minorSum r k (S y w)) v) L z ∧
      ∀ u, L u =
        signedSum (fun w ↦ ∑ j, minorSum r k (update (S z w) j (S' w j u))) v := by
  refine ⟨_, HasFDerivAt.fun_sum fun σ _ ↦ (HasFDerivAt.multilinear_comp
    ((minorSum r k).restrictScalars ℝ) (h (v ∘ σ))).const_smul (Equiv.Perm.sign σ), fun u ↦ ?_⟩
  simp only [signedSum, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- **Transgression formula.** Let `F` be the curvature of `a`. Then `2 (q + 1)` times the exterior
derivative of the transgression form of `b` and `F` is the value of `l` at the signed sum of the
first variation of `minorSum (F, …, F)` in the direction `db + a ∧ b + b ∧ a`. -/
private theorem extDeriv_transgressionForm [FiniteDimensional ℝ E] (l : ℂ →L[ℝ] ℝ)
    {a b : E → E →L[ℝ] Matrices r} {z : E} (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z)
    (v : Fin (2 * q + 1 + 1) → E) :
    (2 * (q + 1)) • extDeriv (fun y ↦ transgressionForm l q (b y) (curvatureForm a y)) z v =
      l (signedSum (fun w ↦ ∑ k, minorSum r (q + 1)
        (update (evenSlots (curvatureForm a z · ·) w) k
          (evenSlots (fun u v ↦ fderiv ℝ b z u v + (a z u * b z v - b z v * a z u) -
            (fderiv ℝ b z v u + (a z v * b z u - b z u * a z v))) w k))) v) := by
  have hF := contDiffAt_curvatureForm ha
  have hdF := (hF.differentiableAt (by simp)).hasFDerivAt
  have hdb := (hb.differentiableAt (by simp)).hasFDerivAt
  have hslot (w : Fin (2 * q + 1) → E) (k : Fin (q + 1)) : ∃ L : E →L[ℝ] Matrices r,
      HasFDerivAt (fun y ↦ oddSlots (b y) (curvatureForm a y · ·) w k) L z ∧
      ∀ u, L u = oddSlots (fderiv ℝ b z u) (fderiv ℝ (curvatureForm a) z u · ·) w k := by
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · exact ⟨_, hdb.clm_apply (hasFDerivAt_const _ z), fun u ↦ by simp [oddSlots]⟩
    · exact ⟨_, (hdF.clm_apply (hasFDerivAt_const _ z)).clm_apply (hasFDerivAt_const _ z),
        fun u ↦ by simp [oddSlots]⟩
  choose L hL hL' using hslot
  have key (v' : Fin (2 * q + 1) → E) (u : E) :
      fderiv ℝ (fun y ↦ transgressionForm l q (b y) (curvatureForm a y) v') z u =
        l (signedSum (fun w ↦ ∑ k, minorSum r (q + 1)
          (update (oddSlots (b z) (curvatureForm a z · ·) w) k
            (oddSlots (fderiv ℝ b z u) (fderiv ℝ (curvatureForm a) z u · ·) w k))) v') := by
    obtain ⟨L', hd, hL''⟩ := hasFDerivAt_signedSum_minorSum hL v'
    simp only [transgressionForm_apply]
    refine (congrArg (· u) (l.hasFDerivAt.comp z hd).fderiv).trans ?_
    simp only [ContinuousLinearMap.comp_apply, hL'', hL']
  rw [extDeriv_apply ((contDiffAt_transgressionForm l hb hF).differentiableAt (by simp))]
  simp only [key, ← map_zsmul, ← map_sum]
  rw [sum_neg_one_pow_smul_signedSum (fun u w ↦ ∑ k, minorSum r (q + 1)
      (update (oddSlots (b z) (curvatureForm a z · ·) w) k
        (oddSlots (fderiv ℝ b z u) (fderiv ℝ (curvatureForm a) z u · ·) w k))), ← map_nsmul]
  exact congrArg l (signedSum_transgression (a z) (b z) (curvatureForm a z · ·)
    (fderiv ℝ b z · ·) (fderiv ℝ (curvatureForm a) z · · ·) (curvatureForm_bianchi ha) v)

end Transgression

/-! ### The affine path of one-forms -/

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r q : ℕ}

/-- For real polynomials of degree at most `N + 1`, the difference of the values at `1` and `0` is
a fixed linear combination of the derivatives at `0, 1, …, N`. -/
private theorem exists_quadrature (N : ℕ) : ∃ c : Fin (N + 1) → ℝ, ∀ p : ℝ[X],
    p.natDegree ≤ N + 1 → p.eval 1 - p.eval 0 = ∑ i, c i * p.derivative.eval ((i : ℕ) : ℝ) := by
  let x : Fin (N + 1) → ℝ := fun i ↦ ((i : ℕ) : ℝ)
  have hx : Set.InjOn x (univ : Finset (Fin (N + 1))) := fun i _ j _ h ↦
    Fin.ext (Nat.cast_injective h)
  refine ⟨fun i ↦ ∫ t in (0 : ℝ)..1, (Lagrange.basis univ x i).eval t, fun p hp ↦ ?_⟩
  have hdeg : p.derivative.degree < #(univ : Finset (Fin (N + 1))) := by
    rw [card_univ, Fintype.card_fin, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ p.hasDerivAt t)
    (p.derivative.continuous.intervalIntegrable _ _)]
  conv_lhs => rw [Lagrange.eq_interpolate hx hdeg]
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    ((Lagrange.basis univ x i).continuous.const_mul _).intervalIntegrable _ _]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, mul_comm]

/-- The curvature of `a + t b` is quadratic in `t`. -/
private theorem curvatureForm_add_smul {a b : E → E →L[ℝ] Matrices r} {z : E}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (t : ℝ) (u v : E) :
    curvatureForm (fun y ↦ a y + t • b y) z u v = curvatureForm a z u v +
      t • (fderiv ℝ b z u v + (a z u * b z v + b z u * a z v) -
        (fderiv ℝ b z v u + (a z v * b z u + b z v * a z u))) +
      t ^ 2 • (b z u * b z v - b z v * b z u) := by
  have h : fderiv ℝ (fun y ↦ a y + t • b y) z = fderiv ℝ a z + t • fderiv ℝ b z :=
    (ha.hasFDerivAt.add (hb.hasFDerivAt.const_smul t)).fderiv
  simp only [curvatureForm_apply, h, add_apply, smul_apply, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm]
  module

private theorem hasDerivAt_curvatureForm_add_smul {a b : E → E →L[ℝ] Matrices r} {z : E}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (t : ℝ) (u v : E) :
    HasDerivAt (fun t : ℝ ↦ curvatureForm (fun y ↦ a y + t • b y) z u v)
      (fderiv ℝ b z u v + ((a z u + t • b z u) * b z v - b z v * (a z u + t • b z u)) -
        (fderiv ℝ b z v u + ((a z v + t • b z v) * b z u - b z u * (a z v + t • b z v)))) t := by
  simp only [curvatureForm_add_smul ha hb]
  refine ((((hasDerivAt_id t).smul_const _).const_add _).add
    ((hasDerivAt_pow 2 t).smul_const _)).congr_deriv ?_
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, Nat.cast_ofNat, pow_one,
    Nat.add_one_sub_one]
  module

/-- For the curvature `F_t` of `a + t b`, the value of `l` at the signed sum of
`minorSum (F_t, …, F_t)` is a real polynomial in `t` of degree at most `2 (q + 1)`. -/
private theorem exists_polynomial (l : ℂ →L[ℝ] ℝ) {a b : E → E →L[ℝ] Matrices r} {z : E}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (v : Fin (2 * q + 1 + 1) → E) :
    ∃ p : ℝ[X], p.natDegree ≤ 2 * q + 1 + 1 ∧ ∀ t : ℝ, p.eval t = l (signedSum (fun w ↦
      minorSum r (q + 1) (evenSlots (curvatureForm (fun y ↦ a y + t • b y) z · ·) w)) v) := by
  let A : Fin 3 → E → E → Matrices r := ![(curvatureForm a z · ·),
    fun u v ↦ fderiv ℝ b z u v + (a z u * b z v + b z u * a z v) -
      (fderiv ℝ b z v u + (a z v * b z u + b z v * a z u)),
    fun u v ↦ b z u * b z v - b z v * b z u]
  have hA (t : ℝ) (u v : E) : curvatureForm (fun y ↦ a y + t • b y) z u v =
      ∑ i : Fin 3, t ^ (i : ℕ) • A i u v := by
    rw [curvatureForm_add_smul ha hb, Fin.sum_univ_three]
    simp [A]
  refine ⟨∑ σ : Equiv.Perm (Fin (2 * q + 1 + 1)), ∑ s : Fin (q + 1) → Fin 3,
    Polynomial.C (l (Equiv.Perm.sign σ • minorSum r (q + 1) fun m ↦
      evenSlots (A (s m)) (v ∘ σ) m)) * Polynomial.X ^ ∑ m, (s m : ℕ), ?_, fun t ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ 2 fun m _ ↦ by omega).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  · simp only [signedSum, map_sum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    refine sum_congr rfl fun σ _ ↦ ?_
    have h : evenSlots (curvatureForm (fun y ↦ a y + t • b y) z · ·) (v ∘ σ) =
        fun m ↦ ∑ i : Fin 3, t ^ (i : ℕ) • evenSlots (A i) (v ∘ σ) m := funext fun m ↦ hA t _ _
    have h' := ((minorSum r (q + 1)).restrictScalars ℝ).map_sum
      (g := fun m (i : Fin 3) ↦ t ^ (i : ℕ) • evenSlots (A i) (v ∘ σ) m)
    simp only [ContinuousMultilinearMap.map_smul_univ, prod_pow_eq_pow_sum] at h'
    rw [h]
    refine Eq.trans ?_ (congrArg (fun c ↦ l (Equiv.Perm.sign σ • c)) h').symm
    rw [smul_sum, map_sum]
    exact sum_congr rfl fun s _ ↦
      (mul_comm _ _).trans ((map_smul l _ _).symm.trans (congrArg l (smul_comm _ _ _)))

/-- **Integrated transgression formula.** Let `F_t` be the curvature of `a + t b` and let `c` be the
weights of `exists_quadrature`. Then the sum over `i` of `2 (q + 1) c i` times the exterior
derivative of the transgression form of `b` and `F_i` is the difference between `t = 1` and `t = 0`
of the values of `l` at the signed sums of `minorSum (F_t, …, F_t)`. -/
private theorem sum_extDeriv_transgressionForm [FiniteDimensional ℝ E]
    {c : Fin (2 * q + 1 + 1) → ℝ} (hc : ∀ p : ℝ[X], p.natDegree ≤ 2 * q + 1 + 1 →
      p.eval 1 - p.eval 0 = ∑ i, c i * p.derivative.eval ((i : ℕ) : ℝ))
    (l : ℂ →L[ℝ] ℝ) {a b : E → E →L[ℝ] Matrices r} {z : E} (ha : ContDiffAt ℝ ∞ a z)
    (hb : ContDiffAt ℝ ∞ b z) (v : Fin (2 * q + 1 + 1) → E) :
    ∑ i, c i * ((2 * (q + 1)) • extDeriv (fun y ↦ transgressionForm l q (b y)
      (curvatureForm (fun x ↦ a x + ((i : ℕ) : ℝ) • b x) y)) z v) =
    l (signedSum (fun w ↦ minorSum r (q + 1)
        (evenSlots (curvatureForm (fun y ↦ a y + (1 : ℝ) • b y) z · ·) w)) v) -
      l (signedSum (fun w ↦ minorSum r (q + 1)
        (evenSlots (curvatureForm (fun y ↦ a y + (0 : ℝ) • b y) z · ·) w)) v) := by
  have ha' := ha.differentiableAt (by simp)
  have hb' := hb.differentiableAt (by simp)
  obtain ⟨p, hp, hp'⟩ := exists_polynomial l ha' hb' v
  rw [← hp', ← hp', hc p hp]
  refine sum_congr rfl fun i _ ↦ congrArg _ ?_
  generalize ((i : ℕ) : ℝ) = t
  rw [extDeriv_transgressionForm l (ha.add (hb.const_smul t)) hb]
  refine (HasDerivAt.unique (p.hasDerivAt t) ?_).symm
  simp only [hp']
  obtain ⟨L, hL, hL'⟩ := hasFDerivAt_signedSum_minorSum
    (S := fun s w ↦ evenSlots (curvatureForm (fun y ↦ a y + s • b y) z · ·) w)
    (fun w k ↦ (hasDerivAt_curvatureForm_add_smul ha' hb' t (w ⟨2 * k, by omega⟩)
      (w ⟨2 * k + 1, by omega⟩)).hasFDerivAt) v
  refine (l.hasFDerivAt.comp_hasDerivAt t hL.hasDerivAt).congr_deriv ?_
  rw [hL']
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rfl

end Path

/-! ### Connections in charts and frames -/

section Manifold

open Set Filter TopologicalSpace

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

local notation "χ" => extChartAt 𝓘(ℝ, Coordinates n)
local notation "𝒟" => chartDomain ℝ (Coordinates n) M

private theorem isOpen_chartDomain (U : Opens M) (a : M) : IsOpen (𝒟 U a) :=
  (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a) U.isOpen

private theorem mem_chartDomain_self {U : Opens M} {x : M} (hx : x ∈ U) : χ x x ∈ 𝒟 U x :=
  ⟨mem_extChartAt_target x, by simpa using hx⟩

/-- The derivative of the inverse of the chart at `a`. -/
private def chartSymmDeriv (a : M) (z : Coordinates n) : Coordinates n →L[ℝ] Coordinates n :=
  mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) (χ a).symm z

/-- The change of coordinates from the chart at `a` to the chart at `b`. -/
private def chartTransition (a b : M) : Coordinates n → Coordinates n := χ b ∘ (χ a).symm

private theorem eventually_mem_source {a b : M} {z : Coordinates n} (hz : z ∈ (χ a).target)
    (hb : (χ a).symm z ∈ (χ b).source) :
    ∀ᶠ w in 𝓝 z, w ∈ (χ a).target ∧ (χ a).symm w ∈ (χ b).source :=
  .and ((isOpen_extChartAt_target a).mem_nhds hz) <|
    (continuousAt_extChartAt_symm'' hz).preimage_mem_nhds ((isOpen_extChartAt_source b).mem_nhds hb)

variable {r q : ℕ} (B : SmoothComplexBundle n M r)

private theorem chartConnectionMatrix_of_mem (P : Fin B.count → M → Coordinates n →L[ℝ] Matrices r)
    {i : Fin B.count} {a : M} {z : Coordinates n} (hz : z ∈ 𝒟 (frameOpen B i) a) :
    chartConnectionMatrix B P i a z = (P i ((χ a).symm z)).comp (chartSymmDeriv a z) :=
  dite_eq_left hz

private theorem contDiffAt_chartConnectionMatrix (A : SmoothConnection B) {i : Fin B.count}
    {a : M} {z : Coordinates n} (hz : z ∈ 𝒟 (frameOpen B i) a) :
    ContDiffAt ℝ ∞ (chartConnectionMatrix B A.matrix i a) z :=
  (A.smooth i a).contDiffAt ((isOpen_chartDomain _ _).mem_nhds hz)

namespace MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry

/-- At a point in both frames of a smooth complex bundle, the transition matrix times its
inverse is the identity in either order. -/
theorem inv_transitionMatrix {i j : Fin B.count} {x : M} (hi : x ∈ B.core.baseSet i)
    (hj : x ∈ B.core.baseSet j) :
    transitionMatrix B i j x * (transitionMatrix B i j x)⁻¹ = 1 ∧
      (transitionMatrix B i j x)⁻¹ * transitionMatrix B i j x = 1 := by
  have h : transitionMatrix B i j x * transitionMatrix B j i x = 1 := by
    rw [transitionMatrix, transitionMatrix, ← LinearMap.toMatrix_comp,
      ← LinearMap.toMatrix_id (Pi.basisFun ℂ (Fin r))]
    refine congrArg _ (LinearMap.ext fun v ↦ ?_)
    exact (B.core.coordChange_comp i j i x ⟨⟨hi, hj⟩, hi⟩ v).trans
      (B.core.coordChange_self i x hi v)
  have hu := Matrix.isUnit_det_of_right_inverse h
  exact ⟨Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

/-- The transition matrix of a smooth complex bundle is smooth over `ℝ` at every point
in the overlap of the two frames. -/
theorem contMDiffAt_transitionMatrix {i j : Fin B.count} {x : M}
    (hi : x ∈ B.core.baseSet i) (hj : x ∈ B.core.baseSet j) :
    ContMDiffAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Matrices r) ∞ (transitionMatrix B i j) x := by
  let L : (FiberCoordinates r →L[ℂ] FiberCoordinates r) →L[ℝ] Matrices r :=
    LinearMap.toContinuousLinearMap (((LinearMap.toMatrix (Pi.basisFun ℂ (Fin r))
      (Pi.basisFun ℂ (Fin r))).toLinearMap.restrictScalars ℝ).comp
        ((ContinuousLinearMap.coeLM ℂ).restrictScalars ℝ))
  exact L.contMDiff.contMDiffAt.comp x ((B.smooth j i).contMDiffAt
    (((B.core.isOpen_baseSet j).inter (B.core.isOpen_baseSet i)).mem_nhds ⟨hj, hi⟩))

end MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry

/-- The difference `D - C` of two connections, a matrix-valued one-form in each frame. -/
private def connectionDifference (C D : SmoothConnection B) (i : Fin B.count) (x : M) :
    Coordinates n →L[ℝ] Matrices r := D.matrix i x - C.matrix i x

private theorem connectionDifference_frame (C D : SmoothConnection B) {i j : Fin B.count} {x : M}
    (hi : x ∈ B.core.baseSet i) (hj : x ∈ B.core.baseSet j) (u : Coordinates n) :
    connectionDifference B C D j x u = (transitionMatrix B i j x)⁻¹ *
      connectionDifference B C D i x u * transitionMatrix B i j x := by
  simp only [connectionDifference, sub_apply]
  rw [C.transition i j x ⟨hi, hj⟩, D.transition i j x ⟨hi, hj⟩, add_sub_add_right_eq_sub,
    Matrix.mul_sub, Matrix.sub_mul]

private theorem contDiffAt_connectionDifference (C D : SmoothConnection B) {i : Fin B.count}
    {a : M} {z : Coordinates n} (hz : z ∈ 𝒟 (frameOpen B i) a) :
    ContDiffAt ℝ ∞ (chartConnectionMatrix B (connectionDifference B C D) i a) z := by
  refine ((contDiffAt_chartConnectionMatrix B D hz).sub
    (contDiffAt_chartConnectionMatrix B C hz)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_chartDomain _ _).mem_nhds hz] with w hw
  simp only [chartConnectionMatrix_of_mem B _ hw]
  rfl

private theorem chartConnectionMatrix_add_smul (C D : SmoothConnection B) (t : ℝ)
    (i : Fin B.count) (a : M) :
    chartConnectionMatrix B (fun i x ↦ C.matrix i x + t • connectionDifference B C D i x) i a =
      fun z ↦ chartConnectionMatrix B C.matrix i a z +
        t • chartConnectionMatrix B (connectionDifference B C D) i a z := by
  funext z
  by_cases hz : z ∈ 𝒟 (frameOpen B i) a
  · simp only [chartConnectionMatrix_of_mem B _ hz]
    rfl
  · simp only [chartConnectionMatrix, dite_eq_right hz, zero_add]
    exact (smul_zero (A := Coordinates n →L[ℝ] Matrices r) t).symm

/-- The connection `C + t (D - C)`. -/
private def affineConnection (C D : SmoothConnection B) (t : ℝ) : SmoothConnection B where
  matrix i x := C.matrix i x + t • connectionDifference B C D i x
  smooth i a z hz := by
    rw [chartConnectionMatrix_add_smul]
    exact ((contDiffAt_chartConnectionMatrix B C hz).add
      ((contDiffAt_connectionDifference B C D hz).const_smul t)).contDiffWithinAt
  transition i j x hx u := by
    simp only [add_apply, smul_apply]
    rw [connectionDifference_frame B C D hx.1 hx.2, C.transition i j x hx, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel

private theorem affineConnection_zero (C D : SmoothConnection B) :
    (affineConnection B C D 0).matrix = C.matrix := by
  funext i x
  exact add_eq_left.2 (zero_smul ℝ (connectionDifference B C D i x))

private theorem affineConnection_one (C D : SmoothConnection B) :
    (affineConnection B C D 1).matrix = D.matrix := by
  funext i x
  exact (congrArg _ (one_smul ℝ (connectionDifference B C D i x))).trans (add_sub_cancel _ _)

/-! ### Curvature of a connection in charts and frames -/

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

private theorem chartSymmDeriv_self (x : M) :
    chartSymmDeriv x (χ x x) = .id ℝ (Coordinates n) := by
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, Coordinates n)) (x := x)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact h

private theorem contMDiffAt_chart_symm {a : M} {z : Coordinates n} (hz : z ∈ (χ a).target) :
    ContMDiffAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) ∞ (χ a).symm z :=
  (contMDiffOn_extChartAt_symm a).contMDiffAt (extChartAt_target_mem_nhds' hz)

private theorem contDiffAt_chartTransition {a b : M} {z : Coordinates n} (hz : z ∈ (χ a).target)
    (hb : (χ a).symm z ∈ (χ b).source) : ContDiffAt ℝ ∞ (chartTransition a b) z :=
  ((contMDiffAt_extChartAt' (by simpa using hb)).comp z (contMDiffAt_chart_symm hz)).contDiffAt

private theorem chartSymmDeriv_eq_comp {a b : M} {z : Coordinates n} (hz : z ∈ (χ a).target)
    (hb : (χ a).symm z ∈ (χ b).source) : chartSymmDeriv a z =
      (chartSymmDeriv b (chartTransition a b z)).comp (fderiv ℝ (chartTransition a b) z) := by
  have h := mfderiv_comp z
    ((contMDiffAt_chart_symm ((χ b).map_source hb)).mdifferentiableAt (by simp))
    ((contDiffAt_chartTransition hz hb).contMDiffAt.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  refine Eq.trans (EventuallyEq.mfderiv_eq ?_) h
  filter_upwards [eventually_mem_source hz hb] with w hw
  exact ((χ b).left_inv hw.2).symm

private theorem fderiv_chartTransition_self {a : M} {z : Coordinates n} (hz : z ∈ (χ a).target) :
    fderiv ℝ (chartTransition a ((χ a).symm z)) z = chartSymmDeriv a z := by
  rw [chartSymmDeriv_eq_comp hz (mem_extChartAt_source _), chartTransition, Function.comp_apply,
    chartSymmDeriv_self]
  exact (ContinuousLinearMap.id_comp _).symm

private theorem chartConnectionMatrix_self (P : Fin B.count → M → Coordinates n →L[ℝ] Matrices r)
    {i : Fin B.count} {x : M} (hx : x ∈ B.core.baseSet i) :
    chartConnectionMatrix B P i x (χ x x) = P i x := by
  rw [chartConnectionMatrix_of_mem B P (mem_chartDomain_self hx), chartSymmDeriv_self,
    extChartAt_to_inv]
  exact ContinuousLinearMap.comp_id _

/-- `curvatureValue` at `x` is the curvature of the connection matrix in the chart at `x`. -/
private theorem curvatureValue_eq (A : SmoothConnection B) {i : Fin B.count} {x : M}
    (hx : x ∈ B.core.baseSet i) (u v : Coordinates n) : curvatureValue B A.value i x u v =
      curvatureForm (chartConnectionMatrix B A.matrix i x) (χ x x) u v := by
  have hz := mem_chartDomain_self (n := n) (U := frameOpen B i) hx
  have hd (u v : Coordinates n) :
      fderivWithin ℝ (fun y ↦ chartOneFormValue B A.value i x y v) (𝒟 (frameOpen B i) x) (χ x x) u =
        fderiv ℝ (chartConnectionMatrix B A.matrix i x) (χ x x) u v := by
    have h : (fun y ↦ chartOneFormValue B A.value i x y v) =
        fun y ↦ chartConnectionMatrix B A.matrix i x y v := funext fun y ↦ by
      by_cases hy : y ∈ 𝒟 (frameOpen B i) x
      · rw [chartConnectionMatrix_of_mem B _ hy]
        exact dite_eq_left hy
      · simp [chartOneFormValue, chartConnectionMatrix, hy]
    rw [h, fderivWithin_of_isOpen (isOpen_chartDomain _ _) hz,
      (((contDiffAt_chartConnectionMatrix B A hz).differentiableAt (by simp)).hasFDerivAt.clm_apply
        (hasFDerivAt_const v _)).fderiv]
    simp
  have hdx : mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) (χ x) x =
      .id ℝ (Coordinates n) := mfderiv_extChartAt_self
  have hext : exteriorOneForm B A.value i x u v =
      fderiv ℝ (chartConnectionMatrix B A.matrix i x) (χ x x) u v -
        fderiv ℝ (chartConnectionMatrix B A.matrix i x) (χ x x) v u := by
    rw [exteriorOneForm, hdx]
    exact congrArg₂ (· - ·) (hd u v) (hd v u)
  rw [curvatureForm_apply, chartConnectionMatrix_self B A.matrix hx, curvatureValue, hext]
  simp only [SmoothConnection.value]
  abel

/-- The curvature of the connection matrix in the chart at `a` is the pullback, at each point, of
the curvature of the connection matrix in the chart at that point. -/
private theorem curvatureForm_chart (A : SmoothConnection B) {i : Fin B.count} {a : M}
    {z : Coordinates n} (hz : z ∈ 𝒟 (frameOpen B i) a) (u v : Coordinates n) :
    curvatureForm (chartConnectionMatrix B A.matrix i a) z u v =
      curvatureForm (chartConnectionMatrix B A.matrix i ((χ a).symm z))
        (χ ((χ a).symm z) ((χ a).symm z)) (chartSymmDeriv a z u) (chartSymmDeriv a z v) := by
  have hb : (χ a).symm z ∈ (χ ((χ a).symm z)).source := mem_extChartAt_source _
  rw [← fderiv_chartTransition_self hz.1]
  refine curvatureForm_pullback (ψ := chartTransition a ((χ a).symm z))
    (contDiffAt_chartConnectionMatrix B A (mem_chartDomain_self (U := frameOpen B i) hz.2))
    (contDiffAt_chartTransition hz.1 hb) ?_ u v
  filter_upwards [eventually_mem_source hz.1 hb, (isOpen_chartDomain _ _).mem_nhds hz] with w hw hwi
  have hinv : (χ ((χ a).symm z)).symm (chartTransition a ((χ a).symm z) w) = (χ a).symm w :=
    (χ ((χ a).symm z)).left_inv hw.2
  have hwy : chartTransition a ((χ a).symm z) w ∈ 𝒟 (frameOpen B i) ((χ a).symm z) :=
    ⟨(χ ((χ a).symm z)).map_source hw.2, by simpa only [Set.mem_preimage, hinv] using hwi.2⟩
  rw [chartConnectionMatrix_of_mem B _ hwi, chartConnectionMatrix_of_mem B _ hwy, hinv,
    chartSymmDeriv_eq_comp hw.1 hw.2]
  rfl

/-- The curvatures in two frames are conjugate under the transition matrix. -/
private theorem curvatureForm_frame (A : SmoothConnection B) {i j : Fin B.count} {x : M}
    (hi : x ∈ B.core.baseSet i) (hj : x ∈ B.core.baseSet j) (u v : Coordinates n) :
    curvatureForm (chartConnectionMatrix B A.matrix j x) (χ x x) u v =
      (transitionMatrix B i j x)⁻¹ *
        curvatureForm (chartConnectionMatrix B A.matrix i x) (χ x x) u v *
          transitionMatrix B i j x := by
  have hzi := mem_chartDomain_self (n := n) (U := frameOpen B i) hi
  have hzj := mem_chartDomain_self (n := n) (U := frameOpen B j) hj
  have h := mul_curvatureForm_of_gauge (g := transitionMatrix B i j ∘ (χ x).symm)
    (contDiffAt_chartConnectionMatrix B A hzi) (contDiffAt_chartConnectionMatrix B A hzj)
    ((contMDiffAt_transitionMatrix B hzi.2 hzj.2).comp _ (contMDiffAt_chart_symm hzi.1)).contDiffAt
    (by
      filter_upwards [(isOpen_chartDomain _ _).mem_nhds hzi, (isOpen_chartDomain _ _).mem_nhds hzj]
        with w hwi hwj u
      have hdg : mfderivWithin 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Matrices r) (transitionMatrix B i j)
          (B.core.baseSet i ∩ B.core.baseSet j) ((χ x).symm w) (chartSymmDeriv x w u) =
          fderiv ℝ (transitionMatrix B i j ∘ (χ x).symm) w u := by
        have h := mfderiv_comp w
          ((contMDiffAt_transitionMatrix B hwi.2 hwj.2).mdifferentiableAt (by simp))
          ((contMDiffAt_chart_symm hwi.1).mdifferentiableAt (by simp))
        rw [mfderiv_eq_fderiv] at h
        rw [mfderivWithin_of_mem_nhds (((B.core.isOpen_baseSet i).inter
          (B.core.isOpen_baseSet j)).mem_nhds ⟨hwi.2, hwj.2⟩)]
        exact (congrArg (· u) h).symm
      rw [chartConnectionMatrix_of_mem B _ hwi, chartConnectionMatrix_of_mem B _ hwj]
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
      rw [A.transition i j _ ⟨hwi.2, hwj.2⟩, hdg, Matrix.mul_add, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, (inv_transitionMatrix B hwi.2 hwj.2).1,
        Matrix.one_mul, Matrix.one_mul]) u v
  rw [Function.comp_apply, extChartAt_to_inv] at h
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, (inv_transitionMatrix B hi hj).2, Matrix.one_mul]

/-! ### The global transgression form -/

/-- The transgression form of `D - C` and the curvature of `A` does not depend on the frame. -/
private theorem transgressionForm_frame (l : ℂ →L[ℝ] ℝ) (A C D : SmoothConnection B)
    {i j : Fin B.count} {x : M} (hi : x ∈ B.core.baseSet i) (hj : x ∈ B.core.baseSet j) :
    transgressionForm l q (connectionDifference B C D j x)
        (curvatureForm (chartConnectionMatrix B A.matrix j x) (χ x x)) =
      transgressionForm l q (connectionDifference B C D i x)
        (curvatureForm (chartConnectionMatrix B A.matrix i x) (χ x x)) := by
  ext v
  rw [transgressionForm_apply, transgressionForm_apply]
  refine congrArg l (congrArg (signedSum · v) (funext fun w ↦ ?_))
  rw [← minorSum_conj (inv_transitionMatrix B hi hj).1 (oddSlots
    (connectionDifference B C D i x) _ w)]
  refine congrArg _ (funext fun k ↦ Fin.cases ?_ (fun m ↦ ?_) k)
  · exact connectionDifference_frame B C D hi hj _
  · exact curvatureForm_frame B A hi hj _ _

/-- The transgression form of `D - C` and the curvature of `A` at each point, in the preferred frame
and the chart at that point. -/
private def transgressionRough (l : ℂ →L[ℝ] ℝ) (q : ℕ) (A C D : SmoothConnection B) :
    RoughForm ℝ (Coordinates n) M ⊤ (2 * q + 1) := fun x ↦
  transgressionForm l q (connectionDifference B C D (B.core.indexAt x.val) x.val)
    (curvatureForm (chartConnectionMatrix B A.matrix (B.core.indexAt x.val) x.val) (χ x.val x.val))

private theorem chartForm_transgressionRough (l : ℂ →L[ℝ] ℝ) (A C D : SmoothConnection B)
    {i : Fin B.count} {a : M} {z : Coordinates n} (hz : z ∈ 𝒟 (frameOpen B i) a) :
    chartForm ℝ (Coordinates n) M (transgressionRough B l q A C D) a z =
      transgressionForm l q (chartConnectionMatrix B (connectionDifference B C D) i a z)
        (curvatureForm (chartConnectionMatrix B A.matrix i a) z) := by
  have hz' : z ∈ 𝒟 ⊤ a := ⟨hz.1, trivial⟩
  rw [chartForm, dite_eq_left hz', transgressionRough,
    transgressionForm_frame B l A C D (i := i) hz.2 (B.core.mem_baseSet_at _)]
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine (transgressionForm_apply l _ _ _).trans
    (Eq.trans ?_ (transgressionForm_apply l _ _ _).symm)
  refine congrArg l (Finset.sum_congr rfl fun σ _ ↦ congrArg _ (congrArg _ (funext fun k ↦
    Fin.cases ?_ (fun m ↦ ?_) k)))
  · exact congrArg (· (v (σ 0)))
      (chartConnectionMatrix_of_mem B (connectionDifference B C D) hz).symm
  · exact (curvatureForm_chart B A hz _ _).symm

/-- The transgression form of `D - C` and the curvature of `A`, as a smooth global form. -/
private def transgression (l : ℂ →L[ℝ] ℝ) (q : ℕ) (A C D : SmoothConnection B) :
    GlobalForms ℝ (Coordinates n) M (2 * q + 1) :=
  ⟨transgressionRough B l q A C D, fun a z hz ↦ by
    have hzi : z ∈ 𝒟 (frameOpen B (B.core.indexAt ((χ a).symm z))) a :=
      ⟨hz.1, B.core.mem_baseSet_at _⟩
    refine ((contDiffAt_transgressionForm l (contDiffAt_connectionDifference B C D hzi)
      (contDiffAt_curvatureForm (contDiffAt_chartConnectionMatrix B A hzi))).congr_of_eventuallyEq
        ?_).contDiffWithinAt
    filter_upwards [(isOpen_chartDomain _ _).mem_nhds hzi] with w hw
    exact chartForm_transgressionRough B l A C D hw⟩

private theorem exteriorDerivative_transgression (l : ℂ →L[ℝ] ℝ) (A C D : SmoothConnection B)
    {i : Fin B.count} (x : (⊤ : Opens M)) (hx : x.val ∈ B.core.baseSet i)
    (v : Fin (2 * q + 1 + 1) → Coordinates n) :
    exteriorDerivative ℝ (Coordinates n) M (transgression B l q A C D).val x v =
      extDeriv (fun z ↦ transgressionForm l q
        (chartConnectionMatrix B (connectionDifference B C D) i x.val z)
        (curvatureForm (chartConnectionMatrix B A.matrix i x.val) z)) (χ x.val x.val) v := by
  have he : chartForm ℝ (Coordinates n) M (transgression B l q A C D).val x.val
      =ᶠ[𝓝 (χ x.val x.val)] fun z ↦ transgressionForm l q
        (chartConnectionMatrix B (connectionDifference B C D) i x.val z)
        (curvatureForm (chartConnectionMatrix B A.matrix i x.val) z) := by
    filter_upwards [(isOpen_chartDomain _ _).mem_nhds
      (mem_chartDomain_self (n := n) (U := frameOpen B i) hx)] with w hw
    exact chartForm_transgressionRough B l A C D hw
  have hd : extDerivWithin (chartForm ℝ (Coordinates n) M (transgression B l q A C D).val x.val)
      (𝒟 ⊤ x.val) (χ x.val x.val) =
      extDeriv (chartForm ℝ (Coordinates n) M (transgression B l q A C D).val x.val)
        (χ x.val x.val) :=
    congrArg ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin_of_isOpen (isOpen_chartDomain _ _) (mem_chartDomain_self x.property))
  rw [← he.extDeriv_eq, exteriorDerivative, hd, mfderiv_extChartAt_self]
  rfl

/-! ### Independence of the connection -/

/-- The Chern--Weil sum of `Ω` is the signed sum of `minorSum (Ω, …, Ω)`. -/
private theorem chernWeilSum_evenVectors (Ω : Coordinates n → Coordinates n → Matrices r)
    (v : Fin (2 * q + 1 + 1) → Coordinates n) : chernWeilSum r (q + 1) Ω (evenVectors q v) =
      signedSum (fun w ↦ minorSum r (q + 1) (evenSlots Ω w)) v := by
  have h (σ : Equiv.Perm (Fin (2 * q + 1 + 1))) :
      Equiv.Perm.sign σ • minorSum r (q + 1) (evenSlots Ω (v ∘ σ)) =
        ∑ f : Fin (q + 1) ↪ Fin r, ∑ τ : Equiv.Perm (Fin (q + 1)),
          (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
            ∏ m : Fin (q + 1), evenSlots Ω (v ∘ σ) m (f m) (f (τ m)) := by
    rw [minorSum_eq_sum_embedding, smul_sum]
    refine sum_congr rfl fun f _ ↦ ?_
    rw [smul_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    ring
  simp only [signedSum, h]
  rw [sum_comm]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [sum_comm]
  rfl

/-- The real-linear functional `c ↦ re ((i / 2π) ^ (q + 1) / (2 ^ (q + 1) (q + 1)!) * c)`. -/
private def chernWeilRe (q : ℕ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ ((Complex.I / (2 * (Real.pi : ℂ))) ^ (q + 1) /
    ((2 : ℂ) ^ (q + 1) * (Nat.factorial (q + 1) : ℂ))))

private theorem re_chernWeilValue (A : SmoothConnection B) {i : Fin B.count} {x : M}
    (hx : x ∈ B.core.baseSet i) (v : Fin (2 * q + 1 + 1) → Coordinates n) :
    (chernWeilValue B A (q + 1) i x (evenVectors q v)).re = chernWeilRe q (signedSum (fun w ↦
      minorSum r (q + 1) (evenSlots (curvatureForm (chartConnectionMatrix B A.matrix i x)
        (χ x x) · ·) w)) v) := by
  rw [chernWeilValue_eq_chernWeilPolynomial, chernWeilPolynomial, chernWeilSum_evenVectors]
  simp only [← curvatureValue_eq B A hx]
  rfl

variable [ExteriorTheory ℝ (Coordinates n) M]

/-- The normalized Chern--Weil forms of two connections on the same bundle differ by the exterior
derivative of a global smooth form. -/
private theorem exists_dToClosed_eq_sub (C D : SmoothConnection B) (P : ChernWeilFormSource B C q)
    (Q : ChernWeilFormSource B D q) : ∃ η : GlobalForms ℝ (Coordinates n) M (2 * q + 1),
      dToClosed ℝ (Coordinates n) M (2 * q + 1) η = Q.form - P.form := by
  obtain ⟨c, hc⟩ := exists_quadrature (2 * q + 1)
  refine ⟨∑ i, (c i * (2 * (q + 1) : ℕ)) •
    transgression B (chernWeilRe q) q (affineConnection B C D ((i : ℕ) : ℝ)) C D, ?_⟩
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_))
  have hx := B.core.mem_baseSet_at x.val
  have hz := mem_chartDomain_self (n := n) (U := frameOpen B (B.core.indexAt x.val)) hx
  have key := sum_extDeriv_transgressionForm hc (chernWeilRe q)
    (contDiffAt_chartConnectionMatrix B C hz) (contDiffAt_connectionDifference B C D hz) v
  have hchart (t : ℝ) : (fun z ↦ chartConnectionMatrix B C.matrix (B.core.indexAt x.val) x.val z +
      t • chartConnectionMatrix B (connectionDifference B C D) (B.core.indexAt x.val) x.val z) =
        chartConnectionMatrix B (affineConnection B C D t).matrix (B.core.indexAt x.val) x.val :=
    (chartConnectionMatrix_add_smul B C D t _ _).symm
  simp only [hchart, affineConnection_zero, affineConnection_one] at key
  rw [← re_chernWeilValue B D hx, ← re_chernWeilValue B C hx, ← Q.normalized _ _ hx,
    ← P.normalized _ _ hx] at key
  let ev : GlobalForms ℝ (Coordinates n) M (2 * q + 1 + 1) →ₗ[ℝ] ℝ :=
    { toFun α := α.val x v
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  change ev (d ℝ (Coordinates n) M (2 * q + 1) (∑ i, _)) = _
  refine Eq.trans ?_ key
  rw [map_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, nsmul_eq_mul, ← mul_assoc, smul_eq_mul]
  exact congrArg _ (exteriorDerivative_transgression B _ _ C D x hx v)

end Manifold

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M]

/-- Chern--Weil connection independence concerns the actual classes of the same smooth bundle. -/
theorem native_chernWeil_class_independence {r : ℕ} (B : SmoothComplexBundle n M r)
    (C D : SmoothConnection B) (q : ℕ) (P : ChernWeilFormSource B C q)
    (Q : ChernWeilFormSource B D q) : chernWeilClass B P = chernWeilClass B Q := by
  obtain ⟨η, hη⟩ := exists_dToClosed_eq_sub B D C Q P
  exact (Submodule.Quotient.eq _).2 ⟨η, hη⟩
