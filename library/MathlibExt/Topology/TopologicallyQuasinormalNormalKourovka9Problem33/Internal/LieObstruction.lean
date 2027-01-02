/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.GrowthRates
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Killing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module
import MathlibExt.LinearAlgebra.Eigenspace.CharpolyPowTrace

/-!
# Subspaces of real Lie algebras stable under automorphisms

Let `n` be a proper subspace of a finite-dimensional real Lie algebra such that every element that
normalizes a nonzero subspace of `n` lies in `n`. This file shows that `n` is not stable under a
symmetric set of automorphisms that contains exponentials of the elements of `n` and has suitable
dynamical properties.
-/

public section

open Filter Module Topology

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The subspace `n` contains the commutative stable subspaces that the inverse of `A` contracts. -/
@[expose] def ContainsExpanded (n : Submodule ℝ L) (A : L ≃ₗ[ℝ] L) : Prop :=
  ∀ S : Submodule ℝ L, (∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ = 0) → (∀ x ∈ S, A x ∈ S) →
    (∀ x ∈ S, ∀ f : L →ₗ[ℝ] ℝ,
      Tendsto (fun j : ℕ => f ((A.symm.toLinearMap ^ j) x)) atTop (𝓝 0)) → S ≤ n

/-! ### Eigenvalues of automorphisms -/

private lemma map_lie_symm {A : L ≃ₗ[ℝ] L} (hA : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆) (x y : L) :
    A.symm ⁅x, y⁆ = ⁅A.symm x, A.symm y⁆ := A.injective (by simp [hA])

variable [FiniteDimensional ℝ L] {n : Submodule ℝ L}

private lemma lie_mem_slow (A : L →ₗ[ℝ] L) (hA : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆) {r r' : ℝ}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') {x y : L} (hx : x ∈ slow A r) (hy : y ∈ slow A r') :
    ⁅x, y⁆ ∈ slow A (r * r') := by
  intro s hs f
  obtain ⟨u, hu, v, hv, huv⟩ := exists_split_rates hs
  have hp (j : ℕ) : (A ^ j) ⁅x, y⁆ = ⁅(A ^ j) x, (A ^ j) y⁆ := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hA, mul_apply_eq_comp, mul_apply_eq_comp]
  have hs (w z : L) : (-(f ∘ₗ LieAlgebra.ad ℝ L w)) z = f ⁅z, w⁆ := by
    rw [LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, ← lie_skew, map_neg,
      neg_neg]
  obtain ⟨C, hC⟩ := exists_bound_apply (p := fun j => (A ^ j) x)
    (F := fun j => -(f ∘ₗ LieAlgebra.ad ℝ L ((A ^ j) y))) (fun g => hx u hu g) fun w => by
      obtain ⟨D, hD⟩ := hy v hv (f ∘ₗ LieAlgebra.ad ℝ L w)
      exact ⟨D, fun j => by rw [hs]; exact hD j⟩
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  refine ⟨C, fun j => ?_⟩
  rw [hp, ← hs]
  exact (hC j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (hr.trans hu.le) (hr'.trans hv.le)) huv j) hC0)

private lemma slow_symm_le
    (hnorm : ∀ S : Submodule ℝ L, S ≤ n → S ≠ ⊥ → ∀ x, (∀ s ∈ S, ⁅x, s⁆ ∈ S) → x ∈ n)
    {A : L ≃ₗ[ℝ] L} (hA : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆) (hd : ContainsExpanded n A) {l : ℂ}
    (hl : CEigenvalue A.toLinearMap l) (h1 : 1 < ‖l‖) : slow A.symm.toLinearMap 1 ≤ n := by
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ (fun l : ℂ => ‖l‖)
    (finite_cEigenvalue A.toLinearMap) ⟨l, hl⟩
  have hr : 1 < ‖m‖ := h1.trans_le (hmax l hl)
  have hri : ‖m‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hrn : 0 ≤ ‖m‖⁻¹ := by positivity
  have hall : slow A.toLinearMap ‖m‖ = ⊤ :=
    eq_top_of_slow A _ fun l hl => inf_le_left.trans (slow_mono _ (hmax l hl))
  -- the vectors of fastest growth form a commutative subspace
  let S := slow A.symm.toLinearMap ‖m‖⁻¹
  have hSn : S ≤ n := by
    refine hd S (fun x hx y hy => ?_) (fun x hx => ?_) (fun x hx f => ?_)
    · refine eq_zero_of_slow A (norm_nonneg m) (by positivity) ?_ hall
        (lie_mem_slow _ (map_lie_symm hA) hrn hrn hx hy)
      rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
    · exact mem_slow_of_commute (B := A.toLinearMap) (by ext y; simp) hx
    · obtain ⟨s, hs, hs1⟩ := exists_between hri
      obtain ⟨C, hC⟩ := hx s hs f
      apply squeeze_zero_norm hC
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hrn.trans hs.le) hs1).const_mul C
  have hS0 : S ≠ ⊥ := by
    intro h0
    obtain ⟨x, y, hxy, he⟩ := hm
    have hm0 : m ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hx : x ∈ S := he.mem_slow_symm hm0
    have hy : y ∈ S := he.swap.mem_slow_symm hm0
    rw [h0, Submodule.mem_bot] at hx hy
    exact hxy.elim (· hx) (· hy)
  refine fun x hx => hnorm S hSn hS0 x fun s hs => ?_
  simpa using lie_mem_slow _ (map_lie_symm hA) zero_le_one hrn hx hs

private lemma norm_eq_one (hn : n ≠ ⊤)
    (hnorm : ∀ S : Submodule ℝ L, S ≤ n → S ≠ ⊥ → ∀ x, (∀ s ∈ S, ⁅x, s⁆ ∈ S) → x ∈ n)
    {A : L ≃ₗ[ℝ] L} (hA : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆) (hd : ContainsExpanded n A)
    (hd' : ContainsExpanded n A.symm) {l : ℂ} (hl : CEigenvalue A.toLinearMap l) : ‖l‖ = 1 := by
  by_contra hne
  have h1 : ∀ m : ℂ, CEigenvalue A.toLinearMap m → 1 < ‖m‖ → slow A.symm.toLinearMap 1 ≤ n :=
    fun m hm h => slow_symm_le hnorm hA hd hm h
  have h2 : ∀ m : ℂ, CEigenvalue A.toLinearMap m → ‖m‖ < 1 → slow A.toLinearMap 1 ≤ n := by
    intro m hm h
    exact slow_symm_le hnorm (map_lie_symm hA) hd' hm.symm.2
      (by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hm.symm.1)).mpr h)
  refine hn (eq_top_of_slow A n fun m hm => ?_)
  rcases lt_trichotomy ‖m‖ 1 with h | h | h
  · exact inf_le_left.trans ((slow_mono _ h.le).trans (h2 m hm h))
  · rcases lt_or_gt_of_ne hne with h' | h'
    · exact inf_le_left.trans ((slow_mono _ h.le).trans (h2 l hl h'))
    · exact inf_le_right.trans ((slow_mono _ (by rw [h, inv_one])).trans (h1 l hl h'))
  · exact inf_le_right.trans ((slow_mono _ (inv_le_one_of_one_le₀ h.le)).trans (h1 m hm h))

private lemma eq_bot_of_stable (T : L ≃ₗ[ℝ] L)
    (hu : ∀ l : ℂ, CEigenvalue T.toLinearMap l → ‖l‖ = 1) (hfix : ∀ x, T x = x → x ∈ n)
    (hbdd : ∀ v, (∀ f : L →ₗ[ℝ] ℝ, ∃ C, ∀ j : ℤ, |f ((T ^ j) v)| ≤ C) → T v - v ∈ n)
    (S : Submodule ℝ L) (hS : ∀ x ∈ S, T x ∈ S) (hd : ∀ x ∈ S, x ∈ n → x = 0) : S = ⊥ := by
  by_contra hne
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨l, x, y, hxy, hx, hy⟩ := exists_cEigenvalue (T.toLinearMap.restrict hS)
  have he : EigenPair T.toLinearMap l (x : L) (y : L) :=
    ⟨by simpa using congrArg Subtype.val hx, by simpa using congrArg Subtype.val hy⟩
  have h1 : ‖l‖ = 1 := hu l ⟨x, y, by simpa using hxy, he⟩
  have key : ∀ u : L, u ∈ S → (∀ f : L →ₗ[ℝ] ℝ, ∃ C, ∀ j : ℤ, |f ((T ^ j) u)| ≤ C) → u = 0 :=
    fun u hu' hb => hd u hu' (hfix u (sub_eq_zero.mp
      (hd _ (S.sub_mem (hS u hu') hu') (hbdd u hb))))
  exact hxy.elim (· (Subtype.ext (key x x.2 (he.bounded h1))))
    (· (Subtype.ext (key y y.2 (he.swap.bounded h1))))

/-! ### Semisimplicity -/

omit [FiniteDimensional ℝ L] in
private lemma killingForm_map {T : L ≃ₗ[ℝ] L} (hT : ∀ x y, T ⁅x, y⁆ = ⁅T x, T y⁆) (x y : L) :
    killingForm ℝ L (T x) (T y) = killingForm ℝ L x y :=
  LieAlgebra.killingForm_of_equiv_apply
    ({ T with map_lie' := fun {x y} => hT x y } : L ≃ₗ⁅ℝ⁆ L) x y

private lemma isKilling (hn : n ≠ ⊤)
    (hnorm : ∀ S : Submodule ℝ L, S ≤ n → S ≠ ⊥ → ∀ x, (∀ s ∈ S, ⁅x, s⁆ ∈ S) → x ∈ n)
    {T : L ≃ₗ[ℝ] L} (hT : ∀ x y, T ⁅x, y⁆ = ⁅T x, T y⁆)
    (hstab : ∀ S : Submodule ℝ L, (∀ x ∈ S, T x ∈ S) → (∀ x ∈ S, x ∈ n → x = 0) → S = ⊥) :
    LieAlgebra.IsKilling ℝ L := by
  constructor
  set J := LieIdeal.killingCompl ℝ L ⊤
  have hJ : ∀ x ∈ J, T x ∈ J := by
    intro x hx
    rw [LieIdeal.mem_killingCompl] at hx ⊢
    intro y _
    have h1 := hx (T.symm y) (LieSubmodule.mem_top _)
    rwa [← killingForm_map hT, LinearEquiv.apply_symm_apply] at h1
  have hJs : LieAlgebra.IsSolvable J := by
    refine LieIdeal.isSolvable_of_killingForm_apply_lie_eq_zero _ fun x hx y _ => ?_
    rw [LieModule.traceForm_comm]
    exact (LieIdeal.mem_killingCompl ℝ L ⊤).mp hx y (LieSubmodule.mem_top y)
  have hD : ∀ k : ℕ, ∀ x ∈ LieAlgebra.derivedSeriesOfIdeal ℝ L k J,
      T x ∈ LieAlgebra.derivedSeriesOfIdeal ℝ L k J := by
    intro k
    induction k with
    | zero => exact hJ
    | succ k ih =>
      intro x hx
      rw [LieAlgebra.derivedSeriesOfIdeal_succ] at hx ⊢
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        rw [hT]
        exact LieSubmodule.lie_mem_lie (ih a ha) (ih b hb)
      | zero => rw [map_zero]; exact LieSubmodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c a _ ha => rw [map_smul]; exact SMulMemClass.smul_mem c ha
  -- the last nonzero term of the derived series is commutative and stable
  rw [← LieAlgebra.abelian_of_solvable_ideal_eq_bot_iff]
  set I := LieAlgebra.derivedAbelianOfIdeal J with hIdef
  have hIT : ∀ x ∈ I, T x ∈ I := by
    rw [hIdef]
    unfold LieAlgebra.derivedAbelianOfIdeal
    split
    · intro x hx
      rw [LieSubmodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
    · exact hD _
  have hI : IsLieAbelian I := LieAlgebra.abelian_derivedAbelianOfIdeal J
  have habel : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0 := fun x hx y hy => by
    simpa using congrArg Subtype.val (hI.trivial (⟨x, hx⟩ : I) (⟨y, hy⟩ : I))
  by_cases hS : (I : Submodule ℝ L) ⊓ n = ⊥
  · have h0 := hstab (I : Submodule ℝ L) hIT fun x hx hx' => by
      have : x ∈ (I : Submodule ℝ L) ⊓ n := ⟨hx, hx'⟩
      rwa [hS, Submodule.mem_bot] at this
    simpa using h0
  · have hIn : (I : Submodule ℝ L) ≤ n := fun x hx => hnorm _ inf_le_right hS x fun s hs => by
      rw [habel x hx s hs.1]; exact Submodule.zero_mem _
    refine (hn (Submodule.eq_top_iff'.mpr fun x => ?_)).elim
    exact hnorm (I : Submodule ℝ L) hIn (fun h => hS (by rw [h, bot_inf_eq])) x
      fun s hs => lie_mem_right ℝ L I x s hs

private lemma isNilpotent_of_imaginary (B : L →ₗ[ℝ] L) (h : ∀ l : ℂ, CEigenvalue B l → l.re = 0)
    (ht : LinearMap.trace ℝ L (B ^ 2) = 0) : IsNilpotent (B : End ℝ L) := by
  set p := B.charpoly.map (algebraMap ℝ ℂ)
  have hs : (p.roots.map fun z => z ^ 2).sum = 0 := by
    rw [LinearMap.sum_roots_charpoly_map_pow_eq_trace_pow ℂ B 2, ht, map_zero]
  have hr : ∀ z ∈ p.roots, z.re = 0 := fun z hz =>
    h z (cEigenvalue_iff_isRoot.mpr (Polynomial.mem_roots'.mp hz).2)
  have hz : ∀ z ∈ p.roots, z = 0 := by
    have hsum : (p.roots.map fun z => -(z ^ 2).re).sum = 0 := by
      have h1 := congrArg (fun z => -Complex.reAddGroupHom z) hs
      simpa [map_multiset_sum, Multiset.map_map, Function.comp_def, Multiset.sum_map_neg] using h1
    have hnn : ∀ x ∈ p.roots.map fun z => -(z ^ 2).re, 0 ≤ x := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      rw [pow_two, Complex.mul_re, hr z hz]
      nlinarith [mul_self_nonneg z.im]
    intro z hzr
    have h0 := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero hnn hsum _
      (Multiset.mem_map_of_mem _ hzr)
    rw [pow_two, Complex.mul_re, hr z hzr] at h0
    exact Complex.ext (hr z hzr) (show z.im = 0 by nlinarith)
  have hX : p = Polynomial.X ^ Multiset.card p.roots := by
    have he : p.roots.map (fun a => Polynomial.X - Polynomial.C a) =
        p.roots.map fun _ => Polynomial.X :=
      Multiset.map_congr rfl fun z hz' => by rw [hz z hz', Polynomial.C_0, sub_zero]
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    rw [he, Multiset.map_const', Multiset.prod_replicate,
      ((LinearMap.charpoly_monic B).map _).leadingCoeff, Polynomial.C_1, one_mul]
  have hX' : B.charpoly = Polynomial.X ^ Multiset.card p.roots :=
    Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      (by rw [Polynomial.map_pow, Polynomial.map_X]; exact hX)
  exact ⟨Multiset.card p.roots, by simpa [hX'] using LinearMap.aeval_self_charpoly B⟩

private lemma false_of_isKilling [LieAlgebra.IsKilling ℝ L]
    (hnorm : ∀ S : Submodule ℝ L, S ≤ n → S ≠ ⊥ → ∀ x, (∀ s ∈ S, ⁅x, s⁆ ∈ S) → x ∈ n)
    (himag : ∀ y ∈ n, ∀ l : ℂ, CEigenvalue (LieAlgebra.ad ℝ L y) l → l.re = 0) {u : L}
    (hu0 : u ≠ 0) (hun : u ∈ n) (hu : killingForm ℝ L u u = 0) : False := by
  have hnil : IsNilpotent (LieAlgebra.ad ℝ L u) :=
    isNilpotent_of_imaginary _ (himag u hun) (by rw [pow_two]; exact hu)
  have hmem : u ∈ LinearMap.range (LieAlgebra.ad ℝ L u) := by
    by_contra hnot
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_le_ker_of_notMem hnot
    have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate ℝ L
    obtain ⟨z, rfl⟩ : ∃ z, killingForm ℝ L z = f := by
      obtain ⟨z, hz⟩ := (LinearMap.BilinForm.toDual _ hnd).surjective f
      exact ⟨z, by rw [← hz]; ext w; simp [LinearMap.BilinForm.toDual_def]⟩
    have hzu : ⁅z, u⁆ = 0 := hnd.1 _ fun w => by
      rw [LieModule.traceForm_apply_lie_apply]
      exact hf0 ⟨w, rfl⟩
    have hc : Commute (LieAlgebra.ad ℝ L z) (LieAlgebra.ad ℝ L u) := by
      ext w
      change ⁅z, ⁅u, w⁆⁆ = ⁅u, ⁅z, w⁆⁆
      rw [leibniz_lie, hzu, zero_lie, zero_add]
    exact hf (LinearMap.isNilpotent_trace_of_isNilpotent (hc.isNilpotent_mul_left hnil)).eq_zero
  obtain ⟨w, hw⟩ := hmem
  have hw' : ⁅-w, u⁆ = u := by rw [neg_lie, lie_skew]; exact hw
  have hwn : -w ∈ n := by
    refine hnorm (Submodule.span ℝ {u}) ((Submodule.span_singleton_le_iff_mem _ _).mpr hun)
      (by simpa using hu0) _ fun s hs => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
    rw [lie_smul, hw']; exact hs
  have := himag _ hwn 1 ⟨u, 0, Or.inl hu0, by simpa using hw', by simp⟩
  simp at this

/-- A proper subspace `n` that contains the normalizers of its nonzero subspaces is not stable under
a symmetric set `F` of automorphisms such that `F` contains exponentials of the elements of `n`, the
expanded commutative subspaces lie in `n`, and the vectors fixed or moved with bounded orbits by one
element of `F` are controlled by `n`. -/
theorem false_of_stable_subspace (hn : n ≠ ⊤)
    (hnorm : ∀ S : Submodule ℝ L, S ≤ n → S ≠ ⊥ → ∀ x, (∀ s ∈ S, ⁅x, s⁆ ∈ S) → x ∈ n)
    {F : Set (L ≃ₗ[ℝ] L)} (hFlie : ∀ A ∈ F, ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆)
    (hFinv : ∀ A ∈ F, A.symm ∈ F) (hFn : ∀ A ∈ F, ∀ x ∈ n, A x ∈ n)
    (hexp : ∀ y ∈ n, ∃ A ∈ F, ∀ x x' : L, ∀ a b : ℝ, ⁅y, x⁆ = a • x - b • x' →
      ⁅y, x'⁆ = b • x + a • x' →
      A x = Real.exp a • (Real.cos b • x - Real.sin b • x') ∧
        A x' = Real.exp a • (Real.sin b • x + Real.cos b • x'))
    {T : L ≃ₗ[ℝ] L} (hT : T ∈ F) (hfix : ∀ x, T x = x → x ∈ n)
    (hbdd : ∀ v, (∀ f : L →ₗ[ℝ] ℝ, ∃ C, ∀ j : ℤ, |f ((T ^ j) v)| ≤ C) → T v - v ∈ n)
    (hdyn : ∀ A ∈ F, ContainsExpanded n A) : False := by
  have hunit : ∀ A ∈ F, ∀ l : ℂ, CEigenvalue A.toLinearMap l → ‖l‖ = 1 := fun A hA l hl =>
    norm_eq_one hn hnorm (hFlie A hA) (hdyn A hA) (hdyn _ (hFinv A hA)) hl
  have himag : ∀ y ∈ n, ∀ l : ℂ, CEigenvalue (LieAlgebra.ad ℝ L y) l → l.re = 0 := by
    rintro y hy l ⟨x, x', h0, h1, h2⟩
    obtain ⟨A, hA, hAx⟩ := hexp y hy
    obtain ⟨e1, e2⟩ := hAx x x' l.re l.im h1 h2
    have := hunit A hA (Complex.exp l) ⟨x, x', h0, by
      rw [Complex.exp_re, Complex.exp_im, LinearEquiv.coe_coe, e1]; module, by
      rw [Complex.exp_re, Complex.exp_im, LinearEquiv.coe_coe, e2]; module⟩
    rwa [Complex.norm_exp, Real.exp_eq_one_iff] at this
  have hstab := eq_bot_of_stable (n := n) T (hunit T hT) hfix hbdd
  have hkill := isKilling hn hnorm (hFlie T hT) hstab
  let κ := killingForm ℝ L
  have hsymm (x y : L) : κ x y = κ y x := LieModule.traceForm_comm ℝ L L x y
  by_cases hdis : Disjoint n (LinearMap.BilinForm.orthogonal κ n)
  · have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint
      (fun x y h => by rw [hsymm]; exact h)).mpr hdis
    have h0 := hstab (LinearMap.BilinForm.orthogonal κ n) (fun x hx => by
      rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
      intro u hu
      have h1 := hx _ (hFn _ (hFinv T hT) u hu)
      change killingForm ℝ L (T.symm u) x = 0 at h1
      rwa [← killingForm_map (hFlie T hT), LinearEquiv.apply_symm_apply] at h1)
      (fun x hx hx' => (Submodule.disjoint_def.mp hdis) x hx' hx)
    rw [h0] at hc
    exact hn (by simpa using hc.sup_eq_top)
  · rw [Submodule.disjoint_def] at hdis
    push Not at hdis
    obtain ⟨u, hun, huo, hu0⟩ := hdis
    exact false_of_isKilling hnorm himag hu0 hun
      ((LinearMap.BilinForm.mem_orthogonal_iff.mp huo) u hun)

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal
