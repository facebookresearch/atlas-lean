/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Spanning a Lie algebra with nondegenerate Killing form by brackets in two elements

Let `L` be a finite-dimensional Lie algebra with nondegenerate Killing form over an
algebraically closed field of characteristic zero. There exist `x y : L` such that the
positive iterates of `ad x` applied to `y` and their pairwise brackets span `L`.

Choose a Cartan element `x` on which the nonzero roots take distinct nonzero values.
For each such root choose a nonzero root vector, and let `y` be their sum. The span of the
iterates contains the corresponding root spaces. Brackets of opposite root spaces recover
the Cartan subalgebra.
-/

open LieAlgebra LieModule LieAlgebra.IsKilling Set

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Successive brackets with `x`, starting with `⁅x, y⁆`. -/
@[expose] public def adBrackets (x y : L) : ℕ → L
  | 0 => ⁅x, y⁆
  | n + 1 => ⁅x, adBrackets x y n⁆

/-- The positive adjoint iterates of `y` by `x` and their pairwise brackets. -/
@[expose] public def adBracketFamily (x y : L) : ℕ ⊕ ℕ × ℕ → L
  | .inl n => adBrackets x y n
  | .inr (i, j) => ⁅adBrackets x y i, adBrackets x y j⁆

private lemma separate_forms {V ι : Type*} [AddCommGroup V] [Module K V]
    [Infinite K] [Finite ι] (f : ι → V →ₗ[K] K) (hf : Function.Injective f)
    (hne : ∀ i, f i ≠ 0) :
    ∃ x, Function.Injective (fun i => f i x) ∧ ∀ i, f i x ≠ 0 := by
  let g : ι ⊕ {p : ι × ι // p.1 ≠ p.2} → V →ₗ[K] K :=
    Sum.elim f (fun p => f p.1.1 - f p.1.2)
  have hg : ∀ i, (g i).ker ≠ ⊤ := by
    intro i
    rw [Ne, LinearMap.ker_eq_top]
    cases i with
    | inl i => exact hne i
    | inr p => exact sub_ne_zero.mpr (hf.ne p.2)
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hg
  refine ⟨x, fun i j hij => ?_, fun i => fun h => hx (.inl i) (LinearMap.mem_ker.mpr h)⟩
  by_contra h
  exact hx (.inr ⟨(i, j), h⟩) (LinearMap.mem_ker.mpr (sub_eq_zero.mpr hij))

private lemma adBrackets_stable (x y : L) {z : L}
    (hz : z ∈ Submodule.span K (range (adBrackets x y))) :
    ⁅x, z⁆ ∈ Submodule.span K (range (adBrackets x y)) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, rfl⟩ := hz
    exact Submodule.subset_span ⟨n + 1, rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
  | smul a _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ a h

private lemma eigenvector_mem_span {ι : Type*} [Fintype ι] (x : L) (e : ι → L) (a : ι → K)
    (he : ∀ i, ⁅x, e i⁆ = a i • e i) (ha : Function.Injective a) (ha₀ : ∀ i, a i ≠ 0)
    (i : ι) : e i ∈ Submodule.span K (range (adBrackets x (∑ j, e j))) := by
  classical
  let V := Submodule.span K (range (adBrackets x (∑ j, e j)))
  let c (s : Finset ι) (j : ι) := (∏ k ∈ s, (a j - a k)) * a j
  have filt (s : Finset ι) : (∑ j, c s j • e j) ∈ V := by
    induction s using Finset.induction_on with
    | empty =>
      have h : ⁅x, ∑ j, e j⁆ ∈ V := Submodule.subset_span ⟨0, rfl⟩
      simpa [c, lie_sum, he] using h
    | @insert k s hk ih =>
      have h := V.sub_mem (adBrackets_stable x (∑ j, e j) ih) (V.smul_mem (a k) ih)
      rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h
      convert h using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [lie_smul, he, smul_smul, smul_smul, ← sub_smul]
      congr 1
      simp only [c, Finset.prod_insert hk]
      ring
  have h := filt (Finset.univ.erase i)
  rw [Finset.sum_eq_single i] at h
  · refine (V.smul_mem_iff (s := c (Finset.univ.erase i) i) ?_).mp h
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (ha.ne (Finset.mem_erase.mp hj).1.symm)) (ha₀ i)
  · intro j _ hji
    have hz : (∏ k ∈ Finset.univ.erase i, (a j - a k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩) (sub_self _)
    simp [c, hz]
  · simp

private lemma bracket_mem_family (x y : L) {u v : L}
    (hu : u ∈ Submodule.span K (range (adBrackets x y)))
    (hv : v ∈ Submodule.span K (range (adBrackets x y))) :
    ⁅u, v⁆ ∈ Submodule.span K (range (adBracketFamily x y)) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      exact Submodule.subset_span ⟨.inr (i, j), rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
    | smul a _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ a h
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
  | smul a _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ a h

variable [CharZero K] [FiniteDimensional K L] [IsKilling K L]

private lemma span_family_of_roots (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] (x y : L)
    (h : ∀ α : Weight K H L, α.IsNonZero →
      (rootSpace H α).toSubmodule ≤ Submodule.span K (range (adBrackets x y))) :
    Submodule.span K (range (adBracketFamily x y)) = ⊤ := by
  have hle : Submodule.span K (range (adBrackets x y)) ≤
      Submodule.span K (range (adBracketFamily x y)) := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩
  rw [eq_top_iff, ← LieSubmodule.top_toSubmodule (L := H),
    ← cartan_sup_iSup_rootSpace_eq_top H, LieSubmodule.sup_toSubmodule,
    ← biSup_corootSubmodule_eq_cartan H]
  simp only [LieSubmodule.iSup_toSubmodule, sup_le_iff, iSup_le_iff]
  refine ⟨fun α hα z hz => ?_, fun α hα => (h α hα).trans hle⟩
  obtain ⟨w, hw, rfl⟩ := (LieSubmodule.mem_map _).mp hz
  have hs := (mem_corootSpace (α : H → K)).mp hw
  refine Submodule.span_le.mpr ?_ hs
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact bracket_mem_family x y (h α hα hu) (h (-α) (Weight.isNonZero_neg.mpr hα) hv)

/-- In a finite-dimensional Lie algebra with nondegenerate Killing form over an algebraically
closed field of characteristic zero, two elements suffice even when only the positive adjoint
iterates and their pairwise brackets are used to span the space. -/
public theorem exists_span_adBracketFamily (K L : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L] :
    ∃ x y : L, Submodule.span K (range (adBracketFamily x y)) = ⊤ := by
  classical
  obtain ⟨z, hz⟩ := exists_isCartanSubalgebra_engel K L
  let H := LieSubalgebra.engel K z
  let : H.IsCartanSubalgebra := hz
  let ι := {α : Weight K H L // α.IsNonZero}
  let f : ι → H →ₗ[K] K := fun α => α.val
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Weight.ext fun x =>
    LinearMap.congr_fun h x)
  obtain ⟨x, hx, hx₀⟩ := separate_forms f hf fun i => Weight.coe_toLinear_ne_zero_iff.mpr i.2
  have aux (i : ι) : ∃ v : L, v ∈ rootSpace H i.val ∧ v ≠ 0 := by
    obtain ⟨_, e, _, ht, he, _⟩ := exists_isSl2Triple_of_weight_isNonZero i.2
    exact ⟨e, he, ht.e_ne_zero⟩
  choose e he he₀ using aux
  refine ⟨x, ∑ i, e i, span_family_of_roots H x _ fun α hα => ?_⟩
  let i : ι := ⟨α, hα⟩
  rw [toSubmodule_rootSpace_eq_span α hα (e i) (he₀ i) (he i),
    Submodule.span_singleton_le_iff_mem]
  exact eigenvector_mem_span x.val e (fun j => f j x)
    (fun j => lie_eq_smul_of_mem_rootSpace (he j) x) hx hx₀ i

end LieAlgebra
