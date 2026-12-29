/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Mix
public import MathlibExt.AlgebraicGeometry.RelativeDeterminantPairings
public import MathlibExt.AlgebraicGeometry.LineBundleTensor

/-!
# The mixed difference as a sum over subsets

* `sum_subsetTensor`: the mixed difference of the structure sheaf in `L₁, …, L_d` is the alternating
  sum over the subsets `s` of `{1, …, d}`, with sign `(-1) ^ (d - |s|)`, of the Euler
  characteristics of the tensor products of the `L_i` with `i ∈ s`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian CategoryTheory.MonoidalCategory

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries RelativeDeterminantPairings

universe u

section Subsets

variable {X : Scheme.{u}}

-- The iterated tensor product over a subset.
private def foldT {d : ℕ} (L : Fin d → X.Modules) (s : Finset (Fin d)) (F : X.Modules) :
    X.Modules :=
  (s.sort (· ≤ ·)).foldr (fun i M ↦ L i ⊗ M) F

private theorem sort_map_castSucc {d : ℕ} (s : Finset (Fin d)) :
    (s.map Fin.castSuccEmb).sort (· ≤ ·) = (s.sort (· ≤ ·)).map Fin.castSucc :=
  (StrictMonoOn.map_finsetSort (f := Fin.castSuccEmb) (s := s)
    (Fin.strictMono_castSucc.strictMonoOn _)).symm

private theorem sort_insert_last {d : ℕ} (s : Finset (Fin d)) :
    (insert (Fin.last d) (s.map Fin.castSuccEmb)).sort (· ≤ ·) =
      (s.sort (· ≤ ·)).map Fin.castSucc ++ [Fin.last d] := by
  have hn : ((s.sort (· ≤ ·)).map Fin.castSucc ++ [Fin.last d]).Nodup := by
    refine List.Nodup.append ((Finset.sort_nodup _ _).map (Fin.castSucc_injective d))
      (List.nodup_singleton _) ?_
    rw [List.disjoint_singleton]
    intro h
    obtain ⟨i, -, hi⟩ := List.mem_map.1 h
    exact (Fin.castSucc_lt_last i).ne hi
  have hp : ((s.sort (· ≤ ·)).map Fin.castSucc ++ [Fin.last d]).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.2 ⟨?_, List.pairwise_singleton _ _, fun a _ b hb ↦ ?_⟩
    · rw [← sort_map_castSucc]
      exact Finset.pairwise_sort _ _
    · rw [List.mem_singleton.1 hb]
      exact Fin.le_last a
  have h := (List.toFinset_sort (r := (· ≤ ·)) hn).2 hp
  rw [← h]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_append, List.mem_map, Finset.mem_sort,
    List.mem_singleton, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb]
  exact or_comm

-- Subsets of `Fin (d + 1)` without the last element, and with it.
private theorem sum_subsets {d : ℕ} {A : Type*} [AddCommMonoid A] (g : Finset (Fin (d + 1)) → A) :
    ∑ s, g s = ∑ s : Finset (Fin d), (g (s.map Fin.castSuccEmb) +
      g (insert (Fin.last d) (s.map Fin.castSuccEmb))) := by
  classical
  have hlast (s : Finset (Fin d)) : Fin.last d ∉ s.map Fin.castSuccEmb := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    exact (Fin.castSucc_lt_last i).ne hi
  let p (t : Finset (Fin (d + 1))) : Finset (Fin d) := Finset.univ.filter (Fin.castSucc · ∈ t)
  have hp (t : Finset (Fin (d + 1))) (ht : Fin.last d ∉ t) : (p t).map Fin.castSuccEmb = t := by
    ext i
    simp only [Finset.mem_map, p, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.coe_castSuccEmb]
    refine ⟨fun ⟨j, hj, hji⟩ ↦ hji ▸ hj, fun hi ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun h ↦ ht (h ▸ hi)
    exact ⟨j, hi, rfl⟩
  have huniv : (Finset.univ : Finset (Finset (Fin (d + 1)))) =
      Finset.univ.image (fun s : Finset (Fin d) ↦ s.map Fin.castSuccEmb) ∪
        Finset.univ.image fun s : Finset (Fin d) ↦ insert (Fin.last d) (s.map Fin.castSuccEmb) := by
    symm
    rw [Finset.eq_univ_iff_forall]
    intro t
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases ht : Fin.last d ∈ t
    · refine Or.inr ⟨p (t.erase (Fin.last d)), Finset.mem_univ _, ?_⟩
      rw [hp _ (Finset.notMem_erase _ _), Finset.insert_erase ht]
    · exact Or.inl ⟨p t, Finset.mem_univ _, hp t ht⟩
  rw [huniv, Finset.sum_union, Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib]
  · intro s _ t _ h
    have h₁ := congrArg (Finset.erase · (Fin.last d)) h
    simp only [Finset.erase_insert (hlast _)] at h₁
    exact Finset.map_injective _ h₁
  · exact fun s _ t _ h ↦ Finset.map_injective _ h
  · rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨s', -, hs'⟩ := Finset.mem_image.1 ht'
    exact hlast s (by rw [← hs']; exact Finset.mem_insert_self _ _)

private theorem foldT_castSucc {d : ℕ} (L : Fin (d + 1) → X.Modules) (s : Finset (Fin d))
    (F : X.Modules) : foldT L (s.map Fin.castSuccEmb) F = foldT (Fin.init L) s F := by
  rw [foldT, sort_map_castSucc, List.foldr_map]
  rfl

private theorem foldT_insert_last {d : ℕ} (L : Fin (d + 1) → X.Modules) (s : Finset (Fin d))
    (F : X.Modules) : foldT L (insert (Fin.last d) (s.map Fin.castSuccEmb)) F =
      foldT (Fin.init L) s (L (Fin.last d) ⊗ F) := by
  rw [foldT, sort_insert_last, List.foldr_append, List.foldr_map]
  rfl

variable {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

-- The mixed difference is the alternating sum over all subsets.
private theorem mix_eq_sum (d : ℕ) (L : Fin d → X.Modules) (F : X.Modules) : mix f d L F =
    ∑ s : Finset (Fin d), (-1 : ℤ) ^ (Finset.univ \ s).card * chi f (foldT L s F) := by
  induction d generalizing F with
  | zero =>
    have h : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := rfl
    rw [h, Finset.sum_singleton, mix_zero]
    simp [foldT]
  | succ d ih =>
    have hc (s : Finset (Fin d)) : (Finset.univ \ s).card = d - s.card := by
      rw [Finset.card_univ_sdiff, Fintype.card_fin]
    have hle (s : Finset (Fin d)) : s.card ≤ d := by simpa using s.card_le_univ
    rw [sum_subsets, mix_succ, ih, ih, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h₁ : (Finset.univ \ s.map Fin.castSuccEmb).card = (Finset.univ \ s).card + 1 := by
      rw [Finset.card_univ_sdiff, Fintype.card_fin, Finset.card_map, hc]
      have := hle s
      omega
    have h₂ : (Finset.univ \ insert (Fin.last d) (s.map Fin.castSuccEmb)).card =
        (Finset.univ \ s).card := by
      rw [Finset.card_univ_sdiff, Fintype.card_fin, Finset.card_insert_of_notMem, Finset.card_map,
        hc]
      · omega
      · intro h
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
        exact (Fin.castSucc_lt_last i).ne hi
    rw [h₁, h₂, foldT_castSucc, foldT_insert_last, pow_succ]
    ring

end Subsets

section SubsetTensor

variable {X : Scheme.{0}}

-- The subset tensor products in terms of the monoidal structure.
private theorem nonempty_subsetTensor_iso {d : ℕ} (L : Fin d → X.Modules) (s : Finset (Fin d)) :
    Nonempty (subsetTensor L s ≅ foldT L s (structureModule X)) := by
  rw [subsetTensor, foldT]
  induction s.sort (· ≤ ·) with
  | nil => exact ⟨Iso.refl _⟩
  | cons i l ih =>
    obtain ⟨e⟩ := ih
    exact ⟨LineBundleTensor.moduleTensorMapIso (Iso.refl _) e ≪≫
      Scheme.Modules.moduleTensorIso _ _⟩

variable {K : Type} [Field K] (f : X ⟶ Spec (.of K))

theorem sum_subsetTensor (d : ℕ) (L : Fin d → X.Modules) :
    ∑ s : Finset (Fin d), (-1 : ℤ) ^ (Finset.univ \ s).card * chi f (subsetTensor L s) =
      mix f d L (structureModule X) := by
  rw [mix_eq_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  obtain ⟨e⟩ := nonempty_subsetTensor_iso L s
  rw [chi_congr e]

end SubsetTensor

end MathlibExt.AlgebraicGeometry.ModulesCohomology
