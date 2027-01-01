/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeModels
public import MathlibExt.Algebra.Homology.DGPolynomialCyclicComplex

/-!
# The polynomial coefficient filtration

Negative coefficient cutoffs give the zero submodule. For `n ≥ 0`, passing
from cutoff `n` to `n + 1` adds the summand for coefficient `n + 1`.
The differential on the top coefficient is the Hochschild differential.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory Limits Opposite HomologicalComplex
open MathlibExt.CategoryTheory.DGModelContracts
open DGCyclicMixedModels DGCyclicHodgeModels DGPolynomialCyclicComplex

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [CommRing k] {A : DGAlgebra k} {M : HochschildMixedModel A}
  {C : PolynomialCyclicModel M} (H : HodgeFiltrationModel C)
  {r p : ℤ} {m n : ℕ}

/-- The filtration term at the decreasing index `p`, with coefficient cutoff `-p`. -/
abbrev step (p : ℤ) := H.filtered.filtration.obj (op p)

/-- The specified inclusion at the decreasing index `p` into the polynomial complex. -/
abbrev into (p : ℤ) : step H p ⟶ C.complex :=
  H.filtered.filtration.ι.app (op p) ≫ H.baseIso.hom

/-- A term of the filtration with negative coefficient cutoff vanishes degreewise. -/
lemma step_vanish (hp : 0 < p) (r : ℤ) : IsZero ((step H p).X r) := by
  apply IsZero.of_iso _ (H.stepIso p r)
  rw [hodgeSubmodule, ite_eq_left (by omega)]
  exact ModuleCat.isZero_of_subsingleton _

/-- Membership in the image of the given inclusion is precisely membership
in the prescribed Hodge submodule after transport to cyclic coordinates. -/
lemma mem_into (p r : ℤ) (x : C.complex.X r) :
    x ∈ LinearMap.range ((into H p).f r).hom ↔
      (C.termIso r).hom.hom x ∈ hodgeSubmodule M r (-p) := by
  have e (y : (step H p).X r) :
      (C.termIso r).hom.hom (((into H p).f r).hom y) =
        ((H.stepIso p r).hom.hom y : hodgeSubmodule M r (-p)).val :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (H.inclusion_eq p r)) y
  constructor
  · rintro ⟨y, rfl⟩
    rw [e]
    exact Subtype.property _
  · intro hx
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (H.stepIso p r).hom).mp inferInstance
      (⟨_, hx⟩ : hodgeSubmodule M r (-p))
    refine ⟨y, (ModuleCat.mono_iff_injective (C.termIso r).hom).mp inferInstance ?_⟩
    change (C.termIso r).hom.hom _ = _
    rw [e]
    exact congrArg Subtype.val hy

variable (M)

private lemma include_mem {i : ℕ} (hi : i ≤ n) (x : CyclicSummand M r i) :
    includeCoefficient M r i x ∈ hodgeSubmodule M r n := by
  rw [hodgeSubmodule, ite_eq_right (by omega)]
  exact Submodule.mem_iSup_of_mem (⟨i, by omega⟩ : Fin ((n : ℤ).toNat + 1))
    (LinearMap.mem_range.mpr ⟨x, rfl⟩)

/-- Increasing a nonnegative cutoff enlarges the coefficient submodule. -/
lemma cutoff_mono (r : ℤ) (h : m ≤ n) :
    hodgeSubmodule M r m ≤ hodgeSubmodule M r n := by
  conv_lhs => rw [hodgeSubmodule, ite_eq_right (by omega)]
  refine iSup_le fun i ↦ ?_
  rintro _ ⟨x, rfl⟩
  exact include_mem M (by omega) x

/-- Each element lies in a finite step, and the cutoff may be chosen at least `m`. -/
lemma cutoff_exists (r : ℤ) (m : ℕ) (x : CyclicValues M r) :
    ∃ n : ℕ, m ≤ n ∧ x ∈ hodgeSubmodule M r n := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨m, le_rfl, Submodule.zero_mem _⟩
  | of i x => exact ⟨max m i, le_max_left _ _, include_mem M (le_max_right _ _) x⟩
  | add x y hx hy =>
    obtain ⟨a, ha, xa⟩ := hx
    obtain ⟨b, _, yb⟩ := hy
    exact ⟨max a b, ha.trans (le_max_left _ _),
      Submodule.add_mem _ (cutoff_mono M r (le_max_left _ _) xa)
        (cutoff_mono M r (le_max_right _ _) yb)⟩

/-- A coefficient at `n+1` which belongs to step `n` is zero. -/
lemma upper_zero (x : CyclicSummand M r (n + 1))
    (h : includeCoefficient M r (n + 1) x ∈ hodgeSubmodule M r n) : x = 0 := by
  let π := DirectSum.component k ℕ (CyclicSummand M r) (n + 1)
  have hπ : hodgeSubmodule M r n ≤ LinearMap.ker π := by
    rw [hodgeSubmodule, ite_eq_right (by omega)]
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨v, rfl⟩
    change π (DirectSum.lof k ℕ (CyclicSummand M r) i.val v) = 0
    unfold π
    rw [DirectSum.component.of, dite_eq_right (by omega)]
  exact (DirectSum.component.lof_self k (n + 1) x).symm.trans (hπ h)

/-- An element in step `n+1` splits into an element in step `n` and one last coefficient. -/
lemma cutoff_split (x : CyclicValues M r) (h : x ∈ hodgeSubmodule M r ↑(n + 1)) :
    ∃ y ∈ hodgeSubmodule M r n, ∃ z, y + includeCoefficient M r (n + 1) z = x := by
  have e : hodgeSubmodule M r ↑(n + 1) ≤ hodgeSubmodule M r n ⊔
      LinearMap.range (includeCoefficient M r (n + 1)) := by
    conv_lhs => rw [hodgeSubmodule, ite_eq_right (by omega)]
    refine iSup_le fun i ↦ ?_
    by_cases hi : i.val = n + 1
    · rw [hi]
      exact le_sup_right
    · refine le_trans ?_ le_sup_left
      rintro _ ⟨z, rfl⟩
      exact include_mem M (by omega) z
  obtain ⟨y, hy, _, ⟨z, rfl⟩, e⟩ := Submodule.mem_sup.mp (e h)
  exact ⟨y, hy, z, e⟩

/-- The Connes term of a single coefficient at `n+1` lies in step `n`. -/
lemma connes_mem (z : CyclicSummand M r (n + 1)) :
    DGCyclicHodgeModels.connesBlock M r (n + 1) z ∈ hodgeSubmodule M (r + 1) n := by
  rw [connesBlock_succ_apply]
  exact include_mem M le_rfl _

/-- The polynomial differential preserves each nonnegative cutoff. -/
lemma cutoff_d {x : CyclicValues M r} (hx : x ∈ hodgeSubmodule M r n) :
    cyclicDifferential M r x ∈ hodgeSubmodule M (r + 1) n := by
  suffices e : hodgeSubmodule M r n ≤
      (hodgeSubmodule M (r + 1) n).comap (cyclicDifferential M r) from e hx
  conv_lhs => rw [hodgeSubmodule, ite_eq_right (by omega)]
  refine iSup_le fun i ↦ ?_
  rintro _ ⟨z, rfl⟩
  rw [Submodule.mem_comap, cyclicDifferential_includeCoefficient, internalBlock_apply]
  refine Submodule.add_mem _ (include_mem M (by omega) _) ?_
  generalize hi : i.val = l at z ⊢
  cases l with
  | zero => rw [connesBlock_zero_apply]; exact Submodule.zero_mem _
  | succ l => exact cutoff_mono M _ (by omega : l ≤ n) (connes_mem M z)

variable {M}

/-- If the differential drops to the preceding step, the last coefficient
is closed in the given Hochschild complex. -/
lemma closed_last (y : CyclicValues M r) (hy : y ∈ hodgeSubmodule M r n)
    (z : CyclicSummand M r (n + 1))
    (h : cyclicDifferential M r (y + includeCoefficient M r (n + 1) z) ∈
      hodgeSubmodule M (r + 1) n) :
    (M.total.complex.d (r + 2 * ↑(n + 1)) (r + 1 + 2 * ↑(n + 1))).hom z = 0 := by
  rw [map_add, cyclicDifferential_includeCoefficient, internalBlock_apply] at h
  have e := (Submodule.add_mem_iff_right _ (cutoff_d M hy)).mp h
  exact upper_zero M _ ((Submodule.add_mem_iff_left _ (connes_mem M z)).mp e)

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
