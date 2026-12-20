/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonSixTermNaturality
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Representatives of the comparison connecting class

In a module-valued target, the connecting class of `k ∈ kernel b` is the negative image of its
kernel inclusion under the mapped first-cokernel projection. It vanishes exactly when that
included element has a preimage under `G.map κ`. This is the element form of the six-term
obstruction; the defining cokernel preservation supplies the exact mapped quotient row.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD uR uE

namespace CategoryTheory.Functor

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {R : Type uR} [CommRing R]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ ModuleCat.{uE} R) [G.Additive]
  {X Y : C} (f : X ⟶ Y)

local notation "κ" => kernelComparison f F
local notation "a" => G.map κ
local notation "b" => kernelComparison (F.map f) G
local notation "δ" => F.kernelComparisonConnectingMap G f

/-- The connecting class reads the negative projected kernel representative. -/
theorem kernelComparisonConnectingMap_apply (k : kernel b) :
    δ k = -(G.map (cokernel.π κ)) ((kernel.ι b) k) := by
  change (G.map (cokernel.π κ)) (-((kernel.ι b) k)) = _
  exact map_neg (G.map (cokernel.π κ)).hom _

/-- A connecting class is zero exactly when its projected representative is zero. -/
theorem kernelComparisonConnectingMap_apply_eq_zero (k : kernel b) :
    δ k = 0 ↔ (G.map (cokernel.π κ)) ((kernel.ι b) k) = 0 := by
  rw [F.kernelComparisonConnectingMap_apply, neg_eq_zero]

variable [PreservesColimit (parallelPair κ 0) G]

/-- The connecting class vanishes exactly when its kernel representative lifts through `a`. -/
theorem kernelComparisonConnectingMap_eq_zero_iff_exists (k : kernel b) :
    δ k = 0 ↔ ∃ m : G.obj (F.obj (kernel f)), a m = (kernel.ι b) k := by
  let T := (ShortComplex.cokernelSequence κ).map G
  have hT : T.Exact :=
    (ShortComplex.cokernelSequence_exact κ).map_of_epi_of_preservesCokernel G
      inferInstance inferInstance
  have he : Function.Exact T.f.hom T.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).1 hT
  rw [F.kernelComparisonConnectingMap_apply_eq_zero]
  exact he ((kernel.ι b) k)

/-- Nonvanishing of the connecting class is the failure of every representative lift. -/
theorem kernelComparisonConnectingMap_ne_zero_iff_no_lift (k : kernel b) :
    δ k ≠ 0 ↔ ¬∃ m : G.obj (F.obj (kernel f)), a m = (kernel.ι b) k :=
  not_congr (F.kernelComparisonConnectingMap_eq_zero_iff_exists G f k)

/-- Two lifts of one kernel representative differ by an element killed by `a`. -/
theorem kernelComparisonLift_difference (k : kernel b)
    (m m' : G.obj (F.obj (kernel f)))
    (hm : a m = (kernel.ι b) k) (hm' : a m' = (kernel.ι b) k) : a (m - m') = 0 := by
  rw [map_sub, hm, hm', sub_self]

/-- Adding an element killed by `a` preserves a representative lift. -/
theorem kernelComparisonLift_add (k : kernel b)
    (m n : G.obj (F.obj (kernel f))) (hm : a m = (kernel.ι b) k) (hn : a n = 0) :
    a (m + n) = (kernel.ι b) k := by
  rw [map_add, hm, hn, add_zero]

/-- All connecting classes vanish exactly when every kernel representative has a lift. -/
theorem kernelComparisonConnectingMap_zero_iff_all_lift :
    δ = 0 ↔ ∀ k : kernel b, ∃ m : G.obj (F.obj (kernel f)), a m = (kernel.ι b) k := by
  constructor
  · intro h k
    apply (F.kernelComparisonConnectingMap_eq_zero_iff_exists G f k).1
    rw [h]
    rfl
  · intro h
    apply ModuleCat.hom_ext
    ext k
    exact (F.kernelComparisonConnectingMap_eq_zero_iff_exists G f k).2 (h k)

end CategoryTheory.Functor
