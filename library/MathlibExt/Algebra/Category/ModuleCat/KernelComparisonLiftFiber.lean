/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.KernelComparisonConnectingReadout
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# The affine fiber of a comparison representative lift

Once a kernel representative has one lift through the mapped first comparison, its complete
fiber is equivalent to the first kernel in the six-term sequence. The chart uses the native
module-kernel isomorphism. It translates by the chosen lift and records the resulting difference.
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

local notation "a" => G.map (kernelComparison f F)
local notation "b" => kernelComparison (F.map f) G

/-- The translated kernel chart parametrizes the entire fiber of a chosen representative lift. -/
def kernelComparisonLiftFiberEquiv (k : kernel b) (m₀ : G.obj (F.obj (kernel f)))
    (hm₀ : a m₀ = (kernel.ι b) k) :
    {m : G.obj (F.obj (kernel f)) // a m = (kernel.ι b) k} ≃ kernel a where
  toFun m := (ModuleCat.kernelIsoKer a).inv
    ⟨m.val - m₀, by rw [LinearMap.mem_ker, map_sub, m.property, hm₀, sub_self]⟩
  invFun n := ⟨(kernel.ι a) n + m₀, by
    rw [map_add, hm₀]
    have h : a ((kernel.ι a) n) = 0 := by
      exact congrArg (fun q => q n) (kernel.condition a)
    rw [h, zero_add]⟩
  left_inv m := by
    apply Subtype.ext
    have h := congrArg (fun q => q
      (⟨m.val - m₀, by rw [LinearMap.mem_ker, map_sub, m.property, hm₀, sub_self]⟩ :
        a.hom.ker)) (ModuleCat.kernelIsoKer_inv_kernel_ι a)
    change (kernel.ι a) ((ModuleCat.kernelIsoKer a).inv _) + m₀ = m.val
    rw [h, sub_add_cancel]
  right_inv n := by
    have hι : Function.Injective (kernel.ι a).hom :=
      (ModuleCat.mono_iff_injective (kernel.ι a)).1 inferInstance
    apply hι
    have h := congrArg (fun q => q
      (⟨(kernel.ι a) n + m₀ - m₀, by
        rw [LinearMap.mem_ker, map_sub, map_add, hm₀]
        have hn : a ((kernel.ι a) n) = 0 :=
          congrArg (fun q => q n) (kernel.condition a)
        rw [hn, zero_add, sub_self]⟩ : a.hom.ker))
      (ModuleCat.kernelIsoKer_inv_kernel_ι a)
    change (kernel.ι a) ((ModuleCat.kernelIsoKer a).inv _) = (kernel.ι a) n
    rw [h, add_sub_cancel_right]

/-- In the kernel chart, a representative lift is measured by its difference from the base lift. -/
theorem kernelComparisonLiftFiberEquiv_ι (k : kernel b) (m₀ : G.obj (F.obj (kernel f)))
    (hm₀ : a m₀ = (kernel.ι b) k)
    (m : {m : G.obj (F.obj (kernel f)) // a m = (kernel.ι b) k}) :
    (kernel.ι a) (F.kernelComparisonLiftFiberEquiv G f k m₀ hm₀ m) = m.val - m₀ := by
  exact congrArg (fun q => q
    (⟨m.val - m₀, by rw [LinearMap.mem_ker, map_sub, m.property, hm₀, sub_self]⟩ :
      a.hom.ker)) (ModuleCat.kernelIsoKer_inv_kernel_ι a)

/-- The inverse kernel chart adds the base lift to the kernel inclusion. -/
theorem kernelComparisonLiftFiberEquiv_symm_val (k : kernel b)
    (m₀ : G.obj (F.obj (kernel f))) (hm₀ : a m₀ = (kernel.ι b) k) (n : kernel a) :
    ((F.kernelComparisonLiftFiberEquiv G f k m₀ hm₀).symm n).val =
      (kernel.ι a) n + m₀ := rfl

/-- The chosen lift is the origin of its kernel chart. -/
theorem kernelComparisonLiftFiberEquiv_base (k : kernel b)
    (m₀ : G.obj (F.obj (kernel f))) (hm₀ : a m₀ = (kernel.ι b) k) :
    F.kernelComparisonLiftFiberEquiv G f k m₀ hm₀ ⟨m₀, hm₀⟩ = 0 := by
  apply (ModuleCat.mono_iff_injective (kernel.ι a)).1 inferInstance
  rw [F.kernelComparisonLiftFiberEquiv_ι, sub_self]
  simp only [map_zero]

variable [PreservesColimit (parallelPair (kernelComparison f F) 0) G]

/-- A zero connecting class has a nonempty representative fiber. -/
theorem kernelComparisonLiftFiber_nonempty_iff (k : kernel b) :
    Nonempty {m : G.obj (F.obj (kernel f)) // a m = (kernel.ι b) k} ↔
      F.kernelComparisonConnectingMap G f k = 0 := by
  rw [F.kernelComparisonConnectingMap_eq_zero_iff_exists]
  exact ⟨fun ⟨m⟩ => ⟨m.val, m.property⟩, fun ⟨m, hm⟩ => ⟨⟨m, hm⟩⟩⟩

end CategoryTheory.Functor
