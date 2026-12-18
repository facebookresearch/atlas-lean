/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleNativeCycleChartCharacteristics
public import MathlibExt.Algebra.Homology.OriginalDoubleKernelCokernelBoundary

/-!
# Actual original split-row formula for the native kernel-to-cokernel boundary

The original source-row section and target-row retraction give an
actual primitive lift of a kernel element through the original coefficient
diagram. The native double-row connecting primitive and exact cycle-chart
characteristics identify the actual boundary with its original quotient
formula. No desired boundary formula or lift equality is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S₀ S₁ : ShortComplex C}

/-- **Actual split-row primitive on the original endpoint kernel.**
Local data: $C$ is abelian with independent universes, $\psi:S_0\to S_1$ is an original row map,
and each named $s_0,t_0,s_1,t_1$ is an actual splitting of its corresponding original row.
Write $f_i=\psi.\tau_i$, $\iota_3:\operatorname{ker}f_3\to S_0.X_3$ and
$\pi_1:S_1.X_1\to\operatorname{coker}f_1$. The actual boundary is the native double-row connecting
map through its constructed homology charts.

Fix abelian $C$, original short complexes $S_0,S_1$, actual $\psi:S_0\to S_1$
and splittings $s_0,s_1$ of the two original rows.
For $f_i=\psi.\tau_i$ and $\iota_3:\operatorname{ker}f_3\to S_0.X_3$,
put $a=\iota_3;s_0.s;f_2$. Then $a;S_1.g=0$ and
$(a;s_1.r);S_1.f=a$, derived from original diagram commutation and splitting identities.

Source: derived here.
-/
theorem originalSplitKernelPrimitive (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting) :
    (kernel.ι ψ.τ₃ ≫ s₀.s ≫ ψ.τ₂) ≫ S₁.g = 0 ∧
      ((kernel.ι ψ.τ₃ ≫ s₀.s ≫ ψ.τ₂) ≫ s₁.r) ≫ S₁.f =
        kernel.ι ψ.τ₃ ≫ s₀.s ≫ ψ.τ₂ := by
  let a := kernel.ι ψ.τ₃ ≫ s₀.s ≫ ψ.τ₂
  have ha : a ≫ S₁.g = 0 := by
    simp only [a, Category.assoc, ψ.comm₂₃, s₀.s_g_assoc,
      kernel.condition, kernel.condition_assoc, Category.id_comp, zero_comp]
  constructor
  · exact ha
  · change (a ≫ s₁.r) ≫ S₁.f = a
    rw [Category.assoc, s₁.r_f, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, ha, zero_comp, sub_zero]

/-- **Actual native double-row boundary has its original split-row quotient formula.**
Local data: $C$ is abelian with independent universes, $\psi:S_0\to S_1$ is an original row map,
and each named $s_0,t_0,s_1,t_1$ is an actual splitting of its corresponding original row.
Write $f_i=\psi.\tau_i$, $\iota_3:\operatorname{ker}f_3\to S_0.X_3$ and
$\pi_1:S_1.X_1\to\operatorname{coker}f_1$. The actual boundary is the native double-row connecting
map through its constructed homology charts.

Fix $C,S_0,S_1,\psi,s_0,s_1,f_i,\iota_3$ as above.
For the constructed native boundary with the two splitting-earned short exactness proofs,
$\partial_\psi=\iota_3;s_0.s;f_2;s_1.r;\pi_{f_1}$.
The primitive follows from the original row splittings; native connecting-map and
cycle-chart characteristics prove the equality, not an expected outcome premise.

Source: derived here.
-/
theorem originalDoubleKernelCokernelBoundary_split_formula (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting) :
    originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact =
      kernel.ι ψ.τ₃ ≫ s₀.s ≫ ψ.τ₂ ≫ s₁.r ≫ cokernel.π ψ.τ₁ := by
  let S := originalDoubleShortComplexOfHom ψ
  let hS := originalDoubleShortComplexOfHom_shortExact ψ s₀.shortExact s₁.shortExact
  let a := kernel.ι ψ.τ₃ ≫ s₀.s ≫ ψ.τ₂
  let b := a ≫ s₁.r
  let x₃ := kernel.ι ψ.τ₃ ≫ (doubleXIso₀ ψ.τ₃
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).inv
  let x₂ := kernel.ι ψ.τ₃ ≫ s₀.s ≫ (doubleXIso₀ ψ.τ₂
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).inv
  let x₁ := b ≫ (doubleXIso₁ ψ.τ₁
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).inv
  have hx₃ : x₃ ≫ S.X₃.d 0 1 = 0 := by
    rw [double_d ψ.τ₃ _ (by decide)]
    simp only [x₃, Category.assoc, Iso.inv_hom_id_assoc, kernel.condition_assoc, zero_comp]
  have hx₂ : x₂ ≫ S.g.f 0 = x₃ := by
    change x₂ ≫ (doubleOriginalArrowMap S₀.g S₁.g ψ.comm₂₃).f 0 = x₃
    rw [doubleOriginalArrowMap_zero]
    simp only [x₂, x₃, Category.assoc, Iso.inv_hom_id_assoc, s₀.s_g_assoc]
  have hx₁ : x₁ ≫ S.f.f 1 = x₂ ≫ S.X₂.d 0 1 := by
    have hb : b ≫ S₁.f = a := (originalSplitKernelPrimitive ψ s₀ s₁).2
    change x₁ ≫ (doubleOriginalArrowMap S₀.f S₁.f ψ.comm₁₂).f 1 =
      x₂ ≫ (double ψ.τ₂ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).d 0 1
    rw [doubleOriginalArrowMap_one, double_d ψ.τ₂ _ (by decide)]
    simpa only [x₁, x₂, a, b, Category.assoc, Iso.inv_hom_id_assoc] using
      congrArg (fun q => q ≫ (doubleXIso₁ ψ.τ₂
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).inv) hb
  have hδ := hS.δ_eq (0 : ℤ) 1
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) x₃ hx₃ x₂ hx₂ x₁ hx₁
    (2 : ℤ) (show (ComplexShape.up ℤ).next (1 : ℤ) = 2 from rfl)
  let δ := hS.δ (0 : ℤ) 1 (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
  have hx₁Cycle : x₁ ≫ S.X₁.d 1 2 = 0 := by
    rw [double_d_eq_zero₀ ψ.τ₁ _ 1 2 (by decide), comp_zero]
  have hkPost :
      (S.X₃.liftCycles x₃ 1 (by rfl) hx₃ ≫ S.X₃.homologyπ 0) ≫ δ =
        (doubleHomologyZeroKernel ψ.τ₃).inv ≫ δ := by
    simpa only [S, originalDoubleShortComplexOfHom, x₃] using
      congrArg (fun q => q ≫ δ) (doubleNativeKernelCycle_chart (f := ψ.τ₃))
  have hclasses :
      (doubleHomologyZeroKernel ψ.τ₃).inv ≫
          hS.δ (0 : ℤ) 1 (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) =
        b ≫ doubleCochainClass ψ.τ₁ := by
    calc
      _ = (S.X₃.liftCycles x₃ 1 (by rfl) hx₃ ≫ S.X₃.homologyπ 0) ≫ δ := hkPost.symm
      _ = S.X₁.liftCycles x₁ 2 (by rfl) hx₁Cycle ≫ S.X₁.homologyπ 1 := by
        simpa only [δ, Category.assoc] using hδ
      _ = _ := by
        simpa only [S, originalDoubleShortComplexOfHom, x₁] using
          doubleNativeCokernelCycle_chart (f := ψ.τ₁) b
  have h := congrArg (fun q => q ≫ (doubleHomologyOneCokernel ψ.τ₁).hom) hclasses
  simpa only [originalDoubleKernelCokernelBoundary, Category.assoc,
    doubleCochainClass_projection, a, b] using h

end HomologicalComplex
