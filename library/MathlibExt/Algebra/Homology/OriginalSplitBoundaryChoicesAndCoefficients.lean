/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalSplitRowBoundaryFormula
public import MathlibExt.Algebra.Homology.OriginalDoubleBoundaryNaturality

/-!
# Actual original split-boundary choice and coefficient coherence

Different actual splittings of the two original rows give the same
native kernel-to-cokernel boundary formula. The differences of original
section and retraction primitives are killed at the actual quotient.
Arbitrary coefficient-diagram maps retain the computed formulas even
when they do not preserve the chosen splittings.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S₀ S₁ T₀ T₁ : ShortComplex C}

/-- **The actual original split-boundary quotient formula is independent of both splitting
choices.**
Local data: $C$ is abelian with independent universes, $\psi:S_0\to S_1$ is an original row map,
and each named $s_0,t_0,s_1,t_1$ is an actual splitting of its corresponding original row.
Write $f_i=\psi.\tau_i$, $\iota_3:\operatorname{ker}f_3\to S_0.X_3$ and
$\pi_1:S_1.X_1\to\operatorname{coker}f_1$. The actual boundary is the native double-row connecting
map through its constructed homology charts.

Fix abelian $C$, original $\psi:S_0\to S_1$ and two splittings of each actual row.
The original maps satisfy
$\iota_3;s_0.s;\psi_2;s_1.r;\pi_1=\iota_3;t_0.s;\psi_2;t_1.r;\pi_1$.
Both are the actual native boundary; equality of the raw primitives is not assumed.

Source: derived here.
-/
theorem originalSplitBoundary_formula_choice (ψ : S₀ ⟶ S₁)
    (s₀ t₀ : S₀.Splitting) (s₁ t₁ : S₁.Splitting) :
    kernel.ι ψ.τ₃ ≫ s₀.s ≫ ψ.τ₂ ≫ s₁.r ≫ cokernel.π ψ.τ₁ =
      kernel.ι ψ.τ₃ ≫ t₀.s ≫ ψ.τ₂ ≫ t₁.r ≫ cokernel.π ψ.τ₁ := by
  calc
    _ = originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact :=
      (originalDoubleKernelCokernelBoundary_split_formula ψ s₀ s₁).symm
    _ = originalDoubleKernelCokernelBoundary ψ t₀.shortExact t₁.shortExact := rfl
    _ = _ := originalDoubleKernelCokernelBoundary_split_formula ψ t₀ t₁

/-- **Actual original source-section primitive differences vanish at the boundary quotient.**
Local data: $C$ is abelian with independent universes, $\psi:S_0\to S_1$ is an original row map,
and each named $s_0,t_0,s_1,t_1$ is an actual splitting of its corresponding original row.
Write $f_i=\psi.\tau_i$, $\iota_3:\operatorname{ker}f_3\to S_0.X_3$ and
$\pi_1:S_1.X_1\to\operatorname{coker}f_1$. The actual boundary is the native double-row connecting
map through its constructed homology charts.

Fix $C,\psi$ as above, two source splittings $s_0,t_0$ and an actual target splitting $s_1$.
The signed original difference satisfies
$\iota_3;(s_0.s-t_0.s);\psi_2;s_1.r;\pi_1=0$.
This is a quotient identity, preserving both original primitive choices.

Source: derived here.
-/
theorem originalSplitBoundary_source_choice_difference (ψ : S₀ ⟶ S₁)
    (s₀ t₀ : S₀.Splitting) (s₁ : S₁.Splitting) :
    kernel.ι ψ.τ₃ ≫ (s₀.s - t₀.s) ≫ ψ.τ₂ ≫ s₁.r ≫ cokernel.π ψ.τ₁ = 0 := by
  have h := sub_eq_zero.mpr (originalSplitBoundary_formula_choice ψ s₀ t₀ s₁ s₁)
  simpa only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc] using h

/-- **Actual original target-retraction primitive differences vanish at the boundary quotient.**
Local data: $C$ is abelian with independent universes, $\psi:S_0\to S_1$ is an original row map,
and each named $s_0,t_0,s_1,t_1$ is an actual splitting of its corresponding original row.
Write $f_i=\psi.\tau_i$, $\iota_3:\operatorname{ker}f_3\to S_0.X_3$ and
$\pi_1:S_1.X_1\to\operatorname{coker}f_1$. The actual boundary is the native double-row connecting
map through its constructed homology charts.

Fix $C,\psi$ as above, source splitting $s_0$ and two actual target splittings $s_1,t_1$.
The signed original difference satisfies
$\iota_3;s_0.s;\psi_2;(s_1.r-t_1.r);\pi_1=0$.

Source: derived here.
-/
theorem originalSplitBoundary_target_choice_difference (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ t₁ : S₁.Splitting) :
    kernel.ι ψ.τ₃ ≫ s₀.s ≫ ψ.τ₂ ≫ (s₁.r - t₁.r) ≫ cokernel.π ψ.τ₁ = 0 := by
  have h := sub_eq_zero.mpr (originalSplitBoundary_formula_choice ψ s₀ s₀ s₁ t₁)
  simpa only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc] using h

/-- **Arbitrary original coefficient diagrams retain split-boundary formulas without preserving
splittings.**
Local data: $C$ is abelian with independent universes, $\psi:S_0\to S_1$ is an original row map,
and each named $s_0,t_0,s_1,t_1$ is an actual splitting of its corresponding original row.
Write $f_i=\psi.\tau_i$, $\iota_3:\operatorname{ker}f_3\to S_0.X_3$ and
$\pi_1:S_1.X_1\to\operatorname{coker}f_1$. The actual boundary is the native double-row connecting
map through its constructed homology charts.

Fix $C$, original diagrams $\psi:S_0\to S_1$, $\phi:T_0\to T_1$, row maps
$\alpha:S_0\to T_0$, $\beta:S_1\to T_1$ with $\psi;\beta=\alpha;\phi$,
and arbitrary actual splittings of all four rows.
The computed source boundary followed by the native component-one cokernel map
equals the native component-three kernel map followed by the computed target boundary.
No condition requires $\alpha,\beta$ to carry the chosen row splittings.

Source: derived here.
-/
theorem originalSplitBoundary_formula_coefficient (ψ : S₀ ⟶ S₁) (φ : T₀ ⟶ T₁)
    (α : S₀ ⟶ T₀) (β : S₁ ⟶ T₁) (w : ψ ≫ β = α ≫ φ)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting)
    (t₀ : T₀.Splitting) (t₁ : T₁.Splitting) :
    (kernel.ι ψ.τ₃ ≫ s₀.s ≫ ψ.τ₂ ≫ s₁.r ≫ cokernel.π ψ.τ₁) ≫
        cokernel.map ψ.τ₁ φ.τ₁ α.τ₁ β.τ₁
          (by simpa only [ShortComplex.comp_τ₁] using
            congrArg (fun q : S₀ ⟶ T₁ => q.τ₁) w) =
      kernel.map ψ.τ₃ φ.τ₃ α.τ₃ β.τ₃
          (by simpa only [ShortComplex.comp_τ₃] using
            congrArg (fun q : S₀ ⟶ T₁ => q.τ₃) w) ≫
        (kernel.ι φ.τ₃ ≫ t₀.s ≫ φ.τ₂ ≫ t₁.r ≫ cokernel.π φ.τ₁) := by
  have h := originalDoubleKernelCokernelBoundary_naturality α β w
    s₀.shortExact s₁.shortExact t₀.shortExact t₁.shortExact
  simpa only [originalDoubleKernelCokernelBoundary_split_formula] using h

end HomologicalComplex
