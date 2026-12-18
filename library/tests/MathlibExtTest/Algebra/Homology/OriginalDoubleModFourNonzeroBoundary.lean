/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalDoubleKernelCokernelOuterExact
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Genuine nonzero native kernel-to-cokernel boundary over mod four

The original short exact row Z/2 → Z/4 → Z/2 has inclusion by two
and reduction. Its vertical coefficient diagram is (0,2,0).
The actual native double-row boundary ker(0) → coker(0) is an Iso:
the preceding kernel map and following cokernel map are actually zero,
so native exactness gives mono and epi. Its source has a genuine
nonzero mod-two identity, proving that the constructed boundary is nonzero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace OriginalDoubleModFourNonzeroBoundary

/-- **Original mod-two integer-module endpoint.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

In $C=\operatorname{ModuleCat}_{\mathbb Z}$, let $A=\mathbb Z/2$.

Source: derived here.
-/
def A : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

/-- **Original mod-four integer-module middle object.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

In the same category, let $B=\mathbb Z/4$.

Source: derived here.
-/
def B : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)

/-- **Original finite additive inclusion into mod four.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

For $x\in\mathbb Z/2$, the actual additive map is $x\mapsto2x.val$ in $\mathbb Z/4$.
Its additive law is checked on the original finite endpoints.

Source: derived here.
-/
def inclusionAdd : ZMod 2 →+ ZMod 4 where
  toFun x := 2 * (x.val : ZMod 4)
  map_zero' := by norm_num
  map_add' x y := by fin_cases x <;> fin_cases y <;> norm_num

/-- **Original finite additive reduction to mod two.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

For $x\in\mathbb Z/4$, the actual additive map is $x\mapsto x.val$ in $\mathbb Z/2$.
Its additive law is checked on the original finite middle object.

Source: derived here.
-/
def reductionAdd : ZMod 4 →+ ZMod 2 where
  toFun x := (x.val : ZMod 2)
  map_zero' := by norm_num
  map_add' x y := by fin_cases x <;> fin_cases y <;> norm_num

/-- **Actual original inclusion by two.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

For $A=\mathbb Z/2$, $B=\mathbb Z/4$, the native map $i:A\to B$ sends $\bar1$ to $\bar2$.

Source: derived here.
-/
def i : A ⟶ B := ModuleCat.ofHom inclusionAdd.toIntLinearMap

/-- **Actual original reduction map.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

For the same objects, the native map $r:B\to A$ is reduction modulo two.

Source: derived here.
-/
def r : B ⟶ A := ModuleCat.ofHom reductionAdd.toIntLinearMap

/-- **Original inclusion and reduction have zero composite.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

The actual map $i;r:A\to A$ is zero, checked on the two original endpoint elements.

Source: derived here.
-/
theorem i_r_zero : i ≫ r = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x <;> norm_num [i, r, inclusionAdd, reductionAdd]

/-- **Original finite inclusion/reduction row is functionally exact.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

For $A,B,i,r$ as above, every original element killed by $r$ is $i(0)$ or $i(1)$;
the actual range of $i$ is the kernel of $r$.

Source: derived here.
-/
theorem i_r_exact : Function.Exact i.hom r.hom := by
  intro y
  constructor
  · intro hy
    fin_cases y
    · exact ⟨0, by norm_num [i, inclusionAdd]⟩
    · norm_num [r, reductionAdd] at hy
    · exact ⟨1, by norm_num [i, inclusionAdd]⟩
    · norm_num [r, reductionAdd] at hy
  · rintro ⟨x, rfl⟩
    fin_cases x <;> norm_num [i, r, inclusionAdd, reductionAdd]

/-- **The actual original inclusion is injective and reduction is surjective.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

The original two-element inclusion is injective, and the actual four-element reduction
hits both original endpoint values.

Source: derived here.
-/
theorem i_injective_r_surjective : Function.Injective i.hom ∧ Function.Surjective r.hom := by
  constructor
  · intro x y h
    fin_cases x <;> fin_cases y <;> norm_num [i, inclusionAdd] at h ⊢
  · intro y
    fin_cases y
    · exact ⟨0, by norm_num [r, reductionAdd]⟩
    · exact ⟨1, by norm_num [r, reductionAdd]⟩

/-- **Actual original finite short complex.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

The native short complex is $S=[A\xrightarrow i B\xrightarrow r A]$ with its proved zero composite.

Source: derived here.
-/
def S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk i r i_r_zero

/-- **The actual original finite row is short exact.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

The functional exactness and injectivity/surjectivity of the original native maps give
actual native short exactness of $S$, without assuming a desired connecting-map result.

Source: derived here.
-/
theorem S_shortExact : S.ShortExact := by
  letI : Mono i := ConcreteCategory.mono_of_injective i i_injective_r_surjective.1
  letI : Epi r := ConcreteCategory.epi_of_surjective r i_injective_r_surjective.2
  exact ShortComplex.ShortExact.mk'
    (S.exact_of_f_is_kernel
      (ModuleCat.isLimitKernelFork i r i_r_exact i_injective_r_surjective.1))
    inferInstance inferInstance

/-- **Actual vertical multiplication-by-two middle coefficient.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

For $B=\mathbb Z/4$, put $b=2\cdot1_B$.

Source: derived here.
-/
def b : B ⟶ B := (2 : ℕ) • 𝟙 B

/-- **Actual original coefficient diagram has components $(0,2,0)$.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

For the original short exact row $S$, the native map $\psi:S\to S$ has
endpoint coefficients zero and middle coefficient $b$. Both original squares hold.

Source: derived here.
-/
def ψ : S ⟶ S :=
  ShortComplex.homMk 0 b 0 (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    fin_cases x <;> norm_num [S, i, b, inclusionAdd])
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      fin_cases x <;> norm_num [S, r, b, reductionAdd])

/-- **Actual native double-row kernel-to-cokernel boundary.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

The original diagram $\psi$ and two actual short exactness proofs construct
$\partial:\operatorname{ker}(0:A\to A)\to\operatorname{coker}(0:A\to A)$.

Source: derived here.
-/
def boundary : kernel (0 : A ⟶ A) ⟶ cokernel (0 : A ⟶ A) :=
  originalDoubleKernelCokernelBoundary ψ S_shortExact S_shortExact

/-- **The original kernel map preceding the actual boundary is zero.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

For $\psi=(0,b,0)$, the native map $\operatorname{ker}(b)\to\operatorname{ker}(0)$
induced by the original reduction is zero: every element killed by $b$ reduces to zero.

Source: derived here.
-/
theorem kernel_r_zero : kernel.map b (0 : A ⟶ A) r r ψ.comm₂₃ = 0 := by
  apply (cancel_mono (kernel.ι (0 : A ⟶ A))).1
  simp only [kernel.map, kernel.lift_ι, zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hy := congrArg (fun q => q.hom x) (kernel.condition b)
  have h2 : b.hom ((kernel.ι b).hom x) = 0 := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using hy
  generalize (kernel.ι b).hom x = y at h2 ⊢
  fin_cases y <;> norm_num [b, r, reductionAdd] at h2 ⊢

/-- **The original cokernel map following the actual boundary is zero.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

The native map $\operatorname{coker}(0)\to\operatorname{coker}(b)$ induced by $i$ is zero:
the actual value $i(1)=2$ is a boundary of $b$.

Source: derived here.
-/
theorem cokernel_i_zero : cokernel.map (0 : A ⟶ A) b i i ψ.comm₁₂ = 0 := by
  apply (cancel_epi (cokernel.π (0 : A ⟶ A))).1
  simp only [cokernel.map, cokernel.π_desc, comp_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hb := congrArg (fun q => q.hom (1 : ZMod 4)) (cokernel.condition b)
  have h2 : (cokernel.π b).hom (2 : ZMod 4) = 0 := by
    simpa only [b, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.nsmul_apply,
      LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using hb
  fin_cases x
  · simp only [i, inclusionAdd, ModuleCat.hom_comp, LinearMap.comp_apply, map_zero]
  · simpa only [i, inclusionAdd, ModuleCat.hom_comp, LinearMap.comp_apply] using h2

/-- **The actual original finite boundary is monic and epic.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

Native exactness at its kernel and cokernel endpoints, together with the two proved zero
outer maps, gives actual monicity and epicity of $\partial$.

Source: derived here.
-/
theorem boundary_mono_epi : Mono boundary ∧ Epi boundary := by
  have hK := originalKernelDoubleBoundary_exact ψ S_shortExact S_shortExact
  have hL := originalDoubleBoundaryCokernel_exact ψ S_shortExact S_shortExact
  constructor
  · exact hK.mono_g kernel_r_zero
  · exact hL.epi_f cokernel_i_zero

/-- **The actual finite native boundary is an Iso.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

For the original diagram $\psi=(0,2,0)$, the boundary $\partial$ is an Iso in integer modules,
earned from the two native exactness endpoints and the proved zero outer maps.

Source: derived here.
-/
theorem boundary_isIso : IsIso boundary := by
  letI : Mono boundary := boundary_mono_epi.1
  letI : Epi boundary := boundary_mono_epi.2
  exact isIso_of_mono_of_epi boundary

/-- **The actual original native boundary is nonzero.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $A=\mathbb Z/2$, $B=\mathbb
Z/4$.
The original row is $S=[A\xrightarrow{i}B\xrightarrow{r}A]$, with $i(1)=2$ and $r$ reduction.
The actual vertical diagram is $\psi=(0,2,0)$ and $\partial$ is its constructed native
kernel/cokernel boundary.

The original source kernel is isomorphic to the genuine nonzero mod-two object.
Since $\partial$ is an actual Iso, equality $\partial=0$ would force the native identity
of $\mathbb Z/2$ to be zero, contradicting its value at $\bar1$.

Source: derived here.
-/
theorem boundary_nonzero : boundary ≠ 0 := by
  intro hz
  letI : IsIso boundary := boundary_isIso
  have hId : 𝟙 (kernel (0 : A ⟶ A)) = 0 := by
    rw [← (asIso boundary).hom_inv_id, hz, zero_comp]
  let e : kernel (0 : A ⟶ A) ≅ A := kernelZeroIsoSource
  have hA := congrArg (fun q => e.inv ≫ q ≫ e.hom) hId
  have hIdA : (𝟙 A : A ⟶ A) = 0 := by
    simpa only [Category.id_comp, Category.comp_id, Iso.inv_hom_id,
      comp_zero, zero_comp] using hA
  have h := congrArg (fun q => q.hom (1 : ZMod 2)) hIdA
  norm_num [ModuleCat.hom_id, ModuleCat.hom_zero] at h

end OriginalDoubleModFourNonzeroBoundary
