/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleKernelHomologyChart
public import MathlibExt.Algebra.Homology.DoubleCokernelNativeReaders

/-!
# Actual native kernel-chart naturality of arbitrary two-term cochain maps

The original-object readers of a native double-map induce its actual
kernel map. Native kernel homology map data and the two term diagram
Isos prove degree-zero chart naturality. All original differentials
and chosen kernel/homology objects are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}

/-- **Actual native kernel reader of an arbitrary integer-double cochain map.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix abelian $C$, original $f:X_0\to X_1$, $g:Y_0\to Y_1$ and actual
$\phi:\operatorname{double}(f)\to\operatorname{double}(g)$ in degrees $0,1$.
The original readers $p_\phi,q_\phi$ earn $f;q_\phi=p_\phi;g$ and induce the native
kernel map $K_\phi:\operatorname{ker}f\to\operatorname{ker}g$.

Source: derived here.
-/
def doubleReadKernel (φ :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) : kernel f ⟶ kernel g :=
  kernel.map f g (doubleReadZero φ) (doubleReadOne φ) (doubleRead_difference φ)

/-- **The actual native kernel reader retains its original inclusion.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,g,\phi,p_\phi,q_\phi,K_\phi$ as above.
Then $K_\phi;\iota_g=\iota_f;p_\phi$ by the native kernel projection.

Source: derived here.
-/
@[reassoc]
theorem doubleReadKernel_inclusion (φ :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) :
    doubleReadKernel φ ≫ kernel.ι g = kernel.ι f ≫ doubleReadZero φ := by
  simp only [doubleReadKernel, kernel.map, kernel.lift_ι]

/-- **Actual native degree-zero homology chart retains every original cochain map.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,g,\phi$ as above and let
$\zeta_f^0:H^0(\operatorname{double}f)\cong\operatorname{ker}f$ be the actual chart.
Then $H^0(\phi);\zeta_g^0=\zeta_f^0;K_\phi$.
The native short-complex kernel data and term-Isos earn the map square.

Source: derived here.
-/
theorem doubleHomologyZeroKernel_naturality (φ :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) :
    homologyMap φ 0 ≫ (doubleHomologyZeroKernel g).hom =
      (doubleHomologyZeroKernel f).hom ≫ doubleReadKernel φ := by
  let K := double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
  let L := double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
  let Sf := ShortComplex.mk (0 : (0 : C) ⟶ X₀) f (by simp)
  let Sg := ShortComplex.mk (0 : (0 : C) ⟶ Y₀) g (by simp)
  let ψ : Sf ⟶ Sg := ShortComplex.homMk (𝟙 (0 : C))
    (doubleReadZero φ) (doubleReadOne φ) (by simp) (doubleRead_difference φ).symm
  let hf := ShortComplex.LeftHomologyData.ofHasKernel Sf rfl
  let hg := ShortComplex.LeftHomologyData.ofHasKernel Sg rfl
  let γ : ShortComplex.LeftHomologyMapData ψ hf hg :=
    { φK := doubleReadKernel φ
      φH := doubleReadKernel φ
      commi := by
        change doubleReadKernel φ ≫ kernel.ι g = kernel.ι f ≫ doubleReadZero φ
        exact doubleReadKernel_inclusion φ
      commf' := by
        simp only [hf, hg, ShortComplex.LeftHomologyData.ofHasKernel,
          ShortComplex.LeftHomologyData.ofIsLimitKernelFork_f', zero_comp, comp_zero]
      commπ := by
        change 𝟙 _ ≫ doubleReadKernel φ = doubleReadKernel φ ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id] }
  let kφ := (shortComplexFunctor' C (ComplexShape.up ℤ) (-1) 0 1).map φ
  have he : kφ ≫ (doubleKernelDiagramIso g).hom =
      (doubleKernelDiagramIso f).hom ≫ ψ := by
    apply ShortComplex.hom_ext
    · exact (isZero_double_X f
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (-1 : ℤ)
        (by decide) (by decide)).eq_of_src _ _
    · change φ.f 0 ≫ (doubleXIso₀ g _).hom = (doubleXIso₀ f _).hom ≫ doubleReadZero φ
      simp only [doubleReadZero, Category.assoc, Iso.hom_inv_id_assoc]
    · change φ.f 1 ≫ (doubleXIso₁ g _ (by decide)).hom =
        (doubleXIso₁ f _ (by decide)).hom ≫ doubleReadOne φ
      simp only [doubleReadOne, Category.assoc, Iso.hom_inv_id_assoc]
  have hh := congrArg (fun q => ShortComplex.homologyMap q) he
  simp only [ShortComplex.homologyMap_comp] at hh
  have hi : (ComplexShape.up ℤ).prev (0 : ℤ) = -1 :=
    (ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (-1 : ℤ) 0 (by norm_num))
  have hk : (ComplexShape.up ℤ).next (0 : ℤ) = 1 :=
    (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (0 : ℤ) 1 (by norm_num))
  let cf := K.homologyIsoSc' (-1) 0 1 hi hk
  let cg := L.homologyIsoSc' (-1) 0 1 hi hk
  let ef := ShortComplex.homologyMap (doubleKernelDiagramIso f).hom
  let eg := ShortComplex.homologyMap (doubleKernelDiagramIso g).hom
  have hc : homologyMap φ 0 ≫ cg.hom = cf.hom ≫ ShortComplex.homologyMap kφ := by
    simpa [homologyFunctorIso', homologyFunctorIso, homologyIsoSc', natIsoSc',
      isoSc', Functor.isoWhiskerRight] using
      (homologyFunctorIso' (C := C) (c := ComplexShape.up ℤ)
        (i := (-1 : ℤ)) (j := 0) (k := 1) hi hk).hom.naturality φ
  have hγ : ShortComplex.homologyMap ψ ≫ hg.homologyIso.hom =
      hf.homologyIso.hom ≫ doubleReadKernel φ := γ.homologyMap_comm
  have result :
      homologyMap φ 0 ≫ cg.hom ≫ eg ≫ hg.homologyIso.hom =
        cf.hom ≫ ef ≫ hf.homologyIso.hom ≫ doubleReadKernel φ := by
    calc
      _ = cf.hom ≫ ShortComplex.homologyMap kφ ≫ eg ≫ hg.homologyIso.hom := by
        simpa only [Category.assoc] using
          congrArg (fun q => q ≫ eg ≫ hg.homologyIso.hom) hc
      _ = cf.hom ≫ ef ≫ ShortComplex.homologyMap ψ ≫ hg.homologyIso.hom := by
        simpa only [Category.assoc] using
          congrArg (fun q => cf.hom ≫ q ≫ hg.homologyIso.hom) hh
      _ = _ := by
        simpa only [Category.assoc] using congrArg (fun q => cf.hom ≫ ef ≫ q) hγ
  simpa only [doubleHomologyZeroKernel, Iso.trans_hom, Category.assoc] using result

end HomologicalComplex
