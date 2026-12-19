/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.ModFourNativeSquareCounitPrelift

/-!
# A modulo-eight comparison proves an actual degree-two native transfer loss

An original integer short exact sequence with modulo eight in the middle maps
to the integer restriction of the modulo-four self-extension. Its left map is
the modulo-two projection. Native Ext-class naturality therefore expresses the
restricted class as a postcomposition whose square vanishes by the original
Ext-class zero law. The original modulo-four square and its counit prelift are
nonzero, so the actual degree-two source-unit transfer is not injective.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.ModEightNativeSquareTransferLoss

open MathlibExtTest.NonexactScalarExtensionNativeExtTransfer
open MathlibExtTest.ModFourNativeSquareCounitPrelift

private instance : G.Additive := by infer_instance
private instance : PreservesFiniteLimits G := by infer_instance
private instance : PreservesFiniteColimits G := by infer_instance

abbrev Eight := ZMod 8
abbrev N : C := ModuleCat.of ℤ Eight
abbrev reduceFour : Eight →+* R := ZMod.castHom (by decide : 4 ∣ 8) R
abbrev reduceTwo : Eight →+* S := ZMod.castHom (by decide : 2 ∣ 8) S

/-- **Actual integer doubling embeds modulo four in modulo eight.**
Fix original integer modules $GP=\mathbb Z/4$ and $N=\mathbb Z/8$.
The actual original morphism $j:GP\to N$ sends $x$ to $2\,\mathrm{val}(x)$
modulo eight. Its finite additive laws and the native integer linear-map
constructor give the original linear morphism.

Source: derived here. -/
def insertionEight : G.obj P ⟶ N := ModuleCat.ofHom
  (({ toFun := fun x => (2 : Eight) * (x.val : Eight)
      map_zero' := by decide
      map_add' x y := by
        have h : ∀ x y : G.obj P, (2 : Eight) * ((x + y).val : Eight) =
          (2 : Eight) * (x.val : Eight) + (2 : Eight) * (y.val : Eight) := by decide
        exact h x y } : G.obj P →+ N).toIntLinearMap)

/-- **Actual modulo-eight reduction gives the original integer projection to modulo two.**
Fix original integer $N=\mathbb Z/8$ and $GM=\mathbb Z/2$.
The actual original map $\rho:N\to GM$ is the original modulo-two reduction.
The native additive-to-integer-linear conversion preserves its original values.

Source: derived here. -/
def projectionEight : N ⟶ G.obj M :=
  ModuleCat.ofHom reduceTwo.toAddMonoidHom.toIntLinearMap

/-- **Actual modulo-eight reduction gives the original middle comparison to modulo four.**
Fix original integer $N=\mathbb Z/8$ and $GP=\mathbb Z/4$.
The original morphism $c:N\to GP$ is actual modulo-four reduction, read as
a native integer-linear morphism with the same original additive values.

Source: derived here. -/
def middleReduction : N ⟶ G.obj P :=
  ModuleCat.ofHom reduceFour.toAddMonoidHom.toIntLinearMap

private instance : Mono insertionEight :=
  (ModuleCat.mono_iff_injective insertionEight).2 (by decide)

private instance : Epi projectionEight :=
  (ModuleCat.epi_iff_surjective projectionEight).2 (by decide)

private lemma insertion_projection_zero : insertionEight ≫ projectionEight = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (show ∀ x : G.obj P, projectionEight.hom (insertionEight.hom x) = 0 by decide) x

/-- **The actual modulo-eight integer sequence is an original short complex.**
Fix original $GP=\mathbb Z/4$, $N=\mathbb Z/8$, $GM=\mathbb Z/2$ and
actual integer maps $j,\rho$. The original short complex is
$GP\xrightarrow{j}N\xrightarrow{\rho}GM$ with its proved original zero composite.

Source: derived here. -/
def eightSequence : ShortComplex C :=
  ShortComplex.mk insertionEight projectionEight (by exact insertion_projection_zero)

/-- **The actual modulo-eight integer sequence is short exact.**
For $GP\to N\to GM$, the actual even-element image is the original kernel
of reduction modulo two. The finite original values and the native module
exactness criterion prove exactness, monicity and epimorphicity.

Source: derived here. -/
lemma eightSequence_shortExact : eightSequence.ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · rw [ShortComplex.moduleCat_exact_iff]
    exact (show ∀ x : N, projectionEight x = 0 →
      ∃ y : G.obj P, insertionEight y = x by decide)
  · infer_instance
  · infer_instance

/-- **The actual modulo-eight sequence maps to the restricted modulo-four self-extension.**
Fix the original integer short exact sequence $GP\to N\to GM$ and the actual
integer restriction of the original modulo-four self-extension $M\to P\to M$.
The original row map has components $G\pi$, actual middle reduction $c$ and
$\mathrm{id}_{GM}$. Both original squares are equalities of the actual finite
coefficient maps, not assumed Ext-class equations.

Source: derived here. -/
def sequenceComparison : eightSequence ⟶ selfSequence.map G where
  τ₁ := G.map projection
  τ₂ := middleReduction
  τ₃ := 𝟙 (G.obj M)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (show ∀ x : G.obj P,
      (G.map inclusion).hom ((G.map projection).hom x) =
        middleReduction.hom (insertionEight.hom x) by decide) x
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (show ∀ x : N, (G.map projection).hom (middleReduction.hom x) =
      projectionEight.hom x by decide) x

/-- **The actual restricted self-extension class has a native modulo-eight postcomposition.**
Fix the original integer comparison of short exact sequences above.
If $e$ is the original modulo-four self-extension class, then its actual
restriction $G_*e$ equals $[T_8];[G\pi]$.
Native Ext-class naturality of the actual original row map proves this formula.

Source: derived here. -/
lemma restricted_self_extClass_postcomposition :
    eightSequence_shortExact.extClass.comp (Ext.mk₀ (G.map projection)) (add_zero 1) =
      selfSequence_shortExact.extClass.mapExactFunctor G := by
  have h := ShortComplex.ShortExact.extClass_naturality eightSequence_shortExact
    (selfSequence_shortExact.map_of_exact G) sequenceComparison
  simpa only [Ext.mk₀_id_comp, Ext.mapExactFunctor_extClass G] using h

/-- **The actual native square vanishes after integer restriction.**
Fix the original modulo-four self-extension class $e$.
Its actual integer restriction satisfies $G_*(e;e)=0$ in degree two.
The native modulo-eight postcomposition formula rewrites its first factor;
the original zero law $[G\pi];[GT_4]=0$ then kills the product.
No hypothesis identifying the original Ext group with a supplied group is used.

Source: derived here. -/
lemma restricted_self_extClass_square_zero :
    (selfSequence_shortExact.extClass.comp selfSequence_shortExact.extClass
      (show 1 + 1 = 2 by decide)).mapExactFunctor G = 0 := by
  rw [Ext.mapExactFunctor_comp G]
  calc
    (selfSequence_shortExact.extClass.mapExactFunctor G).comp
        (selfSequence_shortExact.extClass.mapExactFunctor G) (show 1 + 1 = 2 by decide) =
      (eightSequence_shortExact.extClass.comp (Ext.mk₀ (G.map projection)) (add_zero 1)).comp
        (selfSequence_shortExact.extClass.mapExactFunctor G) (show 1 + 1 = 2 by decide) := by
          rw [restricted_self_extClass_postcomposition]
    _ = eightSequence_shortExact.extClass.comp
        ((Ext.mk₀ (G.map projection)).comp
          (selfSequence_shortExact.extClass.mapExactFunctor G) (zero_add 1))
        (show 1 + 1 = 2 by decide) := by
          rw [Ext.comp_assoc_of_second_deg_zero]
    _ = 0 := by
      have hzero : (Ext.mk₀ (G.map projection)).comp
          (selfSequence_shortExact.extClass.mapExactFunctor G) (zero_add 1) = 0 := by
        simpa only [Ext.mapExactFunctor_extClass G] using
          (selfSequence_shortExact.map_of_exact G).comp_extClass
      rw [hzero, Ext.comp_zero]

/-- **The actual nonzero degree-two counit prelift has zero native source-unit transfer.**
Fix native scalar extension/restriction from integers to modulo four and
the actual counit prelift of the nonzero native self-extension square.
Its source-unit transfer to the original integer Ext group is zero.
The native right triangle identifies this transfer with the actual integer
restriction image, which is proved zero by the modulo-eight row comparison.

Source: derived here. -/
lemma squareCounitPrelift_transfer_zero :
    Ext.unitSourceExtTransfer F G nativeAdjunction.unit (𝟙 (G.obj M))
      2 squareCounitPrelift = 0 := by
  rw [squareCounitPrelift, Ext.unitSourceExtTransfer_counit F G nativeAdjunction]
  exact restricted_self_extClass_square_zero

/-- **The actual native degree-two source-unit transfer is not injective.**
Fix native integer-to-modulo-four scalar extension/restriction $F\dashv G$.
The actual transfer from $\operatorname{Ext}^2_{\mathbb Z/4}(FGM,M)$ to
$\operatorname{Ext}^2_{\mathbb Z}(GM,GM)$ is not injective.
Its coefficient counit prelift is proved nonzero, while its actual transfer
is zero. Only the right return functor is required to be exact.

Source: derived here. -/
lemma native_degree_two_transfer_not_injective :
    ¬ Function.Injective (Ext.unitSourceExtTransfer F G nativeAdjunction.unit
      (𝟙 (G.obj M)) 2 : Ext.{0} (F.obj (G.obj M)) M 2 →+ Ext.{0} (G.obj M) (G.obj M) 2) := by
  intro h
  have hz : squareCounitPrelift = 0 := h (by rw [squareCounitPrelift_transfer_zero, map_zero])
  exact squareCounitPrelift_ne_zero hz

end MathlibExtTest.ModEightNativeSquareTransferLoss
