/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredQuotientObstructionSequence

/-!
# Commuting squares and strictness obstructions

A commuting square of linear maps preserving the source and target
submodules induces a map of strictness obstructions. It also induces
the usual map of quotient-map kernels. The two maps commute with the
canonical obstruction projections. Neither square component needs to
be invertible or surjective.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uM' uN' uM'' uN''

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {M' : Type uM'} [AddCommGroup M'] [Module R M']
  {N' : Type uN'} [AddCommGroup N'] [Module R N']
  {M'' : Type uM''} [AddCommGroup M''] [Module R M'']
  {N'' : Type uN''} [AddCommGroup N''] [Module R N'']

/-- A strictness square consists of a commuting linear square and
preservation of its two source submodules and two target submodules.
It does not contain a strictness or isomorphism conclusion. -/
structure StrictnessSquare (f : M →ₗ[R] N) (F : Submodule R M) (G : Submodule R N)
    (f' : M' →ₗ[R] N') (F' : Submodule R M') (G' : Submodule R N') where
  source : M →ₗ[R] M'
  target : N →ₗ[R] N'
  comm : f'.comp source = target.comp f
  map_source : F ≤ F'.comap source
  map_target : G ≤ G'.comap target

namespace StrictnessSquare

variable {f : M →ₗ[R] N} {F : Submodule R M} {G : Submodule R N}
  {f' : M' →ₗ[R] N'} {F' : Submodule R M'} {G' : Submodule R N'}
  {f'' : M'' →ₗ[R] N''} {F'' : Submodule R M''} {G'' : Submodule R N''}
  (S : StrictnessSquare f F G f' F' G')

/-- A strictness square is determined by its source and target maps;
its remaining fields are proofs of the structural containments. -/
theorem ext (T : StrictnessSquare f F G f' F' G')
    (hu : S.source = T.source) (hv : S.target = T.target) : S = T := by
  cases S
  cases T
  dsimp at hu hv
  cases hu
  cases hv
  rfl

/-- The source component of a strictness square sends the preimage of
`G` into the preimage of `G'`. -/
def preimageMap : (G.comap f) →ₗ[R] (G'.comap f') where
  toFun x := ⟨S.source (x : M), by
    change f' (S.source (x : M)) ∈ G'
    have hx := congrArg (fun a : M →ₗ[R] N' => a (x : M)) S.comm
    change f' (S.source (x : M)) = S.target (f (x : M)) at hx
    rw [hx]
    exact S.map_target x.property⟩
  map_add' x y := by
    apply Subtype.ext
    exact S.source.map_add _ _
  map_smul' r x := by
    apply Subtype.ext
    exact S.source.map_smul _ _

/-- The preimage map retains the source component of the commuting
square on each representative. -/
theorem preimageMap_coe (x : G.comap f) :
    (S.preimageMap x : M') = S.source (x : M) := rfl

/-- Commutativity sends the original kernel into the target kernel. -/
theorem map_kernel : f.ker ≤ f'.ker.comap S.source := by
  intro x hx
  change f' (S.source x) = 0
  have he := congrArg (fun a : M →ₗ[R] N' => a x) S.comm
  change f' (S.source x) = S.target (f x) at he
  rw [he]
  change f x = 0 at hx
  rw [hx, S.target.map_zero]

/-- The source component sends `F + ker f` into `F' + ker f'`.
This is the containment needed to define the obstruction map. -/
theorem map_sup_kernel : F ⊔ f.ker ≤ (F' ⊔ f'.ker).comap S.source := by
  refine sup_le ?_ ?_
  · intro x hx
    exact (le_sup_left : F' ≤ F' ⊔ f'.ker) (S.map_source hx)
  · intro x hx
    exact (le_sup_right : f'.ker ≤ F' ⊔ f'.ker) (S.map_kernel hx)

/-- The preimage map preserves the restricted denominators of the
two obstruction quotients. -/
theorem preimageMap_denominator :
    (F ⊔ f.ker).comap (G.comap f).subtype ≤
      ((F' ⊔ f'.ker).comap (G'.comap f').subtype).comap S.preimageMap := by
  intro x hx
  change S.source (x : M) ∈ F' ⊔ f'.ker
  exact S.map_sup_kernel hx

/-- A strictness square induces a linear map of obstruction quotients
by applying its source map to preimage representatives. -/
def obstructionMap : f.StrictnessObstruction F G →ₗ[R]
    f'.StrictnessObstruction F' G' :=
  ((F ⊔ f.ker).comap (G.comap f).subtype).mapQ
    ((F' ⊔ f'.ker).comap (G'.comap f').subtype) S.preimageMap
    S.preimageMap_denominator

/-- The obstruction map sends the class of `x` to the class of its
image under the preimage map. -/
theorem obstructionMap_mk (x : G.comap f) :
    S.obstructionMap (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (S.preimageMap x) := rfl

private theorem preimageMap_source_denominator :
    F.comap (G.comap f).subtype ≤
      (F'.comap (G'.comap f').subtype).comap S.preimageMap := by
  intro x hx
  change S.source (x : M) ∈ F'
  exact S.map_source hx

/-- The kernel map of a compatible square is obtained from its
preimage quotient map and the two proved quotient-kernel charts. -/
def quotientKernelMap (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f') :
    (F.mapQ G f h).ker →ₗ[R] (F'.mapQ G' f' h').ker :=
  (f'.quotientKernelChart F' G' h').toLinearMap.comp
    (((F.comap (G.comap f).subtype).mapQ
      (F'.comap (G'.comap f').subtype) S.preimageMap
      (by exact S.preimageMap_source_denominator)).comp
        (f.quotientKernelChart F G h).symm.toLinearMap)

/-- The kernel map reads a represented kernel class by applying the
same preimage map as the obstruction map. -/
theorem quotientKernelMap_preimage (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f')
    (x : G.comap f) :
    S.quotientKernelMap h h' (f.preimageToQuotientKernel F G h x) =
      f'.preimageToQuotientKernel F' G' h' (S.preimageMap x) := by
  simp only [quotientKernelMap, LinearMap.comp_apply,
    f.quotientKernelChart_symm_preimage F G h x, Submodule.mapQ_apply,
    f'.quotientKernelChart_mk F' G' h' (S.preimageMap x)]

/-- On the underlying source quotient, the kernel map is the quotient
map of the source component of the original commuting square. -/
theorem quotientKernelMap_coe (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f')
    (x : (F.mapQ G f h).ker) :
    (S.quotientKernelMap h h' x : M' ⧸ F') =
      F.mapQ F' S.source S.map_source (x : M ⧸ F) := by
  obtain ⟨a, rfl⟩ := f.preimageToQuotientKernel_surjective F G h x
  rw [S.quotientKernelMap_preimage h h' a]
  rfl

/-- The square-induced kernel and obstruction maps commute with the
two canonical obstruction projections. -/
theorem obstructionMap_kernelProjection (h : F ≤ G.comap f)
    (h' : F' ≤ G'.comap f') :
    S.obstructionMap.comp (f.quotientKernelToObstruction F G h) =
      (f'.quotientKernelToObstruction F' G' h').comp
        (S.quotientKernelMap h h') := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := f.preimageToQuotientKernel_surjective F G h x
  simp only [LinearMap.comp_apply,
    f.quotientKernelToObstruction_preimage F G h a, S.obstructionMap_mk,
    S.quotientKernelMap_preimage h h' a,
    f'.quotientKernelToObstruction_preimage F' G' h' (S.preimageMap a)]

/-- The identity square preserves both submodules and commutes with
the given linear map. -/
def identity (f : M →ₗ[R] N) (F : Submodule R M) (G : Submodule R N) :
    StrictnessSquare f F G f F G where
  source := LinearMap.id
  target := LinearMap.id
  comm := rfl
  map_source := fun _ hx => hx
  map_target := fun _ hx => hx

/-- Composing two strictness squares composes their source and target
maps in the same order and preserves the two submodule containments. -/
def comp (T : StrictnessSquare f' F' G' f'' F'' G'') :
    StrictnessSquare f F G f'' F'' G'' where
  source := T.source.comp S.source
  target := T.target.comp S.target
  comm := by
    apply LinearMap.ext
    intro x
    have hT := congrArg (fun a : M' →ₗ[R] N'' => a (S.source x)) T.comm
    have hS := congrArg (fun a : M →ₗ[R] N' => a x) S.comm
    change f'' (T.source (S.source x)) = T.target (f' (S.source x)) at hT
    change f' (S.source x) = S.target (f x) at hS
    change f'' (T.source (S.source x)) = T.target (S.target (f x))
    exact hT.trans (congrArg T.target hS)
  map_source := fun _ hx => T.map_source (S.map_source hx)
  map_target := fun _ hx => T.map_target (S.map_target hx)

/-- The preimage map of the identity square is the identity map. -/
theorem preimageMap_identity :
    (identity f F G).preimageMap = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rfl

/-- Preimage maps respect composition of commuting squares. -/
theorem preimageMap_comp (T : StrictnessSquare f' F' G' f'' F'' G'') :
    (S.comp T).preimageMap = T.preimageMap.comp S.preimageMap := by
  apply LinearMap.ext
  intro x
  rfl

/-- The obstruction map of the identity square is the identity. -/
theorem obstructionMap_identity :
    (identity f F G).obstructionMap = LinearMap.id := by
  apply ((F ⊔ f.ker).comap (G.comap f).subtype).quot_hom_ext
  intro x
  rw [obstructionMap_mk]
  rfl

/-- Obstruction maps respect composition of commuting squares. This
holds for noninvertible square components as well. -/
theorem obstructionMap_comp (T : StrictnessSquare f' F' G' f'' F'' G'') :
    (S.comp T).obstructionMap = T.obstructionMap.comp S.obstructionMap := by
  apply ((F ⊔ f.ker).comap (G.comap f).subtype).quot_hom_ext
  intro x
  rw [LinearMap.comp_apply, obstructionMap_mk, obstructionMap_mk,
    obstructionMap_mk]
  rfl

/-- The kernel map of the identity square is the identity. -/
theorem quotientKernelMap_identity (h : F ≤ G.comap f) :
    (identity f F G).quotientKernelMap h h = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := f.preimageToQuotientKernel_surjective F G h x
  rw [quotientKernelMap_preimage]
  rfl

/-- Kernel maps respect composition, by their common preimage
characteristic and the proved surjectivity of the preimage chart. -/
theorem quotientKernelMap_comp (T : StrictnessSquare f' F' G' f'' F'' G'')
    (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f') (h'' : F'' ≤ G''.comap f'') :
    (S.comp T).quotientKernelMap h h'' =
      (T.quotientKernelMap h' h'').comp (S.quotientKernelMap h h') := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := f.preimageToQuotientKernel_surjective F G h x
  rw [LinearMap.comp_apply, quotientKernelMap_preimage,
    quotientKernelMap_preimage, quotientKernelMap_preimage]
  rfl

/-- The zero source and target maps form a strictness square. -/
def zero (f : M →ₗ[R] N) (F : Submodule R M) (G : Submodule R N)
    (f' : M' →ₗ[R] N') (F' : Submodule R M') (G' : Submodule R N') :
    StrictnessSquare f F G f' F' G' where
  source := 0
  target := 0
  comm := by
    apply LinearMap.ext
    intro x
    simp
  map_source := fun _ _ => F'.zero_mem
  map_target := fun _ _ => G'.zero_mem

/-- Adding the source and target components adds two commuting squares
without requiring either component to be invertible. -/
def add (T : StrictnessSquare f F G f' F' G') :
    StrictnessSquare f F G f' F' G' where
  source := S.source + T.source
  target := S.target + T.target
  comm := by
    apply LinearMap.ext
    intro x
    have hs := congrArg (fun a : M →ₗ[R] N' => a x) S.comm
    have ht := congrArg (fun a : M →ₗ[R] N' => a x) T.comm
    change f' (S.source x) = S.target (f x) at hs
    change f' (T.source x) = T.target (f x) at ht
    change f' (S.source x + T.source x) = S.target (f x) + T.target (f x)
    rw [f'.map_add]
    exact congrArg₂ (· + ·) hs ht
  map_source := fun _ hx => F'.add_mem (S.map_source hx) (T.map_source hx)
  map_target := fun _ hx => G'.add_mem (S.map_target hx) (T.map_target hx)

/-- Zero square components induce the zero obstruction map. -/
theorem obstructionMap_zero :
    (zero f F G f' F' G').obstructionMap = 0 := by
  apply ((F ⊔ f.ker).comap (G.comap f).subtype).quot_hom_ext
  intro x
  rw [obstructionMap_mk]
  rfl

/-- Obstruction maps add when both square components add. -/
theorem obstructionMap_add (T : StrictnessSquare f F G f' F' G') :
    (S.add T).obstructionMap = S.obstructionMap + T.obstructionMap := by
  apply ((F ⊔ f.ker).comap (G.comap f).subtype).quot_hom_ext
  intro x
  rw [LinearMap.add_apply, obstructionMap_mk, obstructionMap_mk, obstructionMap_mk]
  change ((F' ⊔ f'.ker).comap (G'.comap f').subtype).mkQ
      (S.preimageMap x + T.preimageMap x) = _
  exact ((F' ⊔ f'.ker).comap (G'.comap f').subtype).mkQ.map_add _ _

end StrictnessSquare

end LinearMap
