/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Graded
public import Mathlib.RingTheory.GradedAlgebra.FiniteType
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite generation of the homogeneous components of a graded module

Let $R=\bigoplus_{n\geq0}\mathcal A_n$ be a commutative ring graded by the natural numbers and let
$M=\bigoplus_{j\in\mathbb Z}M_j$ be a graded $R$-module, an object of `GradedModuleCat`, whose
compatibility $\mathcal A_nM_j\subseteq M_{j+n}$ is stated through the scoped action
$n+_vj=j+n$ of $\mathbb N$ on $\mathbb Z$ that `GradedModuleCat` uses. Restricting the action of
$R$ makes every component $M_j$ a module over the degree-zero subring $\mathcal A_0$. If $R$ is
finitely generated as an $\mathcal A_0$-algebra and $M$ is finitely generated as an $R$-module,
then every $M_j$ is a finitely generated $\mathcal A_0$-module; no Noetherian hypothesis is
needed.

The proof takes finitely many homogeneous generators of $R$ as an $\mathcal A_0$-algebra, all of
positive degree, and the homogeneous components of finitely many generators of $M$ as an
$R$-module. Then $M_j$ is zero below the least degree of a nonzero such component, and otherwise
$M_j$ is the sum of the $\mathcal A_0$-span of the degree-$j$ components of the module generators
and of the submodules $f\,M_{j-d}$, one for each algebra generator $f$ of degree $d$. Induction on
$j$ gives the result.

## Main results

* `GradedModuleCat.instModuleGradeZero`: the degree-zero part $\mathcal A_0$ acts on each
  homogeneous component $M_j$ by restriction of scalars.
* `GradedModuleCat.module_finite_grade`: each homogeneous component of a finitely generated graded
  module over a graded ring of finite type over its degree-zero part is a finitely generated module
  over that degree-zero part.

## References

* The Stacks Project, *Commutative Algebra* (Lemma 10.58.6,
  [Tag 00K0](https://stacks.math.columbia.edu/tag/00K0)).
-/

@[expose] public section

universe u

open DirectSum
open scoped GradedModuleCat

namespace GradedModuleCat

variable {R : Type u} [CommRing R] {σS : Type*} [SetLike σS R] [AddSubgroupClass σS R]
  {𝒜 : ℕ → σS} [GradedRing 𝒜]

/-- **The degree-zero part acts on each homogeneous component.** Let
$R=\bigoplus_{n\geq0}\mathcal A_n$ be a commutative ring with identity graded by the natural
numbers, so that the degree-zero part $\mathcal A_0$ is a subring of $R$, and let $M$ be a graded
$R$-module: an $R$-module with additive subgroups $M_j$, $j\in\mathbb Z$, such that every element
of $M$ is uniquely a finite sum of elements of the $M_j$ and $\mathcal A_nM_j\subseteq M_{j+n}$ for
all $n\geq0$ and $j\in\mathbb Z$. For $j\in\mathbb Z$, this is the $\mathcal A_0$-module
structure on $M_j$ obtained by restricting scalars along the inclusion $\mathcal A_0\subseteq R$:
an element $a\in\mathcal A_0$ sends $x\in M_j$ to the product $a\cdot x$ in the $R$-module $M$, an
element of $M_{j+0}=M_j$.

Source: derived here. -/
instance instModuleGradeZero (M : GradedModuleCat (𝒜 := 𝒜)) (j : ℤ) :
    Module (𝒜 0) (M.grade j) where
  smul a x := ⟨(a : R) • (x : M.carrier), by
    simpa only [zero_vadd] using M.gradedSMul.smul_mem a.2 x.2⟩
  one_smul x := Subtype.ext (one_smul R (x : M.carrier))
  mul_smul a b x := Subtype.ext (mul_smul (a : R) (b : R) (x : M.carrier))
  smul_zero a := Subtype.ext (smul_zero (a : R))
  smul_add a x y := Subtype.ext (smul_add (a : R) (x : M.carrier) (y : M.carrier))
  add_smul a b x := Subtype.ext (add_smul (a : R) (b : R) (x : M.carrier))
  zero_smul x := Subtype.ext (zero_smul R (x : M.carrier))

/-! ### Auxiliary lemmas for the proof -/

/-- The component of degree `i`, as an `𝒜 0`-submodule of the carrier, for an action of `𝒜 0` on
the carrier through `R`. -/
private def gradeSubmodule (M : GradedModuleCat (𝒜 := 𝒜)) [Module (𝒜 0) M.carrier]
    [IsScalarTower (𝒜 0) R M.carrier] (i : ℤ) : Submodule (𝒜 0) M.carrier where
  carrier := M.grade i
  add_mem' := (M.grade i).add_mem
  zero_mem' := (M.grade i).zero_mem
  smul_mem' a x hx := by
    have h : algebraMap (𝒜 0) R a • x ∈ M.grade (i + ((0 : ℕ) : ℤ)) :=
      M.gradedSMul.smul_mem a.2 hx
    rwa [Nat.cast_zero, add_zero, algebraMap_smul] at h

/-- The component of degree `i` of `f • y`, for `f` of degree `n`, is `f` times the component of
degree `i - n` of `y`. -/
private theorem decompose_smul_of_mem (M : GradedModuleCat (𝒜 := 𝒜))
    [DirectSum.Decomposition M.grade] {n : ℕ} {f : R} (hf : f ∈ 𝒜 n) (y : M.carrier) (i : ℤ) :
    (decompose M.grade (f • y) i : M.carrier) = f • (decompose M.grade y (i - n) : M.carrier) := by
  induction y using DirectSum.Decomposition.inductionOn M.grade with
  | zero => simp
  | homogeneous y =>
    rename_i k
    have hfy : f • (y : M.carrier) ∈ M.grade (k + n) := M.gradedSMul.smul_mem hf y.2
    by_cases hk : k + n = i
    · subst hk
      rw [decompose_of_mem_same _ hfy, add_sub_cancel_right, decompose_of_mem_same _ y.2]
    · have hk' : k ≠ i - n := fun h => hk (by rw [h, sub_add_cancel])
      rw [decompose_of_mem_ne _ hfy hk, decompose_of_mem_ne _ y.2 hk', smul_zero]
  | add y z hy hz =>
    rw [smul_add, decompose_add, decompose_add, DirectSum.add_apply, DirectSum.add_apply,
      AddMemClass.coe_add, AddMemClass.coe_add, hy, hz, smul_add]

/-- Let `F` generate `R` as an `𝒜 0`-algebra and `G` generate the carrier as an `R`-module, with
`𝒜 0` acting on the carrier through `R`. If the components of the elements of `G` lie in a family
of `𝒜 0`-submodules `N i`, and multiplying by each element of `F` keeps the components of an element
in that family, then the components of every element lie in it. -/
private theorem decompose_mem_of_generators (M : GradedModuleCat (𝒜 := 𝒜))
    [DirectSum.Decomposition M.grade] [Module (𝒜 0) M.carrier] [IsScalarTower (𝒜 0) R M.carrier]
    {F : Set R} (hF : Algebra.adjoin (𝒜 0) F = ⊤)
    {G : Set M.carrier} (hG : Submodule.span R G = ⊤) (N : ℤ → Submodule (𝒜 0) M.carrier)
    (hgen : ∀ g ∈ G, ∀ i, (decompose M.grade g i : M.carrier) ∈ N i)
    (hstep : ∀ f ∈ F, ∀ y : M.carrier, (∀ i, (decompose M.grade y i : M.carrier) ∈ N i) →
      ∀ i, (decompose M.grade (f • y) i : M.carrier) ∈ N i)
    (y : M.carrier) (i : ℤ) : (decompose M.grade y i : M.carrier) ∈ N i := by
  let S : Set M.carrier := {y | ∀ i, (decompose M.grade y i : M.carrier) ∈ N i}
  have hadd : ∀ y z, y ∈ S → z ∈ S → y + z ∈ S := fun y z hy hz i => by
    simpa only [decompose_add, DirectSum.add_apply, AddMemClass.coe_add] using
      (N i).add_mem (hy i) (hz i)
  have hzero : (0 : M.carrier) ∈ S := fun i => by
    simp only [decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
    exact (N i).zero_mem
  have hsmul : ∀ r : R, ∀ y ∈ S, r • y ∈ S := by
    intro r
    have hr : r ∈ Algebra.adjoin (𝒜 0) F := by rw [hF]; trivial
    induction hr using Algebra.adjoin_induction with
    | mem f hf => exact hstep f hf
    | algebraMap a =>
      intro y hy i
      have h := decompose_smul_of_mem M (n := 0) (f := algebraMap (𝒜 0) R a) a.2 y i
      rw [Nat.cast_zero, sub_zero] at h
      rw [h, algebraMap_smul]
      exact (N i).smul_mem a (hy i)
    | add r s _ _ hr hs =>
      intro y hy
      rw [add_smul]
      exact hadd _ _ (hr y hy) (hs y hy)
    | mul r s _ _ hr hs =>
      intro y hy
      rw [mul_smul]
      exact hr _ (hs y hy)
  let W : Submodule R M.carrier :=
    { carrier := S
      add_mem' := fun {y z} hy hz => hadd y z hy hz
      zero_mem' := hzero
      smul_mem' := hsmul }
  have hW : W = ⊤ := eq_top_iff.2 (hG ▸ Submodule.span_le.2 hgen)
  have hy : y ∈ W := hW ▸ Submodule.mem_top
  exact hy i

/-- **Finite generation of the homogeneous components.** Let $R=\bigoplus_{n\geq0}\mathcal A_n$
be a commutative ring with identity graded by the natural numbers: the $\mathcal A_n$ are additive
subgroups of $R$, every element of $R$ is uniquely a finite sum of elements of the $\mathcal A_n$,
$1\in\mathcal A_0$ and $\mathcal A_m\mathcal A_n\subseteq\mathcal A_{m+n}$, so that $\mathcal A_0$
is a subring of $R$. Let $M$ be a graded $R$-module: an $R$-module with additive subgroups $M_j$,
$j\in\mathbb Z$, such that every element of $M$ is uniquely a finite sum of elements of the $M_j$
and $\mathcal A_nM_j\subseteq M_{j+n}$ for all $n\geq0$ and $j\in\mathbb Z$. Each $M_j$ is an
$\mathcal A_0$-module, an element $a\in\mathcal A_0$ sending $x\in M_j$ to the product $a\cdot x$
computed in the $R$-module $M$. Suppose that $R$ is finitely generated as an $\mathcal A_0$-algebra:
finitely many elements of $R$ together with $\mathcal A_0$ generate $R$ as a ring. Suppose also that
$M$ is finitely generated as an $R$-module. Then for every $j\in\mathbb Z$ the $\mathcal A_0$-module
$M_j$ is finitely generated: there are finitely many $x_1,\dots,x_m\in M_j$ with
$M_j=\mathcal A_0x_1+\dots+\mathcal A_0x_m$, where $m=0$ is allowed and the empty sum is $0$.

Source: The Stacks Project, *Commutative Algebra* (Lemma 10.58.6,
[Tag 00K0](https://stacks.math.columbia.edu/tag/00K0)). -/
theorem module_finite_grade [Algebra.FiniteType (𝒜 0) R] (M : GradedModuleCat (𝒜 := 𝒜))
    [Module.Finite R M.carrier] (j : ℤ) : Module.Finite (𝒜 0) (M.grade j) := by
  classical
  let := M.decomposition
  -- Restriction of scalars along the inclusion of the degree-zero part, on the whole carrier.
  let : Module (𝒜 0) M.carrier := Module.compHom M.carrier (algebraMap (𝒜 0) R)
  have : IsScalarTower (𝒜 0) R M.carrier := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  -- Homogeneous algebra generators of nonzero degree.
  obtain ⟨F, hFtop, hFhom⟩ := GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous_ne_zero 𝒜
  choose! d hd0 hdF using hFhom
  -- A finite generating set of the module; its homogeneous components generate it too.
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := R) (M := M.carrier)
  let G : Set M.carrier := {g | ∃ t ∈ T, ∃ k : ℤ, (decompose M.grade t k : M.carrier) = g}
  have hG : Submodule.span R G = ⊤ := by
    refine eq_top_iff.2 (hT ▸ Submodule.span_le.2 fun t ht => ?_)
    rw [← DirectSum.sum_support_decompose M.grade t]
    exact Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨t, ht, k, rfl⟩
  -- A lower bound for the degrees of the nonzero components of the module generators.
  obtain ⟨e₀, he₀⟩ := (T.biUnion fun t => (decompose M.grade t).support).exists_ge
  have hlow : ∀ t ∈ T, ∀ i < e₀, (decompose M.grade t i : M.carrier) = 0 := by
    intro t ht i hi
    by_contra h
    have hmem : i ∈ (decompose M.grade t).support :=
      DFinsupp.mem_support_iff.2 fun h' => h (by rw [h', ZeroMemClass.coe_zero])
    exact absurd (he₀ i (Finset.mem_biUnion.2 ⟨t, ht, hmem⟩)) (not_le.2 hi)
  -- The family of submodules that the components are shown to lie in.
  let N : ℤ → Submodule (𝒜 0) M.carrier := fun i =>
    if i < e₀ then ⊥ else
      Submodule.span (𝒜 0) ((fun t => (decompose M.grade t i : M.carrier)) '' T) ⊔
        ⨆ f ∈ F, (gradeSubmodule M (i - d f)).map
          ((LinearMap.lsmul R M.carrier f).restrictScalars (𝒜 0))
  have hcomp : ∀ y : M.carrier, ∀ i, (decompose M.grade y i : M.carrier) ∈ N i := by
    refine decompose_mem_of_generators M hFtop hG N ?_ ?_
    · rintro _ ⟨t, ht, k, rfl⟩ i
      by_cases hki : k = i
      · subst hki
        rw [decompose_of_mem_same _ (decompose M.grade t k).2]
        by_cases hk : k < e₀
        · simp only [N, ite_eq_left hk, hlow t ht k hk, Submodule.zero_mem]
        · simp only [N, ite_eq_right hk]
          exact Submodule.mem_sup_left (Submodule.subset_span ⟨t, ht, rfl⟩)
      · rw [decompose_of_mem_ne _ (decompose M.grade t k).2 hki]
        exact Submodule.zero_mem _
    · intro f hf y hy i
      rw [decompose_smul_of_mem M (hdF f hf) y i]
      by_cases hi : i < e₀
      · have hlt : i - d f < e₀ := by omega
        have hzero := hy (i - d f)
        simp only [N, ite_eq_left hlt, Submodule.mem_bot] at hzero
        simp only [N, ite_eq_left hi, hzero, smul_zero, Submodule.mem_bot]
      · simp only [N, ite_eq_right hi]
        refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem f
          (Submodule.mem_iSup_of_mem hf ⟨_, (decompose M.grade y (i - d f)).2, rfl⟩))
  -- The components vanish below `e₀` and satisfy a recursion above it.
  have hbot : ∀ i < e₀, gradeSubmodule M i = ⊥ := by
    intro i hi
    refine eq_bot_iff.2 fun x hx => ?_
    have h := hcomp x i
    rw [decompose_of_mem_same M.grade hx] at h
    simpa only [N, ite_eq_left hi] using h
  have hrec : ∀ i, ¬ i < e₀ → gradeSubmodule M i =
      Submodule.span (𝒜 0) ((fun t => (decompose M.grade t i : M.carrier)) '' T) ⊔
        ⨆ f ∈ F, (gradeSubmodule M (i - d f)).map
          ((LinearMap.lsmul R M.carrier f).restrictScalars (𝒜 0)) := by
    intro i hi
    refine le_antisymm (fun x hx => ?_) (sup_le ?_ (iSup₂_le fun f hf => ?_))
    · have h := hcomp x i
      rw [decompose_of_mem_same M.grade hx] at h
      simpa only [N, ite_eq_right hi] using h
    · exact Submodule.span_le.2 (Set.image_subset_iff.2 fun t _ => (decompose M.grade t i).2)
    · rintro _ ⟨y, hy, rfl⟩
      have h : f • y ∈ M.grade (i - d f + d f) := M.gradedSMul.smul_mem (hdF f hf) hy
      rwa [sub_add_cancel] at h
  -- Induction on the degree.
  have key : ∀ n : ℕ, ∀ i : ℤ, i < e₀ + n → (gradeSubmodule M i).FG := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [hbot i (by simpa using hi)]
      exact Submodule.fg_bot
    | succ n ih =>
      intro i hi
      by_cases hi' : i < e₀
      · rw [hbot i hi']
        exact Submodule.fg_bot
      · rw [hrec i hi']
        refine (Submodule.fg_span ((T.finite_toSet).image _)).sup
          (Submodule.fg_biSup F _ fun f hf => (ih (i - d f) ?_).map _)
        have := hd0 f hf
        push_cast at hi
        omega
  have hfg : (gradeSubmodule M j).FG := key (j - e₀ + 1).toNat j (by omega)
  have hfin : Module.Finite (𝒜 0) (gradeSubmodule M j) := Module.Finite.iff_fg.2 hfg
  let e : gradeSubmodule M j ≃ₗ[𝒜 0] M.grade j :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => Subtype.ext (algebraMap_smul R a (x : M.carrier)).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Finite.equiv e

end GradedModuleCat

end
