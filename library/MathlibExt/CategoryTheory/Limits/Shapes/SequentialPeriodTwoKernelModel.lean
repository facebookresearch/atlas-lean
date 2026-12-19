/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoCoordinates
public meta import Mathlib.Tactic

/-!
# The actual period-two middle limit is the finite-relation kernel

The kernel pair \((m,c)\) gives an actual periodic product cone with initial
component \((m,c)\) and odd component \((t(m)+w_1(c),c)\). Native exact
limit lifting sends that coherent product to the original chosen middle limit.

If the original homogeneous left limit is zero, the actual middle limit is
two-periodic. Its initial leg therefore lies in the finite-relation kernel.
Both constructed maps are inverse, and the native module-kernel comparison
identifies this model with the actual categorical kernel.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodTwo

variable {R : Type uR} [Ring R]

/-- **Backward periodic components from the kernel.** Use the actual
even and odd embeddings of the same relation-kernel module, selecting them
by parity of the index. No zero-left-limit hypothesis is needed.

Source: derived here. -/
def component (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) (n : ℕ) :
    kernelModule M N t w₀ w₁ ⟶ middle M N :=
  if n % 2 = 0 then evenComponent M N t w₀ w₁ else oddComponent M N t w₀ w₁

/-- **Initial backward component.** The actual index-zero component
is the inclusion of the relation pair into the middle module.

Source: derived here. -/
@[simp]
theorem component_zero (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) :
    component M N t w₀ w₁ 0 = evenComponent M N t w₀ w₁ := rfl

/-- **First odd backward component.** The actual index-one component
is \((m,c)\mapsto(t(m)+w_1(c),c)\).

Source: derived here. -/
@[simp]
theorem component_one (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) :
    component M N t w₀ w₁ 1 = oddComponent M N t w₀ w₁ := rfl

/-- **Two-periodicity of the backward components.** The constructed
component at \(n+2\) is the same actual morphism as the component at \(n\).

Source: derived here. -/
@[simp]
theorem component_add_two (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (n : ℕ) :
    component M N t w₀ w₁ (n + 2) = component M N t w₀ w₁ n := by
  simp only [component, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

/-- **Actual backward successor coherence.** The next component followed
by the original triangular bond is the current component. At even indices
this is the finite kernel relation; at odd indices it is the explicit recurrence.

Source: derived here. -/
theorem component_bond (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (n : ℕ) :
    component M N t w₀ w₁ (n + 1) ≫ bond M N t w₀ w₁ n = component M N t w₀ w₁ n := by
  by_cases hn : n % 2 = 0
  · have hs : (n + 1) % 2 = 1 := by omega
    have hb : bond M N t w₀ w₁ n = bond M N t w₀ w₁ 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      simp [bond, word, hn]
    rw [hb]
    simpa [component, hn, hs] using oddComponent_evenBond M N t w₀ w₁
  · have h1 : n % 2 = 1 := by omega
    have hs : (n + 1) % 2 = 0 := by omega
    have hb : bond M N t w₀ w₁ n = bond M N t w₀ w₁ 1 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      simp [bond, word, hn]
    rw [hb]
    simpa [component, hn, hs] using evenComponent_oddBond M N t w₀ w₁

/-- **The actual coherent kernel-to-middle product map.** Assemble the
backward periodic components into the original middle tower's product.

Source: derived here. -/
def kernelProduct (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) :
    kernelModule M N t w₀ w₁ ⟶ sequentialProduct (tower M N t w₀ w₁) :=
  Pi.lift (component M N t w₀ w₁)

/-- **Projection of the constructed kernel product.** Its original
\(n\)-th product projection is exactly the chosen periodic component.

Source: derived here. -/
@[reassoc]
theorem kernelProduct_π (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (n : ℕ) :
    kernelProduct M N t w₀ w₁ ≫ Pi.π (fun _ : ℕ => middle M N) n =
      component M N t w₀ w₁ n := Pi.lift_comp_π _ n

/-- **Zero native difference of the kernel product.** The backward
recurrence proves coherence in the original middle tower, before any
categorical limit comparison is made.

Source: derived here. -/
theorem kernelProduct_difference (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) :
    kernelProduct M N t w₀ w₁ ≫ sequentialDifference (tower M N t w₀ w₁) = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
    ← Category.assoc, kernelProduct_π, kernelProduct_π, tower_step, component_bond,
    sub_self, zero_comp]

/-- **Actual kernel-to-limit map.** The native exact limit short complex
lifts the coherent kernel product to the original chosen middle limit.
This direction needs no vanishing assumption on the left tower.

Source: derived here. -/
def kernelToLimit (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) :
    kernelModule M N t w₀ w₁ ⟶ limit (tower M N t w₀ w₁) :=
  (sequentialLimitShortComplex_exact (tower M N t w₀ w₁)).lift
    (kernelProduct M N t w₀ w₁) (kernelProduct_difference M N t w₀ w₁)

/-- **Every chosen-limit leg of the kernel lift.** Its actual \(n\)-th
limit leg is the constructed backward periodic component.

Source: derived here. -/
@[reassoc]
theorem kernelToLimit_π (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (n : ℕ) :
    kernelToLimit M N t w₀ w₁ ≫ limit.π (tower M N t w₀ w₁) (op n) =
      component M N t w₀ w₁ n := by
  rw [← sequentialLimitToProduct_π, ← Category.assoc]
  change ((sequentialLimitShortComplex_exact _).lift _ _ ≫
    sequentialLimitToProduct _) ≫ _ = _
  rw [ShortComplex.Exact.lift_f, kernelProduct_π]

/-- **The actual initial leg satisfies the finite relation.** If the
original left limit is zero, the middle element is two-periodic; its first two
recurrences then give \(m-t^2m-w_0c-tw_1c=0\).

Source: derived here. -/
theorem initial_relation_zero (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (hleft : IsZero (limit (leftTower M t)))
    (x : limit (tower M N t w₀ w₁)) :
    (relation M N t w₀ w₁).hom ((limit.π (tower M N t w₀ w₁) (op 0)).hom x) = 0 := by
  have h0 := firstCoordinate_recurrence M N t w₀ w₁ 0 x
  have h1 := firstCoordinate_recurrence M N t w₀ w₁ 1 x
  rw [word_zero, secondCoordinate_constant M N t w₀ w₁ 1 x] at h0
  rw [word_one, secondCoordinate_constant M N t w₀ w₁ 2 x,
    ← firstCoordinate_periodic M N t w₀ w₁ hleft 0 x] at h1
  rw [h1, map_add] at h0
  change (firstCoordinate M N t w₀ w₁ 0).hom x -
    t.hom (t.hom ((firstCoordinate M N t w₀ w₁ 0).hom x)) -
    w₀.hom ((secondCoordinate M N t w₀ w₁ 0).hom x) -
    t.hom (w₁.hom ((secondCoordinate M N t w₀ w₁ 0).hom x)) = 0
  have hs := sub_eq_zero.mpr h0
  convert hs using 1 <;> abel

/-- **Actual limit-to-kernel map.** Under the zero-left-limit hypothesis,
the original initial leg gives a relation pair, and hence an actual linear
map from the chosen middle limit to the concrete module kernel.

Source: derived here. -/
def limitToKernel (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M)
    (hleft : IsZero (limit (leftTower M t))) :
    limit (tower M N t w₀ w₁) ⟶ kernelModule M N t w₀ w₁ :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨(limit.π (tower M N t w₀ w₁) (op 0)).hom x,
        initial_relation_zero M N t w₀ w₁ hleft x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact (limit.π (tower M N t w₀ w₁) (op 0)).hom.map_add x y
      map_smul' := by
        intro r x
        apply Subtype.ext
        exact (limit.π (tower M N t w₀ w₁) (op 0)).hom.map_smul r x }

/-- **Initial inclusion of the recovered kernel pair.** For the actual
limit-to-kernel map, including its pair into \(M\times N\) recovers the
original index-zero leg.

Source: derived here. -/
@[reassoc]
theorem limitToKernel_even (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (hleft : IsZero (limit (leftTower M t))) :
    limitToKernel M N t w₀ w₁ hleft ≫ evenComponent M N t w₀ w₁ =
      limit.π (tower M N t w₀ w₁) (op 0) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- **Odd inclusion of the recovered kernel pair.** Under the same
hypothesis, the explicit backward odd component recovers the actual index-one
middle-limit leg.

Source: derived here. -/
@[reassoc]
theorem limitToKernel_odd (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (hleft : IsZero (limit (leftTower M t))) :
    limitToKernel M N t w₀ w₁ hleft ≫ oddComponent M N t w₀ w₁ =
      limit.π (tower M N t w₀ w₁) (op 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · have h1 := firstCoordinate_recurrence M N t w₀ w₁ 1 x
    rw [word_one, secondCoordinate_constant M N t w₀ w₁ 2 x,
      ← firstCoordinate_periodic M N t w₀ w₁ hleft 0 x] at h1
    exact h1.symm
  · exact (secondCoordinate_constant M N t w₀ w₁ 1 x).symm

/-- **Recovery of an original relation pair.** The kernel-to-limit map
followed by the actual initial-leg kernel map is the identity on the concrete
kernel module, with no alternative chosen kernel inserted.

Source: derived here. -/
theorem kernelToLimit_limitToKernel (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (hleft : IsZero (limit (leftTower M t))) :
    kernelToLimit M N t w₀ w₁ ≫ limitToKernel M N t w₀ w₁ hleft =
      𝟙 (kernelModule M N t w₀ w₁) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change (kernelToLimit M N t w₀ w₁ ≫
    limit.π (tower M N t w₀ w₁) (op 0)).hom z = z.val
  rw [kernelToLimit_π, component_zero]
  rfl

/-- **Recovery of the actual middle limit.** Under the explicit zero
left-limit hypothesis, the initial relation pair and its backward periodic
cone recover every original middle-limit leg, hence the chosen limit map.

Source: derived here. -/
theorem limitToKernel_kernelToLimit (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (hleft : IsZero (limit (leftTower M t))) :
    limitToKernel M N t w₀ w₁ hleft ≫ kernelToLimit M N t w₀ w₁ =
      𝟙 (limit (tower M N t w₀ w₁)) := by
  let aa := fun n => (limitToKernel M N t w₀ w₁ hleft ≫ kernelToLimit M N t w₀ w₁) ≫
    limit.π (tower M N t w₀ w₁) (op n)
  let bb := fun n => 𝟙 (limit (tower M N t w₀ w₁)) ≫
    limit.π (tower M N t w₀ w₁) (op n)
  have ha : ∀ n, aa (n + 2) = aa n := by
    intro n
    dsimp [aa]
    rw [Category.assoc, kernelToLimit_π, component_add_two,
      ← kernelToLimit_π, ← Category.assoc]
  have hb : ∀ n, bb (n + 2) = bb n := by
    intro n
    dsimp [bb]
    rw [← limit_leg_periodic M N t w₀ w₁ hleft n]
  have h0 : aa 0 = bb 0 := by
    dsimp [aa, bb]
    rw [Category.assoc, kernelToLimit_π, component_zero, limitToKernel_even, Category.id_comp]
  have h1 : aa 1 = bb 1 := by
    dsimp [aa, bb]
    rw [Category.assoc, kernelToLimit_π, component_one, limitToKernel_odd, Category.id_comp]
  have hall : ∀ n, aa n = bb n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn0 : n = 0
    · subst n
      exact h0
    by_cases hn1 : n = 1
    · subst n
      exact h1
    have hlt : n - 2 < n := by omega
    have hadd : (n - 2) + 2 = n := by omega
    calc
      aa n = aa ((n - 2) + 2) := by rw [hadd]
      _ = aa (n - 2) := ha (n - 2)
      _ = bb (n - 2) := ih (n - 2) hlt
      _ = bb ((n - 2) + 2) := (hb (n - 2)).symm
      _ = bb n := by rw [hadd]
  apply limit.hom_ext
  intro j
  simpa using hall j.unop

/-- **Actual finite-relation module model.** For arbitrary ring \(R\),
modules \(M,N\), and original \(t,w_0,w_1\), if the actual homogeneous left
limit is zero, the chosen middle limit is isomorphic to the module kernel of
\((m,c)\mapsto(1-t^2)m-(w_0+w_1t)c\). Both maps and inverse laws are constructed.

Source: derived here. -/
def limitKernelModuleIso (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M)
    (hleft : IsZero (limit (leftTower M t))) :
    limit (tower M N t w₀ w₁) ≅ kernelModule M N t w₀ w₁ where
  hom := limitToKernel M N t w₀ w₁ hleft
  inv := kernelToLimit M N t w₀ w₁
  hom_inv_id := limitToKernel_kernelToLimit M N t w₀ w₁ hleft
  inv_hom_id := kernelToLimit_limitToKernel M N t w₀ w₁ hleft

/-- **The native categorical kernel model.** Compose the constructed
module-kernel model with the native ModuleCat kernel comparison. The target
is the actual chosen categorical kernel of the original finite-relation map.

Source: derived here. -/
def limitNativeKernelIso (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M)
    (hleft : IsZero (limit (leftTower M t))) :
    limit (tower M N t w₀ w₁) ≅ kernel (relation M N t w₀ w₁) :=
  limitKernelModuleIso M N t w₀ w₁ hleft ≪≫
    (ModuleCat.kernelIsoKer (relation M N t w₀ w₁)).symm

/-- **Native kernel-inclusion readout.** Under the same hypotheses,
the forward native kernel model followed by its chosen inclusion is exactly
the original index-zero limit leg.

Source: derived here. -/
@[reassoc]
theorem limitNativeKernelIso_hom_ι (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (hleft : IsZero (limit (leftTower M t))) :
    (limitNativeKernelIso M N t w₀ w₁ hleft).hom ≫
      kernel.ι (relation M N t w₀ w₁) = limit.π (tower M N t w₀ w₁) (op 0) := by
  change (limitToKernel M N t w₀ w₁ hleft ≫
    (ModuleCat.kernelIsoKer (relation M N t w₀ w₁)).inv) ≫ _ = _
  rw [Category.assoc, ModuleCat.kernelIsoKer_inv_kernel_ι, limitToKernel_even]

end CategoryTheory.Limits.PeriodTwo
