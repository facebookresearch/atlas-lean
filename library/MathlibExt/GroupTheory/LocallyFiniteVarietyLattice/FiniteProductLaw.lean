/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.EvaluationGroup
public import MathlibExt.GroupTheory.GroupVarietyShared
import Mathlib.GroupTheory.Schreier

/-!
# Local finiteness of the common laws

On a finitely generated group intersect all kernels of maps to the
fixed finite group of upper unitriangular matrices times the cyclic
factor. Repeat twice on successive subgroups with target of order two.
Each intersection has finite index, so Schreier's lemma applies at
the next step. The three steps kill the projection, the binary
function, and then the array under every map to every test group.

On a free group of finite rank this supplies a finite-index subgroup
of common laws. Renaming the generators shows that any finitely
generated group satisfying the common laws is finite.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LocallyFiniteVarietyLattice

open MathlibExt.GroupTheory.GroupVarietyShared (IsLocallyFiniteVariety)

private def residual (R G : Type) [Group R] [Group G] : Subgroup G :=
  (MonoidHom.pi (f := fun _ : G →* R => R) id).ker

variable {R G : Type} [Group R] [Group G]

private theorem killed (x : residual R G) (f : G →* R) : f x.val = 1 :=
  congrFun (show (fun g : G →* R => g x.val) = 1 from x.property) f

private theorem residual_index (R G : Type) [Group R] [Group G] [Finite R] [Group.FG G] :
    (residual R G).FiniteIndex := by
  obtain ⟨α, hα, p, hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG G)
  have : Finite (G →* R) := by
    apply Finite.of_injective (fun f : G →* R => fun a : α => f (p (FreeGroup.of a)))
    intro f g he
    have e : f.comp p = g.comp p := FreeGroup.ext_hom _ _ fun a => congrFun he a
    apply DFunLike.ext
    intro x
    obtain ⟨u, rfl⟩ := hp x
    exact DFunLike.congr_fun e u
  exact Subgroup.finiteIndex_ker _

private theorem descend (H J : Subgroup G) [H.FiniteIndex]
    (h : (J.comap H.subtype).FiniteIndex) : J.FiniteIndex := by
  have he : (J ⊓ H).FiniteIndex :=
    ⟨by rw [Subgroup.index_inf]; exact mul_ne_zero h.index_ne_zero Subgroup.index_ne_zero⟩
  exact Subgroup.finiteIndex_of_le (show J ⊓ H ≤ J from inf_le_left)

private abbrev First (G : Type) [Group G] := residual (Upper × Third) G

private abbrev Second (G : Type) [Group G] := residual (Multiplicative K) (First G)

private abbrev Last (G : Type) [Group G] := residual (Multiplicative K) (Second G)

variable {n : ℕ}

private theorem projection (ρ : G →* TestGroup n) (x : First G) : (ρ x.val).right = 1 := by
  let r : G →* Control n := SemidirectProduct.rightHom.comp ρ
  let f (p : Point n) : G →* Upper × Third :=
    { toFun := fun g => ((r g).1.val p, (r g).2)
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro a b; rw [map_mul]; rfl }
  refine Prod.ext (Subtype.ext (funext fun p => congrArg Prod.fst (killed x (f p)))) ?_
  have e := congrArg Prod.snd (killed x (f 0))
  exact e

private theorem kernel_mul (ρ : G →* TestGroup n) (x y : First G) :
    (ρ (x * y).val).left = (ρ x.val).left * (ρ y.val).left := by
  rw [Subgroup.coe_mul, map_mul, SemidirectProduct.mul_left, projection, map_one, MulAut.one_apply]

private theorem component (f : G → K) (h₀ : f 1 = 0)
    (h : ∀ x y, f (x * y) = f x + f y) (g : residual (Multiplicative K) G) :
    f g.val = 0 := by
  let e : G →* Multiplicative K :=
    { toFun := fun x => Multiplicative.ofAdd (f x)
      map_one' := congrArg Multiplicative.ofAdd h₀
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (h x y) }
  exact congrArg Multiplicative.toAdd (killed g e)

private theorem function_zero (ρ : G →* TestGroup n) (x : Second G) :
    (ρ x.val.val).left.m = 0 := by
  funext i
  refine component (fun y : First G => (ρ y.val).left.m i) ?_ ?_ x
  · rw [Subgroup.coe_one, map_one]; rfl
  · intro y z
    rw [kernel_mul]
    rfl

private theorem simultaneous (ρ : G →* TestGroup n) (x : Last G) :
    ρ x.val.val.val = 1 := by
  refine SemidirectProduct.ext (Layer.ext (function_zero ρ x.val) ?_) (projection ρ x.val.val)
  funext i j
  refine component (fun y : Second G => (ρ y.val.val).left.t i j) ?_ ?_ x
  · rw [Subgroup.coe_one, Subgroup.coe_one, map_one]; rfl
  · intro y z
    rw [Subgroup.coe_mul, kernel_mul]
    change _ + _ + (ρ y.val.val).left.m i * (ρ z.val.val).left.m j = _
    rw [function_zero, Pi.zero_apply, zero_mul, add_zero]

private theorem finite_index_of_common [Group.FG G] (J : Subgroup G)
    (h : ∀ g : G, (∀ (n : ℕ) (ρ : G →* TestGroup n), ρ g = 1) → g ∈ J) : J.FiniteIndex := by
  have : (First G).FiniteIndex := residual_index _ _
  have : (Second G).FiniteIndex := residual_index _ _
  have : (Last G).FiniteIndex := residual_index _ _
  apply descend (First G)
  apply descend (Second G)
  apply Subgroup.finiteIndex_of_le (H := Last G)
  intro x hx
  exact h x.val.val fun n ρ => simultaneous ρ ⟨x, hx⟩

/-- Any law subgroup containing the common laws of the test groups
defines a locally finite variety. -/
theorem locally_finite_of_common (N : Subgroup Word)
    (h : ∀ w : Word, (∀ (n : ℕ) (ρ : Word →* TestGroup n), ρ w = 1) → w ∈ N) :
    IsLocallyFiniteVariety N := by
  intro X _ hX hfg
  obtain ⟨α, hα, p, hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hfg
  obtain ⟨e, he⟩ := Countable.exists_injective_nat α
  let r : FreeGroup α →* Word := FreeGroup.lift (FreeGroup.of ∘ e)
  let q : Word →* X := FreeGroup.lift (Function.extend e (p ∘ FreeGroup.of) (fun _ => 1))
  have eq : q.comp r = p := by
    apply FreeGroup.ext_hom
    intro a
    simp only [MonoidHom.comp_apply, q, r, FreeGroup.lift_apply_of, Function.comp_apply,
      he.extend_apply]
  have hf : p.ker.FiniteIndex := by
    apply finite_index_of_common
    intro w hw
    have hv := h (r w) (fun n ρ => hw n (ρ.comp r))
    exact (DFunLike.congr_fun eq w).symm.trans (hX _ hv q)
  let := Subgroup.finiteIndex_iff_finite_quotient.mp hf
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective p hp).toEquiv

end MathlibExt.GroupTheory.LocallyFiniteVarietyLattice
