/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialShortExactKernelBondingLifts
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Native sequential limit epimorphisms from actual kernel bonding epimorphisms

For a native short exact $R$-module diagram $0\to K\to M\to I\to0$ on
$\mathbb N^{\mathrm{op}}$, assume the actual maps $K_{r+1}\to K_r$ are epic.
The finite-error correction criterion gives compatible middle lifts of every
compatible target family. Mathlib's native type-limit constructor and the native
limit comparison for the forgetful functor realize those same families in the
actual module limits. Consequently the original native map
$\varprojlim M\to\varprojlim I$ is epic.

The actual kernel condition is an input on the diagram maps. No surjectivity of
the limit map, derived-limit vanishing or cochain model is assumed or constructed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

variable {R : Type*} [Ring R]

/-- **Consecutive compatibility gives every original tower square.** Let $R$
be a ring and $F:\mathbb N^{\mathrm{op}}\to R\text{-}\mathrm{Mod}$ a module tower.
If $y_r\in F_r$ satisfy $F(r+1\to r)y_{r+1}=y_r$, then
$F(f)y_r=y_s$ for every original arrow $f:r\to s$.

Source: derived here. -/
lemma originalSequentialValues_compatible_all_arrows
    (F : OrderDual ℕ ⥤ ModuleCat R) (y : ∀ r : ℕ, F.obj (r : OrderDual ℕ))
    (hy : ∀ r, F.map (originalSequentialBondArrow r) (y (r + 1)) = y r) :
    ∀ (r s : OrderDual ℕ) (f : @Quiver.Hom (OrderDual ℕ) inferInstance r s),
      F.map f (y (OrderDual.ofDual r)) = y (OrderDual.ofDual s) := by
  intro r s f
  let firstStage : ℕ := OrderDual.ofDual s
  have hrs : firstStage ≤ OrderDual.ofDual r := @leOfHom (OrderDual ℕ) _ r s f
  have hall : ∀ t : ℕ, firstStage ≤ t →
      ∀ g : @Quiver.Hom (OrderDual ℕ) inferInstance (OrderDual.toDual t) s,
      (F.map g).hom (y t) = y firstStage := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro g
      have hg : g = 𝟙 s := Subsingleton.elim _ _
      have hmap : F.map g = 𝟙 (F.obj s) :=
        (congrArg (fun k : @Quiver.Hom (OrderDual ℕ) inferInstance s s => F.map k) hg).trans
          (F.map_id s)
      exact (congrArg (fun k : F.obj s ⟶ F.obj s => k.hom (y firstStage)) hmap).trans
        (ModuleCat.id_apply (F.obj s) (y firstStage))
    | succ t ht ih =>
      intro g
      let a : @Quiver.Hom (OrderDual ℕ) inferInstance (OrderDual.toDual t) s :=
        @homOfLE (OrderDual ℕ) _ (OrderDual.toDual t) s ht
      have hg : originalSequentialBondArrow t ≫ a = g :=
        @Subsingleton.elim
          (@Quiver.Hom (OrderDual ℕ) inferInstance (OrderDual.toDual (t + 1 : ℕ)) s)
          (Preorder.subsingleton_hom (α := OrderDual ℕ) (OrderDual.toDual (t + 1 : ℕ)) s)
          (originalSequentialBondArrow t ≫ a) g
      have hmap : F.map g = F.map (originalSequentialBondArrow t) ≫ F.map a :=
        (congrArg
          (fun k : @Quiver.Hom (OrderDual ℕ) inferInstance (OrderDual.toDual (t + 1)) s =>
            F.map k) hg.symm).trans (F.map_comp (originalSequentialBondArrow t) a)
      have hcomp : (F.map g).hom (y (t + 1)) =
          (F.map a).hom ((F.map (originalSequentialBondArrow t)).hom (y (t + 1))) :=
        (congrArg (fun k : F.obj (OrderDual.toDual (t + 1)) ⟶ F.obj s => k.hom (y (t + 1)))
          hmap).trans (ModuleCat.comp_apply (F.map (originalSequentialBondArrow t)) (F.map a) (y (t + 1)))
      exact hcomp.trans
        ((congrArg (fun v : F.obj (OrderDual.toDual t) => (F.map a).hom v) (hy t)).trans (ih a))
  exact hall (OrderDual.ofDual r) hrs f

/-- **Epic actual kernel bonds make the original native limit map epic.** Let
$R$ be a ring and $S=(0\to K\xrightarrow{i}M\xrightarrow{p}I\to0)$ an actual
short exact module tower on $\mathbb N^{\mathrm{op}}$. If every original map
$K_{r+1}\to K_r$ is epic, then
$\operatorname{Epi}(\operatorname{limMap}(S.g):\varprojlim M\to\varprojlim I)$.
No limit-map epimorphism or derived-limit vanishing is an input.

Source: derived here. -/
lemma nativeSequentialLimitMap_epi_of_epi_kernel_bonds
    (S : ShortComplex (OrderDual ℕ ⥤ ModuleCat R)) (hS : S.ShortExact)
    (hkernel : ∀ r, Epi (S.X₁.map (originalSequentialBondArrow r))) :
    Epi (limMap S.g) := by
  apply (ModuleCat.epi_iff_surjective (limMap S.g)).2
  intro x
  let xv (r : ℕ) := limit.π S.X₃ (r : OrderDual ℕ) x
  have hx : ∀ r, S.X₃.map (originalSequentialBondArrow r) (xv (r + 1)) = xv r := by
    intro r
    have h := congrArg
      (fun f : limit S.X₃ ⟶ S.X₃.obj (r : OrderDual ℕ) => f.hom x)
      (limit.w S.X₃ (originalSequentialBondArrow r))
    exact h
  obtain ⟨y, hy, hybond⟩ := originalSequentialShortExact_compatibleLifts S hS xv hx hkernel
  let yt : ∀ r : OrderDual ℕ, (S.X₂ ⋙ forget (ModuleCat R)).obj r := fun r => y (r : ℕ)
  have hyt : ∀ (r s : OrderDual ℕ) (f : @Quiver.Hom (OrderDual ℕ) inferInstance r s),
      (S.X₂ ⋙ forget (ModuleCat R)).map f (yt r) = yt s :=
    originalSequentialValues_compatible_all_arrows S.X₂ y hybond
  let t := Types.Limit.mk (S.X₂ ⋙ forget (ModuleCat R)) yt hyt
  let e := preservesLimitIso (forget (ModuleCat R)) S.X₂
  let z : ↑(limit S.X₂) := ConcreteCategory.hom e.inv t
  have hz : ∀ r : OrderDual ℕ, limit.π S.X₂ r z = y (r : ℕ) := by
    intro r
    have h := congrArg
      (fun f : limit (S.X₂ ⋙ forget (ModuleCat R)) ⟶ (S.X₂ ⋙ forget (ModuleCat R)).obj r => f t)
      (preservesLimitIso_inv_π (forget (ModuleCat R)) S.X₂ r)
    change limit.π S.X₂ r z = limit.π (S.X₂ ⋙ forget (ModuleCat R)) r t at h
    exact h.trans (Types.Limit.π_mk (S.X₂ ⋙ forget (ModuleCat R)) yt hyt r)
  refine ⟨z, ?_⟩
  apply Concrete.limit_ext S.X₃ ((limMap S.g) z) x
  intro r
  have h := congrArg
    (fun f : limit S.X₂ ⟶ S.X₃.obj r => f.hom z) (limMap_π S.g r)
  change limit.π S.X₃ r ((limMap S.g) z) =
    (S.g.app r) (limit.π S.X₂ r z) at h
  exact h.trans
    ((congrArg (fun v : S.X₂.obj r => (S.g.app r).hom v) (hz r)).trans (hy (OrderDual.ofDual r)))

end CategoryTheory.Limits
