/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# The actual fibers of a compatible target family in an inverse diagram

Let $S=(K\to M\xrightarrow{p}I)$ be the given native short-complex diagram on
$\mathbb N^{\mathrm{op}}$, and $x_r\in I_r$ a compatible target family. The actual
fiber at $r$ is $\{m\in M_r\mid p_r(m)=x_r\}$. The original maps of $M$ restrict
to these fibers by the native naturality square for $p$ and compatibility of $x$.
This is the same actual diagram data, not a new inverse-limit model.

The image of a restricted fiber map is exactly the corresponding original
finite image of that middle fiber, after forgetting its membership proof. If
$S$ is short exact, every original fiber is nonempty by its actual epic projection.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR u

namespace CategoryTheory.Limits

variable {R : Type uR} [Ring R]
  (S : ShortComplex (OrderDual ℕ ⥤ ModuleCat.{u} R))
  (x : ∀ r : OrderDual ℕ, S.X₃.obj r)
  (hx : ∀ (r s : OrderDual ℕ) (f : r ⟶ s), S.X₃.map f (x r) = x s)

/-- **The actual compatible-target fiber functor.** For a ring $R$, the given
short-complex tower $S=(K\to M\xrightarrow{p}I)$ and compatible $x_r\in I_r$,
put $F_r=\{m\in M_r\mid p_r(m)=x_r\}$. Every map $f:r\to s$ is the restriction
of the original $M(f)$ to these actual fibers. -/
def sequentialActualLiftFiberFunctor : OrderDual ℕ ⥤ Type u where
  obj r := {m : S.X₂.obj r // (S.g.app r) m = x r}
  map {r s} f := ↾fun m => ⟨S.X₂.map f m.val, by
    have h := congrArg (fun g : S.X₂.obj r ⟶ S.X₃.obj s => g.hom m.val) (S.g.naturality f)
    change (S.g.app s) (S.X₂.map f m.val) = S.X₃.map f ((S.g.app r) m.val) at h
    exact h.trans ((congrArg (S.X₃.map f) m.property).trans (hx r s f))⟩
  map_id r := by
    apply ConcreteCategory.hom_ext
    intro m
    apply Subtype.ext
    change (S.X₂.map (𝟙 r)).hom m.val = m.val
    simp only [S.X₂.map_id, ModuleCat.hom_id, LinearMap.id_apply]
  map_comp {r s t} f g := by
    apply ConcreteCategory.hom_ext
    intro m
    apply Subtype.ext
    change (S.X₂.map (f ≫ g)).hom m.val = (S.X₂.map g).hom ((S.X₂.map f).hom m.val)
    simp only [S.X₂.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- **An actual restricted fiber image is its original middle image.** For
$f:r\to s$ and $z\in F_s$, membership in $\operatorname{im}(F(f))$ is equivalent
to $z\in M(f)(\{m\mid p_r(m)=x_r\})$ after taking the original middle value.

Source: derived here. -/
lemma sequentialActualLiftFiberFunctor_range_iff
    {r s : OrderDual ℕ} (f : r ⟶ s)
    (z : (sequentialActualLiftFiberFunctor S x hx).obj s) :
    z ∈ Set.range ((sequentialActualLiftFiberFunctor S x hx).map f) ↔
      z.val ∈ Set.image (S.X₂.map f) {m : S.X₂.obj r | (S.g.app r) m = x r} := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m.val, m.property, congrArg Subtype.val hm⟩
  · rintro ⟨m, hm, hval⟩
    exact ⟨⟨m, hm⟩, Subtype.ext hval⟩

/-- **Short exact original diagrams have nonempty actual target fibers.** For
$S=(0\to K\to M\xrightarrow{p}I\to0)$, the actual $p_r$ is epic; every compatible
prescribed target value $x_r$ has an original middle representative.

Source: derived here. -/
lemma sequentialActualLiftFiberFunctor_nonempty (hS : S.ShortExact) (r : OrderDual ℕ) :
    Nonempty ((sequentialActualLiftFiberFunctor S x hx).obj r) := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  have hs := hS.map ((evaluation (OrderDual ℕ) (ModuleCat R)).obj r)
  obtain ⟨m, hm⟩ := hs.moduleCat_surjective_g (x r)
  exact ⟨⟨m, hm⟩⟩

end CategoryTheory.Limits
