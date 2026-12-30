/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.Germ.Basic

/-!
# Equivariant selections

For a group `H` acting on a set `X`, `MulAction.exists_equivariant_selection` gives a map from `X`
to `H` which is equivariant on the points with trivial stabiliser.
`Subgroup.exists_ultralimit` is the case of sequences in a group up to equality along an
ultrafilter: it selects an element of a subgroup for every sequence.
-/

public section

/-- **Equivariant selection.** Let a group $H$ act on a set $X$. There is a map
$\theta : X \to H$ with $\theta(h x) = h\,\theta(x)$ for all $h \in H$ and all $x \in X$ with
trivial stabiliser. -/
theorem MulAction.exists_equivariant_selection (H X : Type*) [Group H] [MulAction H X] :
    ∃ θ : X → H, ∀ x, stabilizer H x = ⊥ → ∀ h : H, θ (h • x) = h * θ x := by
  let r : X → X := fun x => (Quotient.mk (orbitRel H X) x).out
  have hr : ∀ x, ∃ h : H, h • r x = x := fun x =>
    (orbitRel H X).symm (Quotient.exact (Quotient.out_eq _))
  choose θ hθ using hr
  refine ⟨θ, fun x hx h => ?_⟩
  have h1 : r (h • x) = r x :=
    congrArg Quotient.out (Quotient.sound ⟨h, rfl⟩ : Quotient.mk (orbitRel H X) (h • x) = _)
  have h2 : θ (h • x) • r x = h • x := h1 ▸ hθ (h • x)
  have h3 : h⁻¹ * θ (h • x) * (θ x)⁻¹ ∈ stabilizer H x := by
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff.2 (hθ x).symm, mul_smul, h2, inv_smul_smul]
  rw [hx, Subgroup.mem_bot, mul_inv_eq_one, inv_mul_eq_iff_eq_mul] at h3
  exact h3

/-- **Limits of sequences in a subgroup.** Let $H$ be a subgroup of a group $G$ and $U$ an
ultrafilter on a set $I$. There is a map $\theta$ from the set of families $(f_i)_{i \in I}$ of
elements of $G$ to $H$ such that $\theta(f) = \theta(f')$ whenever $f_i = f'_i$ for $U$-almost all
$i$, and $\theta(h f) = h\,\theta(f)$ for all $h \in H$. -/
theorem Subgroup.exists_ultralimit {G ι : Type*} [Group G] (H : Subgroup G) (U : Ultrafilter ι) :
    ∃ θ : (ι → G) → G, (∀ f, θ f ∈ H) ∧ (∀ f f', (∀ᶠ i in U, f i = f' i) → θ f = θ f') ∧
      ∀ h ∈ H, ∀ f, θ (fun i => h * f i) = h * θ f := by
  let act : MulAction H (Filter.Germ (U : Filter ι) G) :=
    { smul h x := ((h : G) : Filter.Germ (U : Filter ι) G) * x
      one_smul x := one_mul x
      mul_smul h k x := x.inductionOn fun f =>
        congrArg Filter.Germ.ofFun (funext fun i => mul_assoc (h : G) k (f i)) }
  obtain ⟨θ, hθ⟩ := MulAction.exists_equivariant_selection H (Filter.Germ (U : Filter ι) G)
  refine ⟨fun f => θ (f : Filter.Germ (U : Filter ι) G), fun f => (θ _).2, fun f f' h => ?_,
    fun h hh f => ?_⟩
  · exact congrArg (fun x => ((θ x : H) : G)) (Filter.Germ.coe_eq.2 h)
  · refine congrArg Subtype.val (hθ (f : Filter.Germ (U : Filter ι) G) ?_ ⟨h, hh⟩)
    refine (Subgroup.eq_bot_iff_forall _).2 fun k hk => ?_
    obtain ⟨i, hi⟩ := (Filter.Germ.coe_eq.1 hk).exists
    exact Subtype.ext (mul_eq_right.1 hi)

end
