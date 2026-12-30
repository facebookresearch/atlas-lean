/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Hom
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Ray
public import Mathlib.Basic.Real.Basic

/-!
# The character sphere and the Bieri–Neumann–Strebel invariant

A character of a group `G` is a homomorphism into the reals under addition, written here as an
additive homomorphism `Additive G →+ ℝ`; these form a real vector space. The character sphere is
the set of its rays, Mathlib's `Module.Ray ℝ (Additive G →+ ℝ)`: nonzero characters up to
positive scaling. The Bieri–Neumann–Strebel invariant of `G` with respect to a set `X` of
elements is the set of rays `[χ]` for which the subgraph of the Cayley graph
`SimpleGraph.mulCayley X` induced on the elements where `χ` is nonnegative is connected.
-/

public section

namespace MathlibExt.GroupTheory.BieriNeumannStrebel

variable (G : Type*) [Group G]

/-- **The character sphere.** The character sphere $S(G)$ of a group $G$: the nonzero characters
$\chi \colon G \to \mathbb R$, written as additive homomorphisms `Additive G →+ ℝ`, up to positive
scaling, that is, the rays `Module.Ray ℝ (Additive G →+ ℝ)` of the real vector space of
characters. Two nonzero characters $\chi$ and $\psi$ give the same point exactly when
$\psi = c \chi$ for some real $c > 0$ (`CharacterSphere.mk_eq_mk_iff`).

Source: [B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, *Algorithmic recognition of
infinite cyclic extensions*, arXiv:1509.05879v2 (Section 6, equation (17) and the paragraph after
it, p. 12)][cavallo2016algorithmicArxivV2]. -/
abbrev CharacterSphere : Type _ :=
  Module.Ray ℝ (Additive G →+ ℝ)

variable {G}

/-- **The class of a nonzero character.** The point $[\chi]$ of the character sphere of $G$
given by a nonzero character $\chi \colon G \to \mathbb R$: its ray `rayOfNeZero ℝ χ hχ`. -/
abbrev CharacterSphere.mk (χ : Additive G →+ ℝ) (hχ : χ ≠ 0) : CharacterSphere G :=
  rayOfNeZero ℝ χ hχ

/-- Every point of the character sphere $S(G)$ is the class $[\chi]$ of some nonzero character
$\chi$ of $G$: take Mathlib's `Module.Ray.someVector`, with `Module.Ray.someVector_ne_zero` and
`Module.Ray.someVector_ray`. -/
theorem CharacterSphere.exists_mk (s : CharacterSphere G) :
    ∃ (χ : Additive G →+ ℝ) (hχ : χ ≠ 0), CharacterSphere.mk χ hχ = s :=
  ⟨s.someVector, s.someVector_ne_zero, s.someVector_ray⟩

/-- Two nonzero characters $\chi$ and $\psi$ of $G$ define the same point of the character sphere
exactly when $\psi = c \chi$ for some real $c > 0$: Mathlib's `ray_eq_iff` followed by
`exists_pos_left_iff_sameRay`, with the scalar equation flipped. -/
theorem CharacterSphere.mk_eq_mk_iff {χ ψ : Additive G →+ ℝ} (hχ : χ ≠ 0) (hψ : ψ ≠ 0) :
    CharacterSphere.mk χ hχ = CharacterSphere.mk ψ hψ ↔ ∃ c : ℝ, 0 < c ∧ ψ = c • χ := by
  rw [CharacterSphere.mk, CharacterSphere.mk, ray_eq_iff, ← exists_pos_left_iff_sameRay hχ hψ]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩

/-- A character and its multiple by a positive real take nonnegative values at the same
elements. -/
private lemma nonneg_smul_iff {c : ℝ} (hc : 0 < c) (χ : Additive G →+ ℝ) (g : G) :
    0 ≤ (c • χ) (Additive.ofMul g) ↔ 0 ≤ χ (Additive.ofMul g) := by
  rw [AddMonoidHom.smul_apply, smul_eq_mul]
  exact mul_nonneg_iff_of_pos_left hc

/-- **The Bieri–Neumann–Strebel invariant.** For a group $G$ and a set $X$ of elements of $G$,
the set $\Sigma^1(G, X)$ of the points $[\chi]$ of the character sphere of $G$ for which the
subgraph of the Cayley graph `SimpleGraph.mulCayley X` induced on the elements $g$ with
$\chi(g) \ge 0$ is connected. In the Cayley graph two distinct elements $g, h$ are adjacent when
$h = g x$ or $g = h x$ for some $x \in X$. The definition places no condition on $G$ or $X$;
the Bieri–Neumann–Strebel invariant of a finitely generated group is this set for a finite
generating set $X$.

Source: [B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, *Algorithmic recognition of
infinite cyclic extensions*, arXiv:1509.05879v2 (Section 6, equations (18) and (19) and
Definition 6.1, p. 12)][cavallo2016algorithmicArxivV2]. -/
def bnsInvariant (X : Set G) : Set (CharacterSphere G) :=
  {s | Quotient.liftOn s
    (fun χ : RayVector ℝ (Additive G →+ ℝ) => ((SimpleGraph.mulCayley X).induce
      {g : G | 0 ≤ χ.1 (Additive.ofMul g)}).Connected)
    (fun χ ψ hχψ => by
      obtain ⟨c, hc, h⟩ :=
        (exists_pos_left_iff_sameRay (R := ℝ) (x := χ.1) (y := ψ.1) χ.2 ψ.2).mpr hχψ
      have hset : {g : G | 0 ≤ ψ.1 (Additive.ofMul g)} = {g : G | 0 ≤ χ.1 (Additive.ofMul g)} := by
        ext g
        simp only [Set.mem_ofPred_eq, ← h]
        exact nonneg_smul_iff hc χ.1 g
      exact congrArg (fun S : Set G => ((SimpleGraph.mulCayley X).induce S).Connected)
        hset.symm)}

/-- The class $[\chi]$ of a nonzero character $\chi$ lies in the Bieri–Neumann–Strebel invariant
$\Sigma^1(G, X)$ exactly when the subgraph of the Cayley graph `SimpleGraph.mulCayley X` induced
on the elements $g$ with $\chi(g) \ge 0$ is connected. -/
theorem mk_mem_bnsInvariant_iff (X : Set G) {χ : Additive G →+ ℝ} (hχ : χ ≠ 0) :
    CharacterSphere.mk χ hχ ∈ bnsInvariant X ↔
      ((SimpleGraph.mulCayley X).induce {g : G | 0 ≤ χ (Additive.ofMul g)}).Connected :=
  Iff.rfl

end MathlibExt.GroupTheory.BieriNeumannStrebel
