/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Two-step nilpotent pro-ℓ quotients of absolute Galois groups

For a field $F$ and a natural number $\ell$, this file defines the maximal pro-$\ell$ quotient
$\mathcal{G}_F$ of the absolute Galois group of $F$, its closed lower central subgroups
$\mathcal{G}_F^{(2)}$ and $\mathcal{G}_F^{(3)}$, the quotients
$\mathcal{G}_F^a = \mathcal{G}_F / \mathcal{G}_F^{(2)}$ and
$\mathcal{G}_F^c = \mathcal{G}_F / \mathcal{G}_F^{(3)}$, the subgroup $\Delta_F$ of
$\mathcal{G}_F^c$, and the commutator pairing $\mathcal{G}_F^a \times \mathcal{G}_F^a \to \Delta_F$.

## Main definitions

* `proEllKernel F ℓ` and `ProEllGaloisGroup F ℓ`: the maximal pro-$\ell$ quotient
  $\mathcal{G}_F$ and the subgroup it is the quotient by.
* `lowerCentralTwo F ℓ` and `lowerCentralThree F ℓ`: $\mathcal{G}_F^{(2)}$ and
  $\mathcal{G}_F^{(3)}$.
* `ProEllAbelianQuotient F ℓ` and `ProEllTwoStepQuotient F ℓ`: $\mathcal{G}_F^a$ and
  $\mathcal{G}_F^c$.
* `twoStepCentralSubgroup F ℓ`: $\Delta_F$, and `twoStepCentralSubgroupEquiv F ℓ`:
  $\mathcal{G}_F^{(2)} / \mathcal{G}_F^{(3)} \cong \Delta_F$.
* `twoStepToAbelian F ℓ`: the projection $\mathcal{G}_F^c \to \mathcal{G}_F^a$.
* `commutatorPairing F ℓ`: the commutator pairing.

## Main results

* `twoStepToAbelian_surjective`, `ker_twoStepToAbelian` and `twoStepCentralSubgroup_le_center`:
  $1 \to \Delta_F \to \mathcal{G}_F^c \to \mathcal{G}_F^a \to 1$ is a central extension.
* `commutatorPairing_self`, `commutatorPairing_swap`, `commutatorPairing_mul_left`,
  `commutatorPairing_mul_right` and `continuous_commutatorPairing`: the pairing is alternating,
  antisymmetric, multiplicative in each argument and continuous.

## Conventions

The number $\ell$ is any natural number; the page takes $\ell$ prime with
$\ell \ne \operatorname{char} F$, where `ProEllGaloisGroup F ℓ` is the maximal pro-$\ell$
quotient; for $\ell = 0$ or $\ell = 1$ the quotient is trivial. The absolute Galois group is
Mathlib's `Field.absoluteGaloisGroup F`, the group of $F$-automorphisms of an algebraic closure
of $F$ with the Krull topology. The commutator of $g$ and $h$ is $[g, h] = g h g^{-1} h^{-1}$. The
group $\Delta_F = \mathcal{G}_F^{(2)} / \mathcal{G}_F^{(3)}$ is taken as the image of
$\mathcal{G}_F^{(2)}$ in $\mathcal{G}_F^c$.
-/

public noncomputable section

namespace MathlibExt.FieldTheory.ProEllAbelianByCentral

open Field
open scoped commutatorElement

variable (F : Type*) [Field F] (ℓ : ℕ)

/-- **Kernel of the maximal pro-$\ell$ quotient.** Let $F$ be a field with absolute Galois group
$G_F$ (Mathlib's `Field.absoluteGaloisGroup F`: the $F$-automorphisms of an algebraic closure of
$F$, with the Krull topology), and let $\ell$ be a natural number. This is the intersection of the
open normal subgroups $N$ of $G_F$ whose index $[G_F : N]$ is a power of $\ell$. For $\ell$ prime it
is the kernel of the maximal pro-$\ell$ quotient of $G_F$; the repository page cited below takes
$\ell$ prime with $\ell \ne \operatorname{char} F$. For $\ell = 0$ or $\ell = 1$ it is all of
$G_F$.

This encoding, through Mathlib's absolute Galois group of an algebraic closure, is introduced here.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
def proEllKernel : Subgroup (absoluteGaloisGroup F) :=
  ⨅ N : {N : OpenNormalSubgroup (absoluteGaloisGroup F) //
      ∃ k : ℕ, N.toOpenSubgroup.toSubgroup.index = ℓ ^ k},
    N.1.toOpenSubgroup.toSubgroup

/-- The subgroup `proEllKernel F ℓ` is normal, as an intersection of normal subgroups. -/
instance : (proEllKernel F ℓ).Normal :=
  Subgroup.normal_iInf_normal fun N => N.1.isNormal'

/-- **Membership in the kernel of the maximal pro-$\ell$ quotient.** Let $F$ be a field with
absolute Galois group $G_F$ (Mathlib's `Field.absoluteGaloisGroup F`, with the Krull topology) and
let $\ell$ be a natural number. An element $g$ of $G_F$ lies in the intersection of the open normal
subgroups of $G_F$ of index a power of $\ell$ (`proEllKernel F ℓ`; for $\ell$ prime, the kernel of
the maximal pro-$\ell$ quotient of $G_F$) exactly when it lies in every open normal subgroup $N$ of
$G_F$ whose index $[G_F : N]$ is a power of $\ell$.

A specialization of `Subgroup.mem_iInf`.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
theorem mem_proEllKernel {g : absoluteGaloisGroup F} :
    g ∈ proEllKernel F ℓ ↔ ∀ N : OpenNormalSubgroup (absoluteGaloisGroup F),
      (∃ k : ℕ, N.toOpenSubgroup.toSubgroup.index = ℓ ^ k) → g ∈ N.toOpenSubgroup.toSubgroup := by
  unfold proEllKernel
  rw [Subgroup.mem_iInf]
  exact ⟨fun h N hN => h ⟨N, hN⟩, fun h N => h N.1 N.2⟩

/-- **Maximal pro-$\ell$ quotient of the absolute Galois group.** Let $F$ be a field with absolute
Galois group $G_F$ (Mathlib's `Field.absoluteGaloisGroup F`, with the Krull topology), and let
$\ell$ be a natural number. The group $\mathcal{G}_F$ is the quotient of $G_F$ by the
intersection of the open normal subgroups of $G_F$ whose index is a power of $\ell$
(`proEllKernel F ℓ`), with the quotient topology. For $\ell$ prime it is the maximal pro-$\ell$
quotient of $G_F$; the repository page cited below takes $\ell$ prime with
$\ell \ne \operatorname{char} F$. For $\ell = 0$ or $\ell = 1$ it is trivial.

This encoding, through Mathlib's absolute Galois group of an algebraic closure, is introduced here.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
abbrev ProEllGaloisGroup : Type _ :=
  absoluteGaloisGroup F ⧸ proEllKernel F ℓ

/-- **Second closed lower central subgroup.** Let $F$ be a field, $\ell$ a natural number and
$\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of $F$
(`ProEllGaloisGroup F ℓ`). The subgroup $\mathcal{G}_F^{(2)} =
\overline{[\mathcal{G}_F, \mathcal{G}_F]}$ is the topological closure of the subgroup generated by
the commutators $[g, h] = g h g^{-1} h^{-1}$ of elements $g, h$ of $\mathcal{G}_F$.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
abbrev lowerCentralTwo : Subgroup (ProEllGaloisGroup F ℓ) :=
  (commutator (ProEllGaloisGroup F ℓ)).topologicalClosure

/-- **Third closed lower central subgroup.** Let $F$ be a field, $\ell$ a natural number,
$\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of $F$
(`ProEllGaloisGroup F ℓ`) and $\mathcal{G}_F^{(2)}$ the closure of its commutator subgroup
(`lowerCentralTwo F ℓ`). The subgroup $\mathcal{G}_F^{(3)} =
\overline{[\mathcal{G}_F, \mathcal{G}_F^{(2)}]}$ is the topological closure of the subgroup
generated by the commutators $[g, h] = g h g^{-1} h^{-1}$ with $g \in \mathcal{G}_F$ and
$h \in \mathcal{G}_F^{(2)}$.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
def lowerCentralThree : Subgroup (ProEllGaloisGroup F ℓ) :=
  ⁅(⊤ : Subgroup (ProEllGaloisGroup F ℓ)), lowerCentralTwo F ℓ⁆.topologicalClosure

/-- The subgroup `lowerCentralThree F ℓ` is normal, as the closure of a commutator of normal
subgroups. -/
instance : (lowerCentralThree F ℓ).Normal := by
  unfold lowerCentralThree
  exact Subgroup.is_normal_topologicalClosure _

/-- **Maximal pro-$\ell$ abelian Galois quotient.** Let $F$ be a field, $\ell$ a natural number,
$\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of $F$
(`ProEllGaloisGroup F ℓ`) and $\mathcal{G}_F^{(2)}$ the closure of its commutator subgroup
(`lowerCentralTwo F ℓ`). The group $\mathcal{G}_F^a = \mathcal{G}_F / \mathcal{G}_F^{(2)}$ is the
quotient, with the quotient topology; it is Mathlib's `TopologicalAbelianization` of
$\mathcal{G}_F$.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
abbrev ProEllAbelianQuotient : Type _ :=
  TopologicalAbelianization (ProEllGaloisGroup F ℓ)

/-- **Two-step nilpotent pro-$\ell$ Galois quotient.** Let $F$ be a field, $\ell$ a natural
number, $\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of $F$
(`ProEllGaloisGroup F ℓ`) and $\mathcal{G}_F^{(3)} =
\overline{[\mathcal{G}_F, \mathcal{G}_F^{(2)}]}$ its third closed lower central subgroup
(`lowerCentralThree F ℓ`). The group $\mathcal{G}_F^c = \mathcal{G}_F / \mathcal{G}_F^{(3)}$ is
the quotient, with the quotient topology.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
abbrev ProEllTwoStepQuotient : Type _ :=
  ProEllGaloisGroup F ℓ ⧸ lowerCentralThree F ℓ

/-- **The subgroup $\Delta_F$ of the two-step quotient.** Let $F$ be a field, $\ell$ a natural
number, $\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of $F$
(`ProEllGaloisGroup F ℓ`), $\mathcal{G}_F^{(2)} \supseteq \mathcal{G}_F^{(3)}$ its second and
third closed lower central subgroups, and $\mathcal{G}_F^c = \mathcal{G}_F / \mathcal{G}_F^{(3)}$
(`ProEllTwoStepQuotient F ℓ`). The subgroup $\Delta_F$ of $\mathcal{G}_F^c$ is the image of
$\mathcal{G}_F^{(2)}$ under the quotient map, that is, $\mathcal{G}_F^{(2)} / \mathcal{G}_F^{(3)}$.

The encoding of $\Delta_F$ as a subgroup of $\mathcal{G}_F^c$ is introduced here.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
def twoStepCentralSubgroup : Subgroup (ProEllTwoStepQuotient F ℓ) :=
  (lowerCentralTwo F ℓ).map (QuotientGroup.mk' (lowerCentralThree F ℓ))

/-- **The third closed lower central subgroup lies in the second.** Let $F$ be a field, $\ell$ a
natural number and $\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of
$F$ (`ProEllGaloisGroup F ℓ`). Then $\mathcal{G}_F^{(3)} =
\overline{[\mathcal{G}_F, \mathcal{G}_F^{(2)}]}$ is contained in $\mathcal{G}_F^{(2)} =
\overline{[\mathcal{G}_F, \mathcal{G}_F]}$.

A specialization of `Subgroup.topologicalClosure_minimal`, with
`Subgroup.commutator_le_right`. -/
theorem lowerCentralThree_le : lowerCentralThree F ℓ ≤ lowerCentralTwo F ℓ :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_right _ _)
    (Subgroup.isClosed_topologicalClosure _)

/-- **Commutator pairing on the abelian quotient.** Let $F$ be a field, $\ell$ a natural number,
$\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of $F$
(`ProEllGaloisGroup F ℓ`), $\mathcal{G}_F^a = \mathcal{G}_F / \mathcal{G}_F^{(2)}$
(`ProEllAbelianQuotient F ℓ`), $\mathcal{G}_F^c = \mathcal{G}_F / \mathcal{G}_F^{(3)}$
(`ProEllTwoStepQuotient F ℓ`) and $\Delta_F \subseteq \mathcal{G}_F^c$ the image of
$\mathcal{G}_F^{(2)}$ (`twoStepCentralSubgroup F ℓ`). The pairing sends $(a, b)$ in
$\mathcal{G}_F^a \times \mathcal{G}_F^a$ to the commutator
$[\tilde a, \tilde b] = \tilde a \tilde b \tilde a^{-1} \tilde b^{-1}$ in $\mathcal{G}_F^c$ of
lifts $\tilde a, \tilde b \in \mathcal{G}_F^c$ of $a$ and $b$ (the images of lifts to
$\mathcal{G}_F$); this commutator lies in $\Delta_F$ and does not depend on the lifts.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
def commutatorPairing (a b : ProEllAbelianQuotient F ℓ) : twoStepCentralSubgroup F ℓ :=
  Quotient.lift₂ (s₁ := QuotientGroup.leftRel (lowerCentralTwo F ℓ))
    (s₂ := QuotientGroup.leftRel (lowerCentralTwo F ℓ))
    (fun x y : ProEllGaloisGroup F ℓ =>
      ⟨QuotientGroup.mk' (lowerCentralThree F ℓ) ⁅x, y⁆, ⁅x, y⁆,
        Subgroup.le_topologicalClosure _
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)), rfl⟩)
    (fun a₁ b₁ a₂ b₂ ha hb => by
      have hu : a₁⁻¹ * a₂ ∈ lowerCentralTwo F ℓ := QuotientGroup.leftRel_apply.mp ha
      have hv : b₁⁻¹ * b₂ ∈ lowerCentralTwo F ℓ := QuotientGroup.leftRel_apply.mp hb
      -- Commutators with an element of `𝒢_F^(2)` lie in `𝒢_F^(3)`.
      have h3 (g : ProEllGaloisGroup F ℓ) {w : ProEllGaloisGroup F ℓ}
          (hw : w ∈ lowerCentralTwo F ℓ) : ⁅g, w⁆ ∈ lowerCentralThree F ℓ :=
        Subgroup.le_topologicalClosure _
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hw)
      refine Subtype.ext (QuotientGroup.eq.mpr ?_)
      have e : ⁅a₁, b₁⁆⁻¹ * ⁅a₂, b₂⁆ =
          (⁅a₁, b₁⁆⁻¹ * a₁) * ⁅b₁, a₁⁻¹ * a₂⁆⁻¹ * (⁅a₁, b₁⁆⁻¹ * a₁)⁻¹ *
            (b₁ * ⁅a₂, b₁⁻¹ * b₂⁆ * b₁⁻¹) := by
        simp only [commutatorElement_def]
        group
      rw [e]
      have hN : (lowerCentralThree F ℓ).Normal := inferInstance
      exact mul_mem (hN.conj_mem _ (inv_mem (h3 b₁ hu)) _) (hN.conj_mem _ (h3 a₂ hv) _))
    a b

/-! ### The central extension -/

/-- **Projection from the two-step quotient onto the abelian quotient.** Let $F$ be a field,
$\ell$ a natural number, $\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois
group of $F$ (`ProEllGaloisGroup F ℓ`), $\mathcal{G}_F^c = \mathcal{G}_F / \mathcal{G}_F^{(3)}$
(`ProEllTwoStepQuotient F ℓ`) and $\mathcal{G}_F^a = \mathcal{G}_F / \mathcal{G}_F^{(2)}$
(`ProEllAbelianQuotient F ℓ`). As $\mathcal{G}_F^{(3)} \subseteq \mathcal{G}_F^{(2)}$, the
homomorphism $\mathcal{G}_F^c \to \mathcal{G}_F^a$ sends the class of $g \in \mathcal{G}_F$
modulo $\mathcal{G}_F^{(3)}$ to its class modulo $\mathcal{G}_F^{(2)}$.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
def twoStepToAbelian : ProEllTwoStepQuotient F ℓ →* ProEllAbelianQuotient F ℓ :=
  QuotientGroup.lift (lowerCentralThree F ℓ) (QuotientGroup.mk' (lowerCentralTwo F ℓ))
    (by rw [QuotientGroup.ker_mk']; exact lowerCentralThree_le F ℓ)

/-- **The projection onto the abelian quotient on classes.** Let $F$ be a field, $\ell$ a natural
number and $\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of $F$
(`ProEllGaloisGroup F ℓ`). For $a \in \mathcal{G}_F$, the homomorphism $\mathcal{G}_F^c =
\mathcal{G}_F / \mathcal{G}_F^{(3)} \to \mathcal{G}_F^a = \mathcal{G}_F / \mathcal{G}_F^{(2)}$
(`twoStepToAbelian F ℓ`) sends the class of $a$ modulo $\mathcal{G}_F^{(3)}$ to the class of $a$
modulo $\mathcal{G}_F^{(2)}$.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
theorem twoStepToAbelian_mk (a : ProEllGaloisGroup F ℓ) :
    twoStepToAbelian F ℓ (QuotientGroup.mk a) =
      (QuotientGroup.mk a : ProEllAbelianQuotient F ℓ) := by
  unfold twoStepToAbelian
  rfl

/-- **The projection onto the abelian quotient is surjective.** Let $F$ be a field, $\ell$ a
natural number and $\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of
$F$. The homomorphism $\mathcal{G}_F^c = \mathcal{G}_F / \mathcal{G}_F^{(3)} \to \mathcal{G}_F^a =
\mathcal{G}_F / \mathcal{G}_F^{(2)}$ sending the class of $g$ modulo $\mathcal{G}_F^{(3)}$ to its
class modulo $\mathcal{G}_F^{(2)}$ (`twoStepToAbelian F ℓ`) is surjective.

A specialization of `QuotientGroup.lift_surjective_of_surjective`.

Source: as stated on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
theorem twoStepToAbelian_surjective : Function.Surjective (twoStepToAbelian F ℓ) :=
  QuotientGroup.lift_surjective_of_surjective _ _ (QuotientGroup.mk'_surjective _) _

/-- **The kernel of the projection onto the abelian quotient is $\Delta_F$.** Let $F$ be a field,
$\ell$ a natural number, $\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois
group of $F$, $\mathcal{G}_F^c = \mathcal{G}_F / \mathcal{G}_F^{(3)}$ and $\mathcal{G}_F^a =
\mathcal{G}_F / \mathcal{G}_F^{(2)}$. The kernel of the homomorphism $\mathcal{G}_F^c \to
\mathcal{G}_F^a$ sending the class of $g$ modulo $\mathcal{G}_F^{(3)}$ to its class modulo
$\mathcal{G}_F^{(2)}$ (`twoStepToAbelian F ℓ`) is $\Delta_F$, the image of $\mathcal{G}_F^{(2)}$
in $\mathcal{G}_F^c$ (`twoStepCentralSubgroup F ℓ`).

A specialization of `QuotientGroup.ker_lift`, with `QuotientGroup.ker_mk'`.

Source: as stated on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
theorem ker_twoStepToAbelian : (twoStepToAbelian F ℓ).ker = twoStepCentralSubgroup F ℓ := by
  change (QuotientGroup.lift (lowerCentralThree F ℓ) (QuotientGroup.mk' (lowerCentralTwo F ℓ))
    _).ker = _
  rw [QuotientGroup.ker_lift, QuotientGroup.ker_mk']
  rfl

/-- **$\Delta_F$ is central in the two-step quotient.** Let $F$ be a field, $\ell$ a natural
number, $\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of $F$,
$\mathcal{G}_F^c = \mathcal{G}_F / \mathcal{G}_F^{(3)}$ (`ProEllTwoStepQuotient F ℓ`) and
$\Delta_F \subseteq \mathcal{G}_F^c$ the image of $\mathcal{G}_F^{(2)}$
(`twoStepCentralSubgroup F ℓ`). Then $\Delta_F$ is contained in the center of
$\mathcal{G}_F^c$.

Source: as stated on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
theorem twoStepCentralSubgroup_le_center :
    twoStepCentralSubgroup F ℓ ≤ Subgroup.center (ProEllTwoStepQuotient F ℓ) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro z
  induction z using QuotientGroup.induction_on with
  | H a =>
    change (QuotientGroup.mk (a * v) : ProEllTwoStepQuotient F ℓ) = QuotientGroup.mk (v * a)
    refine QuotientGroup.eq.mpr ?_
    have e : (a * v)⁻¹ * (v * a) = ⁅a⁻¹, v⁻¹⁆⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact inv_mem (Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top a⁻¹) (inv_mem hv)))

/-- **$\Delta_F$ is the quotient of the second by the third closed lower central subgroup.** Let
$F$ be a field, $\ell$ a natural number, $\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the
absolute Galois group of $F$, $\mathcal{G}_F^{(2)} \supseteq \mathcal{G}_F^{(3)}$ its second and
third closed lower central subgroups and $\Delta_F$ the image of $\mathcal{G}_F^{(2)}$ in
$\mathcal{G}_F^c = \mathcal{G}_F / \mathcal{G}_F^{(3)}$ (`twoStepCentralSubgroup F ℓ`). The
isomorphism $\mathcal{G}_F^{(2)} / \mathcal{G}_F^{(3)} \cong \Delta_F$ sends the class of
$v \in \mathcal{G}_F^{(2)}$ to the class of $v$ modulo $\mathcal{G}_F^{(3)}$.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
def twoStepCentralSubgroupEquiv :
    lowerCentralTwo F ℓ ⧸ (lowerCentralThree F ℓ).subgroupOf (lowerCentralTwo F ℓ) ≃*
      twoStepCentralSubgroup F ℓ :=
  let φ : lowerCentralTwo F ℓ →* twoStepCentralSubgroup F ℓ :=
    (QuotientGroup.mk' (lowerCentralThree F ℓ)).subgroupMap (lowerCentralTwo F ℓ)
  have hker : (lowerCentralThree F ℓ).subgroupOf (lowerCentralTwo F ℓ) = φ.ker := by
    ext v
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    exact (QuotientGroup.eq_one_iff (v : ProEllGaloisGroup F ℓ)).symm
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ
      (MonoidHom.subgroupMap_surjective (QuotientGroup.mk' (lowerCentralThree F ℓ))
        (lowerCentralTwo F ℓ)))

/-- **The isomorphism onto $\Delta_F$ on classes.** Let $F$ be a field, $\ell$ a natural number,
$\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of $F$
(`ProEllGaloisGroup F ℓ`), $\mathcal{G}_F^{(2)} \supseteq \mathcal{G}_F^{(3)}$ its second and third
closed lower central subgroups and $\Delta_F$ the image of $\mathcal{G}_F^{(2)}$ in
$\mathcal{G}_F^c = \mathcal{G}_F / \mathcal{G}_F^{(3)}$ (`twoStepCentralSubgroup F ℓ`). For
$v \in \mathcal{G}_F^{(2)}$, the isomorphism
$\mathcal{G}_F^{(2)} / \mathcal{G}_F^{(3)} \cong \Delta_F$ (`twoStepCentralSubgroupEquiv F ℓ`)
sends the class of $v$ to the class of $v$ modulo $\mathcal{G}_F^{(3)}$, as an element of
$\mathcal{G}_F^c$.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
theorem coe_twoStepCentralSubgroupEquiv_mk (v : lowerCentralTwo F ℓ) :
    ((twoStepCentralSubgroupEquiv F ℓ (QuotientGroup.mk v) : twoStepCentralSubgroup F ℓ) :
      ProEllTwoStepQuotient F ℓ) = QuotientGroup.mk (v : ProEllGaloisGroup F ℓ) := by
  unfold twoStepCentralSubgroupEquiv
  rfl

/-! ### The commutator pairing -/

/-- **The commutator pairing on representatives.** Let $F$ be a field, $\ell$ a natural number,
$\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of $F$
(`ProEllGaloisGroup F ℓ`) and $[\cdot, \cdot] \colon \mathcal{G}_F^a \times \mathcal{G}_F^a \to
\Delta_F$ the commutator pairing (`commutatorPairing F ℓ`), with $\mathcal{G}_F^a =
\mathcal{G}_F / \mathcal{G}_F^{(2)}$ and $\Delta_F \subseteq \mathcal{G}_F^c = \mathcal{G}_F /
\mathcal{G}_F^{(3)}$ the image of $\mathcal{G}_F^{(2)}$. For $a, b \in \mathcal{G}_F$, the
pairing of the classes of $a$ and $b$ modulo $\mathcal{G}_F^{(2)}$ is, as an element of
$\mathcal{G}_F^c$, the class of the commutator $[a, b] = a b a^{-1} b^{-1}$ modulo
$\mathcal{G}_F^{(3)}$.

Source: as defined on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
theorem coe_commutatorPairing_mk (a b : ProEllGaloisGroup F ℓ) :
    ((commutatorPairing F ℓ (QuotientGroup.mk a) (QuotientGroup.mk b) :
        twoStepCentralSubgroup F ℓ) : ProEllTwoStepQuotient F ℓ) = QuotientGroup.mk ⁅a, b⁆ := by
  unfold commutatorPairing
  rfl

-- Classes of elements of `𝒢_F^(2)` commute with every class in `𝒢_F^c`.
private theorem mk_comm (g : ProEllGaloisGroup F ℓ) {v : ProEllGaloisGroup F ℓ}
    (hv : v ∈ lowerCentralTwo F ℓ) :
    (QuotientGroup.mk g : ProEllTwoStepQuotient F ℓ) * QuotientGroup.mk v =
      QuotientGroup.mk v * QuotientGroup.mk g :=
  Subgroup.mem_center_iff.mp (twoStepCentralSubgroup_le_center F ℓ ⟨v, hv, rfl⟩) _

/-- **The commutator pairing is alternating.** Let $F$ be a field, $\ell$ a natural number,
$\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of $F$ and
$[\cdot, \cdot] \colon \mathcal{G}_F^a \times \mathcal{G}_F^a \to \Delta_F$ the commutator pairing
(`commutatorPairing F ℓ`), with $\mathcal{G}_F^a = \mathcal{G}_F / \mathcal{G}_F^{(2)}$ and
$\Delta_F \subseteq \mathcal{G}_F / \mathcal{G}_F^{(3)}$ the image of $\mathcal{G}_F^{(2)}$. Then
$[x, x] = 1$ for every $x \in \mathcal{G}_F^a$.

A specialization of `commutatorElement_self`.

Source: as stated on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
theorem commutatorPairing_self (x : ProEllAbelianQuotient F ℓ) :
    commutatorPairing F ℓ x x = 1 := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    apply Subtype.ext
    rw [coe_commutatorPairing_mk, commutatorElement_self, QuotientGroup.mk_one]
    rfl

/-- **The commutator pairing is antisymmetric.** Let $F$ be a field, $\ell$ a natural number,
$\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of $F$ and
$[\cdot, \cdot] \colon \mathcal{G}_F^a \times \mathcal{G}_F^a \to \Delta_F$ the commutator pairing
(`commutatorPairing F ℓ`), with $\mathcal{G}_F^a = \mathcal{G}_F / \mathcal{G}_F^{(2)}$ and
$\Delta_F \subseteq \mathcal{G}_F / \mathcal{G}_F^{(3)}$ the image of $\mathcal{G}_F^{(2)}$. Then
$[y, x] = [x, y]^{-1}$ for all $x, y \in \mathcal{G}_F^a$.

A specialization of `commutatorElement_inv`. -/
theorem commutatorPairing_swap (x y : ProEllAbelianQuotient F ℓ) :
    commutatorPairing F ℓ y x = (commutatorPairing F ℓ x y)⁻¹ := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      apply Subtype.ext
      rw [Subgroup.coe_inv, coe_commutatorPairing_mk, coe_commutatorPairing_mk,
        ← QuotientGroup.mk_inv, commutatorElement_inv]

/-- **The commutator pairing is multiplicative in the first argument.** Let $F$ be a field, $\ell$
a natural number, $\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of
$F$ and $[\cdot, \cdot] \colon \mathcal{G}_F^a \times \mathcal{G}_F^a \to \Delta_F$ the commutator
pairing (`commutatorPairing F ℓ`), with $\mathcal{G}_F^a = \mathcal{G}_F / \mathcal{G}_F^{(2)}$
and $\Delta_F \subseteq \mathcal{G}_F / \mathcal{G}_F^{(3)}$ the image of $\mathcal{G}_F^{(2)}$.
Then $[x y, z] = [x, z] [y, z]$ for all $x, y, z \in \mathcal{G}_F^a$.

Source: as stated on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
theorem commutatorPairing_mul_left (x y z : ProEllAbelianQuotient F ℓ) :
    commutatorPairing F ℓ (x * y) z = commutatorPairing F ℓ x z * commutatorPairing F ℓ y z := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      induction z using QuotientGroup.induction_on with
      | H c =>
        apply Subtype.ext
        rw [Subgroup.coe_mul, ← QuotientGroup.mk_mul, coe_commutatorPairing_mk,
          coe_commutatorPairing_mk, coe_commutatorPairing_mk]
        have e : ⁅a * b, c⁆ = a * ⁅b, c⁆ * a⁻¹ * ⁅a, c⁆ := by
          simp only [commutatorElement_def]
          group
        have hbc : ⁅b, c⁆ ∈ lowerCentralTwo F ℓ := Subgroup.le_topologicalClosure _
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top c))
        rw [e, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          QuotientGroup.mk_inv, mk_comm F ℓ a hbc, mul_inv_cancel_right, mk_comm F ℓ ⁅a, c⁆ hbc]

/-- **The commutator pairing is multiplicative in the second argument.** Let $F$ be a field,
$\ell$ a natural number, $\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois
group of $F$ and $[\cdot, \cdot] \colon \mathcal{G}_F^a \times \mathcal{G}_F^a \to \Delta_F$ the
commutator pairing (`commutatorPairing F ℓ`), with $\mathcal{G}_F^a = \mathcal{G}_F /
\mathcal{G}_F^{(2)}$ and $\Delta_F \subseteq \mathcal{G}_F / \mathcal{G}_F^{(3)}$ the image of
$\mathcal{G}_F^{(2)}$. Then $[x, y z] = [x, y] [x, z]$ for all $x, y, z \in \mathcal{G}_F^a$.

Source: as stated on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
theorem commutatorPairing_mul_right (x y z : ProEllAbelianQuotient F ℓ) :
    commutatorPairing F ℓ x (y * z) = commutatorPairing F ℓ x y * commutatorPairing F ℓ x z := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      induction z using QuotientGroup.induction_on with
      | H c =>
        apply Subtype.ext
        rw [Subgroup.coe_mul, ← QuotientGroup.mk_mul, coe_commutatorPairing_mk,
          coe_commutatorPairing_mk, coe_commutatorPairing_mk]
        have e : ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) := by
          simp only [commutatorElement_def]
          group
        have hac : ⁅a, c⁆ ∈ lowerCentralTwo F ℓ := Subgroup.le_topologicalClosure _
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top c))
        rw [e, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          QuotientGroup.mk_inv, mk_comm F ℓ b hac, mul_inv_cancel_right]

/-- **The commutator pairing is continuous.** Let $F$ be a field, $\ell$ a natural number,
$\mathcal{G}_F$ the maximal pro-$\ell$ quotient of the absolute Galois group of $F$ (with the
quotient of the Krull topology) and $[\cdot, \cdot] \colon \mathcal{G}_F^a \times
\mathcal{G}_F^a \to \Delta_F$ the commutator pairing (`commutatorPairing F ℓ`), with
$\mathcal{G}_F^a = \mathcal{G}_F / \mathcal{G}_F^{(2)}$ carrying the quotient topology and
$\Delta_F \subseteq \mathcal{G}_F / \mathcal{G}_F^{(3)}$ the subspace topology of the quotient
topology. Then $(x, y) \mapsto [x, y]$ is continuous on $\mathcal{G}_F^a \times \mathcal{G}_F^a$.

Source: as stated on the repository page
[Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/AlgebraicGeometry/nonarchimedean-geometry/anabelian-galois-theory/pro-l-abelian-by-central-galois-quotient.md),
which credits [Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*
(Section 2, pp. 404–408)][bogomolov2008reconstruction] (not read; unverified). -/
theorem continuous_commutatorPairing :
    Continuous (fun p : ProEllAbelianQuotient F ℓ × ProEllAbelianQuotient F ℓ =>
      commutatorPairing F ℓ p.1 p.2) := by
  rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap
    QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff,
    Topology.IsInducing.subtypeVal.continuous_iff]
  change Continuous (fun q : ProEllGaloisGroup F ℓ × ProEllGaloisGroup F ℓ =>
    (QuotientGroup.mk ⁅q.1, q.2⁆ : ProEllTwoStepQuotient F ℓ))
  simp only [commutatorElement_def]
  exact QuotientGroup.continuous_mk.comp (by fun_prop)

end MathlibExt.FieldTheory.ProEllAbelianByCentral
