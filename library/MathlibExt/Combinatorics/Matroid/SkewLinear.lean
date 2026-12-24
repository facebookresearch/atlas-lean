/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Opposite
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Representing finite matroids over division rings

We use right scalar multiplication, encoded by a left action of the opposite ring.
The ground type, the scalars and the ambient module may lie in different universes.
-/

namespace Matroid

universe u v w

variable {α : Type v}

/-- A representation of a finite matroid `M` over a division ring `D` assigns a vector in
one right `D`-module to each ground element. A subset of the ground set is independent in `M`
if and only if its vectors, indexed by the elements of that subset, are linearly independent
over the opposite ring `Dᵐᵒᵖ`.

Source: [K. Bérczi, B. Gehér, A. Imolay, L. Lovász, C. Padró and T. Schwarcz,
*Interaction between skew-representability, tensor products, extension properties, and rank
inequalities* (arXiv:2507.10709v2, §2, definitions of representability before
Proposition 2.5)][berczi2026skewRepresentability].

Source: [L. Kühne, R. Pendavingh and G. Yashfe, *Von Staudt constructions for skew-linear and
multilinear matroids* (§2, Definition 2.1)][kuehne2020vonStaudt] (not read; unverified). -/
public structure DivisionRingRepresentation (D : Type u) [DivisionRing D] (M : Matroid α)
    [M.Finite] where
  /-- Ambient space of the vectors. -/
  V : Type w
  /-- Addition of vectors. -/
  [addCommGroup : AddCommGroup V]
  /-- Right module structure over `D`. -/
  [module : Module Dᵐᵒᵖ V]
  /-- Vector assigned to each element of the ground set. -/
  vec : M.E → V
  /-- Matroid independence agrees with linear independence of the indexed family. -/
  indep_iff (S : Set M.E) : M.Indep (Subtype.val '' S) ↔ LinearIndepOn Dᵐᵒᵖ vec S

attribute [instance] DivisionRingRepresentation.addCommGroup DivisionRingRepresentation.module

/-- A finite matroid is representable over `D` if it has a representation in a right
`D`-module in the chosen universe.

Source: [K. Bérczi, B. Gehér, A. Imolay, L. Lovász, C. Padró and T. Schwarcz,
*Interaction between skew-representability, tensor products, extension properties, and rank
inequalities* (arXiv:2507.10709v2, §2, definitions of representability before
Proposition 2.5)][berczi2026skewRepresentability].

Source: [L. Kühne, R. Pendavingh and G. Yashfe, *Von Staudt constructions for skew-linear and
multilinear matroids* (§2, definitions following Definition 2.1)][kuehne2020vonStaudt]
(not read; unverified). -/
public def IsRepresentableOver (D : Type u) [DivisionRing D] (M : Matroid α)
    [M.Finite] : Prop :=
  Nonempty (DivisionRingRepresentation.{u, v, w} D M)

public theorem isRepresentableOver_iff (D : Type u) [DivisionRing D] (M : Matroid α) [M.Finite] :
    IsRepresentableOver.{u, v, w} D M ↔ Nonempty (DivisionRingRepresentation.{u, v, w} D M) :=
  Iff.rfl

/-- A finite matroid is skew-linear if it is representable over some division ring.
The universes of the division ring and the right module are parameters.

Source: [K. Bérczi, B. Gehér, A. Imolay, L. Lovász, C. Padró and T. Schwarcz,
*Interaction between skew-representability, tensor products, extension properties, and rank
inequalities* (arXiv:2507.10709v2, §2, definitions of representability before
Proposition 2.5)][berczi2026skewRepresentability].

Source: [L. Kühne, R. Pendavingh and G. Yashfe, *Von Staudt constructions for skew-linear and
multilinear matroids* (§2, definitions following Definition 2.1)][kuehne2020vonStaudt]
(not read; unverified). -/
public def IsSkewLinear (M : Matroid α) [M.Finite] : Prop :=
  ∃ (D : Type u) (_ : DivisionRing D), IsRepresentableOver.{u, v, w} D M

public theorem isSkewLinear_iff (M : Matroid α) [M.Finite] :
    IsSkewLinear.{u, v, w} M ↔ ∃ (D : Type u) (_ : DivisionRing D),
      IsRepresentableOver.{u, v, w} D M :=
  Iff.rfl

/-- A finite matroid is linear if it is representable over some field.
The universes of the field and the vector space are parameters.

Source: [K. Bérczi, B. Gehér, A. Imolay, L. Lovász, C. Padró and T. Schwarcz,
*Interaction between skew-representability, tensor products, extension properties, and rank
inequalities* (arXiv:2507.10709v2, §2, definitions of representability before
Proposition 2.5)][berczi2026skewRepresentability].

Source: [L. Kühne, R. Pendavingh and G. Yashfe, *Von Staudt constructions for skew-linear and
multilinear matroids* (§2, definitions following Definition 2.1)][kuehne2020vonStaudt]
(not read; unverified). -/
public def IsLinear (M : Matroid α) [M.Finite] : Prop :=
  ∃ (K : Type u) (_ : Field K), IsRepresentableOver.{u, v, w} K M

public theorem isLinear_iff (M : Matroid α) [M.Finite] :
    IsLinear.{u, v, w} M ↔ ∃ (K : Type u) (_ : Field K), IsRepresentableOver.{u, v, w} K M :=
  Iff.rfl

variable {M : Matroid α} [M.Finite]

/-- A representation of a finite matroid over a division ring assigns distinct vectors to
any two distinct elements of an independent set. -/
public theorem DivisionRingRepresentation.injOn {D : Type u} [DivisionRing D]
    (R : DivisionRingRepresentation D M) {S : Set M.E} (hS : M.Indep (Subtype.val '' S)) :
    Set.InjOn R.vec S :=
  ((R.indep_iff S).mp hS).injOn

/-- Every linear finite matroid is skew-linear, with the same scalar and module universes. -/
public theorem IsLinear.isSkewLinear (h : IsLinear.{u, v, w} M) : IsSkewLinear.{u, v, w} M := by
  obtain ⟨K, hK, hrep⟩ := h
  exact ⟨K, hK.toDivisionRing, hrep⟩

end Matroid
