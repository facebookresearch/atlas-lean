/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Countable.Defs

/-!
# Syntax of intuitionistic modal logic

`Formula` is the language shared by CK and IK. `Formula.IsDiamondFree` singles out the
box fragment inside that language, so a formula in the fragment needs no translation.

## References

* [J. de Groot, I. Shillito and R. Clouston, *Semantical Analysis of Intuitionistic Modal Logics
  between CK and IK* (arXiv:2408.00262v3, §§III and VII)][deGroot2025semanticalv3].
-/

@[expose] public section

namespace Cslib.Modal.Intuitionistic

/-- **Intuitionistic modal formulas.** For a countably infinite alphabet `P`, a formula is a
finite tree with leaves labelled by letters of `P` or falsity $\bot$. Its binary operations
are $\wedge$, $\vee$ and $\to$. The unary operations $\Box$ and $\Diamond$ are separate
constructors, so $\Diamond\varphi$ is not an abbreviation for $\neg\Box\neg\varphi$.

Source: [J. de Groot, I. Shillito and R. Clouston, *Semantical Analysis of Intuitionistic Modal
Logics between CK and IK* (arXiv:2408.00262v3, §III)][deGroot2025semanticalv3]. -/
inductive Formula (P : Type*) [Countable P] [Infinite P] where
  | atom (p : P)
  | bot
  | and (φ ψ : Formula P)
  | or (φ ψ : Formula P)
  | imp (φ ψ : Formula P)
  | box (φ : Formula P)
  | dia (φ : Formula P)
  deriving DecidableEq

namespace Formula

variable {P : Type*} [Countable P] [Infinite P]

/-- **Intuitionistic negation.** The formula $\neg\varphi$ stands for $\varphi\to\bot$.

Source: [J. de Groot, I. Shillito and R. Clouston, *Semantical Analysis of Intuitionistic Modal
Logics between CK and IK* (arXiv:2408.00262v3, §III)][deGroot2025semanticalv3]. -/
abbrev neg (φ : Formula P) : Formula P := .imp φ .bot

/-- **Truth in intuitionistic modal logic.** The constant $\top$ stands for $\neg\bot$.

Source: [J. de Groot, I. Shillito and R. Clouston, *Semantical Analysis of Intuitionistic Modal
Logics between CK and IK* (arXiv:2408.00262v3, §III)][deGroot2025semanticalv3]. -/
abbrev top : Formula P := neg .bot

/-- **Diamond-free fragment.** A formula belongs to $\mathcal L_\Box$ if it is built from
letters and $\bot$ using only $\wedge$, $\vee$, $\to$ and $\Box$. A diamond at any depth
excludes the formula from this fragment.

Source: [J. de Groot, I. Shillito and R. Clouston, *Semantical Analysis of Intuitionistic Modal
Logics between CK and IK* (arXiv:2408.00262v3, §§III and VII)][deGroot2025semanticalv3]. -/
def IsDiamondFree : Formula P → Prop
  | .atom _ | .bot => True
  | .and φ ψ | .or φ ψ | .imp φ ψ => IsDiamondFree φ ∧ IsDiamondFree ψ
  | .box φ => IsDiamondFree φ
  | .dia _ => False

end Formula

end Cslib.Modal.Intuitionistic
