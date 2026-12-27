/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.GroupTheory.BurnsidePaqbReduction
public import MathlibExt.LinearAlgebra.Matrix.JordanBlock

/-!
# Conjugacy classes of `GL₂` over finite fields of odd order

The target describes the four families of conjugacy classes by matrix representatives, including
when two parameter choices give the same class, the sizes of the classes, and the four counts.
-/

public section

open Matrix
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock)

namespace WantedExt.RepresentationTheory.GL2ConjugacyClasses

open Classical in
/-- **Conjugacy classes of finite `GL₂` in odd characteristic.** In the classification credited
below, let `F` be a field of odd finite order `q`, and fix a unit `ε` of `F` whose underlying scalar
is not a square. The conjugacy classes in `GL₂(F)` are partitioned into the following four families:

* Scalar: `x I` for `x ∈ Fˣ`, giving `q - 1` classes, each of size `1`.
* Parabolic: the size-two Jordan block with eigenvalue `x ∈ Fˣ`, giving `q - 1` classes, each of
  size `q² - 1`.
* Hyperbolic: `diag(x, y)` for distinct `x, y ∈ Fˣ`, giving `(q - 1)(q - 2)/2` classes, each of size
  `q² + q`. Two ordered pairs give the same class precisely when they agree up to interchange.
* Elliptic: `[[u, εv], [v, u]]` for `u ∈ F` and `v ∈ Fˣ`, giving `q(q - 1)/2` classes, each of size
  `q² - q`. Two pairs give the same class precisely when their first coordinates agree and their
  second coordinates agree up to sign.

In the scalar and parabolic families, different parameters give different classes.

Source: P. Etingof et al., *Introduction to representation theory*, §5.25.1, pp. 136–137
(not read; unverified).

Source: A. Prasad, *Representations of GL₂(F_q) and SL₂(F_q), and some remarks about GL_n(F_q)*,
§2.1, pp. 7–8, Table 1 (not read; unverified).

Source: E. Kowalski, *Representation theory*, version of 17 February 2017, §4.6.4, (4.44) and
Remark 4.6.8(1), p. 174; Remark 4.6.12(2), p. 181 (not read; unverified). -/
theorem_wanted conjugacyClasses_gl2 {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) (ε : Fˣ) (hε : ¬ IsSquare (ε : F)) :
    let q := Fintype.card F
    let C := ConjClasses (GL (Fin 2) F)
    let hasRep (c : C) (A : Matrix (Fin 2) (Fin 2) F) (n : ℕ) :=
      ∃ g : GL (Fin 2) F, (g : Matrix (Fin 2) (Fin 2) F) = A ∧
        ConjClasses.mk g = c ∧ Fintype.card ↥(BurnsidePaqb.conjClass g) = n
    ∃ (scalar parabolic : Fˣ → C)
      (hyperbolic : {p : Fˣ × Fˣ // p.1 ≠ p.2} → C) (elliptic : F × Fˣ → C),
      (∀ x, hasRep (scalar x) (Matrix.scalar (Fin 2) (x : F)) 1) ∧
      (∀ x : Fˣ, let J := jordanBlock 2 (x : F)
        hasRep (parabolic x) J (q ^ 2 - 1) ∧
          ∃ μ : Module.End.Eigenvalues (Matrix.toLin' J), μ.val = (x : F)) ∧
      (∀ p, hasRep (hyperbolic p) (Matrix.diagonal ![(p.1.1 : F), (p.1.2 : F)])
        (q ^ 2 + q)) ∧
      (∀ p, hasRep (elliptic p) !![p.1, (ε : F) * (p.2 : F); (p.2 : F), p.1]
        (q ^ 2 - q)) ∧
      Function.Injective scalar ∧ Function.Injective parabolic ∧
      (∀ p r, hyperbolic p = hyperbolic r ↔ p.1 = r.1 ∨ p.1.swap = r.1) ∧
      (∀ p r, elliptic p = elliptic r ↔
        p.1 = r.1 ∧ ((p.2 : F) = (r.2 : F) ∨ (p.2 : F) = -(r.2 : F))) ∧
      List.Pairwise Disjoint [Set.range scalar, Set.range parabolic, Set.range hyperbolic,
        Set.range elliptic] ∧
      Set.range scalar ∪ Set.range parabolic ∪ Set.range hyperbolic ∪ Set.range elliptic =
        Set.univ ∧
      Nat.card (Set.range scalar) = q - 1 ∧ Nat.card (Set.range parabolic) = q - 1 ∧
      Nat.card (Set.range hyperbolic) = (q - 1) * (q - 2) / 2 ∧
      Nat.card (Set.range elliptic) = q * (q - 1) / 2

end WantedExt.RepresentationTheory.GL2ConjugacyClasses
