/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Signatures.UOV.OilVinegar
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# UOV signing with a known oil space

`signing_linearization` proves the affine identity on each translate of `oilSpace O` and
checks one signing attempt for a given vinegar draw. The result is pointwise: it makes no
claim about the probability of a retry or the number of draws needed.

## References

* [W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and
  Supporting Documentation* (version 3.0, §3.1, pp. 12–13)][beullens2026uov].
-/

@[expose] public section

namespace Cslib.Crypto.Signatures.UOV

open Matrix

variable {F : Type*} [Field F] {v o : ℕ}

open Classical in
/-- **One UOV signing attempt.** Let $F$ be a field, $v,o$ natural numbers, $O$ the signer's
$v \times o$ matrix and $A_i,B_i$ matrices of sizes $v \times v$ and $v \times o$ over $F$
for $i < o$. Given a vinegar draw $u \in F^v$ and target $t \in F^o$, form $y_i=u^T A_i u$
and the $o \times o$ matrix $L$ with rows $u^T ((A_i + A_i^T)O + B_i)$. If $L$ is singular,
return `none` to request another draw. Otherwise return $(u + O x, x)$ for $x=L^{-1}(t-y)$.
Empty blocks are allowed; the empty square matrix has determinant one.

Source: [W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and
Supporting Documentation* (version 3.0, §3.1, pp. 12–13)][beullens2026uov]. This models the
linear solve for a supplied draw, not the sampling procedure, and allows arbitrary fields. -/
noncomputable def signingAttempt (O : Matrix (Fin v) (Fin o) F)
    (P₁ : Fin o → Matrix (Fin v) (Fin v) F) (P₂ : Fin o → Matrix (Fin v) (Fin o) F)
    (u : Fin v → F) (t : Fin o → F) : Option (Fin v ⊕ Fin o → F) :=
  let S i := (P₁ i + (P₁ i)ᵀ) * O + P₂ i
  let L := Matrix.of fun i => u ᵥ* S i
  let y i := u ⬝ᵥ (P₁ i *ᵥ u)
  if L.det = 0 then none else
    let x := L⁻¹ *ᵥ (t - y)
    some (Sum.elim (u + O *ᵥ x) x)

/-- **UOV signing reduces to solving a linear system.** Let $F$ be a field of any characteristic,
$v,o$ natural numbers and $O \in F^{v \times o}$ the signer's matrix. For $i < o$, let
$A_i,B_i,D_i$ be matrices over $F$ of sizes $v \times v$, $v \times o$, $o \times o$,
respectively. Define $P : F^{v+o} \to F^o$ by

$$
p_i(z)=z^T\begin{pmatrix}A_i & B_i \\ 0 & D_i\end{pmatrix}z.
$$

Suppose every $p_i$ vanishes on the column space of $\binom{O}{I_o}$, where $I_o$ is the
identity. Either coordinate block may be empty.

For any vinegar draw $u \in F^v$ put $S_i=(A_i+A_i^T)O+B_i$, $y_i=u^T A_i u$, and let $L$
have rows $u^T S_i$. For all $x \in F^o$, writing $s(x)=(u+Ox,x)$, we have
$P(s(x))=y+Lx$, i.e. $p_i(s(x))=u^T A_i u+(u^T S_i)x$. Thus for each target $t \in F^o$,
$P(s(x))=t$ if and only if $Lx=t-y$. The signing attempt requests a new draw exactly when
$L$ is singular, and every vector it returns maps to $t$.

Source: [W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and
Supporting Documentation* (version 3.0, §3.1, pp. 12–13)][beullens2026uov]. The source gives
the equivalence and retry rule over finite fields with upper-triangular diagonal blocks. The
affine identity and correctness for arbitrary fields and blocks subject to vanishing are
derived here. -/
theorem signing_linearization (O : Matrix (Fin v) (Fin o) F)
    (P₁ : Fin o → Matrix (Fin v) (Fin v) F) (P₂ : Fin o → Matrix (Fin v) (Fin o) F)
    (P₃ : Fin o → Matrix (Fin o) (Fin o) F)
    (hOil : ∀ i, ∀ z ∈ oilSpace O, z ⬝ᵥ (fromBlocks (P₁ i) (P₂ i) 0 (P₃ i) *ᵥ z) = 0)
    (u : Fin v → F) (t : Fin o → F) :
    let P (z : Fin v ⊕ Fin o → F) i := z ⬝ᵥ (fromBlocks (P₁ i) (P₂ i) 0 (P₃ i) *ᵥ z)
    let s (x : Fin o → F) := Sum.elim (u + O *ᵥ x) x
    let S i := (P₁ i + (P₁ i)ᵀ) * O + P₂ i
    let L := Matrix.of fun i => u ᵥ* S i
    let y i := u ⬝ᵥ (P₁ i *ᵥ u)
    (∀ x, P (s x) = y + L *ᵥ x) ∧
      (∀ x, P (s x) = t ↔ L *ᵥ x = t - y) ∧
      (signingAttempt O P₁ P₂ u t = none ↔ L.det = 0) ∧
      ∀ z, signingAttempt O P₁ P₂ u t = some z → P z = t := by
  intro P s S L y
  have haff : ∀ x, P (s x) = y + L *ᵥ x := by
    intro x
    funext i
    have h := hOil i _ (mem_oilSpace.mpr ⟨x, rfl⟩)
    have hrow : (L *ᵥ x) i = u ⬝ᵥ (S i *ᵥ x) := (dotProduct_mulVec u (S i) x).symm
    rw [Pi.add_apply, hrow]
    simp only [P, s, S, y, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      zero_mulVec, zero_add, sumElim_dotProduct_sumElim, mulVec_add, ← mulVec_mulVec,
      add_mulVec, add_dotProduct, dotProduct_add, dotProduct_transpose_mulVec] at h ⊢
    linear_combination h
  have htarget : ∀ x, P (s x) = t ↔ L *ᵥ x = t - y := by
    intro x
    rw [haff, eq_sub_iff_add_eq']
  refine ⟨haff, htarget, ?_⟩
  classical
  have hattempt : signingAttempt O P₁ P₂ u t =
      if L.det = 0 then none else some (s (L⁻¹ *ᵥ (t - y))) := rfl
  rw [hattempt]
  by_cases hL : L.det = 0
  · simp [hL]
  · rw [ite_eq_right hL]
    refine ⟨by simp [hL], ?_⟩
    rintro _ h
    cases Option.some.inj h
    rw [htarget, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL), one_mulVec]

end Cslib.Crypto.Signatures.UOV
