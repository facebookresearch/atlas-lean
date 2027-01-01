/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.BlockColumns
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Characters

/-!
# The central idempotent and principal-block moment

The first row of the regular projector supplies the usual inverse-character coefficients.
Multiplication of rows is convolution, so its matrix idempotence gives group-ring idempotence.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb

open Classical in
/-- **The principal block idempotent over the local ring.** For any finite group $G$ and maximal
ideal $I$ of the complex algebraic integers $O$, let $B$ be the ordinary irreducible characters
with the central character of the trivial representation modulo $I$. In $O_I[G]$ there is a
central idempotent whose coefficient at $g$, under the complex embedding extending $O$, is
$|G|^{-1}\sum_{\chi\in B}\chi(1)\chi(g^{-1})$. No completion is required.

Source: [T. Breuer, *Blocks of Character Tables* (§3.3-13, block idempotents)][breuerCTBlocks]. -/
public theorem exists_principal_idempotent {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] :
    ∃ j : Localization.AtPrime I →+* ℂ, Function.Injective j ∧
      (∀ o : integralClosure ℤ ℂ, j (algebraMap _ _ o) = (o : ℂ)) ∧
      ∃ e : MonoidAlgebra (Localization.AtPrime I) G, IsIdempotentElem e ∧
        (∀ a, Commute e a) ∧ ∀ g : G, (Fintype.card G : ℂ) * j (e.coeff g) =
          ∑ c ∈ principalCongruenceClass G I, Irr.charFun G c 1 * Irr.charFun G c g⁻¹ := by
  classical
  obtain ⟨j, hji, hj, E, hEE, hE⟩ := exists_principal_matrix (G := G) I
  let R := Localization.AtPrime I
  let e : MonoidAlgebra R G := .ofCoeff (Finsupp.equivFunOnFinite.symm (E 1))
  have he (g : G) : e.coeff g = E 1 g := rfl
  have heq {i k l m : G} (h : IsConj (i * k⁻¹) (l * m⁻¹)) : E i k = E l m := by
    apply hji
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G)))
    rw [hE, hE]
    apply Finset.sum_congr rfl
    intro c _
    obtain ⟨d, hd⟩ := isConj_iff.mp h
    rw [← hd, ← Irr.charFun_repBundle, FDRep.char_conj]
  have hrow (i g : G) : e.coeff (i⁻¹ * g) = E i g := by
    rw [he]
    apply heq (isConj_iff.mpr ⟨i, ?_⟩)
    group
  refine ⟨j, hji, hj, e, ?_, ?_, fun g ↦ ?_⟩
  · ext g
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
    simpa only [hrow, he, Matrix.mul_apply] using congrArg (fun A : Matrix G G R ↦ A 1 g) hEE
  · intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact Commute.zero_right _
    | add x y hx hy => exact hx.add_right hy
    | single g r =>
      apply MonoidAlgebra.ext
      ext u
      rw [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply, mul_comm]
      congr 1
      simp only [he]
      apply heq (isConj_iff.mpr ⟨g⁻¹, ?_⟩)
      group
  · simpa only [he, one_mul] using hE 1 g

/-- **Principal two-block moment on even elements.** Let $t$ be an involution in a finite group
$G$ with no distinct commuting conjugate, and $g$ an element of even order. If $B$ is the
principal block defined by a maximal ideal of the algebraic integers above two, then
$\sum_{\chi\in B}\chi(t)^2\chi(g)/\chi(1)=0$. This includes $g=t$; no such vanishing at odd
order is asserted.

Source: [P. Flavell and G. R. Robinson, *Fixed Points of Coprime Automorphisms and Generalizations
of Glauberman's $Z^*$-Theorem* (odd-product criterion, p. 714)][flavellrobinson2000fixed]. -/
public theorem principal_moment_zero {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    (t g : G) (ht : orderOf t = 2) (hi : ∀ u : G, IsConj t u → Commute u t → u = t)
    (hg : Even (orderOf g)) : ∑ c ∈ principalCongruenceClass G I,
      Irr.charFun G c t ^ 2 / Irr.charFun G c 1 * Irr.charFun G c g = 0 :=
  character_subsum_zero_of_column_orthogonality _ t g ht hi fun _ hh ↦
    principal_odd_even_columns I hh hg

/-- **Cancellation of the principal-block moment defect.** If $t$ is an isolated involution in a
finite group and $B$ is the principal block for a maximal ideal over two, then
$\sum_{\chi\in B}(\chi(t)/\chi(1))(\chi(1)^2-\chi(t)^2)=0$. The individual summands need not be
positive: this assertion is a signed sum, not a termwise conclusion.

Source: [P. Flavell and G. R. Robinson, *Fixed Points of Coprime Automorphisms and Generalizations
of Glauberman's $Z^*$-Theorem* (odd-product criterion, p. 714)][flavellrobinson2000fixed]. -/
public theorem principal_defect_sum_zero {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    (t : G) (ht : orderOf t = 2) (hi : ∀ u : G, IsConj t u → Commute u t → u = t) :
    ∑ c ∈ principalCongruenceClass G I, (Irr.charFun G c t / Irr.charFun G c 1) *
      (Irr.charFun G c 1 ^ 2 - Irr.charFun G c t ^ 2) = 0 := by
  have he : Even (orderOf t) := by rw [ht]; decide
  have hc := principal_odd_even_columns I (h := 1) (by simp) he
  have hm := principal_moment_zero I t t ht hi he
  let χ := Irr.charFun G
  have h (c : Irr G) : χ c t / χ c 1 * (χ c 1 ^ 2 - χ c t ^ 2) =
      χ c 1 * χ c t - χ c t ^ 2 / χ c 1 * χ c t := by
    by_cases hd : χ c 1 = 0
    · simp [hd]
    · field_simp
  change ∑ c ∈ principalCongruenceClass G I, χ c t / χ c 1 * (χ c 1 ^ 2 - χ c t ^ 2) = 0
  simp only [h, Finset.sum_sub_distrib, χ, hc, hm, sub_self]

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
