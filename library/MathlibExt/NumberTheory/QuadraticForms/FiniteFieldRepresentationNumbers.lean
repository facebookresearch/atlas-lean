/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Tactic.Ring

/-!
# Finite-field representation numbers

## References

* Mark Hubenthal, [*Maximal subspaces of zeros of quadratic forms over finite fields*](https://www.whitman.edu/documents/Academics/Mathematics/hubentjm.pdf), §6, Lemmas 4–6 and Theorem 6, pp. 12–16; Bill Casselman, [*Quadratic forms over finite fields*](https://personal.math.ubc.ca/~cass/siegel/FiniteFields.pdf), Prop. 5.5, p. 10.
-/

open Finset

namespace FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
local notation "χ" => quadraticChar F
local notation "q" => (Fintype.card F : ℤ)
private abbrev nu (c : F) : ℤ := if c = 0 then q - 1 else -1
private noncomputable abbrev cnt {n : ℕ} (w : Fin n → F) (c : F) : ℤ :=
  Nat.card {v : Fin n → F // ∑ i, w i * v i ^ 2 = c}

private lemma square_fiber (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (c : F) :
    (Nat.card {x : F // a * x ^ 2 = c} : ℤ) = 1 + χ a * χ c := by
  have e (x : F) : a * x ^ 2 = c ↔ x ^ 2 = c / a := by rw [eq_div_iff ha, mul_comm a]
  rw [Nat.card_congr (Equiv.subtypeEquivRight e)]
  change (Nat.card ↥{x : F | x ^ 2 = c / a} : ℤ) = _
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, quadraticChar_card_sqrts hF]
  have H : χ (c / a) * χ a = χ c := by rw [← map_mul, div_mul_cancel₀ _ ha]
  linear_combination (χ a) * H - (χ (c / a)) * (quadraticChar_sq_one ha)

private lemma corr (hF : ringChar F ≠ 2) (c : F) :
    ∑ x : F, χ x * χ (c-x) = χ (-1) * nu c := by
  by_cases hc : c = 0
  · subst c
    have h (x : F) : χ x * χ (0 - x) = if x = 0 then 0 else χ (-1) := by
      by_cases hx : x = 0
      · simp [hx]
      · rw [ite_eq_right hx, zero_sub, ← neg_one_mul x, map_mul, ← mul_left_comm, ← pow_two,
          quadraticChar_sq_one hx, mul_one]
    simp_rw [h]; simp [nu, sum_ite, filter_ne', Nat.cast_sub Fintype.card_pos]; ring
  · have hj := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rw [(quadraticChar_isQuadratic F).inv, jacobiSum] at hj
    have he (x : F) : χ (c * x) * χ (c - c * x) = χ x * χ (1 - x) := by
      rw [← mul_one_sub, map_mul, map_mul]
      linear_combination χ x * χ (1-x) * quadraticChar_sq_one hc
    rw [← (mulLeft_bijective₀ c hc).sum_comp (fun x ↦ χ x * χ (c-x))]
    change (∑ x : F, χ (c*x) * χ (c-c*x)) = _
    simp_rw [he]; rw [hj]; simp [nu, hc]

private lemma sum_chi (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (c : F) :
    ∑ x : F, χ (c - a*x^2) = χ (-a) * nu c := by
  rw [← Fintype.sum_fiberwise (fun x : F ↦ a*x^2) (fun x ↦ χ (c-a*x^2))]
  have hf (t : F) : (∑ x : {x : F // a*x^2 = t}, χ (c-a*x.1^2)) =
      (1 + χ a * χ t) * χ (c-t) := by
    have H (x : {x : F // a*x^2 = t}) : a*x.val^2 = t := x.prop
    simp_rw [H]; rw [sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card, square_fiber hF ha]
  simp_rw [hf, add_mul, one_mul, mul_assoc]; rw [sum_add_distrib, ← mul_sum, corr hF]
  have h0 := ((Equiv.subLeft c).sum_comp χ).trans (quadraticChar_sum_zero hF)
  change (∑ x : F, χ (c-x)) = 0 at h0
  rw [h0, zero_add, ← neg_one_mul a, map_mul]; ring

private lemma sum_nu (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (c : F) :
    ∑ x : F, nu (c-a*x^2) = q * (χ a * χ c) := by
  classical
  have he (x : F) : nu (c-a*x^2) = (if a*x^2 = c then q else 0) - 1 := by
    by_cases h : a*x^2 = c <;> simp [nu, sub_eq_zero, Ne.symm, *]
  simp_rw [he]; rw [sum_sub_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hc := square_fiber hF ha c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  rw [hc]; ring

omit [DecidableEq F] in
private lemma peel {n : ℕ} (w : Fin (n + 1) → F) (c : F) :
    cnt w c = ∑ x : F, cnt (fun i ↦ w i.succ) (c-w 0*x^2) := by
  let S (x : F) := {v : Fin n → F // ∑ i, w i.succ * v i ^ 2 = c-w 0*x^2}
  let e : {v : Fin (n + 1) → F // ∑ i, w i * v i ^ 2 = c} ≃ (Σ x : F, S x) :=
    { toFun := fun v ↦ ⟨v.val 0, ⟨Fin.tail v.val, by
        have h := v.prop; rw [Fin.sum_univ_succ] at h; exact eq_sub_of_add_eq' h⟩⟩
      invFun := fun v ↦ ⟨Fin.cons v.1 v.2.1, by
        rw [Fin.sum_univ_succ]; simp [v.2.2]⟩
      left_inv := fun v ↦ Subtype.ext (Fin.cons_self_tail _)
      right_inv := by rintro ⟨x, v, hv⟩; rfl }
  rw [cnt, Nat.card_congr e, Nat.card_sigma, Nat.cast_sum]

private lemma counts (hF : ringChar F ≠ 2) (m : ℕ) :
    (∀ (a : Fin (2*m) → Fˣ) (c : F), q * cnt (fun i ↦ ↑(a i)) c =
      q ^ (2*m) + q ^ m * χ ((-1)^m * ∏ i, (a i : F)) * nu c) ∧
    (∀ (a : Fin (2*m+1) → Fˣ) (c : F), cnt (fun i ↦ ↑(a i)) c =
      q ^ (2*m) + q ^ m * χ ((-1)^m * (∏ i, (a i : F)) * c)) := by
  classical
  have odd_step (m : ℕ) (e : ∀ (a : Fin (2*m) → Fˣ) (c : F), q * cnt (fun i ↦ ↑(a i)) c =
      q ^ (2*m) + q ^ m * χ ((-1)^m * ∏ i, (a i : F)) * nu c)
      (a : Fin (2*m+1) → Fˣ) (c : F) : cnt (fun i ↦ ↑(a i)) c =
      q ^ (2*m) + q ^ m * χ ((-1)^m * (∏ i, (a i : F)) * c) := by
    apply mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : q ≠ 0)
    rw [peel, mul_sum]; simp_rw [e, sum_add_distrib, ← mul_sum, sum_nu hF (a 0).ne_zero,
      sum_const, card_univ, nsmul_eq_mul, Fin.prod_univ_succ, map_mul]; ring
  induction m with
  | zero =>
    suffices e : ∀ (a : Fin (2*0) → Fˣ) (c : F), q * cnt (fun i ↦ ↑(a i)) c =
        q ^ (2*0) + q ^ 0 * χ ((-1)^0 * ∏ i, (a i : F)) * nu c from ⟨e, odd_step 0 e⟩
    intro a c
    by_cases hc : c = 0
    · subst c; simp [cnt, nu]
    · have : IsEmpty {v : Fin 0 → F // ∑ i, (a i : F) * v i ^ 2 = c} :=
        ⟨fun v ↦ hc (by simpa using v.2.symm)⟩
      simp [cnt, nu, hc, Ne.symm hc]
  | succ m ih =>
    suffices e : ∀ (a : Fin (2*(m+1)) → Fˣ) (c : F), q * cnt (fun i ↦ ↑(a i)) c =
        q ^ (2*(m+1)) + q ^ (m+1) * χ ((-1)^(m+1) * ∏ i, (a i : F)) * nu c from ⟨e, odd_step _ e⟩
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    intro a c
    rw [peel, Fin.prod_univ_succ]
    simp_rw [ih.2, map_mul, sum_add_distrib, ← mul_sum, sum_chi hF (a 0).ne_zero,
      sum_const, card_univ, nsmul_eq_mul]
    rw [show (-(a 0 : F)) = -1 * (a 0 : F) by ring, map_mul]
    simp only [pow_succ, map_mul]; ring

/-- **Representations by a nondegenerate diagonal form.** Let $\mathbb{F}_q$ be a finite field
of odd order $q$, let $\chi$ be its quadratic character, extended by $\chi(0)=0$, and let
$\nu(0)=q-1$ and $\nu(c)=-1$ for $c\neq 0$. Let $n\ge 1$, let $a_1,\dots,a_n\in\mathbb{F}_q$ be
nonzero, let $D=a_1\cdots a_n$, and for $c\in\mathbb{F}_q$ let $N(c)$ be the number of
$x\in\mathbb{F}_q^n$ with $a_1x_1^2+\dots+a_nx_n^2=c$. If $n=2m+1$ with $m\ge 0$, then
$N(c)=q^{2m}+q^m\chi((-1)^mDc)$; if $n=2m$ with $m\ge 1$, then
$N(c)=q^{2m-1}+q^{m-1}\chi((-1)^mD)\nu(c)$.

Source: M. Hubenthal, [*Maximal subspaces of zeros of quadratic forms over finite fields*](https://www.whitman.edu/documents/Academics/Mathematics/hubentjm.pdf),
§6, Lemma 4 and Theorem 6, pp. 13–16 (Lemma 4 states the case $n=2$; Theorem 6 states the counts
for each of its three normal forms, not in terms of $D$); B. Casselman,
[*Quadratic forms over finite fields*](https://personal.math.ubc.ca/~cass/siegel/FiniteFields.pdf),
Proposition 5.5, p. 10 (states that in odd characteristic a nondegenerate form is determined by
its dimension and determinant). Neither source states the formulas in terms of $D$; they are
proved here. -/
public theorem diagonal_representation_numbers (hF : ringChar F ≠ 2) (m : ℕ) :
    (∀ (a : Fin (2*m+1) → Fˣ) (c : F),
      (Nat.card {v : Fin (2*m+1) → F // ∑ i, (a i : F)*v i^2 = c} : ℤ) =
        q ^ (2*m) + q ^ m * χ ((-1)^m * (∏ i, (a i : F)) * c)) ∧
    ∀ (a : Fin (2*(m+1)) → Fˣ) (c : F),
      (Nat.card {v : Fin (2*(m+1)) → F // ∑ i, (a i : F)*v i^2 = c} : ℤ) =
        q ^ (2*m+1) + q ^ m * χ ((-1)^(m+1) * ∏ i, (a i : F)) * (if c = 0 then q-1 else -1) := by
  refine ⟨(counts hF m).2, fun a c ↦ ?_⟩
  have h := (counts hF (m+1)).1 a c
  apply mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : q ≠ 0)
  rw [h, show q ^ (2*(m+1)) = q ^ (2*m+1+1) by congr 1]; simp only [pow_succ]; dsimp [nu]; ring

open Module QuadraticMap QuadraticForm

private lemma all_dimensions (hF : ringChar F ≠ 2) {n : ℕ} (hn : 0 < n) (a : Fin n → Fˣ) (c : F) :
    cnt (fun i ↦ ↑(a i)) c = q ^ (n-1) + if Even n then
      q ^ (n/2-1) * χ ((-1)^(n/2) * ∏ i, (a i : F)) * nu c
    else q ^ (n/2) * χ ((-1)^(n/2) * (∏ i, (a i : F)) * c) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    obtain rfl : n = 2*(m'+1) := by omega
    simpa [cnt, Nat.even_mul, nu, show 2*(m'+1)-1 = 2*m'+1 by omega] using
      (diagonal_representation_numbers hF m').2 a c
  · obtain rfl : n = 2*m+1 := by omega
    simpa [cnt, Nat.even_add, Nat.even_mul, show (2*m+1)/2 = m by omega] using
      (diagonal_representation_numbers hF m).1 a c

/-- **The Gram-determinant counting formula.** Let $F$ be a finite field with $q$ elements in
which $2\neq0$, and let $\chi$ be its quadratic character ($\chi(0)=0$, $\chi(x)=1$ for a nonzero
square $x$, $\chi(x)=-1$ otherwise). Let $V$ be an $F$-vector space of finite dimension $n>0$, $Q$ a
quadratic form on $V$ whose bilinear form $B(x,y)=\tfrac12\bigl(Q(x+y)-Q(x)-Q(y)\bigr)$ is
nondegenerate, $b_1,\dots,b_n$ a basis of $V$, $D=\det\bigl(B(b_i,b_j)\bigr)_{i,j}$ and $c\in F$.
If $n$ is even, the number of $v\in V$ with $Q(v)=c$ is
$q^{n-1}+q^{n/2-1}\chi\bigl((-1)^{n/2}D\bigr)\nu(c)$, where $\nu(0)=q-1$ and $\nu(c)=-1$ for
$c\neq0$; if $n$ is odd, it is $q^{n-1}+q^{(n-1)/2}\chi\bigl((-1)^{(n-1)/2}Dc\bigr)$.

Source: M. Hubenthal, [*Maximal subspaces of zeros of quadratic forms over finite fields*](https://www.whitman.edu/documents/Academics/Mathematics/hubentjm.pdf),
§6, Theorem 6, pp. 13–16 (the counts by type), and B. Casselman,
[*Quadratic forms over finite fields*](https://personal.math.ubc.ca/~cass/siegel/FiniteFields.pdf),
Proposition 5.5, p. 10 (the type from dimension and determinant). -/
public theorem quadraticForm_representation_number {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Invertible (2 : F)] (Q : QuadraticForm F V)
    (hQ : (associated (R := F) Q).SeparatingLeft) (hn : 0 < Module.finrank F V)
    (b : Basis (Fin (Module.finrank F V)) F V) (c : F) :
    let n := Module.finrank F V
    (Nat.card {v : V // Q v = c} : ℤ) = q ^ (n-1) + if Even n then
      q ^ (n/2-1) * χ ((-1)^(n/2) * Q.discr b) * (if c = 0 then q-1 else -1)
    else q ^ (n/2) * χ ((-1)^(n/2) * Q.discr b * c) := by
  classical
  have hF : ringChar F ≠ 2 := by
    intro he; have hh : (2 : F) ≠ 0 := (isUnit_of_invertible _).ne_zero
    apply hh; simpa [he] using CharP.cast_eq_zero F (ringChar F)
  obtain ⟨u, hu⟩ := LinearMap.BilinForm.exists_orthogonal_basis (associated_isSymm F Q)
  have hne := hu.not_isOrtho_basis_self_of_separatingLeft hQ
  simp_rw [associated_eq_self_apply] at hne
  let a (i : Fin (Module.finrank F V)) := Units.mk0 (Q (u i)) (hne i)
  have e := Q.isometryEquivWeightedSumSquares u hu
  have eqf : Nat.card {v : V // Q v = c} = cnt (fun i ↦ (a i : F)) c := by
    norm_cast
    apply Nat.card_congr
    refine e.toEquiv.subtypeEquiv (fun v ↦ ?_)
    have he := e.map_app v
    rw [weightedSumSquares_apply] at he
    change Q v = c ↔ _
    rw [← he]; simp [a, smul_eq_mul, pow_two]
  have hmat : Q.toMatrix u = Matrix.diagonal (fun i ↦ Q (u i)) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply, associated_eq_self_apply]
    · simp [QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply,
        Matrix.diagonal_apply_ne _ hij, hu hij]
  have hdisc : χ (Q.discr b) = χ (∏ i, (a i : F)) := by
    have hd := QuadraticForm.discr_comp (b := b) u Q (LinearMap.id : V →ₗ[F] V)
    have hdet : (LinearMap.id.toMatrix b u).det ≠ 0 := by
      rw [LinearMap.toMatrix_id_eq_basis_toMatrix]
      have hh := congrArg Matrix.det (u.toMatrix_mul_toMatrix_flip b)
      rw [Matrix.det_mul, Matrix.det_one] at hh
      exact left_ne_zero_of_mul (hh ▸ one_ne_zero)
    change Q.discr b = _ at hd
    rw [hd, map_mul, map_mul, ← pow_two, quadraticChar_sq_one hdet, one_mul,
      QuadraticForm.discr, hmat, Matrix.det_diagonal]; rfl
  have H := all_dimensions hF hn a c
  dsimp only; rw [eqf, H]; simp only [map_mul, hdisc, nu]

/-- **Binary norm fibers over an odd finite field.** Let $F$ be a finite field of odd
characteristic with $q$ elements, and let $\chi$ be its quadratic character. For $d\in F$
with $d\ne0$ and $c\in F$, the number of pairs $(x,y)\in F^2$ with $x^2-dy^2=c$ is
$q-\chi(d)$ if $c\ne0$ and $q+(q-1)\chi(d)$ if $c=0$.

Source: M. Hubenthal, [*Maximal subspaces of zeros of quadratic forms over finite fields*](https://www.whitman.edu/documents/Academics/Mathematics/hubentjm.pdf),
§6, Lemma 4, equation (11), p. 13. -/
public theorem card_binary_norm_fiber (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) (c : F) :
    (Nat.card {z : F × F // z.1 ^ 2 - d * z.2 ^ 2 = c} : ℤ) =
      q + χ d * (if c = 0 then q - 1 else -1) := by
  let a : Fin 2 → Fˣ := ![1, Units.mk0 (-d) (neg_ne_zero.mpr hd)]
  have H := (diagonal_representation_numbers hF 0).2 a c
  let e := finTwoArrowEquiv F
  have hcard : Nat.card {v : Fin 2 → F // ∑ i, (a i : F)*v i^2 = c} =
      Nat.card {z : F × F // z.1 ^ 2 - d * z.2 ^ 2 = c} := by
    apply Nat.card_congr (e.subtypeEquiv (fun v ↦ ?_))
    simp [e, a, Fin.sum_univ_two, sub_eq_add_neg]
  rw [← hcard]
  simpa [a, Fin.prod_univ_two] using H

end FiniteField
