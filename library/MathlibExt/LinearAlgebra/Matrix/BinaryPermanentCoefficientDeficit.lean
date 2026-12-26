/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Sort
import MathlibExt.LinearAlgebra.Matrix.Compound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coefficients of products of binary linear forms

Choosing the first variable in exactly $k$ rows gives the coefficient of bidegree $(k,l)$.
Each such choice occurs $k!l!$ times in the permanent with repeated columns. For complex
coefficients, Cauchy–Binet gives the exact deficit in the coefficient bound. The bound is
sharp: all-ones columns attain it.
-/

open Finset Equiv MvPolynomial
open scoped ComplexConjugate

namespace Matrix.BinaryPermanent

variable {k l : ℕ} {R : Type*} [CommSemiring R]

/-- **Coefficient of bidegree $(k,l)$ in a product of binary linear forms.**

For a commutative semiring $R$ and $a,b\in R^{k+l}$, this is
$[x^ky^l]\prod_i(a_ix+b_iy)$, with $x$ and $y$ the variables indexed by $0$ and $1$
respectively.

Source: B. Roos, *Generalization of a Hadamard type inequality for permanents*, Linear
Algebra Appl. 571 (2019), 58–77, DOI 10.1016/j.laa.2019.02.015; read in
[arXiv:1709.05225v2](https://arxiv.org/pdf/1709.05225v2#page=6), §2, Lemma 2.1, p. 6.
The binary coefficient is defined here over a commutative semiring. -/
@[expose] public noncomputable def coefficient (k l : ℕ) (a b : Fin (k + l) → R) : R :=
  (∏ i, (C (a i) * X (0 : Fin 2) + C (b i) * X 1)).coeff
    (Finsupp.single 0 k + Finsupp.single 1 l)

private abbrev N (k l : ℕ) := Fin (k + l)
private abbrev Part (k l : ℕ) := {s : Finset (N k l) // s.card = k}
private abbrev wt {n : ℕ} (a : Fin n → R) (s : Finset (Fin n)) := ∏ i ∈ s, a i
private noncomputable abbrev expn (k l : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 l

private lemma cp (p : Part k l) : p.valᶜ.card = l := by
  rw [card_compl, p.2, Fintype.card_fin]; omega

private lemma singleprod {n : ℕ} (a : Fin n → R) (s : Finset (Fin n)) (j : Fin 2) :
    (∏ i ∈ s, C (a i) * X j) = monomial (Finsupp.single j s.card) (wt a s) := by
  rw [prod_mul_distrib, ← map_prod, prod_const, C_mul_X_pow_eq_monomial]

private lemma coeff_eq (a b : N k l → R) :
    coefficient k l a b = ∑ p : Part k l, wt a p.val * wt b p.valᶜ := by
  classical
  change (∏ i, (C (a i) * X (0 : Fin 2) + C (b i) * X 1)).coeff (expn k l) = _
  rw [Finset.prod_add (fun i ↦ C (a i) * X (0 : Fin 2)) (fun i ↦ C (b i) * X 1), coeff_sum,
    powerset_univ]
  simp_rw [singleprod, monomial_mul_monomial, coeff_monomial]
  have expEq (s : Finset (N k l)) : expn k l = expn s.card sᶜ.card ↔ s.card = k := by
    rw [eq_comm]
    constructor
    · intro e; simpa [expn] using congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) e
    · intro e; rw [show sᶜ.card = l by rw [card_compl, e, Fintype.card_fin]; omega, e]
  change (∑ s, if expn k l = expn s.card sᶜ.card then wt a s * wt b sᶜ else 0) = _
  simp_rw [expEq]; rw [← sum_filter]; exact sum_subtype _ (by simp) _

private abbrev Idx (k l : ℕ) := Part k l × Perm (Fin k) × Perm (Fin l)
private abbrev leftC (p : Part k l) := p.val.orderEmbOfFin p.2
private abbrev rightC (p : Part k l) := p.valᶜ.orderEmbOfFin (cp p)

-- Assign rows to the first column block, then order the rows in both blocks independently.
private def glue (p : Idx k l) : Perm (N k l) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr p.2.1 p.2.2).trans
    (finSumEquivOfFinset p.1.2 (cp p.1)))

private lemma gl (p : Idx k l) (i : Fin k) : glue p (Fin.castAdd l i) = leftC p.1 (p.2.1 i) := by
  simp [glue, leftC]

private lemma gr (p : Idx k l) (i : Fin l) : glue p (Fin.natAdd k i) = rightC p.1 (p.2.2 i) := by
  simp [glue, rightC]

private lemma lrange (p : Part k l) (σ : Perm (Fin k)) :
    Set.range (fun i ↦ leftC p (σ i)) = p.val := by
  change Set.range ((leftC p) ∘ σ) = _
  rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ, range_orderEmbOfFin]

private lemma glue_bij : Function.Bijective (glue (k := k) (l := l)) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨p, σ, τ⟩ ⟨q, α, β⟩ he
    have h (i : Fin k) := congrArg (fun f : Perm (N k l) ↦ f (Fin.castAdd l i)) he
    simp only [gl] at h
    have e : p = q := Subtype.ext (Finset.coe_injective (by
      rw [← lrange p σ, ← lrange q α]; exact congrArg Set.range (funext h)))
    subst q; have f : σ = α := Equiv.ext fun i ↦ (leftC p).injective (h i)
    have g : τ = β := Equiv.ext fun i ↦ (rightC p).injective (by
      simpa only [gr] using congrArg (fun f : Perm (N k l) ↦ f (Fin.natAdd k i)) he)
    rw [f, g]
  · simp only [Idx, Part, Fintype.card_prod, Fintype.card_finset_len, Fintype.card_perm,
      Fintype.card_fin]
    rw [← mul_assoc]; simpa using Nat.choose_mul_factorial_mul_factorial (show k ≤ k + l by omega)

private lemma enum_prod {n h : ℕ} (s : Finset (Fin n)) (hs : s.card = h) (a : Fin n → R)
    (σ : Perm (Fin h)) : (∏ i, a (s.orderEmbOfFin hs (σ i))) = wt a s := by
  let e := (s.orderIsoOfFin hs).toEquiv
  calc _ = ∏ i, a (e i).val := Equiv.prod_comp σ (fun i ↦ a (e i).val)
       _ = ∏ i : s, a i.val := Equiv.prod_comp e (fun i ↦ a i.val)
       _ = _ := Finset.prod_coe_sort s a

/-- **A permanent with two repeated columns counts a binary coefficient with factorial weights.**

Let $R$ be a commutative semiring, let $a,b\in R^{k+l}$, and let $A$ be the
$(k+l)\times(k+l)$ matrix whose first $k$ columns equal $a$ and whose last $l$ columns
equal $b$. Then

$$\operatorname{per}(A)=k!l!\,[x^ky^l]\prod_i(a_ix+b_iy).$$

The identity is division-free and includes empty column blocks.

Source: B. Roos, *Generalization of a Hadamard type inequality for permanents*, Linear
Algebra Appl. 571 (2019), 58–77, DOI 10.1016/j.laa.2019.02.015; read in
[arXiv:1709.05225v2](https://arxiv.org/pdf/1709.05225v2#page=6), Lemma 2.1, p. 6 (proof pp. 17–18).
Roos traces the four-variable case to Muir [18] and the square case to Bebiano [1, (2.5)]
(as attributed, not read). The binary identity over a commutative semiring is proved here. -/
public theorem permanent_repeated_columns (k l : ℕ) (a b : Fin (k + l) → R) :
    (of fun i ↦ Fin.append (fun _ : Fin k ↦ a i) (fun _ : Fin l ↦ b i)).permanent =
      (k.factorial : R) * l.factorial * coefficient k l a b := by
  let A : Matrix (N k l) (N k l) R := of fun i ↦
    Fin.append (fun _ : Fin k ↦ a i) (fun _ : Fin l ↦ b i)
  change A.permanent = _
  rw [coeff_eq, mul_sum, permanent, ← glue_bij.sum_comp (fun σ : Perm (N k l) ↦ ∏ j, A (σ j) j)]
  rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro p _; rw [Fintype.sum_prod_type]
  have f (σ : Perm (Fin k)) (τ : Perm (Fin l)) :
      (∏ j, A (glue (p, σ, τ) j) j) = wt a p.val * wt b p.valᶜ := by
    rw [Fin.prod_univ_add]; simp only [A, of_apply, Fin.append_left, Fin.append_right, gl, gr]
    rw [enum_prod, enum_prod]
  simp_rw [f]; simp [Fintype.card_perm, nsmul_eq_mul, mul_assoc]

private abbrev upper (J : Type*) [LT J] := {p : J × J // p.1 < p.2}

private noncomputable def pairEquiv (J : Type*) [LinearOrder J] : upper J ≃ (Fin 2 ↪o J) where
  toFun p := OrderEmbedding.ofStrictMono _ (show StrictMono (![p.val.1, p.val.2] : Fin 2 → J) by
    apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i; exact p.property)
  invFun e := ⟨(e 0, e 1), e.strictMono (by norm_num : (0 : Fin 2) < 1)⟩
  left_inv p := rfl
  right_inv e := by ext i; fin_cases i <;> rfl

private lemma count_pairs {J : Type*} [Fintype J] [LinearOrder J] (F : J → J → ℝ)
    (hs : ∀ i j, F i j = F j i) (hd : ∀ i, F i i = 0) :
    (∑ i, ∑ j, F i j) = 2 * ∑ p : upper J, F p.val.1 p.val.2 := by
  classical
  let G := fun p : J × J ↦ if p.1 < p.2 then F p.1 p.2 else 0
  have split (p : J × J) : F p.1 p.2 = G p + G p.swap := by
    rcases lt_trichotomy p.1 p.2 with lt | eq | gt
    · simp [G, lt, not_lt_of_ge lt.le]
    · simp [G, eq, hd]
    · simp [G, gt, not_lt_of_ge gt.le, hs p.2 p.1]
  have tot : (∑ p, G p) = ∑ p : upper J, F p.val.1 p.val.2 := by
    dsimp only [G]; rw [← sum_filter]; exact sum_subtype _ (by simp) _
  have sw : (∑ p : J × J, G p.swap) = ∑ p, G p := (Equiv.prodComm J J).sum_comp G
  calc _ = ∑ p : J × J, F p.1 p.2 := (Fintype.sum_prod_type _).symm
       _ = ∑ p : J × J, (G p + G p.swap) := sum_congr rfl fun p _ ↦ split p
       _ = _ := by rw [sum_add_distrib, sw, tot, two_mul]

private abbrev wedge {J : Type*} (u v : J → ℂ) (i j : J) := u i * conj (v j) - u j * conj (v i)

-- Apply Cauchy–Binet to the two-row matrix with rows u and conj(v).
private lemma lagrange_fin {n : ℕ} (u v : Fin n → ℂ) :
    2 * ((∑ i, ‖u i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) - ‖∑ i, u i * v i‖ ^ 2) =
      ∑ i, ∑ j, ‖wedge u v i j‖ ^ 2 := by
  classical
  let A : Matrix (Fin 2) (Fin n) ℂ := of ![u, fun i ↦ conj (v i)]
  let F := fun i j ↦ ‖wedge u v i j‖ ^ 2
  have sym (i j) : F i j = F j i := by dsimp only [F, wedge]; rw [norm_sub_rev]
  have diag (i) : F i i = 0 := by simp [F, wedge]
  have sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
  have d0 : (A * Aᴴ) 0 0 = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]; apply sum_congr rfl; intro i _; exact (sq _).symm
  have d1 : (A * Aᴴ) 1 1 = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]; apply sum_congr rfl; intro i _
    change conj (v i) * conj (conj (v i)) = _; rw [sq, Complex.conj_conj, mul_comm]
  have d01 : (A * Aᴴ) 0 1 = ∑ i, u i * v i := by
    rw [Matrix.mul_apply]; apply sum_congr rfl; intro i _
    change u i * conj (conj (v i)) = _; rw [Complex.conj_conj]
  have d10 : (A * Aᴴ) 1 0 = conj (∑ i, u i * v i) := by
    rw [Matrix.mul_apply, map_sum]; apply sum_congr rfl; intro i _
    change conj (v i) * conj (u i) = _; rw [map_mul, mul_comm]
  have ev : (A * Aᴴ).det =
      (((∑ i, ‖u i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) - ‖∑ i, u i * v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [det_fin_two, d0, d1, d01, d10, Complex.ofReal_sub, Complex.ofReal_mul, sq]
  let e := (pairEquiv (Fin n)).trans Set.powersetCard.ofFinEmbEquiv
  have sumdet : (A * Aᴴ).det = ∑ p : upper (Fin n), (F p.val.1 p.val.2 : ℂ) := by
    rw [Matrix.det_mul_eq_sum_minors, ← e.sum_comp (fun s ↦
      (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
        (Aᴴ.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det)]
    apply sum_congr rfl; intro p _; let B := A.submatrix id ((pairEquiv (Fin n)) p)
    have ind : Set.powersetCard.ofFinEmbEquiv.symm (e p) = (pairEquiv (Fin n)) p :=
      Equiv.symm_apply_apply ..
    rw [ind, ← conjTranspose_submatrix, det_conjTranspose]; change B.det * conj B.det = _
    have val : B.det = wedge u v p.val.1 p.val.2 := by rw [det_fin_two]; rfl
    rw [val]; exact (sq _).symm
  have upper_sum : (∑ i, ‖u i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) - ‖∑ i, u i * v i‖ ^ 2 =
      ∑ p : upper (Fin n), F p.val.1 p.val.2 := by
    apply Complex.ofReal_injective; rw [← ev, Complex.ofReal_sum]; exact sumdet
  change _ = ∑ i, ∑ j, F i j; rw [count_pairs F sym diag, upper_sum]

private lemma lagrange {J : Type*} [Fintype J] (u v : J → ℂ) :
    2 * ((∑ i, ‖u i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) - ‖∑ i, u i * v i‖ ^ 2) =
      ∑ i, ∑ j, ‖wedge u v i j‖ ^ 2 := by
  classical
  let e := (Fintype.equivFin J).symm
  have h := lagrange_fin (u ∘ e) (v ∘ e); simp only [Function.comp_apply] at h
  have w (i) : (∑ j, ‖wedge (u ∘ e) (v ∘ e) i j‖ ^ 2) = ∑ j, ‖wedge u v (e i) j‖ ^ 2 :=
    e.sum_comp (fun j ↦ ‖wedge u v (e i) j‖ ^ 2)
  simp_rw [w] at h
  rwa [e.sum_comp (fun j ↦ ‖u j‖ ^ 2), e.sum_comp (fun j ↦ ‖v j‖ ^ 2),
    e.sum_comp (fun j ↦ u j * v j), e.sum_comp (fun i ↦ ∑ j, ‖wedge u v i j‖ ^ 2)] at h

/-- **Elementary symmetric sum of the squared column moduli.**

This is $e_h(|a_1|^2,\ldots,|a_n|^2)$: each $h$-subset occurs once, with the empty product
set to one. It is not divided by a binomial coefficient.

Source: B. Roos, *Generalization of a Hadamard type inequality for permanents*, Linear
Algebra Appl. 571 (2019), 58–77, DOI 10.1016/j.laa.2019.02.015; read in
[arXiv:1709.05225v2](https://arxiv.org/pdf/1709.05225v2#page=7), Theorem 2.1, (12), p. 7,
which uses the normalized sum. The unnormalized sum is defined here. -/
@[expose] public noncomputable def squaredModulusSum {n : ℕ} (h : ℕ) (a : Fin n → ℂ) : ℝ :=
  ∑ s ∈ (univ : Finset (Fin n)).powersetCard h, ∏ i ∈ s, ‖a i‖ ^ 2

private lemma subset_sum {n h : ℕ} (a : Fin n → ℂ) :
    squaredModulusSum h a = ∑ s : {s : Finset (Fin n) // s.card = h}, ‖wt a s.val‖ ^ 2 := by
  classical
  rw [squaredModulusSum, sum_subtype _ (p := fun s : Finset (Fin n) ↦ s.card = h) (by simp)]
  apply sum_congr rfl; intro s _; simp only [wt, norm_prod, prod_pow]

private lemma complement_sum (b : N k l → ℂ) :
    squaredModulusSum l b = ∑ s : Part k l, ‖wt b s.valᶜ‖ ^ 2 := by
  let e : Part k l ≃ {s : Finset (N k l) // s.card = l} :=
    { toFun := fun s ↦ ⟨s.valᶜ, cp s⟩
      invFun := fun s ↦ ⟨s.valᶜ, by rw [card_compl, s.2, Fintype.card_fin]; omega⟩
      left_inv := fun s ↦ Subtype.ext (compl_compl _)
      right_inv := fun s ↦ Subtype.ext (compl_compl _) }
  rw [subset_sum]; exact (e.sum_comp (fun s ↦ ‖wt b s.val‖ ^ 2)).symm

/-- **Binary coefficients satisfy a symmetric-sum bound with a sum-of-squares deficit.**

Let $a,b\in\mathbb C^{k+l}$ and write $c=[x^ky^l]\prod_i(a_ix+b_iy)$. For each $k$-subset
$I$ of $\{1,\dots,k+l\}$, put $u_I=\prod_{i\in I}a_i$ and $v_I=\prod_{i\notin I}b_i$.
Writing $E$ for the product of the order-$k$ and order-$l$ elementary symmetric sums of the
squared moduli of $a$ and $b$, respectively, we have $|c|^2\le E$ and

$$2(E-|c|^2)=\sum_{I,J}|u_I\overline{v_J}-u_J\overline{v_I}|^2,$$

where $I$ and $J$ range over the $k$-subsets of $\{1,\dots,k+l\}$.

Equality holds exactly when every displayed minor vanishes. This includes identically zero
subset-product vectors and requires no division.

Source: B. Roos, *Generalization of a Hadamard type inequality for permanents*, Linear
Algebra Appl. 571 (2019), 58–77, DOI 10.1016/j.laa.2019.02.015; read in
[arXiv:1709.05225v2](https://arxiv.org/pdf/1709.05225v2#page=7), Lemma 2.1 and Theorem 2.1,
(12), pp. 6–7. For binary forms the binomial normalizations cancel. The squared deficit and
the all-minors equality criterion are derived here. -/
public theorem coefficient_bound_and_deficit (k l : ℕ) (a b : Fin (k + l) → ℂ) :
    let u := fun s : {s : Finset (Fin (k + l)) // s.card = k} ↦ ∏ i ∈ s.val, a i
    let v := fun s : {s : Finset (Fin (k + l)) // s.card = k} ↦ ∏ i ∈ s.valᶜ, b i
    let E := squaredModulusSum k a * squaredModulusSum l b
    ‖coefficient k l a b‖ ^ 2 ≤ E ∧
      2 * (E - ‖coefficient k l a b‖ ^ 2) =
        ∑ I, ∑ J, ‖u I * conj (v J) - u J * conj (v I)‖ ^ 2 ∧
      (‖coefficient k l a b‖ ^ 2 = E ↔ ∀ I J, u I * conj (v J) = u J * conj (v I)) := by
  classical
  let u := fun s : Part k l ↦ wt a s.val
  let v := fun s : Part k l ↦ wt b s.valᶜ
  let E := squaredModulusSum k a * squaredModulusSum l b
  let c := coefficient k l a b
  let F := fun i j ↦ ‖wedge u v i j‖ ^ 2
  have D : 2 * (E - ‖c‖ ^ 2) = ∑ i, ∑ j, F i j := by
    dsimp only [E, c]; rw [complement_sum (k := k) (l := l), subset_sum, coeff_eq]
    exact lagrange u v
  have nn i j : 0 ≤ F i j := sq_nonneg _
  have pos i : 0 ≤ ∑ j, F i j := sum_nonneg fun j _ ↦ nn i j
  have total_nonneg : 0 ≤ ∑ i, ∑ j, F i j := sum_nonneg fun i _ ↦ pos i
  refine ⟨by change ‖c‖ ^ 2 ≤ E; linarith, D, ?_⟩
  change ‖c‖ ^ 2 = E ↔ ∀ i j, u i * conj (v j) = u j * conj (v i)
  constructor
  · intro eq i j; rw [eq, sub_self, mul_zero] at D
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ pos i)).mp D.symm i (mem_univ _)
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn i j)).mp h j (mem_univ _)
    simpa [F, wedge, sub_eq_zero] using z
  · intro eq
    have z (i j) : F i j = 0 := by simp [F, wedge, eq i j]
    simp_rw [z] at D; simp only [sum_const_zero] at D; linarith

end Matrix.BinaryPermanent
