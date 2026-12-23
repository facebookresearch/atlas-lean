/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# On Zagier-Hoffman's conjectures in positive characteristic

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.NumberTheory.ZagierHoffmanPositiveChar`
— annals_zagier_hoffman_positive_char (manifest
`manifests/problems/annals_zagier_hoffman_positive_char.toml`, rev 1, submitter Katerina Hristova,
status active) — distributed under the Apache License, Version 2.0. lean-eval ships no `NOTICE`
file. Changes made: converted each `@[eval_problem]` theorem into a Batteries `theorem_wanted`
(data/instance holes into `def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules, and placed the declarations
in the `MathlibExt.NumberTheory.ZagierHoffmanPositiveCharWanted` namespace. Mathematical
statements are unchanged. Source: T. N. Dac, `On Zagier-Hoffman's conjectures in positive
characteristic`, Annals of Math, 194 (1) 2021. Statement taken from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2021-194-1-ZagierHoffmanPositiveChar.lean
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Multiple zeta values with small entries in positive characteristic

Theorem B proves linear independence of the small-entry multiple zeta values of each positive
weight over the rational function field, and the resulting lower bound on the rank of their
weight space. Grouping by degree turns the zeta values into limits of finite nested sums. A
common denominator and a valuation estimate turn a relation between the limits into exact
relations between truncations. Taking consecutive differences reduces the weight.
-/

namespace MathlibExt.NumberTheory.ZagierHoffmanPositiveCharWanted
set_option autoImplicit false

namespace ZagierHoffmanPositiveChar

open NNReal Polynomial RatFunc

variable (F : Type*) [Field F] [Finite F] [DecidableEq (RatFunc F)]

/-- **Tuples of monic polynomials with strictly decreasing degrees.** Let $F$ be a finite field
and $r$ a natural number. This is the set of $r$-tuples $(a_1, \dots, a_r)$ of monic polynomials
in $F[t]$ such that $\deg a_1 > \deg a_2 > \dots > \deg a_r$. -/
abbrev monicStrictAntiNatDegree (r : ℕ) :=
  {a : Fin r → Polynomial F // StrictAnti (Polynomial.natDegree ∘ a) ∧ ∀ i, (a i).Monic}

/-- **Multiple zeta values in positive characteristic.** Let $F$ be a finite field, $A = F[t]$,
and $K_\infty = F((1/t))$ the completion of the rational function field $F(t)$ at the place
at infinity. For a natural number $r$ and positive integers $s_1, \dots, s_r$, the multiple
zeta value is

$$\zeta_A(s_1, \dots, s_r) = \sum \frac{1}{a_1^{s_1} \cdots a_r^{s_r}} \in K_\infty,$$

where the sum runs over all $r$-tuples $(a_1, \dots, a_r)$ of monic polynomials in $A$ with
$\deg a_1 > \deg a_2 > \dots > \deg a_r$. -/
noncomputable def ζ_A {r : ℕ} (𝔰 : Fin r → ℕ+) : CompletionAtInfty F :=
  ∑' a : monicStrictAntiNatDegree F r, (∏ i, a.val i ^ (𝔰 i : ℕ))⁻¹

/-- **Compositions of $w$ into $r$ parts.** For natural numbers $w$ and $r$, $\mathfrak{S}_w$
is the set of $r$-tuples $(s_1, \dots, s_r)$ of positive integers with $s_1 + \dots + s_r = w$. -/
def 𝔖_w (w : ℕ) (r : ℕ) : Set (Fin r → ℕ+) := {𝔰 : Fin r → ℕ+ | ∑ i : Fin r, (𝔰 i : ℕ) = w}

/-- **Multiple zeta values of given depth and weight.** Let $F$ be a finite field and let $w$
and $r$ be natural numbers. The weight of a multiple zeta value $\zeta_A(s_1, \dots, s_r)$ over
$F$, with $s_1, \dots, s_r$ positive integers, is $s_1 + \dots + s_r$. This is the set of multiple
zeta values $\zeta_A(s_1, \dots, s_r)$ over $F$ of weight $w$, that is, with $s_1, \dots, s_r$
positive integers and $s_1 + \dots + s_r = w$. -/
def ζ_A_weight (w : ℕ) (r : ℕ) : Set (CompletionAtInfty F) := {ζ_A F 𝔰 | 𝔰 ∈ 𝔖_w w r}

/-- **The space $\mathcal{Z}_w$ of multiple zeta values of weight $w$.** Let $K$ be the field of
rational functions in one variable over the finite field $F$, and $K_\infty$ its completion at
infinity. For $w \in \mathbb{N}$, $\mathcal{Z}_w$ is the $K$-linear subspace of $K_\infty$ spanned
by the multiple zeta values $\zeta_A(s_1, \dots, s_r)$ for all $r \ge 0$ and all positive integers
$s_1, \dots, s_r$ with $s_1 + \dots + s_r = w$. -/
noncomputable def 𝒵 (w : ℕ) : Submodule (RatFunc F) (CompletionAtInfty F) :=
  Submodule.span (RatFunc F) (⋃ r, ζ_A_weight F w r)

/-- **Multiple zeta values of given depth with small entries.** Let $F$ be a finite field with
$q$ elements, $w$ a natural number and $r$ a positive integer. This is the set of multiple
zeta values $\zeta_A(s_1, \dots, s_r)$ over $F$ with positive integers $s_1, \dots, s_r$ such
that $s_1 + \dots + s_r = w$ and $s_i < q$ for all $i$. -/
noncomputable def 𝒯0_aux (w : ℕ) (r : ℕ+) : Set (CompletionAtInfty F) :=
  let q := Nat.card F
  let 𝔖'_w := {𝔰 ∈ 𝔖_w w r | ∀ i, 𝔰 i < q}
  {ζ_A F s | s ∈ 𝔖'_w}

/-- **Multiple zeta values with small entries.** Let $F$ be a finite field with $q$ elements and
$w$ a natural number. The set $\mathcal{T}^0_w$ consists of the multiple zeta values
$\zeta_A(s_1, \dots, s_r)$ over $F$, for all positive integers $r$ and $s_1, \dots, s_r$ such
that $s_1 + \dots + s_r = w$ and $s_i < q$ for all $i$. -/
noncomputable def 𝒯0 (w : ℕ) : Set (CompletionAtInfty F) := ⋃ r : ℕ+, 𝒯0_aux F w r

open Filter WithZero
open scoped Topology

private noncomputable def term {r : ℕ} (s : Fin r → ℕ+) (a : monicStrictAntiNatDegree F r) :
    CompletionAtInfty F := (∏ i, (↑(a.val i : RatFunc F) : CompletionAtInfty F) ^ (s i : ℕ))⁻¹

private def totalDegree {r : ℕ} (s : Fin r → ℕ+) (a : monicStrictAntiNatDegree F r) : ℕ :=
  ∑ i, (s i : ℕ) * (a.val i).natDegree

omit [Finite F] in
private theorem val_coe_poly {a : F[X]} (ha : a ≠ 0) :
    Valued.v (↑(a : RatFunc F) : CompletionAtInfty F) = exp (a.natDegree : ℤ) := by
  exact (@Valued.extensionValuation_apply_coe (RatFunc F) _ ℤᵐ⁰ _ (inftyValued F)
    (a : RatFunc F)).trans (inftyValuation.polynomial F ha)

omit [Finite F] in
private theorem val_term {r : ℕ} (s : Fin r → ℕ+) (a : monicStrictAntiNatDegree F r) :
    Valued.v (term F s a) = exp (-(totalDegree F s a : ℤ)) := by
  simp only [term, map_inv₀, map_prod, map_pow, val_coe_poly F (a.2.2 _).ne_zero,
    totalDegree, Nat.cast_sum, Nat.cast_mul, exp_neg]
  congr 1
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, exp_add, ih, ← exp_nsmul, nsmul_eq_mul]

omit [DecidableEq (RatFunc F)] in
private theorem degree_tendsto {r : ℕ} (s : Fin r → ℕ+) :
    Tendsto (totalDegree F s) cofinite atTop := by
  classical
  apply tendsto_atTop.mpr
  intro n
  apply eventually_cofinite.mpr
  let bad := {a : monicStrictAntiNatDegree F r | ¬ n ≤ totalDegree F s a}
  have hdeg (a : bad) (i : Fin r) : (a.1.1 i).natDegree < n := by
    have hle := Finset.single_le_sum (f := fun j ↦ (s j : ℕ) * (a.1.1 j).natDegree)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hpos := (s i).pos
    have hlt : totalDegree F s a.1 < n := Nat.lt_of_not_ge a.2
    unfold totalDegree at hlt
    nlinarith
  let f (a : bad) (i : Fin r) : degreeLT F n :=
    ⟨a.1.1 i, mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hdeg a i)))⟩
  have instFiniteDegreeLT : Finite (degreeLT F n) :=
    Finite.of_injective _ (degreeLTEquiv F n).injective
  exact Finite.of_injective f fun a b h ↦ Subtype.ext (Subtype.ext (funext fun i ↦
    congrArg Subtype.val (congrFun h i)))

private instance instCompleteAtInfty : CompleteSpace (CompletionAtInfty F) :=
  @UniformSpace.Completion.completeSpace _ (inftyValued F).toUniformSpace

private instance instNonarchimedeanAtInfty : NonarchimedeanAddGroup (CompletionAtInfty F) where
  is_nonarchimedean U hU := by
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hU
    exact ⟨⟨Valuation.ltAddSubgroup Valued.v.restrict γ, Valued.isOpen_ball _ _⟩, hγ⟩

private theorem term_summable {r : ℕ} (s : Fin r → ℕ+) : Summable (term F s) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  apply (Valued.hasBasis_nhds_zero _ ℤᵐ⁰).tendsto_right_iff.mpr
  intro γ _
  obtain ⟨n, hn⟩ := exists_exp_neg_natCast_lt
    (show MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0 by simp)
  filter_upwards [tendsto_atTop.mp (degree_tendsto F s) n] with a ha
  exact Valued.v.restrict_lt_iff_lt_embedding.mpr (by
    rw [val_term]
    exact (exp_le_exp.mpr (neg_le_neg (Int.ofNat_le.mpr ha))).trans_lt hn)

section Interpolation

variable {K I : Type*} [Field K] [Fintype I] [Nonempty I]

-- Divide the interpolation polynomial by each of its linear factors. The quotients sum to
-- its constant derivative, since their sum takes this value at all the interpolation nodes.
private theorem sum_root_quotients (a : I → K) (ha : Function.Injective a)
    (P : K[X]) (hP : P.degree ≤ Fintype.card I) (hP0 : P ≠ 0)
    (hroots : ∀ i, P.eval (a i) = 0) (b : K) (hb : derivative P = Polynomial.C b) :
    ∑ i, P /ₘ (Polynomial.X - Polynomial.C (a i)) = Polynomial.C b := by
  classical
  let Q (i : I) := P /ₘ (Polynomial.X - Polynomial.C (a i))
  have hQ (i : I) : (Polynomial.X - Polynomial.C (a i)) * Q i = P :=
    mul_divByMonic_eq_iff_isRoot.mpr (hroots i)
  apply eq_of_degrees_lt_of_eval_index_eq Finset.univ ha.injOn
  · apply (degree_sum_le _ _).trans_lt
    rw [Finset.sup_lt_iff (by simp)]
    intro i _
    exact (degree_divByMonic_lt _ _ hP0 (by simp)).trans_le (by simpa using hP)
  · exact (degree_C_le).trans_lt (by simp [Fintype.card_pos])
  · intro i _
    rw [eval_finsetSum, Finset.sum_eq_single i, Polynomial.eval_C]
    · have he := congrArg (fun f : K[X] ↦ f.eval (a i)) ((congrArg derivative (hQ i)).trans hb)
      simpa [derivative_mul] using he
    · intro j _ hji
      have he := congrArg (fun f : K[X] ↦ f.eval (a i)) (hQ j)
      simpa [Q, hroots, sub_ne_zero.mpr (ha.ne hji.symm)] using he
    · simp

-- If only the constant and linear coefficients occur below degree q, coefficient comparison
-- in the root quotients gives a geometric progression of reciprocal power sums.
private theorem inverse_power_sum (a : I → K) (ha : Function.Injective a)
    (h0 : ∀ i, a i ≠ 0) (P : K[X]) (hP : P.degree ≤ Fintype.card I)
    (hp0 : P.coeff 0 = -1) (hroots : ∀ i, P.eval (a i) = 0) (b : K)
    (hb : derivative P = Polynomial.C b) (q : ℕ)
    (hgap : ∀ k, 2 ≤ k → k < q → P.coeff k = 0)
    {s : ℕ} (hs : 0 < s) (hsq : s < q) : ∑ i, (a i)⁻¹ ^ s = b ^ s := by
  classical
  let Q (i : I) := P /ₘ (Polynomial.X - Polynomial.C (a i))
  have hQ (i : I) : (Polynomial.X - Polynomial.C (a i)) * Q i = P :=
    mul_divByMonic_eq_iff_isRoot.mpr (hroots i)
  have hsum : ∑ i, Q i = Polynomial.C b :=
    sum_root_quotients a ha P hP (fun h ↦ by simp [h] at hp0) hroots b hb
  have hc0 (i : I) : (Q i).coeff 0 = (a i)⁻¹ := by
    have he := congrArg (fun f : K[X] ↦ f.coeff 0) (hQ i)
    simp [hp0] at he
    field_simp [h0]
    linear_combination he
  have hstep (i : I) (k : ℕ) :
      (Q i).coeff k - a i * (Q i).coeff (k+1) = P.coeff (k+1) := by
    simpa [sub_mul] using congrArg (fun f : K[X] ↦ f.coeff (k+1)) (hQ i)
  have hp1 : P.coeff 1 = b := by
    simpa [coeff_derivative] using congrArg (fun f : K[X] ↦ f.coeff 0) hb
  have hc (i : I) (k : ℕ) (hk : k + 1 < q) :
      (Q i).coeff (k+1) = (a i)⁻¹ ^ (k+2) - b * (a i)⁻¹ ^ (k+1) := by
    have hm (m : ℕ) : a i * (a i)⁻¹ ^ (m+1) = (a i)⁻¹ ^ m := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (h0 i), one_mul]
    induction k with
    | zero =>
      have he := hstep i 0
      rw [hc0, zero_add, hp1] at he
      apply mul_left_cancel₀ (h0 i)
      rw [mul_sub, mul_left_comm (a i) b, hm, hm]
      simp only [pow_one, pow_zero, mul_one]
      linear_combination -he
    | succ k ih =>
      have he := hstep i (k+1)
      rw [ih (by omega), hgap _ (by omega) hk] at he
      apply mul_left_cancel₀ (h0 i)
      rw [mul_sub, mul_left_comm (a i) b, hm, hm]
      linear_combination -he
  induction s with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simpa [finsetSum_coeff, hc0] using congrArg (fun f : K[X] ↦ f.coeff 0) hsum
    | succ k =>
      have he := congrArg (fun f : K[X] ↦ f.coeff (k+1)) hsum
      simp only [finsetSum_coeff, fun i ↦ hc i k (by omega), Finset.sum_sub_distrib,
        ← Finset.mul_sum, coeff_C_succ, sub_eq_zero] at he
      exact he.trans (by rw [ih (by omega) (by omega), pow_succ' b (k+1)])

end Interpolation

section DegreeBlocks

variable (E : Type*) [Field E] [Fintype E]

private abbrev Monics (d : ℕ) := {p : E[X] // p.Monic ∧ p.natDegree = d}

private noncomputable def monicCoeffs (d : ℕ) : Monics E d ≃ (Fin d → E) :=
  (monicEquivDegreeLT d).trans (degreeLTEquiv E d).toEquiv

private noncomputable instance instMonicsFintype (d : ℕ) : Fintype (Monics E d) :=
  Fintype.ofEquiv _ (monicCoeffs E d).symm

private instance instMonicsNonempty (d : ℕ) : Nonempty (Monics E d) :=
  ⟨(monicCoeffs E d).symm 0⟩

private noncomputable def factor (j : ℕ) : E[X] :=
  Polynomial.X - Polynomial.X ^ (Fintype.card E ^ (j+1))

private noncomputable def denom (d : ℕ) : E[X] :=
  ∏ j ∈ Finset.range d, factor E j

private theorem factor_degree (j : ℕ) :
    (factor E j).degree = (Fintype.card E ^ (j+1) : ℕ) := by
  have h := Nat.one_lt_pow (show j+1 ≠ 0 by omega) (Fintype.one_lt_card (α := E))
  rw [factor, ← neg_sub (Polynomial.X ^ _) Polynomial.X, degree_neg, degree_X_pow_sub_X h]

private theorem factor_ne (j : ℕ) : factor E j ≠ 0 := by
  have h := factor_degree E j
  rintro he
  rw [he, degree_zero] at h
  exact WithBot.bot_ne_coe h

private theorem denom_ne (d : ℕ) : denom E d ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ factor_ne E j

private theorem frobenius_node_eval (p : E[X]) (j : ℕ) :
    (p.map (algebraMap E (RatFunc E))).eval (RatFunc.X ^ (Fintype.card E ^ j)) =
      (p : RatFunc E) ^ (Fintype.card E ^ j) := by
  rw [eval_map_algebraMap]
  induction j with
  | zero => simp [aeval_X_left_eq_algebraMap]
  | succ j ih =>
    rw [pow_succ, pow_mul, pow_mul]
    change _ = FiniteField.frobeniusAlgHom E (RatFunc E) _
    rw [← ih]
    exact aeval_algHom_apply (FiniteField.frobeniusAlgHom E (RatFunc E)) _ _

private theorem block_sum (d : ℕ) {k : ℕ} (hk : 0 < k) (hkq : k < Fintype.card E) :
    ∑ p : Monics E d, (p.val : RatFunc E)⁻¹ ^ k = (denom E d : RatFunc E)⁻¹ ^ k := by
  classical
  let q := Fintype.card E
  have hq : 1 < q := Fintype.one_lt_card
  let u (j : ℕ) : RatFunc E := RatFunc.X ^ (q ^ j)
  let s := Finset.range (d+1)
  let b (j : ℕ) := Lagrange.nodalWeight s u j
  let H : (RatFunc E)[X] := ∑ j ∈ s, monomial (q^j) (b j)
  have hu : Function.Injective u := by
    intro i j h
    have he : (Polynomial.X ^ (q^i) : E[X]) = Polynomial.X ^ (q^j) :=
      (RatFunc.algebraMap_injective E) (by simpa [u] using h)
    exact (Nat.pow_right_injective hq) (by simpa using congrArg natDegree he)
  have hcard : Fintype.card (Monics E d) = q^d := by
    simpa [q] using Fintype.card_congr (monicCoeffs E d)
  have hroot (p : Monics E d) : H.eval (p.val : RatFunc E) = 1 := by
    let f := p.val.map (algebraMap E (RatFunc E))
    have hd : f.degree < s.card := by
      have he : f.degree ≤ p.val.degree := degree_map_le
      apply he.trans_lt
      rw [degree_eq_natDegree p.2.1.ne_zero, p.2.2]
      exact WithBot.coe_lt_coe.mpr (by simp [s])
    have he := Lagrange.coeff_eq_sum (P := f) (s := s) hu.injOn hd
    have hc : f.coeff (s.card - 1) = 1 := by
      simp [s, f, ← p.2.2, coeff_map, p.2.1.coeff_natDegree]
    rw [hc] at he
    rw [he]
    unfold H
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    have hev : f.eval (u j) = (p.val : RatFunc E) ^ (q ^ j) := frobenius_node_eval E p.val j
    rw [hev, eval_monomial, div_eq_mul_inv, mul_comm]
    simp only [b, Lagrange.nodalWeight, Finset.prod_inv_distrib]
  have hb : b 0 = (denom E d : RatFunc E)⁻¹ := by
    have hs : s.erase 0 = (Finset.range d).image Nat.succ := by
      ext i
      cases i <;> simp [s]
    simp [b, Lagrange.nodalWeight, hs, u, denom, factor, q, coePolynomial_eq_algebraMap,
      Finset.prod_image, ← Finset.prod_inv_distrib]
  rw [← hb]
  apply inverse_power_sum (fun p : Monics E d ↦ (p.val : RatFunc E))
    ((RatFunc.algebraMap_injective E).comp Subtype.val_injective)
    (fun p ↦ RatFunc.algebraMap_ne_zero p.2.1.ne_zero) (H - 1) _ _ _ _ _ q _ hk hkq
  · rw [hcard]
    apply (degree_sub_le _ _).trans
    apply max_le
    · apply (degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
      exact (degree_monomial_le _ _).trans (WithBot.coe_le_coe.mpr
        (Nat.pow_le_pow_right (by omega) (by simpa [s] using hj : j ≤ d)))
    · simp
  · simp only [coeff_sub, H, finsetSum_coeff, coeff_monomial_apply,
      pow_ne_zero _ (by omega : q ≠ 0), ite_false, Finset.sum_const_zero,
      AddMonoidAlgebra.coeff_one_zero, zero_sub]
  · intro p
    rw [eval_sub, hroot, Polynomial.eval_one, sub_self]
  · simp only [derivative_sub, derivative_one, sub_zero, H, derivative_sum, derivative_monomial]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      have hq0 : (q : RatFunc E) = 0 := by
        rw [← map_natCast (algebraMap E (RatFunc E)), FiniteField.cast_card_eq_zero, map_zero]
      simp [Nat.cast_pow, hq0, zero_pow hj]
    · simp [s]
  · intro n hn hnq
    have hne (j : ℕ) : q^j ≠ n := by
      cases j with
      | zero => simp; omega
      | succ j => exact (hnq.trans_le (Nat.le_self_pow (by omega) _)).ne'
    simp only [coeff_sub, H, finsetSum_coeff, coeff_monomial_apply, hne, ite_false,
      Finset.sum_const_zero, coeff_one, show n ≠ 0 by omega, sub_zero]

private noncomputable def trunc (n : ℕ) : List ℕ+ → RatFunc E
  | [] => 1
  | k :: l => ∑ d ∈ Finset.range n, (denom E d : RatFunc E)⁻¹ ^ (k : ℕ) * trunc d l

private theorem trunc_step (n : ℕ) (k : ℕ+) (l : List ℕ+) :
    trunc E (n+1) (k :: l) = trunc E n (k :: l) +
      (denom E n : RatFunc E)⁻¹ ^ (k : ℕ) * trunc E n l := by
  simp only [trunc, Finset.sum_range_succ]

-- Clearing every possible exponent at a given degree uses at most q - 1 copies.
private noncomputable def commonDenom (n : ℕ) : E[X] :=
  ∏ d ∈ Finset.range n, denom E d ^ (Fintype.card E - 1)

private theorem clears_trunc (n : ℕ) (l : List ℕ+) (hl : ∀ k ∈ l, (k : ℕ) < Fintype.card E) :
    ∃ p : E[X], (p : RatFunc E) = (commonDenom E n : RatFunc E) * trunc E n l := by
  induction n generalizing l with
  | zero =>
    cases l <;> simp [commonDenom, trunc]
  | succ n ih =>
    cases l with
    | nil => exact ⟨commonDenom E (n+1), by simp [trunc]⟩
    | cons k l =>
      obtain ⟨a, ha⟩ := ih (k :: l) hl
      obtain ⟨b, hb⟩ := ih l (fun j hj ↦ hl j (List.mem_cons_of_mem _ hj))
      let m := Fintype.card E - 1
      have hkm : (k : ℕ) ≤ m := Nat.le_pred_of_lt (hl k (by simp))
      refine ⟨denom E n ^ m * a + denom E n ^ (m - k) * b, ?_⟩
      have hne : (denom E n : RatFunc E) ≠ 0 := RatFunc.algebraMap_ne_zero (denom_ne E n)
      have hcancel : (denom E n : RatFunc E) ^ m * (denom E n : RatFunc E)⁻¹ ^ (k : ℕ) =
          (denom E n : RatFunc E) ^ (m - k) := by
        conv_lhs => lhs; rw [← Nat.sub_add_cancel hkm, pow_add]
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
      change (algebraMap E[X] (RatFunc E)) _ = _
      simp only [coePolynomial_eq_algebraMap] at ha hb hcancel
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ha, hb, trunc_step]
      rw [show commonDenom E (n+1) = commonDenom E n * denom E n ^ m by
        simp [commonDenom, m, Finset.prod_range_succ]]
      simp only [coePolynomial_eq_algebraMap, map_mul, map_pow] at *
      rw [← hcancel]
      ring

private noncomputable def denDegree (n : ℕ) := (denom E n).natDegree

private theorem denDegree_step (n : ℕ) :
    denDegree E (n+1) = denDegree E n + Fintype.card E ^ (n+1) := by
  unfold denDegree
  rw [show denom E (n+1) = denom E n * factor E n by simp [denom, Finset.prod_range_succ],
    natDegree_mul (denom_ne E n) (factor_ne E n),
    natDegree_eq_of_degree_eq_some (factor_degree E n)]

private theorem denDegree_geom (n : ℕ) :
    (Fintype.card E - 1) * denDegree E n + Fintype.card E = Fintype.card E ^ (n+1) := by
  let q := Fintype.card E
  have hq : 1 < q := Fintype.one_lt_card
  induction n with
  | zero => simp [denDegree, denom]
  | succ n ih =>
    change (q - 1) * denDegree E n + q = q ^ (n+1) at ih
    rw [denDegree_step]
    change (q - 1) * (denDegree E n + q ^ (n+1)) + q = q ^ (n+1+1)
    rw [pow_succ q (n+1), Nat.mul_add]
    have := Nat.sub_add_cancel (show 1 ≤ q by omega)
    nlinarith [congrArg (fun a : ℕ ↦ a * q ^ (n+1)) this]

private theorem denDegree_gap (n : ℕ) :
    (commonDenom E n).natDegree + n * Fintype.card E = denDegree E n := by
  induction n with
  | zero => simp [commonDenom, denDegree, denom]
  | succ n ih =>
    have hc : commonDenom E n ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun d _ ↦ pow_ne_zero _ (denom_ne E d)
    rw [show commonDenom E (n+1) = commonDenom E n * denom E n ^ (Fintype.card E - 1) by
      simp [commonDenom, Finset.prod_range_succ], natDegree_mul hc (pow_ne_zero _ (denom_ne E n)),
      natDegree_pow, denDegree_step, Nat.succ_mul]
    change _ + (Fintype.card E - 1) * denDegree E n + _ = _
    have := denDegree_geom E n
    omega

private abbrev Bounded (r n : ℕ) := {a : monicStrictAntiNatDegree E r //
  ∀ i, (a.val i).natDegree < n}

private noncomputable instance instBoundedFintype (r n : ℕ) : Fintype (Bounded E r n) := by
  let f (a : Bounded E r n) (i : Fin r) : degreeLT E n :=
    ⟨a.val.val i, mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (a.2 i)))⟩
  have instFin : Finite (degreeLT E n) := Finite.of_injective _ (degreeLTEquiv E n).injective
  have instB : Finite (Bounded E r n) := Finite.of_injective f fun a b h ↦
    Subtype.ext (Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i)))
  exact Fintype.ofFinite _

private def splitBounded (r n : ℕ) :
    Bounded E (r+1) n ≃ Σ d : Fin n, Monics E d × Bounded E r d where
  toFun a := ⟨⟨_, a.2 0⟩, ⟨a.1.1 0, a.1.2.2 0, rfl⟩,
    ⟨⟨fun i ↦ a.1.1 i.succ, fun _ _ hij ↦ a.1.2.1 (Fin.succ_lt_succ_iff.mpr hij),
      fun i ↦ a.1.2.2 i.succ⟩, fun i ↦ a.1.2.1 (Fin.succ_pos i)⟩⟩
  invFun := fun ⟨d, p, a⟩ ↦
    ⟨⟨Fin.cons p.val a.1.1, by
        intro i j hij
        refine Fin.cases ?_ (fun i ↦ ?_) i j hij
        · intro j
          refine Fin.cases (by simp) (fun j _ ↦ ?_) j
          simpa [p.2.2] using a.2 j
        · intro j
          refine Fin.cases (by simp) (fun j h ↦ ?_) j
          exact a.1.2.1 (Fin.succ_lt_succ_iff.mp h),
      Fin.cases p.2.1 (fun i ↦ a.1.2.2 i)⟩,
      Fin.cases (by simp [p.2.2]) (fun i ↦ (a.2 i).trans d.isLt)⟩
  left_inv a := Subtype.ext (Subtype.ext (funext (Fin.cases rfl (fun _ ↦ rfl))))
  right_inv := by
    rintro ⟨⟨d, hd⟩, ⟨p, hp, he⟩, a⟩
    change p.natDegree = d at he
    subst d
    rfl

private noncomputable def ratTerm {r : ℕ} (s : Fin r → ℕ+) (a : monicStrictAntiNatDegree E r) :
    RatFunc E := ∏ i, (a.val i : RatFunc E)⁻¹ ^ (s i : ℕ)

private theorem bounded_sum {r : ℕ} (s : Fin r → ℕ+) (n : ℕ)
    (hs : ∀ i, (s i : ℕ) < Fintype.card E) :
    ∑ a : Bounded E r n, ratTerm E s a.val = trunc E n (List.ofFn s) := by
  classical
  induction r generalizing n with
  | zero =>
    let z : Bounded E 0 n := ⟨⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
      fun i ↦ i.elim0⟩
    have hz : (Finset.univ : Finset (Bounded E 0 n)) = {z} := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Subtype.ext (funext fun i ↦ i.elim0))
    simp [hz, ratTerm, trunc]
  | succ r ih =>
    let f (x : Σ d : Fin n, Monics E d × Bounded E r d) :=
      (x.2.1.val : RatFunc E)⁻¹ ^ (s 0 : ℕ) * ratTerm E (fun i ↦ s i.succ) x.2.2.val
    calc
      _ = ∑ x, f x := (splitBounded E r n).sum_comp f ▸
        Finset.sum_congr rfl fun a _ ↦ by
          unfold ratTerm f
          rw [Fin.prod_univ_succ]
          rfl
      _ = ∑ d : Fin n, (denom E d : RatFunc E)⁻¹ ^ (s 0 : ℕ) *
          trunc E d (List.ofFn (fun i ↦ s i.succ)) := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro d _
        rw [Fintype.sum_prod_type]
        simp only [f, ← Finset.mul_sum, ih (fun i ↦ s i.succ) d (fun i ↦ hs i.succ),
          ← Finset.sum_mul, block_sum E d (s 0).pos (hs 0)]
      _ = _ := by rw [List.ofFn_succ, trunc, ← Fin.sum_univ_eq_sum_range]

private theorem trunc_tendsto [DecidableEq (RatFunc E)] {r : ℕ} (s : Fin r → ℕ+)
    (hs : ∀ i, (s i : ℕ) < Fintype.card E) :
    Tendsto (fun n ↦ algebraMap (RatFunc E) (CompletionAtInfty E) (trunc E n (List.ofFn s)))
      atTop (𝓝 (ζ_A E s)) := by
  classical
  let e (n : ℕ) : Bounded E r n ↪ monicStrictAntiNatDegree E r := Function.Embedding.subtype _
  let T (n : ℕ) := Finset.univ.map (e n)
  have hmem (a : monicStrictAntiNatDegree E r) (n : ℕ) :
      a ∈ T n ↔ ∀ i, (a.val i).natDegree < n := by
    constructor
    · intro ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
      exact b.2
    · intro ha
      exact Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
  have htop : Tendsto T atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro n m hnm a ha
      exact (hmem a m).mpr fun i ↦ ((hmem a n).mp ha i).trans_le hnm
    · intro a
      refine ⟨Finset.univ.sup (fun i ↦ (a.val i).natDegree) + 1, (hmem a _).mpr fun i ↦ ?_⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i ↦ (a.val i).natDegree) (Finset.mem_univ i))
  have he (a : monicStrictAntiNatDegree E r) :
      algebraMap (RatFunc E) (CompletionAtInfty E) (ratTerm E s a) = term E s a := by
    simp only [ratTerm, term, map_prod, map_pow, map_inv₀, ← Finset.prod_inv_distrib, inv_pow]
    rfl
  have hsum := (term_summable E s).hasSum.comp htop
  apply hsum.congr fun n ↦ ?_
  simp only [Function.comp_apply, T, Finset.sum_map, ← bounded_sum E s n hs, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ (he a.val).symm

private theorem denDegree_mono : Monotone (denDegree E) :=
  monotone_nat_of_le_succ fun n ↦ by rw [denDegree_step]; omega

private theorem degree_le_denDegree (n : ℕ) : n ≤ denDegree E n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [denDegree_step]
    have h := pow_pos (Fintype.card_pos (α := E)) (n+1)
    omega

variable [DecidableEq (RatFunc E)]

omit [Fintype E] in
private theorem poly_value {p : E[X]} (hp : p ≠ 0) :
    inftyValuation E (p : RatFunc E) = exp (p.natDegree : ℤ) :=
  inftyValuation.polynomial E hp

private theorem val_inverse_power (n k : ℕ) :
    inftyValuation E ((denom E n : RatFunc E)⁻¹ ^ k) = exp (-(denDegree E n : ℤ) * k) := by
  rw [map_pow, map_inv₀, poly_value E (denom_ne E n),
    ← exp_neg, ← exp_nsmul, nsmul_eq_mul, mul_comm]
  rfl

private theorem trunc_le_one (n : ℕ) (l : List ℕ+) :
    inftyValuation E (trunc E n l) ≤ 1 := by
  induction l generalizing n with
  | nil => simp [trunc]
  | cons k l ih =>
    apply (inftyValuation E).map_sum_le
    intro d _
    rw [map_mul, val_inverse_power]
    apply (mul_le_of_le_one_right zero_le (ih d)).trans
    rw [exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)

private theorem val_scaled_trunc {C : ℤ} {c : RatFunc E} (hc : inftyValuation E c ≤ exp C)
    (n : ℕ) {k : ℕ} (hk : 0 < k) (l : List ℕ+) :
    inftyValuation E (c * (denom E n : RatFunc E)⁻¹ ^ k * trunc E n l) ≤
      exp (C - denDegree E n) := by
  rw [map_mul, map_mul, val_inverse_power]
  apply (mul_le_of_le_one_right zero_le (trunc_le_one E n l)).trans
  apply (mul_le_mul_of_nonneg_right hc zero_le).trans
  rw [← exp_add, exp_le_exp]
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_nonneg (Int.natCast_nonneg (denDegree E n)) (sub_nonneg.mpr hk')]

private def Decays (a : ℕ → RatFunc E) : Prop :=
  ∀ b : ℤ, ∀ᶠ n in atTop, inftyValuation E (a n) ≤ exp b

private theorem eventually_zero {I : Type*} [Fintype I] (s : I → List ℕ+) (c : I → E[X])
    (hs : ∀ i k, k ∈ s i → (k : ℕ) < Fintype.card E)
    {C : ℤ} (hc : ∀ i, inftyValuation E (c i : RatFunc E) ≤ exp C)
    (h : Decays E (fun n ↦ ∑ i, (c i : RatFunc E) * trunc E n (s i))) :
    ∀ᶠ n in atTop, ∑ i, (c i : RatFunc E) * trunc E n (s i) = 0 := by
  classical
  let A (n : ℕ) := ∑ i, (c i : RatFunc E) * trunc E n (s i)
  have step (n : ℕ) : inftyValuation E (A (n+1) - A n) ≤ exp (C - denDegree E n) := by
    unfold A
    rw [← Finset.sum_sub_distrib]
    apply (inftyValuation E).map_sum_le
    intro i _
    cases hsi : s i with
    | nil => simp [trunc]
    | cons k l =>
      rw [trunc_step, mul_add, add_sub_cancel_left, ← mul_assoc]
      exact val_scaled_trunc E (hc i) n k.pos l
  have diff (n m : ℕ) (hnm : n ≤ m) :
      inftyValuation E (A m - A n) ≤ exp (C - denDegree E n) := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      rw [show A (m+1) - A n = (A (m+1) - A m) + (A m - A n) by abel]
      apply ((inftyValuation E).map_add _ _).trans (max_le _ ih)
      exact (step m).trans (exp_le_exp.mpr (sub_le_sub_left
        (Int.ofNat_le.mpr (denDegree_mono E hnm)) _))
  filter_upwards [eventually_ge_atTop (C.toNat + 1)] with n hn
  change A n = 0
  obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop n).and (h (C - denDegree E n))).exists
  have hAn : inftyValuation E (A n) ≤ exp (C - denDegree E n) := by
    rw [show A n = A m - (A m - A n) by abel]
    exact ((inftyValuation E).map_sub _ _).trans (max_le hm' (diff n m hm))
  choose p hp using fun i ↦ clears_trunc E n (s i) (hs i)
  let D := commonDenom E n
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ ↦ pow_ne_zero _ (denom_ne E d)
  let P := ∑ i, c i * p i
  have he : (P : RatFunc E) = (D : RatFunc E) * A n := by
    simp only [P, coePolynomial_eq_algebraMap, map_sum, map_mul, A, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← coePolynomial_eq_algebraMap (p i), hp, coePolynomial_eq_algebraMap]
    exact mul_left_comm _ _ _
  by_contra hne
  have hP : P ≠ 0 := fun hzero ↦ (mul_ne_zero (RatFunc.algebraMap_ne_zero hD) hne)
    (by change (D : RatFunc E) * A n = 0; rw [← he, hzero]; simp)
  have hsmall : inftyValuation E (P : RatFunc E) < 1 := by
    rw [he, map_mul, poly_value E hD]
    apply (mul_le_mul_of_nonneg_left hAn zero_le).trans_lt
    rw [← exp_add, exp_lt_one_iff]
    have hgap := denDegree_gap E n
    have hlarge : n ≤ n * Fintype.card E := Nat.le_mul_of_pos_right _ Fintype.card_pos
    dsimp [D]
    omega
  rw [poly_value E hP, exp_lt_one_iff] at hsmall
  omega

-- Subtract two consecutive exact relations and divide by the inverse power corresponding
-- to the smallest first entry. Terms with a larger first entry then tend to zero.
private theorem tails_decay {I : Type*} [Fintype I] (k : I → ℕ+) (l : I → List ℕ+)
    (c : I → E[X]) {C : ℤ} (hc : ∀ i, inftyValuation E (c i : RatFunc E) ≤ exp C)
    (m : ℕ+) (hm : ∀ i, m ≤ k i)
    (h : ∀ᶠ n in atTop, ∑ i, (c i : RatFunc E) * trunc E n (k i :: l i) = 0) :
    Decays E (fun n ↦ ∑ i : {i // k i = m}, (c i : RatFunc E) * trunc E n (l i)) := by
  classical
  intro b
  filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h,
    eventually_ge_atTop (C - b).toNat] with n hn hn' hnB
  let t : RatFunc E := denom E n
  have ht : t ≠ 0 := RatFunc.algebraMap_ne_zero (denom_ne E n)
  let f (i : I) := (c i : RatFunc E) * t⁻¹ ^ ((k i : ℕ) - m) * trunc E n (l i)
  have hz : ∑ i, f i = 0 := by
    have hd := sub_eq_zero.mpr (hn'.trans hn.symm)
    simp only [← Finset.sum_sub_distrib, trunc_step, mul_add, add_sub_cancel_left] at hd
    rw [← mul_zero (t ^ (m : ℕ)), ← hd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hex : (k i : ℕ) = m + ((k i : ℕ) - m) := (Nat.add_sub_of_le (hm i)).symm
    conv_rhs => rw [hex, pow_add]
    dsimp only [f]
    change _ = t ^ (m : ℕ) * (_ * ((t⁻¹ ^ (m : ℕ) * _) * _))
    have hh : t ^ (m : ℕ) * t⁻¹ ^ (m : ℕ) = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
    change _ = t ^ (m : ℕ) * (_ * ((t⁻¹ ^ (m : ℕ) * t⁻¹ ^ _) * _))
    linear_combination -(c i : RatFunc E) * t⁻¹ ^ ((k i : ℕ) - m) * trunc E n (l i) * hh
  have hpart := Fintype.sum_subtype_add_sum_subtype (fun i ↦ k i = m) f
  rw [hz] at hpart
  have hmin : ∑ i : {i // k i = m}, (c i : RatFunc E) * trunc E n (l i) =
      ∑ i : {i // k i = m}, f i := Finset.sum_congr rfl fun i _ ↦ by simp [f, i.2]
  rw [hmin, eq_neg_of_add_eq_zero_left hpart, Valuation.map_neg]
  apply (inftyValuation E).map_sum_le
  intro i _
  have hki : (m : ℕ) < k i := show m < k i from lt_of_le_of_ne (hm i) (Ne.symm i.2)
  apply (val_scaled_trunc E (hc i) n (Nat.sub_pos_of_lt hki) (l i)).trans
  rw [exp_le_exp]
  have := degree_le_denDegree E n
  omega

private def weight (s : List ℕ+) : ℕ := (s.map PNat.val).sum

universe u

private theorem trunc_no_relation (w : ℕ) :
    ∀ {I : Type u} [Fintype I] [Nonempty I] (s : I → List ℕ+) (c : I → E[X]),
      Function.Injective s → (∀ i, weight (s i) = w) → (∀ i k, k ∈ s i → (k : ℕ) < Fintype.card E) →
      (∀ i, c i ≠ 0) → Decays E (fun n ↦ ∑ i, (c i : RatFunc E) * trunc E n (s i)) → False := by
  classical
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro I _ _ s c hinj hw hs hc hz
    obtain ⟨imax, hmax⟩ := Finite.exists_max (fun i ↦ (c i).natDegree)
    let C : ℤ := (c imax).natDegree
    have hC (i : I) : inftyValuation E (c i : RatFunc E) ≤ exp C := by
      rw [poly_value E (hc i), exp_le_exp]
      exact Int.ofNat_le.mpr (hmax i)
    have hex := eventually_zero E s c hs hC hz
    by_cases h0 : w = 0
    · have hnil (i : I) : s i = [] := by
        have he := (hw i).trans h0
        cases hi : s i with
        | nil => rfl
        | cons k l => simp [hi, weight, k.pos.ne'] at he
      have instSub : Subsingleton I := ⟨fun i j ↦ hinj ((hnil i).trans (hnil j).symm)⟩
      obtain ⟨n, hn⟩ := hex.exists
      rw [Finset.sum_eq_single imax (fun j _ hj ↦ (hj (Subsingleton.elim _ _)).elim)
        (by simp)] at hn
      exact RatFunc.algebraMap_ne_zero (hc imax) (by simpa [hnil, trunc] using hn)
    · have hne (i : I) : s i ≠ [] := fun e ↦ h0 (by simpa [e, weight] using (hw i).symm)
      let k (i : I) := (s i).head (hne i)
      let l (i : I) := (s i).tail
      have hcons (i : I) : k i :: l i = s i := List.cons_head_tail (hne i)
      obtain ⟨i₀, hmin⟩ := Finite.exists_min k
      let J := {i // k i = k i₀}
      have instJ : Nonempty J := ⟨⟨i₀, rfl⟩⟩
      have hw' (i : I) : (k i : ℕ) + weight (l i) = w := by
        simpa [weight] using (hcons i ▸ hw i : weight (k i :: l i) = w)
      refine ih (w - k i₀) (by have := (k i₀).pos; omega) (I := J)
        (fun i ↦ l i) (fun i ↦ c i) ?_ ?_ ?_ (fun i ↦ hc i) ?_
      · intro i j hij
        apply Subtype.ext
        apply hinj
        rw [← hcons i, ← hcons j, i.2, j.2]
        exact congrArg _ hij
      · intro i
        have hh := hw' i
        rw [i.2] at hh
        omega
      · intro i a ha
        exact hs i a (hcons i ▸ List.mem_cons_of_mem _ ha)
      · apply tails_decay E k l c hC (k i₀) hmin
        simpa only [hcons] using hex

omit [Fintype E] in
private theorem decays_of_tendsto (a : ℕ → RatFunc E)
    (h : Tendsto (fun n ↦ algebraMap (RatFunc E) (CompletionAtInfty E) (a n)) atTop (𝓝 0)) :
    Decays E a := by
  let emb := algebraMap (RatFunc E) (CompletionAtInfty E)
  have he (x : RatFunc E) : Valued.v (emb x) = inftyValuation E x :=
    @Valued.extensionValuation_apply_coe (RatFunc E) _ ℤᵐ⁰ _ (inftyValued E) x
  intro b
  let y := emb (RatFunc.X ^ b)
  have hy : y ≠ 0 := (_root_.map_ne_zero emb).mpr (zpow_ne_zero _ RatFunc.X_ne_zero)
  have hball := (Valued.isOpen_closedBall (CompletionAtInfty E)
    (r := Valued.v.restrict y) (by simpa using hy)).mem_nhds (x := 0) (by simp)
  filter_upwards [h hball] with n hn
  have hv := Valued.v.restrict_le_iff.mp (show Valued.v.restrict (emb (a n)) ≤
    Valued.v.restrict y from hn)
  rwa [he, show Valued.v y = exp b from (he _).trans (inftyValuation.X_zpow E b)] at hv

end DegreeBlocks

omit [Finite F] in
private theorem smallValues_subset (w : ℕ) : 𝒯0 F w ⊆ 𝒵 F w := by
  intro x hx
  obtain ⟨r, s, ⟨hs, _⟩, rfl⟩ := Set.mem_iUnion.mp hx
  exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨r.val, s, hs, rfl⟩)

omit [Finite F] in
private theorem rank_bound_of_independent (w : ℕ)
    (hi : LinearIndependent (RatFunc F) (Subtype.val : 𝒯0 F w → CompletionAtInfty F)) :
    Module.rank (RatFunc F) (𝒵 F w) ≥ Set.ncard (𝒯0 F w) := by
  have hi' : LinearIndependent (RatFunc F) (Set.inclusion (smallValues_subset F w)) :=
    .of_comp (𝒵 F w).subtype hi
  exact (Cardinal.natCast_toNat_le _).trans hi'.cardinal_le_rank

private theorem small_independent (w : ℕ+) :
    LinearIndependent (RatFunc F) (Subtype.val : 𝒯0 F w → CompletionAtInfty F) := by
  classical
  let instFin := Fintype.ofFinite F
  rw [linearIndependent_iff]
  intro a ha
  by_contra hne
  let I := ↥a.support
  have instI : Nonempty I := (Finsupp.support_nonempty_iff.mpr hne).to_subtype
  let x (i : I) : CompletionAtInfty F := i.val.val
  have repr (i : I) : ∃ (r : ℕ+) (s : Fin r → ℕ+), (∑ j, (s j : ℕ)) = w ∧
      (∀ j, (s j : ℕ) < Fintype.card F) ∧ ζ_A F s = x i := by
    obtain ⟨r, s, ⟨hw, hs⟩, he⟩ := Set.mem_iUnion.mp i.val.property
    exact ⟨r, s, hw, by simpa only [Nat.card_eq_fintype_card] using hs, he⟩
  choose r s hw hs he using repr
  let l (i : I) := List.ofFn (s i)
  let emb := algebraMap (RatFunc F) (CompletionAtInfty F)
  have hlim (i : I) : Tendsto (fun n ↦ emb (trunc F n (l i))) atTop (𝓝 (x i)) := by
    rw [← he]
    exact trunc_tendsto F (s i) (hs i)
  have hinj : Function.Injective l := by
    intro i j hij
    apply Subtype.ext
    apply Subtype.ext
    exact tendsto_nhds_unique ((hlim i).congr (fun n ↦ by rw [hij])) (hlim j)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors F[X]) (fun i : I ↦ a i.val)
  choose c hc using hd
  let D : RatFunc F := d.val
  have hD : D ≠ 0 := RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero d.2)
  have hcoeff (i : I) : (c i : RatFunc F) = D * a i.val := by
    simpa only [D, coePolynomial_eq_algebraMap, Algebra.smul_def] using hc i
  have hrel : ∑ i : I, emb (a i.val) * x i = 0 := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def] at ha
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach a.support (fun i ↦ emb (a i) * i.val)).trans ha
  have hrel' : ∑ i : I, emb (c i : RatFunc F) * x i = 0 := by
    simp only [hcoeff, map_mul, mul_assoc, ← Finset.mul_sum, hrel, mul_zero]
  apply trunc_no_relation F w l c hinj
  · intro i
    simpa [weight, l, ← List.ofFn_comp', List.sum_ofFn] using hw i
  · intro i k hk
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hk
    exact hj ▸ hs i j
  · intro i hi
    apply (mul_ne_zero hD (Finsupp.mem_support_iff.mp i.property))
    rw [← hcoeff, hi]
    simp
  · apply decays_of_tendsto
    have ht := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) ↦
      (tendsto_const_nhds (x := emb (c i : RatFunc F))).mul (hlim i))
    simpa only [emb, map_sum, map_mul, hrel'] using ht

/--
**Linear independence of multiple zeta values with small entries.** Let $F$ be a finite field
with $q$ elements, $K = F(t)$, and $w$ a positive integer. Let $\mathcal{T}^0_w$ be the set of
multiple zeta values $\zeta_A(s_1, \dots, s_r)$ over $F$ with $r \ge 1$, positive integers
$s_1, \dots, s_r$ with sum $w$, and $s_i < q$ for all $i$, and let $\mathcal{Z}_w$ be the
$K$-vector space spanned by all multiple zeta values of weight $w$. Then the elements of
$\mathcal{T}^0_w$ are linearly independent over $K$, and
$\dim_K \mathcal{Z}_w \ge |\mathcal{T}^0_w|$.

Source: T. N. Dac, `On Zagier-Hoffman's conjectures in positive characteristic`, Annals of Math, 194 (1) 2021. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2021-194-1-ZagierHoffmanPositiveChar.lean Via leanprover/lean-eval@38361be, problem `annals_zagier_hoffman_positive_char`.
-/
public theorem theorem_B (w : ℕ+) :
    LinearIndependent (RatFunc F) (Subtype.val : 𝒯0 F w → CompletionAtInfty F) ∧
    Module.rank (RatFunc F) (𝒵 F w) ≥ Set.ncard (𝒯0 F w)
    := by
  have hi := small_independent F w
  exact ⟨hi, rank_bound_of_independent F w hi⟩

end ZagierHoffmanPositiveChar

end MathlibExt.NumberTheory.ZagierHoffmanPositiveCharWanted
