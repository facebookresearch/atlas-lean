/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.InjectivityCriterionIsInjectiveIffJacobianDetNeZero

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coefficients of the reaction-network Jacobian

Multiplying each Jacobian column by its concentration clears the differentiation shift in
its exponents. In the resulting determinant, only selections of distinct reactions survive.
At unit concentrations, switching on just the rates of one such selection isolates its
coefficient. Switching on only the outflows gives the identity matrix and fixes the sign.

## References

* [G. Craciun and M. Feinberg, *Multiple Equilibria in Complex Chemical Reaction Networks:
  I. The Injectivity Property* (Theorems 3.1 and 3.3)][craciun2005injectivity].
-/

namespace WantedExt.Biology.Biophysics.InjectivityCriterionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced MvPolynomial

variable {S ρ : Type*} (N : ReactionNetwork S ρ)

-- Include the outflows among the reactions for the determinant expansion.
private def reactant [DecidableEq S] : ρ ⊕ S → S → ℕ :=
  Sum.elim N.src fun i j => if i = j then 1 else 0

private def displacement [DecidableEq S] : ρ ⊕ S → S → ℤ :=
  Sum.elim (fun r i => (N.src r i : ℤ) - N.prod r i) fun i j => if i = j then 1 else 0

private noncomputable def weight [Fintype S] [DecidableEq S] (q : ρ ⊕ S) :
    (S ⊕ (ρ ⊕ S)) →₀ ℕ :=
  Finsupp.single (.inr q) 1 + ∑ j, Finsupp.single (.inl j) (reactant N q j)

private theorem weight_species [Fintype S] [DecidableEq S] (q : ρ ⊕ S) (j : S) :
    weight N q (.inl j) = reactant N q j := by
  classical
  simp [weight, Finsupp.single_apply]

private theorem weight_rate [Fintype S] [DecidableEq S] [DecidableEq ρ] (q i : ρ ⊕ S) :
    weight N q (.inr i) = if q = i then 1 else 0 := by
  classical
  simp [weight, Finsupp.single_apply]

private theorem reactionMonomial [Fintype S] [DecidableEq S] (q : ρ ⊕ S) (z : ℤ) :
    monomial (weight N q) z =
      X (.inr q) * (∏ j, X (.inl j) ^ reactant N q j) * C z := by
  simp_rw [X_pow_eq_monomial, ← monomial_sum_one]
  rw [weight, mul_comm _ (C z), X, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]

private theorem formation_eq_sum [Fintype S] [DecidableEq S] [Fintype ρ] (s : S) :
    formationPoly N s = ∑ q, monomial (weight N q) (displacement N q s) := by
  classical
  simp [Fintype.sum_sum_type, reactionMonomial, displacement, reactant, formationPoly,
    Finset.prod_ite_eq]

section Expansion

variable [Fintype S] [DecidableEq S] [Fintype ρ]

private theorem scaled_entry (s j : S) :
    X (.inl j) * pderiv (.inl j) (formationPoly N s) =
      ∑ q, monomial (weight N q) (displacement N q s) * C (reactant N q j : ℤ) := by
  rw [formation_eq_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [X_mul_pderiv_monomial, weight_species, nsmul_eq_mul, map_natCast, mul_comm]

private noncomputable def minorTerm (f : S → ρ ⊕ S) : ℤ :=
  (∏ s, displacement N (f s) s) * (Matrix.of fun s j => (reactant N (f s) j : ℤ)).det

omit [Fintype ρ] in
private theorem minorTerm_zero {f : S → ρ ⊕ S} (hf : ¬ Function.Injective f) :
    minorTerm N f = 0 := by
  obtain ⟨s, t, he, hne⟩ := Function.not_injective_iff.mp hf
  rw [minorTerm, Matrix.det_zero_of_row_eq hne (congrArg (fun q j => (reactant N q j : ℤ)) he),
    mul_zero]

-- Expand by multilinearity in rows, before collecting equal monomials.
private theorem scaled_expansion :
    (∏ s : S, X (.inl s)) * jacobianDetPoly N =
      ∑ f : S → ρ ⊕ S, monomial (∑ s, weight N (f s)) (minorTerm N f) := by
  classical
  let row (s : S) (q : ρ ⊕ S) (j : S) :=
    monomial (weight N q) (displacement N q s) * C (reactant N q j : ℤ)
  have expand := Matrix.detRowAlternating.toMultilinearMap.map_sum row
  change (Matrix.of fun s => ∑ q, row s q).det =
    ∑ f : S → ρ ⊕ S, (Matrix.of fun s j => row s (f s) j).det at expand
  have hrows : (Matrix.of fun s j => ∑ q, row s q j) = Matrix.of (fun s => ∑ q, row s q) := by
    ext s j
    simp
  rw [jacobianDetPoly, ← Matrix.det_mul_row]
  simp_rw [Matrix.of_apply, scaled_entry]
  rw [hrows, expand]
  apply Finset.sum_congr rfl
  intro f _
  let A := Matrix.of fun s j => (reactant N (f s) j : ℤ)
  change (Matrix.of fun s j => monomial (weight N (f s)) (displacement N (f s) s) *
    C.mapMatrix A s j).det = _
  rw [Matrix.det_mul_column, ← RingHom.map_det, ← monomial_sum_prod, mul_comm, C_mul_monomial]
  simp [minorTerm, A, mul_comm]

-- The rate coordinates of the exponent record exactly which reactions were chosen.
omit [Fintype ρ] in
private theorem exponent_injective :
    Function.Injective (fun T : Finset (ρ ⊕ S) => ∑ q ∈ T, weight N q) := by
  classical
  intro T U h
  ext i
  have hi := congrArg (fun m : (S ⊕ (ρ ⊕ S)) →₀ ℕ => m (.inr i)) h
  simp [weight_rate] at hi
  by_cases hT : i ∈ T <;> by_cases hU : i ∈ U <;> simp_all

omit [Fintype ρ] in
private theorem exponent_eq_iff (T : Finset (ρ ⊕ S)) (hT : T.card = Fintype.card S)
    (f : S → ρ ⊕ S) (hf : Function.Injective f) :
    (∑ s, weight N (f s)) = (∑ q ∈ T, weight N q) ↔ ∀ s, f s ∈ T := by
  classical
  rw [← Finset.sum_image hf.injOn, (exponent_injective N).eq_iff]
  constructor
  · intro h s
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ s)
  · intro h
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun s _ => h s)
    simp [hT, Finset.card_image_of_injective _ hf]

private noncomputable def atRates (k : ρ ⊕ S → ℝ) (p : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) :=
  aeval (Sum.elim (fun _ : S => (1 : ℝ)) k) p

omit [Fintype ρ] in
private theorem eval_selection (k : ρ ⊕ S → ℝ) (f : S → ρ ⊕ S) (z : ℤ) :
    atRates k (monomial (∑ s, weight N (f s)) z) = z * ∏ s, k (f s) := by
  simp [atRates, monomial_sum_index, reactionMonomial, map_prod]

private theorem isolate_coeff [DecidableEq ρ] (T : Finset (ρ ⊕ S))
    (hT : T.card = Fintype.card S) :
    atRates (fun q => if q ∈ T then 1 else 0) (jacobianDetPoly N) =
      (((∏ s : S, X (Sum.inl s : S ⊕ (ρ ⊕ S))) * jacobianDetPoly N).coeff
        (∑ q ∈ T, weight N q) : ℤ) := by
  classical
  let k (q : ρ ⊕ S) : ℝ := if q ∈ T then 1 else 0
  have he := congrArg (atRates k) (scaled_expansion N)
  simp only [atRates, map_mul, map_prod, aeval_X, Sum.elim_inl, Finset.prod_const_one, one_mul,
    map_sum] at he
  rw [atRates, he, scaled_expansion, coeff_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : Function.Injective f
  · change atRates k _ = _
    rw [eval_selection, coeff_monomial]
    simp only [k, Fintype.prod_boole, exponent_eq_iff N T hT f hf]
    split <;> simp
  · simp [minorTerm_zero N hf]

-- With only unit outflows active the Jacobian is the identity, even for no species.
private theorem atRates_outflows :
    atRates (Sum.elim (fun _ => 0) (fun _ => 1)) (jacobianDetPoly N) = 1 := by
  classical
  rw [atRates, jacobianDetPoly, AlgHom.map_det, ← Matrix.det_one (n := S) (R := ℝ)]
  congr 1
  ext s j
  change aeval _ (pderiv (.inl j) (formationPoly N s)) = (1 : Matrix S S ℝ) s j
  by_cases h : s = j <;> simp [formationPoly, Matrix.one_apply, h]

-- Join the two boundary rate vectors by a path lying strictly inside the orthant.
private theorem atRates_nonneg
    (hnz : ∀ k, (∀ q, 0 < k q) → atRates k (jacobianDetPoly N) ≠ 0)
    (k : ρ ⊕ S → ℝ) (hk : ∀ q, 0 ≤ k q) : 0 ≤ atRates k (jacobianDetPoly N) := by
  let a : ρ ⊕ S → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  let path (t : ℝ) (q : ρ ⊕ S) := (1 - t) * a q + t * k q + t * (1 - t)
  let F (t : ℝ) := atRates (path t) (jacobianDetPoly N)
  have hc : Continuous F := by
    simp only [F, atRates, aeval_def, eval₂_eq_eval_map]
    apply Continuous.comp (MvPolynomial.continuous_eval _)
    apply continuous_pi
    intro i
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, path] <;> fun_prop
  have h₀ : F 0 = 1 := by simpa [F, path, a] using atRates_outflows N
  by_contra! hneg
  have h₁ : F 1 < 0 := by simpa [F, path] using hneg
  obtain ⟨t, ht, hz⟩ := intermediate_value_Ioo' (zero_le_one : (0 : ℝ) ≤ 1) hc.continuousOn
    (show 0 ∈ Set.Ioo (F 1) (F 0) from ⟨h₁, h₀ ▸ zero_lt_one⟩)
  apply hnz (path t) _ hz
  intro q
  have ha : 0 ≤ a q := by cases q <;> simp [a]
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) ha) (mul_nonneg ht.1.le (hk q)))
    (mul_pos ht.1 (sub_pos.mpr ht.2))

private theorem coeff_nonneg_of_boundary
    (hb : ∀ k, (∀ q, 0 ≤ k q) → 0 ≤ atRates k (jacobianDetPoly N)) (m) :
    0 ≤ (jacobianDetPoly N).coeff m := by
  classical
  let shift : (S ⊕ (ρ ⊕ S)) →₀ ℕ := ∑ s : S, Finsupp.single (.inl s) 1
  let n := shift + m
  have hshift : (∏ s : S, X (Sum.inl s : S ⊕ (ρ ⊕ S))) = monomial shift (1 : ℤ) :=
    (monomial_sum_one Finset.univ _).symm
  have hc : ((∏ s : S, X (Sum.inl s : S ⊕ (ρ ⊕ S))) * jacobianDetPoly N).coeff n =
      (jacobianDetPoly N).coeff m := by rw [hshift, coeff_monomial_mul, one_mul]
  rw [← hc]
  by_cases hn : ∃ f : S → ρ ⊕ S, Function.Injective f ∧ (∑ s, weight N (f s)) = n
  · obtain ⟨f, hf, he⟩ := hn
    let T := Finset.univ.image f
    have hT : T.card = Fintype.card S := Finset.card_image_of_injective _ hf
    have hw : (∑ q ∈ T, weight N q) = n := (Finset.sum_image hf.injOn).trans he
    have hb' := hb (fun q => if q ∈ T then 1 else 0) (fun q => by split <;> norm_num)
    rw [isolate_coeff N T hT, hw] at hb'
    exact_mod_cast hb'
  · rw [scaled_expansion, coeff_sum]
    apply le_of_eq
    symm
    apply Finset.sum_eq_zero
    intro f _
    by_cases hf : Function.Injective f
    · simp [coeff_monomial, show (∑ s, weight N (f s)) ≠ n from fun h => hn ⟨f, hf, h⟩]
    · simp [minorTerm_zero N hf]

end Expansion

private theorem positive_eval {ι : Type*} (p : MvPolynomial ι ℤ) (hp : p ≠ 0)
    (hc : ∀ m, 0 ≤ p.coeff m) (x : ι → ℝ) (hx : ∀ i, 0 < x i) : 0 < aeval x p := by
  rw [aeval_def, eval₂_eq]
  apply Finset.sum_pos _ (support_nonempty.mpr hp)
  intro m hm
  apply mul_pos _ (Finset.prod_pos fun i _ => pow_pos (hx i) _)
  exact Int.cast_pos.mpr <| lt_of_le_of_ne (hc m) (mem_support_iff.mp hm).symm

/-- **Coefficient criterion for natural-number coefficients** (the case of natural-number
coefficients of Craciun–Feinberg 2005, Theorem 3.3). Let `N` be a network whose complexes have
natural-number coefficients, with finitely many species and reactions, with no reaction from a
complex to itself and at most one reaction between two complexes, operated with an outflow
reaction for every species. Then `N` is injective if and only if every coefficient of the
Jacobian determinant `det (∂p_N/∂c)`, expanded as a polynomial in the concentrations and the rate
constants, is nonnegative.

Source: G. Craciun, M. Feinberg, SIAM J. Appl. Math. 65 (2005) 1526–1546, Theorem 3.3. -/
public theorem isInjective_iff_coeff_jacobianDet_nonneg [Fintype S] [DecidableEq S]
    [Fintype ρ] (hloop : ∀ r, N.src r ≠ N.prod r)
    (hsimple : Function.Injective fun r => (N.src r, N.prod r)) :
    IsInjective N ↔ ∀ m, 0 ≤ (jacobianDetPoly N).coeff m := by
  clear hloop hsimple
  rw [isInjective_iff_jacobianDet_ne_zero N]
  constructor
  · intro hnz
    apply coeff_nonneg_of_boundary N
    exact atRates_nonneg N fun k hk => hnz (fun _ => 1) k (fun _ => zero_lt_one) hk
  · intro h c k hc hk
    have hp : jacobianDetPoly N ≠ 0 := by
      intro hz
      simpa [hz, atRates] using atRates_outflows N
    exact (positive_eval _ hp h _ (Sum.rec hc hk)).ne'

end WantedExt.Biology.Biophysics.InjectivityCriterionWanted
