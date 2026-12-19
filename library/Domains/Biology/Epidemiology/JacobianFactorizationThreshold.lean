/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import MathlibExt.Analysis.ODE.LinearizedInstability
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Jacobian factorization threshold and admissible reproduction numbers

For a rational polynomial presentation of the parameter dependence of an equilibrium
Jacobian (for example, at a disease-free equilibrium) with the stated block structure,
factor the symbolic characteristic polynomial, normalize to positive
leading coefficients, discard linear factors with negative roots throughout the parameter
domain, and select exactly the Descartes factors whose constant coefficient is negative
somewhere on the domain. At an evaluation point `a` in a domain of nonnegative parameters,
with a nonempty selected family whose expanded positive constant parts are strictly
positive at `a`, the ratio of each selected factor's expanded negative and positive
constant terms exceeds one exactly when its constant coefficient is negative at `a`.
If their maximum exceeds one, then under the block form with a Hurwitz healthy block the
full Jacobian has a positive real eigenvalue; with `C¹` regularity, the field vanishing
at the equilibrium and the Jacobian as derivative there, the equilibrium is unstable and
every admissible next-generation decomposition of the same disease block has `R0 > 1`;
equivalently, one admissible decomposition with `R0 ≤ 1` forces the factorization maximum
to be at most one.

The parameter evaluation `evaluateFactor`, the expanded positive terms `positiveTerms`,
and the selection predicates `IsDescartesFactor`, `HasUniformlyNegativeRoot` and
`IsAdmissible` are stated here together with the threshold theorem.

## Main results

* `factorization_threshold`: the Jacobian factorization threshold and admissible
  reproduction numbers statement above.

## References

* F. Avram, R. Adenane, L. Basnarkov and M. D. Johnston, "Algorithmic Approach for a
  Unique Definition of the Next-Generation Matrix", Mathematics 12, 27,
  https://doi.org/10.3390/math12010027; arXiv:2311.16686 (2023), Jacobian factorization
  threshold section, https://doi.org/10.48550/arXiv.2311.16686.
-/

@[expose] public section

namespace WantedExt.Biology.JacobianFactorizationThresholdWanted

open Matrix
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- Evaluate rational polynomial parameter coefficients at real parameter values. -/
noncomputable def evaluateFactor {k : ℕ}
    (p : Polynomial (MvPolynomial (Fin k) ℚ)) (a : Fin k → ℝ) : Polynomial ℝ :=
  p.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a)

/-- The evaluated positive terms of an expanded parameter polynomial. The negative terms
are obtained by applying this definition to its negation. -/
noncomputable def positiveTerms {k : ℕ} (p : MvPolynomial (Fin k) ℚ)
    (a : Fin k → ℝ) : ℝ :=
  ∑ m ∈ p.support, max (p.coeff m : ℝ) 0 * ∏ j, a j ^ m j

/-- A nonconstant factor with positive leading coefficient and nonnegative nonconstant
coefficients throughout the parameter domain, whose constant coefficient is negative at
some point of the domain. Zero nonconstant coefficients are allowed. -/
def IsDescartesFactor {k : ℕ} (Ω : Set (Fin k → ℝ))
    (p : Polynomial (MvPolynomial (Fin k) ℚ)) : Prop :=
  (∀ a ∈ Ω, 0 < (evaluateFactor p a).natDegree ∧
    0 < (evaluateFactor p a).leadingCoeff ∧
    ∀ d : ℕ, 0 < d → 0 ≤ (evaluateFactor p a).coeff d) ∧
    ∃ a ∈ Ω, (evaluateFactor p a).coeff 0 < 0

/-- A linear factor with a negative root at every point of the parameter domain.
The root and positive leading coefficient may depend on the parameter point. -/
def HasUniformlyNegativeRoot {k : ℕ} (Ω : Set (Fin k → ℝ))
    (p : Polynomial (MvPolynomial (Fin k) ℚ)) : Prop :=
  ∀ a ∈ Ω, ∃ r : ℝ, r < 0 ∧ ∃ c : ℝ, 0 < c ∧
    evaluateFactor p a = Polynomial.C c * (Polynomial.X - Polynomial.C r)

/-- An admissible symbolic decomposition of the fixed disease block: the expanded entries
of `F` have no negative terms, and `V` is a nonsingular M-matrix on the parameter domain. -/
def IsAdmissible {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (Ω : Set (Fin k → ℝ)) (A F V : Matrix ι ι (MvPolynomial (Fin k) ℚ)) : Prop :=
  F - V = A ∧ (∀ i j m, 0 ≤ (F i j).coeff m) ∧
    ∀ a ∈ Ω, (V.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a)).IsNonsingularMMatrix

/-- Evaluation of a parameter polynomial as a sum over its support. -/
private theorem eval₂Hom_eq_sum {k : ℕ} (q : MvPolynomial (Fin k) ℚ) (a : Fin k → ℝ) :
    MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a q
      = ∑ m ∈ q.support, ((q.coeff m : ℚ) : ℝ) * ∏ j, a j ^ m j := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  have hcast : (algebraMap ℚ ℝ) (q.coeff m) = ((q.coeff m : ℚ) : ℝ) := map_ratCast _ _
  rw [hcast]

/-- Evaluation splits as positive minus negative expanded terms. -/
private theorem eval₂Hom_eq_positiveTerms_sub {k : ℕ} (q : MvPolynomial (Fin k) ℚ)
    (a : Fin k → ℝ) :
    MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a q
      = positiveTerms q a - positiveTerms (-q) a := by
  rw [eval₂Hom_eq_sum]
  simp only [positiveTerms, MvPolynomial.support_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_neg]
  push_cast
  rw [← sub_mul, max_zero_sub_eq_self]

/-- The constant coefficient of an evaluated factor is the evaluation of its constant
term. -/
private theorem coeff_zero_evaluateFactor {k : ℕ} (p : Polynomial (MvPolynomial (Fin k) ℚ))
    (a : Fin k → ℝ) :
    (evaluateFactor p a).coeff 0
      = MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a (p.coeff 0) := by
  unfold evaluateFactor
  exact Polynomial.coeff_map _ 0

/-- When the positive constant part is positive at `a`, the ratio exceeds one exactly
when the evaluated constant coefficient is negative. -/
private theorem one_lt_ratio_iff {k n : ℕ} (p : Fin n → Polynomial (MvPolynomial (Fin k) ℚ))
    (a : Fin k → ℝ) (i : Fin n)
    (hpos : 0 < positiveTerms ((p i).coeff 0) a) :
    1 < positiveTerms (-((p i).coeff 0)) a / positiveTerms ((p i).coeff 0) a
      ↔ (evaluateFactor (p i) a).coeff 0 < 0 := by
  rw [one_lt_div hpos, coeff_zero_evaluateFactor, eval₂Hom_eq_positiveTerms_sub]
  constructor <;> intro h <;> linarith

/-- Evaluated entries of a matrix with nonnegative expanded entries are nonnegative. -/
private theorem map_entry_nonneg {ι : Type*} {k : ℕ}
    (F : Matrix ι ι (MvPolynomial (Fin k) ℚ)) (a : Fin k → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hF : ∀ i j m, 0 ≤ (F i j).coeff m) (i j : ι) :
    0 ≤ (F.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a)) i j := by
  rw [Matrix.map_apply, eval₂Hom_eq_sum]
  refine Finset.sum_nonneg fun m _ => mul_nonneg ?_ ?_
  · exact Rat.cast_nonneg.mpr (hF i j m)
  · exact Finset.prod_nonneg fun j _ => pow_nonneg (ha j) _

/-- A real polynomial with positive leading coefficient, nonnegative nonconstant
coefficients and negative constant term has a positive real root. -/
private theorem exists_pos_root_of_neg_const {q : Polynomial ℝ}
    (hdeg : 0 < q.natDegree) (hlead : 0 < q.leadingCoeff)
    (hnneg : ∀ d : ℕ, 0 < d → 0 ≤ q.coeff d)
    (hconst : q.coeff 0 < 0) :
    ∃ r : ℝ, 0 < r ∧ q.eval r = 0 := by
  have hM1 : (1 : ℝ) < -q.coeff 0 / q.leadingCoeff + 1 := by
    have hdiv : 0 < -q.coeff 0 / q.leadingCoeff :=
      div_pos (neg_pos.mpr hconst) hlead
    linarith
  have hMnonneg : (0 : ℝ) ≤ -q.coeff 0 / q.leadingCoeff + 1 := le_trans zero_le_one hM1.le
  have hpow : -q.coeff 0 / q.leadingCoeff + 1
      ≤ (-q.coeff 0 / q.leadingCoeff + 1) ^ q.natDegree := by
    calc -q.coeff 0 / q.leadingCoeff + 1 = (-q.coeff 0 / q.leadingCoeff + 1) ^ 1 :=
            (pow_one _).symm
      _ ≤ (-q.coeff 0 / q.leadingCoeff + 1) ^ q.natDegree :=
            pow_le_pow_right₀ hM1.le hdeg
  have h0mem : 0 ∈ Finset.range (q.natDegree + 1) :=
    Finset.mem_range.mpr (Nat.succ_pos _)
  have hNmem : q.natDegree ∈ (Finset.range (q.natDegree + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨ne_of_gt hdeg, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  have hnonneg : ∀ i ∈ (Finset.range (q.natDegree + 1)).erase 0,
      0 ≤ q.coeff i * (-q.coeff 0 / q.leadingCoeff + 1) ^ i := by
    intro i hi
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    exact mul_nonneg (hnneg i (Nat.pos_of_ne_zero hi0)) (pow_nonneg hMnonneg i)
  have hsumge : q.coeff q.natDegree * (-q.coeff 0 / q.leadingCoeff + 1) ^ q.natDegree
      ≤ ∑ i ∈ (Finset.range (q.natDegree + 1)).erase 0,
        q.coeff i * (-q.coeff 0 / q.leadingCoeff + 1) ^ i :=
    Finset.single_le_sum hnonneg hNmem
  have heval : q.eval (-q.coeff 0 / q.leadingCoeff + 1)
      = q.coeff 0 + ∑ i ∈ (Finset.range (q.natDegree + 1)).erase 0,
        q.coeff i * (-q.coeff 0 / q.leadingCoeff + 1) ^ i := by
    rw [Polynomial.eval_eq_sum_range]
    simp only [← Finset.add_sum_erase _ _ h0mem, pow_zero, mul_one]
  rw [Polynomial.coeff_natDegree] at hsumge
  have hLN : q.leadingCoeff * (-q.coeff 0 / q.leadingCoeff + 1)
      ≤ q.leadingCoeff * (-q.coeff 0 / q.leadingCoeff + 1) ^ q.natDegree :=
    mul_le_mul_of_nonneg_left hpow hlead.le
  have hLne : q.leadingCoeff ≠ 0 := ne_of_gt hlead
  have hlead' : q.coeff 0 + q.leadingCoeff * (-q.coeff 0 / q.leadingCoeff + 1)
      = q.leadingCoeff := by
    field_simp
    ring
  have hpos : 0 < q.eval (-q.coeff 0 / q.leadingCoeff + 1) := by
    rw [heval]
    linarith [hsumge, hLN, hlead', hlead]
  have hcont : ContinuousOn (fun x => q.eval x)
      (Set.Icc 0 (-q.coeff 0 / q.leadingCoeff + 1)) :=
    (Polynomial.continuous _).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Ioo (q.eval 0) (q.eval (-q.coeff 0 / q.leadingCoeff + 1)) :=
    ⟨by rwa [← Polynomial.coeff_zero_eq_eval_zero], hpos⟩
  have hsub := intermediate_value_Ioo hMnonneg hcont hmem
  obtain ⟨r, hrIoo, hrEq⟩ := hsub
  exact ⟨r, hrIoo.1, hrEq⟩

/-- A real root of the characteristic polynomial is a complex eigenvalue. -/
private theorem mem_spectrum_of_isRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {r : ℝ} (h : A.charpoly.eval r = 0) :
    (r : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  have hcast : ((r : ℂ)) = algebraMap ℝ ℂ r := by simp
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Polynomial.IsRoot.def,
    Polynomial.eval_map, hcast, Polynomial.eval₂_at_apply, h, map_zero]

/-- **Jacobian factorization threshold and admissible reproduction numbers.**
Let `xstar` be an equilibrium of `f` (`f xstar = 0`, for example a disease-free equilibrium),
and let `J` have rational polynomial entries in the parameters and evaluate at `a` to the
stated block Jacobian of `f` at `xstar`. Factor the symbolic characteristic polynomial of `J`, normalize to positive leading coefficients, discard linear
factors with negative roots throughout the parameter domain, and select exactly the
Descartes factors whose constant coefficient is negative at some point of the domain.
For each selected factor the ratio of its expanded negative and positive constant terms
exceeds one exactly when its constant coefficient is negative. If their maximum exceeds
one, the full Jacobian has a positive real eigenvalue and the equilibrium is unstable.
Every admissible decomposition of the same disease block then has `R0 > 1`; equivalently,
one admissible decomposition with `R0 ≤ 1` forces the factorization maximum to be at most one.

This states the result at an arbitrary point of a domain of nonnegative parameters.
The block form and Hurwitz condition are the linearization consequences of assumptions
(A1)–(A5). The finite selected family
is assumed nonempty, and the expanded positive constant part is strictly positive at the
evaluation point so that the ratio is defined with positive denominator. The expanded
negative part may be zero there. `C¹` regularity is supplied for nonlinear instability, expressed
by escaping finite-time solution segments. No converse or comparison of numerical values
away from the threshold is asserted. The infected-block spectral threshold is
`MathlibExt.Biology.Epidemiology.NextGenerationMatrix.exists_re_pos_iff_one_lt_R0`.

Source: F. Avram, R. Adenane, L. Basnarkov and M. D. Johnston,
"Algorithmic Approach for a Unique Definition of the Next-Generation Matrix",
Mathematics 12, 27, https://doi.org/10.3390/math12010027;
arXiv:2311.16686 (2023), Jacobian factorization threshold section,
https://doi.org/10.48550/arXiv.2311.16686. -/
public theorem factorization_threshold
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (k n : ℕ) (Ω : Set (Fin k → ℝ)) (a : Fin k → ℝ)
    (hΩ : ∀ b ∈ Ω, ∀ j, 0 ≤ b j) (ha : a ∈ Ω)
    (J : Matrix (ι ⊕ κ) (ι ⊕ κ) (MvPolynomial (Fin k) ℚ))
    (A : Matrix ι ι (MvPolynomial (Fin k) ℚ))
    (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ)
    (hblock : J.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a) =
      fromBlocks (A.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a)) 0 C D)
    (hD : D.IsHurwitz)
    (f : (ι ⊕ κ → ℝ) → ι ⊕ κ → ℝ) (xstar : ι ⊕ κ → ℝ)
    (hf : f xstar = 0)
    (hfC1 : ContDiff ℝ 1 f)
    (hfJ : HasFDerivAt f (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (J.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a)))) xstar)
    (p : Fin n → Polynomial (MvPolynomial (Fin k) ℚ))
    (hfactor : J.charpoly = ∏ i, p i)
    (hnormalized : ∀ i, ∀ b ∈ Ω, 0 < (evaluateFactor (p i) b).leadingCoeff)
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (hselected : ∀ i, i ∈ S ↔ IsDescartesFactor Ω (p i) ∧
      ¬ HasUniformlyNegativeRoot Ω (p i))
    (hparts : ∀ i ∈ S, 0 < positiveTerms ((p i).coeff 0) a) :
    let e := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a
    let ratio : Fin n → ℝ := fun i =>
      positiveTerms (-((p i).coeff 0)) a / positiveTerms ((p i).coeff 0) a
    let RJ := S.sup' hS ratio
    (∀ i ∈ S, 1 < ratio i ↔ (evaluateFactor (p i) a).coeff 0 < 0) ∧
    (1 < RJ →
      (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ ((J.map e).map (algebraMap ℝ ℂ))) ∧
      ∃ ε > 0, ∀ δ > 0, ∃ x₀ : ι ⊕ κ → ℝ, ‖x₀ - xstar‖ < δ ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → ι ⊕ κ → ℝ,
          x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t)) t) ∧
          ε ≤ ‖x T - xstar‖) ∧
    (1 < RJ → ∀ F V : Matrix ι ι (MvPolynomial (Fin k) ℚ),
      IsAdmissible Ω A F V → 1 < R0 (F.map e) (V.map e)) ∧
    ((∃ F V : Matrix ι ι (MvPolynomial (Fin k) ℚ),
      IsAdmissible Ω A F V ∧ R0 (F.map e) (V.map e) ≤ 1) → RJ ≤ 1) := by
  intro e ratio RJ
  have h1 : ∀ i ∈ S, 1 < ratio i ↔ (evaluateFactor (p i) a).coeff 0 < 0 :=
    fun i hi => one_lt_ratio_iff p a i (hparts i hi)
  have heig : 1 < RJ
      → ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ ((J.map e).map (algebraMap ℝ ℂ)) := by
    intro hRJ
    obtain ⟨i, hiS, hratio⟩ := (Finset.lt_sup'_iff hS).mp hRJ
    have hneg := (h1 i hiS).mp hratio
    obtain ⟨hdesc, -⟩ := (hselected i).mp hiS
    obtain ⟨hdeg, -, hnneg⟩ := hdesc.1 a ha
    have hlead := hnormalized i a ha
    obtain ⟨r, hr0, hroot⟩ := exists_pos_root_of_neg_const hdeg hlead hnneg hneg
    have hcharpoly : (J.map e).charpoly = ∏ i, evaluateFactor (p i) a := by
      have h := congrArg (Polynomial.map e) hfactor
      rw [← Matrix.charpoly_map, ← Polynomial.coe_mapRingHom, map_prod] at h
      exact h
    have hchar : ((J.map e).charpoly).eval r = 0 := by
      rw [hcharpoly, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hroot
    exact ⟨r, hr0, mem_spectrum_of_isRoot _ hchar⟩
  have h2 : 1 < RJ →
      (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ ((J.map e).map (algebraMap ℝ ℂ))) ∧
      ∃ ε > 0, ∀ δ > 0, ∃ x₀ : ι ⊕ κ → ℝ, ‖x₀ - xstar‖ < δ ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → ι ⊕ κ → ℝ,
          x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t)) t) ∧
          ε ≤ ‖x T - xstar‖ := by
    intro hRJ
    obtain ⟨r, hr0, hrmem⟩ := heig hRJ
    refine ⟨⟨r, hr0, hrmem⟩, ?_⟩
    have hre : (0 : ℝ) < ((r : ℂ)).re := by
      rw [Complex.ofReal_re]
      exact hr0
    exact MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt
      hf hfC1 hfJ ⟨(r : ℂ), hrmem, hre⟩
  have h3 : 1 < RJ → ∀ F V : Matrix ι ι (MvPolynomial (Fin k) ℚ),
      IsAdmissible Ω A F V → 1 < R0 (F.map e) (V.map e) := by
    intro hRJ F V hFV
    obtain ⟨r, hr0, hrmem⟩ := heig hRJ
    have he : e = MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a := rfl
    rw [he, hblock, mem_spectrum_fromBlocks_zero₁₂] at hrmem
    rcases hrmem with hA | hD'
    · obtain ⟨hFsub, hFnn, hVmm⟩ := hFV
      have hsub : F.map e - V.map e = A.map e := by
        rw [← Matrix.map_sub _ (map_sub _), hFsub]
      rw [← hsub] at hA
      have hF : ∀ i j, 0 ≤ (F.map e) i j :=
        fun i j => map_entry_nonneg F a (hΩ a ha) hFnn i j
      have hV : (V.map e).IsNonsingularMMatrix := hVmm a ha
      have hre : (0 : ℝ) < ((r : ℂ)).re := by
        rw [Complex.ofReal_re]
        exact hr0
      exact (exists_re_pos_iff_one_lt_R0 hF hV).mp ⟨(r : ℂ), hA, hre⟩
    · have hneg := hD _ hD'
      rw [Complex.ofReal_re] at hneg
      linarith
  have h4 : (∃ F V : Matrix ι ι (MvPolynomial (Fin k) ℚ),
        IsAdmissible Ω A F V ∧ R0 (F.map e) (V.map e) ≤ 1) → RJ ≤ 1 := by
    intro hex
    obtain ⟨F, V, hFV, hR0⟩ := hex
    refine le_of_not_gt fun hRJ => absurd (h3 hRJ F V hFV) (not_lt_of_ge hR0)
  exact ⟨h1, h2, h3, h4⟩

end WantedExt.Biology.JacobianFactorizationThresholdWanted
