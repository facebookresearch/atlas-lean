/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import MathlibExt.Algebra.MvPolynomial.Multilinearize
public import MathlibExt.Probability.AdaptiveIndependentTables
import Mathlib.Tactic

/-!
# Deterministic evaluation queries for polynomial identity testing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.8, p. 43, and §7.5.2, Lemma 7.47, p. 249. Problem 2.8 asks for the lower bound at
degree and variable count n. Lemma 7.47 gives multilinear extension for Boolean outputs over finite
fields. The adaptive transcript argument follows the proof of Theorem 7.1 in D. Lewin and S. Vadhan,
*Checking polynomial identities over any field: towards a derandomization?*, STOC 1998, §7, which
Vadhan's chapter notes (§2.6, p. 46) cite for Problem 2.8. The $2^n$-point test on the field-valued
extension family is proved here; this is not an ordinary complexity-class separation.
-/

@[expose] public section
namespace Complexity.PolynomialQueryRank
open Finset MvPolynomial Module
open MathlibExt.Probability.AdaptiveIndependentTables (Tree run)
variable {F X W : Type*}

/-- **Adaptive evaluation test.** A leaf gives a Boolean verdict, with true denoting a zero
oracle. An internal node requests the value at one point and branches on that field value.
No restriction is made on the computation between requests.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.8, p. 43, asks for a deterministic polynomial oracle query lower bound. The
branching tree here is the shared adaptive tree with Boolean verdicts. -/
abbrev Test (X F : Type*) := Tree X F Bool

/-- **Verdict on an oracle.** At each queried point follow the branch labeled by its actual
value. Repeated requests return the same value of the supplied function.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.8, p. 43, poses the oracle question; the verdict is the run's leaf label. -/
abbrev verdict (f : X → F) (t : Test X F) : Bool := (run t f).2

/-- **Queries on the all-zero branch.** Record each requested point while answering zero,
including repeats and in the order seen. The leaf itself costs no query.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.8, p. 43, asks for a lower bound. This transcript used to prove it is defined
here. -/
abbrev zeroPath [Zero F] (t : Test X F) : List X := (run t (fun _ => 0)).1.map Prod.fst

private theorem same [Zero F] (f : X → F) (t : Test X F) (h : ∀ x ∈ zeroPath t, f x = 0) :
    verdict f t = verdict (fun _ ↦ 0) t := by
  induction t with
  | leaf b => rfl
  | ask x next ih =>
    simp only [zeroPath, run, List.map_cons] at h
    have hx := h x (List.mem_cons_self ..)
    simp only [verdict, run, hx]
    exact ih 0 (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))

/-- **Rank bound on the adaptive zero branch.** Let a parameter space
over a field supply oracle values by a linear map into functions on an arbitrary point set.
If a deterministic tree accepts exactly the zero parameter, the space is finite-dimensional,
and its zero branch queries at least
as many *distinct* points as the dimension. No linearity of the test or its queries is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.8, p. 43, asks for an exponential polynomial-query bound. The proof is the
linear-algebra argument in the proof of Theorem 7.1 of D. Lewin and S. Vadhan, *Checking polynomial
identities over any field: towards a derandomization?*, STOC 1998, §7, which Vadhan's chapter notes
(§2.6, p. 46) cite for Problem 2.8, here for a linear map from an arbitrary parameter space. -/
theorem transcript_rank [Field F] [AddCommGroup W] [Module F W]
    [DecidableEq X] (E : W →ₗ[F] (X → F)) (t : Test X F)
    (correct : ∀ a, verdict (E a) t = true ↔ a = 0) :
    Module.Finite F W ∧ finrank F W ≤ (zeroPath t).toFinset.card := by
  classical
  let T := (zeroPath t).toFinset
  let L : W →ₗ[F] (T → F) := LinearMap.pi fun x ↦ (LinearMap.proj (R := F) x.val).comp E
  have hz : verdict (fun _ : X ↦ (0 : F)) t = true := by
    change verdict (0 : X → F) t = true
    simpa only [map_zero] using (correct 0).mpr rfl
  have inj : Function.Injective L := by
    intro a b he
    have hv (x : X) (hx : x ∈ zeroPath t) : E (a-b) x = 0 := by
      have h := congrFun he ⟨x,List.mem_toFinset.mpr hx⟩
      change E a x = E b x at h; simp [map_sub, h]
    exact sub_eq_zero.mp ((correct _).mp ((same _ _ hv).trans hz))
  exact ⟨Module.Finite.of_injective L inj, by
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj⟩

variable [Field F]

/-- **Boolean interpolation factor.** Over any field, multiply one affine factor per
coordinate: a variable for a true bit and one minus the variable for a false bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.47, p. 249, uses these factors over a finite field; the polynomial over an
arbitrary field is defined here. -/
noncomputable def basisPoly {n : ℕ} (a : Fin n → Bool) : MvPolynomial (Fin n) F :=
  ∏ i, if a i then MvPolynomial.X i else 1 + C (-1 : F) * MvPolynomial.X i

private lemma eval_basis {n : ℕ} (a b : Fin n → Bool) :
    eval (fun i ↦ MvPolynomial.bit F (b i)) (basisPoly (F := F) a) = if a = b then 1 else 0 := by
  classical
  simp only [basisPoly,map_prod]
  by_cases h : a = b
  · subst b; rw [ite_eq_left rfl]; apply prod_eq_one; intro i _
    cases ha : a i <;> simp [ha,MvPolynomial.bit,eval_X]
  · rw [ite_eq_right h]; obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases ha : a i <;> cases hb : b i <;> simp_all [MvPolynomial.bit,eval_X]

/-- **Polynomial extension of a field-valued Boolean-cube table.** At each Boolean point $a$
form the product of $X_i$ for its one bits and $1-X_i$ for its zero bits. Sum these products
with weights given by the table. Coefficients lie in any field, including characteristic two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.47, p. 249, gives multilinear extension of Boolean outputs over a finite field;
the field-valued table on an arbitrary field is used here. -/
noncomputable def polynomial {n : ℕ} (a : (Fin n → Bool) → F) : MvPolynomial (Fin n) F :=
  ∑ b, C (a b) * basisPoly b

/-- **Degree and interpolation certificate.** For a field-valued table on $n$ Boolean bits,
the extension has total degree at most $n$. Evaluating at any embedded Boolean word gives
that word's table entry.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.47, p. 249, states the Boolean-output finite-field extension. Its formula
$\sum_\alpha f(\alpha)\delta_\alpha$ and the proof of Lemma 7.47 are used here for field-valued
tables over any field. -/
theorem polynomial_spec {n : ℕ} (a : (Fin n → Bool) → F) : (polynomial a).totalDegree ≤ n ∧
    ∀ b, eval (fun i ↦ MvPolynomial.bit F (b i)) (polynomial a) = a b := by
  classical
  refine ⟨totalDegree_finsetSum_le (fun b _ ↦ ?_), ?_⟩
  · apply (totalDegree_mul ..).trans; rw [totalDegree_C,zero_add]
    apply (totalDegree_finsetProd ..).trans
    have hb (i : Fin n) :
        (if b i then MvPolynomial.X i else 1 + C (-1 : F) * MvPolynomial.X i).totalDegree ≤ 1 := by
      cases h : b i
      · apply (totalDegree_add ..).trans; simp only [totalDegree_one,max_le_iff]
        exact ⟨by decide, (totalDegree_mul ..).trans (by simp)⟩
      · simp
    simpa using sum_le_sum (s := (univ : Finset (Fin n))) fun i _ ↦ hb i
  · intro b; simp [polynomial, map_sum, map_mul, eval_C, eval_basis, mul_ite]

private noncomputable def linearEval (F : Type*) [Field F] (n : ℕ) :
    ((Fin n → Bool) → F) →ₗ[F] ((Fin n → F) → F) where
  toFun a x := eval x (polynomial a)
  map_add' a b := by
    funext x; simp [polynomial,map_sum,map_mul,eval_C,add_mul,sum_add_distrib]
  map_smul' k a := by
    funext x; simp [polynomial,map_sum,map_mul,eval_C,← mul_sum,mul_assoc]

/-- **Exponential query lower bound for deterministic identity testing.** In $n$ variables
over any field, let a deterministic tree accept exactly the identically zero functions among
polynomials of total degree at most $n$. Even on the zero input, the tree must evaluate at
least $2^n$ distinct field points, though it may choose them using earlier answers. Identity
means equality as functions, so the result also applies over finite fields of small size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.8, p. 43, asks for the $2^n$ oracle lower bound when the degree bound and number of
variables equal $n$. The proof is the adaptive argument in the proof of Theorem 7.1 of D. Lewin and
S. Vadhan, *Checking polynomial identities over any field: towards a derandomization?*, STOC 1998,
§7, applied to the extensions of Lemma 7.47 (§7.5.2, p. 249); this is not a complexity-class
separation. -/
theorem oracle_lower (n : ℕ) [DecidableEq F] (t : Test (Fin n → F) F)
    (correct : ∀ p : MvPolynomial (Fin n) F, p.totalDegree ≤ n →
      (verdict (fun x ↦ eval x p) t = true ↔ ∀ x, eval x p = 0)) :
    2^n ≤ (zeroPath t).toFinset.card := by
  have H (a : (Fin n → Bool) → F) : verdict (linearEval F n a) t = true ↔ a = 0 := by
    rw [show linearEval F n a = (fun x ↦ eval x (polynomial a)) from rfl,
      correct _ (polynomial_spec a).1]
    constructor
    · intro hz; funext b; rw [← (polynomial_spec a).2 b]; exact hz _
    · rintro rfl; simp [polynomial]
  simpa [Module.finrank_pi] using (transcript_rank (linearEval F n) t H).2


/-- **Test a supplied list of points.** Over a field with decidable equality, reject at the
first nonzero answer. If the list is exhausted, return true.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.8, p. 43, asks about a lower bound on oracle queries; this comparison test for a
prescribed set of evaluation points is defined here. -/
def scan [DecidableEq F] : List X → Test X F
  | [] => .leaf true
  | x :: xs => .ask x (fun y ↦ if y = 0 then scan xs else .leaf false)

private lemma scan_spec [DecidableEq F] (pts : List X) (f : X → F) :
    zeroPath (scan (F := F) pts) = pts ∧ (verdict f (scan pts) = true ↔ ∀ x ∈ pts, f x = 0) := by
  induction pts with
  | nil => simp [scan, zeroPath, verdict, run]
  | cons x xs ih =>
    simp only [zeroPath, verdict] at ih ⊢
    by_cases h : f x = 0 <;> simp [scan, run, h, ih]

/-- **A $2^n$-point zero test for the extension family.** For any field and any length $n$,
a deterministic tree recognizes the zero table among all field-valued Boolean-cube extensions,
and its zero-input transcript has length exactly $2^n$. This concerns only these extensions,
not arbitrary polynomials of total degree at most $n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.8, p. 43, asks for a lower bound; §7.5.2, Lemma 7.47, p. 249, states
Boolean-table extension over finite fields. This test on the field-valued extension family is
proved here. -/
theorem cube_tight (F : Type*) [Field F] (n : ℕ) :
    ∃ t : Test (Fin n → F) F, (zeroPath t).length = 2^n ∧
      ∀ a : (Fin n → Bool) → F, verdict (fun x ↦ eval x (polynomial a)) t = true ↔ a = 0 := by
  classical
  let pts := (univ : Finset (Fin n → Bool)).toList.map (fun b i ↦ MvPolynomial.bit F (b i))
  refine ⟨scan pts, ?_, ?_⟩
  · simp [pts,(scan_spec pts (0 : (Fin n → F) → F)).1]
  · intro a; rw [(scan_spec ..).2]
    constructor
    · intro h; funext b; rw [← (polynomial_spec a).2 b]
      exact h _ (List.mem_map.mpr ⟨b,by simp,rfl⟩)
    · rintro rfl; simp [polynomial]

end Complexity.PolynomialQueryRank
