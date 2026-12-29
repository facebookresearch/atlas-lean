/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FraserKakeya
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Logic.Equiv.Sum

/-!
# Dvir's polynomial-method bound for finite-field Kakeya sets

Every Kakeya set `K` in `F_q ^ d` has at least `C_d * q ^ d` points for a constant
`C_d > 0` depending only on `d`. The Alon–Tao argument written out in Dvir's paper
(arXiv:0803.2336v3, Section 1.1) gives the explicit bound `Nat.choose (q + d - 2) d`.

## Main results

* `MathlibExt.Analysis.DvirKakeyaWanted.Analysis.DvirKakeya.dvir_kakeya_bound`:
  Dvir's polynomial-method bound for finite-field Kakeya sets.

Source: Z. Dvir, 'On the size of Kakeya sets in finite fields', J. Amer. Math. Soc. 22(4)
(2009), 1093–1097, https://doi.org/10.1090/s0894-0347-08-00607-3; theorem and section numbers
are those of the author's version arXiv:0803.2336v3 (2008), Theorem 1 and Theorem 3,
https://arxiv.org/abs/0803.2336v3.
-/

@[expose] public section

namespace MathlibExt.Analysis.DvirKakeyaWanted
namespace Analysis.DvirKakeya

open MathlibExt.Combinatorics.FraserKakeyaWanted.Combinatorics.FraserKakeyaProblem
open scoped BigOperators Nat

/-- Exponent vectors of `d`-variate monomials of degree at most `m`. -/
private def Exp (d m : ℕ) : Type :=
  { x : Fin d → ℕ // ∑ i, x i ≤ m }

private instance Exp.decPred (d m : ℕ) :
    DecidablePred (fun x : Fin d → ℕ => ∑ i, x i ≤ m) :=
  fun x => Nat.decLe (∑ i, x i) m

private instance Exp.finite (d m : ℕ) : Finite (Exp d m) := by
  refine Finite.of_injective (fun x : Exp d m => fun i => (⟨x.val i, ?_⟩ : Fin (m + 1))) ?_
  · have h := x.property
    have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (x.val j)) (Finset.mem_univ i)
    omega
  · intro a b hab
    exact Subtype.ext (funext fun i => by simpa using congrFun hab i)

private noncomputable instance Exp.fintype (d m : ℕ) : Fintype (Exp d m) := Fintype.ofFinite _

private noncomputable instance Exp.decEq (d m : ℕ) : DecidableEq (Exp d m) :=
  fun x y => Classical.propDecidable (x = y)

/-- There are `Nat.choose (m + d) d` exponent vectors of degree at most `m`: stars and
bars, by induction on `d` with the hockey-stick identity for the step. -/
private theorem card_exp (d : ℕ) : ∀ m : ℕ, Fintype.card (Exp d m) = Nat.choose (m + d) d := by
  induction d with
  | zero =>
    intro m
    let e : Exp 0 m ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨fun i => Fin.elim0 i, by simp⟩
        left_inv := fun x => Subtype.ext (funext fun i => Fin.elim0 i)
        right_inv := fun u => Subsingleton.elim _ _ }
    rw [Fintype.card_congr e, Fintype.card_unit, Nat.add_zero, Nat.choose_zero_right]
  | succ d ih =>
    intro m
    let head : Exp (d + 1) m → Fin (m + 1) := fun x => ⟨x.val 0, by
      have h := x.property
      have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (x.val j)) (Finset.mem_univ 0)
      omega⟩
    let fib : ∀ j : Fin (m + 1), { x : Exp (d + 1) m // head x = j } ≃ Exp d (m - j.val) :=
      fun j =>
      { toFun := fun a => ⟨Fin.tail a.val.val, by
            have hj : a.val.val 0 = j.val := congrArg Fin.val a.property
            have h := a.val.property
            simp only [Fin.sum_univ_succ] at h
            show ∑ i : Fin d, a.val.val i.succ ≤ m - j.val
            omega⟩
        invFun := fun y => ⟨⟨Fin.cons j.val y.val, by
              have h := y.property
              simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h ⊢
              omega⟩, by
            refine Fin.ext ?_
            show (Fin.cons (α := fun _ => ℕ) j.val y.val) 0 = j.val
            exact Fin.cons_zero _ _⟩
        left_inv := fun a => by
          have hj : a.val.val 0 = j.val := congrArg Fin.val a.property
          refine Subtype.ext (Subtype.ext ?_)
          show Fin.cons j.val (Fin.tail a.val.val) = a.val.val
          rw [← hj]
          exact Fin.cons_self_tail _
        right_inv := fun y => by
          refine Subtype.ext ?_
          show Fin.tail (Fin.cons (α := fun _ => ℕ) j.val y.val) = y.val
          exact Fin.tail_cons _ _ }
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv head).symm, Fintype.card_sigma]
    trans ∑ j : Fin (m + 1), Nat.choose ((m - j.val) + d) d
    · apply Finset.sum_congr rfl
      intro j _
      exact (Fintype.card_congr (fib j)).trans (ih _)
    · have hsum := Fin.sum_univ_eq_sum_range (fun j => Nat.choose (m - j + d) d) (m + 1)
      rw [hsum]
      trans ∑ j ∈ Finset.range (m + 1), Nat.choose (j + d) d
      · have h2 := Finset.sum_range_reflect (fun j => Nat.choose (j + d) d) (m + 1)
        rw [← h2]
        apply Finset.sum_congr rfl
        intro j _
        show Nat.choose (m - j + d) d = Nat.choose (m + 1 - 1 - j + d) d
        congr 1
      · rw [Nat.sum_range_add_choose, show m + d + 1 = m + (d + 1) from by omega]

/-- An exponent vector as a finitely supported function. -/
private noncomputable def expFinsupp (d m : ℕ) (e : Exp d m) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm e.val

@[simp] private theorem expFinsupp_apply (d m : ℕ) (e : Exp d m) (i : Fin d) :
    expFinsupp d m e i = e.val i :=
  rfl

private theorem expFinsupp_injective (d m : ℕ) : Function.Injective (expFinsupp d m) := by
  intro e₁ e₂ h
  apply Subtype.ext
  funext i
  have h2 := congrFun (congrArg DFunLike.coe h) i
  simpa using h2

/-- The polynomial with the given coefficients on low-degree monomials. -/
private noncomputable def mkPoly (d m : ℕ) (F : Type) [CommSemiring F] (c : Exp d m →₀ F) :
    MvPolynomial (Fin d) F :=
  ∑ e, MvPolynomial.monomial (expFinsupp d m e) (c e)

private theorem coeff_mkPoly (d m : ℕ) (F : Type) [CommSemiring F] (c : Exp d m →₀ F)
    (e : Exp d m) : (mkPoly d m F c).coeff (expFinsupp d m e) = c e := by
  rw [mkPoly, MvPolynomial.coeff_sum]
  trans (MvPolynomial.monomial (expFinsupp d m e) (c e)).coeff (expFinsupp d m e)
  · refine Finset.sum_eq_single e ?_ ?_
    · intro e' _ he'
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h
      · exact absurd (expFinsupp_injective d m h) he'
      · rfl
    · intro h
      exact (h (Finset.mem_univ e)).elim
  · rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · rfl
    · exact absurd rfl h

private theorem totalDegree_mkPoly_le (d m : ℕ) (F : Type) [CommSemiring F] (c : Exp d m →₀ F) :
    (mkPoly d m F c).totalDegree ≤ m := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro s hs
  have hs' : s ∈ (∑ e, MvPolynomial.monomial (expFinsupp d m e) (c e)).support := hs
  have hsub := MvPolynomial.support_sum hs'
  rw [Finset.mem_biUnion] at hsub
  obtain ⟨e, _, he⟩ := hsub
  have heq : s = expFinsupp d m e :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
  rw [heq, Finsupp.sum_of_support_subset (expFinsupp d m e) (Finset.subset_univ _)
    (fun (_ : Fin d) (k : ℕ) => k) (fun i _ => rfl)]
  simpa using e.property

/-- Evaluation of low-degree monomials at the points of `K`, as a linear map. -/
private noncomputable def evalLin (d m : ℕ) (F : Type) [CommSemiring F]
    (K : Finset (Space F d)) : (Exp d m →₀ F) →ₗ[F] (↥K → F) :=
  Finsupp.linearCombination F (fun e (x : ↥K) => ∏ i, (x.val i) ^ (e.val i))

private theorem evalLin_apply (d m : ℕ) (F : Type) [CommSemiring F]
    (K : Finset (Space F d)) (c : Exp d m →₀ F) (x : ↥K) :
    evalLin d m F K c x = ∑ e, c e * ∏ i, (x.val i) ^ (e.val i) := by
  have h0 : ∀ e : Exp d m, (0 : F) • (fun x : ↥K => ∏ i, (x.val i) ^ (e.val i)) = 0 := by
    intro e
    simp
  rw [evalLin, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ h0, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [Pi.smul_apply, smul_eq_mul]

private theorem eval_mkPoly (d m : ℕ) (F : Type) [CommSemiring F]
    (c : Exp d m →₀ F) (x : Space F d) :
    MvPolynomial.eval x (mkPoly d m F c) = ∑ e, c e * ∏ i, (x i) ^ (e.val i) := by
  rw [mkPoly, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_of_support_subset (expFinsupp d m e) (Finset.subset_univ _)
    (fun n k => x n ^ k) (fun i _ => by simp)]
  apply Finset.prod_congr rfl
  intro i _
  rw [expFinsupp_apply]

/-- If `K` is smaller than the number of low-degree monomials, a nonzero polynomial of
degree at most `m` vanishes on `K`: the evaluation map has a nontrivial kernel. -/
private theorem exists_poly_vanishing (d m : ℕ) (F : Type) [Field F]
    (K : Finset (Space F d)) (h : K.card < Nat.choose (m + d) d) :
    ∃ P : MvPolynomial (Fin d) F, P ≠ 0 ∧ P.totalDegree ≤ m ∧
      ∀ x ∈ (K : Set (Space F d)), MvPolynomial.eval x P = 0 := by
  have hdim : Module.finrank F (↥K → F) < Module.finrank F (Exp d m →₀ F) := by
    rw [Module.finrank_pi, Module.finrank_finsupp_self, card_exp, Fintype.card_coe]
    exact h
  obtain ⟨c, hc_mem, hc_ne⟩ :=
    (LinearMap.ker (evalLin d m F K)).ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  refine ⟨mkPoly d m F c, ?_, totalDegree_mkPoly_le d m F c, ?_⟩
  · have hex : ∃ e₀, c e₀ ≠ 0 := by
      by_contra hall
      exact hc_ne (Finsupp.ext fun e => not_not.mp fun h => hall ⟨e, h⟩)
    obtain ⟨e₀, he₀⟩ := hex
    intro hP
    have h0 := coeff_mkPoly d m F c e₀
    rw [hP] at h0
    exact he₀ (by simpa using h0.symm)
  · intro x hx
    rw [Finset.mem_coe] at hx
    have hker : evalLin d m F K c = 0 := LinearMap.mem_ker.mp hc_mem
    have happ := congrFun hker (⟨x, hx⟩ : ↥K)
    rw [evalLin_apply] at happ
    have heq := eval_mkPoly d m F c x
    rw [heq]
    exact happ

/-- Restriction of a multivariate polynomial to the line through `a` in direction `v`,
as a univariate polynomial. -/
private noncomputable def linePoly (d : ℕ) (F : Type) [CommSemiring F] (a v : Space F d) :
    MvPolynomial (Fin d) F →+* Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i))

private theorem eval_linePoly (d : ℕ) (F : Type) [CommSemiring F] (a v : Space F d)
    (P : MvPolynomial (Fin d) F) (t : F) :
    Polynomial.eval t (linePoly d F a v P)
      = MvPolynomial.eval (fun i => a i + t * v i) P := by
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id F := by
    ext r
    simp
  rw [linePoly, ← Polynomial.coe_evalRingHom, MvPolynomial.map_eval₂Hom, hC]
  have hg : (fun i =>
      (Polynomial.evalRingHom t) (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)))
      = (fun i => a i + t * v i) := by
    funext i
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]
  rw [hg]
  rfl

private theorem natDegree_line_le (F : Type) [Semiring F] (a b : F) :
    (Polynomial.C a + Polynomial.X * Polynomial.C b).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans ?_
  rw [Polynomial.natDegree_C]
  refine max_le_iff.mpr ⟨Nat.zero_le _, ?_⟩
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, Nat.add_zero]
  exact Polynomial.natDegree_X_le

private theorem natDegree_linePoly_le (d : ℕ) (F : Type) [CommSemiring F] (a v : Space F d)
    (P : MvPolynomial (Fin d) F) : (linePoly d F a v P).natDegree ≤ P.totalDegree := by
  rw [linePoly]
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun e he => ?_)
  rw [MvPolynomial.eval₂Hom_monomial]
  have hC : (Polynomial.C (P.coeff e) * e.prod
      (fun i k => (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ k)).natDegree
      ≤ (e.prod
        (fun i k => (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ k)).natDegree := by
    have hmul := Polynomial.natDegree_mul_le
      (p := Polynomial.C (P.coeff e))
      (q := e.prod fun i k => (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ k)
    rwa [Polynomial.natDegree_C, Nat.zero_add] at hmul
  refine hC.trans ?_
  rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _)
    (fun i k => (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ k)
    (fun i _ => by simp)]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hsum : e.sum (fun (_ : Fin d) (k : ℕ) => k)
      = ∑ i ∈ (Finset.univ : Finset (Fin d)), e i :=
    Finsupp.sum_of_support_subset e (Finset.subset_univ _)
      (fun (_ : Fin d) (k : ℕ) => k) (fun i _ => rfl)
  trans ∑ i ∈ (Finset.univ : Finset (Fin d)), e i
  · apply Finset.sum_le_sum
    intro i _
    calc ((Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ (e i)).natDegree
        ≤ (e i) * (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ (e i) * 1 :=
          mul_le_mul_of_nonneg_left (natDegree_line_le F (a i) (v i)) (Nat.zero_le _)
      _ = e i := Nat.mul_one _
  · rw [← hsum]
    exact MvPolynomial.le_totalDegree he

/-- The restriction of `P` to a line in `K` is the zero polynomial when `P` has more
roots than its degree allows. -/
private theorem linePoly_eq_zero (d : ℕ) (F : Type) [Field F] [Fintype F]
    (K : Finset (Space F d)) (P : MvPolynomial (Fin d) F)
    (hP : ∀ x ∈ (K : Set (Space F d)), MvPolynomial.eval x P = 0)
    (a v : Space F d) (hline : affineLine a v ⊆ (K : Set (Space F d)))
    (hlt : P.totalDegree < Fintype.card F) : linePoly d F a v P = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id ?_ ?_
  · intro t
    rw [eval_linePoly]
    apply hP
    apply hline
    exact ⟨t, by funext i; simp⟩
  · exact (natDegree_linePoly_le d F a v P).trans_lt hlt

/-- The top coefficient of a product is the product of the top coefficients, when the
claimed degrees bound the true degrees. -/
private theorem coeff_prod_of_natDegree_le (F : Type) [CommSemiring F] {ι : Type}
    (s : Finset ι) (f : ι → Polynomial F) (n : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro h
    rw [Finset.prod_empty, Finset.sum_empty, Finset.prod_empty, AddMonoidAlgebra.coeff_one_zero]
  · intro a s ha ih h
    have ha' : ∀ i ∈ s, (f i).natDegree ≤ n i :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hdg : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i :=
      (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum ha')
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self a s)) hdg,
      ih ha']

/-- The top coefficient of a powered linear factor is the power of the slope. -/
private theorem coeff_linePow (F : Type) [Semiring F] (a b : F) (n : ℕ) :
    ((Polynomial.C a + Polynomial.X * Polynomial.C b) ^ n).coeff n = b ^ n := by
  have h : ((Polynomial.C a + Polynomial.X * Polynomial.C b) ^ n).coeff (n * 1)
      = (Polynomial.C a + Polynomial.X * Polynomial.C b).coeff 1 ^ n :=
    Polynomial.coeff_pow_of_natDegree_le (natDegree_line_le F a b)
  rw [Nat.mul_one] at h
  rw [h]
  congr 1
  show (Polynomial.C a + Polynomial.X * Polynomial.C b).coeff (0 + 1) = b
  rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_zero, zero_add]

/-- The top coefficient of the restricted monomial is the monomial in the direction. -/
private theorem coeff_prod_linePow (d : ℕ) (F : Type) [CommSemiring F] (a v : Space F d)
    (e : Fin d →₀ ℕ) :
    (∏ i, ((Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ (e i))).coeff (∑ i, e i)
      = ∏ i, (v i) ^ (e i) := by
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      (((Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ (e i)).natDegree ≤ e i) := by
    intro i _
    refine Polynomial.natDegree_pow_le.trans ?_
    calc (e i) * (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)).natDegree ≤ (e i) * 1 :=
          mul_le_mul_of_nonneg_left (natDegree_line_le F (a i) (v i)) (Nat.zero_le _)
      _ = e i := Nat.mul_one _
  rw [coeff_prod_of_natDegree_le _ _ _ _ hle]
  apply Finset.prod_congr rfl
  intro i _
  exact coeff_linePow F (a i) (v i) (e i)

/-- The degree of a restricted monomial is at most the monomial degree. -/
private theorem natDegree_prod_linePow_le (d : ℕ) (F : Type) [CommSemiring F] (a v : Space F d)
    (e : Fin d →₀ ℕ) :
    (∏ i, ((Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ (e i))).natDegree
      ≤ ∑ i, e i := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  refine Polynomial.natDegree_pow_le.trans ?_
  calc (e i) * (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)).natDegree ≤ (e i) * 1 :=
        mul_le_mul_of_nonneg_left (natDegree_line_le F (a i) (v i)) (Nat.zero_le _)
    _ = e i := Nat.mul_one _

/-- The top coefficient of the line restriction is the top homogeneous component
evaluated in the line direction. -/
private theorem coeff_top_linePoly (d : ℕ) (F : Type) [CommSemiring F] (a v : Space F d)
    (P : MvPolynomial (Fin d) F) (k : ℕ) (hk : P.totalDegree ≤ k) :
    (linePoly d F a v P).coeff k
      = MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P) := by
  rw [linePoly]
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum, ← Polynomial.lcoeff_apply k _, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum P, map_sum, map_sum]
  simp only [Polynomial.lcoeff_apply]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hdeg : e.degree = k
  · have hprod : e.prod
        (fun i k' => (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ k')
        = ∏ i, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ (e i) :=
      Finsupp.prod_of_support_subset e (Finset.subset_univ _)
        (fun i k' => (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ k')
        (fun i _ => by simp)
    have hk' : k = ∑ i, e i := hdeg.symm.trans (Finsupp.degree_eq_sum e)
    have hself : MvPolynomial.homogeneousComponent k (MvPolynomial.monomial e (P.coeff e))
        = MvPolynomial.monomial e (P.coeff e) :=
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_monomial _ hdeg)
    have hprod2 : e.prod (fun n k' => v n ^ k') = ∏ i, (v i) ^ (e i) :=
      Finsupp.prod_of_support_subset e (Finset.subset_univ _) (fun n k' => v n ^ k')
        (fun i _ => by simp)
    rw [MvPolynomial.eval₂Hom_monomial, Polynomial.coeff_C_mul, hprod]
    conv_lhs => rw [hk']
    rw [coeff_prod_linePow, hself, MvPolynomial.eval_monomial, hprod2]
  · have hdeg_lt : e.degree < k := by
      have hle : e.sum (fun (_ : Fin d) (k' : ℕ) => k') ≤ P.totalDegree :=
        MvPolynomial.le_totalDegree he
      have hdeg_eq : e.degree = e.sum (fun (_ : Fin d) (k' : ℕ) => k') := rfl
      omega
    have hprod : e.prod
        (fun i k' => (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ k')
        = ∏ i, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ (e i) :=
      Finsupp.prod_of_support_subset e (Finset.subset_univ _)
        (fun i k' => (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ k')
        (fun i _ => by simp)
    have hlt : (Polynomial.C (P.coeff e) * e.prod
        (fun i k' => (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ k')).natDegree
        < k := by
      refine (Polynomial.natDegree_mul_le.trans ?_).trans_lt hdeg_lt
      rw [Polynomial.natDegree_C, Nat.zero_add, hprod]
      calc (∏ i, ((Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ (e i))).natDegree
          ≤ ∑ i, e i := natDegree_prod_linePow_le d F a v e
        _ = e.degree := (Finsupp.degree_eq_sum e).symm
    have hzero : (Polynomial.C (P.coeff e) * e.prod
        (fun i k' => (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ k')).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    have hzero_hc : MvPolynomial.homogeneousComponent k (MvPolynomial.monomial e (P.coeff e))
        = 0 := by
      apply MvPolynomial.homogeneousComponent_eq_zero'
      intro d hd
      have hd_eq : d = e :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      rw [hd_eq]
      exact hdeg
    rw [MvPolynomial.eval₂Hom_monomial, hzero, hzero_hc, map_zero]

/-- Dvir's bound: a Kakeya set has at least `Nat.choose (q + d - 2) d` points. -/
private theorem kakeya_card_ge_choose (d : ℕ) (F : Type) [Field F] [Fintype F]
    (K : Finset (Space F d)) (hK : IsKakeya (K : Set (Space F d))) :
    Nat.choose (Fintype.card F + d - 2) d ≤ K.card := by
  have hcard2 : 2 ≤ Fintype.card F := by
    have hnt : Nontrivial F := inferInstance
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card_iff_nontrivial.mpr hnt
    omega
  by_contra hcon
  have hlt : K.card < Nat.choose (Fintype.card F + d - 2) d := lt_of_not_ge hcon
  have hexp : Fintype.card F - 2 + d = Fintype.card F + d - 2 := by omega
  have hlt' : K.card < Nat.choose ((Fintype.card F - 2) + d) d := by
    rw [hexp]
    exact hlt
  obtain ⟨P, hPne, hPdeg, hPvan⟩ :=
    exists_poly_vanishing d (Fintype.card F - 2) F K hlt'
  have hHne : MvPolynomial.homogeneousComponent P.totalDegree P ≠ 0 := by
    have hsup : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hPne
    obtain ⟨e, he_mem, he_eq⟩ :=
      Finset.exists_mem_eq_sup P.support hsup (fun s => s.sum fun _ e => e)
    have hsum_eq : e.sum (fun (_ : Fin d) (k' : ℕ) => k') = P.totalDegree := by
      show e.sum (fun (_ : Fin d) (k' : ℕ) => k')
        = P.support.sup fun s => s.sum fun _ e => e
      exact he_eq.symm
    have hdeg : e.degree = P.totalDegree := by
      have hdeg_eq : e.degree = e.sum (fun (_ : Fin d) (k' : ℕ) => k') := rfl
      rw [hdeg_eq, hsum_eq]
    have hcoeff : (MvPolynomial.homogeneousComponent P.totalDegree P).coeff e = P.coeff e := by
      rw [MvPolynomial.coeff_homogeneousComponent]
      simp [hdeg]
    rw [MvPolynomial.ne_zero_iff]
    exact ⟨e, by rw [hcoeff]; exact MvPolynomial.mem_support_iff.mp he_mem⟩
  have hHvan : ∀ v : Space F d,
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent P.totalDegree P) = 0 := by
    intro v
    obtain ⟨a, ha⟩ := hK v
    have hlt_deg : P.totalDegree < Fintype.card F := by omega
    have hQ0 : linePoly d F a v P = 0 :=
      linePoly_eq_zero d F K P hPvan a v ha hlt_deg
    have htop := coeff_top_linePoly d F a v P P.totalDegree le_rfl
    rw [hQ0, ← Polynomial.lcoeff_apply, map_zero] at htop
    exact htop.symm
  have hH0 : MvPolynomial.homogeneousComponent P.totalDegree P = 0 := by
    have hFhom : (MvPolynomial.homogeneousComponent P.totalDegree P).IsHomogeneous
        P.totalDegree :=
      MvPolynomial.homogeneousComponent_isHomogeneous _ _
    have hcard : (P.totalDegree : Cardinal) ≤ Cardinal.mk F := by
      rw [Cardinal.mk_fintype]
      exact Nat.cast_le.mpr (by omega)
    exact MvPolynomial.IsHomogeneous.eq_zero_of_forall_eval_eq_zero_of_le_card
      hFhom hHvan hcard
  exact hHne hH0

/-- Explicit constant estimate: `q ^ d ≤ (2 ^ d * d !) * Nat.choose (q + d - 2) d`
for `2 ≤ q`, via the descending factorial. -/
private theorem card_pow_le_choose (d q : ℕ) (h2 : 2 ≤ q) :
    q ^ d ≤ (2 ^ d * d !) * Nat.choose (q + d - 2) d := by
  have hq : q ≤ 2 * (q - 1) := by omega
  have hfactor : ∀ i ∈ Finset.range d, q - 1 ≤ q + d - 2 - i := by
    intro i hi
    rw [Finset.mem_range] at hi
    omega
  have hprod : (q - 1) ^ d ≤ Nat.descFactorial (q + d - 2) d := by
    rw [Nat.descFactorial_eq_prod_range]
    rw [show (q - 1) ^ d = ∏ _x ∈ Finset.range d, (q - 1) from by
      rw [Finset.prod_const, Finset.card_range]]
    exact Finset.prod_le_prod (fun i hi => hfactor i hi)
  have hdesc : d ! * Nat.choose (q + d - 2) d = Nat.descFactorial (q + d - 2) d :=
    (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  calc q ^ d ≤ (2 * (q - 1)) ^ d := pow_le_pow_left₀ (Nat.zero_le _) hq d
    _ = 2 ^ d * (q - 1) ^ d := mul_pow _ _ _
    _ ≤ 2 ^ d * (d ! * Nat.choose (q + d - 2) d) :=
        mul_le_mul_right (by rw [hdesc]; exact hprod) _
    _ = (2 ^ d * d !) * Nat.choose (q + d - 2) d := by ring

/-- **Dvir's polynomial-method bound for finite-field Kakeya sets.** Let $d \ge 0$ and let $F_q$ be
a finite field with $q$ elements. Every Kakeya set $K \subseteq F_q^d$, that is, a set containing a
full affine line $\{a + t v : t \in F_q\}$ in every direction $v$, satisfies
$|K| \ge C_d q^d$ for a constant $C_d > 0$ depending only on $d$. Moreover, the proof of Theorem 3
of arXiv:0803.2336v3, an argument of N. Alon and T. Tao written out in Section 1.1 of that version,
gives the explicit bound $|K| \ge \binom{q+d-2}{d}$.

Dvir's Theorem 3 is the special case $d \ge 1$. For $d = 0$ the bound
holds trivially: $F_q^0$ is a single point and $K$ is nonempty, so $|K| = 1$, which is
$\binom{q-2}{0}$, and $C_0 = 1$ works.

The hypothesis is stated with `IsKakeya`, which quantifies over all directions including zero;
for $d \ge 1$ this is equivalent to asking only for nonzero directions, since a set
containing a line is nonempty. For $d = 0$, zero is the only direction, and the condition
says that $K$ is nonempty.

Source: Z. Dvir, 'On the size of Kakeya sets in finite fields', J. Amer. Math. Soc. 22(4)
(2009), 1093–1097, https://doi.org/10.1090/s0894-0347-08-00607-3; theorem and section numbers
are those of the author's version arXiv:0803.2336v3 (2008), Theorem 1 and Theorem 3,
https://arxiv.org/abs/0803.2336v3. -/
public theorem dvir_kakeya_bound {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] (K : Finset (Space F d)),
      IsKakeya (K : Set (Space F d)) →
        C * (Fintype.card F : ℝ) ^ d ≤ K.card ∧
        Nat.choose (Fintype.card F + d - 2) d ≤ K.card
    := by
  have hCpos : (0 : ℝ) < ((2 ^ d * d ! : ℕ) : ℝ) := by
    have hnpos : 0 < 2 ^ d * d ! := mul_pos (pow_pos two_pos d) (Nat.factorial_pos d)
    exact_mod_cast hnpos
  refine ⟨((2 ^ d * d ! : ℕ) : ℝ)⁻¹, inv_pos.mpr hCpos, fun F _ _ K hK => ?_⟩
  refine ⟨?_, kakeya_card_ge_choose d F K hK⟩
  have hcard2 : 2 ≤ Fintype.card F := by
    have hnt : Nontrivial F := inferInstance
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card_iff_nontrivial.mpr hnt
    omega
  have hN := card_pow_le_choose d (Fintype.card F) hcard2
  have hchoose : Nat.choose (Fintype.card F + d - 2) d ≤ K.card :=
    kakeya_card_ge_choose d F K hK
  have hR : (Fintype.card F : ℝ) ^ d
      ≤ ((2 ^ d * d ! : ℕ) : ℝ) * (Nat.choose (Fintype.card F + d - 2) d : ℝ) := by
    exact_mod_cast hN
  have hne : ((2 ^ d * d ! : ℕ) : ℝ) ≠ 0 := ne_of_gt hCpos
  have hcancel : ((2 ^ d * d ! : ℕ) : ℝ)⁻¹
        * (((2 ^ d * d ! : ℕ) : ℝ) * (Nat.choose (Fintype.card F + d - 2) d : ℝ))
      = (Nat.choose (Fintype.card F + d - 2) d : ℝ) := by
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  calc ((2 ^ d * d ! : ℕ) : ℝ)⁻¹ * (Fintype.card F : ℝ) ^ d
      ≤ ((2 ^ d * d ! : ℕ) : ℝ)⁻¹
          * (((2 ^ d * d ! : ℕ) : ℝ) * (Nat.choose (Fintype.card F + d - 2) d : ℝ)) :=
        mul_le_mul_of_nonneg_left hR (le_of_lt (inv_pos.mpr hCpos))
    _ = (Nat.choose (Fintype.card F + d - 2) d : ℝ) := hcancel
    _ ≤ (K.card : ℝ) := by exact_mod_cast hchoose

end Analysis.DvirKakeya
end MathlibExt.Analysis.DvirKakeyaWanted
