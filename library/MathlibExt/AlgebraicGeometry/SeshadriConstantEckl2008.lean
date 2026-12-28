/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SeshadriConstant
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eckl's lower bound for the ten-point Seshadri constant

The supremum of the affine Seshadri constants over injective ten-point configurations in the
complex plane is at least `4/13`.

## References

* [T. Eckl, *An asymptotic version of Dumnicki's algorithm for linear systems in ℂℙ²*
  (abstract)][eckl2008asymptotic]
-/

public section

namespace MathlibExt.AlgebraicGeometry.SeshadriConstantWanted

open MathlibExt.AlgebraicGeometry.SeshadriConstant Finset Polynomial

-- In each determinant term, every row and column occurs once.
private theorem weightDet {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (q : R) (M : Matrix ι ι R) (row col : ι → ℕ)
    (h : ∀ i j, q ^ (row i - col j) ∣ M i j) :
    q ^ ((∑ i, row i) - ∑ j, col j) ∣ M.det := by
  classical
  rw [Matrix.det_apply']
  apply dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have hsum := sum_le_sum (s := univ) (f := fun j => row (σ j))
    (g := fun j => (row (σ j) - col j) + col j) (fun j _ => by omega)
  rw [sum_add_distrib, Equiv.sum_comp σ row] at hsum
  refine (pow_dvd_pow q (Nat.sub_le_of_le_add hsum)).trans ?_
  rw [← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun j _ => h (σ j) j

private def tri (a : ℕ) := ∑ i ∈ range a, (a - i)

private theorem tri_fin {a n : ℕ} (h : a ≤ n) : (∑ i : Fin n, (a - i.val)) = tri a := by
  rw [Fin.sum_univ_eq_sum_range (fun i => a - i), tri]
  apply Eq.symm (sum_subset (range_mono h) ?_)
  intro i _ hi
  simp only [mem_range, not_lt] at hi
  omega

private theorem tri_add (a b : ℕ) : tri (a + b) = tri a + tri b + a * b := by
  unfold tri
  rw [sum_range_add]
  have h := sum_congr (s₁ := range a) (s₂ := range a) rfl (f := fun i => a + b - i)
    (g := fun i => (a - i) + b) (fun i hi => by have := mem_range.mp hi; omega)
  rw [h, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  simp only [Nat.add_sub_add_left]
  omega

-- The Sylvester row and column weights differ in total by a * b.
private theorem weightResultant {R : Type*} [CommRing R] (q : R) (f g : R[X])
    (m n a b : ℕ) (ha : a ≤ m) (hb : b ≤ n)
    (hf : ∀ j, q ^ (a - j) ∣ f.coeff j) (hg : ∀ j, q ^ (b - j) ∣ g.coeff j) :
    q ^ (a * b) ∣ f.resultant g m n := by
  let row (i : Fin (m + n)) := a + b - i.val
  let col : Fin (m + n) → ℕ := Fin.addCases (fun j => a - j.val) (fun j => b - j.val)
  have hr : (∑ i, row i) = tri (a + b) := tri_fin (by omega)
  have hc : (∑ j, col j) = tri a + tri b := by
    rw [Fin.sum_univ_add]
    simp only [col, Fin.addCases_left, Fin.addCases_right]
    rw [tri_fin ha, tri_fin hb]
  have hW := weightDet q (f.sylvester g m n) row col
  rw [hr, hc, tri_add, Nat.add_sub_cancel_left] at hW
  apply hW
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, col, row, Fin.addCases_left]
    split_ifs with h
    · exact (pow_dvd_pow q (by obtain ⟨_, _⟩ := h; omega)).trans (hg (i.val - j.val))
    · exact dvd_zero _
  | right j =>
    simp only [sylvester, Matrix.of_apply, col, row, Fin.addCases_right]
    split_ifs with h
    · exact (pow_dvd_pow q (by obtain ⟨_, _⟩ := h; omega)).trans (hf (i.val - j.val))
    · exact dvd_zero _

-- The coefficient of v^j has u-degree at most the total degree minus j.
private theorem degreeResultant {K : Type*} [CommRing K] (f g : Polynomial K[X]) (m n : ℕ)
    (hf : ∀ j, f.coeff j ≠ 0 → (f.coeff j).natDegree + j ≤ m)
    (hg : ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + j ≤ n) :
    (f.resultant g m n).natDegree ≤ m * n := by
  classical
  let cap : Fin (m + n) → ℕ := Fin.addCases (fun j => n + j.val) (fun j => m + j.val)
  have hcap : ∑ j, cap j = m * n + ∑ j : Fin (m + n), j.val := by
    rw [Fin.sum_univ_add cap, Fin.sum_univ_add (fun j : Fin (m + n) => j.val)]
    simp [cap, sum_add_distrib, add_assoc, add_left_comm]
  let M := f.sylvester g m n
  have hw (i j : Fin (m + n)) (hn : M i j ≠ 0) : (M i j).natDegree + i.val ≤ cap j := by
    induction j using Fin.addCases with
    | left j =>
      simp only [M, sylvester, Matrix.of_apply, Fin.addCases_left, cap] at *
      split_ifs at hn ⊢ with h
      · have := hg _ hn
        obtain ⟨_, _⟩ := h
        omega
      · exact (hn rfl).elim
    | right j =>
      simp only [M, sylvester, Matrix.of_apply, Fin.addCases_right, cap] at *
      split_ifs at hn ⊢ with h
      · have := hf _ hn
        obtain ⟨_, _⟩ := h
        omega
      · exact (hn rfl).elim
  change M.det.natDegree ≤ m * n
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_mul_le ..).trans ?_
  rw [natDegree_intCast, zero_add]
  by_cases h : ∃ i, M (σ i) i = 0
  · obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (f := fun j => M (σ j) j) (mem_univ i) hi, natDegree_zero]
    exact Nat.zero_le _
  · have hσ := sum_le_sum (s := univ) (fun i _ => hw (σ i) i (fun h0 => h ⟨i, h0⟩))
    rw [sum_add_distrib, Equiv.sum_comp σ (fun i => i.val), hcap] at hσ
    exact (natDegree_prod_le _ _).trans (Nat.le_of_add_le_add_right hσ)

-- Strip the padding from both degree bounds before applying translation invariance.
private theorem resultant_taylor_of_bounds {R : Type*} [CommRing R] (f g : R[X]) (v : R)
    (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    (taylor v f).resultant (taylor v g) m n = f.resultant g m n := by
  have hcoeff (p : R[X]) {d : ℕ} (hd : p.natDegree ≤ d) :
      (taylor v p).coeff d = p.coeff d := by
    rcases hd.eq_or_lt with rfl | h
    · rw [coeff_taylor_natDegree, coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_taylor] using h),
        coeff_eq_zero_of_natDegree_lt h]
  have ht := resultant_taylor f g v
  simp only [natDegree_taylor] at ht
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [resultant_add_left_deg _ _ _ _ _ (natDegree_taylor f v).le,
    resultant_add_left_deg f g _ _ _ le_rfl, hcoeff g hg,
    resultant_add_right_deg _ _ _ _ _ (natDegree_taylor g v).le,
    resultant_add_right_deg f g _ _ _ le_rfl, hcoeff f le_rfl, ht]

private noncomputable def biTaylor {K : Type*} [CommRing K] (v u : K)
    (f : Polynomial K[X]) : Polynomial K[X] :=
  taylor (C v) (f.map (taylorAlgHom u).toRingHom)

private theorem resBiTaylor (f g : Polynomial ℂ[X]) (v u : ℂ) (m n : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    (biTaylor v u f).resultant (biTaylor v u g) m n = taylor u (f.resultant g m n) := by
  rw [biTaylor, biTaylor, resultant_taylor_of_bounds _ _ _ _ _ ((natDegree_map_le ..).trans hf)
    ((natDegree_map_le ..).trans hg), resultant_map_map]
  rfl

-- The first coordinate is the outer variable v; the second is the coefficient variable u.
private noncomputable def planeEquiv : PlanePolynomial ≃ₐ[ℂ] Polynomial ℂ[X] :=
  (MvPolynomial.finSuccEquiv ℂ 1).trans (mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)))

private theorem coeff_planeEquiv (h : PlanePolynomial) (j k : ℕ) :
    ((planeEquiv h).coeff j).coeff k = h.coeff (Finsupp.cons j (Finsupp.single 0 k)) := by
  change (((MvPolynomial.finSuccEquiv ℂ 1 h).map
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv.toRingHom).coeff j).coeff k = _
  rw [coeff_map]
  exact (MvPolynomial.coeff_uniqueAlgEquiv ℂ _ k).trans (MvPolynomial.finSuccEquiv_coeff_coeff ..)

private theorem degree_cons (j k : ℕ) :
    monomialDegree (Finsupp.cons j (Finsupp.single (0 : Fin 1) k)) = j + k := by
  rw [monomialDegree, Fin.sum_univ_two, Finsupp.cons_zero]
  change j + Finsupp.cons j (Finsupp.single (0 : Fin 1) k) (0 : Fin 1).succ = _
  rw [Finsupp.cons_succ, Finsupp.single_eq_same]

private theorem localCoeffDiv (h : PlanePolynomial) (p : AffinePoint) (j : ℕ) :
    X ^ (SeshadriConstant.multiplicity h p - j) ∣
      (planeEquiv (shifted h p)).coeff j := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [coeff_planeEquiv]
  by_contra hn
  have hm := multiplicity_le_of_mem_support (MvPolynomial.mem_support_iff.mpr hn)
  rw [degree_cons] at hm
  omega

private theorem globalCoeffDeg (h : PlanePolynomial) (j : ℕ) (hj : (planeEquiv h).coeff j ≠ 0) :
    ((planeEquiv h).coeff j).natDegree + j ≤ h.totalDegree := by
  let k := ((planeEquiv h).coeff j).natDegree
  have hk : ((planeEquiv h).coeff j).coeff k ≠ 0 := leadingCoeff_ne_zero.mpr hj
  rw [coeff_planeEquiv] at hk
  have hd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hk)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
  change monomialDegree _ ≤ h.totalDegree at hd
  rw [degree_cons, Nat.add_comm] at hd
  exact hd

private theorem multBound (h : PlanePolynomial) (p : AffinePoint) (hh : h ≠ 0) :
    SeshadriConstant.multiplicity h p ≤ h.totalDegree := by
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr
    (shifted_eq_zero_iff.not.mpr hh : shifted h p ≠ 0)
  refine (multiplicity_le_of_mem_support hd).trans ?_
  have hl := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hl
  refine hl.trans ?_
  unfold shifted
  conv_lhs => rw [h.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum ..).trans (Finset.sup_le fun e he => ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (by simp)]
  refine (MvPolynomial.totalDegree_mul ..).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd ..).trans ?_
  have hl' := MvPolynomial.le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hl'
  refine le_trans (sum_le_sum (fun i _ => ?_)) hl'
  refine (MvPolynomial.totalDegree_pow ..).trans ?_
  have hi := MvPolynomial.totalDegree_add (MvPolynomial.X i : PlanePolynomial)
    (MvPolynomial.C (p i))
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C] at hi
  simpa using Nat.mul_le_mul_left (e i) (hi.trans (show max 1 0 ≤ 1 by decide))

private theorem planeEquiv_C (z : ℂ) : planeEquiv (MvPolynomial.C z) = C (C z) :=
  planeEquiv.commutes z

private theorem planeEquiv_X0 : planeEquiv (MvPolynomial.X 0) = X := by
  change map _ (MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, map_X]

private theorem planeEquiv_X1 : planeEquiv (MvPolynomial.X 1) = C X := by
  change map _ (MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, map_C]
  congr 1
  change (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (MvPolynomial.X 0)) = _
  simp [MvPolynomial.uniqueAlgEquiv_apply]

private theorem biTaylor_plane (h : PlanePolynomial) (p : AffinePoint) :
    biTaylor (p 0) (p 1) (planeEquiv h) = planeEquiv (shifted h p) := by
  induction h using MvPolynomial.induction_on with
  | C r => simp [shifted, biTaylor, planeEquiv_C]
  | add f g hf hg => simpa [shifted, biTaylor, map_add] using congrArg₂ (· + ·) hf hg
  | mul_X f i hf =>
    simp only [biTaylor, shifted] at hf ⊢
    simp only [map_mul, Polynomial.map_mul, MvPolynomial.aeval_X, taylor_mul, hf, map_add,
      planeEquiv_C]
    congr 1
    fin_cases i <;> simp [planeEquiv_X0, planeEquiv_X1]

private theorem sumOrders (u : Fin 10 → ℂ) (hu : Function.Injective u) (e : Fin 10 → ℕ)
    (r : ℂ[X]) (hr : r ≠ 0) (hdvd : ∀ i, (X - C (u i)) ^ e i ∣ r) :
    ∑ i, e i ≤ r.natDegree := by
  classical
  let s := univ.image u
  calc ∑ i, e i ≤ ∑ i, r.roots.count (u i) := sum_le_sum fun i _ => by
           rw [count_roots]; exact (le_rootMultiplicity_iff hr).mpr (hdvd i)
       _ = ∑ x ∈ s, r.roots.count x :=
           (sum_image (s := univ) (f := fun x => r.roots.count x) hu.injOn).symm
       _ ≤ ∑ x ∈ s ∪ r.roots.toFinset, r.roots.count x :=
           sum_le_sum_of_subset (subset_union_left ..)
       _ = ∑ x ∈ r.roots.toFinset, r.roots.count x :=
           (sum_subset (subset_union_right ..) (fun x _ hx =>
             Multiset.count_eq_zero.mpr (fun hx' => hx (Multiset.mem_toFinset.mpr hx')))).symm
       _ = r.roots.card := Multiset.toFinset_sum_count_eq _
       _ ≤ r.natDegree := card_roots' _

private theorem avoidRatio (a b t : ℂ) (hb : b ≠ 0) (ht : t ≠ -a / b) : a + t * b ≠ 0 := by
  intro h
  apply ht
  exact (eq_div_iff hb).mpr (by linear_combination h)

-- A root of h excludes at most one scalar t from the pencil f + t g.
private theorem pencilFiber (f g h : ℂ[X]) (d : ℕ) (hf : f.natDegree ≤ 13)
    (hg : g.natDegree ≤ 13) (hh : h.natDegree ≤ d) (hh' : h ≠ 0)
    (hfg : f.resultant g 13 13 ≠ 0) (hl : g.coeff 13 ≠ 0) :
    ∃ t : ℂ, h.resultant (f + C t * g) d 13 ≠ 0 := by
  classical
  let bad (z : ℂ) := -f.eval z / g.eval z
  obtain ⟨t, ht⟩ := (insert (-f.coeff 13 / g.coeff 13) (h.roots.toFinset.image bad)).exists_notMem
  rw [mem_insert, not_or] at ht
  let p := f + C t * g
  have hp : p.natDegree ≤ 13 :=
    (natDegree_add_le ..).trans (max_le hf ((natDegree_C_mul_le ..).trans hg))
  have hpc : p.coeff 13 ≠ 0 := by simpa [p, coeff_C_mul] using avoidRatio _ _ t hl ht.1
  have hval (z : ℂ) (hz : z ∈ h.roots) : p.eval z ≠ 0 := by
    simp only [p, eval_add, eval_mul, eval_C]
    by_cases hz' : g.eval z = 0
    · rw [hz', mul_zero, add_zero]
      intro hzero
      obtain ⟨q, s, _, _, hrep⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg (Or.inl (by decide))
      have hev := congrArg (eval z) hrep
      simp only [eval_add, eval_mul, eval_C, hz', hzero, zero_mul, add_zero] at hev
      exact hfg hev.symm
    · apply avoidRatio _ _ _ hz'
      exact fun he => ht.2 (he ▸ mem_image_of_mem bad (Multiset.mem_toFinset.mpr hz))
  refine ⟨t, ?_⟩
  change h.resultant p d 13 ≠ 0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [resultant_add_left_deg _ _ _ _ _ le_rfl,
    resultant_eq_prod_eval _ _ _ hp (IsAlgClosed.splits _)]
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hpc))
  refine mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hh')) (Multiset.prod_ne_zero ?_)
  simpa only [Multiset.mem_map, not_exists, not_and] using hval

-- Choose a fiber where the certificate resultant and one coefficient of h are nonzero.
private theorem pencilGlobal (f g h : Polynomial ℂ[X]) (d : ℕ) (hf : f.natDegree ≤ 13)
    (hg : g.natDegree ≤ 13) (hh : h.natDegree ≤ d) (hh' : h ≠ 0)
    (hfg : f.resultant g 13 13 ≠ 0) (hl : g.coeff 13 ≠ 0) :
    ∃ t : ℂ, h.resultant (f + C (C t) * g) d 13 ≠ 0 := by
  let j := h.natDegree
  have hj : h.coeff j ≠ 0 := leadingCoeff_ne_zero.mpr hh'
  obtain ⟨x, hx⟩ : ∃ x : ℂ, ((f.resultant g 13 13 * g.coeff 13) * h.coeff j).eval x ≠ 0 := by
    by_contra! hall
    exact mul_ne_zero (mul_ne_zero hfg hl) hj (Polynomial.funext (fun x => by simp [hall x]))
  let e := (evalRingHom x : ℂ[X] →+* ℂ)
  change e _ ≠ 0 at hx
  simp only [map_mul, mul_ne_zero_iff] at hx
  have hn : h.map e ≠ 0 := by
    intro hz
    apply hx.2
    simpa [coeff_map] using congrArg (fun p : ℂ[X] => p.coeff j) hz
  obtain ⟨t, ht⟩ := pencilFiber (f.map e) (g.map e) (h.map e) d ((natDegree_map_le ..).trans hf)
    ((natDegree_map_le ..).trans hg) ((natDegree_map_le ..).trans hh) hn
    (by simpa only [resultant_map_map] using hx.1.1) (by simpa [coeff_map] using hx.1.2)
  refine ⟨t, fun he => ht ?_⟩
  have hv := congrArg e he
  rw [← resultant_map_map, map_zero, Polynomial.map_add, Polynomial.map_mul, map_C] at hv
  have heC : e (C t) = t := eval_C
  rwa [heC] at hv

private abbrev Term := ℕ × ℕ × ℤ

-- In coordinates (v, u) = (y, x + 101y), the ten u-coordinates are distinct.
private def intPts : Fin 10 → ℤ × ℤ :=
  ![(0, 0), (0, 1), (1, 101), (1, 102), (3, 305), (2, 201), (-1, -98), (-1, -103),
    (-2, -200), (-3, -304)]

-- Each triple gives (v-exponent, u-exponent, coefficient). To reconstruct the lists, use
-- x = u - 101v and y = v. Order the monomials x^a y^b of degree at most 13 by (a + b, a).
-- At each point take the ten translated coefficients of degree less than four as linear rows.
-- In the rational nullspace basis from row reduction, scale the first two free-coordinate
-- vectors to primitive integer vectors with positive free coordinates, then substitute x and y.
private def fTerms : List Term :=
  [
    (0, 4, -4107421871878578199569712457533855903),
    (0, 5, 19428551515378534683245404862616330855),
    (0, 6, -37104827750582044415736577956165298013),
    (0, 7, 36281848178379712397964284454468061707),
    (0, 8, -18891608596986283781243379944087970303),
    (0, 9, 4860829402740564722376961785301575045),
    (0, 10, -470671561719487983466334197573032863),
    (0, 11, 4529282135004243213213902201232585),
    (0, 12, -1228597467421666783860449227043110),
    (1, 3, 1671662847724495788498272365063441174264),
    (1, 4, -9873747887964112080759720871895897303763),
    (1, 5, 22622509683708985640716486385466885122445),
    (1, 6, -25819775592099950067494259434487392798793),
    (1, 7, 15388227539173005529479270998958473254131),
    (1, 8, -4471313714873106819242678545347640379133),
    (1, 9, 486832485906474963050220293200223263499),
    (1, 10, -5881691686996835785242903792013414599),
    (1, 11, 1486330111203881537651712833921081949),
    (2, 2, -255131720900322542427075262001761573513680),
    (2, 3, 2007168057695147733641662730905529725511040),
    (2, 4, -5746935899200008295122128980359409689659751),
    (2, 5, 7874647502643015589407004767453842754296067),
    (2, 6, -5483674750845072104516591533573765148932764),
    (2, 7, 1827860353111229031559136116595905948267614),
    (2, 8, -226517780764924385272314151849769784994983),
    (2, 9, 3408750897968121556299112769511196928511),
    (2, 10, -824512637033148825992799940083427902054),
    (3, 1, 17306243203795959140548895088235015739201536),
    (3, 2, -204011906432149717484777448335048832292856352),
    (3, 3, 778622741697656969076060854111114119650869650),
    (3, 4, -1334226846173607823737845277138589785201993471),
    (3, 5, 1116611749577758428519984687346892394652149069),
    (3, 6, -435846680543059900342413979525617835458854334),
    (3, 7, 62435946796986578397452692627340508971730900),
    (3, 8, -1168578052726639845260727593906558370215859),
    (3, 9, 277329925346146276250303419580972309968861),
    (4, 0, -440227817594075556873746078423199431969996800),
    (4, 1, 10368056010186132960369345188165604088247808960),
    (4, 2, -59338526691572525625271468787330150002435248396),
    (4, 3, 135635037700863657722754721296149937817676810106),
    (4, 4, -142101373408807451402384099838985661562865065882),
    (4, 5, 66804457048387308336105606369381820779229810308),
    (4, 6, -11290012317731343471283130999269206032775925224),
    (4, 7, 264049273641564404766427481436499014237728130),
    (4, 8, -62995182104217635292340061770728981924259362),
    (4, 9, 642495886400371987421091465962995056),
    (5, 0, -210765320942317120071866090947741198868564840448),
    (5, 1, 2411801508833202017676427738193494248507838864992),
    (5, 2, -8272900299990133046572173675675486067589058292596),
    (5, 3, 11573373856750629989158402583492330701484468496942),
    (5, 4, -6825787851092241318129246924793090441486489004406),
    (5, 5, 1399457302333383484766699557740112398838011049500),
    (5, 6, -41377471110319874091875166179053056308956292304),
    (5, 7, 10180487383224031050118222130014832739158624694),
    (5, 8, -581726390774513388170029774894005456294),
    (6, 0, -40844304832014287614905455752429914546807379166528),
    (6, 1, 280326160623800159218940548791787583972202282814128),
    (6, 2, -589097864520637619521055183589161698197565154623764),
    (6, 3, 464917821072536127855898995076680518530668631908582),
    (6, 4, -120428380330515311640991791685857800528119190512728),
    (6, 5, 4595579545435183553616956320912316004599423875284),
    (6, 6, -1200259584448157563013321384799214616529660350820),
    (6, 7, 234088124666288116750110116732955609554598),
    (7, 0, -4070850398149873663892561620665527176831015968916224),
    (7, 1, 17134155202042118899503317725640055401518819722543960),
    (7, 2, -20355500912287715833840828969162175962726137560024292),
    (7, 3, 7104141616890025927521514807549698398620991759118816),
    (7, 4, -362184502163821760561175162108047276061640051571352),
    (7, 5, 104018792033770402593732536402469938930425439532120),
    (7, 6, -54947951164090561378593762543798021001163220),
    (8, 0, -218022803747670455170354349282080271256062551249769088),
    (8, 1, 519843116913595895480653619743826644185889695491744904),
    (8, 2, -274939924411747653754427713167417139572248188897834272),
    (8, 3, 19868429601733474951483804466147144388314798263386408),
    (8, 4, -6576630398153052295862189194368056040320861833098288),
    (8, 5, 8291494222261313991201897808909922604020283552),
    (9, 0, -5899956037740009946022054725098501351310177856469835200),
    (9, 1, 6303734513544457932058149764997950455644401333155232312),
    (9, 2, -723062018907265391468098042418208753893700660763504584),
    (9, 3, 295845456592959827567551164535202266911542532472068904),
    (9, 4, -834098881270799171026399187402042813470313415576),
    (10, 0, -65020698461895547190038910870265170518133521727562762944),
    (10, 1, 15720670681030333783223246563605741998249421790015485480),
    (10, 2, -8988065725565330869365581775461707470500702147150060928),
    (10, 3, 55937841608085833413829964138491105435529972456984),
    (11, 0, -154771995922162237244475434365544493808282341442671784704),
    (11, 1, 165585753691277617320375299785120121475806159040548731632),
    (11, 2, -2411587511930566995457870082702568061966223840271408),
    (12, 0, -1398953348350808275819712059566309679322019268481006806912),
    (12, 1, 60647348121072182421895839493826523202178663119627776),
    (13, 0, -677848677614092912961039827063088234296388898790699584)]

private def gTerms : List Term :=
  [
    (0, 4, 1980023227949510153779057848505005623),
    (0, 5, -9946218487221331274031882877375513287),
    (0, 6, 20571147856941433293359403682338631141),
    (0, 7, -22420463005793844230552864692754447835),
    (0, 8, 13594492782543963670583375403509048103),
    (0, 9, -4359951923492052264504267141401686725),
    (0, 10, 580249128090990124006061362361404375),
    (0, 11, 157858392180943765795808775059367),
    (0, 12, 562562589149583595320606042499238),
    (1, 3, -806888730628068603266017435872480688504),
    (1, 4, 5060096977743284839749703760769467953291),
    (1, 5, -12550620415517161278268783342897191362181),
    (1, 6, 15957020854157843661610498924594026045129),
    (1, 7, -11064087218845030997217738832875195675987),
    (1, 8, 4000227981556763944920801809679911544117),
    (1, 9, -596215015444184036824502306000318336003),
    (1, 10, 1144184733504537197973110468272526039),
    (1, 11, -678617756952067901935687866492005901),
    (2, 2, 123308444945803903251361437434010945811920),
    (2, 3, -1029718316385133247739557668529322533049248),
    (2, 4, 3190479110706135508232120134714519043717775),
    (2, 5, -4867153045020628850367574434492413677368963),
    (2, 6, 3939454065880675739425575451386113030169396),
    (2, 7, -1631124077998326732933948040408625063050110),
    (2, 8, 275629509212123118335704640761088500977087),
    (2, 9, -1251831956136284960703421432629644093887),
    (2, 10, 376140615486846757021900567259396886030),
    (3, 1, -8375176353377290211070648682172035535132672),
    (3, 2, 104772368946058575622832479865280211106378016),
    (3, 3, -432554279308430622776580470989510800560674050),
    (3, 4, 824742615054611720175253569546650520522429911),
    (3, 5, -801508781893429265661623806562944135746123717),
    (3, 6, 387960845550757509498614279744410742635680606),
    (3, 7, -75496766059370053009218412635746698913742996),
    (3, 8, 585849785908425148596416953262402039144811),
    (3, 9, -126675936894294253594069712927360868958261),
    (3, 10, 214165295466790662473697155320998352),
    (4, 0, 213319621258888186626999527000998577852907520),
    (4, 1, -5330203373446714612677375522110781123273294784),
    (4, 2, 32987021355649673394218915202514008350450967564),
    (4, 3, -83850542110901442794255462325798100211621105674),
    (4, 4, 101917889265459320624465240522145706511002769850),
    (4, 5, -59317827422774733590428827014246086463642516724),
    (4, 6, 13568304936074775271738739349038765423822037384),
    (4, 7, -160532241846990603169938678702769561524193362),
    (4, 8, 28870201120539170577458492203573142410018914),
    (4, 9, -216306948421458569098434126874208335520),
    (5, 0, 108467451489125151740957688844560624881459695616),
    (5, 1, -1341650999295561171757771823415631314619969815648),
    (5, 2, 5114902133032379810053066653427128627112507151892),
    (5, 3, -8293969531309305394475855704704236445571437937950),
    (5, 4, 6046073165693617589658848047789834535281595729286),
    (5, 5, -1671833215610526497364490341165842918055695281020),
    (5, 6, 28731329130944837669194619809927538507751867792),
    (5, 7, -4690807324398386780296044121859806579700595558),
    (5, 8, 98309758873898000714197624392892259059254),
    (6, 0, 22736310909271235155052010498617443267280728962368),
    (6, 1, -173336111197404652412425243065573617197407620278832),
    (6, 2, 421836741626877820222436716423580460360176448556212),
    (6, 3, -410820870122053513775897357647789399831101848036886),
    (6, 4, 143029717549521827882041947797944539922583551482264),
    (6, 5, -3517808160591251816052954345827734173391408114932),
    (6, 6, 557140792118712003337730555297970012255544405764),
    (6, 7, -26477154106313766794648854599227377128985686),
    (7, 0, 2517426291484856035294348455061948739396384396797696),
    (7, 1, -12259656148179947378170894638470466672715135385463960),
    (7, 2, 17944376817241386404749064615784692445646010345573124),
    (7, 3, -8389436371026400187307558640091717717101716306826560),
    (7, 4, 298704817693688251572170051046377442191923229038968),
    (7, 5, -48737299405369138842808251952190559478613705369400),
    (7, 6, 4679587859723340903854524590697501526051894868),
    (8, 0, 155876350425270259206594490032680417739651887484812544),
    (8, 1, -457197110362065352450626292767639671372039065992657480),
    (8, 2, 322879172816093260426572715288728260118851664932637312),
    (8, 3, -17377526115202896040998969657386923050897178514503176),
    (8, 4, 3116231792747838159238234298867309689784844629531088),
    (8, 5, -567125844908159350426923066393975249073130083200),
    (9, 0, 5177005001231338515384930632622889016649962472776149440),
    (9, 1, -7362686834778687118689177232801409480092030596828058360),
    (9, 2, 663063165310590050921488357251673457712403589182084872),
    (9, 3, -142018768407483347251209881620040217392457811984971368),
    (9, 4, 47728868062279859678908716452591989321720894046808),
    (10, 0, 75540407872502350599286826248269345707013486103877156288),
    (10, 1, -14986539253833147708507720448151151212461462131146309480),
    (10, 2, 4378594975917300886504360770511913209954383715758215040),
    (10, 3, -2754345404046490197570435270993172267030346923305432),
    (11, 0, 152380317557996271030595279207740747299902528314168941824),
    (11, 1, -81990376463752261533794983552805245323752651791439486448),
    (11, 2, 104307942187679684784630049979799088644774523146280752),
    (12, 0, 705090515308779277009762269813349063950811898468112076288),
    (12, 1, -2340803646240117178005192628109595444647705372690594944),
    (13, 0, 23638370691147875222463727732974602674987178639555273792)]

-- Coefficients in increasing order in v at u = 4, reduced modulo 101, then Bézout cofactors.
private def fSpec : List ℤ := [59, 15, 26, 94, 99, 23, 74, 61, 44, 5, 1, 76, 55, 67]
private def gSpec : List ℤ := [55, 81, 55, 48, 33, 6, 20, 77, 53, 88, 71, 7, 40, 16]
private def uSpec : List ℤ := [41, 45, 82, 83, 59, 38, 99, 69, 19, 34, 5, 48, 22]
private def vSpec : List ℤ := [35, 91, 97, 25, 78, 86, 24, 73, 1, 88, 100, 61, 72]

-- The coefficient of v^j u^k after translating a sparse integer polynomial by (v, u).
private def jet (ts : List Term) (v u : ℤ) (j k : ℕ) : ℤ :=
  (ts.map fun (a, b, c) => c * (a.choose j : ℤ) * v ^ (a - j) * (b.choose k : ℤ) * u ^ (b - k)).sum

private theorem fJets : ∀ (i : Fin 10) (j k : Fin 4), j.val + k.val < 4 →
    jet fTerms (intPts i).1 (intPts i).2 j k = 0 := by decide +kernel

private theorem gJets : ∀ (i : Fin 10) (j k : Fin 4), j.val + k.val < 4 →
    jet gTerms (intPts i).1 (intPts i).2 j k = 0 := by decide +kernel

private theorem fSpecializes : ∀ j : Fin 14,
    jet fTerms 0 4 j 0 % 101 = fSpec.getD j.val 0 := by decide +kernel
private theorem gSpecializes : ∀ j : Fin 14,
    jet gTerms 0 4 j 0 % 101 = gSpec.getD j.val 0 := by decide +kernel

private def convCoeff (a b : List ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), a.getD j 0 * b.getD (k - j) 0

private theorem coprimeCertificate : ∀ k : Fin 26,
    (convCoeff uSpec fSpec k + convCoeff vSpec gSpec k) % 101 = (if k.val = 0 then 1 else 0) := by
  decide +kernel

private noncomputable def termPoly (K : Type*) [CommRing K] : List Term → Polynomial K[X]
  | [] => 0
  | (a, b, c) :: ts => monomial a (monomial b (c : K)) + termPoly K ts

-- The integer jet calculation gives coefficients of the translated polynomial over any ring.
private theorem jet_coeff (K : Type*) [CommRing K] (ts : List Term) (v u : ℤ) (j k : ℕ) :
    ((biTaylor (v : K) (u : K) (termPoly K ts)).coeff j).coeff k = (jet ts v u j k : K) := by
  induction ts with
  | nil => simp [biTaylor, termPoly, jet]
  | cons t ts ih =>
    obtain ⟨a, b, c⟩ := t
    simp only [termPoly, biTaylor, Polynomial.map_add, map_add, coeff_add] at ih ⊢
    rw [ih]
    simp only [jet, List.map_cons, List.sum_cons, Int.cast_add]
    congr 1
    rw [map_monomial, taylor_coeff, hasseDeriv_monomial, eval_monomial,
      ← C_pow, coeff_mul_C, ← C_eq_natCast, coeff_C_mul]
    change (a.choose j : K) * ((taylor (u : K) (monomial b (c : K))).coeff k) *
      (v : K) ^ (a - j) = _
    rw [taylor_coeff, hasseDeriv_monomial, eval_monomial]
    push_cast
    ring

private def Bounded {K : Type*} [CommRing K] (f : Polynomial K[X]) (d : ℕ) : Prop :=
  ∀ j k, d < j + k → (f.coeff j).coeff k = 0

private theorem boundedTerms {K : Type*} [CommRing K] (ts : List Term) (d : ℕ)
    (ht : ∀ t ∈ ts, t.1 + t.2.1 ≤ d) : Bounded (termPoly K ts) d := by
  intro j k hjk
  induction ts with
  | nil => simp [termPoly]
  | cons t ts ih =>
    obtain ⟨a, b, c⟩ := t
    have hab := ht (a, b, c) (List.mem_cons_self ..)
    have hz := ih (fun t hm => ht t (List.mem_cons_of_mem _ hm))
    simp only [termPoly, coeff_add, hz, add_zero, coeff_monomial, Finsupp.single_apply]
    split_ifs with h
    · have hn : b ≠ k := by dsimp at hab; omega
      simp [coeff_monomial, hn]
    · simp

private theorem degCoeffOfBound {K : Type*} [CommRing K] {f : Polynomial K[X]} {d : ℕ}
    (h : Bounded f d) (j : ℕ) (hj : f.coeff j ≠ 0) : (f.coeff j).natDegree + j ≤ d := by
  by_contra! hc
  exact leadingCoeff_ne_zero.mpr hj (h j _ (by omega))

private theorem outerDegOfBound {K : Type*} [CommRing K] {f : Polynomial K[X]} {d : ℕ}
    (h : Bounded f d) : f.natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra hn
  have := degCoeffOfBound h j hn
  omega

private noncomputable def pencilPoly {K : Type*} [CommRing K] (t : K) (f g : Polynomial K[X]) :=
  f + C (C t) * g

private theorem boundedPencil {K : Type*} [CommRing K] {f g : Polynomial K[X]} {d : ℕ}
    (hf : Bounded f d) (hg : Bounded g d) (t : K) : Bounded (pencilPoly t f g) d := by
  intro j k hk
  simp only [pencilPoly, coeff_add, coeff_C_mul, hf j k hk, hg j k hk, mul_zero, zero_add]

private theorem jetDvdPencil {f g : Polynomial ℂ[X]} (v u t : ℂ) (a j : ℕ)
    (hf : X ^ (a - j) ∣ (biTaylor v u f).coeff j) (hg : X ^ (a - j) ∣ (biTaylor v u g).coeff j) :
    X ^ (a - j) ∣ (biTaylor v u (pencilPoly t f g)).coeff j := by
  simpa [pencilPoly, biTaylor, coeff_C_mul] using dvd_add hf (dvd_mul_of_dvd_right hg (C t))

private instance prime101 : Fact (Nat.Prime 101) := ⟨by decide⟩
private abbrev K101 := ZMod 101

private noncomputable def residues (s : List ℤ) : Polynomial K101 :=
  (ofCoeffList s).map (Int.castRingHom K101)

private theorem coeff_residues (s : List ℤ) (j : ℕ) :
    (residues s).coeff j = (s.getD j 0 : K101) := by
  simp [residues]

private theorem deg_residues (s : List ℤ) (d : ℕ) (hs : s.length ≤ d + 1) :
    (residues s).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_residues, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

private theorem coeff_mul_residues (s t : List ℤ) (j : ℕ) :
    (residues s * residues t).coeff j = (convCoeff s t j : K101) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => (residues s).coeff i * (residues t).coeff k)]
  simp only [coeff_residues, convCoeff, Int.cast_sum, Int.cast_mul]

private theorem modBezout : IsCoprime (residues fSpec) (residues gSpec) := by
  refine ⟨residues uSpec, residues vSpec, ?_⟩
  ext k
  by_cases hk : k < 26
  · rw [coeff_add, coeff_mul_residues, coeff_mul_residues, ← Int.cast_add, coeff_one]
    rw [← ZMod.intCast_mod (convCoeff uSpec fSpec k + convCoeff vSpec gSpec k) 101]
    have h := coprimeCertificate ⟨k, hk⟩
    change (convCoeff uSpec fSpec k + convCoeff vSpec gSpec k) % 101 = (if k = 0 then 1 else 0) at h
    rw [show ((101 : ℕ) : ℤ) = 101 by norm_num, h]
    split_ifs <;> rfl
  · have hb : ∀ l r : List ℤ, l.length ≤ 13 → r.length ≤ 14 →
          (residues l * residues r).natDegree ≤ 25 := fun l r hl hr =>
        (natDegree_mul_le ..).trans (Nat.add_le_add (deg_residues l 12 hl) (deg_residues r 13 hr))
    rw [coeff_add,
      coeff_eq_zero_of_natDegree_lt ((hb uSpec fSpec (by decide) (by decide)).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((hb vSpec gSpec (by decide) (by decide)).trans_lt (by omega)),
      zero_add,
      coeff_eq_zero_of_natDegree_lt (by simp; omega : (1 : Polynomial K101).natDegree < k)]

private noncomputable def fiber (K : Type*) [CommRing K] (ts : List Term) : K[X] :=
  (termPoly K ts).map (evalRingHom 4)

private theorem fiberCoeff (K : Type*) [CommRing K] (ts : List Term) (j : ℕ) :
    (fiber K ts).coeff j = (jet ts 0 4 j 0 : K) := by
  have h := jet_coeff K ts 0 4 j 0
  simp only [biTaylor, Int.cast_zero, C_0, taylor_zero, coeff_map] at h
  change (taylor ((4 : ℤ) : K) ((termPoly K ts).coeff j)).coeff 0 = _ at h
  rw [taylor_coeff_zero] at h
  simpa [fiber, coeff_map] using h

private theorem mapFiber (K : Type*) [CommRing K] (ts : List Term) :
    (fiber ℤ ts).map (Int.castRingHom K) = fiber K ts := by
  ext j
  simp [coeff_map, fiberCoeff]

private theorem fiber_eq_residues (ts : List Term) (s : List ℤ) (ht : ∀ t ∈ ts, t.1 + t.2.1 ≤ 13)
    (hs : s.length ≤ 14) (hc : ∀ j : Fin 14,
    jet ts 0 4 j 0 % 101 = s.getD j.val 0) :
    fiber K101 ts = residues s := by
  ext j
  by_cases hj : j < 14
  · rw [fiberCoeff, coeff_residues, ← ZMod.intCast_mod _ 101]
    apply congrArg (fun a : ℤ => (a : K101))
    rw [show ((101 : ℕ) : ℤ) = 101 by norm_num]
    exact hc ⟨j, hj⟩
  · have h1 : (fiber K101 ts).natDegree ≤ 13 :=
      natDegree_map_le.trans (outerDegOfBound (boundedTerms ts 13 ht))
    have h2 := deg_residues s 13 hs
    rw [coeff_eq_zero_of_natDegree_lt (h1.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (h2.trans_lt (by omega))]

private theorem fBound : ∀ t ∈ fTerms, t.1 + t.2.1 ≤ 13 := by decide +kernel
private theorem gBound : ∀ t ∈ gTerms, t.1 + t.2.1 ≤ 13 := by decide +kernel

private theorem modResultant : (fiber K101 fTerms).resultant (fiber K101 gTerms) 13 13 ≠ 0 := by
  rw [fiber_eq_residues _ _ fBound (by decide) fSpecializes,
    fiber_eq_residues _ _ gBound (by decide) gSpecializes]
  have hd (s : List ℤ) (hs : s.length ≤ 14) (hl : (s.getD 13 0 : K101) ≠ 0) :
      (residues s).natDegree = 13 := natDegree_eq_of_le_of_coeff_ne_zero (deg_residues _ _ hs)
        (by rwa [coeff_residues])
  have hf := hd fSpec (by decide) (by decide +kernel)
  have hg := hd gSpec (by decide) (by decide +kernel)
  simpa only [hf, hg] using resultant_ne_zero _ _ modBezout

-- A nonzero resultant in the fiber in characteristic 101 lifts through ℤ to ℂ.
private theorem mainCertificate : (termPoly ℂ fTerms).resultant (termPoly ℂ gTerms) 13 13 ≠ 0 := by
  intro hz
  have hC := congrArg (evalRingHom (4 : ℂ)) hz
  rw [← resultant_map_map, map_zero] at hC
  change (fiber ℂ fTerms).resultant (fiber ℂ gTerms) 13 13 = 0 at hC
  rw [← mapFiber ℂ fTerms, ← mapFiber ℂ gTerms, resultant_map_map] at hC
  change ((fiber ℤ fTerms).resultant (fiber ℤ gTerms) 13 13 : ℂ) = 0 at hC
  have hZ : (fiber ℤ fTerms).resultant (fiber ℤ gTerms) 13 13 = 0 := by exact_mod_cast hC
  apply modResultant
  rw [← mapFiber K101 fTerms, ← mapFiber K101 gTerms, resultant_map_map, hZ, map_zero]

private theorem fullDegreeG : (termPoly ℂ gTerms).coeff 13 ≠ 0 := by
  intro hz
  have hc : (fiber ℂ gTerms).coeff 13 = 0 := by simp [fiber, coeff_map, hz]
  rw [fiberCoeff] at hc
  have hi : jet gTerms 0 4 13 0 = 0 := by exact_mod_cast hc
  have h := gSpecializes 13
  change jet gTerms 0 4 13 0 % 101 = 16 at h
  simp [hi] at h

private noncomputable def points (i : Fin 10) : AffinePoint :=
  ![((intPts i).1 : ℂ), ((intPts i).2 : ℂ)]

private theorem innerInjective : Function.Injective (fun i => points i 1) := by
  have hs : ∀ i j : Fin 10, (intPts i).2 = (intPts j).2 → i = j := by decide +kernel
  intro i j hij
  apply hs
  exact_mod_cast (show ((intPts i).2 : ℂ) = ((intPts j).2 : ℂ) from hij)

-- Use one member of the pencil for all ten points of a given curve h.
private theorem tupleBound (h : PlanePolynomial) (hh : h ≠ 0)
    (F G : Polynomial ℂ[X]) (hF : Bounded F 13) (hG : Bounded G 13)
    (hFj : ∀ i j, X ^ (4 - j) ∣ (biTaylor (points i 0) (points i 1) F).coeff j)
    (hGj : ∀ i j, X ^ (4 - j) ∣ (biTaylor (points i 0) (points i 1) G).coeff j)
    (hfg : F.resultant G 13 13 ≠ 0) (hl : G.coeff 13 ≠ 0) :
    4 * ∑ i, SeshadriConstant.multiplicity h (points i) ≤ 13 * h.totalDegree := by
  let H := planeEquiv h
  have hd : H.natDegree ≤ h.totalDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_contra hn
    have := globalCoeffDeg h j hn
    omega
  obtain ⟨t, ht⟩ := pencilGlobal F G H _ (outerDegOfBound hF) (outerDegOfBound hG) hd
    (by simpa [H] using hh) hfg hl
  let A := pencilPoly t F G
  let R := H.resultant A h.totalDegree 13
  have hA : Bounded A 13 := boundedPencil hF hG t
  have hdegr : R.natDegree ≤ h.totalDegree * 13 :=
    degreeResultant H A _ _ (globalCoeffDeg h) (degCoeffOfBound hA)
  let m i := SeshadriConstant.multiplicity h (points i)
  have hpow (i : Fin 10) : (X - C (points i 1)) ^ (4 * m i) ∣ R := by
    let p := points i
    have hw := weightResultant X (biTaylor (p 0) (p 1) H) (biTaylor (p 0) (p 1) A)
      h.totalDegree 13 (m i) 4 (multBound h p hh) (by decide)
      (fun j => by simpa [p, H, m, biTaylor_plane] using localCoeffDiv h (points i) j)
      (fun j => jetDvdPencil _ _ t _ j (hFj i j) (hGj i j))
    rw [resBiTaylor H A _ _ _ _ hd (outerDegOfBound hA), Nat.mul_comm] at hw
    have hb := map_dvd (taylorEquiv (p 1)).symm hw
    change taylor (-(p 1)) (X ^ (4 * m i)) ∣ taylor (-(p 1)) (taylor (p 1) R) at hb
    simpa [taylor_taylor, taylor_zero, sub_eq_add_neg, p] using hb
  have hsum := sumOrders _ innerInjective (fun i => 4 * m i) R ht hpow
  simpa [m, ← Finset.mul_sum, Nat.mul_comm h.totalDegree 13] using hsum.trans hdegr

private theorem lowerFromTuple
    (hb : ∀ h : PlanePolynomial, h ≠ 0 →
      4 * ∑ i, SeshadriConstant.multiplicity h (points i) ≤ 13 * h.totalDegree) :
    (4 / 13 : ℝ) ≤ seshadriConstant10 := by
  have hx : Function.Injective points := fun _ _ h => innerInjective (congrFun h 1)
  refine le_trans (b := affineSeshadriConstant points) ?_
    (le_csSup bddAbove_genericSeshadriSet ⟨points, hx, rfl⟩)
  apply le_csInf
  · let l : PlanePolynomial := MvPolynomial.X 0 - MvPolynomial.C (points 0 0)
    have hm := multiplicity_X_sub_C (points 0)
    change SeshadriConstant.multiplicity l (points 0) = 1 at hm
    have hn : l ≠ 0 := by
      intro he
      simp [he, SeshadriConstant.multiplicity, shifted] at hm
    have hs := Finset.single_le_sum (f := fun i => SeshadriConstant.multiplicity l (points i))
      (fun _ _ => Nat.zero_le _) (mem_univ (0 : Fin 10))
    rw [hm] at hs
    exact ⟨_, l, hn, hs, rfl⟩
  · rintro r ⟨h, hn, hpos, rfl⟩
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hpos)]
    exact_mod_cast (hb h hn).trans_eq (Nat.mul_comm ..)

private theorem termsVanish (ts : List Term)
    (hc : ∀ (i : Fin 10) (j k : Fin 4), j.val + k.val < 4 →
      jet ts (intPts i).1 (intPts i).2 j k = 0)
    (i : Fin 10) (j : ℕ) :
    X ^ (4 - j) ∣ (biTaylor (points i 0) (points i 1) (termPoly ℂ ts)).coeff j := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  change ((biTaylor ((intPts i).1 : ℂ) ((intPts i).2 : ℂ) (termPoly ℂ ts)).coeff j).coeff k = 0
  rw [jet_coeff]
  exact_mod_cast hc i ⟨j, by omega⟩ ⟨k, by omega⟩ (by simp; omega)

/-- **Eckl's 2008 lower bound for the ten-point Seshadri constant.**
The generic ten-point Seshadri constant of $\mathbb{P}^2$, in the affine-chart model, is at least
$4/13$.

Source: Eckl (2008), asymptotic Dumnicki method, catalogue lower bound `4/13`. -/
theorem eckl2008LowerBound_wanted :
    (4 / 13 : ℝ) ≤ seshadriConstant10 := by
  apply lowerFromTuple
  intro h hn
  exact tupleBound h hn (termPoly ℂ fTerms) (termPoly ℂ gTerms) (boundedTerms _ _ fBound)
    (boundedTerms _ _ gBound) (termsVanish _ fJets) (termsVanish _ gJets) mainCertificate
    fullDegreeG

end MathlibExt.AlgebraicGeometry.SeshadriConstantWanted
