/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.QaryReedMuller
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Rate and distance of Reed–Muller codes with fixed variable count

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§9.4, Example 9.4.8, p. 184; §9.5, Exercise 9.5, p. 185; The example fixes the variable count
and grows the field with order r=q/2; the exercise asks for the tradeoff at general relative
distance δ. Here below-field-size degrees give finite parameters and, after rounding, a rate
limit for that growing-alphabet regime. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace Cslib.CodingTheory.FixedVariableReedMullerRate

open MvPolynomial Module Finset Filter Topology

private abbrev Exp (m r : ℕ) := {s : Fin m →₀ ℕ // s.sum (fun _ e ↦ e) ≤ r}

private def slack (m r : ℕ) : {s : Fin m → ℕ // ∑ i, s i ≤ r} ≃
    {s : Fin (m + 1) → ℕ // ∑ i, s i = r} where
  toFun s := ⟨Fin.cons (r - ∑ i, s.val i) s.val, by
    rw [Fin.sum_univ_succ]
    simpa using Nat.sub_add_cancel s.prop⟩
  invFun s := ⟨Fin.tail s.val, by
    have h := s.prop
    rw [Fin.sum_univ_succ] at h
    exact (Nat.le_add_left _ _).trans_eq h⟩
  left_inv s := by
    apply Subtype.ext
    exact Fin.tail_cons (α := fun _ ↦ ℕ) (r - ∑ i, s.val i) s.val
  right_inv s := by
    apply Subtype.ext
    change Fin.cons (α := fun _ ↦ ℕ) (r - ∑ i, Fin.tail s.val i) (Fin.tail s.val) = s.val
    have h := s.prop
    rw [Fin.sum_univ_succ] at h
    have hz : r - ∑ i, Fin.tail s.val i = s.val 0 := by
      simpa [Fin.tail] using Nat.sub_eq_of_eq_add h.symm
    rw [hz, Fin.cons_self_tail]

private noncomputable def exponentEquiv (m r : ℕ) : Exp m r ≃ Sym (Fin (m + 1)) r :=
  (Finsupp.equivFunOnFinite.subtypeEquiv (by intro s; simp [Finsupp.sum_fintype])).trans
    ((slack m r).trans (Sym.equivNatSumOfFintype _ _).symm)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- **Dimension of the evaluation code below field size.**
Over a finite field of order $q$, evaluating all polynomials in $m$ variables of total degree
at most $r<q$ on the entire grid gives a linear code of dimension $\binom{r+m}{m}$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§9.2, Proposition 9.2.1, p. 175; §9.5, Exercise 9.5, p. 185; the proposition states the
low-degree dimension used in the exercise's rate question. Here the full-grid evaluation image
has dimension binom(r+m,m) for total degree r<q. -/
theorem dimension (m r : ℕ) (hr : r < Fintype.card F) :
    finrank F (ReedMuller.code F (Fin m) r) = (r + m).choose m := by
  classical
  let S := restrictTotalDegree (Fin m) F r
  let E := LinearMap.pi fun x : Fin m → F ↦ (aeval x).toLinearMap (R := F)
  have hinj : Function.Injective (E.domRestrict S) := by
    intro p z he
    apply Subtype.ext
    by_contra hne
    have h0 (x : Fin m → F) : eval x (p.val - z.val) = 0 := by
      rw [eval_sub, sub_eq_zero]
      simpa [E, aeval_eq_eval] using congrFun he x
    have hdeg := (totalDegree_sub p.val z.val).trans (max_le
      ((mem_restrictTotalDegree ..).mp p.prop) ((mem_restrictTotalDegree ..).mp z.prop))
    have hq : (Fintype.card F : ℚ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hb := schwartz_zippel_totalDegree (sub_ne_zero.mpr hne) (univ : Finset F)
    have hb' : (1 : ℚ≥0) ≤ (p.val - z.val).totalDegree / (Fintype.card F : ℚ≥0) := by
      simpa [h0, hq] using hb
    have hlt := hdeg.trans_lt hr
    exact (not_le_of_gt (show ((p.val - z.val).totalDegree : ℚ≥0) < Fintype.card F by
      exact_mod_cast hlt)) ((one_le_div₀ (pos_of_ne_zero hq)).mp hb')
  let e := exponentEquiv m r
  let : Fintype (Exp m r) := Fintype.ofEquiv _ e.symm
  have hmap : ReedMuller.code F (Fin m) r = S.map E := by
    ext w
    rw [ReedMuller.mem_code_iff, Submodule.mem_map]
    simp [S, E, mem_restrictTotalDegree, funext_iff, aeval_eq_eval]
  rw [hmap]
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj]
  change finrank F (restrictSupport F {s : Fin m →₀ ℕ | s.sum (fun _ e ↦ e) ≤ r}) = _
  rw [finrank_eq_card_basis (basisRestrictSupport F _)]
  calc
    _ = Fintype.card (Sym (Fin (m + 1)) r) := Fintype.card_congr e
    _ = _ := by
      rw [Sym.card_sym_eq_choose, Fintype.card_fin, show m + 1 + r - 1 = r + m by omega]
      exact Nat.choose_symm_add

private lemma factors (q m r : ℕ) (hq : 0 < q) :
    ((r + m).choose m : ℝ) / q ^ m =
      (∏ i ∈ range m, ((r : ℝ) + 1 + i) / q) / m.factorial := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.ascFactorial_eq_factorial_mul_choose r m)
  rw [Nat.ascFactorial_eq_prod_range] at h
  push_cast at h
  rw [prod_div_distrib, prod_const, card_range]
  field_simp
  linarith

/-- **Fixed-variable Reed–Muller parameters and finite rate bound.**
Let $F$ be a finite field with $q$ elements and let $m\ge1$, $0\le r<q$. Full-grid evaluation gives
length $N=q^m$, dimension $K=\binom{r+m}{m}$ and minimum distance $D=(q-r)q^{m-1}$. The rate $K/N$
is at least $((r+1)/q)^m/m!$. The alphabet grows with $N$; here $q$ is the $m$th root of $N$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§9.4, Example 9.4.8, p. 184; §9.5, Exercise 9.5, p. 185; The example illustrates fixed m and
relative distance one half; the exercise asks for rate at least (1−δ)^m/m! over an alphabet of
size N^(1/m). Here for arbitrary r<q the exact length, dimension and distance are q^m,
binom(r+m,m) and (q−r)q^(m−1), with a finite rate lower bound. -/
theorem parameters (m r : ℕ) (hm : 0 < m) (hr : r < Fintype.card F) :
    let q := Fintype.card F
    let C := ReedMuller.code F (Fin m) r
    Fintype.card (Fin m → F) = q ^ m ∧ finrank F C = (r + m).choose m ∧
      C.minDist = ((q - r) * q ^ (m - 1) : ℕ) ∧
      (((r : ℝ) + 1) / q) ^ m / m.factorial ≤ (finrank F C : ℝ) / q ^ m := by
  intro q C
  have hd := dimension m r hr
  refine ⟨by simp [q], hd, ?_, ?_⟩
  · cases m with
    | zero => omega
    | succ j => exact (ReedMuller.distance_bounds (F := F) j r).2 hr
  · rw [hd, factors q m r Fintype.card_pos]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ = ∏ _i ∈ range m, (((r : ℝ) + 1) / q) := by simp only [prod_const, card_range]
      _ ≤ _ := by
        apply prod_le_prod₀ (fun i _ ↦ by positivity)
        intro i _
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg i))
          (Nat.cast_nonneg q)

private lemma rounded_lt {q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ⌊(1 - δ) * q⌋₊ < q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply (Nat.floor_lt (mul_nonneg (sub_nonneg.mpr hδ.2.le) hq'.le)).mpr
  nlinarith [mul_pos hδ.1 hq']

/-- **Rounded design distance and rate.**
Fix $m\ge1$ and $0<\delta<1$. Over any finite field of size $q$, use order
$r=\lfloor(1-\delta)q\rfloor$. The full-grid Reed–Muller code has relative distance
$(q-r)/q\ge\delta$ and rate at least $(1-\delta)^m/m!$. The rounding need not give equality
in the distance target for an individual field.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§9.4, Example 9.4.8, p. 184; §9.5, Exercise 9.5, p. 185; The exercise asks for a
relative-distance and rate tradeoff at fixed variable count, and the example treats a
half-distance design. Here r=⌊(1−δ)q⌋ yields distance fraction at least δ and rate at least
(1−δ)^m/m! for each field; the rounded fraction need not equal δ. -/
theorem rounded (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) (hm : 0 < m)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let q := Fintype.card F
    let r := ⌊(1 - δ) * q⌋₊
    let C := ReedMuller.code F (Fin m) r
    (C.minDist.toNat : ℝ) / q ^ m = 1 - (r / q : ℝ) ∧ δ ≤ 1 - (r / q : ℝ) ∧
      (1 - δ) ^ m / m.factorial ≤ (finrank F C : ℝ) / q ^ m := by
  intro q r C
  have hq : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos (α := F)
  have hr : r < q := rounded_lt Fintype.card_pos hδ
  obtain ⟨_, _, hdist, hrate⟩ := parameters m r hm hr
  have hfl : (r : ℝ) ≤ (1 - δ) * q := Nat.floor_le (mul_nonneg (sub_nonneg.mpr hδ.2.le) hq.le)
  have hceil : 1 - δ ≤ ((r : ℝ) + 1) / q :=
    (le_div_iff₀ hq).mpr (Nat.lt_floor_add_one _).le
  refine ⟨?_, by linarith [(div_le_iff₀ hq).mpr hfl], ?_⟩
  · change ((ReedMuller.code F (Fin m) r).minDist.toNat : ℝ) / q ^ m = _
    rw [hdist, ENat.toNat_natCast, Nat.cast_mul, Nat.cast_sub hr.le, Nat.cast_pow]
    have he : (q : ℝ) ^ m = q ^ (m - 1) * (q : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [he]; field_simp; rfl
  · exact (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hδ.2.le) hceil m) (Nat.cast_nonneg _)).trans hrate

private lemma limit_factor (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun q : ℕ ↦ ((⌊x * q⌋₊ : ℝ) + 1 + i) / q) atTop (𝓝 x) := by
  have hup : Tendsto (fun q : ℕ ↦ x + ((1 : ℝ) + i) / q) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat ((1 : ℝ) + i))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ x) tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with q hq
    apply (le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).mpr
    linarith [Nat.lt_floor_add_one (x * q), Nat.cast_nonneg (α := ℝ) i]
  · filter_upwards [eventually_ge_atTop 1] with q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    apply (div_le_iff₀ hq').mpr
    rw [add_mul, div_mul_cancel₀ _ hq'.ne']
    linarith [Nat.floor_le (mul_nonneg hx hq'.le)]

/-- **Limits for the actual evaluation codes as alphabet size grows.**
Fix $m\ge1$ and $0<\delta<1$. Along any sequence of finite fields with orders $q_j$ tending
to infinity, use $r_j=\lfloor(1-\delta)q_j\rfloor$ on the full grid of length $q_j^m$.
Then the rate of the resulting codes tends to $(1-\delta)^m/m!$, and their relative minimum
distance tends to $\delta$. This does not give growing length over a fixed alphabet.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§9.2, Proposition 9.2.1, p. 175; §9.4, Example 9.4.8, p. 184; §9.5, Exercise 9.5, p. 185; the
book gives the dimension formula, illustrates growing fields at fixed m and asks for the rate
bound. Here along any field-size sequence tending to infinity the rounded codes have rate
tending to (1−δ)^m/m! and relative distance tending to δ. -/
theorem code_limits (K : ℕ → Type*) [∀ j, Field (K j)] [∀ j, Fintype (K j)]
    [∀ j, DecidableEq (K j)] (hq : Tendsto (fun j ↦ Fintype.card (K j)) atTop atTop)
    (m : ℕ) (hm : 0 < m) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let q := fun j ↦ Fintype.card (K j)
    let C := fun j ↦ ReedMuller.code (K j) (Fin m) ⌊(1 - δ) * q j⌋₊
    Tendsto (fun j ↦ (finrank (K j) (C j) : ℝ) / (q j) ^ m) atTop (𝓝 ((1 - δ) ^ m / m.factorial)) ∧
      Tendsto (fun j ↦ ((C j).minDist.toNat : ℝ) / (q j) ^ m) atTop (𝓝 δ) := by
  intro q C
  let x := 1 - δ
  have hx : 0 ≤ x := sub_nonneg.mpr hδ.2.le
  have hpos j : 0 < q j := Fintype.card_pos
  have hf (i : ℕ) := (limit_factor i hx).comp hq
  constructor
  · have hp := (tendsto_finsetProd (range m) (fun i _ ↦ hf i)).div_const (m.factorial : ℝ)
    simp only [prod_const, card_range] at hp
    apply hp.congr' (Eventually.of_forall fun j ↦ ?_)
    change _ = (finrank (K j) (ReedMuller.code (K j) (Fin m) ⌊x * q j⌋₊) : ℝ) / (q j) ^ m
    rw [dimension _ _ (rounded_lt (hpos j) hδ), factors _ _ _ (hpos j)]
    rfl
  · have hu := (hf 0).sub ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hq)
    have hr : Tendsto (fun j ↦ (⌊x * q j⌋₊ : ℝ) / (q j)) atTop (𝓝 x) := by
      simpa [Function.comp_def, add_div, sub_zero] using hu
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
    rw [show 1 - x = δ by dsimp [x]; ring] at hlim
    apply hlim.congr' (Eventually.of_forall fun j ↦ ?_)
    exact (rounded (K j) m hm hδ).1.symm

end Cslib.CodingTheory.FixedVariableReedMullerRate
