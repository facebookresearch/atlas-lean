/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import MathlibExt.Combinatorics.CanonicalLineEhrhart
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interlacing on the canonical line

The symmetric basis polynomial `pBasis d 0` interlaces `pBasis (d + 1) 0` and its positive
perturbations by positive multiples of `(2 * X + 1) * pBasis d 0` when $d \ge 1$.
For $d \ge 2$, the ordered root heights also give an arctangent equation for the largest height.
When $\sum_{i<d} \arctan((i + 1/2)/t) < \pi/2$, each rotated basis value
$(-i)^d\, b^d_j(-1/2 + it)$ with $j \le d$ has positive real part (`bBasis_rotated_re_pos`).

## References

* Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
  INTEGERS 25 (2025), Article A68, pp. 1–19, Section 2, Lemmas 4 and 5, and Theorem 3.
* Benjamin Braun and Mike Develin, *Ehrhart Polynomial Roots and Stanley's Non-negativity
  Theorem*, Contemporary Mathematics 452 (2008), pp. 67–78, Theorem 2.3, equation (2.2).
-/

namespace MetaMathlibExt

open Polynomial

@[expose] public noncomputable section

/-- **The basis polynomials $b^d_j$.** For natural numbers $d$ and $j$, $b^d_j$ is the complex
polynomial $b^d_j = \prod_{i=0}^{d-1} (X + d - j - i)$.

Integer constants are used before mapping to $\mathbb{C}$, avoiding any convention about rising
versus falling Pochhammer symbols.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of `bᵈⱼ`.
-/
public def bBasis (d j : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range d, (X + C (((d : ℤ) - (j : ℤ) - (i : ℤ) : ℤ) : ℂ))

private lemma bBasis_eval_nat (d j n : ℕ) (hj : j ≤ d) :
    (bBasis d j).eval (n : ℂ) = (d.factorial : ℂ) * ((d + n - j).choose d : ℂ) := by
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← descPochhammer_eval_eq_descFactorial ℂ, descPochhammer_eval_eq_prod_range]
  simp only [bBasis, eval_prod, eval_add, eval_X, eval_C, Int.cast_sub, Int.cast_natCast,
    Nat.cast_sub (show j ≤ d + n by omega), Nat.cast_add]
  apply Finset.prod_congr rfl
  intro i _
  ring

-- Recover the samples by multiplying the h-star series by the inverse of (1 - X)^(d + 1).
private lemma eval_nat_eq_sum_hStarCoeff_mul_choose (f : Polynomial ℂ) (n : ℕ) :
    f.eval (n : ℂ) = ∑ j ∈ Finset.range (n + 1),
      hStarCoeff f j * ((f.natDegree + n - j).choose f.natDegree : ℂ) := by
  let d := f.natDegree
  let F : PowerSeries ℂ := PowerSeries.mk fun k => f.eval (k : ℂ)
  let H := (1 - PowerSeries.X) ^ (d + 1) * F
  have hcoeff (j : ℕ) : PowerSeries.coeff j H = hStarCoeff f j := by
    have hpow : (1 - PowerSeries.X : PowerSeries ℂ) ^ (d + 1) =
        PowerSeries.rescale (-1) (((1 + X : Polynomial ℂ) ^ (d + 1)).toPowerSeries) := by
      simp [sub_eq_add_neg]
    simp only [H, hpow, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_rescale, Polynomial.coeff_coe, coeff_one_add_X_pow, F,
      PowerSeries.coeff_mk, hStarCoeff]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have hseries : F = H * PowerSeries.mk (fun k => ((d + k).choose d : ℂ)) := by
    dsimp only [H]
    rw [mul_comm _ (PowerSeries.mk _), ← mul_assoc,
      PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, one_mul]
  have h := congrArg (PowerSeries.coeff n) hseries
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [F, PowerSeries.coeff_mk, hcoeff] at h
  refine h.trans (Finset.sum_congr rfl ?_)
  intro j hj
  rw [Nat.add_sub_assoc (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

/-- **Expansion in the binomial basis.** Let $f$ be a complex polynomial of degree $d$, with
$d = 0$ for the zero polynomial. Write $h^*_j(f)$ for the coefficient of $t^j$ in
$(1-t)^{d+1}\sum_{n \ge 0} f(n)t^n$ and $b^d_j = \prod_{i=0}^{d-1}(X+d-j-i)$. Then
$f = \sum_{j=0}^d \frac{h^*_j(f)}{d!} b^d_j$. -/
public theorem eq_sum_hStarCoeff_mul_bBasis (f : Polynomial ℂ) :
    f = ∑ j ∈ Finset.range (f.natDegree + 1),
      C (hStarCoeff f j / (f.natDegree.factorial : ℂ)) * bBasis f.natDegree j := by
  let d := f.natDegree
  apply eq_of_natDegree_lt_card_of_eval_eq f _ (f := fun n : Fin (d + 1) => (n.val : ℂ))
  · exact fun _ _ h => Fin.ext (Nat.cast_injective h)
  · intro n
    rw [eval_nat_eq_sum_hStarCoeff_mul_choose, eval_finsetSum]
    -- Indices above n contribute zero, so extend the sample sum to the whole basis.
    refine (Finset.sum_subset (Finset.range_mono n.isLt) ?_).trans (Finset.sum_congr rfl ?_)
    · intro j hj hjn
      have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hnj : n.val < j := by simpa using hjn
      rw [Nat.choose_eq_zero_of_lt (show d + n.val - j < d by omega), Nat.cast_zero, mul_zero]
    · intro j hj
      have hfac : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
      rw [eval_mul, eval_C, bBasis_eval_nat d j n.val (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
        ← mul_assoc, div_mul_cancel₀ _ hfac]
  · rw [Fintype.card_fin]
    apply Nat.lt_succ_of_le
    refine max_le le_rfl (natDegree_sum_le_of_forall_le _ _ ?_)
    intro j _
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [bBasis, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C]
    simp [d]

/-- **Symmetric basis polynomials.** For natural numbers $d$ and $j$, let $b^d_j$ be the complex
polynomial $\prod_{i=0}^{d-1} (X + d - j - i)$. The polynomial $p^d_j$ is $b^d_j$ if $2j = d$, and
$b^d_j + b^d_{d-j}$ otherwise, where $d - j$ is truncated at $0$ (so $p^d_j = b^d_j + b^d_0$ when
$j > d$).

Statements that use $p^d_j$ assume $j \le d$, where the truncation plays no role.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of `pᵈⱼ`.
-/
public def pBasis (d j : ℕ) : Polynomial ℂ :=
  if 2 * j = d then bBasis d j else bBasis d j + bBasis d (d - j)

/-- **Interlacing lists.** Let $r$ be a binary relation on a type $\alpha$ and let $d \ge 0$.
A list $(a_1, \dots, a_d)$ interlaces a list $(b_1, \dots, b_{d+1})$ with respect to $r$ when
$b_1 \mathrel{r} a_1 \mathrel{r} b_2 \mathrel{r} \cdots \mathrel{r} a_d \mathrel{r} b_{d+1}$,
that is, $b_k \mathrel{r} a_k$ and $a_k \mathrel{r} b_{k+1}$ for $1 \le k \le d$. Two lists
interlace only when the second has exactly one more entry than the first; in particular the
empty list interlaces every one-element list.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of interlacing.
-/
public def ListInterlaces {α : Type*} (r : α → α → Prop) : List α → List α → Prop
  | [], [_] => True
  | a :: as, b :: b' :: bs => r b a ∧ r a b' ∧ ListInterlaces r as (b' :: bs)
  | _, _ => False

/-- **Interlacing on the canonical line.** A complex polynomial $f$ CL-interlaces a complex
polynomial $g$ when $f$ and $g$ are nonzero, $\deg g = \deg f + 1$, all roots of $f$ and of $g$
lie on the canonical line, and, writing $d = \deg f$ and listing the roots with multiplicity as
$a_1, \dots, a_d$ for $f$ and $b_1, \dots, b_{d+1}$ for $g$, each list sorted by increasing
imaginary part, they alternate:
$\operatorname{Im} b_1 \le \operatorname{Im} a_1 \le \operatorname{Im} b_2 \le \cdots \le
\operatorname{Im} a_d \le \operatorname{Im} b_{d+1}$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of CL-interlacing.
-/
public def CLInterlaces (f g : Polynomial ℂ) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree + 1 = g.natDegree ∧
    ∃ as bs : List ℂ,
      (as : Multiset ℂ) = f.roots ∧ (bs : Multiset ℂ) = g.roots ∧
        as.length = f.natDegree ∧ bs.length = g.natDegree ∧
        (∀ z ∈ as, z ∈ canonicalLine) ∧ (∀ z ∈ bs, z ∈ canonicalLine) ∧
        List.Pairwise (fun x y => x.im ≤ y.im) as ∧
        List.Pairwise (fun x y => x.im ≤ y.im) bs ∧
        ListInterlaces (fun x y => x.im ≤ y.im) as bs

namespace pBasis_zero_interlaces_perturbation

open Filter Real
open scoped Topology

private abbrev Width := Set.Ioi (0 : ℝ)

private def angle (a : Width) (t : ℝ) : ℝ := arctan (t / a) + π / 2

private def phase {n : ℕ} (a : Fin n → Width) (t : ℝ) : ℝ := ∑ i, angle (a i) t

private lemma phase_mono {n : ℕ} (a : Fin n → Width) (hn : 0 < n) : StrictMono (phase a) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro x y h
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  exact add_lt_add_left (arctan_strictMono (div_lt_div_of_pos_right h (a i).2)) _

-- The k-th root is at the unique height at which the phase is (k + 1/2)π.
private lemma exists_height {n : ℕ} (a : Fin n → Width) (k : Fin n) :
    ∃ t, phase a t = ((k.val : ℝ) + 1 / 2) * π := by
  have hbot : Tendsto (phase a) atBot (𝓝 (∑ _ : Fin n, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro i _
    have h := tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
    unfold angle
    simpa [Function.comp_def] using
      ((h.comp ((tendsto_div_const_atBot_of_pos (a i).2).2 tendsto_id)).add_const (π / 2))
  have htop : Tendsto (phase a) atTop (𝓝 (∑ _ : Fin n, π)) := by
    apply tendsto_finsetSum
    intro i _
    have h := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    unfold angle
    simpa [Function.comp_def, add_halves] using
      ((h.comp ((tendsto_div_const_atTop_of_pos (a i).2).2 tendsto_id)).add_const (π / 2))
  apply mem_range_of_exists_le_of_exists_ge
  · unfold phase angle
    fun_prop
  · refine (hbot.eventually_le_const ?_).exists
    simp only [Finset.sum_const_zero]
    positivity
  · refine (htop.eventually_const_le ?_).exists
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply mul_lt_mul_of_pos_right _ pi_pos
    have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    linarith

private def height {n : ℕ} (a : Fin n → Width) (k : Fin n) : ℝ := (exists_height a k).choose

private lemma phase_height {n : ℕ} (a : Fin n → Width) (k : Fin n) :
    phase a (height a k) = ((k.val : ℝ) + 1 / 2) * π := (exists_height a k).choose_spec

private lemma height_mono {n : ℕ} (a : Fin n → Width) : StrictMono (height a) := by
  intro i j hij
  apply (phase_mono a (Nat.zero_lt_of_lt i.isLt)).lt_iff_lt.mp
  rw [phase_height, phase_height]
  exact mul_lt_mul_of_pos_right (add_lt_add_left (by exact_mod_cast hij : (i.val : ℝ) < j.val) _)
    pi_pos

private def point (t : ℝ) : ℂ := ⟨-(1 / 2), t⟩

private def factors {n : ℕ} (a : Fin n → Width) (s : ℂ) : ℂ[X] :=
  ∏ i, (X + C (1 / 2 + s * ((a i : ℝ) : ℂ)))

private def paired {n : ℕ} (a : Fin n → Width) := factors a 1 + factors a (-1)

private lemma degree_paired {n : ℕ} (a : Fin n → Width) : (paired a).degree = n := by
  have monic (s : ℂ) : (factors a s).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
  have deg (s : ℂ) : (factors a s).degree = n := by
    rw [degree_eq_natDegree (monic s).ne_zero]
    unfold factors
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  rw [paired, degree_add_eq_of_leadingCoeff_add_ne_zero, deg, deg, max_self]
  rw [(monic _).leadingCoeff, (monic _).leadingCoeff]
  norm_num

-- The two linear factors at height t differ by a rotation through twice the angle.
private lemma rotate_factor (a : Width) (t : ℝ) :
    Complex.exp ((2 * (angle a t : ℂ)) * Complex.I) * (Complex.I * t - (a : ℝ)) =
      Complex.I * t + (a : ℝ) := by
  let u := arctan (t / a)
  have hs : sin u * (a : ℝ) = cos u * t := by
    have h := tan_arctan (t / a)
    rw [tan_eq_sin_div_cos] at h
    have h' := (div_eq_div_iff (cos_arctan_pos _).ne' a.2.ne').mp h
    simpa [u, mul_comm] using h'
  have rot : Complex.exp ((u : ℂ) * Complex.I) * ((a : ℝ) - Complex.I * t) =
      Complex.exp (-((u : ℂ) * Complex.I)) * ((a : ℝ) + Complex.I * t) := by
    apply Complex.ext <;>
      simp [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]
    linarith
  have hexp : 2 * (angle a t : ℂ) * Complex.I =
      (u : ℂ) * Complex.I + (u : ℂ) * Complex.I + (π : ℂ) * Complex.I := by
    simp only [angle, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat, u]
    ring
  rw [hexp, Complex.exp_add_pi_mul_I, Complex.exp_add]
  calc
    _ = Complex.exp ((u : ℂ) * Complex.I) *
        (Complex.exp ((u : ℂ) * Complex.I) * ((a : ℝ) - Complex.I * t)) := by ring
    _ = _ := by rw [rot, ← mul_assoc, ← Complex.exp_add]; simp [add_comm]

private lemma eval_factors {n : ℕ} (a : Fin n → Width) (t : ℝ) :
    (factors a 1).eval (point t) =
      Complex.exp (2 * (phase a t : ℂ) * Complex.I) * (factors a (-1)).eval (point t) := by
  have hp : point t = Complex.I * t - 1 / 2 := by
    apply Complex.ext <;> norm_num [point, Complex.mul_re, Complex.mul_im]
  have he : 2 * (phase a t : ℂ) * Complex.I =
      ∑ i, 2 * (angle (a i) t : ℂ) * Complex.I := by
    simp [phase, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum]
  rw [he, Complex.exp_sum]
  simp only [factors, eval_prod, eval_add, eval_X, eval_C, one_mul, neg_one_mul, hp,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  convert (rotate_factor (a i) t).symm using 1 <;> ring

private lemma eval_height {n : ℕ} (a : Fin n → Width) (k : Fin n) :
    (paired a).eval (point (height a k)) = 0 := by
  rw [paired, eval_add, eval_factors, phase_height]
  have he : 2 * ((((k.val : ℝ) + 1 / 2) * π : ℝ) : ℂ) * Complex.I =
      k.val * (2 * (π : ℂ) * Complex.I) + (π : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_add_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I]
  ring

private lemma interlaces_ofFn {α : Type*} (r : α → α → Prop) {n : ℕ}
    (f : Fin n → α) (g : Fin (n + 1) → α)
    (h : ∀ i, r (g i.castSucc) (f i) ∧ r (f i) (g i.succ)) :
    ListInterlaces r (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => simp [List.ofFn_succ, ListInterlaces]
  | succ n ih =>
    rw [List.ofFn_succ (f := f), List.ofFn_succ (f := g),
      List.ofFn_succ (f := fun i => g i.succ)]
    refine ⟨(h 0).1, (h 0).2, ?_⟩
    rw [← List.ofFn_succ (f := fun i => g i.succ)]
    exact ih _ _ (fun i => h i.succ)

private def rootList {n : ℕ} (a : Fin n → Width) := List.ofFn fun i => point (height a i)

private lemma roots_paired {n : ℕ} (a : Fin n → Width) :
    (rootList a : Multiset ℂ) = (paired a).roots := by
  let S : Finset ℂ := ⟨rootList a, List.nodup_ofFn.mpr fun i j h =>
    (height_mono a).injective (congrArg Complex.im h)⟩
  symm
  apply roots_eq_of_degree_eq_card (S := S)
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (show x ∈ rootList a from hx)
    exact eval_height a i
  · simp [S, rootList, degree_paired]

private lemma interlace_heights {n : ℕ} (a : Fin n → Width) (b : Width) :
    ListInterlaces (fun x y : ℂ => x.im ≤ y.im) (rootList a) (rootList (Fin.cons b a)) := by
  apply interlaces_ofFn
  intro i
  change height (Fin.cons b a) i.castSucc ≤ height a i ∧
    height a i ≤ height (Fin.cons b a) i.succ
  have hm := phase_mono (Fin.cons b a) (Nat.succ_pos n)
  have hadd (t : ℝ) : phase (Fin.cons b a) t = angle b t + phase a t := by
    simp [phase, Fin.sum_univ_succ]
  have hlo := neg_pi_div_two_lt_arctan (height a i / b)
  have hhi := arctan_lt_pi_div_two (height a i / b)
  constructor <;> apply hm.le_iff_le.mp <;>
    simp only [phase_height, hadd (height a i), Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
      Nat.cast_one, angle] <;> linarith

private lemma factors_cons {n : ℕ} (a : Fin n → Width) (b : Width) (s : ℂ) :
    factors (Fin.cons b a) s = (X + C (1 / 2 + s * (b : ℝ))) * factors a s := by
  simp [factors, Fin.prod_univ_succ]

private def halfWidth (d : ℕ) : Width := ⟨d + 1 / 2, show (0 : ℝ) < d + 1 / 2 by positivity⟩

private def widths : (d : ℕ) → Fin d → Width
  | 0 => Fin.elim0
  | d + 1 => Fin.cons (halfWidth d) (widths d)

private lemma base_factors (d : ℕ) :
    bBasis d 0 = factors (widths d) 1 ∧ bBasis d d = factors (widths d) (-1) := by
  induction d with
  | zero => simp [bBasis, factors]
  | succ d ih =>
    simp only [widths, factors_cons, ← ih.1, ← ih.2]
    constructor
    · rw [bBasis, Finset.prod_range_succ']
      simp only [bBasis, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul,
        add_sub_add_right_eq_sub, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
      rw [mul_comm]
      congr 2
      push_cast [halfWidth]
      apply congrArg C
      ring
    · rw [bBasis, Finset.prod_range_succ_comm]
      simp only [bBasis, sub_self, zero_sub, Int.cast_neg, Int.cast_natCast, neg_one_mul]
      congr 2
      push_cast [halfWidth]
      apply congrArg C
      ring

private lemma basis_eq_paired (d : ℕ) (hd : 0 < d) : pBasis d 0 = paired (widths d) := by
  simp [pBasis, hd.ne, base_factors, paired]

private lemma paired_interlaces {n : ℕ} (a : Fin n → Width) (b : Width) (c : ℂ) (hc : c ≠ 0) :
    CLInterlaces (paired a) (C c * paired (Fin.cons b a)) := by
  have deg {m : ℕ} (v : Fin m → Width) : (paired v).natDegree = m :=
    natDegree_eq_of_degree_eq_some (degree_paired v)
  have nz {m : ℕ} (v : Fin m → Width) : paired v ≠ 0 := by
    exact ne_zero_of_degree_gt (by rw [degree_paired]; exact WithBot.bot_lt_coe m)
  have line {m : ℕ} (v : Fin m → Width) : ∀ z ∈ rootList v, z ∈ canonicalLine :=
    List.forall_mem_ofFn_iff.mpr fun _ => rfl
  have sorted {m : ℕ} (v : Fin m → Width) :
      (rootList v).Pairwise (fun x y => x.im ≤ y.im) :=
    List.pairwise_ofFn.mpr fun _ _ hij => ((height_mono v) hij).le
  refine ⟨nz a, mul_ne_zero (C_ne_zero.mpr hc) (nz _), ?_, rootList a,
    rootList (Fin.cons b a), roots_paired a, ?_, ?_, ?_, line a, line _, sorted a, sorted _,
    interlace_heights a b⟩
  · simp only [natDegree_C_mul hc, deg]
  · rw [roots_C_mul _ hc, roots_paired]
  · simp [rootList, deg]
  · simp [rootList, deg, natDegree_C_mul hc]

private lemma phase_neg {n : ℕ} (a : Fin n → Width) (t : ℝ) :
    phase a (-t) = (n : ℝ) * π - phase a t := by
  unfold phase
  calc
    _ = ∑ i, (π - angle (a i) t) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [angle, neg_div, arctan_neg]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib]; simp [nsmul_eq_mul]

private lemma phase_add_arctan {n : ℕ} (a : Fin n → Width) {t : ℝ} (ht : 0 < t) :
    phase a t + (∑ i, arctan ((a i : ℝ) / t)) = (n : ℝ) * π := by
  rw [phase, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin n, π := by
      apply Finset.sum_congr rfl
      intro i _
      have h := arctan_inv_of_pos (div_pos ht (a i).2)
      rw [inv_div] at h
      dsimp [angle]
      linarith
    _ = _ := by simp [nsmul_eq_mul]

private lemma sum_arctan_widths (d : ℕ) (t : ℝ) :
    (∑ i, arctan ((widths d i : ℝ) / t)) =
      ∑ j ∈ Finset.range d, arctan (((j : ℝ) + 1 / 2) / t) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ, Finset.sum_range_succ, ← ih]
    simp only [widths, Fin.cons_zero, Fin.cons_succ, halfWidth]
    exact add_comm _ _

end pBasis_zero_interlaces_perturbation

/-- **Product expansion of $p^d_0$.** For $d > 0$, the symmetric basis polynomial $p^d_0$
is the sum of the two monic falling factorials starting at $X+d$ and $X$. -/
public theorem pBasis_zero_eq_falling_products (d : ℕ) (hd : 0 < d) :
    pBasis d 0 =
      (∏ j ∈ Finset.range d, (X + C (((d : ℤ) - j : ℤ) : ℂ))) +
        ∏ j ∈ Finset.range d, (X + C (((0 : ℤ) - j : ℤ) : ℂ)) := by
  simp [pBasis, bBasis, hd.ne]

open pBasis_zero_interlaces_perturbation Real in
/-- **Largest root height of $p^d_0$.** For $d \ge 2$, there is a positive height $t$ at which
$-1/2+it$ is a root of $p^d_0$, and every root has real part $-1/2$ and absolute imaginary part
at most $t$. The height satisfies $\sum_{j=0}^{d-1}\arctan((j+1/2)/t)=\pi/2$.

The phase equation is Braun and Develin's equation (2.2) for the model polynomial, whose roots
are those of $p^d_0$. -/
public theorem pBasis_zero_maximal_root_height (d : ℕ) (hd : 2 ≤ d) :
    ∃ t : ℝ, 0 < t ∧ (pBasis d 0).IsRoot ⟨-(1 / 2), t⟩ ∧
      (∑ j ∈ Finset.range d, arctan (((j : ℝ) + 1 / 2) / t)) = π / 2 ∧
      ∀ z : ℂ, (pBasis d 0).IsRoot z → z.re = -(1 / 2) ∧ |z.im| ≤ t := by
  have hd' : 0 < d := by omega
  rw [basis_eq_paired d hd']
  let k : Fin d := ⟨d - 1, by omega⟩
  let t := height (widths d) k
  have hk : (k.val : ℝ) + 1 = d := by
    have h : k.val + 1 = d := by dsimp [k]; omega
    exact_mod_cast h
  have hphase : phase (widths d) t = ((d : ℝ) - 1 / 2) * π := by
    dsimp only [t]
    rw [phase_height]
    congr 1
    linarith
  have ht : 0 < t := by
    apply (phase_mono (widths d) hd').lt_iff_lt.mp
    have hzero : phase (widths d) 0 = ((d : ℝ) / 2) * π := by
      simp [phase, angle, nsmul_eq_mul]
      ring
    rw [hzero, hphase]
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact mul_lt_mul_of_pos_right (by linarith) pi_pos
  refine ⟨t, ht, eval_height (widths d) k, ?_, ?_⟩
  · have h := phase_add_arctan (widths d) ht
    rw [hphase, sum_arctan_widths] at h
    linarith
  · intro z hz
    have hn : paired (widths d) ≠ 0 :=
      ne_zero_of_degree_gt (by rw [degree_paired]; exact WithBot.bot_lt_coe d)
    have hm := (mem_roots hn).mpr hz
    rw [← roots_paired] at hm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (show z ∈ rootList (widths d) from hm)
    refine ⟨rfl, abs_le.mpr ⟨?_, (height_mono (widths d)).monotone ?_⟩⟩
    · change -t ≤ height (widths d) i
      apply (phase_mono (widths d) hd').le_iff_le.mp
      rw [phase_neg, hphase, phase_height]
      have hi := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) pi_pos.le
      linarith
    · change i.val ≤ d - 1
      omega

open pBasis_zero_interlaces_perturbation in
/-- **$p^d_0$ CL-interlaces $p^{d+1}_0$.** For every natural number $d \ge 1$, the symmetric
basis polynomial $p^d_0$ CL-interlaces $p^{d+1}_0$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Lemma 4.
-/
public theorem pBasis_zero_interlaces_succ (d : ℕ) (hd : 0 < d) :
    CLInterlaces (pBasis d 0) (pBasis (d + 1) 0) := by
  rw [basis_eq_paired d hd, basis_eq_paired (d + 1) (Nat.succ_pos d)]
  simpa only [widths, C_1, one_mul] using
    paired_interlaces (widths d) (halfWidth d) 1 one_ne_zero

open pBasis_zero_interlaces_perturbation in
/-- **CL-interlacing of $p^d_0$ with a perturbation of $p^{d+1}_0$.** For every natural number
$d \ge 1$ and every real number $w > 0$, the symmetric basis polynomial $p^d_0$ CL-interlaces
the polynomial $p^{d+1}_0 + w \, (2X + 1) \, p^d_0$.

The orientation follows the numbered statement in the INTEGERS version; the arXiv wording
differs.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Lemma 5.
-/
public theorem pBasis_zero_interlaces_perturbation (d : ℕ) (hd : 0 < d)
    (w : ℝ) (hw : 0 < w) :
    CLInterlaces (pBasis d 0)
      (pBasis (d + 1) 0 + C (w : ℂ) * (2 * X + 1) * pBasis d 0) := by
  let c : ℝ := 1 + 2 * w
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  let b : Width := ⟨(halfWidth d : ℝ) / c, div_pos (halfWidth d).2 hc⟩
  rw [basis_eq_paired d hd, basis_eq_paired (d + 1) (by omega)]
  have scale (s : ℂ) :
      X + C (1 / 2 + s * (halfWidth d : ℝ)) + C (w : ℂ) * (2 * X + 1) =
        C (c : ℂ) * (X + C (1 / 2 + s * (b : ℝ))) := by
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_X, eval_C, eval_mul, eval_ofNat, eval_one]
    change _ = (c : ℂ) * (x + (1 / 2 + s * (((halfWidth d : ℝ) / c : ℝ) : ℂ)))
    rw [Complex.ofReal_div]
    field_simp
    push_cast [c]
    ring
  convert paired_interlaces (widths d) b (c : ℂ) hc' using 1
  unfold paired
  simp only [widths, factors_cons]
  linear_combination (factors (widths d) 1) * scale 1 + (factors (widths d) (-1)) * scale (-1)

private theorem rotated_product_re_pos (d : ℕ) (a : ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (hphase : |∑ i ∈ Finset.range d, Real.arctan (a i / t)| < Real.pi / 2) :
    0 < (∏ i ∈ Finset.range d, ((t : ℂ) - (a i : ℂ) * Complex.I)).re := by
  let u (i : ℕ) : ℝ := Real.arctan (a i / t)
  let r (i : ℕ) : ℝ := t / Real.cos (u i)
  have hr (i : ℕ) : 0 < r i := div_pos ht (Real.cos_arctan_pos _)
  have hf (i : ℕ) : (t : ℂ) - (a i : ℂ) * Complex.I =
      (r i : ℂ) * Complex.exp (-(u i : ℂ) * Complex.I) := by
    have htan := Real.tan_arctan (a i / t)
    rw [Real.tan_eq_sin_div_cos] at htan
    have hsin : t * Real.sin (u i) = a i * Real.cos (u i) := by
      simpa only [mul_comm, u] using (div_eq_div_iff (Real.cos_arctan_pos _).ne' ht.ne').mp htan
    have hcos : Real.cos (u i) ≠ 0 := (Real.cos_arctan_pos _).ne'
    apply Complex.ext <;>
      simp [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]
    · dsimp only [r]
      field_simp [hcos]
    · dsimp only [r]
      field_simp [hcos]
      linarith
  simp_rw [hf]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  have hs : (∑ i ∈ Finset.range d, -(u i : ℂ) * Complex.I) =
      -((∑ i ∈ Finset.range d, u i : ℝ) : ℂ) * Complex.I := by
    simp [Finset.sum_mul, Complex.ofReal_sum]
  rw [hs, ← Complex.ofReal_prod]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.exp_re, Complex.mul_im,
    Complex.neg_re, Complex.ofReal_im, neg_zero, Complex.I_re, mul_zero,
    Complex.neg_im, Complex.I_im, mul_one, add_zero,
    sub_zero, Real.exp_zero, one_mul, Real.cos_neg, zero_mul]
  exact mul_pos (Finset.prod_pos (fun i _ => hr i))
    (Real.cos_pos_of_mem_Ioo (abs_lt.mp hphase))

/-- **Rotated basis polynomials on the canonical line.** Let $j \le d$ and $t > 0$ with
$\sum_{i=0}^{d-1} \arctan((i + 1/2)/t) < \pi/2$. Then $(-i)^d\, b^d_j(-1/2 + it)$ has positive
real part. -/
theorem bBasis_rotated_re_pos (d j : ℕ) (hj : j ≤ d) (t : ℝ) (ht : 0 < t)
    (hphase : (∑ i ∈ Finset.range d, Real.arctan (((i : ℝ) + 1 / 2) / t)) <
      Real.pi / 2) :
    0 < ((-Complex.I) ^ d * (bBasis d j).eval ⟨-(1 / 2), t⟩).re := by
  let a (i : ℕ) : ℝ := (d : ℝ) - j - i - 1 / 2
  have hjR : (j : ℝ) ≤ d := by exact_mod_cast hj
  have hupper : (∑ i ∈ Finset.range d, Real.arctan (a i / t)) ≤
      ∑ i ∈ Finset.range d, Real.arctan (((i : ℝ) + 1 / 2) / t) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_le_sum
    intro i hi
    apply Real.arctan_strictMono.monotone
    apply (div_le_div_iff_of_pos_right ht).mpr
    have hi' : i < d := Finset.mem_range.mp hi
    dsimp only [a]
    rw [Nat.cast_sub (by omega : i ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hlower : -(∑ i ∈ Finset.range d, Real.arctan (((i : ℝ) + 1 / 2) / t)) ≤
      ∑ i ∈ Finset.range d, Real.arctan (a i / t) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Real.arctan_neg, ← neg_div]
    apply Real.arctan_strictMono.monotone
    apply (div_le_div_iff_of_pos_right ht).mpr
    dsimp only [a]
    linarith
  have hprod : (-Complex.I) ^ d * (bBasis d j).eval ⟨-(1 / 2), t⟩ =
      ∏ i ∈ Finset.range d, ((t : ℂ) - (a i : ℂ) * Complex.I) := by
    simp only [bBasis, eval_prod, eval_add, eval_X, eval_C]
    have hc : (∏ _ ∈ Finset.range d, (-Complex.I)) = (-Complex.I) ^ d := by simp
    rw [← hc, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    apply Complex.ext <;>
      simp [a, Complex.mul_re, Complex.mul_im]; ring
  rw [hprod]
  apply rotated_product_re_pos d a t ht
  rw [abs_lt]
  constructor <;> linarith

end
end MetaMathlibExt
