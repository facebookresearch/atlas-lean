/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import Mathlib.RingTheory.PowerSeries.Derivative
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount

/-!
# Generalized Eulerian polynomials at minus one

The odd coefficients vanish and the signed even coefficients enumerate derangements
with half as many excedances as points and no double excedances.

The successive derivatives of the generating series enumerate permutations by insertion of a
new least element. Using one color gives the permutation expansion. Using two colors gives a
unique coloring of each permutation without double excedances, and hence the gamma expansion.
At minus one, the first is the signed excedance sum, and only the middle term of the second
survives.
-/

namespace MetaMathlibExt

open PowerSeries

@[expose] public section

/-- **Number of double excedances.** For a permutation $w$ of $\{0, 1, \dots, n-1\}$, a double
excedance of $w$ is a point $i$ with $w^{-1}(i) < i < w(i)$, and $\mathrm{dexc}(w)$ is the
number of double excedances of $w$.

Source: Pasquale Petrullo and Domenico Senato, *Generalized Eulerian Polynomials with a
Nonnegative Gamma Vector*, Journal of Integer Sequences 27 (2024), Article 24.1.5, Section 4. -/
def doubleExcedanceCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i ↦ w⁻¹ i < i ∧ i < w i).card

/-- **The identity has no double excedances.** For every $n$, the identity permutation of
$\{0, 1, \dots, n-1\}$ has no double excedances.

Source: Pasquale Petrullo and Domenico Senato, *Generalized Eulerian Polynomials with a
Nonnegative Gamma Vector*, Journal of Integer Sequences 27 (2024), Article 24.1.5, Section 4. -/
theorem doubleExcedanceCount_one (n : ℕ) :
    doubleExcedanceCount (1 : Equiv.Perm (Fin n)) = 0 := by
  simp [doubleExcedanceCount]

/-- **Generating function of the generalized Eulerian polynomials.** For rational numbers
$q$, $t$, $x$, $y$ with $x \ne y$, this is the formal power series in $z$ over $\mathbb{Q}$
$$\mathcal{P}(q, t; x, y; z) = \left(\frac{x - y}{x e^{yz} - y e^{xz}}\right)^q e^{(x+y)qtz}.$$
Here the base has constant term $1$, and its $q$-th power is the binomial series
$(1 + u)^q = \sum_{n \ge 0} \binom{q}{n} u^n$ with $u$ the base minus $1$. For $x = y$ the
denominator is zero and the formula above does not apply.

Source: Pasquale Petrullo and Domenico Senato, *Generalized Eulerian Polynomials with a
Nonnegative Gamma Vector*, Journal of Integer Sequences 27 (2024), Article 24.1.5,
Equation (2). -/
noncomputable def generalizedEulerianSeries (q t x y : ℚ) : PowerSeries ℚ :=
  (binomialSeries ℚ q).subst
      (C (x - y) * (C x * rescale y (exp ℚ) - C y * rescale x (exp ℚ))⁻¹ - 1) *
    rescale ((x + y) * q * t) (exp ℚ)

/-- **Generalized Eulerian polynomials.** For rational numbers $q, t, x, y$ and $n \ge 0$, the
generalized Eulerian polynomial $P_n(q, t; x, y)$ is $n!$ times the coefficient of $z^n$ in the
formal power series over $\mathbb{Q}$
$$\mathcal{P}(q, t; x, y; z) = \left(\frac{x - y}{x e^{yz} - y e^{xz}}\right)^q e^{(x + y) q t z},$$
where the $q$-th power is the binomial series $(1 + u)^q = \sum_{k \ge 0} \binom{q}{k} u^k$
applied to $u = \frac{x - y}{x e^{yz} - y e^{xz}} - 1$. When $x \ne y$ the quotient has constant
term $1$, so $u$ has constant term $0$; for $x = y$ the formula is degenerate and the value of
$P_n$ is a formal convention.

Source: Pasquale Petrullo and Domenico Senato, *Generalized Eulerian Polynomials with a
Nonnegative Gamma Vector*, Journal of Integer Sequences 27 (2024), Article 24.1.5,
Equation (3). -/
noncomputable def generalizedEulerianP (q t x y : ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * coeff n (generalizedEulerianSeries q t x y)

/-- **Generalized Eulerian polynomials with zero cycle weight.** For all rational numbers
$t, x, y$ and every $n \ge 0$, the generalized Eulerian polynomial satisfies
$P_0(0, t; x, y) = 1$ and $P_n(0, t; x, y) = 0$ for $n \ge 1$.

Indeed, for $q = 0$ the generating function of the polynomials $P_n(0, t; x, y)$ is $1$.

Source: Pasquale Petrullo and Domenico Senato, *Generalized Eulerian Polynomials with a
Nonnegative Gamma Vector*, Journal of Integer Sequences 27 (2024), Article 24.1.5,
Equation (2). -/
theorem generalizedEulerianP_zero_left (t x y : ℚ) (n : ℕ) :
    generalizedEulerianP 0 t x y n = if n = 0 then 1 else 0 := by
  have hb : binomialSeries ℚ (0 : ℚ) = 1 := by
    simp
  have hs : ∀ u : PowerSeries ℚ, (1 : PowerSeries ℚ).subst u = 1 := by
    intro u
    ext n
    simp [PowerSeries.subst, MvPowerSeries.subst, MvPowerSeries.eval₂]
  unfold generalizedEulerianP generalizedEulerianSeries
  rw [hb, hs, mul_zero, zero_mul, rescale_zero_apply]
  rcases n with _ | n <;> simp [coeff_one]

namespace generalizedEulerianP_eq_sum_perm

private abbrev Series := PowerSeries ℚ

private lemma deriv_binomial (q : ℚ) :
    derivative (binomialSeries ℚ q) = C q * binomialSeries ℚ (q - 1) := by
  ext n
  have h := Ring.choose_smul_choose q (n := n + 1) (k := 1) (by omega)
  simpa [coeff_derivative, coeff_C_mul, Ring.choose_one_right, nsmul_eq_mul, mul_comm] using h

private lemma const_binomial_subst (q : ℚ) {u : Series} (hu : constantCoeff u = 1) :
    constantCoeff ((binomialSeries ℚ q).subst (u - 1)) = 1 := by
  change MvPowerSeries.constantCoeff _ = _
  rw [constantCoeff_subst_of_constantCoeff_zero]
  · simp
  · change constantCoeff (u - 1) = 0
    simp [hu]

private lemma deriv_binomial_subst (q : ℚ) {u s : Series} (hu : HasSubst (u - 1))
    (hd : derivative u = u * s) :
    derivative ((binomialSeries ℚ q).subst (u - 1)) =
      C q * s * (binomialSeries ℚ q).subst (u - 1) := by
  have h : binomialSeries ℚ q = binomialSeries ℚ (q - 1) * (1 + X) := by
    convert binomialSeries_add (A := ℚ) (q - 1) 1 using 1
    · rw [sub_add_cancel]
    · rw [← Nat.cast_one (R := ℚ), binomialSeries_nat, pow_one]
  have hs : ((1 + X : Series).subst (u - 1) : Series) = u := by
    rw [← coe_substAlgHom hu, map_add, map_one, substAlgHom_X]
    ring
  rw [derivative_subst hu, deriv_binomial, subst_mul hu, subst_C,
    map_sub, derivative_one, sub_zero, hd]
  conv_rhs => rw [h, subst_mul hu, hs]
  change C q * _ * _ = _
  ring

-- Insert the new least element either as a fixed point or in one of the old edges.
-- Colors allow the same product rule to give both the permutation and the gamma expansion.
private structure Kernel (α : Type) where
  up : α → α → Series
  flat : α → α → Series
  down : α → α → Series

private def Kernel.edge {α : Type} (K : Kernel α) {n : ℕ} (i j : Fin n) (a b : α) :=
  if i < j then K.up a b else if i = j then K.flat a b else K.down a b

private noncomputable def Kernel.factor {α : Type} (K : Kernel α) {n : ℕ}
    (w : Equiv.Perm (Fin n)) (c : Fin n → α) (i : Fin n) :=
  K.edge i (w i) (c i) (c (w i))

private noncomputable def Kernel.weight {α : Type} (K : Kernel α) (q : ℚ) {n : ℕ}
    (w : Equiv.Perm (Fin n)) (c : Fin n → α) : Series :=
  C (q ^ cycleQuotientCount w) * ∏ i, K.factor w c i

private lemma fixed_insert {α : Type} (K : Kernel α) (q : ℚ) {n : ℕ}
    (w : Equiv.Perm (Fin n)) (c : Fin n → α) (b : α) :
    K.weight q (Equiv.Perm.decomposeFin.symm (0, w)) (Fin.cons b c) =
      C q * K.flat b b * K.weight q w c := by
  simp [Kernel.weight, cycleQuotientCount_decomposeFin_zero, pow_succ, Fin.prod_univ_succ,
    Kernel.factor, Kernel.edge]
  ring

private lemma split_insert {α : Type} (K : Kernel α) (q : ℚ) {n : ℕ}
    (w : Equiv.Perm (Fin n)) (c : Fin n → α) (b : α) (i : Fin n) :
    K.weight q (Equiv.Perm.decomposeFin.symm ((w i).succ, w)) (Fin.cons b c) =
      C (q ^ cycleQuotientCount w) * (K.down (c i) b * K.up b (c (w i))) *
        ∏ j ∈ Finset.univ.erase i, K.factor w c j := by
  unfold Kernel.weight
  rw [cycleQuotientCount_decomposeFin_succ, Fin.prod_univ_succ,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have he (j : Fin n) (hj : j ≠ i) : (Equiv.Perm.decomposeFin.symm ((w i).succ, w)) j.succ =
      (w j).succ := by
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_apply_of_ne_of_ne]
    · exact Fin.succ_ne_zero _
    · exact fun h => hj (w.injective (Fin.succ_injective _ h))
  have hp : (∏ j ∈ Finset.univ.erase i,
      K.factor (Equiv.Perm.decomposeFin.symm ((w i).succ, w)) (Fin.cons b c) j.succ) =
      ∏ j ∈ Finset.univ.erase i, K.factor w c j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Kernel.factor, he j (Finset.ne_of_mem_erase hj), Kernel.edge]
  rw [hp]
  simp [Kernel.factor, Kernel.edge]
  ring

private lemma deriv_prod {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Series) :
    derivative (∏ i ∈ s, f i) = ∑ i ∈ s, derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, Finset.sum_insert ha, ih,
      Finset.erase_insert ha]
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.erase_insert_of_ne (show a ≠ i from fun h => ha (h.symm ▸ hi)),
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

-- Splitting an edge replaces it by a fall followed by a rise. Summing over the
-- color of the new vertex gives the derivative of the original edge weight.
private lemma insert_sum {α : Type} [Fintype α] (K : Kernel α)
    (hd : ∀ {m : ℕ} (i j : Fin m) a b,
      derivative (K.edge i j a b) = ∑ v, K.down a v * K.up v b)
    (q : ℚ) {n : ℕ} (w : Equiv.Perm (Fin n)) (c : Fin n → α) :
    ∑ p : Fin (n + 1), ∑ b : α,
        K.weight q (Equiv.Perm.decomposeFin.symm (p, w)) (Fin.cons b c) =
      C q * (∑ b, K.flat b b) * K.weight q w c + derivative (K.weight q w c) := by
  rw [Fin.sum_univ_succ]
  congr 1
  · simp_rw [fixed_insert]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  · rw [← Equiv.sum_comp w (fun j => ∑ b : α,
      K.weight q (Equiv.Perm.decomposeFin.symm (j.succ, w)) (Fin.cons b c))]
    simp_rw [split_insert]
    simp only [Kernel.weight, Derivation.leibniz, derivative_C, smul_eq_mul, mul_zero,
      add_zero, deriv_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show derivative (K.factor w c i) = _ from hd i (w i) _ _, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private lemma expand_derivatives {α : Type} [Fintype α] (K : Kernel α) (q : ℚ) (g : Series)
    (hg : derivative g = C q * (∑ b, K.flat b b) * g)
    (hd : ∀ {m : ℕ} (i j : Fin m) a b,
      derivative (K.edge i j a b) = ∑ v, K.down a v * K.up v b) (n : ℕ) :
    derivative^[n] g = g * ∑ w : Equiv.Perm (Fin n), ∑ c, K.weight q w c := by
  classical
  induction n with
  | zero =>
    have hc : cycleQuotientCount (1 : Equiv.Perm (Fin 0)) = 0 := by
      simp [cycleQuotientCount_eq]
    simp [Kernel.weight, Finset.univ_unique, hc, Subsingleton.elim (default : Equiv.Perm (Fin 0)) 1]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hg]
    simp only [smul_eq_mul, map_sum]
    have splitColors (v : Equiv.Perm (Fin (n + 1))) :
        ∑ c, K.weight q v c = ∑ c : Fin n → α, ∑ b : α, K.weight q v (Fin.cons b c) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp (K.weight q v),
        Fintype.sum_prod_type_right]
      rfl
    conv_rhs =>
      rw [← Equiv.Perm.decomposeFin.symm.sum_comp
        (fun w : Equiv.Perm (Fin (n + 1)) => ∑ c, K.weight q w c), Fintype.sum_prod_type_right]
    simp_rw [splitColors]
    have hs (w : Equiv.Perm (Fin n)) :
        ∑ p : Fin (n + 1), ∑ c : Fin n → α, ∑ b : α,
            K.weight q (Equiv.Perm.decomposeFin.symm (p, w)) (Fin.cons b c) =
          ∑ c, (C q * (∑ b, K.flat b b) * K.weight q w c + derivative (K.weight q w c)) := by
      rw [Finset.sum_comm]
      simp_rw [insert_sum K hd]
    simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

private noncomputable def expAt (a : ℚ) : Series := rescale a (exp ℚ)

private lemma const_expAt (a : ℚ) : constantCoeff (expAt a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, expAt, coeff_rescale]
  simp

private lemma deriv_expAt (a : ℚ) : derivative (expAt a) = C a * expAt a := by
  ext n
  have h := congrArg (coeff n) (derivative_exp ℚ)
  rw [coeff_derivative] at h
  simp only [expAt, coeff_derivative, coeff_rescale, coeff_C_mul, pow_succ]
  linear_combination a ^ n * a * h

private noncomputable def den (x y : ℚ) : Series := C x * expAt y - C y * expAt x

private noncomputable def base (x y : ℚ) : Series := C (x - y) * (den x y)⁻¹

private noncomputable def slope (x y : ℚ) : Series := -derivative (den x y) * (den x y)⁻¹

private lemma const_den (x y : ℚ) : constantCoeff (den x y) = x - y := by
  simp [den, const_expAt]

private lemma const_base {x y : ℚ} (hxy : x ≠ y) : constantCoeff (base x y) = 1 := by
  simp [base, constantCoeff_inv, const_den, sub_ne_zero.mpr hxy]

private lemma deriv_den (x y : ℚ) : derivative (den x y) = C (x * y) * (expAt y - expAt x) := by
  simp only [den, map_sub, Derivation.leibniz, derivative_C, smul_eq_mul,
    deriv_expAt, map_mul]
  ring

private lemma const_slope (x y : ℚ) : constantCoeff (slope x y) = 0 := by
  simp [slope, deriv_den, const_expAt]

-- Differentiating −den′/den uses the second-order equation for the two exponentials.
private lemma deriv_slope {x y : ℚ} (hxy : x ≠ y) :
    derivative (slope x y) = (slope x y + C y) * (slope x y + C x) := by
  have hd : derivative (derivative (den x y)) =
      C (x + y) * derivative (den x y) - C (x * y) * den x y := by
    rw [deriv_den, den]
    simp only [map_sub, Derivation.leibniz, derivative_C, smul_eq_mul, deriv_expAt,
      map_add, map_mul]
    ring
  have hu := PowerSeries.mul_inv_cancel (den x y) (by rw [const_den]; exact sub_ne_zero.mpr hxy)
  simp only [slope, Derivation.leibniz, map_neg, derivative_inv', hd, smul_eq_mul, map_add, map_mul]
  linear_combination C x * C y * hu

private lemma deriv_base (x y : ℚ) : derivative (base x y) = base x y * slope x y := by
  simp only [base, slope, Derivation.leibniz, derivative_C, derivative_inv', smul_eq_mul]
  ring

private lemma const_series (q t : ℚ) {x y : ℚ} (hxy : x ≠ y) :
    constantCoeff (generalizedEulerianSeries q t x y) = 1 := by
  change constantCoeff ((binomialSeries ℚ q).subst (base x y - 1) * expAt ((x + y) * q * t)) = 1
  rw [map_mul, const_expAt, mul_one]
  exact const_binomial_subst q (const_base hxy)

private lemma deriv_series (q t : ℚ) {x y : ℚ} (hxy : x ≠ y) :
    derivative (generalizedEulerianSeries q t x y) =
      C q * (slope x y + C ((x + y) * t)) * generalizedEulerianSeries q t x y := by
  have hs : HasSubst (base x y - 1) := HasSubst.of_constantCoeff_zero' (by simp [const_base hxy])
  have hb := deriv_binomial_subst q hs (deriv_base x y)
  change derivative ((binomialSeries ℚ q).subst (base x y - 1) * expAt ((x + y) * q * t)) =
    _ * _ * ((binomialSeries ℚ q).subst (base x y - 1) * expAt ((x + y) * q * t))
  simp only [Derivation.leibniz, smul_eq_mul, hb, deriv_expAt, map_mul]
  ring

-- Splitting an edge inserts a fall and a rise. At z = 0 the slope vanishes, leaving
-- the weights x, (x + y)t and y for a rise, a fixed point and a fall, respectively.
private noncomputable def kernel (t x y : ℚ) : Kernel Unit where
  up _ _ := slope x y + C x
  flat _ _ := slope x y + C ((x + y) * t)
  down _ _ := slope x y + C y

private lemma card_falls {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun i ↦ w i < i).card = excedanceCount n w⁻¹ := by
  rw [excedanceCount, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (w.subtypeEquiv fun i ↦ by simp)

private lemma const_weight (q t x y : ℚ) {n : ℕ} (w : Equiv.Perm (Fin n)) :
    constantCoeff ((kernel t x y).weight q w fun _ ↦ ()) =
      q ^ cycleQuotientCount w * t ^ Fintype.card (Function.fixedPoints w) *
        x ^ excedanceCount n w * y ^ excedanceCount n w⁻¹ *
        (x + y) ^ Fintype.card (Function.fixedPoints w) := by
  rw [Kernel.weight, map_mul, constantCoeff_C, map_prod]
  have h (i : Fin n) : constantCoeff ((kernel t x y).factor w (fun _ ↦ ()) i) =
      (if i < w i then x else 1) * (if w i < i then y else 1) *
        (if w i = i then (x + y) * t else 1) := by
    rcases lt_trichotomy i (w i) with hi | hi | hi
    · simp [Kernel.factor, Kernel.edge, kernel, hi, hi.ne', hi.not_gt, const_slope]
    · simp [Kernel.factor, Kernel.edge, kernel, ← hi, const_slope]
    · simp [Kernel.factor, Kernel.edge, kernel, hi, hi.ne, hi.ne', hi.not_gt, const_slope]
  have hfix : (Finset.univ.filter fun i ↦ w i = i).card = Fintype.card (Function.fixedPoints w) :=
    (Fintype.card_subtype fun i ↦ w i = i).symm
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  rw [card_falls, hfix, mul_pow]
  change q ^ _ * (x ^ excedanceCount n w * y ^ _ * _) = _
  ring

private lemma coefficient (q t : ℚ) {x y : ℚ} (hxy : x ≠ y) (n : ℕ) :
    generalizedEulerianP q t x y n =
      ∑ w : Equiv.Perm (Fin n), constantCoeff ((kernel t x y).weight q w fun _ ↦ ()) := by
  rw [generalizedEulerianP, ← constantCoeff_iterate_derivative,
    expand_derivatives (kernel t x y) q (generalizedEulerianSeries q t x y)]
  · simp [const_series q t hxy, map_sum]
  · simpa [kernel] using deriv_series q t hxy
  · intro m i j a b
    simp only [Kernel.edge]
    split_ifs <;> simp [kernel, deriv_slope hxy]

end generalizedEulerianP_eq_sum_perm

/-- **Permutation expansion of the generalized Eulerian polynomials.** Let $P_n(q, t; x, y)$ be
the generalized Eulerian polynomial and let $S_n$ be the set of permutations of
$\{0, 1, \dots, n-1\}$. For $w \in S_n$ write $\mathrm{cyc}(w)$ for the number of cycles of $w$
(fixed points counted as cycles), $\mathrm{fix}(w)$ for the number of fixed points of $w$, and
$\mathrm{exc}(w)$ for the number of excedances of $w$, the points $i$ with $w(i) > i$. Then for
all rational numbers $q, t, x, y$ with $x \ne y$ and every $n \ge 0$,
$$
P_n(q, t; x, y) = \sum_{w \in S_n} q^{\mathrm{cyc}(w)} t^{\mathrm{fix}(w)} x^{\mathrm{exc}(w)}
y^{\mathrm{exc}(w^{-1})} (x + y)^{\mathrm{fix}(w)}.
$$

Source: Pasquale Petrullo and Domenico Senato, *Generalized Eulerian Polynomials with a
Nonnegative Gamma Vector*, Journal of Integer Sequences 27 (2024), Article 24.1.5, Theorem 2
(`jis-2024-24.1.5-thm-2`). -/
public theorem generalizedEulerianP_eq_sum_perm (q t x y : ℚ) (hxy : x ≠ y) (n : ℕ) :
    generalizedEulerianP q t x y n =
      ∑ w : Equiv.Perm (Fin n),
        q ^ cycleQuotientCount w * t ^ Fintype.card (Function.fixedPoints w) *
          x ^ excedanceCount n w * y ^ excedanceCount n w⁻¹ *
          (x + y) ^ Fintype.card (Function.fixedPoints w) := by
  rw [generalizedEulerianP_eq_sum_perm.coefficient q t hxy n]
  exact Finset.sum_congr rfl fun w _ ↦ generalizedEulerianP_eq_sum_perm.const_weight q t x y w

namespace generalizedEulerianP_gamma_eq

open generalizedEulerianP_eq_sum_perm

-- A point is colored true when it is fixed or entered by a rise, and false when it is entered
-- by a fall. At z = 0 a rise must leave a point entered by a fall, with weight xy, so double
-- excedances get weight zero; a fall has weight 1 from a peak and x + y otherwise.
-- Since the slope s satisfies s' = (s + x)(s + y), each entry differentiates to a fall into
-- the new point followed by a rise out of it; this needs the double excedance and double
-- descent weights only to add up to x + y.
private noncomputable def kernel (t x y : ℚ) : Kernel Bool where
  up a b := if b then (if a then slope x y else C (x + y) * slope x y + C (x * y)) else 0
  flat a b := if b then (if a then slope x y + C ((x + y) * t) else C (x + y) * slope x y)
    else 0
  down a b := if b then (if a then slope x y else C (x + y) * slope x y)
    else if a then 1 else C (x + y)

private lemma coefficient (q t : ℚ) {x y : ℚ} (hxy : x ≠ y) (n : ℕ) :
    generalizedEulerianP q t x y n =
      ∑ w : Equiv.Perm (Fin n), ∑ c, constantCoeff ((kernel t x y).weight q w c) := by
  rw [generalizedEulerianP, ← constantCoeff_iterate_derivative,
    expand_derivatives (kernel t x y) q (generalizedEulerianSeries q t x y)]
  · simp [const_series q t hxy, map_sum]
  · simpa [kernel] using deriv_series q t hxy
  · intro m i j a b
    simp only [Kernel.edge]
    split_ifs <;> cases a <;> cases b <;>
      simp [kernel, generalizedEulerianP_eq_sum_perm.deriv_slope hxy] <;> ring

private abbrev Valid {n : ℕ} (w : Equiv.Perm (Fin n)) (c : Fin n → Bool) (i : Fin n) : Prop :=
  c (w i) = decide (i ≤ w i) ∧ (i < w i → c i = false)

private lemma local_weight (t x y : ℚ) {n : ℕ} (w : Equiv.Perm (Fin n)) (c : Fin n → Bool)
    (i : Fin n) :
    constantCoeff ((kernel t x y).factor w c i) =
      if Valid w c i then
        (if i < w i then x * y else if i = w i then (x + y) * t else if c i then 1 else x + y)
      else 0 := by
  have hs := generalizedEulerianP_eq_sum_perm.const_slope x y
  simp only [Valid]
  rcases lt_trichotomy i (w i) with hi | hi | hi
  · rcases Bool.eq_false_or_eq_true (c i) with h₁ | h₁ <;>
      rcases Bool.eq_false_or_eq_true (c (w i)) with h₂ | h₂ <;>
      simp [Kernel.factor, Kernel.edge, kernel, hi, hi.le, h₁, h₂, hs]
  · rcases Bool.eq_false_or_eq_true (c i) with h₁ | h₁ <;>
      simp [Kernel.factor, Kernel.edge, kernel, ← hi, h₁, hs]
  · rcases Bool.eq_false_or_eq_true (c i) with h₁ | h₁ <;>
      rcases Bool.eq_false_or_eq_true (c (w i)) with h₂ | h₂ <;>
      simp [Kernel.factor, Kernel.edge, kernel, hi.not_gt, hi.not_ge, hi.ne', h₁, h₂, hs]

private lemma dexc_eq_zero_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    doubleExcedanceCount w = 0 ↔ ∀ i, w⁻¹ i < i → ¬i < w i := by
  simp only [doubleExcedanceCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, not_and]

-- The coloring is forced by the incoming edges, and it is admissible exactly when no point
-- is a double excedance.
private lemma valid_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (c : Fin n → Bool) :
    (∀ i, Valid w c i) ↔ doubleExcedanceCount w = 0 ∧ c = fun j ↦ decide (w⁻¹ j ≤ j) := by
  rw [dexc_eq_zero_iff]
  constructor
  · intro h
    have hc : c = fun j ↦ decide (w⁻¹ j ≤ j) := funext fun j ↦ by
      simpa using (h (w⁻¹ j)).1
    refine ⟨fun i hi hw ↦ ?_, hc⟩
    have h' := (h i).2 hw
    rw [hc] at h'
    simp only [decide_eq_false_iff_not, not_le] at h'
    exact absurd hi (not_lt.mpr h'.le)
  · rintro ⟨hd, rfl⟩ i
    refine ⟨by simp, fun hw ↦ ?_⟩
    have hne : w⁻¹ i ≠ i := fun h ↦ hw.ne (Equiv.Perm.inv_eq_iff_eq.mp h)
    simp only [decide_eq_false_iff_not, not_le]
    exact lt_of_le_of_ne (not_lt.mp fun h ↦ hd i h hw) hne.symm

private lemma colored_weight (q t x y : ℚ) {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ∑ c, constantCoeff ((kernel t x y).weight q w c) =
      if doubleExcedanceCount w = 0 then
        q ^ cycleQuotientCount w * ∏ i, (if i < w i then x * y else if i = w i then (x + y) * t
          else if w⁻¹ i ≤ i then 1 else x + y)
      else 0 := by
  classical
  have weight (c : Fin n → Bool) :
      constantCoeff ((kernel t x y).weight q w c) =
        if ∀ i, Valid w c i then q ^ cycleQuotientCount w * ∏ i, (if i < w i then x * y
          else if i = w i then (x + y) * t else if c i then 1 else x + y) else 0 := by
    rw [Kernel.weight, map_mul, constantCoeff_C, map_prod]
    split_ifs with h
    · exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by
        rw [local_weight]
        exact ite_eq_left (h i))
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [local_weight]
        exact ite_eq_right hi), mul_zero]
  simp_rw [weight, valid_iff]
  by_cases hd : doubleExcedanceCount w = 0 <;> simp [hd]

private lemma fixed_card {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Fintype.card (Function.fixedPoints w) = ∑ i, if w i = i then 1 else 0 := by
  have h : Fintype.card (Function.fixedPoints w) = (Finset.univ.filter fun i ↦ w i = i).card :=
    Fintype.card_subtype fun i ↦ w i = i
  rw [h, Finset.card_filter]

-- Without double excedances, the successor of an excedance is a peak, so the peaks are as
-- many as the excedances, and the remaining points are double descents and fixed points.
private lemma count {n : ℕ} (w : Equiv.Perm (Fin n)) (hd : doubleExcedanceCount w = 0) :
    (∑ i, if w i < i ∧ i < w⁻¹ i then 1 else 0) + Fintype.card (Function.fixedPoints w) +
      2 * excedanceCount n w = n := by
  rw [dexc_eq_zero_iff] at hd
  have hpeak : (∑ i, if w i < i ∧ w⁻¹ i < i then 1 else 0) = excedanceCount n w := by
    rw [excedanceCount_eq_sum, ← Equiv.sum_comp w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show w⁻¹ (w i) = i from w.symm_apply_apply i]
    by_cases hi : i < w i
    · have h₁ : ¬w i < w (w i) := hd (w i) (by simpa using hi)
      have h₂ : w (w i) ≠ w i := fun h ↦ hi.ne (w.injective h).symm
      simp [hi, lt_of_le_of_ne (not_lt.mp h₁) h₂]
    · simp [hi]
  have hall (i : Fin n) : ((if i < w i then 1 else 0) + (if w i = i then 1 else 0) +
      (if w i < i ∧ w⁻¹ i < i then 1 else 0) + (if w i < i ∧ i < w⁻¹ i then 1 else 0) : ℕ) =
        1 := by
    rcases lt_trichotomy i (w i) with hi | hi | hi
    · simp [hi, hi.ne', hi.not_gt]
    · simp [← hi]
    · have hne : w⁻¹ i ≠ i := fun h ↦ hi.ne (Equiv.Perm.inv_eq_iff_eq.mp h).symm
      rw [Equiv.Perm.inv_def] at hne ⊢
      rcases lt_or_gt_of_ne hne with h | h <;> simp [hi, hi.ne, hi.not_gt, h, h.not_gt]
  have htot := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hall i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at htot
  rw [hpeak, ← excedanceCount_eq_sum, ← fixed_card] at htot
  omega

private lemma product (t x y : ℚ) {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ∏ i, (if i < w i then x * y else if i = w i then (x + y) * t
        else if w⁻¹ i ≤ i then 1 else x + y) =
      (x * y) ^ excedanceCount n w * ((x + y) * t) ^ Fintype.card (Function.fixedPoints w) *
        (x + y) ^ (∑ i, if w i < i ∧ i < w⁻¹ i then 1 else 0) := by
  have h (i : Fin n) : (if i < w i then x * y else if i = w i then (x + y) * t
        else if w⁻¹ i ≤ i then 1 else x + y) =
      (x * y) ^ (if i < w i then 1 else 0) * ((x + y) * t) ^ (if w i = i then 1 else 0) *
        (x + y) ^ (if w i < i ∧ i < w⁻¹ i then 1 else 0) := by
    rcases lt_trichotomy i (w i) with hi | hi | hi
    · simp [hi, hi.ne', hi.not_gt]
    · simp [← hi]
    · have hne : w⁻¹ i ≠ i := fun h ↦ hi.ne (Equiv.Perm.inv_eq_iff_eq.mp h).symm
      rw [Equiv.Perm.inv_def] at hne ⊢
      rcases lt_or_gt_of_ne hne with h | h <;>
        simp [hi, hi.ne, hi.ne', hi.not_gt, h, h.le, h.not_gt, h.not_ge]
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← excedanceCount_eq_sum,
    ← fixed_card]

private lemma gamma_sum (q t : ℚ) {x y : ℚ} (hxy : x ≠ y) (n : ℕ) :
    generalizedEulerianP q t x y n =
      ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ doubleExcedanceCount w = 0),
        q ^ cycleQuotientCount w * t ^ Fintype.card (Function.fixedPoints w) *
          x ^ excedanceCount n w * y ^ excedanceCount n w *
          (x + y) ^ (n - 2 * excedanceCount n w) := by
  rw [coefficient q t hxy, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [colored_weight]
  split_ifs with hd
  · rw [product]
    have hc := count w hd
    have he : n - 2 * excedanceCount n w = Fintype.card (Function.fixedPoints w) +
        ∑ i, if w i < i ∧ i < w⁻¹ i then 1 else 0 := by omega
    rw [he, pow_add, mul_pow, mul_pow]
    ring
  · rfl

end generalizedEulerianP_gamma_eq

/-- **The gamma coefficients of the generalized Eulerian polynomials count permutations.** Fix
$n \ge 0$ and let $P_n(q, t; x, y)$ be the generalized Eulerian polynomial. For a permutation $w$
of $\{0, 1, \dots, n-1\}$ write $\mathrm{cyc}(w)$ for its number of cycles (fixed points counted
as cycles), $\mathrm{fix}(w)$ for its number of fixed points, $\mathrm{exc}(w)$ for its number of
excedances (points $i$ with $w(i) > i$) and $\mathrm{dexc}(w)$ for its number of double
excedances. For $k \ge 0$ and rational $q, t$ let $\gamma_{n,k}(q, t)$ be the sum of
$q^{\mathrm{cyc}(w)} t^{\mathrm{fix}(w)}$ over the permutations $w$ of $\{0, 1, \dots, n-1\}$
with $\mathrm{exc}(w) = k$ and $\mathrm{dexc}(w) = 0$. Then for all rational $q, t, x, y$ with
$x \ne y$,
$$
P_n(q, t; x, y) = \sum_{k=0}^{\lfloor n/2 \rfloor} \gamma_{n,k}(q, t) x^k y^k (x + y)^{n - 2k},
$$
and for every $k \ge 0$ and all rational $q, t$,
$\gamma_{n,k}(q, t) = \sum_{i=0}^{n} \sum_{j=0}^{n} \gamma_{n,k,i,j} q^i t^j$, where
$\gamma_{n,k,i,j}$ is the number of permutations $w$ of $\{0, 1, \dots, n-1\}$ with
$\mathrm{exc}(w) = k$, $\mathrm{dexc}(w) = 0$, $\mathrm{cyc}(w) = i$ and $\mathrm{fix}(w) = j$.

Source: Pasquale Petrullo and Domenico Senato, *Generalized Eulerian Polynomials with a
Nonnegative Gamma Vector*, Journal of Integer Sequences 27 (2024), Article 24.1.5, Theorem 7
(`jis-2024-24.1.5-thm-7`). -/
public theorem generalizedEulerianP_gamma_eq (n : ℕ) :
    (∀ q t x y : ℚ, x ≠ y →
      generalizedEulerianP q t x y n =
        ∑ k ∈ Finset.range (n / 2 + 1),
          (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
              excedanceCount n w = k ∧ doubleExcedanceCount w = 0),
            q ^ cycleQuotientCount w * t ^ Fintype.card (Function.fixedPoints w)) *
          x ^ k * y ^ k * (x + y) ^ (n - 2 * k)) ∧
    ∀ (k : ℕ) (q t : ℚ),
      ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
          excedanceCount n w = k ∧ doubleExcedanceCount w = 0),
        q ^ cycleQuotientCount w * t ^ Fintype.card (Function.fixedPoints w) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        ((Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ excedanceCount n w = k ∧
            doubleExcedanceCount w = 0 ∧
              cycleQuotientCount w = i ∧ Fintype.card (Function.fixedPoints w) = j)).card : ℚ) *
          q ^ i * t ^ j := by
  refine ⟨fun q t x y hxy ↦ ?_, fun k q t ↦ ?_⟩
  · rw [generalizedEulerianP_gamma_eq.gamma_sum q t hxy n]
    have hmap : ∀ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
        doubleExcedanceCount w = 0), excedanceCount n w ∈ Finset.range (n / 2 + 1) := by
      intro w hw
      have h := generalizedEulerianP_gamma_eq.count w (Finset.mem_filter.mp hw).2
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.sum_mul, Finset.filter_filter]
    refine Finset.sum_congr (by ext w; simp [and_comm]) fun w hw ↦ ?_
    rw [(Finset.mem_filter.mp hw).2.1]
  · have hmap : ∀ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
        excedanceCount n w = k ∧ doubleExcedanceCount w = 0),
        (cycleQuotientCount w, Fintype.card (Function.fixedPoints w)) ∈
          Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
      intro w _
      have h₁ := cycleQuotientCount_le_card w
      have h₂ : Fintype.card (Function.fixedPoints w) ≤ n := by
        have h : Fintype.card (Function.fixedPoints w) =
            (Finset.univ.filter fun i ↦ w i = i).card := Fintype.card_subtype fun i ↦ w i = i
        rw [h]
        simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ w i = i)
      simp only [Finset.mem_product, Finset.mem_range, Fintype.card_fin] at *
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hfib : (Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
          excedanceCount n w = k ∧ doubleExcedanceCount w = 0)).filter
          (fun w ↦ (cycleQuotientCount w, Fintype.card (Function.fixedPoints w)) = (i, j)) =
        Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ excedanceCount n w = k ∧
          doubleExcedanceCount w = 0 ∧
            cycleQuotientCount w = i ∧ Fintype.card (Function.fixedPoints w) = j) := by
      ext w
      simp [Prod.ext_iff, and_assoc]
    rw [hfib, Finset.sum_congr rfl fun w hw ↦ by
      obtain ⟨-, -, hi, hj⟩ := (Finset.mem_filter.mp hw).2
      rw [hi, hj], Finset.sum_const, nsmul_eq_mul]
    ring

/-- **The gamma coefficients of the generalized Eulerian polynomials have nonnegative integer
coefficients.** Fix $n \ge 0$ and let $P_n(q, t; x, y)$ be the generalized Eulerian polynomial.
There are natural numbers $c_{k,i,j}$, for $k, i, j \ge 0$, such that, writing
$\gamma_{n,k}(q, t) = \sum_{i=0}^{n} \sum_{j=0}^{n} c_{k,i,j} q^i t^j$, for all rational numbers
$q, t, x, y$ with $x \ne y$,
$$
P_n(q, t; x, y) = \sum_{k=0}^{\lfloor n/2 \rfloor} \gamma_{n,k}(q, t) x^k y^k (x + y)^{n - 2k}.
$$
That is, the gamma coefficients $\gamma_{n,k}$ are polynomials in $q$ and $t$ with nonnegative
integer coefficients.

Source: Pasquale Petrullo and Domenico Senato, *Generalized Eulerian Polynomials with a
Nonnegative Gamma Vector*, Journal of Integer Sequences 27 (2024), Article 24.1.5, Theorem 4
(`jis-2024-24.1.5-thm-4`). -/
public theorem generalizedEulerianP_gamma_nonneg (n : ℕ) :
    ∃ c : ℕ → ℕ → ℕ → ℕ, ∀ q t x y : ℚ, x ≠ y →
      generalizedEulerianP q t x y n =
        ∑ k ∈ Finset.range (n / 2 + 1),
          (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            (c k i j : ℚ) * q ^ i * t ^ j) * x ^ k * y ^ k * (x + y) ^ (n - 2 * k) := by
  refine ⟨fun k i j ↦ (Finset.univ.filter fun w : Equiv.Perm (Fin n) ↦ excedanceCount n w = k ∧
    doubleExcedanceCount w = 0 ∧ cycleQuotientCount w = i ∧
      Fintype.card (Function.fixedPoints w) = j).card, fun q t x y hxy ↦ ?_⟩
  simpa only [(generalizedEulerianP_gamma_eq n).2] using
    (generalizedEulerianP_gamma_eq n).1 q t x y hxy

/-- **Generalized Eulerian polynomials at $x = -1$, $y = 1$.** Let $P_m(q, t; x, y)$ be the
generalized Eulerian polynomial. For a permutation $w$ write $\mathrm{cyc}(w)$ for its number of
cycles (fixed points counted as cycles), $\mathrm{exc}(w)$ for its number of excedances (points
$i$ with $w(i) > i$) and $\mathrm{dexc}(w)$ for its number of double excedances, and let $D_{2n}$
be the set of derangements (permutations without fixed points) of $\{0, 1, \dots, 2n-1\}$. Then
for all rational numbers $q, t$ and every $n \ge 0$, $P_{2n+1}(q, t; -1, 1) = 0$ and
$$
(-1)^n P_{2n}(q, t; -1, 1) = \sum_{w \in D_{2n}} q^{\mathrm{cyc}(w)} (-1)^{n - \mathrm{exc}(w)}
= \sum_{w \in D_{2n},\ \mathrm{exc}(w) = n,\ \mathrm{dexc}(w) = 0} q^{\mathrm{cyc}(w)},
$$
where the exponent $n - \mathrm{exc}(w)$ is an integer, possibly negative.

Source: Pasquale Petrullo and Domenico Senato, *Generalized Eulerian Polynomials with a
Nonnegative Gamma Vector*, Journal of Integer Sequences 27 (2024), Article 24.1.5, Corollary 8
(`jis-2024-24.1.5-cor-8`). -/
theorem generalizedEulerianP_neg_one (q t : ℚ) (n : ℕ) :
    generalizedEulerianP q t (-1) 1 (2 * n + 1) = 0 ∧
      (-1) ^ n * generalizedEulerianP q t (-1) 1 (2 * n) =
        ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin (2 * n)) ↦
            Fintype.card (Function.fixedPoints w) = 0),
          q ^ cycleQuotientCount w * (-1 : ℚ) ^ ((n : ℤ) - excedanceCount (2 * n) w) ∧
      ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin (2 * n)) ↦
          Fintype.card (Function.fixedPoints w) = 0),
          q ^ cycleQuotientCount w * (-1 : ℚ) ^ ((n : ℤ) - excedanceCount (2 * n) w) =
        ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin (2 * n)) ↦
            Fintype.card (Function.fixedPoints w) = 0 ∧ excedanceCount (2 * n) w = n ∧
              doubleExcedanceCount w = 0), q ^ cycleQuotientCount w := by
  have hne : (-1 : ℚ) ≠ 1 := by norm_num
  have hs : (-1) ^ n * generalizedEulerianP q t (-1) 1 (2 * n) =
      ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin (2 * n)) ↦
        Fintype.card (Function.fixedPoints w) = 0),
        q ^ cycleQuotientCount w * (-1 : ℚ) ^ ((n : ℤ) - excedanceCount (2 * n) w) := by
    rw [generalizedEulerianP_eq_sum_perm q t _ _ hne, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs with hw
    · rw [zpow_sub₀ (neg_ne_zero.mpr one_ne_zero), zpow_natCast, zpow_natCast, div_eq_mul_inv,
        ← inv_pow, inv_neg_one, hw]
      ring
    · rw [neg_add_cancel, zero_pow hw, mul_zero, mul_zero]
  refine ⟨?_, hs, hs.symm.trans ?_⟩
  · rw [(generalizedEulerianP_gamma_eq _).1 q t _ _ hne]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [neg_add_cancel, zero_pow (by omega), mul_zero]
  · rw [(generalizedEulerianP_gamma_eq _).1 q t _ _ hne,
      Finset.sum_eq_single_of_mem n (by simp) fun k hk hkn ↦ ?_]
    · rw [Nat.sub_self, pow_zero, mul_one, one_pow, mul_one, mul_left_comm, ← mul_pow,
        neg_mul_neg, one_mul, one_pow, mul_one]
      refine Finset.sum_congr (Finset.filter_congr fun w _ ↦ ?_) fun w hw ↦ ?_
      · refine ⟨fun h ↦ ⟨?_, h⟩, And.right⟩
        have := generalizedEulerianP_gamma_eq.count w h.2
        omega
      · rw [(Finset.mem_filter.mp hw).2.1, pow_zero, mul_one]
    · rw [Finset.mem_range] at hk
      rw [neg_add_cancel, zero_pow (by omega), mul_zero]

end

end MetaMathlibExt
