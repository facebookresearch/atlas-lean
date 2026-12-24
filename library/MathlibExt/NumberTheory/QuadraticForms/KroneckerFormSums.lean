/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.DirichletCharacter.KroneckerJacobiOdd
import MathlibExt.NumberTheory.ImaginaryQuadraticConductorDecomposition
import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
import MathlibExt.NumberTheory.NumberField.QuadraticOrderClassNumber
import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient
import MathlibExt.NumberTheory.QuadraticForms.GenusTwoRank

/-!
# Unweighted Hurwitz class numbers

Partition the reduced forms by their content. For each resulting primitive discriminant,
use the class number formula for quadratic orders. Summing over conductors gives an Euler
product, with one correction for the maximal order at discriminants `-3` and `-4`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Unweighted Hurwitz class number.** For an integer $d$, the unweighted Hurwitz class number
$H(d)$ is the number of elements of the set $R(d)$ of reduced forms of discriminant $d$, that is,
the number of integer triples $(a, b, c)$, primitive or not, for which $a x^2 + b x y + c y^2$ is
a Gauss-reduced binary quadratic form of discriminant $b^2 - 4ac = d$. Every reduced form is
counted with weight $1$; in particular $H(d) = 0$ when $d \ge 0$.

This differs from the weighted Hurwitz class number, which counts forms equivalent to a multiple
of $x^2 + y^2$ or of $x^2 + x y + y^2$ with weight $1/2$ or $1/3$ (the paper remarks that the
literature uses several conventions).

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, equation (1). -/
public def unweightedHurwitzClassNumber (d : ℤ) : ℕ :=
  (reducedFormsOfDiscriminant d).card

/-- **The discriminant $d(\alpha, g)$ attached to $n = 2^\alpha g h^2$.** For natural numbers
$\alpha$ and $g$, let $d(\alpha, g) = -8g$ if $\alpha$ is odd; if $\alpha$ is even, let
$d(\alpha, g) = -4g$ when $g \equiv 1 \pmod 4$ and $d(\alpha, g) = -g$ otherwise.

In the paper $n = 2^\alpha g h^2$ with $g$ and $h$ odd and $g$ squarefree, so the last case is
$g \equiv 3 \pmod 4$; the paper writes $d(n)$ for $d(\alpha, g)$, the fundamental discriminant of
$\mathbb{Q}(\sqrt{-n})$.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, Section 1, after
equation (17). -/
public def kroneckerDiscriminant (α g : ℕ) : ℤ :=
  if Even α then (if g % 4 = 1 then -4 * g else -g) else -8 * g

/-- **Kronecker's class-number multiplier.** For an integer $d$ and a natural number $h \ge 1$,
$\ell(d, h)$ is the product, over the primes $p$ dividing $h$, of
$$\sum_{i=0}^{v} p^i - \left(\frac{d}{p}\right) \sum_{i=0}^{v-1} p^i,$$
where $v$ is the exponent of $p$ in $h$ and $\left(\frac{d}{p}\right)$ is the Jacobi symbol; in
particular $\ell(d, 1) = 1$. Also $\ell(d, 0) = 1$.

In the paper $h$ is odd, so each $p$ is an odd prime, the symbol is the Legendre symbol, and the
factor equals $\frac{p^{v+1} - 1}{p - 1} - \left(\frac{d}{p}\right) \frac{p^v - 1}{p - 1}$.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, Section 1, definition
of `ℓ(n)`. -/
public def kroneckerClassMultiplier (d : ℤ) (h : ℕ) : ℤ :=
  ∏ p ∈ h.primeFactors,
    ((∑ i ∈ Finset.range (h.factorization p + 1), (p : ℤ) ^ i) -
      jacobiSym d p * ∑ i ∈ Finset.range (h.factorization p), (p : ℤ) ^ i)

/-- **Weight of a reduced binary quadratic form.** The weight of an integer triple $(a, b, c)$,
standing for the form $ax^2 + bxy + cy^2$, is $1/2$ if $a = c$ and $b = 0$, $1/3$ if
$a = b = c \ne 0$, and $1$ otherwise.

On reduced forms the weight is $1/2$ for $a(x^2 + y^2)$, $1/3$ for $a(x^2 + xy + y^2)$, and $1$
for every other form.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, equation (3). -/
public def reducedFormWeight (q : ℤ × ℤ × ℤ) : ℚ :=
  if q.1 = q.2.2 ∧ q.2.1 = 0 then 1 / 2
  else if q.1 = q.2.1 ∧ q.2.1 = q.2.2 then 1 / 3 else 1

/-- **Kronecker's sum $F_o(n)$.** For a natural number $n$, $F_o(n)$ is the sum of the weights of
the reduced positive-definite integral binary quadratic forms $ax^2 + bxy + cy^2$ of
discriminant $b^2 - 4ac = -4n$ in which $a$ or $c$ is odd. Here a form is reduced when
$|b| \le a \le c$, with $b \ge 0$ whenever $|b| = a$ or $a = c$, and its weight is $1/2$ if
$a = c$ and $b = 0$, $1/3$ if $a = b = c$, and $1$ otherwise.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, equation (4). -/
public def kroneckerFOdd (n : ℕ) : ℚ :=
  ∑ q ∈ (reducedFormsOfDiscriminant (-4 * n)).filter (fun q => Odd q.1 ∨ Odd q.2.2),
    reducedFormWeight q

/-- **Kronecker's sum $F_e(n)$.** For a natural number $n$, $F_e(n)$ is the sum of the weights of
the reduced positive-definite integral binary quadratic forms $ax^2 + bxy + cy^2$ of
discriminant $b^2 - 4ac = -4n$ in which $a$ and $c$ are both even. Here a form is reduced when
$|b| \le a \le c$, with $b \ge 0$ whenever $|b| = a$ or $a = c$, and its weight is $1/2$ if
$a = c$ and $b = 0$, $1/3$ if $a = b = c$, and $1$ otherwise.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, equation (5). -/
public def kroneckerFEven (n : ℕ) : ℚ :=
  ∑ q ∈ (reducedFormsOfDiscriminant (-4 * n)).filter (fun q => Even q.1 ∧ Even q.2.2),
    reducedFormWeight q

end

namespace KroneckerFormSums

open NumberField ImaginaryQuadraticDiscriminant ArithmeticFunction

private def orderFactor (D : ℤ) : ArithmeticFunction ℚ :=
  ⟨fun f => f * ∏ p ∈ f.primeFactors, (1 - (kroneckerSym D p : ℚ) / p), by simp⟩

private theorem orderFactor_apply (D : ℤ) (f : ℕ) :
    orderFactor D f = f * ∏ p ∈ f.primeFactors, (1 - (kroneckerSym D p : ℚ) / p) := rfl

private theorem orderFactor_mult (D : ℤ) : (orderFactor D).IsMultiplicative := by
  refine ⟨by simp [orderFactor_apply], fun {m n} h => ?_⟩
  rw [orderFactor_apply, h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors,
    Nat.cast_mul, orderFactor_apply, orderFactor_apply]
  ring

private def conductorSum (D : ℤ) := orderFactor D * (zeta : ArithmeticFunction ℚ)

private theorem conductorSum_mult (D : ℤ) : (conductorSum D).IsMultiplicative :=
  (orderFactor_mult D).mul isMultiplicative_zeta.natCast

private theorem conductorSum_pow (D : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    conductorSum D (p ^ k) = (∑ i ∈ Finset.range (k + 1), (p : ℚ) ^ i) -
      kroneckerSym D p * ∑ i ∈ Finset.range k, (p : ℚ) ^ i := by
  rw [conductorSum, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero => simp [orderFactor_apply]
  | succ k ih =>
    have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [Finset.sum_range_succ, ih, orderFactor_apply,
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp, Finset.prod_singleton,
      Nat.cast_pow, Finset.sum_range_succ (fun i => (p : ℚ) ^ i) (k + 1),
      Finset.sum_range_succ (fun i => (p : ℚ) ^ i) k, pow_succ]
    field_simp
    ring

private theorem conductorSum_odd (D : ℤ) {h : ℕ} (hh : Odd h) :
    conductorSum D h = kroneckerClassMultiplier D h := by
  have hn : h ≠ 0 := by obtain ⟨k, hk⟩ := hh; omega
  rw [(conductorSum_mult D).multiplicative_factorization _ hn,
    Finsupp.prod, Nat.support_factorization, kroneckerClassMultiplier, Int.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have ho : Odd p := Odd.of_dvd_nat hh (Nat.dvd_of_mem_primeFactors hp)
  rw [conductorSum_pow D (Nat.prime_of_mem_primeFactors hp),
    kroneckerSym_eq_jacobiSym_of_odd D p ho]
  push_cast
  rfl

private theorem conductorSum_two (D : ℤ) (k : ℕ) :
    conductorSum D (2 ^ k) = 2 ^ (k + 1) - 1 - kroneckerAtTwo D * ((2 : ℚ) ^ k - 1) := by
  have geom (j : ℕ) : ∑ i ∈ Finset.range j, (2 : ℚ) ^ i = 2 ^ j - 1 := by
    simpa [show (2 : ℚ) - 1 = 1 by norm_num] using geom_sum_mul (2 : ℚ) j
  rw [conductorSum_pow D Nat.prime_two, kroneckerSym_two]
  norm_num only [Nat.cast_ofNat, geom]

variable {D : ℤ} {K : Type} [Field K] [NumberField K]

-- Use the same square root for the order/class correspondence at every conductor.
private theorem orderFormula (hK : Module.finrank ℚ K = 2) (hD : D < 0)
    (hd : discr K = D) {δ : K} (hδ : δ ^ 2 = D) :
    0 < gaussClassNumber D ∧
    ∃ e : ℕ, (e = 1 ∨ e = 2 ∨ e = 3) ∧ ∀ f : ℕ, 0 < f →
      (gaussClassNumber ((f : ℤ) ^ 2 * D) : ℚ) * (if f = 1 then 1 else (e : ℚ)) =
        gaussClassNumber D * orderFactor D f := by
  let : IsTotallyComplex K := by
    refine ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.mp fun hv => ?_⟩
    let ρ := InfinitePlace.embedding_of_isReal hv
    have hρ : ρ δ ^ 2 = (D : ℝ) := by rw [← map_pow, hδ, map_intCast]
    exact (not_lt_of_ge (sq_nonneg (ρ δ))) (hρ.trans_lt (by exact_mod_cast hD))
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let z := Complex.I * (Real.sqrt |(D : ℝ)| : ℂ)
  have hz : z ^ 2 = (D : ℂ) := by
    have hs : (Real.sqrt |(D : ℝ)|) ^ 2 = -(D : ℝ) := by
      rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg (by exact_mod_cast hD)]
    simp [z, mul_pow, ← Complex.ofReal_pow, hs]
  have he : (σ δ) ^ 2 = z ^ 2 := by rw [hz, ← map_pow, hδ, map_intCast]
  obtain ⟨γ, hγ, hσ⟩ : ∃ γ : K, γ ^ 2 = D ∧ σ γ = z := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h | h
    · exact ⟨δ, hδ, h⟩
    · exact ⟨-δ, by simpa using hδ, by simp [h]⟩
  have hm := mem_integralClosure_iff_of_sq_eq_discr hK (δ := γ) (by rw [hd, hγ])
  rw [hd] at hm
  have hcl : classNumber K = gaussClassNumber D := by
    rw [classNumber, ← Nat.card_eq_fintype_card]
    exact natCard_classGroup_integralClosure_eq_gaussClassNumber hD σ hγ hσ hm
  let e := Nat.card (integralClosure ℤ K)ˣ / 2
  have he' : e = 1 ∨ e = 2 ∨ e = 3 := by
    have := IsOrder.natCard_units_integralClosure hK
    unfold e
    omega
  refine ⟨hcl ▸ classNumber_pos K, e, he', fun f hf => ?_⟩
  obtain ⟨i, -, h1, h2, hi⟩ := natCard_classGroup_orderOfConductor_of_isTotallyComplex hK f hf
  have hidx : (if f = 1 then 1 else (e : ℚ)) = i := by
    split
    · rename_i h; rw [h1 h, Nat.cast_one]
    · have hi' := h2 (by omega)
      exact_mod_cast (show e = i by unfold e; omega)
  rw [hidx, ← natCard_classGroup_orderOfConductor_eq_gaussClassNumber hD σ hγ hσ hm f hf,
    hi, hcl, orderFactor_apply, mul_assoc]
  apply congrArg (fun x : ℚ => (gaussClassNumber D : ℚ) * (f * x))
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [quadraticSplittingSign_eq_kroneckerSym_discr hK (Nat.prime_of_mem_primeFactors hp), hd]

-- The unit index is constant for conductors > 1. The conductor 5 totient bound
-- forces it to be 1 away from -3 and -4; at these two we compute at conductor 2.
private theorem unitIndex (hD : IsFundamentalImaginaryQuadraticDiscriminant D)
    (hpos : 0 < gaussClassNumber D) (hχ : kroneckerSym D 5 = 1 ∨ kroneckerSym D 5 = -1 ∨
      kroneckerSym D 5 = 0) {e : ℕ} (he : e = 1 ∨ e = 2 ∨ e = 3)
    (h : ∀ f : ℕ, 0 < f → (gaussClassNumber ((f : ℤ) ^ 2 * D) : ℚ) *
      (if f = 1 then 1 else (e : ℚ)) = gaussClassNumber D * orderFactor D f) :
    e = if D = -3 then 3 else if D = -4 then 2 else 1 := by
  have h2 := h 2 (by decide)
  rw [orderFactor_apply, Nat.prime_two.primeFactors, Finset.prod_singleton, kroneckerSym_two] at h2
  split_ifs with h3 h4
  · subst D
    norm_num [kroneckerAtTwo, show gaussClassNumber (-3) = 1 by decide +kernel,
      show gaussClassNumber (-12) = 1 by decide +kernel] at h2
    exact_mod_cast h2
  · subst D
    norm_num [kroneckerAtTwo, show gaussClassNumber (-4) = 1 by decide +kernel,
      show gaussClassNumber (-16) = 1 by decide +kernel] at h2
    exact_mod_cast h2
  · have h5 := h 5 (by decide)
    rw [orderFactor_apply, (show Nat.Prime 5 by decide).primeFactors, Finset.prod_singleton] at h5
    have hl := (gaussClassNumber_mul_totient_le hD (f := 5) (by decide)).1 h3 h4
    rw [show Nat.totient 5 = 4 by decide] at hl
    have hl' : (gaussClassNumber D : ℚ) * 4 ≤ gaussClassNumber ((5 : ℤ) ^ 2 * D) := by
      exact_mod_cast hl
    have hp' : 0 < (gaussClassNumber D : ℚ) := by exact_mod_cast hpos
    have hb : (-1 : ℚ) ≤ kroneckerSym D 5 := by rcases hχ with hχ | hχ | hχ <;> norm_num [hχ]
    norm_num at hl'
    rcases he with rfl | rfl | rfl
    · rfl
    all_goals
      norm_num at h5
      linarith only [h5, hl', hp', mul_nonneg hp'.le (sub_nonneg.mpr hb)]

open BinaryQuadraticForm GaussClassNumberTotient

private def content (q : ℤ × ℤ × ℤ) := Int.gcd (Int.gcd q.1 q.2.1 : ℤ) q.2.2

private def scale (k : ℕ) (q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (k * q.1, k * q.2.1, k * q.2.2)

private theorem content_scale (k : ℕ) (q : ℤ × ℤ × ℤ) :
    content (scale k q) = k * content q := by
  simp only [content, scale, Int.gcd_mul_left, Int.natAbs_natCast, Nat.cast_mul]

private theorem unscale {q : ℤ × ℤ × ℤ} : ∃ r, scale (content q) r = q := by
  have h : (content q : ℤ) ∣ (Int.gcd q.1 q.2.1 : ℤ) := Int.gcd_dvd_left _ _
  obtain ⟨a, ha⟩ := h.trans (Int.gcd_dvd_left _ _)
  obtain ⟨b, hb⟩ := h.trans (Int.gcd_dvd_right _ _)
  obtain ⟨c, hc⟩ : (content q : ℤ) ∣ q.2.2 := Int.gcd_dvd_right _ _
  exact ⟨(a, b, c), Prod.ext ha.symm (Prod.ext hb.symm hc.symm)⟩

private theorem scale_disc (k : ℕ) (q : ℤ × ℤ × ℤ) :
    discrim (scale k q).1 (scale k q).2.1 (scale k q).2.2 =
      (k : ℤ) ^ 2 * discrim q.1 q.2.1 q.2.2 := by
  simp only [scale, discrim]
  ring

private theorem scale_reduced {k : ℕ} (hk : 0 < k) (q : ℤ × ℤ × ℤ) :
    IsGaussReduced (scale k q).1 (scale k q).2.1 (scale k q).2.2 ↔
      IsGaussReduced q.1 q.2.1 q.2.2 := by
  have hp : (0 : ℤ) < k := by exact_mod_cast hk
  have hn (x : ℤ) : (k : ℤ) ^ 2 * x < 0 ↔ x < 0 := by
    simpa using (mul_lt_mul_iff_right₀ (sq_pos_of_pos hp) (b := x) (c := 0))
  rw [IsGaussReduced_iff, IsGaussReduced_iff, scale_disc]
  simp only [scale, abs_mul, abs_of_pos hp, mul_pos_iff_of_pos_left hp,
    hn, mul_le_mul_iff_right₀ hp,
    mul_right_inj' hp.ne', mul_nonneg_iff_of_pos_left hp]

-- If the content is k, dividing it out still gives an integral discriminant.
-- Its fundamental part is the same, since both square roots lie in K.
private theorem content_dvd (hK : Module.finrank ℚ K = 2) (hd : discr K = D)
    {δ : K} (hδ : δ ^ 2 = D) {f : ℕ} (hf : 0 < f) {q : ℤ × ℤ × ℤ}
    (hq : q ∈ reducedFormsOfDiscriminant ((f : ℤ) ^ 2 * D)) : content q ∣ f := by
  obtain ⟨hr, he⟩ := mem_reducedForms.mp hq
  have hk : 0 < content q := by
    apply Nat.pos_of_ne_zero
    intro h
    have ha := (Int.gcd_eq_zero_iff.mp h).1
    have hb := (Int.gcd_eq_zero_iff.mp (Int.natCast_eq_zero.mp ha)).1
    exact hr.pos.ne' hb
  obtain ⟨r, hrq⟩ := unscale (q := q)
  have hr' := (scale_reduced hk r).mp (by rw [hrq]; exact hr)
  have hm : IsImaginaryQuadraticDiscriminant (discrim r.1 r.2.1 r.2.2) := by
    refine ⟨hr'.discrim_neg, ?_⟩
    unfold discrim
    rw [show 4 * r.1 * r.2.2 = 4 * (r.1 * r.2.2) by ring]
    have := Int.sq_emod_four r.2.1
    omega
  obtain ⟨⟨u, d, hu, hd', hdq⟩⟩ := exists_conductor_decomposition hm
  have eq : ((content q : ℤ) * u) ^ 2 * d = (f : ℤ) ^ 2 * D := by
    rw [mul_pow, mul_assoc, ← hdq, ← scale_disc, hrq, he]
  have hs : ((f : K) * δ / ((content q : K) * u)) ^ 2 = d := by
    have heq := congrArg (Int.cast : ℤ → K) eq
    push_cast at heq
    have hne : (content q : K) * u ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (Int.cast_ne_zero.mpr (by omega))
    rw [div_pow, mul_pow, hδ, div_eq_iff (pow_ne_zero 2 hne), ← heq, mul_comm]
  have hdd := discr_eq_of_sq_eq_fundamental hK hs hd'.2 (by have := hd'.1; omega)
  rw [← hdd, hd] at eq
  have hn : D ≠ 0 := by have := hd'.1; omega
  have heq := mul_right_cancel₀ hn eq
  have he' : (content q : ℤ) * u = f := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ heq with h | h
    · exact h
    · have : (0 : ℤ) < content q * u := by positivity
      omega
  exact_mod_cast (show (content q : ℤ) ∣ (f : ℤ) from ⟨u, he'.symm⟩)

private theorem sum_primitive (hK : Module.finrank ℚ K = 2) (hd : discr K = D)
    {δ : K} (hδ : δ ^ 2 = D) {f : ℕ} (hf : 0 < f) :
    unweightedHurwitzClassNumber ((f : ℤ) ^ 2 * D) =
      ∑ t ∈ f.divisors, gaussClassNumber ((t : ℤ) ^ 2 * D) := by
  have hm : Set.MapsTo content (reducedFormsOfDiscriminant ((f : ℤ) ^ 2 * D)) f.divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨content_dvd hK hd hδ hf h, hf.ne'⟩
  rw [unweightedHurwitzClassNumber, Finset.card_eq_sum_card_fiberwise hm,
    ← Nat.sum_divisorsAntidiagonal' (fun _ t => gaussClassNumber ((t : ℤ) ^ 2 * D)),
    Nat.sum_divisorsAntidiagonal (fun _ t => gaussClassNumber ((t : ℤ) ^ 2 * D))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 := Nat.pos_of_mem_divisors hk
  have hke : k * (f / k) = f := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
  have he : (f : ℤ) ^ 2 * D = (k : ℤ) ^ 2 * ((↑(f / k) : ℤ) ^ 2 * D) := by
    rw [← mul_assoc, ← mul_pow, ← Nat.cast_mul, hke]
  have hs (r : ℤ × ℤ × ℤ) :
      scale k r ∈ (reducedFormsOfDiscriminant ((f : ℤ) ^ 2 * D)).filter
        (fun q => content q = k) ↔
      r ∈ (reducedFormsOfDiscriminant ((↑(f / k) : ℤ) ^ 2 * D)).filter
        (fun q => content q = 1) := by
    rw [Finset.mem_filter, Finset.mem_filter, mem_reducedForms, mem_reducedForms,
      scale_reduced hk0, scale_disc, he, mul_right_inj' (by positivity : (k : ℤ) ^ 2 ≠ 0),
      content_scale, Nat.mul_eq_left hk0.ne']
  symm
  unfold gaussClassNumber
  refine Finset.card_bij (fun r _ => scale k r) (fun r hr => (hs r).mpr hr) ?_ ?_
  · intro r _ s _ hrs
    simpa only [scale, Prod.mk.injEq, mul_right_inj' (by positivity : (k : ℤ) ≠ 0),
      ← Prod.ext_iff] using hrs
  · intro q hq
    obtain ⟨r, hr⟩ := unscale (q := q)
    rw [(Finset.mem_filter.mp hq).2] at hr
    exact ⟨r, (hs r).mp (hr.symm ▸ hq), hr⟩

private theorem sum_formula (hD : IsFundamentalImaginaryQuadraticDiscriminant D)
    {f : ℕ} (hf : 0 < f) :
    let e : ℚ := if D = -3 then 3 else if D = -4 then 2 else 1
    (unweightedHurwitzClassNumber ((f : ℤ) ^ 2 * D) : ℚ) * e =
      gaussClassNumber D * (conductorSum D f + (e - 1)) := by
  have hneg := hD.1
  let : Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r) :=
    ⟨fun r => ne_of_gt (by simpa using (show (D : ℚ) < r ^ 2 from
      lt_of_lt_of_le (by exact_mod_cast hneg) (sq_nonneg _)))⟩
  let F := QuadraticAlgebra ℚ (D : ℚ) 0
  have hF : Module.finrank ℚ F = 2 := QuadraticAlgebra.finrank_eq_two _ _
  let : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hδ : (QuadraticAlgebra.omega : F) ^ 2 = D := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  have hd := discr_eq_of_sq_eq_fundamental hF hδ hD.2 (by omega)
  obtain ⟨hp, e, he, h⟩ := orderFormula hF hneg hd hδ
  have hχ := quadraticSplittingSign_eq_one_or F 5
  rw [quadraticSplittingSign_eq_kroneckerSym_discr hF (by decide), hd] at hχ
  have hidx := unitIndex hD hp hχ he h
  have hc : (if D = -3 then 3 else if D = -4 then 2 else (1 : ℚ)) = e := by
    rw [hidx]; split_ifs <;> norm_num
  dsimp only
  rw [hc, sum_primitive hF hd hδ hf, Nat.cast_sum, Finset.sum_mul, conductorSum,
    coe_mul_zeta_apply, mul_add, Finset.mul_sum]
  have hc' : (gaussClassNumber D : ℚ) * (e - 1 : ℚ) =
      ∑ t ∈ f.divisors, if t = 1 then (gaussClassNumber D : ℚ) * (e - 1 : ℚ) else 0 := by
    simp [Nat.one_mem_divisors.mpr hf.ne']
  rw [hc', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← h t (Nat.pos_of_mem_divisors ht)]
  by_cases ht1 : t = 1
  · subst t; simp; ring
  · simp [ht1]

private theorem evaluate (hD : IsFundamentalImaginaryQuadraticDiscriminant D)
    {n k h : ℕ} (hh : Odd h) (hn : -4 * (n : ℤ) = (↑(2 ^ k * h : ℕ) : ℤ) ^ 2 * D) :
    let e : ℚ := if D = -3 then 3 else if D = -4 then 2 else 1
    (unweightedHurwitzClassNumber (-4 * n) : ℚ) * e =
      gaussClassNumber D * ((2 ^ (k + 1) - 1 - kroneckerAtTwo D * ((2 : ℚ) ^ k - 1)) *
        kroneckerClassMultiplier D h + (e - 1)) := by
  have hp : 0 < h := by obtain ⟨a, ha⟩ := hh; omega
  dsimp only
  rw [hn, sum_formula hD (by positivity), (conductorSum_mult D).2
    ((Nat.coprime_two_left.mpr hh).pow_left k), conductorSum_two, conductorSum_odd D hh]

open Finset

private def correction (D : ℤ) : ℚ :=
  if D = -4 then 1 / 2 else if D = -3 then 1 / 3 else 1

private theorem scale_weight {m : ℕ} (hm : 0 < m) (q : ℤ × ℤ × ℤ) :
    reducedFormWeight (scale m q) = reducedFormWeight q := by
  have h : (m : ℤ) ≠ 0 := by omega
  simp [reducedFormWeight, scale, mul_right_inj' h, hm.ne']

private theorem scale_mem {m : ℕ} (hm : 0 < m) (q : ℤ × ℤ × ℤ) (d : ℤ) :
    scale m q ∈ reducedFormsOfDiscriminant ((m : ℤ) ^ 2 * d) ↔
      q ∈ reducedFormsOfDiscriminant d := by
  rw [mem_reducedForms, mem_reducedForms, scale_reduced hm, scale_disc,
    mul_right_inj' (by positivity : (m : ℤ) ^ 2 ≠ 0)]

private theorem weight_primitive {d : ℤ} {q : ℤ × ℤ × ℤ} (hq : q ∈ primitiveReducedForms d) :
    reducedFormWeight q = correction d := by
  by_cases h4 : d = -4
  · subst d
    rw [show primitiveReducedForms (-4) = {(1, 0, 1)} by decide +kernel, mem_singleton] at hq
    rw [hq]; decide +kernel
  by_cases h3 : d = -3
  · subst d
    rw [show primitiveReducedForms (-3) = {(1, 1, 1)} by decide +kernel, mem_singleton] at hq
    rw [hq]; decide +kernel
  obtain ⟨a, b, c⟩ := q
  obtain ⟨hr, hd, hg⟩ := mem_primitiveReducedForms.mp hq
  have ha := hr.pos
  simp only [discrim] at hd
  simp only at ha hg
  simp only [reducedFormWeight, correction, ite_eq_right h4, ite_eq_right h3]
  split_ifs with h h'
  · obtain ⟨rfl, rfl⟩ := h
    simp [Int.natAbs_of_nonneg ha.le] at hg
    have : a = 1 := by omega
    subst a
    exfalso; apply h4; nlinarith
  · obtain ⟨rfl, rfl⟩ := h'
    simp [Int.natAbs_of_nonneg ha.le] at hg
    have : a = 1 := by omega
    subst a
    exfalso; apply h3; nlinarith
  · rfl

private def total (d : ℤ) := ∑ q ∈ reducedFormsOfDiscriminant d, reducedFormWeight q

private theorem scale_inj {m : ℕ} (hm : 0 < m) : Function.Injective (scale m) := by
  rintro ⟨a, b, c⟩ ⟨x, y, z⟩ h
  simpa [scale, mul_right_inj' (show (m : ℤ) ≠ 0 by omega)] using h

private theorem sum_content {d : ℤ} {m : ℕ} (hm : 0 < m) :
    (∑ q ∈ (reducedFormsOfDiscriminant ((m : ℤ) ^ 2 * d)).filter (content · = m),
      reducedFormWeight q) = gaussClassNumber d * correction d := by
  rw [← card_primitiveReducedForms, ← nsmul_eq_mul, ← sum_const]
  symm
  refine sum_bij (fun q _ => scale m q) ?_ (fun _ _ _ _ h => scale_inj hm h) ?_ ?_
  · intro q hq
    rw [primitiveReducedForms, mem_filter] at hq
    exact mem_filter.mpr ⟨(scale_mem hm q d).mpr hq.1,
      (content_scale m q).trans (by rw [show content q = 1 from hq.2, mul_one])⟩
  · intro q hq
    obtain ⟨hq, he⟩ := mem_filter.mp hq
    obtain ⟨r, hr⟩ := unscale (q := q)
    rw [he] at hr
    subst q
    rw [content_scale, mul_eq_left₀ hm.ne'] at he
    exact ⟨r, mem_filter.mpr ⟨(scale_mem hm r d).mp hq, he⟩, rfl⟩
  · intro q hq
    rw [scale_weight hm, weight_primitive hq]

-- Weighting the primitive forms cancels the unit index, even at conductor one.
private theorem total_conductor (hn : D < 0) (hd : IsFundamentalDiscriminant D)
    {f : ℕ} (hf : 0 < f) :
    total ((f : ℤ) ^ 2 * D) = gaussClassNumber D * correction D * conductorSum D f := by
  let : Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r) := ⟨fun r => by
    have h : (D : ℚ) < 0 := by exact_mod_cast hn
    linarith [sq_nonneg r]⟩
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let : NumberField K := NumberField.mk
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hw : (QuadraticAlgebra.omega : K) ^ 2 = (D : K) := by
    rw [QuadraticAlgebra.omega_pow_two_eq_add, zero_smul, add_zero, Algebra.smul_def]
    simp
  have hD := discr_eq_of_sq_eq_fundamental hK hw hd (by omega)
  obtain ⟨hp, e, he, h⟩ := orderFormula hK hn hD hw
  have hχ := quadraticSplittingSign_eq_one_or K 5
  rw [quadraticSplittingSign_eq_kroneckerSym_discr hK (by decide), hD] at hχ
  have hwgt : (e : ℚ) * correction D = 1 := by
    rw [unitIndex ⟨hn, hd⟩ hp hχ he h, correction]
    split_ifs <;> norm_num
    omega
  unfold total
  have hmap : ∀ q ∈ reducedFormsOfDiscriminant ((f : ℤ) ^ 2 * D), content q ∈ f.divisors :=
    fun _ hq => Nat.mem_divisors.mpr ⟨content_dvd hK hD hw hf hq, hf.ne'⟩
  rw [← sum_fiberwise_of_maps_to hmap, conductorSum, coe_mul_zeta_apply,
    ← Nat.sum_div_divisors f (orderFactor D), mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hdiv := Nat.dvd_of_mem_divisors hm
  have hpos := Nat.pos_of_mem_divisors hm
  have hq : 0 < f / m := Nat.div_pos (Nat.le_of_dvd hf hdiv) hpos
  have he : (f : ℤ) ^ 2 * D = (m : ℤ) ^ 2 * (((f / m : ℕ) : ℤ) ^ 2 * D) := by
    rw [← mul_assoc, ← mul_pow, ← Nat.cast_mul, Nat.mul_div_cancel' hdiv]
  rw [he, sum_content hpos]
  generalize f / m = t at hq ⊢
  by_cases ht : t = 1
  · simp [ht, orderFactor_apply]
  have hlt : (t : ℤ) ^ 2 * D < -4 := by
    have hD3 : D ≤ -3 := by rcases hd with ⟨_, hm⟩ | ⟨m, hm, _⟩ <;> omega
    have ht4 : (4 : ℤ) ≤ (t : ℤ) ^ 2 := by nlinarith [show (2 : ℤ) ≤ t by omega]
    nlinarith
  have horder := h t hq
  rw [ite_eq_right ht] at horder
  rw [show correction ((t : ℤ) ^ 2 * D) = 1 by simp [correction, ne_of_lt hlt,
    show (t : ℤ) ^ 2 * D ≠ -3 by omega], mul_one]
  linear_combination correction D * horder - (gaussClassNumber ((t : ℤ) ^ 2 * D) : ℚ) * hwgt

private theorem parity_sum (n : ℕ) :
    kroneckerFOdd n + kroneckerFEven n = total (-4 * n) := by
  have h (q : ℤ × ℤ × ℤ) : (Odd q.1 ∨ Odd q.2.2) ↔ ¬(Even q.1 ∧ Even q.2.2) := by
    simp only [← Int.not_even_iff_odd]; tauto
  rw [kroneckerFOdd, kroneckerFEven, add_comm, total,
    ← sum_filter_add_sum_filter_not (reducedFormsOfDiscriminant (-4 * n))
      (fun q : ℤ × ℤ × ℤ => Even q.1 ∧ Even q.2.2)]
  apply congrArg (_ + ·)
  exact sum_congr (filter_congr fun q _ => h q) (fun _ _ => rfl)

private theorem even_total (n : ℕ) : kroneckerFEven n = total (-n) := by
  have he : -4 * (n : ℤ) = ((2 : ℕ) : ℤ) ^ 2 * (-n : ℤ) := by ring
  rw [kroneckerFEven, he, total]
  symm
  refine sum_bij (fun q _ => scale 2 q) ?_ (fun _ _ _ _ h => scale_inj (by decide) h) ?_ ?_
  · intro q hq
    refine mem_filter.mpr ⟨(scale_mem (by decide) q _).mpr hq, ?_⟩
    simp [scale]
  · rintro ⟨a, b, c⟩ hq
    obtain ⟨hq, ha, hc⟩ := mem_filter.mp hq
    have hh := (mem_reducedForms.mp hq).2
    simp only [discrim, Nat.cast_ofNat] at hh
    have hb : Even b := by
      rw [Int.even_iff, ← Int.sq_emod_four]
      rw [mul_assoc] at hh
      omega
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    obtain ⟨z, hz⟩ := hc
    have heq : scale 2 (x, y, z) = (a, b, c) := by
      simp only [scale, Nat.cast_ofNat, two_mul]
      exact Prod.ext hx.symm (Prod.ext hy.symm hz.symm)
    exact ⟨(x, y, z), (scale_mem (by decide : 0 < 2) _ _).mp (heq.symm ▸ hq), heq⟩
  · exact fun q _ => (scale_weight (by decide) q).symm

private theorem total_two_pow {D : ℤ} (hn : D < 0) (hd : IsFundamentalDiscriminant D)
    {h : ℕ} (hh : Odd h) (k : ℕ) :
    total (((2 ^ k * h : ℕ) : ℤ) ^ 2 * D) =
      (((2 : ℚ) ^ k - 1) * (2 - (kroneckerAtTwo D : ℚ)) + 1) * correction D *
        ((kroneckerClassMultiplier D h : ℚ) * gaussClassNumber D) := by
  have hpos : 0 < h := by have := Nat.odd_iff.mp hh; omega
  rw [total_conductor hn hd (by positivity),
    (conductorSum_mult D).map_mul_of_coprime ((Nat.coprime_two_left.mpr hh).pow_left k),
    conductorSum_two, conductorSum_odd D hh, pow_succ]
  ring

private theorem ramified {m : ℤ} (hm : m < 0) (hs : Squarefree m)
    (hr : m % 4 = 2 ∨ m % 4 = 3) {h : ℕ} (hh : Odd h) {n k : ℕ}
    (hn : -(n : ℤ) = ((2 ^ k * h : ℕ) : ℤ) ^ 2 * m) :
    let L := (kroneckerClassMultiplier (4 * m) h : ℚ) * gaussClassNumber (4 * m)
    kroneckerFOdd n = 2 ^ k * correction (4 * m) * L ∧
    kroneckerFEven n = (2 ^ k - 1) * correction (4 * m) * L := by
  have hneg : 4 * m < 0 := by omega
  have hd : IsFundamentalDiscriminant (4 * m) := .inr ⟨m, rfl, hs, hr⟩
  have hχ : kroneckerAtTwo (4 * m) = 0 := by
    simp [kroneckerAtTwo, show 4 * m % 2 = 0 by omega]
  have ho := parity_sum n
  rw [show -4 * (n : ℤ) = ((2 ^ k * h : ℕ) : ℤ) ^ 2 * (4 * m) by
    linear_combination 4 * hn, total_two_pow hneg hd hh, hχ, Int.cast_zero] at ho
  dsimp only
  suffices he : kroneckerFEven n = ((2 : ℚ) ^ k - 1) * correction (4 * m) *
      ((kroneckerClassMultiplier (4 * m) h : ℚ) * gaussClassNumber (4 * m)) from
    ⟨by linear_combination ho - he, he⟩
  rw [even_total, hn]
  cases k with
  | zero =>
    have hempty : reducedFormsOfDiscriminant ((h : ℤ) ^ 2 * m) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
      have hdq := (mem_reducedForms.mp hq).2
      rw [discrim, mul_assoc] at hdq
      have hmod := Int.mul_emod ((h : ℤ) ^ 2) m 4
      rw [Int.sq_emod_four, show (h : ℤ) % 2 = 1 by exact_mod_cast Nat.odd_iff.mp hh,
        one_mul] at hmod
      have := Int.sq_emod_four q.2.1
      omega
    simp [total, hempty]
  | succ k =>
    have he : ((2 ^ (k + 1) * h : ℕ) : ℤ) ^ 2 * m = ((2 ^ k * h : ℕ) : ℤ) ^ 2 * (4 * m) := by
      push_cast; ring
    rw [he, total_two_pow hneg hd hh, hχ, Int.cast_zero]
    ring

private theorem unramified {D : ℤ} (hneg : D < 0) (hs : Squarefree D) (hr : D % 4 = 1)
    {h : ℕ} (hh : Odd h) {n k : ℕ} (hn : -(n : ℤ) = ((2 ^ k * h : ℕ) : ℤ) ^ 2 * D) :
    let L := (kroneckerClassMultiplier D h : ℚ) * gaussClassNumber D
    let x := 2 - (kroneckerAtTwo D : ℚ)
    kroneckerFOdd n = 2 ^ k * x * correction D * L ∧
    kroneckerFEven n = ((2 ^ k - 1) * x + 1) * correction D * L := by
  have hd : IsFundamentalDiscriminant D := .inl ⟨hs, hr⟩
  have ho := parity_sum n
  have he := even_total n
  have hdisc : -4 * (n : ℤ) = ((2 ^ (k + 1) * h : ℕ) : ℤ) ^ 2 * D := by
    push_cast at hn ⊢
    linear_combination 4 * hn
  rw [hdisc, total_two_pow hneg hd hh] at ho
  rw [hn, total_two_pow hneg hd hh] at he
  dsimp only
  exact ⟨by linear_combination ho - he, he⟩

end KroneckerFormSums

open KroneckerFormSums in
/-- **Unweighted Hurwitz class numbers via Gauss class numbers.** Let $n$, $\alpha$, $g$, $h$ be
natural numbers with $n = 2^\alpha g h^2$, where $g$ and $h$ are odd and $g$ is squarefree. Let
$d$ be the Kronecker discriminant of $(\alpha, g)$, namely $d = -4g$ if $\alpha$ is even and
$g \equiv 1 \pmod 4$, $d = -g$ if $\alpha$ is even and $g \equiv 3 \pmod 4$, and $d = -8g$ if
$\alpha$ is odd. Put $L = \ell(d, h) \, h(d)$, where $\ell(d, h)$ is the Kronecker class
multiplier and $h(d)$ is the Gauss class number of $d$, and let $H(-4n)$ be the unweighted
Hurwitz class number of $-4n$. Then, with $\alpha / 2$ and $(\alpha + 1) / 2$ exact quotients in
the cases where they occur: if $\alpha$ is even and $g = 1$, then
$H(-4n) = (2^{\alpha/2} - 1/2) L + 1/2$; if $\alpha$ is even and $g = 3$, then
$H(-4n) = (2^{\alpha/2 + 1} - 2/3) L + 2/3$; if $\alpha$ is even, $g \ne 1$ and
$g \equiv 1 \pmod 4$, then $H(-4n) = (2^{\alpha/2 + 1} - 1) L$; if $\alpha$ is even, $g \ne 3$ and
$g \equiv 3 \pmod 8$, then $H(-4n) = (3 \cdot 2^{\alpha/2 + 1} - 2) L$; if $\alpha$ is even and
$g \equiv 7 \pmod 8$, then $H(-4n) = 2^{\alpha/2 + 1} L$; and if $\alpha$ is odd, then
$H(-4n) = (2^{(\alpha + 1)/2} - 1) L$.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, Theorem 3
(`integers-2026-A29-thm-3`). -/
public theorem unweightedHurwitzClassNumber_neg_four_mul_eq_classNumber
    (n α g h : ℕ) (hn : n = 2 ^ α * g * h ^ 2) (hg : Odd g) (hgsq : Squarefree g)
    (hh : Odd h) :
    let L : ℚ := (kroneckerClassMultiplier (kroneckerDiscriminant α g) h : ℚ) *
      gaussClassNumber (kroneckerDiscriminant α g)
    let H : ℚ := unweightedHurwitzClassNumber (-4 * n)
    (Even α → g = 1 → H = ((2 : ℚ) ^ (α / 2) - 1 / 2) * L + 1 / 2) ∧
    (Even α → g = 3 → H = ((2 : ℚ) ^ (α / 2 + 1) - 2 / 3) * L + 2 / 3) ∧
    (Even α → g ≠ 1 → g % 4 = 1 → H = ((2 : ℚ) ^ (α / 2 + 1) - 1) * L) ∧
    (Even α → g ≠ 3 → g % 8 = 3 → H = (3 * (2 : ℚ) ^ (α / 2 + 1) - 2) * L) ∧
    (Even α → g % 8 = 7 → H = (2 : ℚ) ^ (α / 2 + 1) * L) ∧
    (Odd α → H = ((2 : ℚ) ^ ((α + 1) / 2) - 1) * L) := by
  dsimp only
  have hg2 := Nat.odd_iff.mp hg
  have hsq : Squarefree (-(g : ℤ)) := by simpa [← Int.squarefree_natAbs] using hgsq
  let k := if Even α ∧ g % 4 ≠ 1 then α / 2 + 1 else α / 2
  have hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant
      (kroneckerDiscriminant α g) := by
    unfold kroneckerDiscriminant
    split_ifs with ha h1
    · exact ⟨by omega, Or.inr ⟨-(g : ℤ), by ring, hsq, by omega⟩⟩
    · exact ⟨by omega, Or.inl ⟨hsq, by omega⟩⟩
    · have h2g := Nat.squarefree_mul_iff.mpr
        ⟨Nat.coprime_two_left.mpr hg, Nat.prime_two.squarefree, hgsq⟩
      refine ⟨by omega, Or.inr ⟨-((2 * g : ℕ) : ℤ), by push_cast; ring, ?_, by omega⟩⟩
      rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
      exact h2g
  have hdisc : -4 * (n : ℤ) = (↑(2 ^ k * h : ℕ) : ℤ) ^ 2 * kroneckerDiscriminant α g := by
    rw [hn]
    push_cast
    by_cases ha : Even α
    · have he : (2 : ℤ) ^ α = ((2 : ℤ) ^ (α / 2)) ^ 2 := by
        rw [← pow_mul, show α / 2 * 2 = α by have := Nat.even_iff.mp ha; omega]
      rw [he]
      by_cases h1 : g % 4 = 1 <;> simp [k, kroneckerDiscriminant, ha, h1, pow_succ] <;> ring
    · have he : (2 : ℤ) ^ α = ((2 : ℤ) ^ (α / 2)) ^ 2 * 2 := by
        rw [← pow_mul, ← pow_succ, show α / 2 * 2 + 1 = α by rw [Nat.even_iff] at ha; omega]
      rw [he]
      simp [k, kroneckerDiscriminant, ha]
      ring
  have he := evaluate hD hh hdisc
  dsimp only at he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ha rfl
    norm_num [k, ha, kroneckerDiscriminant, kroneckerAtTwo, pow_succ,
      show gaussClassNumber (-4) = 1 by decide +kernel] at he ⊢
    linarith only [he]
  · rintro ha rfl
    norm_num [k, ha, kroneckerDiscriminant, kroneckerAtTwo, pow_succ,
      show gaussClassNumber (-3) = 1 by decide +kernel] at he ⊢
    linarith only [he]
  · intro ha hg1 h4
    have hd : kroneckerDiscriminant α g = -4 * g := by simp [kroneckerDiscriminant, ha, h4]
    have hc : kroneckerAtTwo (kroneckerDiscriminant α g) = 0 := by
      rw [hd, kroneckerAtTwo, ite_eq_left (by omega)]
    simp only [hc, ite_eq_right (show kroneckerDiscriminant α g ≠ -3 by omega),
      ite_eq_right (show kroneckerDiscriminant α g ≠ -4 by omega), k,
      ite_eq_right (show ¬(Even α ∧ g % 4 ≠ 1) by simp [h4]), Int.cast_zero] at he
    linarith only [he]
  · intro ha hg3 h8
    have h4 : g % 4 ≠ 1 := by omega
    have hd : kroneckerDiscriminant α g = -g := by simp [kroneckerDiscriminant, ha, h4]
    have hc : kroneckerAtTwo (kroneckerDiscriminant α g) = -1 := by
      rw [hd, kroneckerAtTwo, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [hc, ite_eq_right (show kroneckerDiscriminant α g ≠ -3 by omega),
      ite_eq_right (show kroneckerDiscriminant α g ≠ -4 by omega), k, ite_eq_left (And.intro ha h4),
      Int.cast_neg, Int.cast_one, pow_succ] at he ⊢
    linarith only [he]
  · intro ha h8
    have h4 : g % 4 ≠ 1 := by omega
    have hd : kroneckerDiscriminant α g = -g := by simp [kroneckerDiscriminant, ha, h4]
    have hc : kroneckerAtTwo (kroneckerDiscriminant α g) = 1 := by
      rw [hd, kroneckerAtTwo, ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [hc, ite_eq_right (show kroneckerDiscriminant α g ≠ -3 by omega),
      ite_eq_right (show kroneckerDiscriminant α g ≠ -4 by omega), k, ite_eq_left (And.intro ha h4),
      Int.cast_one, pow_succ] at he ⊢
    linarith only [he]
  · intro ha
    have hnα := Nat.not_even_iff_odd.mpr ha
    have hd : kroneckerDiscriminant α g = -8 * g := by simp [kroneckerDiscriminant, hnα]
    have hc : kroneckerAtTwo (kroneckerDiscriminant α g) = 0 := by
      rw [hd, kroneckerAtTwo, ite_eq_left (by omega)]
    rw [show (α + 1) / 2 = α / 2 + 1 by have := Nat.odd_iff.mp ha; omega]
    simp only [hc, ite_eq_right (show kroneckerDiscriminant α g ≠ -3 by omega),
      ite_eq_right (show kroneckerDiscriminant α g ≠ -4 by omega), k,
      ite_eq_right (show ¬(Even α ∧ g % 4 ≠ 1) by simp [hnα]), Int.cast_zero] at he
    linarith only [he]

open KroneckerFormSums in
/-- **Aygin–Williams evaluation of Kronecker's sums.** Let $n = 2^\alpha g h^2$ with $g$ and $h$
odd natural numbers and $g$ squarefree. Let $d = -4g$ if $\alpha$ is even and
$g \equiv 1 \pmod 4$, $d = -g$ if $\alpha$ is even and $g \equiv 3 \pmod 4$, and $d = -8g$ if
$\alpha$ is odd. Let $L = \ell(d, h) \cdot h(d)$, where $\ell(d, h)$ is Kronecker's class-number
multiplier and $h(d)$ is the Gauss class number of $d$, and for even $\alpha$ let
$t = 2^{\alpha/2}$. Then Kronecker's sums $F_o$ and $F_e$ satisfy:

- if $\alpha$ is even and $g = 1$, then $F_o(n) = \frac{t}{2} L$ and
  $F_e(n) = \left(\frac{t}{2} - \frac{1}{2}\right) L$;
- if $\alpha$ is even and $g = 3$, then $F_o(n) = tL$ and $F_e(n) = \left(t - \frac{2}{3}\right) L$;
- if $\alpha$ is even, $g \equiv 1 \pmod 4$ and $g \ne 1$, then $F_o(n) = tL$ and
  $F_e(n) = (t - 1) L$;
- if $\alpha$ is even, $g \equiv 3 \pmod 8$ and $g \ne 3$, then $F_o(n) = 3tL$ and
  $F_e(n) = (3t - 2) L$;
- if $\alpha$ is even and $g \equiv 7 \pmod 8$, then $F_o(n) = F_e(n) = tL$;
- if $\alpha$ is odd, then $F_o(n) = 2^{(\alpha - 1)/2} L$ and
  $F_e(n) = \left(2^{(\alpha - 1)/2} - 1\right) L$.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, Theorem 2
(`integers-2026-A29-thm-2`). -/
public theorem kroneckerFOdd_kroneckerFEven_eq_classNumber
    (n α g h : ℕ) (hn : n = 2 ^ α * g * h ^ 2) (hg : Odd g) (hgsq : Squarefree g)
    (hh : Odd h) :
    let L : ℚ := (kroneckerClassMultiplier (kroneckerDiscriminant α g) h : ℚ) *
      gaussClassNumber (kroneckerDiscriminant α g)
    let t : ℚ := 2 ^ (α / 2)
    (Even α → g = 1 →
      kroneckerFOdd n = t / 2 * L ∧ kroneckerFEven n = (t / 2 - 1 / 2) * L) ∧
    (Even α → g = 3 →
      kroneckerFOdd n = t * L ∧ kroneckerFEven n = (t - 2 / 3) * L) ∧
    (Even α → g % 4 = 1 → g ≠ 1 →
      kroneckerFOdd n = t * L ∧ kroneckerFEven n = (t - 1) * L) ∧
    (Even α → g % 8 = 3 → g ≠ 3 →
      kroneckerFOdd n = 3 * t * L ∧ kroneckerFEven n = (3 * t - 2) * L) ∧
    (Even α → g % 8 = 7 →
      kroneckerFOdd n = t * L ∧ kroneckerFEven n = t * L) ∧
    (Odd α →
      kroneckerFOdd n = (2 : ℚ) ^ ((α - 1) / 2) * L ∧
        kroneckerFEven n = ((2 : ℚ) ^ ((α - 1) / 2) - 1) * L) := by
  have hgpos : 0 < g := by have := Nat.odd_iff.mp hg; omega
  have hs : Squarefree (-(g : ℤ)) := by simpa [← Int.squarefree_natAbs] using hgsq
  have hdisc (ha : Even α) : -(n : ℤ) = ((2 ^ (α / 2) * h : ℕ) : ℤ) ^ 2 * (-g) := by
    have hp : 2 ^ α = ((2 : ℕ) ^ (α / 2)) ^ 2 := by
      rw [← pow_mul, show α / 2 * 2 = α by have := Nat.even_iff.mp ha; omega]
    rw [hn, hp]
    push_cast; ring
  have hram (ha : Even α) (hr : g % 4 = 1) :=
    ramified (by omega : -(g : ℤ) < 0) hs (by omega) hh (hdisc ha)
  have hun (ha : Even α) (hr : g % 4 = 3) :=
    unramified (by omega : -(g : ℤ) < 0) hs (by omega) hh (hdisc ha)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ha hg1
    subst g
    obtain ⟨ho, he⟩ := hram ha (by decide)
    norm_num only [Nat.cast_one, mul_neg, mul_one] at ho he
    rw [ho, he, show kroneckerDiscriminant α 1 = -4 by simp [kroneckerDiscriminant, ha],
      show correction (-4) = 1 / 2 by rfl]
    constructor <;> ring
  · intro ha hg3
    subst g
    obtain ⟨ho, he⟩ := hun ha (by decide)
    push_cast at ho he
    rw [ho, he, show kroneckerDiscriminant α 3 = -3 by norm_num [kroneckerDiscriminant, ha],
      show correction (-3) = 1 / 3 by rfl, show kroneckerAtTwo (-3) = -1 by decide]
    push_cast
    constructor <;> ring
  · intro ha hr h1
    obtain ⟨ho, he⟩ := hram ha hr
    rw [ho, he, show kroneckerDiscriminant α g = 4 * -(g : ℤ) by
      simp [kroneckerDiscriminant, ha, hr], show correction (4 * -(g : ℤ)) = 1 by
        unfold correction; split_ifs <;> first | rfl | omega]
    simp
  · intro ha hr h3
    obtain ⟨ho, he⟩ := hun ha (by omega)
    rw [ho, he, show kroneckerDiscriminant α g = -(g : ℤ) by
      simp [kroneckerDiscriminant, ha, show g % 4 ≠ 1 by omega],
      show correction (-(g : ℤ)) = 1 by unfold correction; split_ifs <;> first | rfl | omega,
      show kroneckerAtTwo (-(g : ℤ)) = -1 by
        unfold kroneckerAtTwo; split_ifs <;> first | rfl | omega]
    push_cast
    constructor <;> ring
  · intro ha hr
    obtain ⟨ho, he⟩ := hun ha (by omega)
    rw [ho, he, show kroneckerDiscriminant α g = -(g : ℤ) by
      simp [kroneckerDiscriminant, ha, show g % 4 ≠ 1 by omega],
      show correction (-(g : ℤ)) = 1 by unfold correction; split_ifs <;> first | rfl | omega,
      show kroneckerAtTwo (-(g : ℤ)) = 1 by
        unfold kroneckerAtTwo; split_ifs <;> first | rfl | omega]
    push_cast
    constructor <;> ring
  · intro ha
    have hp : 2 ^ α = ((2 : ℕ) ^ ((α - 1) / 2)) ^ 2 * 2 := by
      rw [← pow_mul, ← pow_succ, show (α - 1) / 2 * 2 + 1 = α by have := Nat.odd_iff.mp ha; omega]
    have hd : -(n : ℤ) = ((2 ^ ((α - 1) / 2) * h : ℕ) : ℤ) ^ 2 * (-(2 * (g : ℤ))) := by
      rw [hn, hp]
      push_cast; ring
    have hsq : Squarefree (-(2 * (g : ℤ))) := by
      rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_two_left.mpr hg, Nat.prime_two.squarefree, hgsq⟩
    have := Nat.odd_iff.mp hg
    obtain ⟨ho, he⟩ := ramified (by omega) hsq (by omega) hh hd
    rw [ho, he, show kroneckerDiscriminant α g = 4 * -(2 * (g : ℤ)) by
      rw [kroneckerDiscriminant, ite_eq_right (by simpa using ha)]; ring,
      show correction (4 * -(2 * (g : ℤ))) = 1 by
        unfold correction; split_ifs <;> first | rfl | omega]
    simp

end MetaMathlibExt
