/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Algebraic integers with conjugates in a prescribed distribution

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.NumberTheory.AlgebraicIntegers`,
problem `annals_algebraic_integers`, submitted by Justus Springer. The definitions and theorem
statement are retained under the ATLAS namespace. A proof has been added.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Tactic.ComputeDegree

/-!
# An upper bound for the Schur–Siegel–Smyth trace constant

`MathlibExt.NumberTheory.AlgebraicIntegersWanted.AlgebraicIntegers.theorem_1_1` bounds the
trace constant strictly below `1.89831`. A pencil of degree eighteen has only positive real
roots for every parameter in `[-2, 2]`. Pulling back the iterated preimages of zero under
`x ↦ x² - 2` gives infinitely many distinct totally positive algebraic integers whose mean
conjugate trace is at most `17 / 9`.

The trace bound is from A. Smith, *Algebraic integers with conjugates in a prescribed
distribution*, Annals of Math, 200 (1) 2024. The polynomial data use the degree-eighteen
example from J.-M. Sac-Épée, *Small degree Salem numbers with trace −3*, Table 2.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.AlgebraicIntegersWanted

set_option autoImplicit false

namespace AlgebraicIntegers

open ComplexOrder

/-- **Sum of the conjugates of a complex number.** For a complex number $\alpha$, the trace
$\operatorname{tr}(\alpha) \in \mathbb{C}$ is the sum, counted with multiplicity, of the complex
roots of the minimal polynomial of $\alpha$ over $\mathbb{Q}$. When $\alpha$ is algebraic these
roots are the conjugates $\alpha_1, \dots, \alpha_n$ of $\alpha$, so
$\operatorname{tr}(\alpha) = \alpha_1 + \dots + \alpha_n$; when $\alpha$ is transcendental its
minimal polynomial is $0$ by convention and $\operatorname{tr}(\alpha) = 0$. -/
noncomputable def trace (α : ℂ) : ℂ := ((minpoly ℚ α).aroots ℂ).sum

/-- **Degree of a complex number over the rationals.** For a complex number $\alpha$, the degree
$\deg(\alpha)$ is the natural number given by the degree of the minimal polynomial of $\alpha$ over
$\mathbb{Q}$. When $\alpha$ is transcendental its minimal polynomial is $0$ by convention, so
$\deg(\alpha) = 0$. -/
noncomputable def degree (α : ℂ) : ℕ := (minpoly ℚ α).natDegree

/-- **Totally positive algebraic numbers.** A complex number $\alpha$ is totally positive if it is
algebraic over $\mathbb{Q}$ and every complex root of its minimal polynomial over $\mathbb{Q}$,
that is, every conjugate of $\alpha$, is a positive real number. -/
def IsTotallyPositive (α : ℂ) : Prop :=
  IsAlgebraic ℚ α ∧ ∀ β ∈ (minpoly ℚ α).aroots ℂ, 0 < β

/-- **The Schur–Siegel–Smyth constant $\lambda_{\mathrm{SSS}}$.** Let $\lambda_{\mathrm{SSS}}$ be
the supremum in $\mathbb{R}$ of the set of real numbers $\lambda$ such that, for every
$\varepsilon > 0$, only finitely many complex numbers $\alpha$ are totally positive algebraic
integers with $\operatorname{tr}(\alpha) < (\lambda - \varepsilon) \deg(\alpha)$, where
$\operatorname{tr}(\alpha)$ and $\deg(\alpha)$ are the trace and the degree of $\alpha$ over
$\mathbb{Q}$ (the trace of a totally positive $\alpha$ is real). By the convention for suprema in
$\mathbb{R}$, $\lambda_{\mathrm{SSS}} = 0$ if this set is empty or unbounded above.

The set is closed downwards and contains its supremum when it is nonempty and bounded above, so
$\lambda_{\mathrm{SSS}}$ is then the greatest such $\lambda$. The source says "least real number",
but this is a typo, as the set has no lower bound. The greatest real number agrees with Orloski,
Sardari and Smith, "New lower bounds for the Schur-Siegel-Smyth trace problem"
(arXiv:2401.03252), where $\lambda_{\mathrm{SSS}}$ is the limit inferior of
$\operatorname{tr}(\alpha)/\deg(\alpha)$ over all totally positive algebraic integers $\alpha$. -/
noncomputable def lambda_SSS : ℝ := sSup { lam : ℝ | ∀ ε > (0 : ℝ),
  { α : ℂ | IsIntegral ℤ α ∧ IsTotallyPositive α ∧ trace α < (lam - ε) * degree α }.Finite }

open Polynomial

private def numerator {R : Type*} [Ring R] (x : R) : R :=
  x ^ 18 + (1 - 60 * x + 1272 * x ^ 2 - 13583 * x ^ 3 + 84657 * x ^ 4 -
    336026 * x ^ 5 + 900295 * x ^ 6 - 1695115 * x ^ 7 + 2307207 * x ^ 8 -
    2314651 * x ^ 9 + 1732740 * x ^ 10 - 973598 * x ^ 11 + 410364 * x ^ 12 -
    128723 * x ^ 13 + 29529 * x ^ 14 - 4799 * x ^ 15 + 522 * x ^ 16 - 34 * x ^ 17)

private def denominator {R : Type*} [Ring R] (x : R) : R :=
  x ^ 17 - 28 * x ^ 16 + 354 * x ^ 15 - 2675 * x ^ 14 + 13480 * x ^ 13 -
    47865 * x ^ 12 + 123386 * x ^ 11 - 234458 * x ^ 10 + 330140 * x ^ 9 -
    343497 * x ^ 8 + 261298 * x ^ 7 - 142556 * x ^ 6 + 54110 * x ^ 5 -
    13634 * x ^ 4 + 2115 * x ^ 3 - 177 * x ^ 2 + 6 * x

private lemma map_numerator {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) :
    f (numerator x) = numerator (f x) := by simp [numerator, map_ofNat]

private lemma map_denominator {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) :
    f (denominator x) = denominator (f x) := by simp [denominator, map_ofNat]

private def cut (i : Fin 19) : ℚ :=
  (![0, 8, 12, 18, 40, 52, 63, 100, 140, 158, 180, 222, 240, 280, 320, 360, 390, 410, 1000]
    : Fin 19 → ℚ) i / 100

private lemma cut_increasing : StrictMono cut := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide +kernel

set_option maxRecDepth 16000 in
private lemma cut_certificate : ∀ i : Fin 19,
    0 < (-1 : ℚ) ^ i.val * (numerator (cut i) - 2 * denominator (cut i)) ∧
    0 < (-1 : ℚ) ^ i.val * (numerator (cut i) + 2 * denominator (cut i)) := by
  decide +kernel

private lemma alternating {t : ℝ} (ht : t ∈ Set.Icc (-2) 2) (i : Fin 19) :
    0 < (-1 : ℝ) ^ i.val * (numerator (cut i : ℝ) - t * denominator (cut i : ℝ)) := by
  let u := (-1 : ℝ) ^ i.val * numerator (cut i : ℝ)
  let v := (-1 : ℝ) ^ i.val * denominator (cut i : ℝ)
  have h := cut_certificate i
  have hN := map_numerator (Rat.castHom ℝ) (cut i)
  have hD := map_denominator (Rat.castHom ℝ) (cut i)
  simp only [Rat.coe_castHom] at hN hD
  have h₁ : 0 < u - 2 * v := by
    dsimp [u, v]
    rw [← hN, ← hD]
    exact_mod_cast (by linarith only [h.1] :
      0 < (-1 : ℚ) ^ i.val * numerator (cut i) -
        2 * ((-1 : ℚ) ^ i.val * denominator (cut i)))
  have h₂ : 0 < u + 2 * v := by
    dsimp [u, v]
    rw [← hN, ← hD]
    exact_mod_cast (by linarith only [h.2] :
      0 < (-1 : ℚ) ^ i.val * numerator (cut i) +
        2 * ((-1 : ℚ) ^ i.val * denominator (cut i)))
  suffices 0 < u - t * v by simpa [u, v, mul_sub, mul_left_comm] using this
  rcases le_total 0 v with hv | hv
  · linarith only [h₁, mul_nonneg (sub_nonneg.mpr ht.2) hv]
  · linarith only [h₂, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) hv]

private lemma fiber_positive {t : ℝ} (ht : t ∈ Set.Icc (-2) 2) {z : ℂ}
    (hz : numerator z = (t : ℂ) * denominator z) : 0 < z := by
  classical
  let f (x : ℝ) := numerator x - t * denominator x
  have hroot (i : Fin 18) : ∃ x ∈ Set.Ioo (cut i.castSucc : ℝ) (cut i.succ : ℝ), f x = 0 := by
    let s := (-1 : ℝ) ^ i.val
    have hleft : 0 < s * f (cut i.castSucc) := alternating ht i.castSucc
    have hright : s * f (cut i.succ) < 0 := by
      simpa [s, f, Fin.val_succ, pow_succ] using alternating ht i.succ
    have hcont : Continuous (fun x ↦ s * f x) := by
      dsimp [f, numerator, denominator]
      fun_prop
    have horder : (cut i.castSucc : ℝ) ≤ cut i.succ := by
      exact_mod_cast (cut_increasing (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le
    obtain ⟨x, hx, he⟩ := intermediate_value_Ioo' horder hcont.continuousOn ⟨hright, hleft⟩
    exact ⟨x, hx, (mul_eq_zero.mp he).resolve_left (by dsimp [s]; positivity)⟩
  choose r hr hrzero using hroot
  have hinc : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (hr i.castSucc).2.trans (hr i.succ).1
  let e : Fin 18 ↪ ℂ := ⟨fun i ↦ (r i : ℂ), Complex.ofReal_injective.comp hinc.injective⟩
  let p : ℂ[X] := numerator X - C (t : ℂ) * denominator X
  have hdeg : p.natDegree = 18 := by
    dsimp [p, numerator, denominator]
    compute_degree!
  have hp : p ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hev (w : ℂ) : p.eval w = numerator w - (t : ℂ) * denominator w := by
    change evalRingHom w (numerator X - C (t : ℂ) * denominator X) = _
    simp only [map_sub, map_mul, map_numerator, map_denominator, coe_evalRingHom, eval_X, eval_C]
  have hall : p.roots = (Finset.univ.map e).val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero _ _ hp
    · simp only [Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index]
      rintro _ i rfl
      rw [hev]
      change numerator (r i : ℂ) - t * denominator (r i : ℂ) = 0
      simpa only [f, Complex.ofRealHom_eq_coe, map_sub, map_mul, map_numerator, map_denominator,
        map_zero] using congrArg Complex.ofRealHom (hrzero i)
    · simp [hdeg]
  have hz' : z ∈ p.roots := (mem_roots hp).mpr (by simpa [IsRoot, hev] using sub_eq_zero.mpr hz)
  rw [hall] at hz'
  change z ∈ Finset.univ.map e at hz'
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz'
  change 0 < (r i : ℂ)
  apply Complex.zero_lt_real.mpr
  have hzero : cut 0 = 0 := by decide +kernel
  have h0 := hzero ▸ cut_increasing.monotone (Fin.zero_le i.castSucc)
  exact lt_of_le_of_lt (by exact_mod_cast h0) (hr i).1

-- Bézout identity for the two polynomials, evaluated at a putative common root.
private lemma denominator_ne_zero {z : ℂ} (h : numerator z = 0) : denominator z ≠ 0 := by
  intro hD
  apply one_ne_zero (α := ℂ)
  unfold numerator at h
  unfold denominator at hD
  linear_combination
    (1 + 1962 * z + 164529 * z ^ 2 - 3208903 * z ^ 3 + 22757984 * z ^ 4 -
      86491769 * z ^ 5 + 203590847 * z ^ 6 - 320070063 * z ^ 7 + 351111693 * z ^ 8 -
      275633754 * z ^ 9 + 156744005 * z ^ 10 - 64627386 * z ^ 11 + 19107873 * z ^ 12 -
      3943774 * z ^ 13 + 538926 * z ^ 14 - 43770 * z ^ 15 + 1598 * z ^ 16) * h +
    (-317 - 17365 * z + 1365902 * z ^ 2 - 20639702 * z ^ 3 + 140170050 * z ^ 4 -
      536287429 * z ^ 5 + 1294391438 * z ^ 6 - 2107529878 * z ^ 7 + 2414757405 * z ^ 8 -
      1999329218 * z ^ 9 + 1214414140 * z ^ 10 - 544190467 * z ^ 11 + 179240442 * z ^ 12 -
      42768919 * z ^ 13 + 7177330 * z ^ 14 - 801546 * z ^ 15 + 53358 * z ^ 16 -
      1598 * z ^ 17) * hD

-- Homogeneous coordinates keep all coefficients integral during iteration.
private def orbit {R : Type*} [CommRing R] (x : R) : ℕ → R × R
  | 0 => (numerator x, denominator x)
  | n + 1 => let (a, b) := orbit x n; (a ^ 2 - 2 * b ^ 2, b ^ 2)

private lemma map_orbit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (n : ℕ) :
    f (orbit x n).1 = (orbit (f x) n).1 ∧ f (orbit x n).2 = (orbit (f x) n).2 := by
  induction n with
  | zero => exact ⟨map_numerator f x, map_denominator f x⟩
  | succ n ih => simp [orbit, map_ofNat, ih.1, ih.2]

private lemma eval_orbit (z : ℂ) (n : ℕ) :
    aeval z (orbit (X : ℤ[X]) n).1 = (orbit z n).1 := by
  simpa using (map_orbit (aeval z : ℤ[X] →ₐ[ℤ] ℂ).toRingHom X n).1

private lemma positive_pullback {z : ℂ} (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-2) 2)
    (he : (orbit z n).1 = t * (orbit z n).2) : 0 < z := by
  induction n generalizing t with
  | zero => exact fiber_positive ht he
  | succ n ih =>
    let u := Real.sqrt (t + 2)
    have hu : u ^ 2 = t + 2 := Real.sq_sqrt (by linarith only [ht.1])
    have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
    have hu₂ : u ≤ 2 := by nlinarith only [hu, ht.2]
    have hs : (orbit z n).1 ^ 2 = ((u : ℂ) * (orbit z n).2) ^ 2 := by
      change (orbit z n).1 ^ 2 - 2 * (orbit z n).2 ^ 2 = t * (orbit z n).2 ^ 2 at he
      rw [mul_pow, ← Complex.ofReal_pow, hu]
      push_cast
      linear_combination he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · exact ih ⟨by linarith, hu₂⟩ h
    · apply ih (t := -u) ⟨by linarith, by linarith⟩
      simpa using h

private lemma orbit_nonsingular (z : ℂ) (n : ℕ) :
    (orbit z n).1 = 0 → (orbit z n).2 ≠ 0 := by
  induction n with
  | zero => exact denominator_ne_zero
  | succ n ih =>
    dsimp only [orbit]
    intro ha hb
    have hb' : (orbit z n).2 = 0 := by simpa using hb
    have ha' : (orbit z n).1 = 0 := by simpa [hb'] using ha
    exact ih ha' hb'

private lemma no_later_zero (z : ℂ) {m n : ℕ} (hm : (orbit z m).1 = 0) (hlt : m < n) :
    (orbit z n).1 ≠ 0 := by
  have after (k : ℕ) : (orbit z (m + k + 1)).1 ^ 2 = 4 * (orbit z (m + k + 1)).2 ^ 2 := by
    induction k with
    | zero => simp [orbit, hm]; ring
    | succ k ih =>
      change ((orbit z (m + k + 1)).1 ^ 2 - 2 * (orbit z (m + k + 1)).2 ^ 2) ^ 2 = _
      change _ = 4 * ((orbit z (m + k + 1)).2 ^ 2) ^ 2
      rw [ih]
      ring
  have hn : m + (n - (m + 1)) + 1 = n := by omega
  have he := after (n - (m + 1))
  rw [hn] at he
  intro hz
  have hb : (orbit z n).2 = 0 := by simpa [hz] using he.symm
  exact orbit_nonsingular z n hz hb

private lemma size_orbit (n : ℕ) :
    let (a, b) := orbit (X : ℤ[X]) n
    a.Monic ∧ a.natDegree = 18 * 2 ^ n ∧ b.natDegree = 17 * 2 ^ n ∧
      a.nextCoeff = -34 * (2 : ℤ) ^ n := by
  induction n with
  | zero =>
    dsimp [orbit]
    have hd : (numerator (X : ℤ[X])).natDegree = 18 := by unfold numerator; compute_degree!
    refine ⟨by unfold numerator; monicity!, hd, ?_, ?_⟩
    · unfold denominator
      compute_degree!
    · rw [nextCoeff_of_natDegree_pos (by omega), hd]
      norm_num only [numerator, Nat.reduceSub, coeff_add, coeff_X_pow, ite_false, reduceCtorEq,
        zero_add, pow_zero, mul_one]
      compute_degree!
  | succ n ih =>
    let a := (orbit (X : ℤ[X]) n).1
    let b := (orbit (X : ℤ[X]) n).2
    obtain ⟨ha, hda, hdb, hta⟩ := ih
    change (a ^ 2 - 2 * b ^ 2).Monic ∧ _ ∧ _ ∧ _
    have h₁ : (a ^ 2).natDegree = 2 * (18 * 2 ^ n) := by rw [natDegree_pow, hda]
    have h₂ : (2 * b ^ 2).natDegree ≤ 2 * (17 * 2 ^ n) := by
      calc
        _ ≤ (b ^ 2).natDegree := natDegree_C_mul_le (2 : ℤ) _
        _ = _ := by rw [natDegree_pow, hdb]
    have hpow : 0 < 2 ^ n := pow_pos (by decide : 0 < 2) n
    have hlt : (2 * b ^ 2).natDegree < (a ^ 2).natDegree - 1 := by omega
    have hlt' : (2 * b ^ 2).natDegree < (a ^ 2).natDegree := by omega
    have hdeg := natDegree_sub_eq_left_of_natDegree_lt hlt'
    refine ⟨(ha.pow 2).sub_of_left (degree_lt_degree hlt'), ?_, ?_, ?_⟩
    · change (a ^ 2 - 2 * b ^ 2).natDegree = _
      rw [hdeg, h₁, pow_succ]
      ring
    · change (b ^ 2).natDegree = _
      rw [natDegree_pow, hdb, pow_succ]
      ring
    · change (a ^ 2 - 2 * b ^ 2).nextCoeff = _
      rw [nextCoeff_of_natDegree_pos (by omega), hdeg, coeff_sub, coeff_eq_zero_of_natDegree_lt hlt,
        sub_zero, ← nextCoeff_of_natDegree_pos (by omega), ha.nextCoeff_pow, hta, pow_succ]
      simp
      ring

private def margin (p : ℚ[X]) : ℚ := 17 * p.natDegree + 9 * p.nextCoeff

-- The margin is additive on monic factors. If its total is nonnegative,
-- some factor has nonnegative margin too.
private lemma factor_of_margin (s : Multiset ℚ[X]) (hm : ∀ q ∈ s, q.Monic)
    (hd : 0 < s.prod.natDegree) (h : 0 ≤ margin s.prod) :
    ∃ q ∈ s, 0 ≤ margin q := by
  induction s using Multiset.induction_on with
  | empty => simp at hd
  | cons q s ih =>
    have hq := hm q (Multiset.mem_cons_self ..)
    have hs (f) (hf : f ∈ s) := hm f (Multiset.mem_cons_of_mem hf)
    have hprod : s.prod.Monic := by
      simpa using monic_multiset_prod_of_monic s id hs
    by_cases hq₀ : 0 ≤ margin q
    · exact ⟨q, Multiset.mem_cons_self .., hq₀⟩
    have hadd : margin (q ::ₘ s).prod = margin q + margin s.prod := by
      simp [margin, hq.natDegree_mul hprod, hq.nextCoeff_mul hprod]
      ring
    have hpos : 0 < margin s.prod := by linarith only [h, hadd, hq₀]
    have hne : s.prod.natDegree ≠ 0 := by
      intro he
      simp [margin, nextCoeff, he] at hpos
    obtain ⟨f, hf, hfm⟩ := ih hs (Nat.pos_of_ne_zero hne) hpos.le
    exact ⟨f, Multiset.mem_cons_of_mem hf, hfm⟩

private lemma small_conjugate (n : ℕ) :
    ∃ z : ℂ, (orbit z n).1 = 0 ∧ IsIntegral ℤ z ∧ IsTotallyPositive z ∧
      trace z ≤ ((17 / 9 : ℝ) : ℂ) * degree z := by
  classical
  let a := (orbit (X : ℤ[X]) n).1
  let p := a.map (algebraMap ℤ ℚ)
  obtain ⟨ha, hdeg, _, hcoeff⟩ := size_orbit n
  have hp : p.Monic := ha.map _
  have hpdeg : p.natDegree = 18 * 2 ^ n := (ha.natDegree_map _).trans hdeg
  have hpnext : p.nextCoeff = -34 * (2 : ℚ) ^ n := by
    change (a.map _).nextCoeff = _
    rw [nextCoeff_map_eq_of_isUnit_leadingCoeff _ (by rw [ha.leadingCoeff]; exact isUnit_one),
      hcoeff]
    simp
  let s := UniqueFactorizationMonoid.normalizedFactors p
  have hs : s.prod = p := by
    simpa only [hp.leadingCoeff, C_1, one_mul] using leadingCoeff_mul_prod_normalizedFactors p
  have hmon (q : ℚ[X]) (hq : q ∈ s) := (Polynomial.mem_normalizedFactors_iff hp.ne_zero).mp hq
  have hmargin : 0 ≤ margin p := by
    rw [margin, hpdeg, hpnext]
    push_cast
    linarith
  obtain ⟨q, hqs, hqsmall⟩ := factor_of_margin s (fun q h ↦ (hmon q h).2.1)
    (by rw [hs, hpdeg]; positivity) (hs ▸ hmargin)
  obtain ⟨hirr, hqm, hdvd⟩ := hmon q hqs
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q (degree_pos_of_irreducible hirr).ne'
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hz hqm
  have hvanish {w : ℂ} (hw : aeval w q = 0) : aeval w a = 0 := by
    rw [← aeval_map_algebraMap ℚ w a]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hw
  have hi : IsIntegral ℤ z := ⟨a, ha, hvanish hz⟩
  refine ⟨z, (eval_orbit z n).symm.trans (hvanish hz), hi, ⟨hi.tower_top.isAlgebraic, ?_⟩, ?_⟩
  · intro w hw
    rw [← hmin, mem_aroots] at hw
    apply positive_pullback n (t := 0) (by constructor <;> norm_num)
    simpa using (eval_orbit w n).symm.trans (hvanish hw.2)
  · have hsum := (IsAlgClosed.splits (q.map (algebraMap ℚ ℂ))).nextCoeff_eq_neg_sum_roots_of_monic
        (hqm.map _)
    rw [nextCoeff_map_eq] at hsum
    have ht : trace z = -(q.nextCoeff : ℂ) := by
      rw [trace, ← hmin, aroots_def]
      change (q.nextCoeff : ℂ) = -_ at hsum
      rw [hsum, neg_neg]
    rw [ht, degree, ← hmin]
    have hreal : -(q.nextCoeff : ℝ) ≤ 17 / 9 * q.natDegree := by
      have hcast : (0 : ℝ) ≤ (margin q : ℝ) := by exact_mod_cast hqsmall
      unfold margin at hcast
      push_cast at hcast
      linarith
    exact_mod_cast hreal

/--
**Smith's theorem on the Schur–Siegel–Smyth trace problem.** The Schur–Siegel–Smyth constant
satisfies $\lambda_{\mathrm{SSS}} < 1.89831$; this is Theorem 1.1 of the source.

Source: A. Smith, `Algebraic integers with conjugates in a prescribed distribution`, Annals of Math, 200 (1) 2024. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2024-200-1-AlgebraicIntegers.lean Via leanprover/lean-eval@38361be, problem `annals_algebraic_integers`.
-/
public theorem theorem_1_1 : lambda_SSS < 1.89831 := by
  choose z hz hi hp ht using small_conjugate
  have hinj : Function.Injective z := by
    intro m n he
    rcases lt_trichotomy m n with h | h | h
    · exact ((no_later_zero _ (hz m) h) (he ▸ hz n)).elim
    · exact h
    · exact ((no_later_zero _ (hz n) h) (he ▸ hz m)).elim
  suffices lambda_SSS ≤ 17 / 9 by exact this.trans_lt (by norm_num)
  apply Real.sSup_le _ (by norm_num)
  intro c hc
  by_contra! h
  let ε := (c - 17 / 9) / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  have hb : 17 / 9 < c - ε := by dsimp [ε]; linarith
  apply (Set.infinite_range_of_injective hinj).not_finite
  apply (hc ε he).subset
  rintro _ ⟨n, rfl⟩
  refine ⟨hi n, hp n, (ht n).trans_lt ?_⟩
  have hd : 0 < degree (z n) := minpoly.natDegree_pos (hi n).tower_top
  exact_mod_cast mul_lt_mul_of_pos_right hb (Nat.cast_pos.mpr hd : (0 : ℝ) < degree (z n))

end AlgebraicIntegers

end MathlibExt.NumberTheory.AlgebraicIntegersWanted
