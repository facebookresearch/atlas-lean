/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import MathlibExt.Quantum.BernsteinVazirani
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
# Minimum-error state exclusion in the PBR game

## i. Overview

A uniform bit string selects independent qubits with amplitudes $c|0\rangle\pm s|1\rangle$.
A joint measurement names a string to rule out. It makes an error precisely when it names the
actual preparation. The formula below gives the minimum error for any number of preparations.

## ii. Key results

* `PBRExclusion.diagonal_certificate` gives a feasible dual operator and computes its trace.
* `PBRExclusion.minimum_error` gives the least uniform error over all string-labelled joint POVMs
  and a phase-modified Walsh measurement attaining that error on every individual input string.
* `PBRExclusion.perfect_exclusion_iff` gives the condition for a measurement never to name the
  actual preparation, including equality at the threshold.

## iii. Table of contents

* A. Product preparations and the exclusion error
* B. Phase-modified Walsh measurements
* C. Lower bound for every POVM
* D. Measurement attaining the minimum on both sides of the threshold

## iv. References

S. Bandyopadhyay, R. Jain, J. Oppenheim and C. Perry, *Conclusive exclusion of quantum states*,
Physical Review A 89 (2014), 022336, [DOI](https://doi.org/10.1103/PhysRevA.89.022336), read in
arXiv:1306.4683v3, §VI, (24)–(30), p. 5, and Appendix D, (D1)–(D9), pp. 15–17. The authors
credit Pusey, Barrett and Rudolph [10] for sufficiency of (27); that work was not consulted here.
Numerical solutions suggested (28), but the authors prove its optimality analytically. The
sum-of-squares verification of dual feasibility below is proved here.
-/

@[expose] public section

noncomputable section
open Matrix HermitianMat Complex Real Finset

open scoped Matrix ComplexOrder RealInnerProductSpace

namespace PBRExclusion

/-! ## A. Product preparations and the exclusion error -/

local notation "B" => (fun n : ℕ ↦ Fin n → Bool)

variable {n : ℕ}

/-- The all-zero computational-basis word. -/
private def o (n : ℕ) : B n := fun _ ↦ false

/-- The number of preparations (and outcomes), regarded as a real scalar. -/
private def N (n : ℕ) : ℝ := 2^n

private lemma card : (Fintype.card (B n) : ℝ) = N n := by simp [N]

private lemma posN : 0 < N n := by unfold N; positivity

/-- The one-qubit Walsh sign: negative only for two one bits. -/
private def t (a b : Bool) : ℝ := if a && b then -1 else 1

/-- **Walsh sign of two Boolean strings.** It is $-1$ if an odd number of coordinates
have a one in both strings, and $1$ otherwise.

Source: S. Bandyopadhyay et al., *Conclusive exclusion of quantum states*, Physical Review A 89
(2014), 022336, [DOI](https://doi.org/10.1103/PhysRevA.89.022336), read in
[arXiv:1306.4683v3, §VI, (26), (28), p. 5](https://arxiv.org/pdf/1306.4683v3#page=5). -/
abbrev character (i x : B n) : ℝ :=
  (MathlibExt.Quantum.BernsteinVazirani.chi i x).re

private lemma character_prod (i x : B n) :
    character i x = ∏ j, if i j && x j then (-1 : ℝ) else 1 := by
  have h : MathlibExt.Quantum.BernsteinVazirani.chi i x =
      ((∏ j, if i j && x j then (-1 : ℝ) else 1 : ℝ) : ℂ) := by
    rw [MathlibExt.Quantum.BernsteinVazirani.chi_eq_prod, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro j _
    cases i j <;> cases x j <;> simp
  rw [character, h, Complex.ofReal_re]

private lemma csq (i x : B n) : character i x * character i x = 1 := by
  rw [character_prod]
  change (∏ j, t (i j) (x j)) * (∏ j, t (i j) (x j)) = 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ ↦ by cases i j <;> cases x j <;> norm_num [t]

private lemma c0 (i : B n) : character i (o n) = 1 := by simp [character_prod, o]

private lemma orth (x y : B n) : ∑ i, character i x * character i y = if x = y then N n else 0 := by
  simp only [character_prod]
  change (∑ i : B n, (∏ j, t (i j) (x j)) * (∏ j, t (i j) (y j))) = _
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (a : Bool) ↦ t a (x j)*t a (y j))]
  have he (a b : Bool) : ∑ k : Bool, t k a*t k b = if a = b then 2 else 0 := by
    cases a <;> cases b <;> norm_num [t, Fintype.sum_bool]
  simp_rw [he]; by_cases h : x = y
  · simp [h, N]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (mem_univ j) (by simp [hj])

/-- **Computational amplitude before applying the label sign.** For a string $x$, multiply
$s$ on its one bits and $c$ on its zero bits. The resulting real amplitude is $c^{n-|x|}s^{|x|}$.

Source: S. Bandyopadhyay et al., *Conclusive exclusion of quantum states*, Physical Review A 89
(2014), 022336, [DOI](https://doi.org/10.1103/PhysRevA.89.022336), read in
[arXiv:1306.4683v3, §VI, (25)–(26), p. 5](https://arxiv.org/pdf/1306.4683v3#page=5). -/
def magnitude (c s : ℝ) (x : B n) : ℝ := ∏ j, if x j then s else c

private lemma r0 (c s : ℝ) : magnitude c s (o n) = c^n := by simp [magnitude, o]

private lemma rsum (c s : ℝ) : ∑ x : B n, magnitude c s x = (c+s)^n := by
  unfold magnitude
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b:Bool) ↦ if b then s else c)]
  simp [add_comm]

private lemma rnorm (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : ∑ x : B n, magnitude c s x ^2 = 1 := by
  simp only [magnitude, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b:Bool) ↦ (if b then s else c)^2)]
  simp [add_comm (s^2), h]

/-- **Product preparation labelled by a string.** Each bit selects $c|0\rangle+s|1\rangle$
or $c|0\rangle-s|1\rangle$, with $c ^ 2 + s ^ 2=1$. The amplitude at word $x$ is the product
amplitude before applying the label sign, multiplied by the Walsh sign of the label and $x$.

Source: S. Bandyopadhyay et al., *Conclusive exclusion of quantum states*, Physical Review A 89
(2014), 022336, [DOI](https://doi.org/10.1103/PhysRevA.89.022336), read in
[arXiv:1306.4683v3, §VI, (24)–(26), p. 5](https://arxiv.org/pdf/1306.4683v3#page=5). -/
def preparation (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (i : B n) : Ket (B n) :=
  ⟨fun x ↦ ((character i x * magnitude c s x : ℝ) : ℂ), by
  have he (x : B n) : ‖((character i x * magnitude c s x : ℝ) : ℂ)‖ ^2 = magnitude c s x ^2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, pow_two (character i x), csq, one_mul]
  simp_rw [he]; exact rnorm _ _ h⟩

/-- **Local factors of a PBR preparation.** The joint amplitude at a word $x$ factors over
positions: a zero in $x$ contributes $c$ and a one contributes either $s$ or $-s$, with the
sign determined by the preparation bit. Thus the input is a product even though the measurement
is allowed to act jointly on all qubits.

Source: S. Bandyopadhyay et al., *Conclusive exclusion of quantum states*, Physical Review A 89
(2014), 022336, [DOI](https://doi.org/10.1103/PhysRevA.89.022336), read in
[arXiv:1306.4683v3, §VI, (24)–(26), p. 5](https://arxiv.org/pdf/1306.4683v3#page=5). -/
lemma preparation_apply (c s : ℝ) (hn : c ^ 2 + s ^ 2 = 1) (i x : B n) :
    preparation c s hn i x = ((∏ j, if x j then (if i j then -s else s) else c : ℝ) : ℂ) := by
  change ((character i x * magnitude c s x : ℝ) : ℂ) = _
  congr 1; rw [character_prod]; unfold magnitude; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro j _; cases x j <;> cases i j <;> simp

/-- The pure density matrix of a string-selected product preparation. -/
private def rho (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (i : B n) := MState.pure (preparation c s h i)

/-- **Uniform false-exclusion probability.** The joint POVM outputs exactly one bit string,
with no inconclusive outcome. It is wrong when that string is the true preparation label. Average
the diagonal conditional Born probabilities over all equally likely strings.

Source: S. Bandyopadhyay et al., *Conclusive exclusion of quantum states*, Physical Review A 89
(2014), 022336, [DOI](https://doi.org/10.1103/PhysRevA.89.022336), read in
[arXiv:1306.4683v3, §VI, (24)–(30), p. 5](https://arxiv.org/pdf/1306.4683v3#page=5).
This is the error probability, the complement of the winning probability in (30). -/
def errorProbability (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (E : POVM (B n) (B n)) : ℝ :=
  (∑ i, (E.measure (MState.pure (preparation c s h i)) i : ℝ)) / (2 : ℝ)^n

/-! ## B. Phase-modified Walsh measurements -/

/-- The Hermitian operator of rank at most one of a possibly unnormalized amplitude vector. -/
private def outer {X : Type*} (x : X → ℂ) : HermitianMat X ℂ :=
  ⟨Matrix.vecMulVec x (star x), (Matrix.posSemidef_vecMulVec_self_star x).1⟩

private lemma outer_nn {X : Type*} (x : X → ℂ) : 0 ≤ outer x :=
  HermitianMat.zero_le_iff.mpr (Matrix.posSemidef_vecMulVec_self_star x)

/-- Unnormalized Walsh row with the conjugated phase mask on its coordinates. -/
private def row (h : B n → ℂ) (i x : B n) := (character i x:ℂ)*star (h x)

/-- **Walsh measurement with independent coordinate phases.** The outcome $i$ projects onto
the Walsh vector for $i$ with its $x$th coordinate multiplied by $\overline{h_x}$. All phases
have modulus one. The effects sum to the identity on the whole joint input space.

Source: S. Bandyopadhyay et al., *Conclusive exclusion of quantum states*, Physical Review A 89
(2014), 022336, [DOI](https://doi.org/10.1103/PhysRevA.89.022336), read in
[arXiv:1306.4683v3, §VI, (28), p. 5; App. D1, p. 16](https://arxiv.org/pdf/1306.4683v3#page=16).
The paper uses the sign mask in (28); the family with arbitrary unit phases is defined here. -/
def walshPOVM (h : B n → ℂ) (hu : ∀ x, Complex.normSq (h x) = 1) : POVM (B n) (B n) where
  mats i := let u := fun x ↦ (character i x : ℂ) * star (h x)
    ((2 : ℝ)^n)⁻¹ • (⟨Matrix.vecMulVec u (star u), (Matrix.posSemidef_vecMulVec_self_star u).1⟩ :
      HermitianMat (B n) ℂ)
  nonneg i := by exact smul_nonneg (inv_nonneg.mpr posN.le) (outer_nn (row h i))
  normalized := by
    apply Subtype.ext; change (∑ i, (N n)⁻¹ • outer (row h i)).mat = (1:Matrix (B n) (B n) ℂ)
    rw [← Finset.smul_sum]; ext x y; change ((N n)⁻¹ • (∑ i, outer (row h i)).mat) x y = _
    rw [mat_finset_sum, Matrix.smul_apply, Matrix.sum_apply]; simp only [Complex.real_smul]
    have he (i : B n) : (outer (row h i)).mat x y =
        ((character i x * character i y : ℝ) : ℂ) * (star (h x) * h y) := by
      change _ * star ((character i y:ℂ)*star (h y)) = _
      simp only [star_mul, Complex.conj_conj, row, Complex.ofReal_mul, Complex.star_def,
        Complex.conj_ofReal]
      ring
    simp_rw [he]; rw [← Finset.sum_mul, ← Complex.ofReal_sum, orth]; by_cases e : x = y
    · subst y; simp only [ite_true, Matrix.one_apply_eq]
      have hh : star (h x)*h x = 1 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hu, Complex.ofReal_one]
      rw [hh, mul_one]; push_cast; field_simp [(ne_of_gt (posN (n:=n)))]
    · simp [e, Matrix.one_apply_ne e]

private lemma rank_inner {X : Type*} [Fintype X] (u v : X → ℂ) :
    inner ℝ (outer u) (outer v) = Complex.normSq (∑ j, star (u j)*v j) := by
  rw [HermitianMat.inner_eq_re_trace]
  change ((Matrix.vecMulVec u (star u) * Matrix.vecMulVec v (star v)).trace).re = _
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul]
  change ((_ * _) : ℂ).re = _
  have hh : (star u ⬝ᵥ v) * (u ⬝ᵥ star v) = ((Complex.normSq (star u ⬝ᵥ v) : ℝ) : ℂ) := by
    rw [← Complex.mul_conj]; congr 1; simp [dotProduct, map_sum, map_mul]
  exact congrArg Complex.re hh

private lemma prob (c s : ℝ) (hn : c ^ 2 + s ^ 2 = 1) (h : B n → ℂ) (hu) (i : B n) :
    ((walshPOVM h hu).measure (rho c s hn i) i : ℝ) =
      Complex.normSq (∑ x, (magnitude c s x:ℂ)*h x)/N n := by
  change inner ℝ ((N n)⁻¹ • outer (row h i)) (outer (preparation c s hn i)) = _
  rw [real_inner_smul_left, rank_inner]
  have he (x : B n) : star (row h i x) * (preparation c s hn i x) = (magnitude c s x:ℂ)*h x := by
    have hh : ((character i x:ℂ)*(character i x:ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, csq, Complex.ofReal_one]
    change star ((character i x:ℂ)*star (h x))*((character i x*magnitude c s x : ℝ) : ℂ) = _
    simp only [star_mul, Complex.conj_conj, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul]
    linear_combination (norm := ring) (magnitude c s x:ℂ)*h x*hh
  simp_rw [he]; ring

/-- **Error of a phase-modified Walsh measurement.** For any unit mask $h$ and amplitudes
$c^2+s^2=1$, the probability of falsely excluding the true label equals
$2^{-n}|\sum_x r_x h_x|^2$ on every input. Here $r_x=c^{n-|x|}s^{|x|}$ is the amplitude
before applying the label sign. The dependence on the true label cancels.

Source: S. Bandyopadhyay et al., *Conclusive exclusion of quantum states*, Physical Review A 89
(2014), 022336, [DOI](https://doi.org/10.1103/PhysRevA.89.022336), read in
[arXiv:1306.4683v3, Appendix D2, pp. 16–17](https://arxiv.org/pdf/1306.4683v3#page=16).
The paper evaluates the mask (28); the formula for arbitrary unit phases is proved here. -/
theorem walsh_error (c s : ℝ) (hn : c ^ 2 + s ^ 2 = 1) (h : B n → ℂ)
    (hu : ∀ x, Complex.normSq (h x) = 1) (i : B n) :
    ((walshPOVM h hu).measure (MState.pure (preparation c s hn i)) i : ℝ) =
      Complex.normSq (∑ x, (magnitude c s x : ℂ) * h x) / (2 : ℝ)^n := by
  exact prob c s hn h hu i

/-! ## C. Lower bound for every POVM -/

section dual

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Magnitude vector with the distinguished coordinate deleted. -/
private def rest (e : X) (v : X → ℝ) (j : X) := if j = e then 0 else v j

/-- Sum of all magnitudes except the distinguished one. -/
private def mass (e : X) (v : X → ℝ) := ∑ j, rest e v j

/-- Distinguished magnitude minus the sum of the remaining magnitudes. -/
private def gap (e : X) (v : X → ℝ) := v e - mass e v

/-- Signed diagonal with the distinguished magnitude positive and all other magnitudes negated. -/
private def diagVal (e : X) (v : X → ℝ) (j : X) := if j = e then v j else -v j

/-- The diagonal dual witness before multiplying by the uniform prior. -/
private def dual (e : X) (v : X → ℝ) : HermitianMat X ℂ :=
  gap e v • HermitianMat.diagonal ℂ (diagVal e v)

private lemma sum_rest (e : X) (v : X → ℝ) : ∑ j, v j = v e + mass e v := by
  have h (j : X) : v j = (if j = e then v e else 0) + rest e v j := by
    by_cases hj : j = e <;> simp [rest, hj]
  calc
    _ = ∑ j, ((if j = e then v e else 0) + rest e v j) := Finset.sum_congr rfl fun j _ ↦ h j
    _ = _ := by simp [Finset.sum_add_distrib, mass]

private lemma dual_trace (e : X) (v : X → ℝ) : (dual e v).trace = (gap e v)^2 := by
  rw [dual, HermitianMat.trace_smul, HermitianMat.trace_diagonal]
  have h (j : X) : diagVal e v j = (if j = e then v e else 0) - rest e v j := by
    by_cases hj : j = e <;> simp [rest, diagVal, hj]
  simp_rw [h]; simp [Finset.sum_sub_distrib, gap, mass, sq]

/-- Signed two-coordinate vector supported on the distinguished coordinate and its neighbour. -/
private def edge (e : X) (sign : X → ℝ) (j x : X) : ℝ :=
  if x = e then 1 else if j = x then sign x else 0

/-- Vector with the remaining mass in the distinguished coordinate and signed amplitudes
elsewhere. -/
private def shifted (e : X) (v sign : X → ℝ) (x : X) := if x = e then mass e v else sign x*v x

/-- The Hermitian square of a real vector in complex coordinates has rank at most one. -/
private def square (f : X → ℝ) : HermitianMat X ℂ := outer (fun x ↦ (f x : ℂ))

omit [Fintype X] [DecidableEq X] in
private lemma sqEntry (f : X → ℝ) (x y : X) : (square f).mat x y = ((f x*f y : ℝ) : ℂ) := by
  change (f x:ℂ)* star (f y:ℂ) = _; simp

private lemma edge_sum (e : X) (v sign : X → ℝ) (x y : X) :
    ∑ j, rest e v j * (edge e sign j x * edge e sign j y) =
    if x = e then (if y = e then mass e v else v y*sign y) else
    if y = e then v x*sign x else if x = y then v x*(sign x * sign x) else 0 := by
  by_cases hx : x = e <;> by_cases hy : y = e <;> by_cases h : x = y <;>
    simp [edge, hx, hy, h, rest, mass, mul_ite, ite_mul]; aesop
-- Separate the distinguished coordinate. For nonnegative amplitudes and gap at least zero,
-- all edge coefficients are nonnegative; they vanish at zero gap.

private lemma sos (e : X) (v sign : X → ℝ) (h0 : sign e = 1) (hs : ∀ x, sign x * sign x = 1) :
    square (fun x ↦ sign x*v x) - dual e v = square (shifted e v sign) +
    gap e v • ∑ j, rest e v j • square (edge e sign j) := by
  apply Subtype.ext; ext x y
  change (square (fun x ↦ sign x*v x)).mat x y -
    (gap e v:ℂ)*(if x = y then (diagVal e v x:ℂ) else 0) = _
  change _ = (square (shifted e v sign)).mat x y +
    (gap e v:ℂ) * (∑ j, rest e v j • square (edge e sign j)).mat x y
  rw [mat_finset_sum, Matrix.sum_apply]
  simp only [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul, sqEntry,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add]
  rw [edge_sum]
  by_cases hx : x = e <;> by_cases hy : y = e <;> by_cases hh : x = y <;>
    simp_all [diagVal, shifted, gap, Complex.ofReal_sub, Complex.ofReal_mul] <;> ring_nf

private lemma dual_le (e : X) (v sign : X → ℝ) (hn : ∀ x, 0 ≤ v x) (hd : 0 ≤ gap e v)
    (h0 : sign e = 1) (hs : ∀ x, sign x * sign x = 1) :
    dual e v ≤ square (fun x ↦ sign x*v x) := by
  rw [← sub_nonneg, sos e v sign h0 hs]; apply add_nonneg (outer_nn _) (smul_nonneg hd _)
  apply Finset.sum_nonneg
  intro j _
  apply smul_nonneg _ (outer_nn _)
  unfold rest
  split_ifs <;> simp_all
end dual

/-- Excess of the all-zero amplitude over all the other amplitudes together. -/
private def delta (n : ℕ) (c s : ℝ) := 2 * c^n - (c+s)^n

private lemma gap_eq (n : ℕ) (c s : ℝ) : gap (o n) (magnitude c s) = delta n c s := by
  have h := sum_rest (o n) (magnitude c s)
  rw [r0, rsum] at h
  unfold gap delta
  rw [r0]
  linarith

private lemma error_lb (c s : ℝ) (hn : c ^ 2 + s ^ 2 = 1) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hd : 0 ≤ delta n c s) (E : POVM (B n) (B n)) :
    delta n c s^2 / N n ≤ errorProbability c s hn E := by
  let Y := dual (o n) (magnitude c s)
  have lower (i : B n) : inner ℝ (E.mats i) Y ≤ (E.measure (rho c s hn i) i : ℝ) := by
    change _ ≤ inner ℝ _ (square (fun x ↦ character i x*magnitude c s x))
    apply HermitianMat.inner_mono (E.nonneg i)
    exact dual_le (o n) (magnitude c s) (character i)
      (fun x ↦ Finset.prod_nonneg (fun j _ ↦ by split_ifs <;> assumption))
      (gap_eq n c s ▸ hd) (c0 i) (csq i)
  change _ / N n ≤ (∑ i, (E.measure (rho c s hn i) i : ℝ)) / N n
  apply div_le_div_of_nonneg_right _ posN.le
  have ht := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ lower i)
  rw [← sum_inner, E.normalized, HermitianMat.one_inner,
    show Y.trace = delta n c s ^2 from (dual_trace ..).trans (congrArg (·^2) (gap_eq ..))] at ht
  exact ht

/-- **Diagonal dual witness in the nonnegative-gap regime.** For the uniform product ensemble
with $c,s≥0$ and $c^2+s^2=1$, write $r_x=c^{n-|x|}s^{|x|}$, $a=c^n$ and $\Delta=2a-(c+s)^n$.
If $\Delta\ge0$, the diagonal
operator with entries $2^{-n}\Delta a$ at zero and $-2^{-n}\Delta r_x$ elsewhere is below
every prior-weighted input state. Its trace is $2^{-n}\Delta^2$.

Source: S. Bandyopadhyay et al., *Conclusive exclusion of quantum states*, Physical Review A 89
(2014), 022336, [DOI](https://doi.org/10.1103/PhysRevA.89.022336), read in
[arXiv:1306.4683v3, Appendix D, (D2)–(D9), pp. 16–17](https://arxiv.org/pdf/1306.4683v3#page=16).
The paper gives this diagonal witness and proves its feasibility. -/
theorem diagonal_certificate (n : ℕ) (c s : ℝ) (hn : c ^ 2 + s ^ 2 = 1) (hc : 0 ≤ c)
    (hs : 0 ≤ s) (hd : 0 ≤ 2 * c ^ n - (c + s) ^ n) :
    let gap := 2 * c^n - (c+s)^n
    let Y := ((2 : ℝ)^n)⁻¹ • (gap • HermitianMat.diagonal ℂ (fun x : B n ↦
      if x = (fun _ ↦ false) then magnitude c s x else -magnitude c s x))
    Y.trace = gap^2 / (2 : ℝ)^n ∧ ∀ i : B n,
      Y ≤ ((2 : ℝ)^n)⁻¹ • (MState.pure (preparation c s hn i)).M := by
  let A := delta n c s • HermitianMat.diagonal ℂ (diagVal (o n) (magnitude c s))
  have hA : A = dual (o n) (magnitude c s) := by unfold A dual; rw [gap_eq]
  change ((N n)⁻¹ • A).trace = (delta n c s)^2 / N n ∧
    ∀ i, (N n)⁻¹ • A ≤ (N n)⁻¹ • (rho c s hn i).M
  rw [hA]; constructor
  · rw [HermitianMat.trace_smul, dual_trace, gap_eq]; ring
  · intro i
    change (N n)⁻¹ • dual (o n) (magnitude c s) ≤ (N n)⁻¹ • square (fun x ↦
      character i x * magnitude c s x)
    apply smul_le_smul_of_nonneg_left _ (inv_nonneg.mpr posN.le)
    exact dual_le (o n) (magnitude c s) (character i)
      (fun x ↦ Finset.prod_nonneg (fun j _ ↦ by split_ifs <;> assumption))
      (gap_eq n c s ▸ hd) (c0 i) (csq i)

/-! ## D. Measurement attaining the minimum on both sides of the threshold -/

/-- Candidate false-exclusion probability, clipping the amplitude gap at zero. -/
private def cost (n : ℕ) (c s : ℝ) := (max 0 (delta n c s))^2 / N n

/-- Phase mask equal to one at the distinguished word and minus one elsewhere. -/
private def flip (e x : B n) : ℂ := if x = e then 1 else -1

private lemma flip_unit (x : B n) : Complex.normSq (flip (o n) x) = 1 := by
  unfold flip; split_ifs <;> norm_num

private lemma update_sum {X : Type*} [Fintype X] [DecidableEq X] (f : X → ℂ) (e : X) (a : ℂ) :
    (∑ x, if x = e then a else f x) = a + (∑ x, f x) - f e := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e),
    ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ e)]
  simp only [ite_true]
  have h (x : X) (hx : x ∈ Finset.univ.erase e) : (if x = e then a else f x) = f x :=
    ite_eq_right (Finset.ne_of_mem_erase hx)
  rw [Finset.sum_congr rfl h]; ring

private lemma flip_prob (c s : ℝ) (hn : c ^ 2 + s ^ 2 = 1) (i : B n) :
    ((walshPOVM (flip (o n)) flip_unit).measure (rho c s hn i) i : ℝ) = (delta n c s)^2 / N n := by
  rw [prob]
  have he (x : B n) : (magnitude c s x : ℂ) * flip (o n) x =
      if x = o n then (c:ℂ)^n else -(magnitude c s x:ℂ) := by
    by_cases h : x = o n <;> simp [flip, h, r0]
  simp_rw [he]; rw [update_sum, Finset.sum_neg_distrib, ← Complex.ofReal_sum, rsum, r0]
  have hh : (c:ℂ)^n + -(((c+s)^n : ℝ) : ℂ) - -((c^n : ℝ) : ℂ) = (delta n c s:ℂ) := by
    unfold delta; push_cast; ring
  rw [hh, Complex.normSq_ofReal]; ring

/-- Product of one copy of the phase for each one bit of the computational word. -/
private def phaseProd (z : ℂ) (x : B n) := ∏ j, if x j then z else 1

private lemma gsum (z : ℂ) (c s : ℝ) :
    ∑ x : B n, (magnitude c s x:ℂ)*phaseProd z x = ((c:ℂ)+s*z)^n := by
  unfold magnitude phaseProd; simp only [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Bool) ↦
    ((if a then s else c : ℝ) : ℂ) * (if a then z else 1))]
  simp [add_comm]

/-- Unit complex phase on the path from zero angle to pi. -/
private def rot (t : ℝ) := Complex.exp ((t:ℂ)*I)

/-- Phase-weighted sum of the amplitudes outside the all-zero word. -/
private def G (n : ℕ) (c s t : ℝ) := ((c:ℂ)+s*rot t)^n-(c:ℂ)^n
-- The off-zero sum has modulus at least cⁿ at angle zero and at most cⁿ at angle pi.
-- Match it in modulus, then choose the remaining phase to cancel it.

private lemma rotate_zero (c s : ℝ) (hc : 0 < c) (hs : 0 ≤ s) (hsc : s ≤ c) (hd : delta n c s ≤ 0) :
    ∃ h : B n → ℂ, (∀ x, Complex.normSq (h x) = 1) ∧ ∑ x, (magnitude c s x:ℂ)*h x = 0 := by
  let a := c^n; have ha : 0 < a := pow_pos hc _
  have hg0 : G n c s 0 = (((c+s)^n-a : ℝ) : ℂ) := by simp [G, rot, a]
  have hgp : G n c s Real.pi = (((c-s)^n-a : ℝ) : ℂ) := by simp [G, rot, a, sub_eq_add_neg]
  have h1 : ‖G n c s 0‖ ≥ a := by
    rw [hg0, Complex.norm_real, Real.norm_eq_abs]
    unfold delta at hd
    change 2*a-(c+s)^n ≤ 0 at hd
    linarith [le_abs_self ((c+s)^n-a)]
  have h2 : ‖G n c s Real.pi‖ ≤ a := by
    rw [hgp, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hle : (c-s)^n ≤ c^n := pow_le_pow_left₀ (sub_nonneg.mpr hsc) (by linarith) _
    constructor <;> linarith [pow_nonneg (sub_nonneg.mpr hsc) n]
  have hcont : Continuous (fun t ↦ ‖G n c s t‖) := by unfold G rot; fun_prop
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' Real.pi_pos.le hcont.continuousOn
    (show a ∈ Set.Icc _ _ from ⟨h2, h1⟩)
  let z := rot t; let u := -G n c s t / (a:ℂ)
  let h (x : B n) := if x = o n then u else phaseProd z x
  have hu : ‖u‖=1 := by simp [u, ht, Complex.norm_real, abs_of_pos ha, ha.ne']
  have hz : ‖z‖=1 := by simp [z, rot]
  have hunit (x : B n) : Complex.normSq (h x) = 1 := by
    rw [Complex.normSq_eq_norm_sq]; by_cases he : x = o n
    · simp [h, he, hu]
    · have hh : ‖phaseProd z x‖=1 := by
        unfold phaseProd
        rw [norm_prod]
        apply Finset.prod_eq_one
        intro j _
        cases x j <;> simp [hz]
      simp [h, he, hh]
  refine ⟨h, hunit, ?_⟩
  have he (x : B n) : (magnitude c s x : ℂ) * h x =
      if x = o n then (a:ℂ)*u else (magnitude c s x:ℂ)*phaseProd z x := by
    by_cases hx : x = o n <;> simp [h, hx, a, r0]
  simp_rw [he]; rw [update_sum, gsum, r0]
  have ho : phaseProd z (o n) = 1 := by simp [phaseProd, o]
  rw [ho, mul_one]; change (a:ℂ)*(-G n c s t/(a:ℂ))+((c:ℂ)+s*rot t)^n-(a:ℂ) = 0
  rw [show (a:ℂ)*(-G n c s t/(a:ℂ)) = -G n c s t by field_simp [ne_of_gt ha]]
  unfold G a
  push_cast
  ring

private lemma opt (c s : ℝ) (hn : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s) (hsc : s ≤ c) :
    IsLeast {p : ℝ | ∃ E : POVM (B n) (B n), errorProbability c s hn E = p} (cost n c s) ∧
    ∃ (h : B n → ℂ) (hu : ∀ x, Complex.normSq (h x) = 1),
      ∀ i, ((walshPOVM h hu).measure (rho c s hn i) i : ℝ) = cost n c s := by
  have hc : 0 < c := by
    by_contra! he
    have hcz : c = 0 := le_antisymm he (hs.trans hsc)
    have hsz : s = 0 := le_antisymm (hsc.trans he) hs
    norm_num [hcz, hsz] at hn
  have exists_w : ∃ (h : B n → ℂ) (hu : ∀ x, Complex.normSq (h x) = 1),
      ∀ i, ((walshPOVM h hu).measure (rho c s hn i) i : ℝ) = cost n c s := by
    by_cases hd : 0 ≤ delta n c s
    · refine ⟨flip (o n), flip_unit, fun i ↦ ?_⟩; rw [flip_prob, cost, max_eq_right hd]
    · obtain ⟨h, hu, hz⟩ := rotate_zero c s hc hs hsc (le_of_not_ge hd)
      refine ⟨h, hu, fun i ↦ ?_⟩; rw [prob, hz, cost, max_eq_left (le_of_not_ge hd)]; simp
  refine ⟨⟨?_, ?_⟩, exists_w⟩
  · obtain ⟨h, hu, he⟩ := exists_w
    refine ⟨walshPOVM h hu, ?_⟩
    change (∑ i, ((walshPOVM h hu).measure (rho c s hn i) i : ℝ)) / N n = _
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card]
    field_simp [posN.ne']
  · rintro _ ⟨E, rfl⟩; unfold cost; by_cases hd : 0 ≤ delta n c s
    · rw [max_eq_right hd]; exact error_lb _ _ _ hc.le hs hd _
    · rw [max_eq_left (le_of_not_ge hd)]
      norm_num only [Nat.reducePow, zero_div, pow_two, zero_mul]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Prob.zero_le_coe) posN.le

/-- **Sharp error probability in the PBR exclusion game.** For $n$ independent qubits, a
uniform string selects $c|0\rangle\pm s|1\rangle$ in each position, with $c\ge s\ge0$ and
$c ^ 2 + s ^ 2=1$. Among all joint string-labelled POVMs, the minimum probability of ruling out the
actual string is $2^{-n}\max(0,2c^n-(c+s)^n)^2$. A phase-modified Walsh measurement attains
this error on every individual input, including at the perfect-exclusion threshold. For zero
qubits there is just one label, and this formula gives error one.

Source: S. Bandyopadhyay et al., *Conclusive exclusion of quantum states*, Physical Review A 89
(2014), 022336, [DOI](https://doi.org/10.1103/PhysRevA.89.022336), read in
[arXiv:1306.4683v3, §VI, (24)–(30), p. 5](https://arxiv.org/pdf/1306.4683v3#page=5)
and Appendix D, (D2)–(D9), pp. 16–17. The authors prove the positive-error optimum analytically
and credit Pusey, Barrett and Rudolph [10] for sufficiency of (27); [10] was not consulted
here. The zero-error phase-modified Walsh measurement, including the threshold case, is proved
here. -/
theorem minimum_error (n : ℕ) (c s : ℝ) (hn : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s) (hsc : s ≤ c) :
    let value := (max 0 (2*c^n-(c+s)^n))^2 / (2 : ℝ)^n
    IsLeast {p : ℝ | ∃ E : POVM (B n) (B n), errorProbability c s hn E = p} value ∧
      ∃ (h : B n → ℂ) (hu : ∀ x, Complex.normSq (h x) = 1), ∀ i,
        ((walshPOVM h hu).measure (MState.pure (preparation c s hn i)) i : ℝ) = value := by
  exact opt _ _ _ hs hsc

/-- **Threshold for perfect joint exclusion.** A joint measurement never names the actual
preparation, for any bit string, exactly when $(c+s)^n\ge2c^n$ for the normalized amplitudes
$c\ge s\ge0$. Equality is sufficient. There is no inconclusive branch.

Source: S. Bandyopadhyay et al., *Conclusive exclusion of quantum states*, Physical Review A 89
(2014), 022336, [DOI](https://doi.org/10.1103/PhysRevA.89.022336), read in
[arXiv:1306.4683v3, §VI, (27)–(30), p. 5](https://arxiv.org/pdf/1306.4683v3#page=5).
The authors attribute sufficiency to Pusey, Barrett and Rudolph [10] and prove necessity in
Appendix D, (D8)–(D9), p. 17; [10] was not consulted here. Sufficiency, via an explicit
phase-modified Walsh measurement, is proved here. -/
theorem perfect_exclusion_iff (n : ℕ) (c s : ℝ) (hn : c ^ 2 + s ^ 2 = 1)
    (hs : 0 ≤ s) (hsc : s ≤ c) :
    (∃ E : POVM (B n) (B n), ∀ i, (E.measure (MState.pure (preparation c s hn i)) i : ℝ) = 0) ↔
      2 * c^n ≤ (c+s)^n := by
  have hp := posN (n := n)
  obtain ⟨low, h, hu, he⟩ := opt (n := n) c s hn hs hsc
  constructor
  · rintro ⟨E, hE⟩
    have hz : errorProbability c s hn E = 0 := by simp [errorProbability, hE]
    have hv := low.2 (show (0 : ℝ) ∈ _ from ⟨E, hz⟩)
    by_contra! hlt
    have hd : 0 < delta n c s := sub_pos.mpr hlt
    change (max 0 (delta n c s))^2 / N n ≤ 0 at hv
    rw [max_eq_right hd.le] at hv; exact (not_lt_of_ge hv) (div_pos (sq_pos_of_pos hd) hp)
  · intro hx
    have hd : delta n c s ≤ 0 := sub_nonpos.mpr hx
    exact ⟨walshPOVM h hu, fun i ↦ (he i).trans (by simp [cost, max_eq_left hd])⟩

end PBRExclusion
