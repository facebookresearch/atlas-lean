/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Operators.Unitary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# The two-qutrit CGLMP Bell operator for fixed Fourier measurements

A nonmaximally entangled state scores strictly higher than the standard maximally entangled
state for the same four local settings.

## i. Overview

Each party has two settings and three outcomes. The CGLMP score uses differences of the
outcomes modulo three. A local behavior is a mixture of assignments prescribing all four
answers, and its score is at most two. For the fixed measurements of Acín, Durt, Gisin and
Latorre, the score of any two-qutrit density matrix $\rho$ is $\operatorname{tr}(B\rho)$.
The matrix $B$ is obtained by conjugating computational projectors by the local phase and
Fourier gates, then summing the eight signed outcome differences. Fourier orthogonality
separates three sectors indexed by the difference of the two input labels modulo three.

In the diagonal sector $00,11,22$ the nearest-neighbor entries are $c=2/\sqrt3$ and the endpoint
coupling is $2$. The characteristic polynomial is $(t+2)(t^2-2t-8/3)$. The other two sectors
have eigenvalues $-c,0,c$. A positive-semidefinite certificate for $\lambda I-B$, where
$\lambda=1+\sqrt{11/3}$, bounds the score on the entire mixed-state space. The normalized
state proportional to $|00\rangle+\gamma|11\rangle+|22\rangle$, $\gamma=(\sqrt{11}-\sqrt3)/2$,
attains the bound; its first marginal is not uniform. The equal-amplitude state scores
$4(3+2\sqrt3)/9<\lambda$. This optimizes the state with the measurement settings held fixed,
not the measurement settings themselves.

## ii. Key results

* `QutritBell.local_bound` gives the local bound and an attaining assignment.
* `QutritBell.born_score` identifies the score of the joint Born probabilities with the Bell trace.
* `QutritBell.bell_blocks` and `QutritBell.block_determinants` compute the three blocks exactly.
* `QutritBell.sharp_bound` proves the mixed-state bound and gives an attaining ket.
* `QutritBell.maximally_entangled_score` gives the strictly smaller value of the standard pair.

## iii. Table of contents

* A. The score and local behaviors
* B. Fixed Fourier measurements and the Bell operator
* C. Block reduction and sharpness

## iv. References

A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2):
(1), p. 1; (2)–(3) and (6), p. 2; (7)–(9), p. 3; Appendix (21)–(22), p. 6, and (23)–(25),
p. 7. The paper credits Collins, Gisin, Linden, Massar and Popescu [1] and Kaszlikowski et al.
[2] for the inequality (as attributed, not read).
-/

@[expose] public section

noncomputable section

open Matrix Complex Finset
open scoped Matrix Kronecker ComplexOrder Fin.CommRing

namespace QutritBell

/-! ## A. The score and local behaviors -/

/-- Qutrit basis labels and outcomes. -/
private abbrev Q :=
  Fin 3

/-- Twelfth-root phase exponents modulo twelve. -/
private abbrev E :=
  Fin 12

/-- Product computational basis of the two qutrits. -/
private abbrev R :=
  Q × Q

/-- Square complex matrices on a finite basis. -/
private abbrev M (d : Type*) :=
  Matrix d d ℂ

/-- The four predetermined local outputs in setting order. -/
private abbrev S :=
  Q × Q × Q × Q

/-- Signed combination of the eight offset-event values. -/
private def comb {T : Type*} [AddGroup T] (f : Bool → Bool → Q → T) : T :=
  (f false false 0 - f false false 2) + (f true false 2 - f true false 0) +
      (f true true 0 - f true true 2) +
    (f false true 0 - f false true 1)

/-- The score in offset-event notation. -/
private def score (p : Bool → Bool → Q → Q → ℝ) : ℝ :=
  comb fun x y s ↦ ∑ v, p x y (v + s) v

/-- **CGLMP score for three outcomes.** For a real table $p_{xy}(u,v)$, indexed by Alice's
setting $x$ and Bob's setting $y$ (`false` and `true` standing for settings 1 and 2) and by
Alice's outcome $u$ and Bob's outcome $v$ in $\{0,1,2\}$, let $D_{xy}(s)=\sum_v p_{xy}(v+s,v)$,
with indices modulo three. The score is
$D_{11}(0)-D_{11}(-1)+D_{21}(-1)-D_{21}(0)+D_{22}(0)-D_{22}(-1)+D_{12}(0)-D_{12}(1)$.
For a table of joint outcome probabilities conditional on the settings, $D_{xy}(s)$ is the
probability that Alice's outcome minus Bob's is $s$ modulo three.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=2),
(2), p. 2.
The inequality is due to CGLMP [1] (not read; unverified) and Kaszlikowski et al. [2]
(not read; unverified). -/
def cglmp (p : Bool → Bool → Fin 3 → Fin 3 → ℝ) : ℝ :=
  let d := fun x y (s : Fin 3) ↦ ∑ v, p x y (v + s) v
  (d false false 0 - d false false 2) + (d true false 2 - d true false 0) +
    (d true true 0 - d true true 2) + (d false true 0 - d false true 1)

/-- Alice’s predetermined answer at one setting. -/
private def aAns (w : S) (x : Bool) : Q :=
  if x then w.2.1 else w.1

/-- Bob’s predetermined answer at one setting. -/
private def bAns (w : S) (y : Bool) : Q :=
  if y then w.2.2.2 else w.2.2.1

/-- Local probability table for a distribution of response tuples. -/
private def loc (p : ProbDistribution S) (x y : Bool) (u v : Q) : ℝ :=
  ∑ w, (p w : ℝ) * (if aAns w x = u ∧ bAns w y = v then 1 else 0)

/-- Integer score of one deterministic assignment. -/
private def dval (w : S) : ℤ :=
  comb fun x y s ↦ if aAns w x = bAns w y + s then 1 else 0

private lemma vertex : (∀ w, dval w ≤ 2) ∧ dval (0, 0, 0, 0) = 2 := by decide

private lemma mixScore (p : ProbDistribution S) :
    score (loc p) = ∑ w, (p w : ℝ) * (dval w : ℝ) := by
  have eo (x y : Bool) (s : Q) :
    ∑ v, loc p x y (v + s) v =
      ∑ w, (p w : ℝ) * (if aAns w x = bAns w y + s then 1 else 0) := by
    unfold loc; rw [sum_comm]; apply sum_congr rfl; intro w _; rw [← Finset.mul_sum]
    congr 1; rw [sum_eq_single (bAns w y)]
    · simp
    · intro v _ h; simp [Ne.symm h]
    · simp
  unfold score; simp_rw [eo]; unfold comb
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  calc
    _ = ∑ w, (p w : ℝ) * (dval w : ℝ) := by
      apply sum_congr rfl; intro w _
      unfold dval comb; push_cast; ring

private lemma localBound (p : ProbDistribution S) : score (loc p) ≤ 2 := by
  rw [mixScore]
  calc
    _ ≤ ∑ w, (p w : ℝ) * 2 :=
      sum_le_sum fun w _ ↦
        mul_le_mul_of_nonneg_left (by exact_mod_cast vertex.1 w) (p w).property.1
    _ = 2 := by rw [← Finset.sum_mul, p.normalized, one_mul]

private lemma locsat : score (loc (ProbDistribution.constant (0, 0, 0, 0))) = 2 := by
  rw [mixScore]; simp [apply_ite, ite_mul, vertex.2]

/-- **Local joint behavior.** Draw one assignment $(a_1,a_2,b_1,b_2)$ from an arbitrary
probability distribution on the 81 possible assignments of four ternary answers. Each party
returns its own answer at its own setting; the distribution is independent of the settings.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=2),
(2), p. 2.
This explicit finite local model is defined here. -/
def localTable (p : ProbDistribution (Fin 3 × Fin 3 × Fin 3 × Fin 3))
    (x y : Bool) (u v : Fin 3) : ℝ :=
  ∑ w, (p w : ℝ) * (if (if x then w.2.1 else w.1) = u ∧ (if y then w.2.2.2 else w.2.2.1) = v
    then 1 else 0)

/-- **Sharp local bound.** Every mixture of deterministic assignments of three-valued
answers to two settings on each side has CGLMP score at most two. The assignment that always
returns zero on both sides attains two.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=2),
(2), p. 2.
The bound for local-variable models is attributed there to CGLMP [1] and Kaszlikowski et
al. [2] (as attributed, not read). Its attainment by the all-zero assignment is proved here. -/
theorem local_bound (p : ProbDistribution (Fin 3 × Fin 3 × Fin 3 × Fin 3)) :
    cglmp (localTable p) ≤ 2 ∧ cglmp (localTable (ProbDistribution.constant (0, 0, 0, 0))) = 2 :=
  ⟨localBound p, locsat⟩

/-! ## B. Fixed Fourier measurements and the Bell operator -/

/-- The positive square root of three in complex scalars. -/
private def rt : ℂ :=
  Real.sqrt 3

private lemma rt2 : rt ^ 2 = 3 := by
  unfold rt
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- The twelfth root at angle $\pi/6$. -/
private def z : ℂ :=
  (rt + I) / 2

/-- Unit phase for a residue modulo twelve. -/
private def phase (k : E) : ℂ :=
  z ^ k.val

/-- Integer coefficients of twice each phase in coordinates $1,\sqrt3,i,i\sqrt3$. -/
private def coeff (k : E) : ℤ × ℤ × ℤ × ℤ :=
  ![(2, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 0, 2, 0), (-1, 0, 0, 1),
      (0, -1, 1, 0), (-2, 0, 0, 0), (0, -1, -1, 0), (-1, 0, 0, -1), (0, 0, -2, 0),
      (1, 0, 0, -1), (0, 1, -1, 0)]
    k

/-- Complex value of a tuple of exact radical coefficients. -/
private def val (q : ℤ × ℤ × ℤ × ℤ) : ℂ :=
  q.1 + rt * q.2.1 + I * (q.2.2.1 + rt * q.2.2.2)

private lemma recu (k : E) : val (coeff (k + 1)) = z * val (coeff k) := by
  fin_cases k <;> norm_num [coeff, val, z, Fin.reduceFinMk] <;> ring_nf <;>
      norm_num [rt2] <;>
    ring

private lemma vals (k : E) : phase k = val (coeff k) / 2 := by
  obtain ⟨n, hn⟩ := k
  induction n with
  | zero => norm_num [phase, coeff, val]
  | succ n ih =>
    have h : n < 12 := by omega
    let j : E := ⟨n, h⟩
    have hj : (⟨n + 1, hn⟩ : E) = j + 1 := by
      apply Fin.ext
      change n + 1 = (n + 1) % 12; rw [Nat.mod_eq_of_lt hn]
    change z ^ (n + 1) = _
    rw [hj, pow_succ, show z ^ n = val (coeff j) / 2 from ih h, recu]; ring

private lemma z12 : z ^ 12 = 1 := by
  have e := vals (11 : E)
  change z ^ 11 = _ at e
  rw [show 12 = 11 + 1 by decide, pow_succ, e, mul_comm, mul_div_assoc', ← recu]
  norm_num [val, coeff]

private lemma phadd (a b : E) : phase (a + b) = phase a * phase b := by
  unfold phase
  change z ^ ((a.val + b.val) % 12) = _; rw [← pow_add]
  exact (pow_eq_pow_mod _ z12).symm

private lemma phstar (k : E) : star (phase k) = phase (-k) := by
  rw [vals, vals]
  fin_cases k <;> norm_num [coeff, val, rt]; ring

/-- Zero-based qutrit label represented modulo twelve. -/
private def tag (j : Q) : E :=
  ⟨j.val, by omega⟩

private lemma cyctag (u v : Q) : 4 * tag (u + v) = 4 * (tag u + tag v) := by
  decide +revert

private lemma fourSum (d : E) :
    (∑ u : Q, phase (4 * tag u * d)) = if 4 * d = 0 then 3 else 0 := by
  simp_rw [vals]
  fin_cases d <;> norm_num [Fin.sum_univ_three, tag, coeff, val] <;> ring

/-- Local phase exponent per unit input label. -/
private def step (bob setting : Bool) : E :=
  if bob then (if setting then -1 else 1) else (if setting then 2 else 0)

/-- Phase exponent in one row and column of an analyzer. -/
private def exponent (bob setting : Bool) (u j : Q) : E :=
  step bob setting * tag j + (if bob then -1 else 1) * 4 * tag u * tag j

/-- Normalized local Fourier analyzer with its pre-Fourier phase. -/
private def amp (bob setting : Bool) : M Q :=
  .of fun u j ↦ (Real.sqrt 3 : ℂ)⁻¹ * phase (exponent bob setting u j)

private lemma sc : star rt = rt := by simp [rt]

private lemma inv2 : rt⁻¹ * rt⁻¹ = 1 / 3 := by rw [← mul_inv, ← pow_two, rt2]; ring

private lemma unit (bob setting : Bool) : (amp bob setting) ∈ Matrix.unitaryGroup Q ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (amp bob setting)ᴴ * amp bob setting = 1; ext a b; rw [Matrix.mul_apply]
  let d := tag b - tag a; let sig : E := if bob then -1 else 1
  have term (u : Q) :
    (amp bob setting)ᴴ a u * amp bob setting u b =
      (1 / 3 : ℂ) * phase (step bob setting * d) * phase (4 * tag u * (sig * d)) := by
    have ex :
      -exponent bob setting u a + exponent bob setting u b =
        step bob setting * d + 4 * tag u * (sig * d) :=
      by unfold exponent d sig; ring
    change
      star (rt⁻¹ * phase (exponent bob setting u a)) *
          (rt⁻¹ * phase (exponent bob setting u b)) =
        _
    rw [star_mul', star_inv₀, sc, phstar]
    calc
      _ =
          (rt⁻¹ * rt⁻¹) *
            phase (-exponent bob setting u a + exponent bob setting u b) :=
        by rw [phadd]; ring
      _ = _ := by rw [inv2, ex, phadd]; ring
  simp_rw [term]; rw [← Finset.mul_sum, fourSum]
  have he : 4 * (sig * d) = 0 ↔ a = b := by
    clear term; dsimp [sig, d]; clear sig d
    decide +revert
  simp only [he]; by_cases h : a = b
  · subst b; simp [d, phase]
  · simp [h]

private lemma zexp : z = Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast; unfold z rt; ring

private lemma expEntry (bob setting : Bool) (u j : Q) :
    amp bob setting u j =
      rt⁻¹ *
        Complex.exp
          (((exponent bob setting u j).val : ℂ) * (((Real.pi / 6 : ℝ) : ℂ) * I)) :=
  by change rt⁻¹ * z ^ _ = _; rw [zexp, Complex.exp_nat_mul]

/-- **Fixed Fourier analyzer.** Multiply each input label $j$ by the phase $e^{ij\theta}$,
then apply the normalized Fourier matrix on Alice's side and its complex conjugate on Bob's.
The two choices for $\theta$ are $0,\pi/3$ on Alice's side and $\pi/6,-\pi/6$ on Bob's.
Rows index measurement outcomes and columns index input labels.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=2),
(3), (6), p. 2, and (21), p. 6. -/
def fourierGate (bob second : Bool) : Matrix.unitaryGroup (Fin 3) ℂ :=
  let k := fun j : Fin 3 ↦ (⟨j.val, by omega⟩ : Fin 12)
  let a : Fin 12 := if bob then (if second then -1 else 1) else (if second then 2 else 0)
  let sign : Fin 12 := if bob then -1 else 1
  let z : ℂ := ((Real.sqrt 3 : ℂ) + I) / 2
  ⟨Matrix.of (fun u j ↦ (Real.sqrt 3 : ℂ)⁻¹ * z ^ (a * k j + sign * 4 * k u * k j).val),
    by exact unit bob second⟩

/-- **Fourier phases in twelfths of a turn.** The entry in output row $u$, input column $j$
is $e^{i\pi m/6}/\sqrt3$. The exponent $m$ modulo twelve is the local setting exponent times
$j$, plus $4uj$ for Alice and minus $4uj$ for Bob. The setting exponents in order are
$0,2$ for Alice and $1,-1$ for Bob.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=2),
(3), (6), p. 2, and (21), p. 6.
This twelfth-root form is derived here. -/
lemma fourier_phases (bob second : Bool) (u j : Fin 3) :
    let k := fun i : Fin 3 ↦ (⟨i.val, by omega⟩ : Fin 12)
    let a : Fin 12 := if bob then (if second then -1 else 1) else (if second then 2 else 0)
    let m := a * k j + (if bob then -1 else 1) * 4 * k u * k j
    (fourierGate bob second).val u j = (Real.sqrt 3 : ℂ)⁻¹ *
      Complex.exp ((m.val : ℂ) * (((Real.pi / 6 : ℝ) : ℂ) * I)) := expEntry bob second u j

/-- Tensor product of the two local measurement unitaries. -/
private def V (x y : Bool) : M R :=
  amp false x ⊗ₖ amp true y

/-- Conjugated computational projector for a pair of outcomes. -/
private def ef (x y : Bool) (u v : Q) : M R :=
  ((V x y)ᴴ * Matrix.single (u, v) (u, v) 1) * (V x y)

private lemma entry (x y : Bool) (u v : Q) (a b : R) :
    ef x y u v a b =
      (1 / 9 : ℂ) *
        phase
          ((exponent false x u b.1 - exponent false x u a.1) +
            (exponent true y v b.2 - exponent true y v a.2)) := by
  have comp : ef x y u v a b = star (V x y (u, v) a) * V x y (u, v) b := by
    rw [ef, Matrix.mul_apply, Finset.sum_eq_single (u, v)]
    · rw [Matrix.mul_single_apply_same]; simp [Matrix.conjTranspose_apply]
    · intro k _ hk; rw [Matrix.mul_single_apply_of_ne 1 (u, v) (u, v) a k hk _]; simp
    · simp
  rw [comp]
  simp only [V, Matrix.kroneckerMap_apply, amp, Matrix.of_apply,
    show (Real.sqrt 3 : ℂ) = rt from rfl, star_mul', star_inv₀, phstar, sc,
    sub_eq_add_neg, phadd]
  ring_nf
  norm_num [inv_pow,
    show rt ^ 4 = 9 by rw [show 4 = 2 * 2 by decide, pow_mul, rt2]; norm_num]
  ring

/-- Joint effect of an outcome difference modulo three. -/
private def off (x y : Bool) (s : Q) : M R :=
  ∑ v, ef x y (v + s) v

private lemma offEntry (x y : Bool) (s : Q) (a b : R) :
    let p := tag b.1 - tag a.1
    let q := tag b.2 - tag a.2
    off x y s a b =
      (if 4 * (p - q) = 0 then
        (1 / 3 : ℂ) * phase (step false x * p + step true y * q + 4 * tag s * p)
      else 0) := by
  dsimp only; let p := tag b.1 - tag a.1; let q := tag b.2 - tag a.2
  have e (v : Q) :
    (exponent false x (v + s) b.1 - exponent false x (v + s) a.1) +
        (exponent true y v b.2 - exponent true y v a.2) =
      (step false x * p + step true y * q + 4 * tag s * p) + 4 * tag v * (p - q) :=
    by
    unfold exponent
    simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, neg_mul]; dsimp [p, q]
    linear_combination (tag b.1 - tag a.1) * cyctag v s
  change off x y s a b = if _ then _ else _
  simp only [off, Matrix.sum_apply, entry, e, phadd]; simp_rw [← mul_assoc]
  rw [← Finset.mul_sum, fourSum]; split_ifs <;> ring

/-- Signed sum of the event effects. -/
private def bell : M R :=
  comb off

/-- Real Born mass of a joint outcome. -/
private def prob (ρ : MState R) (x y : Bool) (u v : Q) : ℝ :=
  ((ef x y u v * ρ.m).trace).re

private lemma born {ρ : MState R} (x y : Bool) (u v : Q) :
    ((ef x y u v) * ρ.m).trace = (V x y * ρ.m * (V x y)ᴴ) (u, v) (u, v) := by
  rw [ef, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [Matrix.trace_single_mul]; simp

private lemma evaluation (ρ : MState R) : score (prob ρ) = (bell * ρ.m).trace.re := by
  have eo (x y : Bool) (s : Q) :
    ∑ v, prob ρ x y (v + s) v = ((off x y s) * ρ.m).trace.re := by
    simp [prob, off, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  unfold score; simp_rw [eo]
  simp [comb, bell, Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub]

private lemma normalization (ρ : MState R) (x y : Bool) :
    (∀ u v, 0 ≤ prob ρ x y u v) ∧ ∑ s : R, prob ρ x y s.1 s.2 = 1 := by
  let U : Matrix.unitaryGroup R ℂ :=
    ⟨V x y, Matrix.kronecker_mem_unitary (unit false x) (unit true y)⟩
  have m : (ρ.uConj U).m = V x y * ρ.m * (V x y)ᴴ := rfl
  have e (u v : Q) : prob ρ x y u v = ((ρ.uConj U).m (u, v) (u, v)).re := by
    rw [prob, born, m]
  refine ⟨fun u v ↦ ?_, ?_⟩
  · rw [e]; have g : 0 ≤ (ρ.uConj U).m (u, v) (u, v) := (ρ.uConj U).psd.diag_nonneg
    exact (Complex.nonneg_iff.mp g).1
  · simp_rw [e]; change (∑ s : R, ((ρ.uConj U).m s s).re) = _; rw [← Complex.re_sum]
    exact congrArg Complex.re (ρ.uConj U).tr'

/-- **Joint measurement effect.** For outcomes $u,v$ and fixed settings $x,y$, conjugate
the computational projector $|uv\rangle\langle uv|$ by the tensor product of the two local
Fourier analyzers: the result is $V^\dagger|uv\rangle\langle uv|V$, where $V$ is the Kronecker
product of Alice's and Bob's gates.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=2),
(3), (6), p. 2, and (21), p. 6. -/
def jointEffect (x y : Bool) (u v : Fin 3) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  let V := (fourierGate false x).val ⊗ₖ (fourierGate true y).val
  Vᴴ * Matrix.single (u, v) (u, v) 1 * V

/-- **Joint Born probabilities.** For a two-qutrit density matrix $\rho$, the probability
of outcomes $u,v$ at the specified settings is the real part of the trace of their joint
effect against $\rho$.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=2),
(3), (6), p. 2, and (21), p. 6. -/
def bornTable (ρ : MState (Fin 3 × Fin 3)) (x y : Bool) (u v : Fin 3) : ℝ :=
  ((jointEffect x y u v * ρ.m).trace).re

/-- **Bell operator of the fixed settings.** For each setting pair, sum the joint effects
whose two outcomes differ by a specified offset modulo three. Combine the resulting effects
with the same signs and offsets as the CGLMP score.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=2),
(2)–(3), (6)–(8), pp. 2–3, and (21)–(22), p. 6. -/
def bellOperator : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  let d := fun x y (s : Fin 3) ↦ ∑ v, jointEffect x y (v + s) v
  (d false false 0 - d false false 2) + (d true false 2 - d true false 0) +
    (d true true 0 - d true true 2) + (d false true 0 - d false true 1)

/-- **Score as a Bell expectation.** For all two-qutrit density matrices $\rho$, the
joint Born probabilities are nonnegative and sum to one for each of the four setting pairs.
Their CGLMP score is the real part of $\operatorname{tr}(B\rho)$ for the Bell operator of
these fixed settings.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=2),
(2)–(3), (6)–(8), pp. 2–3, and (21)–(22), p. 6.
The density-state formula is proved here. -/
theorem born_score (ρ : MState (Fin 3 × Fin 3)) :
    (∀ x y, (∀ u v, 0 ≤ bornTable ρ x y u v) ∧
      ∑ k : Fin 3 × Fin 3, bornTable ρ x y k.1 k.2 = 1) ∧
    cglmp (bornTable ρ) = (bellOperator * ρ.m).trace.re := ⟨normalization ρ, evaluation ρ⟩

/-! ## C. Block reduction and sharpness -/

/-- Coupling class: zero, nearest diagonal step, or length-two step. -/
private def rank (a b : R) : ℕ :=
  let i : ℤ := (b.1.val : ℤ) - a.1.val
  let j : ℤ := (b.2.val : ℤ) - a.2.val
  if i = j ∧ i.natAbs = 1 then 1 else if i = j ∧ i.natAbs = 2 then 2 else 0

/-- Nearest-neighbor coupling strength of the Bell matrix. -/
private def C : ℝ :=
  2 * Real.sqrt 3 / 3

/-- Sparse Bell matrix in the computational ordering. -/
private def sparse : M R :=
  .of fun a b ↦ if rank a b = 1 then (C : ℂ) else if rank a b = 2 then 2 else 0

/-- Exact offset-effect coefficients after Fourier character cancellation. -/
private def code (x y : Bool) (s : Q) (a b : R) : ℤ × ℤ × ℤ × ℤ :=
  let p := tag b.1 - tag a.1
  let q := tag b.2 - tag a.2
  if 4 * (p - q) = 0 then coeff (step false x * p + step true y * q + 4 * tag s * p)
  else 0

private lemma calcOff (x y : Bool) (s : Q) (a b : R) :
    off x y s a b = (1 / 6 : ℂ) * val (code x y s a b) := by
  rw [offEntry]; unfold code; dsimp only; split_ifs
  · rw [vals]; ring
  · norm_num [val]

private lemma sumcodes (a b : R) :
    comb (fun x y s ↦ code x y s a b) =
      (if rank a b = 1 then (0, 4, 0, 0)
      else if rank a b = 2 then (12, 0, 0, 0) else 0) :=
  by decide +revert

/-- Additive evaluation of radical coefficients. -/
private def valHom : (ℤ × ℤ × ℤ × ℤ) →+ ℂ where
  toFun := val
  map_zero' := by norm_num [val]
  map_add' a b := by simp [val]; ring

private lemma sparse_form : bell = sparse := by
  ext a b
  have sm (a b : R) :
    val (comb (fun x y s ↦ code x y s a b)) = comb (fun x y s ↦ val (code x y s a b)) :=
    by change valHom _ = _; simp only [comb, map_add, map_sub]; rfl
  change ((comb off) a b) = _
  simp only [comb, Matrix.add_apply, Matrix.sub_apply, calcOff]
  -- The integer certificate adds the eight signed twelfth-root coefficients exactly.
  have h := congrArg val (sumcodes a b); rw [sm] at h
  change _ = if rank a b = 1 then _ else _
  split_ifs with h1 h2 <;> simp only [*] at h <;> simp [comb, val, C, rt] at h ⊢ <;>
    linear_combination (1 / 6 : ℂ) * h

/-- Restriction to the sector spanned by the three equal-label vectors. -/
private def subB : M Q :=
  Matrix.of fun i j ↦ bell (i, i) (j, j)

private lemma mainBlock :
    subB = !![0, (C : ℂ), 2; (C : ℂ), 0, (C : ℂ); 2, (C : ℂ), 0] := by
  ext i j
  change bell (i, i) (j, j) = _; rw [sparse_form]
  fin_cases i <;> fin_cases j <;> norm_num [sparse, rank]

private lemma charMain (t : ℂ) :
    (t • (1 : M Q) - subB).det = (t + 2) * (t ^ 2 - 2 * t - 8 / 3) := by
  rw [mainBlock, Matrix.det_fin_three]; norm_num [Matrix.one_apply, C]; ring_nf
  norm_num [← Complex.ofReal_pow, Real.sq_sqrt]; ring

/-- Basis labels in each of the three invariant blocks. -/
private def ord (r i : Q) : R :=
  ![![(0, 0), (1, 1), (2, 2)], ![(0, 1), (1, 2), (2, 0)], ![(1, 0), (2, 1), (0, 2)]] r i

/-- Common matrix in the two nonzero difference sectors. -/
private def offBlock : M Q :=
  !![0, (C : ℂ), 0; (C : ℂ), 0, 0; 0, 0, 0]

private lemma blocks (r s : Q) :
    bell.submatrix (ord r) (ord s) =
      if r = s then (if r = 0 then subB else offBlock) else 0 := by
  have rankId :
    ∀ r s i j : Q,
      rank (ord r i) (ord s j) =
        (if r = s then
          (if r = 0 then rank (i, i) (j, j)
          else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0)
        else 0) :=
    by decide
  ext i j; change bell (ord r i) (ord s j) = _; rw [sparse_form]
  change
    (if rank (ord r i) (ord s j) = 1 then (C : ℂ)
      else if rank (ord r i) (ord s j) = 2 then 2 else 0) =
      _
  rw [rankId]; by_cases h : r = s
  · subst s; by_cases h0 : r = 0
    · simp only [ite_true, h0, subB, Matrix.of_apply, sparse_form]; rfl
    · simp only [ite_true, h0, ite_false]
      fin_cases i <;> fin_cases j <;> norm_num [offBlock]
  · simp [h]

private lemma offChar (t : ℂ) : (t • (1 : M Q) - offBlock).det = t * (t ^ 2 - 4 / 3) :=
  by
  rw [Matrix.det_fin_three]; norm_num [offBlock, Matrix.one_apply, C]; ring_nf
  norm_num [← Complex.ofReal_pow, Real.sq_sqrt]; ring

/-- **Computational basis order for the difference sectors.** Order the three sectors by
$00,11,22$; $01,12,20$; and $10,21,02$.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=7),
(8), p. 3, and Appendix (23)–(25), p. 7.
This ordering of the two off-diagonal blocks is defined here. -/
def sectorLabel (r i : Fin 3) : Fin 3 × Fin 3 :=
  ![![(0, 0), (1, 1), (2, 2)], ![(0, 1), (1, 2), (2, 0)], ![(1, 0), (2, 1), (0, 2)]] r i

/-- **Exact block decomposition.** In the three difference sectors of the two-qutrit
basis the fixed-setting Bell operator has no cross-sector entries. With $c=2/\sqrt3$, its
diagonal-sector block is symmetric, with off-diagonal entries $c,2,c$ at $01,02,12$
respectively and the same values at $10,20,21$. Each
other block has entries $c$ at $01$ and $10$ and is otherwise zero. All diagonals vanish.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=7),
(8), p. 3, and Appendix (23)–(25), p. 7. -/
theorem bell_blocks (r s : Fin 3) :
    let c : ℂ := ((2 * Real.sqrt 3 / 3 : ℝ) : ℂ)
    bellOperator.submatrix (sectorLabel r) (sectorLabel s) = if r = s then
      (if r = 0 then !![0, c, 2; c, 0, c; 2, c, 0] else !![0, c, 0; c, 0, 0; 0, 0, 0]) else 0 := by
  have h := blocks r s; rw [mainBlock] at h; exact h

/-- **Characteristic polynomials of the three Bell blocks.** For the fixed Fourier
measurements, the diagonal sector has determinant $\det(tI-B_0)=(t+2)(t^2-2t-8/3)$.
In the other two sectors the polynomial is $t(t^2-4/3)$.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=7),
(8), p. 3, and Appendix (23)–(25), p. 7.
The characteristic polynomials in this form are derived here. -/
lemma block_determinants (r : Fin 3) (t : ℂ) :
    (t • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      bellOperator.submatrix (sectorLabel r) (sectorLabel r)).det =
      if r = 0 then (t + 2) * (t ^ 2 - 2 * t - 8 / 3) else t * (t ^ 2 - 4 / 3) := by
  change (t • (1 : M Q) - bell.submatrix (ord r) (ord r)).det = _
  rw [blocks]; by_cases h : r = 0
  · simpa only [ite_true, h] using charMain t
  · simpa only [ite_true, h, ite_false] using offChar t

/-- Largest fixed-setting Bell eigenvalue. -/
private def lam : ℝ :=
  1 + Real.sqrt (11 / 3)

/-- Middle-to-endpoint Schmidt amplitude ratio of the maximizing ket. -/
private def g : ℝ :=
  (Real.sqrt 11 - Real.sqrt 3) / 2

private lemma identities :
    lam = 2 + C * g ∧ lam * g = 2 * C ∧ 0 < g ∧ g < 1 ∧ 0 < C ∧ C < lam := by
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hu := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
  have pos : 0 < Real.sqrt 3 := by positivity
  have l : lam = 2 + C * g := by
    simp [lam, Real.sqrt_div, C, g]; field_simp
    linear_combination (Real.sqrt 3 - Real.sqrt 11) * h3
  have m : lam * g = 2 * C := by
    rw [l]; unfold C g
    linear_combination
      (Real.sqrt 3 / 6) * hu + (Real.sqrt 3 / 6 - Real.sqrt 11 / 3) * h3
  have h0 : 0 < g := by
    unfold g
    have := Real.sqrt_lt_sqrt (by norm_num : 0 ≤ (3 : ℝ)) (by norm_num : (3 : ℝ) < 11)
    linarith
  have h1 : g < 1 := by
    unfold g; have hh : Real.sqrt 3 > 1 := by nlinarith
    have q : Real.sqrt 11 < Real.sqrt 3 + 2 :=
      (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp (by nlinarith)
    linarith
  have c : 0 < C := by unfold C; positivity
  refine ⟨l, m, h0, h1, c, ?_⟩; have cc : C < 2 := by unfold C; nlinarith
  rw [l]; nlinarith [mul_pos c h0]

/-- Two-coordinate real vector embedded in the complex product space. -/
private def vec (a b : R) (u v : ℝ) : R → ℂ := fun k ↦
  if k = a then (u : ℂ) else if k = b then (v : ℂ) else 0

/-- Positive rank-one form on an edge of the Bell matrix. -/
private def outer (a b : R) (u v : ℝ) : M R :=
  vecMulVec (vec a b u v) (star (vec a b u v))

/-- Remaining diagonal entries in the upper-bound certificate. -/
private def slack (x : R) : ℝ :=
  if x.1 = x.2 then 0 else if x = (0, 2) ∨ x = (2, 0) then lam else lam - C

/-- Sum of positive rank-one forms and diagonal slack certifying the upper bound. -/
private def cert : M R :=
  (2 : ℂ) • outer (0, 0) (2, 2) 1 (-1) +
    ((lam / 2 : ℝ) : ℂ) •
      (outer (0, 0) (1, 1) g (-1) + outer (2, 2) (1, 1) g (-1)) +
    (C : ℂ) • (outer (0, 1) (1, 2) 1 (-1) + outer (1, 0) (2, 1) 1 (-1)) +
    diagonal fun k ↦ (slack k : ℂ)

private lemma certpos : cert.PosSemidef := by
  have o (a b : R) (u v : ℝ) : (outer a b u v).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star _
  obtain ⟨l, _, h0, _, c, lc⟩ := identities; have hl : 0 ≤ lam := by linarith
  refine ((Matrix.PosSemidef.add (Matrix.PosSemidef.add ?_ ?_) ?_).add ?_)
  · exact (o ..).smul (by norm_num : (0 : ℂ) ≤ 2)
  · exact ((o ..).add (o ..)).smul (by exact_mod_cast (by linarith : (0 : ℝ) ≤ lam / 2))
  · exact ((o ..).add (o ..)).smul (by exact_mod_cast c.le)
  · apply Matrix.posSemidef_diagonal_iff.mpr; intro k
    have hs : 0 ≤ slack k := by unfold slack; split_ifs <;> linarith
    exact_mod_cast hs

set_option maxHeartbeats 2400000 in
-- Verify the five weighted rank-one forms and the diagonal slack at all 81 matrix entries.
private lemma certificate : (lam : ℂ) • (1 : M R) - bell = cert := by
  have m : (lam : ℂ) * (g : ℂ) = 2 * (C : ℂ) := by exact_mod_cast identities.2.1
  have l : (lam : ℂ) = 2 + (C : ℂ) * (g : ℂ) := by exact_mod_cast identities.1
  -- Each remaining scalar identity is either the middle or the endpoint eigenvector equation.
  rw [sparse_form]; ext ⟨i, j⟩ ⟨k, h⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases h <;>
        norm_num [sparse, rank, cert, outer, vec, slack, vecMulVec_apply,
          Matrix.diagonal_apply, Matrix.one_apply] <;>
      ring_nf <;>
    first
    | linear_combination -(1 / 2 : ℂ) * m
    | linear_combination l - (g : ℂ) / 2 * m

private lemma majorant : ((lam : ℂ) • (1 : M R) - bell).PosSemidef :=
  certificate ▸ certpos

private lemma bound (ρ : MState R) : score (prob ρ) ≤ lam := by
  let T : HermitianMat R ℂ := ⟨_, majorant.isHermitian⟩
  have hp : 0 ≤ T := HermitianMat.zero_le_iff.mpr majorant
  have hh := HermitianMat.inner_ge_zero hp ρ.nonneg
  rw [HermitianMat.inner_eq_re_trace] at hh
  change 0 ≤ ((((lam : ℂ) • (1 : M R) - bell) * ρ.m).trace).re at hh
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, ρ.tr', smul_eq_mul, mul_one, Complex.sub_re,
    Complex.ofReal_re] at hh
  rw [evaluation]; linarith

/-- Unnormalized equal-endpoint vector in the diagonal sector. -/
private def diagvec (t : ℝ) : R → ℂ := fun k ↦
  if k.1 = k.2 then (if k.1 = 1 then (t : ℂ) else 1) else 0

private lemma eigen : bell *ᵥ diagvec g = (lam : ℂ) • diagvec g := by
  obtain ⟨l, m, _⟩ := identities
  have h1 : (lam : ℂ) = 2 + (C : ℂ) * (g : ℂ) := by exact_mod_cast l
  have h2 : (lam : ℂ) * (g : ℂ) = 2 * (C : ℂ) := by exact_mod_cast m
  rw [sparse_form]; funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
      norm_num [sparse, rank, diagvec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_three] <;>
    first
    | linear_combination -h1
    | linear_combination -h2

/-- Normalized diagonal ket at a real middle amplitude. -/
private def state (t : ℝ) : Ket R :=
  Ket.normalize (diagvec t) (by exact ⟨(0, 0), by simp [diagvec]⟩)

/-- Normalization factor for the diagonal ket. -/
private def s (t : ℝ) : ℝ :=
  (Real.sqrt (2 + t ^ 2))⁻¹

private lemma qnorm (t : ℝ) : (state t).vec = (s t : ℂ) • diagvec t := by
  funext k; change diagvec t k / (Real.sqrt (∑ i : R, ‖diagvec t i‖ ^ 2) : ℂ) = _
  have e : (∑ i : R, ‖diagvec t i‖ ^ 2) = 2 + t ^ 2 := by
    norm_num [diagvec, Fintype.sum_prod_type, Fin.sum_univ_three, sq_abs]; ring
  rw [e]; simp [s, div_eq_mul_inv, mul_comm]

private lemma stateEigen : bell *ᵥ (state g).vec = (lam : ℂ) • (state g).vec := by
  rw [qnorm, Matrix.mulVec_smul, eigen, smul_comm]

private lemma pureEv (x : Ket R) :
    score (prob (MState.pure x)) = (star x.vec ⬝ᵥ (bell *ᵥ x.vec)).re := by
  rw [evaluation]; change ((bell * vecMulVec x.vec (star x.vec)).trace).re = _
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

private lemma normket (x : Ket R) : star x.vec ⬝ᵥ x.vec = 1 := by
  change ∑ k, star (x k) * x k = 1
  simp_rw [show ∀ k, star (x k) * x k = (Complex.normSq (x k) : ℂ) from fun _ ↦
      (Complex.normSq_eq_conj_mul_self).symm]
  rw [← Complex.ofReal_sum, x.normalized]; norm_num

private lemma attain : score (prob (MState.pure (state g))) = lam := by
  rw [pureEv, stateEigen, dotProduct_smul, normket]; simp

private lemma mesval : score (prob (MState.pure (Ket.MES Q))) = (4 + 4 * C) / 3 := by
  rw [pureEv, sparse_form]
  simp [Ket.MES, sparse, rank, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_three, Q, Complex.mul_re, Complex.mul_im, C]
  ring_nf; norm_num [inv_pow, Real.sq_sqrt]; ring_nf
  linear_combination
    (8 / 27 : ℝ) * Real.sqrt 3 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private lemma strict : (4 + 4 * C) / 3 < lam := by
  obtain ⟨hl, hm, h0, h1, hC, hlC⟩ := identities
  have e : 3 * lam - 4 - 4 * C = lam * (1 - g) ^ 2 := by
    linear_combination 2 * hl + (2 - g) * hm
  have h := mul_pos (lt_trans hC hlC) (sq_pos_of_pos (by linarith : 0 < 1 - g))
  linarith

private lemma nonMax : (MState.pure (state g)).traceRight ≠ MState.uniform := by
  intro h; have e := congrArg MState.m h; have t := congrFun₂ e (0 : Q) 0
  have u := congrFun₂ e (1 : Q) 1
  have eq (i : Q) :
    (MState.pure (state g)).traceRight.m i i =
      (∑ k : Q, (state g).vec (i, k) * star ((state g).vec (i, k))) :=
    rfl
  rw [eq] at t u; simp_rw [qnorm] at t u
  norm_num [diagvec, Fin.sum_univ_three, MState.uniform, MState.ofClassical, MState.m,
    HermitianMat.diagonal, ProbDistribution.uniform_def, Q] at t u
  obtain ⟨_, _, h0, h1, _⟩ := identities
  have he := congrArg Complex.re (t.trans u.symm)
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im] at he
  have hn : 0 < s g := by unfold s; positivity
  nlinarith [mul_pos (sq_pos_of_pos hn)
      (sub_pos.mpr ((sq_lt_sq₀ h0.le (by norm_num)).mpr h1))]

/-- **State attaining the fixed-setting bound.** Normalize
$|00\rangle+\gamma|11\rangle+|22\rangle$ with $\gamma=(\sqrt{11}-\sqrt3)/2$. The normalization
is $1/\sqrt{2+\gamma^2}$. All other computational basis amplitudes are zero.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=3),
(8)–(9), p. 3, and Appendix (23)–(25) and the spectrum, p. 7. -/
def optimalKet : Ket (Fin 3 × Fin 3) :=
  let γ : ℝ := (Real.sqrt 11 - Real.sqrt 3) / 2
  Ket.normalize (fun k ↦ if k.1 = k.2 then (if k.1 = 1 then (γ : ℂ) else 1) else 0)
    (by exact ⟨(0, 0), by simp⟩)

/-- **Sharp two-qutrit bound at the four fixed settings.** Put $\lambda=1+\sqrt{11/3}$.
The Bell operator satisfies $\lambda I-B\succeq0$, so all two-qutrit density states have
score at most $\lambda$. The specified ket with Schmidt amplitudes proportional to
$(1,\gamma,1)$ is a $\lambda$-eigenvector, attains $\lambda$, and has nonuniform first marginal,
where $\gamma=(\sqrt{11}-\sqrt3)/2$. No optimization over other measurements is asserted.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=3),
(8)–(9), p. 3, and Appendix (23)–(25) and the spectrum, p. 7.
The full-space positive-semidefinite certificate is derived here. -/
theorem sharp_bound :
    let L := 1 + Real.sqrt (11 / 3)
    (((L : ℝ) : ℂ) • 1 - bellOperator).PosSemidef ∧
    (∀ ρ, cglmp (bornTable ρ) ≤ L) ∧
    bellOperator *ᵥ optimalKet.vec = (L : ℂ) • optimalKet.vec ∧
    cglmp (bornTable (MState.pure optimalKet)) = L ∧
    (MState.pure optimalKet).traceRight ≠ MState.uniform :=
  ⟨majorant, bound, stateEigen, attain, nonMax⟩

/-- **Maximally entangled comparison at the same settings.** The standard positive-phase
two-qutrit maximally entangled state has CGLMP score $4(3+2\sqrt3)/9$. This exceeds the
local bound two but is strictly less than the value $1+\sqrt{11/3}$ attained by the partially
entangled ket. Only the state varies in this comparison.

Source: A. Acín, T. Durt, N. Gisin and J. I. Latorre, Phys. Rev. A 65 (2002), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.65.052325), read in *Quantum non-locality in two
three-level systems*, [arXiv:quant-ph/0111143v2](https://arxiv.org/pdf/quant-ph/0111143v2#page=2),
the value for the state (1) after (3), p. 2, (8)–(9), p. 3, and Appendix (23)–(25) and the
spectrum, p. 7. -/
theorem maximally_entangled_score :
    let value := 4 * (3 + 2 * Real.sqrt 3) / 9
    cglmp (bornTable (MState.pure (Ket.MES (Fin 3)))) = value ∧
    2 < value ∧ value < 1 + Real.sqrt (11 / 3) := by
  have e : (4 + 4 * C) / 3 = 4 * (3 + 2 * Real.sqrt 3) / 9 := by unfold C; ring
  refine ⟨mesval.trans e, ?_, e ▸ strict⟩
  have p := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have q := Real.sqrt_nonneg 3; nlinarith

end QutritBell
