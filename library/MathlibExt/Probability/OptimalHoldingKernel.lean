/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import MathlibExt.Probability.HeldWalkExitPotentials
public import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic

/-!
# Optimal holding probability for a symmetric finite walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Lemma 2.55, pp. 39–40; discussion after Theorem 2.53, p. 38. The source identifies the
centered norm for an undirected walk and discusses introducing self-loops. It does not state the
exact optimizing holding rate or the finite endpoint cases proved here.
-/

public section

namespace MathlibExt.Probability.OptimalHolding

open Matrix Finset MathlibExt.Combinatorics.SpectralExpander

variable {V : Type*} [Fintype V]

/-- **Centered eigenmode.** On a finite state space, the real scalar $r$ occurs if a nonzero
real observable with zero counting sum is sent to $r$ times itself by the row matrix $P$.
This excludes constants but need not exclude eigenvalue one on a disconnected walk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Lemma 2.55 p. 39, uses the orthogonal complement of the uniform vector. We retain the
signs and specify occurrence by a centered witness. -/
@[expose] def Mode (P : Matrix V V ℝ) (r : ℝ) : Prop :=
  ∃ x : V → ℝ, x ≠ 0 ∧ (∑ i, x i) = 0 ∧ P *ᵥ x = r • x

/-- **Attained signed spectral endpoints.** For a matrix on a finite vertex set, $l,u$ are
centered modes and enclose every other centered real mode. Neither endpoint is replaced
by its absolute value. Existence below assumes at least two states.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Lemma 2.55 p. 39, orders modes by magnitude. These signed extrema distinguish the
directions that holding moves toward and away from zero. -/
@[expose] def Extremes (P : Matrix V V ℝ) (l u : ℝ) : Prop :=
  Mode P l ∧ Mode P u ∧ ∀ r, Mode P r → l ≤ r ∧ r ≤ u

variable [DecidableEq V]

/-- **Walk with holding.** For a finite vertex set with decidable equality, a normalized row
kernel $P$ and $0≤s≤1$, take a base step with probability $s$ and hold with probability $1-s$.
Diagonal transitions already present in $P$ are not discarded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 38 discusses adding loops; this weighted family and its optimization are supplied here.
-/
noncomputable abbrev held (P : Matrix V V ℝ) (s : ℝ) :=
  HeldWalkExitPotentials.held P (fun _ ↦ s)

/-- Constant progress probability gives the affine combination of the identity and the walk. -/
theorem held_eq (P : Matrix V V ℝ) (s : ℝ) :
    held P s = (1 - s) • (1 : Matrix V V ℝ) + s • P := by
  have h : diagonal (fun _ : V ↦ s) = s • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [held, HeldWalkExitPotentials.held, h, Matrix.smul_mul, Matrix.one_mul, sub_smul, one_smul]

/-- At step probability one half the held kernel is the usual lazy transition. -/
theorem held_half (P : Matrix V V ℝ) : held P (1 / 2) = AbsoluteSpectralGap.lazyTransition P := by
  rw [held_eq, AbsoluteSpectralGap.lazyTransition_eq, smul_add]
  norm_num

private lemma ds {P : Matrix V V ℝ} (hp : P ∈ rowStochastic ℝ V) (hs : P.IsSymm) :
    P ∈ doublyStochastic ℝ V := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ ↦ nonneg_of_mem_rowStochastic hp,
    sum_row_of_mem_rowStochastic hp, fun j ↦ ?_⟩
  simpa only [hs.apply j] using sum_row_of_mem_rowStochastic hp j

/-- **Holding preserves stochasticity and symmetry.** On a finite state space with decidable
equality, a real symmetric stochastic row kernel remains symmetric and doubly stochastic at
every step probability in $[0,1]$, including its endpoints.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 38 discusses regularization by loops. Here the convex combination is normalized
directly. -/
theorem stochastic {P : Matrix V V ℝ} (hp : P ∈ rowStochastic ℝ V) (hs : P.IsSymm)
    {s : ℝ} (h : s ∈ Set.Icc 0 1) : (held P s).IsSymm ∧ held P s ∈ doublyStochastic ℝ V := by
  have sy : (held P s).IsSymm := by
    rw [held_eq]; exact (Matrix.isSymm_one.smul _).add (hs.smul _)
  refine ⟨sy, ds (mem_rowStochastic_iff_sum.mpr ⟨?_, ?_⟩) sy⟩
  · intro i j; simp only [held_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (by split_ifs <;> norm_num))
      (mul_nonneg h.1 (nonneg_of_mem_rowStochastic hp))
  · intro i; simp [held_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      sum_add_distrib, ← mul_sum, sum_row_of_mem_rowStochastic hp]

private abbrev C (V : Type*) [Fintype V] : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy; change ∑ i, (x i + y i) = 0; rw [sum_add_distrib, hx, hy, add_zero]
  smul_mem' := by intro a x hx; change ∑ i, a * x i = 0; rw [← mul_sum, hx, mul_zero]

private noncomputable abbrev op {P : Matrix V V ℝ} (hp : P ∈ doublyStochastic ℝ V) :=
  P.toEuclideanLin.restrict (p := C V) (q := C V)
    (fun _ hx ↦ (sum_mulVec_of_mem_doublyStochastic hp).trans hx)
private lemma self {P : Matrix V V ℝ} (hp : P ∈ doublyStochastic ℝ V) (hs : P.IsSymm) :
    (op hp).IsSymmetric := by
  have e : P.IsHermitian := by
    ext i j; simpa only [conjTranspose_apply, star_trivial] using hs.apply i j
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr e).restrict_invariant _

private lemma basisMode {P : Matrix V V ℝ} (hp : P ∈ doublyStochastic ℝ V) (hs : P.IsSymm)
    (i : Fin (Module.finrank ℝ (C V))) : Mode P ((self hp hs).eigenvalues rfl i) := by
  let b := (self hp hs).eigenvectorBasis rfl
  refine ⟨(b i).val.ofLp, ?_,(b i).property, ?_⟩
  · intro e; apply ((self hp hs).hasEigenvector_eigenvectorBasis rfl i).2
    apply Subtype.ext; exact WithLp.ofLp_injective 2 e
  · exact congrArg (fun v : C V ↦ v.val.ofLp) ((self hp hs).apply_eigenvectorBasis rfl i)

private lemma modulus {P : Matrix V V ℝ} (hp : P ∈ rowStochastic ℝ V) {r : ℝ} (e : Mode P r) :
    |r| ≤ 1 := by
  obtain ⟨x, hx, _, he⟩ := e; obtain ⟨z, hz⟩ := Function.ne_iff.mp hx
  let _ : Nonempty V := ⟨z⟩; obtain ⟨j, hm⟩ := Finite.exists_max (fun i ↦ |x i|)
  have pos : 0 < |x j| := (abs_pos.mpr hz).trans_le (hm z)
  apply (mul_le_mul_iff_left₀ pos).mp; rw [one_mul, ← abs_mul]
  change |(r • x) j| ≤ _; rw [← he]; apply (abs_sum_le_sum_abs ..).trans
  calc ∑ i, |P j i * x i| ≤ ∑ i, P j i * |x j| := by
         apply sum_le_sum; intro i _; rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hp)]
         exact mul_le_mul_of_nonneg_left (hm i) (nonneg_of_mem_rowStochastic hp)
       _ = _ := by rw [← sum_mul, sum_row_of_mem_rowStochastic hp, one_mul]

/-- **Signed extremizers exist.** For a symmetric real stochastic row matrix on a finite
state space with decidable equality and at least two vertices, both signed centered spectral
endpoints are attained by nonzero real modes and lie in $[-1,1]$ in increasing order.
No connectedness, aperiodicity or distinctness of the endpoints is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Lemma 2.55 p. 39 uses an orthogonal eigenbasis. Here the centered space is used even when
the eigenvalue one has multiplicity greater than one. -/
theorem endpoints [Nontrivial V] {P : Matrix V V ℝ} (hp : P ∈ rowStochastic ℝ V) (hs : P.IsSymm) :
    ∃ l u, Extremes P l u ∧ -1 ≤ l ∧ l ≤ u ∧ u ≤ 1 := by
  obtain ⟨a, b, h⟩ := exists_pair_ne V
  let v : C V := ⟨WithLp.toLp 2
    (fun i ↦ (if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)), by
    change ∑ i, ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) = 0
    simp [sum_sub_distrib]⟩
  have hv : v ≠ 0 := by
    intro eq; have := congrArg (fun z : C V ↦ z.val.ofLp a) eq; simp [v, h] at this
  let _ := nontrivial_of_ne v 0 hv
  let all := {r | Mode P r}
  have fin : all.Finite := (Module.End.finite_hasEigenvalue P.toLin').subset (by
    rintro r ⟨x, hx, _, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hx⟩)
  let T := fin.toFinset
  have inex : T.Nonempty :=
    ⟨_, fin.mem_toFinset.mpr (basisMode (ds hp hs) hs ⟨0, Module.finrank_pos⟩)⟩
  let l := T.min' inex; let u := T.max' inex
  have el : Mode P l := fin.mem_toFinset.mp (T.min'_mem _)
  have eu : Mode P u := fin.mem_toFinset.mp (T.max'_mem _)
  have bracket r (e : Mode P r) := And.intro (T.min'_le _ (fin.mem_toFinset.mpr e))
    (T.le_max' _ (fin.mem_toFinset.mpr e))
  exact ⟨l, u, ⟨el, eu, bracket⟩, (abs_le.mp (modulus hp el)).1, (bracket u eu).1,
    (abs_le.mp (modulus hp eu)).2⟩

/-- **Absolute factor read from the signed endpoints.** At base-step probability $s$ and signed
endpoints $l,u$, take the larger absolute value of the two affine eigenvalue transforms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Lemma 2.55 p. 39 gives the absolute-eigenvalue rule. This function applies the rule to
the holding transform. -/
@[expose] def factor (l u s : ℝ) := max |1 - s + s * l| |1 - s + s * u|

private lemma transform {P : Matrix V V ℝ} {r : ℝ} (e : Mode P r) (s : ℝ) :
    Mode (held P s) (1 - s + s * r) := by
  obtain ⟨x, hx, hc, he⟩ := e; refine ⟨x, hx, hc, ?_⟩
  simp [held_eq, add_mulVec, smul_mulVec, he, add_smul, smul_smul]

omit [DecidableEq V] in
private lemma lower {P : Matrix V V ℝ} {r b : ℝ} (e : Mode P r) (hb : 0 ≤ b)
    (k : IsSpectralBound P b) : |r| ≤ b := by
  obtain ⟨x, hx, hc, he⟩ := e; have lim := k x hc
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have pos : 0 < x ⬝ᵥ x :=
    sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨j, mem_univ _, mul_self_pos.mpr hj⟩
  rw [he, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at lim
  exact abs_le_of_sq_le_sq ((mul_le_mul_iff_left₀ pos).mp lim) hb

/-- **Exact least centered Euclidean contraction after holding.** For a finite symmetric
stochastic real row kernel with decidable vertex equality, attained signed centered endpoints
$l,u$, and $0≤s≤1$, the best nonnegative contraction bound is precisely the larger modulus
of $1-s+sl$ and $1-s+su$. Lifted endpoint eigenvectors give both lower bounds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Lemma 2.55 p. 39, proof pp. 39–40, gives the norm rule for undirected regular walks. Here
the two signed endpoints suffice for every holding rate. -/
theorem sharp {P : Matrix V V ℝ} (hp : P ∈ rowStochastic ℝ V) (hs : P.IsSymm)
    {l u s : ℝ} (e : Extremes P l u) (h : s ∈ Set.Icc 0 1) :
    IsLeast {b : ℝ | 0 ≤ b ∧ IsSpectralBound (held P s) b} (factor l u s) := by
  let d := ds hp hs; let T := op d; let k := self d hs; let B := k.eigenvectorBasis rfl
  let c := factor l u s; have hc : 0 ≤ c := (abs_nonneg _).trans (le_max_left ..)
  refine ⟨⟨hc, ?_⟩, fun b hb ↦ max_le (lower (transform e.1 s) hb.1 hb.2)
    (lower (transform e.2.1 s) hb.1 hb.2)⟩
  intro x hx; let v : C V := ⟨WithLp.toLp 2 x, hx⟩; let y := (1 - s) • v + s • T v
  have bound i : |1 - s + s * k.eigenvalues rfl i| ≤ c := by
    obtain ⟨lo, hi⟩ := e.2.2 _ (basisMode d hs i)
    exact abs_le_max_abs_abs (by nlinarith [mul_nonneg h.1 (sub_nonneg.mpr lo)])
      (by nlinarith [mul_nonneg h.1 (sub_nonneg.mpr hi)])
  have coord i : (B.repr y).ofLp i = (1 - s + s * k.eigenvalues rfl i) * (B.repr v).ofLp i := by
    simp only [y, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have ev : (B.repr (T v)).ofLp i = k.eigenvalues rfl i * (B.repr v).ofLp i :=
      k.eigenvectorBasis_apply_self_apply rfl v i
    rw [ev]; ring
  have en : ‖y‖^2 ≤ c ^ 2 * ‖v‖^2 := by
    rw [← B.repr.norm_map y, ← B.repr.norm_map v, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, mul_sum]
    apply sum_le_sum; intro i _; rw [coord, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (bound i) 2) (sq_nonneg _)
  change ‖y.val‖^2 ≤ c ^ 2 * ‖v.val‖^2 at en
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] at en
  simp only [held_eq, add_mulVec, smul_mulVec, one_mulVec, dotProduct, ← sq]; exact en

/-- **Optimal base-step probability.** For signed endpoints $-1≤l≤u≤1$, balance their
transformed values by choosing $s=2/(2-l-u)$ when $l+u<0$; otherwise choose $s=1$ (no
added holding). This choice involves no division when both endpoints equal one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 38 motivates adding loops. The optimum for this one-parameter stochastic family is
derived here. -/
@[expose] noncomputable def best (l u : ℝ) := if l + u < 0 then 2 / (2 - l - u) else 1

private lemma upperLine (l u s : ℝ) : 1 - s + s * u ≤ factor l u s :=
  (le_abs_self _).trans (le_max_right ..)
private lemma lowerLine (l u s : ℝ) : -(1 - s + s * l) ≤ factor l u s :=
  (neg_le_abs _).trans (le_max_left ..)

/-- **Optimal value and minimizer on the full allowed interval.** For reals $l,u$ with
$-1≤l≤u≤1$, write $F(s)=\max(|1-s+sl|,|1-s+su|)$ (`factor l u s`). The chosen rate `best l u`
lies in $[1/2,1]$, but it minimizes $F$ over all of $[0,1]$: its value is $(u-l)/(2-l-u)$ if
$l+u<0$ and $u$ otherwise, and this is at most $F(s)$ for every $s\in[0,1]$. If $u<1$, every
other $s\in[0,1]$ gives a strictly larger value of $F$; for $u=1$ no uniqueness is stated.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Lemma 2.55 p. 39 concerns the absolute contraction of a given walk. This minimization
over loop weights is an additional finite calculation. -/
theorem tuning {l u : ℝ} (hl : -1 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    best l u ∈ Set.Icc (1 / 2) 1 ∧
    factor l u (best l u) = (if l + u < 0 then (u - l) / (2 - l - u) else u) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, factor l u (best l u) ≤ factor l u s ∧
      (u < 1 → s ≠ best l u → factor l u (best l u) < factor l u s) := by
  by_cases h : l + u < 0
  · let a := best l u; let v := (u - l) / (2 - l - u)
    have den : 0 < 2 - l - u := by linarith
    have ha : a = 2 / (2 - l - u) := by simp [a, best, h]
    have vpos : 0 ≤ v := div_nonneg (sub_nonneg.mpr hlu) den.le
    have top : 1 - a + a * u = v := by rw [ha]; dsimp [v]; field_simp; ring
    have bot : 1 - a + a * l = -v := by rw [ha]; dsimp [v]; field_simp; ring
    have val : factor l u a = v := by simp [factor, top, bot, abs_of_nonneg vpos]
    refine ⟨?_, by rw [ite_eq_left h]; exact val, ?_⟩
    · change a ∈ _; rw [ha]
      exact ⟨(le_div_iff₀ den).mpr (by linarith), (div_le_one den).mpr (by linarith)⟩
    intro s _; change factor l u a ≤ _ ∧ _
    rw [val]; rcases le_total s a with sa | sa
    · refine ⟨(le_trans ?_ (upperLine l u s)), fun strict ne ↦ lt_of_lt_of_le ?_ (upperLine l u s)⟩
      · nlinarith only [top, mul_nonneg (sub_nonneg.mpr sa) (sub_nonneg.mpr hu)]
      · nlinarith only [top, mul_pos (sub_pos.mpr (lt_of_le_of_ne sa ne)) (sub_pos.mpr strict)]
    · refine ⟨(le_trans ?_ (lowerLine l u s)), fun strict ne ↦ lt_of_lt_of_le ?_ (lowerLine l u s)⟩
      · nlinarith only [bot, mul_nonneg (sub_nonneg.mpr sa) (sub_nonneg.mpr (hlu.trans hu))]
      · nlinarith only [bot, mul_pos (sub_pos.mpr (lt_of_le_of_ne sa (Ne.symm ne)))
          (sub_pos.mpr (hlu.trans_lt strict))]
  · have u0 : 0 ≤ u := by linarith
    have el : |l| ≤ u := abs_le.mpr ⟨by linarith, hlu⟩
    have eq : factor l u 1 = u := by simp [factor, abs_of_nonneg u0, max_eq_right el]
    rw [best, ite_eq_right h, ite_eq_right h, eq]
    refine ⟨⟨by norm_num, le_rfl⟩, rfl, ?_⟩; intro s hs
    refine ⟨le_trans ?_ (upperLine l u s), fun strict ne ↦ lt_of_lt_of_le ?_ (upperLine l u s)⟩
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hu)]
    · nlinarith only [mul_pos (sub_pos.mpr (lt_of_le_of_ne hs.2 ne)) (sub_pos.mpr strict)]

/-- **Globally smallest attainable contraction bound.** Let $P$ be a real symmetric
row-stochastic kernel on a finite vertex set with decidable equality, with attained signed
centered endpoints $l,u$ (`Extremes P l u`). Consider every base-step rate $s\in[0,1]$ and every
$b\ge0$ with $\|((1-s)I+sP)x\|\le b\|x\|$ for all zero-sum real vectors $x$ (Euclidean norms).
The least such $b$ is $(u-l)/(2-l-u)$ if $l+u<0$, and $u$ otherwise. By `tuning` and `sharp`,
it is attained at the rate `best l u`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Lemma 2.55 p. 39, concerns a fixed kernel. The global least-bound certificate over the
holding family is derived here. -/
theorem optimum {P : Matrix V V ℝ} (hp : P ∈ rowStochastic ℝ V) (hs : P.IsSymm)
    {l u : ℝ} (e : Extremes P l u) :
    IsLeast {b : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b ∧ IsSpectralBound (held P s) b}
      (if l + u < 0 then (u - l) / (2 - l - u) else u) := by
  obtain ⟨a, val, opt⟩ := tuning (abs_le.mp (modulus hp e.1)).1 (e.2.2 l e.1).2
    (abs_le.mp (modulus hp e.2.1)).2
  have ok : best l u ∈ Set.Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1/2).trans a.1, a.2⟩
  rw [← val]; refine ⟨⟨_, ok, (sharp hp hs e ok).1⟩, ?_⟩
  rintro b ⟨s, h, hb⟩; exact ((opt s h).1).trans ((sharp hp hs e h).2 hb)

/-- **Surviving fixed modes.** If $-1≤l≤1$ and the upper centered endpoint is $1$, every
base-step rate in $[0,1]$ has factor one. Holding cannot join disconnected components.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Lemma 2.55 p. 39 characterizes centered contraction; this degenerate holding curve is
derived here. -/
theorem fixed_curve {l s : ℝ} (hl : -1 ≤ l) (hu : l ≤ 1) (h : s ∈ Set.Icc 0 1) :
    factor l 1 s = 1 := by
  have e : 1 - s + s * 1 = 1 := by ring
  rw [factor, e, abs_one, max_eq_right]; apply abs_le.mpr
  have h₁ := mul_nonneg h.1 (sub_nonneg.mpr hu)
  constructor <;> nlinarith [mul_nonneg h.1 (show 0 ≤ l + 1 by linarith), h.2]

/-- **Zero centered space.** On a finite state space with decidable equality and at most one
vertex, every real zero-sum observable vanishes. The least nonnegative centered contraction
bound is zero for every matrix and every holding rate, without inventing spectral endpoints.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Lemma 2.55 p. 39 discusses a second eigenvalue; this separate empty-centered-space
convention does not require one. -/
theorem trivial [Subsingleton V] (P : Matrix V V ℝ) (s : ℝ) :
    IsLeast {b : ℝ | 0 ≤ b ∧ IsSpectralBound (held P s) b} 0 := by
  refine ⟨⟨le_rfl, fun x hx ↦ ?_⟩, fun _ hb ↦ hb.1⟩
  have e : x = 0 := funext fun i ↦ by simpa [Fintype.sum_subsingleton x i] using hx
  simp [e]

end MathlibExt.Probability.OptimalHolding
