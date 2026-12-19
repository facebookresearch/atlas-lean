/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Discrimination of two pure states with an unconditional error margin

## i. Bounding a measurement

Each input has prior probability one half. A measurement may guess either input or abstain.
Cauchy–Schwarz bounds the overlap of the inputs by the affinity of the two distributions
of measurement outcomes. Merging abstentions into a guess gives a second bound.

## ii. Attainment

For distinct input rays, two symmetric rank-one effects on their span interpolate between
unambiguous and minimum-error discrimination. For coincident rays, guess each label with
state-independent probability $\min(m,1/2)$ and otherwise abstain. Only the total,
unconditional probability of a wrong
guess is constrained, not the posterior error after observing either conclusive outcome.
-/

noncomputable section
open Matrix HermitianMat Finset
open scoped ComplexOrder InnerProductSpace
namespace PhyslibExt.QuantumInfo.WeakErrorMargin

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The Born probability for the indicated input and measurement outcome. -/
private abbrev p (M : POVM (Fin 3) d) (x : Ket d) (i : Fin 3) : ℝ :=
  (M.measure (MState.pure x) i : ℝ)

/-- **Success and unconditional error.** With equally likely inputs, outcome zero guesses
first, outcome one guesses second, and outcome two abstains. The two entries are the
probabilities of a correct and an incorrect guess, respectively.

Source: A. Hayashi, T. Hashimoto and M. Horibe, *State discrimination with error margin
and its locality*, Phys. Rev. A 78 (2008), 012333,
[DOI](https://doi.org/10.1103/PhysRevA.78.012333),
read in [arXiv:0804.4349v2, §II, (1) and (5), pp. 1–2](https://arxiv.org/pdf/0804.4349v2#page=2). -/
@[expose] public def rates (M : POVM (Fin 3) d) (x y : Ket d) : ℝ × ℝ :=
  (((M.measure (MState.pure x) 0 : ℝ) + M.measure (MState.pure y) 1) / 2,
   ((M.measure (MState.pure x) 1 : ℝ) + M.measure (MState.pure y) 0) / 2)

/-- **Piecewise value for the weak error margin.** For real $c$ and $m$, this is
$(\sqrt m+\sqrt{1-c})^2$ when $m\le(1-\sqrt{1-c^2})/2$ and $(1+\sqrt{1-c^2})/2$ otherwise,
where $\sqrt{\cdot}$ is the real square root, which is $0$ on negative numbers. When $c$ is the
overlap magnitude of two kets and $m\ge0$, this is the optimum in `maximum_success`.

Source: Hayashi, Hashimoto and Horibe, Phys. Rev. A 78 (2008), 012333,
[DOI](https://doi.org/10.1103/PhysRevA.78.012333), read in
[arXiv:0804.4349v2, §II, (8) p. 2 and (16) p. 4](https://arxiv.org/pdf/0804.4349v2#page=4). -/
@[expose] public def value (c m : ℝ) : ℝ :=
  if m ≤ (1 - Real.sqrt (1 - c ^ 2)) / 2 then (Real.sqrt m + Real.sqrt (1 - c)) ^ 2
  else (1 + Real.sqrt (1 - c ^ 2)) / 2

/-- A ket as a vector in the complex Euclidean input space. -/
private abbrev V (x : Ket d) : EuclideanSpace ℂ d := WithLp.toLp 2 x.vec
omit [DecidableEq d] in
private lemma vnorm (x : Ket d) : ‖V x‖ = 1 := by
  have h : ‖V x‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact x.normalized'
  nlinarith [norm_nonneg (V x)]
omit [DecidableEq d] in
private lemma dot_eq (x y : Ket d) : inner ℂ (V x) (V y) = Braket.dot x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
private lemma prob_nonneg (M : POVM (Fin 3) d) (x : Ket d) (i) : 0 ≤ p M x i :=
  (M.measure (MState.pure x) i).2.1
private lemma total (M : POVM (Fin 3) d) (x : Ket d) : p M x 0 + p M x 1 + p M x 2 = 1 := by
  simpa only [Fin.sum_univ_three] using (M.measure (MState.pure x)).normalized
private lemma born (M : POVM (Fin 3) d) (x : Ket d) (i) :
    p M x i = (inner ℂ (V x) ((M.mats i).mat.toEuclideanLin (V x))).re := by
  change inner ℝ (M.mats i) (MState.pure x).M = _; rw [inner_eq_re_trace]
  change (((M.mats i).mat * vecMulVec x.vec (star x.vec)).trace).re = _
  rw [mul_vecMulVec, trace_vecMulVec]; rfl

private lemma affinity (M : POVM (Fin 3) d) (x y : Ket d) :
    ‖Braket.dot x y‖ ≤ ∑ i, Real.sqrt (p M x i) * Real.sqrt (p M y i) := by
  let K (i : Fin 3) := (M.mats i).sqrt.mat.toEuclideanLin
  have factor i (a b : EuclideanSpace ℂ d) : inner ℂ (K i a) (K i b) =
      inner ℂ a ((M.mats i).mat.toEuclideanLin b) := by
    rw [← LinearMap.adjoint_inner_right]; congr 1
    change ((M.mats i).sqrt.mat.toEuclideanLin.adjoint ∘ₗ (K i)) b = _
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_mat]
    change (((M.mats i).sqrt.mat.toEuclideanLin) ∘ₗ (M.mats i).sqrt.mat.toEuclideanLin) b = _
    rw [← Matrix.toLpLin_mul_same, sqrt_sq (M.nonneg i)]
  have length i (z : Ket d) : Real.sqrt (p M z i) = ‖K i (V z)‖ := by
    rw [born, ← factor]; change Real.sqrt (RCLike.re (inner ℂ _ _)) = _
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ), Real.sqrt_sq (norm_nonneg _)]
  have sum : (∑ i, inner ℂ (K i (V x)) (K i (V y))) = Braket.dot x y := by
    simp_rw [factor]; rw [← inner_sum, ← LinearMap.sum_apply, ← map_sum, ← mat_finset_sum,
      M.normalized, mat_one, Matrix.toLpLin_one, LinearMap.id_apply, dot_eq]
  rw [← sum]; apply (norm_sum_le ..).trans; apply Finset.sum_le_sum; intro i _
  rw [length, length]; exact norm_inner_le_norm ..

private lemma sqrt_pair (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt a * Real.sqrt u + Real.sqrt b * Real.sqrt v ≤
      Real.sqrt (a + b) * Real.sqrt (u + v) := by
  let f : Fin 2 → ℝ := ![a, b]; let g : Fin 2 → ℝ := ![u, v]
  have hf i : 0 ≤ f i := by fin_cases i <;> assumption
  have hg i : 0 ≤ g i := by fin_cases i <;> assumption
  simpa [Fin.sum_univ_two, f, g] using Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg
private lemma aff_rates (M : POVM (Fin 3) d) (x y : Ket d) :
    let (S, E) := rates M x y
    ‖Braket.dot x y‖ ≤ 2 * Real.sqrt S * Real.sqrt E + 1 - S - E := by
  let S := (rates M x y).1; let E := (rates M x y).2
  have ss : p M x 0 + p M y 1 = 2 * S := by dsimp [S, rates]; ring
  have ee : p M y 0 + p M x 1 = 2 * E := by dsimp [E, rates]; ring
  -- Pair the two correct-label probabilities against the two wrong-label probabilities.
  have cs := sqrt_pair _ _ _ _ (prob_nonneg M x 0) (prob_nonneg M y 1)
    (prob_nonneg M y 0) (prob_nonneg M x 1)
  have two : (0 : ℝ) ≤ 2 := by norm_num
  rw [ss, ee, Real.sqrt_mul two, Real.sqrt_mul two] at cs
  have rearr : Real.sqrt 2 * Real.sqrt S * (Real.sqrt 2 * Real.sqrt E) =
      2 * Real.sqrt S * Real.sqrt E := by
    nlinarith only [congrArg (· * (Real.sqrt S * Real.sqrt E)) (Real.sq_sqrt two)]
  rw [rearr] at cs
  have last : 2 * Real.sqrt (p M x 2) * Real.sqrt (p M y 2) ≤ p M x 2 + p M y 2 := by
    nlinarith [sq_nonneg (Real.sqrt (p M x 2) - Real.sqrt (p M y 2)),
      Real.sq_sqrt (prob_nonneg M x 2), Real.sq_sqrt (prob_nonneg M y 2)]
  have af := affinity M x y; rw [Fin.sum_univ_three] at af
  change ‖Braket.dot x y‖ ≤ 2 * Real.sqrt S * Real.sqrt E + 1 - S - E
  linarith [total M x, total M y]
private lemma rate_nn (M : POVM (Fin 3) d) (x y : Ket d) :
    0 ≤ (rates M x y).1 ∧ 0 ≤ (rates M x y).2 :=
  ⟨div_nonneg (add_nonneg (prob_nonneg ..) (prob_nonneg ..)) (by norm_num),
   div_nonneg (add_nonneg (prob_nonneg ..) (prob_nonneg ..)) (by norm_num)⟩
private lemma small_bound (M : POVM (Fin 3) d) (x y : Ket d) (m : ℝ) (hm : (rates M x y).2 ≤ m) :
    (rates M x y).1 ≤ (Real.sqrt m + Real.sqrt (1 - ‖Braket.dot x y‖)) ^ 2 := by
  let S := (rates M x y).1; let E := (rates M x y).2
  obtain ⟨hs, he⟩ := rate_nn M x y
  have ss : Real.sqrt S ^ 2 = S := Real.sq_sqrt hs
  have ee : Real.sqrt E ^ 2 = E := Real.sq_sqrt he
  have af := aff_rates M x y
  change ‖Braket.dot x y‖ ≤ 2 * Real.sqrt S * Real.sqrt E + 1 - S - E at af
  have d2 : (Real.sqrt S - Real.sqrt E) ^ 2 ≤ 1 - ‖Braket.dot x y‖ := by nlinarith only [af, ss, ee]
  have d1 := Real.sqrt_le_sqrt d2; rw [Real.sqrt_sq_eq_abs] at d1
  have d0 := (le_abs_self _).trans d1
  have le : Real.sqrt S ≤ Real.sqrt m + Real.sqrt (1 - ‖Braket.dot x y‖) := by
    linarith [Real.sqrt_le_sqrt hm]
  change S ≤ _; rw [← ss]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) le _

/-- Assign every abstention to the first guess. -/
private def merge (M : POVM (Fin 3) d) : POVM (Fin 3) d where
  mats := ![M.mats 0 + M.mats 2, M.mats 1, 0]
  nonneg i := by fin_cases i <;> simp [M.nonneg, add_nonneg (M.nonneg 0) (M.nonneg 2)]
  normalized := by simpa [Fin.sum_univ_three, add_right_comm] using M.normalized
private lemma large_bound (M : POVM (Fin 3) d) (x y : Ket d) :
    (rates M x y).1 ≤ (1 + Real.sqrt (1 - ‖Braket.dot x y‖ ^ 2)) / 2 := by
  let N := merge M; let T := (rates N x y).1; let W := (rates N x y).2
  have m0 (z : Ket d) : p N z 0 = p M z 0 + p M z 2 := by
    change inner ℝ (M.mats 0 + M.mats 2) (MState.pure z).M = _; rw [inner_add_left]; rfl
  have m1 (z : Ket d) : p N z 1 = p M z 1 := rfl
  have st : (rates M x y).1 ≤ T := by
    change _ ≤ (p N x 0 + p N y 1) / 2; rw [m0, m1]; change (p M x 0 + p M y 1) / 2 ≤ _
    linarith [prob_nonneg M x 2]
  have tw : T + W = 1 := by
    change (p N x 0 + p N y 1) / 2 + (p N x 1 + p N y 0) / 2 = 1
    rw [m0, m0, m1, m1]; linarith [total M x, total M y]
  have af := aff_rates N x y
  change ‖Braket.dot x y‖ ≤ 2 * Real.sqrt T * Real.sqrt W + 1 - T - W at af
  have le : ‖Braket.dot x y‖ ≤ 2 * Real.sqrt T * Real.sqrt W := by linarith
  have sq := pow_le_pow_left₀ (norm_nonneg _) le 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (rate_nn N x y).1, Real.sq_sqrt (rate_nn N x y).2] at sq
  change ‖Braket.dot x y‖ ^ 2 ≤ 2 ^ 2 * T * W at sq
  have rad : (2 * T - 1) ^ 2 ≤ 1 - ‖Braket.dot x y‖ ^ 2 := by
    rw [show W = 1 - T by linarith] at sq; nlinarith only [sq]
  have step := Real.sqrt_le_sqrt rad; rw [Real.sqrt_sq_eq_abs] at step
  apply st.trans; linarith [(le_abs_self (2 * T - 1)).trans step]

/-- Positive dyad of a vector, not necessarily normalized. -/
private def dyad (v : EuclideanSpace ℂ d) : HermitianMat d ℂ :=
  ⟨vecMulVec v.ofLp (star v.ofLp), (posSemidef_vecMulVec_self_star v.ofLp).1⟩
omit [Fintype d] [DecidableEq d] in
private lemma dyad_pos (v : EuclideanSpace ℂ d) : 0 ≤ dyad v :=
  zero_le_iff.mpr (posSemidef_vecMulVec_self_star _)
private lemma dyad_form (v z : EuclideanSpace ℂ d) :
    (inner ℂ z ((dyad v).mat.toEuclideanLin z)).re = ‖inner ℂ v z‖ ^ 2 := by
  have act : (dyad v).mat.toEuclideanLin z = inner ℂ v z • v := by
    apply PiLp.ext; intro i
    change (vecMulVec v.ofLp (star v.ofLp) *ᵥ z.ofLp) i = inner ℂ v z * v i
    rw [Matrix.vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
    change v i * (star v.ofLp ⬝ᵥ z.ofLp) = (z.ofLp ⬝ᵥ star v.ofLp) * v i
    rw [dotProduct_comm, mul_comm]
  rw [act, inner_smul_right, ← inner_conj_symm z v, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- The two conclusive effects, given vectors whose squared coordinates sum to at most one
on unit inputs. The remaining positive effect reports an inconclusive outcome. -/
private def pairMeasurement (g h : EuclideanSpace ℂ d)
    (hb : ∀ z, ‖inner ℂ g z‖ ^ 2 + ‖inner ℂ h z‖ ^ 2 ≤ ‖z‖ ^ 2) : POVM (Fin 3) d := by
  let R := 1 - (dyad g + dyad h)
  have hr : 0 ≤ R := by
    apply zero_le_iff.mpr; apply Matrix.isPositive_toEuclideanLin_iff.mp
    refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr R.H, fun z ↦ ?_⟩
    change 0 ≤ (inner ℂ (R.mat.toEuclideanLin z) z).re
    rw [← Complex.conj_re, inner_conj_symm]
    change 0 ≤ (inner ℂ z ((1 - (dyad g + dyad h)).mat.toEuclideanLin z)).re
    rw [mat_sub, mat_add, mat_one, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      Matrix.toLpLin_one, LinearMap.id_apply, inner_sub_right, inner_add_right, Complex.sub_re,
      Complex.add_re, dyad_form, dyad_form]
    change 0 ≤ RCLike.re (inner ℂ z z) - _; rw [← norm_sq_eq_re_inner]; linarith [hb z]
  exact ⟨![dyad g, dyad h, R], by intro i; fin_cases i <;> first | exact dyad_pos _ | exact hr,
    by simp [Fin.sum_univ_three, R]⟩

/-- Pull back the symmetric conclusive vectors along the orthonormal frame of the inputs. -/
private lemma family (u v : EuclideanSpace ℂ d) (hu : inner ℂ u u = 1) (hv : inner ℂ v v = 1)
    (huv : inner ℂ u v = 0) (x y : Ket d) (phaseFactor : ℂ) (phase : ‖phaseFactor‖ = 1) (a b t : ℝ)
    (X : V x = (a : ℂ) • u + (b : ℂ) • v) (Y : phaseFactor • V y = (a : ℂ) • u - (b : ℂ) • v)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : ∃ M : POVM (Fin 3) d,
    rates M x y = ((a * t + b) ^ 2 / 2, (a * t - b) ^ 2 / 2) := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  have rr : r ^ 2 = 1 / 2 := by norm_num [r, inv_pow, Real.sq_sqrt]
  let g := (r : ℂ) • ((t : ℂ) • u + v); let h := (r : ℂ) • ((t : ℂ) • u - v)
  have plus z : inner ℂ g z = (r : ℂ) * ((t : ℂ) * inner ℂ u z + inner ℂ v z) := by
    simp [g, mul_add]
  have minus z : inner ℂ h z = (r : ℂ) * ((t : ℂ) * inner ℂ u z - inner ℂ v z) := by
    simp [h, mul_sub]
  have vu : inner ℂ v u = 0 := by rw [← inner_conj_symm v u, huv]; simp
  have ortho : Orthonormal ℂ (![u, v] : Fin 2 → EuclideanSpace ℂ d) := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> first | exact hu | exact hv | exact huv | exact vu
  -- Bessel bounds the conclusive effects on the entire input space, not only on the span.
  have B z : ‖inner ℂ u z‖ ^ 2 + ‖inner ℂ v z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    simpa [Fin.sum_univ_two] using (ortho.sum_inner_products_le (s := Finset.univ) z)
  have contract z : ‖inner ℂ g z‖ ^ 2 + ‖inner ℂ h z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [plus, minus, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, rr]
    have para := parallelogram_law_with_norm_mul ℂ ((t : ℂ) * inner ℂ u z) (inner ℂ v z)
    have ht2 : t ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1 + t by linarith)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at para
    nlinarith [B z, mul_nonneg (sub_nonneg.mpr ht2) (sq_nonneg ‖inner ℂ u z‖), sq_abs t]
  let M := pairMeasurement g h contract
  have pg (z : Ket d) : p M z 0 = ‖inner ℂ g (V z)‖ ^ 2 := (born M z 0).trans (dyad_form g _)
  have ph (z : Ket d) : p M z 1 = ‖inner ℂ h (V z)‖ ^ 2 := (born M z 1).trans (dyad_form h _)
  have shift (k : EuclideanSpace ℂ d) : ‖inner ℂ k (V y)‖ = ‖inner ℂ k (phaseFactor • V y)‖ := by
    rw [inner_smul_right, norm_mul, phase, one_mul]
  refine ⟨M, ?_⟩; change ((p M x 0 + p M y 1) / 2, (p M x 1 + p M y 0) / 2) = _
  rw [pg, ph, ph, pg, shift h, shift g, plus, minus, minus, plus, X, Y]
  simp only [inner_add_right, inner_sub_right, inner_smul_right, hu, hv, huv, vu, mul_one, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, sub_neg_eq_add, ← sub_eq_add_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1 <;> nlinarith only [congrArg (· * (a * t + b) ^ 2) rr, congrArg (· * (a * t - b) ^ 2) rr]

omit [DecidableEq d] in
/-- Fix the relative phase and normalize the sum and difference of the two kets. -/
private lemma frame (x y : Ket d) (c a b : ℝ) (hc : c = ‖Braket.dot x y‖)
    (ha : 0 < a) (hb : 0 < b) (aa : 2 * a ^ 2 = 1 + c) (bb : 2 * b ^ 2 = 1 - c) :
    ∃ u v : EuclideanSpace ℂ d, ∃ k : ℂ, inner ℂ u u = 1 ∧ inner ℂ v v = 1 ∧
      inner ℂ u v = 0 ∧ ‖k‖ = 1 ∧ V x = (a : ℂ) • u + (b : ℂ) • v ∧
      k • V y = (a : ℂ) • u - (b : ℂ) • v := by
  classical
  let z := Braket.dot x y
  let k : ℂ := if z = 0 then 1 else (star z) / (c : ℂ)
  have kn : ‖k‖ = 1 := by
    by_cases h : z = 0
    · simp [k, h]
    · simp [k, h, hc, z, norm_ne_zero_iff.mpr h]
  have kz : k * z = (c : ℂ) := by
    by_cases h : z = 0
    · change c = ‖z‖ at hc; simp [k, h, hc]
    · have nn : c ≠ 0 := hc ▸ norm_ne_zero_iff.mpr h
      rw [show k = star z / (c : ℂ) by simp [k, h], div_mul_eq_mul_div, mul_comm (star z),
        RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hc]
      push_cast; field_simp
  let X := V x; let Y := k • V y
  have xx : inner ℂ X X = 1 := by rw [inner_self_eq_norm_sq_to_K, vnorm]; norm_num
  have yy : inner ℂ Y Y = 1 := by
    rw [inner_self_eq_norm_sq_to_K, show ‖Y‖ = 1 by simp [Y, norm_smul, kn, vnorm]]; norm_num
  have xy : inner ℂ X Y = (c : ℂ) := by rw [inner_smul_right, dot_eq]; exact kz
  have yx : inner ℂ Y X = (c : ℂ) := by rw [← inner_conj_symm Y X, xy, Complex.conj_ofReal]
  let A : ℂ := ((2 * a : ℝ) : ℂ)⁻¹; let B : ℂ := ((2 * b : ℝ) : ℂ)⁻¹
  let u := A • (X + Y); let v := B • (X - Y)
  have a0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have b0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have halfA : (a : ℂ) * A = 1 / 2 := by dsimp [A]; push_cast; field_simp
  have halfB : (b : ℂ) * B = 1 / 2 := by dsimp [B]; push_cast; field_simp
  have plus : inner ℂ (X + Y) (X + Y) = ((4 * a ^ 2 : ℝ) : ℂ) := by
    rw [inner_add_left, inner_add_right, inner_add_right, xx, xy, yx, yy,
      show 4 * a ^ 2 = 1 + c + (c + 1) by linarith only [aa]]; push_cast; ring
  have minus : inner ℂ (X - Y) (X - Y) = ((4 * b ^ 2 : ℝ) : ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, xx, xy, yx, yy,
      show 4 * b ^ 2 = 1 - c - (c - 1) by linarith only [bb]]; push_cast; ring
  have zero : inner ℂ (X + Y) (X - Y) = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, xx, xy, yx, yy]; ring
  refine ⟨u, v, k, ?_, ?_, ?_, kn, ?_, ?_⟩
  · simp only [u, inner_smul_left, inner_smul_right, plus, A, map_inv₀, Complex.conj_ofReal]
    push_cast; field_simp; ring
  · simp only [v, inner_smul_left, inner_smul_right, minus, B, map_inv₀, Complex.conj_ofReal]
    push_cast; field_simp; ring
  · simp only [u, v, inner_smul_left, inner_smul_right, zero, mul_zero]
  · change X = _; dsimp only [u, v]; rw [smul_smul, smul_smul, halfA, halfB, ← smul_add]; module
  · change Y = _; dsimp only [u, v]; rw [smul_smul, smul_smul, halfA, halfB, ← smul_sub]; module

/-- A state-independent random guess, used when the two input rays coincide. -/
private lemma coin (x y : Ket d) (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1 / 2) :
    ∃ M : POVM (Fin 3) d, rates M x y = (k, k) := by
  let f : Fin 3 → ℝ := ![k, k, 1 - 2 * k]
  have nn i : 0 ≤ f i := by fin_cases i <;> dsimp [f] <;> linarith
  let M : POVM (Fin 3) d := {
    mats i := f i • 1
    nonneg i := smul_nonneg (nn i) zero_le_one
    normalized := by
      rw [← Finset.sum_smul, Fin.sum_univ_three]; simp [f, show k + k + (1 - 2 * k) = 1 by ring] }
  have probs (z : Ket d) i : p M z i = f i := by
    change inner ℝ (f i • (1 : HermitianMat d ℂ)) (MState.pure z).M = _
    rw [real_inner_smul_left, HermitianMat.one_inner, (MState.pure z).tr, mul_one]
  refine ⟨M, ?_⟩; change ((p M x 0 + p M y 1) / 2, (p M x 1 + p M y 0) / 2) = _
  simp_rw [probs]; dsimp [f]; congr 1 <;> ring

private lemma attain (x y : Ket d) (m : ℝ) (hm : 0 ≤ m) :
    ∃ M : POVM (Fin 3) d, (rates M x y).2 ≤ m ∧ (rates M x y).1 = value ‖Braket.dot x y‖ m := by
  let c := ‖Braket.dot x y‖
  have cn : 0 ≤ c := norm_nonneg _
  have cu : c ≤ 1 := by
    rw [show c = ‖inner ℂ (V x) (V y)‖ from congrArg norm (dot_eq x y).symm]
    simpa only [vnorm, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (V x) (V y)
  change ∃ M, _ ∧ _ = value c m
  by_cases same : c = 1
  · obtain ⟨M, h⟩ := coin x y (min m (1 / 2)) (le_min hm (by norm_num)) (min_le_right ..)
    refine ⟨M, ?_, ?_⟩
    · rw [h]; exact min_le_left ..
    · rw [h, same, value]; norm_num; split_ifs with z
      · rw [min_eq_left z, Real.sq_sqrt hm]
      · exact min_eq_right (le_of_not_ge z)
  let a := Real.sqrt ((1 + c) / 2); let b := Real.sqrt ((1 - c) / 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith [lt_of_le_of_ne cu same])
  have aa : a ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
  have bb : b ^ 2 = (1 - c) / 2 := Real.sq_sqrt (by linarith)
  have ba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  obtain ⟨u, v, k, uu, vv, uv, kn, X, Y⟩ := frame x y c a b rfl ha hb (by linarith) (by linarith)
  have fam (t : ℝ) (tn : 0 ≤ t) (tu : t ≤ 1) := family u v uu vv uv x y k kn a b t X Y tn tu
  have disc : Real.sqrt (1 - c ^ 2) = 2 * a * b := by
    have pos : 0 ≤ 1 - c ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr cu) (by linarith : 0 ≤ 1 + c)]
    apply (Real.sqrt_eq_iff_mul_self_eq pos (by positivity)).mpr
    nlinarith only [congrArg₂ (· * ·) aa bb]
  have crit : (1 - Real.sqrt (1 - c ^ 2)) / 2 = (a - b) ^ 2 / 2 := by
    rw [disc]; nlinarith only [aa, bb]
  have plateau : (1 + Real.sqrt (1 - c ^ 2)) / 2 = (a + b) ^ 2 / 2 := by
    rw [disc]; nlinarith only [aa, bb]
  rw [value, crit]; split_ifs with lo
  · -- Below the critical margin choose the strength that spends the entire budget.
    let t := (b + Real.sqrt (2 * m)) / a
    have le : Real.sqrt (2 * m) ≤ a - b := (Real.sqrt_le_iff).mpr ⟨sub_nonneg.mpr ba, by linarith⟩
    obtain ⟨M, hit⟩ := fam t (div_nonneg (add_nonneg hb.le (Real.sqrt_nonneg _)) ha.le)
      ((div_le_one ha).mpr (by linarith))
    have at' : a * t = b + Real.sqrt (2 * m) := by dsimp [t]; field_simp
    refine ⟨M, ?_, ?_⟩
    · rw [hit, at']; dsimp; rw [add_sub_cancel_left, Real.sq_sqrt (by positivity)]; linarith
    · rw [hit, at']; dsimp only
      have root : Real.sqrt (1 - c) = Real.sqrt 2 * b := by
        apply (Real.sqrt_eq_iff_mul_self_eq (sub_nonneg.mpr cu) (by positivity)).mpr
        nlinarith only [congrArg₂ (· * ·) (Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))) bb]
      rw [root, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have sq := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
      nlinarith only [congrArg (· * Real.sqrt m ^ 2) sq, congrArg (· * b ^ 2) sq]
  · obtain ⟨M, hit⟩ := fam 1 (by norm_num) le_rfl
    refine ⟨M, ?_, ?_⟩
    · rw [hit]; simpa using (le_of_not_ge lo)
    · rw [hit, plateau]; simp

/-- **Maximum success with a weak error margin.** For equally likely pure states with overlap
magnitude $c$ and budget $m\ge0$, the greatest success probability among all three-outcome
measurements with unconditional error at most $m$ is $(\sqrt m+\sqrt{1-c})^2$ up to the margin
$(1-\sqrt{1-c^2})/2$, and $(1+\sqrt{1-c^2})/2$ thereafter. The constraint bounds the total
probability of a wrong guess, not the error probability given a conclusive outcome. Orthogonal
and coincident rays are allowed; the measurement acts on the original finite-dimensional system.

Source: A. Hayashi, T. Hashimoto and M. Horibe, *State discrimination with error margin and
its locality*, Phys. Rev. A 78 (2008), 012333, [DOI](https://doi.org/10.1103/PhysRevA.78.012333),
read in [arXiv:0804.4349v2, §II, (5), (8), p. 2](https://arxiv.org/pdf/0804.4349v2#page=2)
and [(16), p. 4](https://arxiv.org/pdf/0804.4349v2#page=4). The source excludes coincident rays
and works in the two-dimensional span of the inputs; the coincident-ray case and the optimum over
all measurements on the original finite-dimensional space are proved here. The source takes
$0\le m\le1$; budgets above one are derived here. -/
public theorem maximum_success (x y : Ket d) (m : ℝ) (hm : 0 ≤ m) :
    IsGreatest {s : ℝ | ∃ M : POVM (Fin 3) d, (rates M x y).2 ≤ m ∧ (rates M x y).1 = s}
      (value ‖Braket.dot x y‖ m) := by
  refine ⟨attain x y m hm, ?_⟩; rintro _ ⟨M, le, rfl⟩
  unfold value; split_ifs
  · exact small_bound M x y m le
  · exact large_bound M x y

omit [DecidableEq d] in
/-- **Monotonicity in the unconditional error margin.** On budgets $m\ge0$, relaxing the error
budget cannot lower the optimal probability of a correct guess.

Source: Hayashi, Hashimoto and Horibe, [§II, (5), p. 2](https://arxiv.org/pdf/0804.4349v2#page=2)
and [(16), p. 4](https://arxiv.org/pdf/0804.4349v2#page=4). The monotonicity is derived here. -/
public lemma value_monotone (x y : Ket d) :
    MonotoneOn (value ‖Braket.dot x y‖) (Set.Ici 0) := by
  classical
  intro a ha b hb h
  obtain ⟨M, le, hit⟩ := (maximum_success x y a ha).1
  exact (maximum_success x y b hb).2 ⟨M, le.trans h, hit⟩

end PhyslibExt.QuantumInfo.WeakErrorMargin
