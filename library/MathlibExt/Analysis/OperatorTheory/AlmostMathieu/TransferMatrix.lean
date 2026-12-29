/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.LyapunovExponent

/-!
# Transfer matrices

Transfer matrices of the difference equation `u (n + 1) + u (n - 1) + v (x + n α) u n = z u n`,
their entries, the action on the Weyl solutions, and the resulting bounds.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory Matrix Polynomial
open scoped ComplexConjugate

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- The one-step transfer matrix `!![0, 1; -1, z - v y]` at the phase `y`. -/
noncomputable def transT (v : ℝ → ℝ) (y : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, z - v y]

/-- The `n`-step transfer matrix, the product of the one-step matrices at the phases
`x + n α, …, x + α`. -/
noncomputable def transA (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 => transT v (x + (n + 1) * α) z * transA v α x z n

/-- The determinants of `z - H` on the intervals `[1, n]`, where `H` is the discrete Schrödinger
operator with potential `n ↦ v (x + n α)`, defined by their three-term recursion. -/
noncomputable def dirDet (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => z - v (x + α)
  | n + 2 => (z - v (x + (n + 2) * α)) * dirDet v α x z (n + 1) - dirDet v α x z n

section

variable (v : ℝ → ℝ) (α x : ℝ) (z : ℂ)

private theorem det_transT (y : ℝ) : (transT v y z).det = 1 := by
  simp [transT, Matrix.det_fin_two]

/-- The transfer matrices have determinant one. -/
theorem det_transA (n : ℕ) : (transA v α x z n).det = 1 := by
  induction n with
  | zero => simp [transA]
  | succ n ih => rw [transA, Matrix.det_mul, det_transT, ih, mul_one]

/-- The transfer matrix over `m + n` steps at the phase `x` is the product of the one over `m` steps
at the phase `x + n α` and the one over `n` steps at the phase `x`. -/
theorem transA_add (m n : ℕ) :
    transA v α x z (m + n) = transA v α (x + n * α) z m * transA v α x z n := by
  induction m with
  | zero => simp [transA]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by ring, transA, ih, transA, Matrix.mul_assoc]
    congr 2
    push_cast
    ring

/-- The entries of the transfer matrix over `n + 2` steps at the phase `x`, in terms of
`D x n = dirDet v α x z n`: the first row is `-D (x + α) n, D x (n + 1)` and the second row is
`-D (x + α) (n + 1), D x (n + 2)`. -/
theorem transA_eq (n : ℕ) : transA v α x z (n + 2) =
    !![-dirDet v α (x + α) z n, dirDet v α x z (n + 1);
       -dirDet v α (x + α) z (n + 1), dirDet v α x z (n + 2)] := by
  induction n with
  | zero =>
    simp only [transA, transT, dirDet, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf
  | succ n ih =>
    rw [transA, ih, transT]
    have e : x + α + ((n : ℝ) + 2) * α = x + (((n + 2 : ℕ) : ℝ) + 1) * α := by push_cast; ring
    have e' : x + (((n + 1 : ℕ) : ℝ) + 2) * α = x + (((n + 2 : ℕ) : ℝ) + 1) * α := by
      push_cast; ring
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [dirDet, e]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp only [dirDet, e']
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring

/-- The trace of the transfer matrix over `n + 2` steps is
`dirDet v α x z (n + 2) - dirDet v α (x + α) z n`. -/
theorem trace_transA (n : ℕ) : (transA v α x z (n + 2)).trace =
    dirDet v α x z (n + 2) - dirDet v α (x + α) z n := by
  rw [transA_eq, Matrix.trace_fin_two]
  simp
  ring

/-- The value of `dirDet` at the complex conjugate of an energy `z` is the complex conjugate of its
value at `z`. -/
theorem dirDet_conj : ∀ n, dirDet v α x (conj z) n = conj (dirDet v α x z n)
  | 0 => by simp [dirDet]
  | 1 => by simp [dirDet]
  | n + 2 => by
    rw [dirDet, dirDet, dirDet_conj (n + 1), dirDet_conj n]
    simp

/- The determinants on intervals do not vanish off the real axis. -/
private theorem dirDet_im_mul_conj_pos {z : ℂ} (hz : 0 < z.im) (n : ℕ) :
    0 < (dirDet v α x z (n + 1) * conj (dirDet v α x z n)).im := by
  induction n with
  | zero => simpa [dirDet] using hz
  | succ n ih =>
    have h1 : (dirDet v α x z (n + 2) * conj (dirDet v α x z (n + 1))).im =
        z.im * Complex.normSq (dirDet v α x z (n + 1)) +
          (dirDet v α x z (n + 1) * conj (dirDet v α x z n)).im := by
      rw [dirDet]
      simp only [mul_im, sub_re, mul_re, sub_im, conj_re, conj_im, ofReal_re, ofReal_im,
        Complex.normSq_apply]
      ring
    rw [show n + 1 + 1 = n + 2 by ring, h1]
    have h2 : 0 ≤ z.im * Complex.normSq (dirDet v α x z (n + 1)) :=
      mul_nonneg hz.le (Complex.normSq_nonneg _)
    linarith

private theorem dirDet_ne_zero {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) : dirDet v α x z n ≠ 0 := by
  have key : ∀ w : ℂ, 0 < w.im → dirDet v α x w n ≠ 0 := by
    intro w hw h0
    have h := dirDet_im_mul_conj_pos v α x hw n
    rw [h0] at h
    simp at h
  rcases lt_or_gt_of_ne hz with h | h
  · intro h0
    have h1 := key (conj z) (by simpa using h)
    rw [dirDet_conj, h0] at h1
    simp at h1
  · exact key z h

end

/-- The monic polynomials in the energy whose values are the determinants `dirDet`. -/
noncomputable def dirPoly (v : ℝ → ℝ) (α x : ℝ) : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X - C (v (x + α) : ℂ)
  | n + 2 => (X - C (v (x + (n + 2) * α) : ℂ)) * dirPoly v α x (n + 1) - dirPoly v α x n

/-- The value of the polynomial `dirPoly v α x n` at `z` is `dirDet v α x z n`. -/
theorem eval_dirPoly (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) :
    ∀ n, (dirPoly v α x n).eval z = dirDet v α x z n
  | 0 => by simp [dirPoly, dirDet]
  | 1 => by simp [dirPoly, dirDet]
  | n + 2 => by
    rw [dirPoly, dirDet, eval_sub, eval_mul, eval_dirPoly v α x z (n + 1), eval_dirPoly v α x z n]
    simp

/-- The polynomial `dirPoly v α x n` is monic of degree `n`. -/
theorem dirPoly_monic (v : ℝ → ℝ) (α x : ℝ) :
    ∀ n, (dirPoly v α x n).Monic ∧ (dirPoly v α x n).natDegree = n
  | 0 => by simp [dirPoly, monic_one]
  | 1 => by simp [dirPoly, monic_X_sub_C]
  | n + 2 => by
    obtain ⟨h1, h2⟩ := dirPoly_monic v α x (n + 1)
    obtain ⟨-, h4⟩ := dirPoly_monic v α x n
    have h5 : ((X - C (v (x + (n + 2) * α) : ℂ)) * dirPoly v α x (n + 1)).Monic :=
      (monic_X_sub_C _).mul h1
    have h6 : ((X - C (v (x + (n + 2) * α) : ℂ)) * dirPoly v α x (n + 1)).natDegree = n + 2 := by
      rw [(monic_X_sub_C _).natDegree_mul h1, natDegree_X_sub_C, h2]; ring
    have h7 : (dirPoly v α x n).degree <
        ((X - C (v (x + (n + 2) * α) : ℂ)) * dirPoly v α x (n + 1)).degree := by
      apply degree_lt_degree
      rw [h4, h6]; omega
    rw [dirPoly]
    refine ⟨h5.sub_of_left h7, ?_⟩
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h4, h6]; omega), h6]

/- A monic polynomial with real roots grows away from the real axis. -/
private theorem norm_eval_le_of_real_roots {p : ℂ[X]} (hp : p.Monic)
    (hr : ∀ z : ℂ, p.eval z = 0 → z.im = 0) (E t : ℝ) :
    ‖p.eval (E : ℂ)‖ ≤ ‖p.eval ((E : ℂ) + t * I)‖ := by
  have hs : p = (p.roots.map fun a ↦ X - C a).prod := by
    have := (IsAlgClosed.splits p).eq_prod_roots
    rwa [hp.leadingCoeff, C_1, one_mul] at this
  have key : ∀ s : Multiset ℂ, (∀ a ∈ s, a.im = 0) →
      ‖((s.map fun a ↦ X - C a).prod).eval (E : ℂ)‖ ≤
        ‖((s.map fun a ↦ X - C a).prod).eval ((E : ℂ) + t * I)‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_mul, norm_mul, norm_mul]
      refine mul_le_mul ?_ (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _)
        (norm_nonneg _)
      have ha : a.im = 0 := hs a (Multiset.mem_cons_self a s)
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, ha, sub_zero, mul_zero, add_zero, add_re,
        mul_re, I_re, I_im, mul_one, sub_self, add_im, mul_im, zero_add, eval_sub, eval_X, eval_C]
      nlinarith [mul_self_nonneg t]
  rw [hs]
  exact key _ fun a ha ↦ hr a (mem_roots'.mp ha).2

/-- For real `E` and `t`, the modulus of `dirDet v α x z n` at the energy `z = E` is at most its
modulus at `z = E + i t`. -/
theorem norm_dirDet_le (v : ℝ → ℝ) (α x : ℝ) (n : ℕ) (E t : ℝ) :
    ‖dirDet v α x E n‖ ≤ ‖dirDet v α x ((E : ℂ) + t * I) n‖ := by
  rw [← eval_dirPoly, ← eval_dirPoly]
  refine norm_eval_le_of_real_roots (dirPoly_monic v α x n).1 (fun z hz ↦ ?_) E t
  by_contra h
  rw [eval_dirPoly] at hz
  exact dirDet_ne_zero v α x h n hz

section Weyl

variable {v : ℝ → ℝ} {B : ℝ}

/- The transfer matrices act on the Weyl solution by multiplication. -/
private theorem transA_mulVec_weylM (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im)
    (n : ℕ) : transA v α x z n *ᵥ ![1, -weylM v α x z] =
      (∏ j ∈ Finset.range n, -weylM v α (x + j * α) z) • ![1, -weylM v α (x + n * α) z] := by
  induction n with
  | zero => simp [transA]
  | succ n ih =>
    rw [transA, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Finset.prod_range_succ, mul_smul]
    congr 1
    have h := weylM_mul_eq hB α (x + n * α) hz
    have e : x + n * α + α = x + ((n : ℝ) + 1) * α := by ring
    rw [e] at h
    have e' : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
    rw [e', transT]
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -h

/- An eigenvalue of a `2 × 2` matrix of determinant one. -/
private theorem trace_eq_of_mulVec {A : Matrix (Fin 2) (Fin 2) ℂ} {μ s : ℂ} (hdet : A.det = 1)
    (h : A *ᵥ ![1, s] = μ • ![1, s]) : μ * A.trace = μ ^ 2 + 1 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two]
  linear_combination hdet + (μ - A 1 1) * h0 + A 0 1 * h1

/-- The product of `-weylM v α (x + j α) z` over `0 ≤ j < q`. -/
noncomputable def weylMult (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) (q : ℕ) : ℂ :=
  ∏ j ∈ Finset.range q, -weylM v α (x + j * α) z

/-- If `v` is bounded and `Im z > 0`, then `weylMult v α x z q` is not zero. -/
theorem weylMult_ne_zero (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) (q : ℕ) :
    weylMult v α x z q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ neg_ne_zero.mpr (weylM_ne_zero hB α _ hz)

private theorem weylM_add_int (hp : Function.Periodic v 1) (α x : ℝ) (z : ℂ) (n : ℤ) :
    weylM v α (x + n) z = weylM v α x z := by
  have h := (periodic_weylM hp α z).int_mul n x
  simpa using h

/-- Let `v` be bounded and `1`-periodic, let `q α = p` for a natural number `q` and an integer `p`,
and let `Im z > 0`. The trace of the transfer matrix over `q` steps is `μ + μ⁻¹`, where
`μ = weylMult v α x z q`. -/
theorem trace_transA_eq (hB : ∀ x, |v x| ≤ B) (hp : Function.Periodic v 1) {α : ℝ} {p : ℤ} {q : ℕ}
    (hα : q * α = p) (x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (transA v α x z q).trace = weylMult v α x z q + (weylMult v α x z q)⁻¹ := by
  have h1 := transA_mulVec_weylM hB α x hz q
  rw [hα, weylM_add_int hp] at h1
  have h2 := trace_eq_of_mulVec (det_transA v α x z q) h1
  have h3 := weylMult_ne_zero hB α x hz q
  change weylMult v α x z q * _ = weylMult v α x z q ^ 2 + 1 at h2
  field_simp
  linear_combination h2

/-- Let `v` be bounded and `1`-periodic, let `q α = p` for a natural number `q ≠ 0` and an integer
`p`, and let `Im z > 0`. Then `weylMult v α x z q` has modulus less than one. -/
theorem norm_weylMult_lt_one (hB : ∀ x, |v x| ≤ B) (hp : Function.Periodic v 1) {α : ℝ} {p : ℤ}
    {q : ℕ} (hq : q ≠ 0) (hα : q * α = p) (x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖weylMult v α x z q‖ < 1 := by
  have him : ∀ y, 0 < (weylM v α y z).im := fun y ↦ weylM_im_pos hB α y hz
  have h1 := prod_norm_sq_mul_le (w := fun j ↦ z - v (x + ((j : ℝ) + 1) * α))
    (m := fun j ↦ weylM v α (x + j * α) z) hz q (fun j _ ↦ ?_) (fun j _ ↦ by simp)
    (fun j _ ↦ him _) ?_
  · simp only [Nat.cast_zero, zero_mul, add_zero, hα, weylM_add_int hp] at h1
    have h2 : (∏ j ∈ Finset.range q, ‖weylM v α (x + j * α) z‖ ^ 2) * (1 + z.im ^ 2) ^ q ≤ 1 := by
      have := him x
      by_contra hcon
      push Not at hcon
      nlinarith
    have h3 : 1 < (1 + z.im ^ 2) ^ q := one_lt_pow₀ (by nlinarith) hq
    have h4 : ‖weylMult v α x z q‖ ^ 2 = ∏ j ∈ Finset.range q, ‖weylM v α (x + j * α) z‖ ^ 2 := by
      rw [weylMult, norm_prod, ← Finset.prod_pow]
      simp only [norm_neg]
    rw [← h4] at h2
    have h5 : ‖weylMult v α x z q‖ ^ 2 < 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    nlinarith [norm_nonneg (weylMult v α x z q)]
  · have h := weylM_mul_eq hB α (x + j * α) hz
    have e : x + j * α + α = x + ((j : ℝ) + 1) * α := by ring
    rw [e] at h
    push_cast
    exact h
  · exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (norm_weylM_le hB α _ hz)

/- A number of the form `μ + μ⁻¹` with `0 < |μ| < 1` does not belong to `[-2, 2]`. -/
private theorem two_lt_abs_of_add_inv {μ : ℂ} {c : ℝ} (h0 : μ ≠ 0) (h1 : ‖μ‖ < 1)
    (h : μ + μ⁻¹ = (c : ℂ)) : 2 < |c| := by
  have hn : 0 < Complex.normSq μ := Complex.normSq_pos.mpr h0
  have hn1 : Complex.normSq μ < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg μ]
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  rw [add_im, Complex.inv_im, ofReal_im] at him
  rw [add_re, Complex.inv_re, ofReal_re] at hre
  have h2 : μ.im = 0 := by
    have h3 : μ.im * (Complex.normSq μ - 1) = 0 := by
      field_simp at him
      linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact h4
    · linarith
  have h3 : Complex.normSq μ = μ.re ^ 2 := by rw [Complex.normSq_apply, h2]; ring
  rw [h3] at hn hn1 hre
  have h4 : μ.re ≠ 0 := by rintro h5; rw [h5] at hn; norm_num at hn
  have h5 : c = μ.re + μ.re⁻¹ := by rw [← hre]; field_simp
  have h6 : |c| ^ 2 = (μ.re - μ.re⁻¹) ^ 2 + 4 := by
    rw [sq_abs, h5]; field_simp; ring
  have h7 : 0 < (μ.re - μ.re⁻¹) ^ 2 := by
    have : μ.re - μ.re⁻¹ ≠ 0 := by
      intro h8
      field_simp at h8
      nlinarith
    positivity
  nlinarith [abs_nonneg c]

/-- Let `v` be bounded and `1`-periodic and let `(n + 2) α` be an integer. If the trace of the
transfer matrix over `n + 2` steps at the energy `z` is a real number in `[-2, 2]`, then `z` is
real. -/
theorem im_eq_zero_of_trace_transA (hB : ∀ x, |v x| ≤ B) (hp : Function.Periodic v 1) {α : ℝ}
    {p : ℤ} {n : ℕ} (hα : ((n + 2 : ℕ) : ℝ) * α = p) (x : ℝ) {z : ℂ} {c : ℝ} (hc : |c| ≤ 2)
    (h : (transA v α x z (n + 2)).trace = (c : ℂ)) : z.im = 0 := by
  have key : ∀ w : ℂ, 0 < w.im → (transA v α x w (n + 2)).trace ≠ (c : ℂ) := by
    intro w hw h1
    rw [trace_transA_eq hB hp hα x hw] at h1
    have := two_lt_abs_of_add_inv (weylMult_ne_zero hB α x hw _)
      (norm_weylMult_lt_one hB hp (by omega) hα x hw) h1
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · refine key (conj z) (by simpa using h1) ?_
    rw [trace_transA, dirDet_conj, dirDet_conj, ← map_sub, ← trace_transA, h, Complex.conj_ofReal]
  · exact key z h1 h

/-- Let `v` be continuous, bounded and `1`-periodic, let `q α = p` for a natural number `q ≠ 0` and
an integer `p`, and let `Im z > 0`. At some phase the trace of the transfer matrix over `q` steps
has modulus at least `exp (q L) - 1`, where `L` is the Lyapunov exponent at `z`. -/
theorem exists_norm_trace_ge (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) {α : ℝ} {p : ℤ} {q : ℕ} (hq : q ≠ 0) (hα : q * α = p) {z : ℂ}
    (hz : 0 < z.im) : ∃ x, Real.exp (q * lyap v α z) - 1 ≤ ‖(transA v α x z q).trace‖ := by
  have hc := continuous_weylM_left hv hB α hz
  have hne : ∀ y, weylM v α y z ≠ 0 := fun y ↦ weylM_ne_zero hB α y hz
  have hlc : Continuous fun x ↦ Real.log ‖weylM v α x z‖ :=
    hc.norm.log fun x ↦ (norm_pos_iff.mpr (hne x)).ne'
  have hgc : ∀ j : ℕ, Continuous fun x ↦ Real.log ‖weylM v α (x + j * α) z‖ := fun j ↦
    hlc.comp (by fun_prop : Continuous fun x : ℝ ↦ x + j * α)
  have hsum : ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range q, Real.log ‖weylM v α (x + j * α) z‖ =
      -(q * lyap v α z) := by
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hgc j).intervalIntegrable _ _]
    have h1 : ∀ j ∈ Finset.range q, ∫ x in (0 : ℝ)..1, Real.log ‖weylM v α (x + j * α) z‖ =
        ∫ x in (0 : ℝ)..1, Real.log ‖weylM v α x z‖ := fun j _ ↦
      intervalIntegral_add_right_eq (f := fun x ↦ Real.log ‖weylM v α x z‖)
        (fun x ↦ by simp only [weylM_add_one hp]) (j * α)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, lyap]
    ring
  obtain ⟨x, hx⟩ : ∃ x, ∑ j ∈ Finset.range q, Real.log ‖weylM v α (x + j * α) z‖ ≤
      -(q * lyap v α z) := by
    by_contra hcon
    push Not at hcon
    have hsc : Continuous fun x ↦ ∑ j ∈ Finset.range q, Real.log ‖weylM v α (x + j * α) z‖ :=
      continuous_finsetSum _ fun j _ ↦ hgc j
    have h1 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (one_pos : (0 : ℝ) < 1) (f := fun _ ↦ -(q * lyap v α z)) continuousOn_const hsc.continuousOn
      (fun x _ ↦ (hcon x).le) ⟨0, by simp, hcon 0⟩
    rw [hsum, intervalIntegral.integral_const] at h1
    simp at h1
  refine ⟨x, ?_⟩
  have hμ := weylMult_ne_zero hB α x hz q
  have h1 : Real.exp (q * lyap v α z) ≤ ‖weylMult v α x z q‖⁻¹ := by
    have h2 : Real.log ‖weylMult v α x z q‖ =
        ∑ j ∈ Finset.range q, Real.log ‖weylM v α (x + j * α) z‖ := by
      rw [weylMult, norm_prod, Real.log_prod]
      · simp only [norm_neg]
      · exact fun j _ ↦ (norm_pos_iff.mpr (neg_ne_zero.mpr (hne _))).ne'
    rw [← h2] at hx
    rw [← Real.exp_log (inv_pos.mpr (norm_pos_iff.mpr hμ)), Real.log_inv]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [trace_transA_eq hB hp hα x hz]
  have h3 := norm_weylMult_lt_one hB hp hq hα x hz
  have h4 : ‖(weylMult v α x z q)⁻¹‖ - ‖weylMult v α x z q‖ ≤
      ‖weylMult v α x z q + (weylMult v α x z q)⁻¹‖ := by
    have h5 := norm_sub_norm_le (weylMult v α x z q)⁻¹ (-weylMult v α x z q)
    rwa [norm_neg, sub_neg_eq_add, add_comm (weylMult v α x z q)⁻¹] at h5
  rw [norm_inv] at h4
  linarith

/-- Let `v` be bounded and let `Im z > 0`. Then
`(weylM v α x z - weylStar v α x z) * dirDet v α x z n` is the product of
`-(weylM v (-α) (x + (j + 1) α) z)⁻¹` over `0 ≤ j ≤ n` minus the product of `-weylM v α (x + j α) z`
over `0 ≤ j ≤ n`. -/
theorem mul_dirDet_eq (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) (n : ℕ) :
    (weylM v α x z - weylStar v α x z) * dirDet v α x z n =
      (∏ j ∈ Finset.range (n + 1), -(weylM v (-α) (x + (j + 1) * α) z)⁻¹) -
        ∏ j ∈ Finset.range (n + 1), -weylM v α (x + j * α) z := by
  have hm : ∀ y, -(weylM v (-α) (y + α) z)⁻¹ = z - v y + weylM v (-α) y z := by
    intro y
    have h := weylM_mul_eq hB (-α) (y + α) hz
    rw [add_neg_cancel_right] at h
    have hne := weylM_ne_zero hB (-α) (y + α) hz
    field_simp
    linear_combination -h
  have hφ : ∀ n : ℕ, -(weylM v (-α) (x + ((n : ℝ) + 1) * α) z)⁻¹ =
      z - v (x + n * α) + weylM v (-α) (x + n * α) z := by
    intro n
    rw [← hm]
    congr 3
    ring
  induction n using Nat.twoStepInduction with
  | zero =>
    have h := hφ 0
    simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero] at h
    simp [dirDet, h, weylStar]
    ring
  | one =>
    have h0 := hφ 0
    have h1 := hφ 1
    have h2 := weylM_mul_eq hB α x hz
    have h3 := weylM_mul_eq hB (-α) (x + α) hz
    rw [add_neg_cancel_right] at h3
    simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero, Nat.cast_one] at h0 h1
    rw [Finset.prod_range_succ, Finset.prod_range_one, Finset.prod_range_succ,
      Finset.prod_range_one]
    simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero, Nat.cast_one]
    rw [h0, h1, dirDet, weylStar]
    linear_combination (-1 : ℂ) * h3 + h2
  | more n ih1 ih2 =>
    rw [dirDet]
    have h1 := hφ (n + 2)
    have h2 := weylM_mul_eq hB α (x + (n + 1 : ℕ) * α) hz
    have h3 := weylM_mul_eq hB (-α) (x + ((n + 1 : ℕ) + 1) * α) hz
    have e1 : x + ((n + 1 : ℕ) : ℝ) * α + α = x + ((n + 2 : ℕ) : ℝ) * α := by push_cast; ring
    have e2 : x + (((n + 1 : ℕ) : ℝ) + 1) * α + -α = x + ((n + 1 : ℕ) : ℝ) * α := by
      push_cast; ring
    have e3 : x + (((n + 1 : ℕ) : ℝ) + 1) * α = x + ((n + 2 : ℕ) : ℝ) * α := by push_cast; ring
    rw [e1] at h2
    rw [e2, e3] at h3
    have e4 : x + ((n : ℝ) + 2) * α = x + ((n + 2 : ℕ) : ℝ) * α := by push_cast; ring
    rw [e4, mul_sub, ih1]
    have ih2' : (weylM v α x z - weylStar v α x z) *
        ((z - v (x + ((n + 2 : ℕ) : ℝ) * α)) * dirDet v α x z (n + 1)) =
        (z - v (x + ((n + 2 : ℕ) : ℝ) * α)) *
        ((weylM v α x z - weylStar v α x z) * dirDet v α x z (n + 1)) := by ring
    rw [ih2', ih2]
    rw [Finset.prod_range_succ _ (n + 2), Finset.prod_range_succ _ (n + 2),
      Finset.prod_range_succ _ (n + 1), Finset.prod_range_succ _ (n + 1), h1, e3]
    have hne := weylM_ne_zero hB (-α) (x + ((n + 2 : ℕ) : ℝ) * α) hz
    have h4 : weylM v (-α) (x + ((n + 2 : ℕ) : ℝ) * α) z *
        -(weylM v (-α) (x + ((n + 2 : ℕ) : ℝ) * α) z)⁻¹ = -1 := by
      rw [mul_neg, mul_inv_cancel₀ hne]
    linear_combination
      (∏ j ∈ Finset.range (n + 1), -weylM v α (x + j * α) z) * h2 -
      (∏ j ∈ Finset.range (n + 1), -(weylM v (-α) (x + (j + 1) * α) z)⁻¹) * h4

end Weyl

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
