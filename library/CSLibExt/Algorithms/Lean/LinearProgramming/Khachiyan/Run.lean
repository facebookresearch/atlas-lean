/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.LinearProgramming.Khachiyan.StepAnalysis
public import CSLibExt.Algorithms.Lean.LinearProgramming.Khachiyan.SizeBounds
public import CSLibExt.Algorithms.Lean.LinearProgramming.Khachiyan.Params

/-!
# Khachiyan's ellipsoid method: the method accepts exactly the relaxed-feasible systems

Consider a system with integer rows $A_0, \dots, A_{m-1}$ of length $d \ge 2$ and an integer
right-hand side $b$.

* Soundness: if the ellipsoid method accepts, some centre $a$ satisfies the relaxed system
  $A a \le b + 2^{-e}$, where $e$ is the exponent of the relaxation (`ellipsoidDecide_sound`,
  `Satisfies.real`).
* Completeness: if the entries of the rows have absolute value below $2^{\beta}$ and $A z \le b$
  has a real solution $z$ with $|z| + 1 \le 2^{\sigma}$, where $\sigma$ is the exponent of the
  initial radius, the method accepts (`ellipsoidDecide_complete`).

The completeness proof follows the ball $B(z, r)$ of the inner radius $r = 2^{-\rho}$ through the
run. Every row has Euclidean norm at most $d 2^{\beta}$, so the ball lies in the relaxed system,
and a centre that violates a relaxed row is separated from the ball by that row. The exact
central cut keeps the ball inside the next ellipsoid, and the rounding then shrinks its radius by
at most the loss per step (`MathlibExt.Analysis.Convex.LinearFeasibility.BallIn`). Meanwhile the
determinant of the matrix drops by at least the factor $e^{-1/(2(d+1))}$ at each step, while a
ball of radius $r/2$ inside the ellipsoid keeps the determinant at least $(r/2)^{2d}$. After $N$
steps these bounds contradict each other, so the method has accepted. The same invariant keeps
every centre and matrix inside the box, so the box test never discards a step of this run.

The finite-precision method of Grötschel, Lovász and Schrijver is analysed instead through the
containment of the convex set in every ellipsoid and the decrease of the volume.

## References

* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*
  (§3.2, Theorem (3.2.1) and Lemmas (3.2.8)–(3.2.10), pp. 87–88)][grotschel1988geometric]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LinearProgramming.Khachiyan

open Matrix MathlibExt.Analysis.Convex.EllipsoidMethod MathlibExt.Analysis.Convex.LinearFeasibility

/-! ### Separation -/

section FindCut

variable (d p e : ℕ) (A : List (List ℤ)) (b u : List ℤ)

private def cutF (acc : Bool × List ℤ) (r : ℕ) : Bool × List ℤ :=
  if acc.1 then acc else
    if violated d p e u (A.getD r []) (b.getD r 0) then (true, A.getD r []) else acc

private theorem foldl_cutF_found (l : List ℕ) (acc : Bool × List ℤ) (h : acc.1 = true) :
    l.foldl (cutF d p e A b u) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons r l ih =>
    rw [List.foldl_cons, show cutF d p e A b u acc r = acc by simp [cutF, h]]
    exact ih acc h

private theorem foldl_cutF_spec (l : List ℕ) (x : List ℤ) :
    ((l.foldl (cutF d p e A b u) (false, x)).1 = false →
        ∀ r ∈ l, violated d p e u (A.getD r []) (b.getD r 0) = false) ∧
      ((l.foldl (cutF d p e A b u) (false, x)).1 = true →
        ∃ r ∈ l, violated d p e u (A.getD r []) (b.getD r 0) = true ∧
          (l.foldl (cutF d p e A b u) (false, x)).2 = A.getD r []) := by
  induction l generalizing x with
  | nil => simp
  | cons r l ih =>
    rw [List.foldl_cons]
    by_cases hv : violated d p e u (A.getD r []) (b.getD r 0) = true
    · have hF : cutF d p e A b u (false, x) r = (true, A.getD r []) := by
        unfold cutF; simp only [hv, Bool.false_eq_true, ↓reduceIte]
      rw [hF, foldl_cutF_found d p e A b u l _ rfl]
      exact ⟨fun h => by simp at h, fun _ => ⟨r, by simp, hv, rfl⟩⟩
    · have hv' : violated d p e u (A.getD r []) (b.getD r 0) = false := by simpa using hv
      have hF : cutF d p e A b u (false, x) r = (false, x) := by
        unfold cutF; simp only [hv', Bool.false_eq_true, ↓reduceIte]
      rw [hF]
      obtain ⟨ih1, ih2⟩ := ih x
      refine ⟨fun h r' hr' => ?_, fun h => ?_⟩
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact hv'
        · exact ih1 h r' hr'
      · obtain ⟨r', hr', hv'', he⟩ := ih2 h
        exact ⟨r', List.mem_cons_of_mem _ hr', hv'', he⟩

private theorem findCut_eq : findCut d p e A b u = (List.range A.length).foldl (cutF d p e A b u)
    (false, []) := rfl

-- If the separation step reports no cut, no row is violated at the centre.
private theorem findCut_fst_eq_false {d p e : ℕ} {A : List (List ℤ)} {b u : List ℤ}
    (h : (findCut d p e A b u).1 = false) :
    ∀ r < A.length, violated d p e u (A.getD r []) (b.getD r 0) = false := by
  rw [findCut_eq] at h
  intro r hr
  exact (foldl_cutF_spec d p e A b u _ []).1 h r (List.mem_range.mpr hr)

-- If the separation step reports a cut, the cut is a row violated at the centre.
private theorem findCut_fst_eq_true {d p e : ℕ} {A : List (List ℤ)} {b u : List ℤ}
    (h : (findCut d p e A b u).1 = true) :
    ∃ r < A.length, violated d p e u (A.getD r []) (b.getD r 0) = true ∧
      (findCut d p e A b u).2 = A.getD r [] := by
  rw [findCut_eq] at h ⊢
  obtain ⟨r, hr, hv, he⟩ := (foldl_cutF_spec d p e A b u _ []).2 h
  exact ⟨r, List.mem_range.mp hr, hv, he⟩

end FindCut

/-! ### Soundness -/

/-- **A centre satisfies the relaxed system.** A stored centre $u$ satisfies the relaxed system with
rows $A_0, \dots, A_{m-1}$, right-hand side $b$, precision $p$ and relaxation exponent $e$ when the
violated-row test flags no row, that is, when $\sum_{j<d} A_{rj} u_j \le 2^p b_r + 2^{p-e}$ for
every $r < m$. -/
def Satisfies (d p e : ℕ) (A : List (List ℤ)) (b u : List ℤ) : Prop :=
  ∀ r < A.length, violated d p e u (A.getD r []) (b.getD r 0) = false

private theorem step_found {d p e : ℕ} {B : ℤ} {A : List (List ℤ)} {b : List ℤ}
    {s : Bool × List ℤ × List (List ℤ)} (hs : s.1 = true → Satisfies d p e A b s.2.1) :
    (step d p e B A b s).1 = true → Satisfies d p e A b (step d p e B A b s).2.1 := by
  unfold step
  split_ifs with h1 h2 h3
  · exact hs
  · intro h; simp at h
  · exact hs
  · intro _; exact findCut_fst_eq_false (by simpa using h2)

private theorem iterate_found {d p e k : ℕ} {B : ℤ} {A : List (List ℤ)} {b : List ℤ}
    {s : Bool × List ℤ × List (List ℤ)} (hs : s.1 = true → Satisfies d p e A b s.2.1) :
    ((step d p e B A b)^[k] s).1 = true →
      Satisfies d p e A b ((step d p e B A b)^[k] s).2.1 := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (step_found hs)

/-- **Soundness of the method.** If the ellipsoid method accepts a system with size parameter
$\beta$, then some stored centre satisfies the relaxed system at the precision and the relaxation
exponent of $(d, m, \beta)$. -/
theorem ellipsoidDecide_sound {A : List (List ℤ)} {b : List ℤ} {d m β : ℕ}
    (h : ellipsoidDecide A b d m β = true) :
    ∃ u, Satisfies d (precision d m β) (slackExp d m β) A b u :=
  ⟨_, iterate_found (by simp [initState]) h⟩

/-- **The relaxation is coarser than the precision.** The exponent of the relaxation is at most the
precision. -/
theorem slackExp_le_precision (d m β : ℕ) : slackExp d m β ≤ precision d m β := by
  unfold precision radiusExp; omega

/-- **The relaxed system in real numbers.** If a stored centre $u$ satisfies the relaxed system at
precision $p$ and relaxation exponent $e \le p$, then the real centre $a = 2^{-p} u$ satisfies
$\sum_{j<d} A_{rj} a_j \le b_r + 2^{-e}$ for every row $r$. -/
theorem Satisfies.real {d p e : ℕ} {A : List (List ℤ)} {b u : List ℤ}
    (h : Satisfies d p e A b u) (hep : e ≤ p) :
    ∀ r < A.length, ∑ j : Fin d, (((A.getD r []).getD j 0 : ℤ) : ℝ) * toVec d p u j ≤
      ((b.getD r 0 : ℤ) : ℝ) + ((2 : ℝ) ^ e)⁻¹ := by
  intro r hr
  have hv := h r hr
  simp only [violated, decide_eq_false_iff_not, not_lt] at hv
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have hv' : ((dotD d (A.getD r []) u : ℤ) : ℝ) ≤
      ((b.getD r 0 : ℤ) : ℝ) * 2 ^ p + 2 ^ (p - e) := by
    have := (Int.cast_le (R := ℝ)).mpr hv
    simpa [pow2] using this
  rw [dotD_eq] at hv'
  push_cast at hv'
  have hsum : ∑ j : Fin d, (((A.getD r []).getD j 0 : ℤ) : ℝ) * toVec d p u j =
      (∑ j : Fin d, (((A.getD r []).getD j 0 : ℤ) : ℝ) * ((u.getD j 0 : ℤ) : ℝ)) / 2 ^ p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [toVec]; ring
  rw [hsum, div_le_iff₀ hP]
  have he : (2 : ℝ) ^ (p - e) = ((2 : ℝ) ^ e)⁻¹ * 2 ^ p := by
    rw [pow_sub₀ (2 : ℝ) two_ne_zero hep]; ring
  rw [he] at hv'
  linarith

/-! ### Auxiliary facts for completeness -/

private theorem getD_getD_abs_le {d : ℕ} {B : ℤ} {s : Bool × List ℤ × List (List ℤ)}
    (hs : StateInBox d B s) (hB : 0 ≤ B) (i j : ℕ) : |(s.2.2.getD i []).getD j 0| ≤ B := by
  obtain ⟨_, hlen, hrow, _, hent⟩ := hs
  by_cases hi : i < s.2.2.length
  · have hmem : s.2.2.getD i [] ∈ s.2.2 := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    by_cases hj : j < (s.2.2.getD i []).length
    · rw [List.getD_eq_getElem _ _ hj]
      exact hent _ hmem _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]; simpa using hB
  · have : s.2.2.getD i [] = [] := List.getD_eq_default _ _ (by omega)
    rw [this]; simpa using hB

private theorem getD_abs_le {d : ℕ} {B : ℤ} {s : Bool × List ℤ × List (List ℤ)}
    (hs : StateInBox d B s) (hB : 0 ≤ B) (i : ℕ) : |s.2.1.getD i 0| ≤ B := by
  obtain ⟨_, _, _, hent, _⟩ := hs
  by_cases hi : i < s.2.1.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hent _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; simpa using hB

private theorem cast_pow2_add (τ p : ℕ) : ((pow2 (τ + p) : ℤ) : ℝ) = 2 ^ τ * 2 ^ p := by
  rw [cast_pow2, pow_add]

private theorem abs_toMat_le_of_inBox {d p τ : ℕ} {s : Bool × List ℤ × List (List ℤ)}
    (hs : StateInBox d (pow2 (τ + p)) s) (i j : Fin d) : |toMat d p s.2.2 i j| ≤ 2 ^ τ := by
  have hB : (0 : ℤ) ≤ pow2 (τ + p) := by unfold pow2; positivity
  have h := getD_getD_abs_le hs hB i j
  have h' : |(((s.2.2.getD i []).getD j 0 : ℤ) : ℝ)| ≤ 2 ^ τ * 2 ^ p := by
    rw [← cast_pow2_add]; exact_mod_cast h
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  simp only [toMat, abs_div, abs_of_pos hP]
  rw [div_le_iff₀ hP]; exact h'

private theorem stateOK_of_real {d p τ : ℕ} {u : List ℤ} {Q : List (List ℤ)}
    (hu : ∀ i : Fin d, |toVec d p u i| ≤ 2 ^ τ) (hQ : ∀ i j : Fin d, |toMat d p Q i j| ≤ 2 ^ τ) :
    stateOK d (pow2 (τ + p)) u Q = true := by
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have key : ∀ x : ℤ, |(x : ℝ) / 2 ^ p| ≤ 2 ^ τ → inBox (pow2 (τ + p)) x = true := by
    intro x hx
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP, ← cast_pow2_add] at hx
    have hx' : |x| ≤ pow2 (τ + p) := by exact_mod_cast hx
    simp only [inBox, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(le_abs_self x).trans hx', by linarith [neg_abs_le x]⟩
  simp only [stateOK, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨fun i hi => key _ (hu ⟨i, hi⟩), fun i hi j hj => key _ (hQ ⟨i, hi⟩ ⟨j, hj⟩)⟩

private theorem violated_real {d p e : ℕ} {u c : List ℤ} {br : ℤ}
    (h : violated d p e u c br = true) (hep : e ≤ p) :
    (br : ℝ) + ((2 : ℝ) ^ e)⁻¹ < intVec d c ⬝ᵥ toVec d p u := by
  simp only [violated, decide_eq_true_eq] at h
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have h' : (br : ℝ) * 2 ^ p + 2 ^ (p - e) < ((dotD d c u : ℤ) : ℝ) := by
    have := (Int.cast_lt (R := ℝ)).mpr h
    simpa [pow2] using this
  rw [dotD_eq] at h'
  push_cast at h'
  have hsum : intVec d c ⬝ᵥ toVec d p u =
      (∑ j : Fin d, ((c.getD j 0 : ℤ) : ℝ) * ((u.getD j 0 : ℤ) : ℝ)) / 2 ^ p := by
    simp only [dotProduct, Finset.sum_div, intVec, toVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum, lt_div_iff₀ hP]
  have he : (2 : ℝ) ^ (p - e) = ((2 : ℝ) ^ e)⁻¹ * 2 ^ p := by
    rw [pow_sub₀ (2 : ℝ) two_ne_zero hep]; ring
  rw [he] at h'
  linarith

private theorem sqrt_dotProduct_intVec_le {d β : ℕ} {c : List ℤ}
    (hc : ∀ j < d, |c.getD j 0| < 2 ^ β) :
    √(intVec d c ⬝ᵥ intVec d c) ≤ d * (2 : ℝ) ^ β := by
  have hsq : intVec d c ⬝ᵥ intVec d c ≤ (d * (2 : ℝ) ^ β) ^ 2 := by
    have h1 : ∀ j : Fin d, intVec d c j * intVec d c j ≤ ((2 : ℝ) ^ β) ^ 2 := by
      intro j
      have hj : |(c.getD j 0 : ℝ)| ≤ (2 : ℝ) ^ β := by
        have := hc j j.isLt
        have : |c.getD j 0| ≤ (2 : ℤ) ^ β := this.le
        exact_mod_cast this
      simp only [intVec]
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hj 2
    calc intVec d c ⬝ᵥ intVec d c = ∑ j, intVec d c j * intVec d c j := rfl
      _ ≤ ∑ _j : Fin d, ((2 : ℝ) ^ β) ^ 2 := Finset.sum_le_sum fun j _ => h1 j
      _ = d * ((2 : ℝ) ^ β) ^ 2 := by simp
      _ ≤ (d * (2 : ℝ) ^ β) ^ 2 := by
        rw [mul_pow]
        have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos d with h | h
          · simp [h]
          · have : (1 : ℝ) ≤ d := by exact_mod_cast h
            nlinarith
        exact mul_le_mul_of_nonneg_right this (by positivity)
  calc √(intVec d c ⬝ᵥ intVec d c) ≤ √((d * (2 : ℝ) ^ β) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = d * (2 : ℝ) ^ β := Real.sqrt_sq (by positivity)

private theorem lossR_nonneg {d m β : ℕ} : 0 ≤ lossR d m β := by
  have := (radR_pos (d := d) (m := m) (β := β))
  have := (epsR_pos (d := d) (m := m) (β := β))
  have := (one_le_boxR (d := d) (m := m) (β := β))
  unfold lossR cenErr matErr dirErr
  positivity

private theorem cenErr_nonneg {d m β : ℕ} : 0 ≤ cenErr d m β := by
  have := (radR_pos (d := d) (m := m) (β := β))
  have := (epsR_pos (d := d) (m := m) (β := β))
  have := (one_le_boxR (d := d) (m := m) (β := β))
  unfold cenErr dirErr; positivity

private theorem matErr_nonneg {d m β : ℕ} : 0 ≤ matErr d m β := by
  have := (radR_pos (d := d) (m := m) (β := β))
  have := (epsR_pos (d := d) (m := m) (β := β))
  have := (one_le_boxR (d := d) (m := m) (β := β))
  unfold matErr dirErr; positivity

private theorem toVec_initState {d k p : ℕ} : toVec d p (initState d k).2.1 = 0 := by
  ext i; simp [toVec, initState, List.getD_eq_getElem?_getD]

private theorem toMat_initState {d k p : ℕ} (hkp : p ≤ k) :
    toMat d p (initState d k).2.2 = ((2 : ℝ) ^ (k - p)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  simp only [toMat, initState, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [decide_true, ↓reduceIte, cast_pow2, mul_one]
    rw [pow_sub₀ (2 : ℝ) two_ne_zero hkp, div_eq_mul_inv]
  · have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    simp [this, hij]

/-! ### Completeness -/

private theorem dsq_div_le {d : ℕ} (hd : 2 ≤ d) : (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) ≤ 4 / 3 := by
  have hx : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

private theorem sqrt_le_add_one {x : ℝ} (hx : 0 ≤ x) : √x ≤ x + 1 := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

-- The invariant of a run at step `k` that has not accepted yet: the ball of radius `r - k λ` around
-- `z` lies in the current ellipsoid (in support-function form), the matrix is symmetric, and the
-- trace, the centre and the determinant obey the bounds of step `k`.
private def RunInv (d m β : ℕ) (z : Fin d → ℝ) (k : ℕ) (s : Bool × List ℤ × List (List ℤ)) :
    Prop :=
  s.1 = false ∧ (toMat d (precision d m β) s.2.2).IsHermitian ∧
    BallIn z (radR d m β - k * lossR d m β) (toVec d (precision d m β) s.2.1)
      (toMat d (precision d m β) s.2.2) ∧
    (toMat d (precision d m β) s.2.2).trace + 1 ≤ 2 ^ k * (traceR d m β + 1) ∧
    (∀ i, |toVec d (precision d m β) s.2.1 i| ≤
      k * ((2 : ℝ) ^ iterCount d m β * (traceR d m β + 1) + 1)) ∧
    (toMat d (precision d m β) s.2.2).det ≤
      Real.exp (-(k : ℝ) / (2 * ((d : ℝ) + 1))) * ((2 : ℝ) ^ (2 * boundExp d m β)) ^ d

private theorem runInv_zero {d m β : ℕ} (z : Fin d → ℝ)
    (hzb : √(z ⬝ᵥ z) + 1 ≤ 2 ^ boundExp d m β) :
    RunInv d m β z 0 (initState d (2 * boundExp d m β + precision d m β)) := by
  have hM : toMat d (precision d m β) (initState d (2 * boundExp d m β + precision d m β)).2.2 =
      ((2 : ℝ) ^ boundExp d m β) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [toMat_initState (by omega), Nat.add_sub_cancel, ← pow_mul, mul_comm]
  have htr0 : (((2 : ℝ) ^ boundExp d m β) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).trace =
      traceR d m β := by
    rw [trace_smul, trace_one, Fintype.card_fin, traceR, smul_eq_mul, ← pow_mul]; ring
  have hdet0 : (((2 : ℝ) ^ boundExp d m β) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).det =
      ((2 : ℝ) ^ (2 * boundExp d m β)) ^ d := by
    rw [det_smul, det_one, Fintype.card_fin, mul_one, ← pow_mul]; ring
  rw [RunInv, hM, toVec_initState]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsHermitian; rw [conjTranspose_smul, conjTranspose_one, star_trivial]
  · simp only [CharP.cast_eq_zero, zero_mul, sub_zero]
    apply ballIn_init radR_pos.le
    rw [sub_zero]
    linarith [radR_le_one (d := d) (m := m) (β := β)]
  · rw [htr0]; simp
  · intro i; simp
  · rw [hdet0]; simp

private theorem runInv_succ {A : List (List ℤ)} {b : List ℤ} {d m β : ℕ} (hd : 2 ≤ d)
    (hm : A.length = m) (hA : ∀ r < m, ∀ j < d, |(A.getD r []).getD j 0| < 2 ^ β)
    (z : Fin d → ℝ)
    (hz : ∀ r < m, ∑ j : Fin d, (((A.getD r []).getD j 0 : ℤ) : ℝ) * z j ≤ ((b.getD r 0 : ℤ) : ℝ))
    {k : ℕ} (hk : k < iterCount d m β) {s : Bool × List ℤ × List (List ℤ)}
    (hs : RunInv d m β z k s) (hbox : StateInBox d (pow2 (boxExp d m β + precision d m β)) s)
    (hs' : (step d (precision d m β) (slackExp d m β) (pow2 (boxExp d m β + precision d m β))
      A b s).1 = false) :
    RunInv d m β z (k + 1)
      (step d (precision d m β) (slackExp d m β) (pow2 (boxExp d m β + precision d m β))
        A b s) := by
  obtain ⟨hf, hherm, hball, htr, hcen, hdet⟩ := hs
  set p := precision d m β with hp
  set e := slackExp d m β with he
  set B := pow2 (boxExp d m β + p) with hB
  set N := iterCount d m β with hN
  set C : ℝ := (2 : ℝ) ^ N * (traceR d m β + 1) + 1 with hC
  have hep : e ≤ p := slackExp_le_precision d m β
  -- the run cuts at this step
  have hfc : (findCut d p e A b s.2.1).1 = true := by
    by_contra h
    simp only [step, hf, Bool.false_eq_true, ↓reduceIte, h] at hs'
    exact absurd hs' (by simp)
  obtain ⟨r, hr, hviol, hc⟩ := findCut_fst_eq_true hfc
  rw [hm] at hr
  set c := A.getD r [] with hcdef
  set a := toVec d p s.2.1 with hadef
  set Am := toMat d p s.2.2 with hAmdef
  set cv := intVec d c with hcvdef
  set ρk := radR d m β - k * lossR d m β with hρk
  have hloss := lossR_nonneg (d := d) (m := m) (β := β)
  have hNloss := iterCount_mul_lossR_le (m := m) (β := β) hd
  have hkloss : (k : ℝ) * lossR d m β ≤ N * lossR d m β :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hloss
  have hk1loss : ((k + 1 : ℕ) : ℝ) * lossR d m β ≤ N * lossR d m β :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hloss
  have hrad := radR_pos (d := d) (m := m) (β := β)
  have hρk_ge : radR d m β / 2 ≤ ρk := by rw [hρk]; linarith
  have hρk_le : ρk ≤ radR d m β := by
    rw [hρk]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hloss]
  have hρk_pos : 0 < ρk := by linarith
  have hAmPD : Am.PosDef := BallIn.posDef hball hρk_pos hherm
  have hquad : ∀ v, (radR d m β / 2) ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Am *ᵥ v) := by
    intro v
    have h1 := BallIn.sq_mul_le hball hρk_pos v
    have h2 : (radR d m β / 2) ^ 2 ≤ ρk ^ 2 := pow_le_pow_left₀ (by positivity) hρk_ge 2
    have h3 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    exact (mul_le_mul_of_nonneg_right h2 h3).trans h1
  have hAmbox : ∀ i j, |Am i j| ≤ boxR d m β := abs_toMat_le_of_inBox hbox
  -- the violated row separates the ball from the centre
  have hviol' : ((b.getD r 0 : ℤ) : ℝ) + ((2 : ℝ) ^ e)⁻¹ < cv ⬝ᵥ a := violated_real hviol hep
  have hzr : cv ⬝ᵥ z ≤ ((b.getD r 0 : ℤ) : ℝ) := hz r hr
  have hcv : cv ≠ 0 := by
    intro h0
    rw [h0, zero_dotProduct] at hviol' hzr
    have : (0 : ℝ) < ((2 : ℝ) ^ e)⁻¹ := by positivity
    linarith
  have hcnorm : √(cv ⬝ᵥ cv) ≤ d * (2 : ℝ) ^ β := sqrt_dotProduct_intVec_le (hA r hr)
  have hcut : cv ⬝ᵥ z + ρk * √(cv ⬝ᵥ cv) ≤ cv ⬝ᵥ a := by
    have h1 : ρk * √(cv ⬝ᵥ cv) ≤ radR d m β * (d * (2 : ℝ) ^ β) :=
      mul_le_mul hρk_le hcnorm (Real.sqrt_nonneg _) hrad.le
    have h2 := radR_mul_le (d := d) (m := m) (β := β)
    linarith
  -- exact step
  have hnext := BallIn.next hd hAmPD hball hρk_pos.le hcv hcut
  have hAsPD := nextMatrix_posDef hd hAmPD hcv
  -- rounded step
  obtain ⟨hcen_err, hmat_err⟩ := cutStep_close hd s.2.1 c s.2.2 hAmPD one_le_boxR hAmbox
    (by positivity) hquad hcv (two_epsR_le hd) (dirErr_le_one hd)
  set cand := cutStep d p s.2.1 s.2.2 c with hcand
  set ah := toVec d p cand.1 with hahdef
  set Ah := toMat d p cand.2 with hAhdef
  have hcen_err' : ∀ i, |ah i - nextCenter a Am cv i| ≤ cenErr d m β := hcen_err
  have hmat_err' : ∀ i j, |Ah i j - nextMatrix Am cv i j| ≤ matErr d m β := hmat_err
  have hcenE := cenErr_nonneg (d := d) (m := m) (β := β)
  have hmatE := matErr_nonneg (d := d) (m := m) (β := β)
  have hpert := BallIn.perturb hnext hρk_pos hcenE hmatE hcen_err' hmat_err'
  have hrad_succ : radR d m β - ((k + 1 : ℕ) : ℝ) * lossR d m β ≤
      ρk - d * cenErr d m β - d * matErr d m β / ρk := by
    have h1 : d * matErr d m β / ρk ≤ d * matErr d m β / (radR d m β / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hρk_ge
    have hl : lossR d m β = d * cenErr d m β + d * matErr d m β / (radR d m β / 2) := rfl
    push_cast
    linarith
  have hball' : BallIn z (radR d m β - ((k + 1 : ℕ) : ℝ) * lossR d m β) ah Ah :=
    BallIn.mono hpert hrad_succ
  have hherm' : Ah.IsHermitian := cutStep_isHermitian s.2.1 c hherm
  have hrad'_pos : 0 < radR d m β - ((k + 1 : ℕ) : ℝ) * lossR d m β := by linarith
  have hAtPD : Ah.PosDef := BallIn.posDef hball' hrad'_pos hherm'
  -- trace
  have htrAm : 0 ≤ Am.trace := hAmPD.posSemidef.trace_nonneg
  have htrAs := trace_nextMatrix_le hd Am cv
  have hdfac : (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) ≤ 4 / 3 := dsq_div_le hd
  have htrAt : Ah.trace ≤ (nextMatrix Am cv).trace + d * matErr d m β := by
    simp only [trace, diag]
    rw [show (d : ℝ) * matErr d m β = ∑ _i : Fin d, matErr d m β by simp]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by linarith [(abs_le.mp (hmat_err' i i)).2]
  have hdm := d_mul_matErr_le_one (m := m) (β := β) hd
  have htr' : Ah.trace + 1 ≤ 2 ^ (k + 1) * (traceR d m β + 1) := by
    have : (nextMatrix Am cv).trace ≤ 4 / 3 * Am.trace :=
      htrAs.trans (mul_le_mul_of_nonneg_right hdfac htrAm)
    rw [pow_succ]; linarith
  have hpowN : (2 : ℝ) ^ (k + 1) ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hk
  have hT0 : 0 ≤ traceR d m β := by unfold traceR; positivity
  -- centre
  have hcen' : ∀ i, |ah i| ≤ ((k + 1 : ℕ) : ℝ) * C := by
    intro i
    have h1 := hcen_err' i
    have h2 := hcen i
    have hb := abs_cutDirection_le hAmPD hcv i
    have hAii : Am i i ≤ Am.trace := (le_abs_self _).trans (abs_le_trace_of_posSemidef
      hAmPD.posSemidef i i)
    have hsq : √(Am i i) ≤ Am i i + 1 := sqrt_le_add_one (hAmPD.diag_pos (i := i)).le
    have hpowk : (2 : ℝ) ^ k ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hk.le
    have hbi : |cutDirection Am cv i| ≤ (2 : ℝ) ^ N * (traceR d m β + 1) := by
      have : Am.trace + 1 ≤ 2 ^ N * (traceR d m β + 1) :=
        htr.trans (mul_le_mul_of_nonneg_right hpowk (by linarith))
      linarith
    have hnc : |nextCenter a Am cv i| ≤ |a i| + |cutDirection Am cv i| := by
      simp only [nextCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hd1 : 0 < ((d : ℝ) + 1)⁻¹ := by positivity
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hd1' : ((d : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      calc |a i - ((d : ℝ) + 1)⁻¹ * cutDirection Am cv i|
          ≤ |a i| + |((d : ℝ) + 1)⁻¹ * cutDirection Am cv i| := abs_sub _ _
        _ ≤ |a i| + |cutDirection Am cv i| := by
          rw [abs_mul, abs_of_pos hd1]
          gcongr
          calc ((d : ℝ) + 1)⁻¹ * |cutDirection Am cv i| ≤ 1 * |cutDirection Am cv i| :=
                mul_le_mul_of_nonneg_right hd1' (abs_nonneg _)
            _ = _ := one_mul _
    have hce := cenErr_le_one (m := m) (β := β) hd
    have : |ah i| ≤ |nextCenter a Am cv i| + cenErr d m β := by
      calc |ah i| = |(ah i - nextCenter a Am cv i) + nextCenter a Am cv i| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    push_cast
    rw [hC]
    linarith
  -- determinant
  have hdet' : Ah.det ≤ Real.exp (-((k + 1 : ℕ) : ℝ) / (2 * ((d : ℝ) + 1))) *
      ((2 : ℝ) ^ (2 * boundExp d m β)) ^ d := by
    have hYρ : ∀ v, (radR d m β / 2) ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nextMatrix Am cv *ᵥ v) := by
      intro v
      have h1 := BallIn.sq_mul_le hnext hρk_pos v
      have h2 : (radR d m β / 2) ^ 2 ≤ ρk ^ 2 := pow_le_pow_left₀ (by positivity) hρk_ge 2
      have h3 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      exact (mul_le_mul_of_nonneg_right h2 h3).trans h1
    have h1 := det_le_of_entry_close hAtPD hAsPD (by positivity) hmatE hYρ hmat_err'
    have h2 := det_nextMatrix_le hd hAmPD hcv
    have h3 := detFactor_le (m := m) (β := β) hd
    have hAsdet := hAsPD.det_pos
    have hAmdet := hAmPD.det_pos
    have hexp : Real.exp (1 / (2 * ((d : ℝ) + 1))) * Real.exp (-1 / ((d : ℝ) + 1)) *
        Real.exp (-(k : ℝ) / (2 * ((d : ℝ) + 1))) =
          Real.exp (-((k + 1 : ℕ) : ℝ) / (2 * ((d : ℝ) + 1))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    calc Ah.det ≤ (1 + d * matErr d m β / (radR d m β / 2) ^ 2) ^ d * (nextMatrix Am cv).det := h1
      _ ≤ Real.exp (1 / (2 * ((d : ℝ) + 1))) * (Real.exp (-1 / ((d : ℝ) + 1)) * Am.det) :=
          mul_le_mul h3 h2 hAsdet.le (Real.exp_pos _).le
      _ ≤ Real.exp (1 / (2 * ((d : ℝ) + 1))) * (Real.exp (-1 / ((d : ℝ) + 1)) *
            (Real.exp (-(k : ℝ) / (2 * ((d : ℝ) + 1))) *
              ((2 : ℝ) ^ (2 * boundExp d m β)) ^ d)) := by gcongr
      _ = _ := by rw [← hexp]; ring
  -- the guard passes
  have hguard : stateOK d B cand.1 cand.2 = true := by
    apply stateOK_of_real
    · intro i
      calc |ah i| ≤ ((k + 1 : ℕ) : ℝ) * C := hcen' i
        _ ≤ N * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
        _ ≤ boxR d m β := center_le_boxR hd
    · intro i j
      calc |Ah i j| ≤ Ah.trace := abs_le_trace_of_posSemidef hAtPD.posSemidef i j
        _ ≤ 2 ^ (k + 1) * (traceR d m β + 1) := by linarith
        _ ≤ 2 ^ N * (traceR d m β + 1) := mul_le_mul_of_nonneg_right hpowN (by linarith)
        _ ≤ boxR d m β := trace_le_boxR
  have hstep : step d p e B A b s = (false, cand.1, cand.2) := by
    simp only [step, hf, Bool.false_eq_true, ↓reduceIte, hfc, hc]
    rw [← hcand]
    simp only [hguard, ↓reduceIte]
  rw [hstep]
  exact ⟨rfl, hherm', hball', htr', fun i => hcen' i, hdet'⟩

/-- **Completeness of the method.** Let $d \ge 2$, and let a system have $m$ rows
$A_0, \dots, A_{m-1}$ whose first $d$ entries have absolute value below $2^{\beta}$ and a right-hand
side $b$. Suppose that some $z \in \mathbb{R}^d$ satisfies $\sum_{j<d} A_{rj} z_j \le b_r$ for every
$r < m$ and $|z| + 1 \le 2^{\sigma}$, where $|z|$ is the Euclidean norm and $\sigma$ the exponent of
the initial radius at $(d, m, \beta)$. Then the ellipsoid method accepts the system. -/
theorem ellipsoidDecide_complete {A : List (List ℤ)} {b : List ℤ} {d m β : ℕ} (hd : 2 ≤ d)
    (hm : A.length = m) (hA : ∀ r < m, ∀ j < d, |(A.getD r []).getD j 0| < 2 ^ β)
    (z : Fin d → ℝ)
    (hz : ∀ r < m, ∑ j : Fin d, (((A.getD r []).getD j 0 : ℤ) : ℝ) * z j ≤ ((b.getD r 0 : ℤ) : ℝ))
    (hzb : √(z ⬝ᵥ z) + 1 ≤ 2 ^ boundExp d m β) :
    ellipsoidDecide A b d m β = true := by
  set stp := step d (precision d m β) (slackExp d m β) (pow2 (boxExp d m β + precision d m β)) A b
  set s0 := initState d (2 * boundExp d m β + precision d m β)
  have hinv : ∀ k ≤ iterCount d m β, (stp^[k] s0).1 = false → RunInv d m β z k (stp^[k] s0) := by
    intro k
    induction k with
    | zero => intro _ _; exact runInv_zero z hzb
    | succ k ih =>
      intro hk hf
      rw [Function.iterate_succ_apply'] at hf ⊢
      have hf0 : (stp^[k] s0).1 = false := by
        by_contra h
        have h' : (stp^[k] s0).1 = true := by simpa using h
        have : stp (stp^[k] s0) = stp^[k] s0 := by simp [stp, step, h']
        rw [this, h'] at hf
        exact absurd hf (by simp)
      exact runInv_succ hd hm hA z hz (by omega) (ih (by omega) hf0)
        (ellipsoidDecide_state_bound A b d m β k) hf
  by_contra hacc
  have hf : (stp^[iterCount d m β] s0).1 = false := by simpa [ellipsoidDecide] using hacc
  obtain ⟨_, hherm, hball, _, _, hdet⟩ := hinv _ le_rfl hf
  have hloss := lossR_nonneg (d := d) (m := m) (β := β)
  have hNloss := iterCount_mul_lossR_le (m := m) (β := β) hd
  have hrad := radR_pos (d := d) (m := m) (β := β)
  have hball2 := BallIn.mono hball
    (show radR d m β / 2 ≤ radR d m β - iterCount d m β * lossR d m β by linarith)
  have hPD := BallIn.posDef hball2 (by positivity) hherm
  have hlow := BallIn.pow_le_det hPD hball2 (by positivity)
  have := final_lt (m := m) (β := β) hd
  linarith

end Cslib.Algorithms.Lean.LinearProgramming.Khachiyan
