/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.CauchyGreenParam

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The `∂̄`-Poincaré lemma on polydiscs

Work in `ℂⁿ = Fin n → ℂ` with its sup norm, so that `Metric.ball 0 S` is the open polydisc of
polyradius `(S, …, S)`, and write `∂̄ⱼ f = Complex.barDerivAlong f (Pi.single j 1)` for the
Wirtinger derivative `∂f/∂z̄ⱼ`.

**The `∂̄`-Poincaré lemma** (`Complex.exists_contDiffOn_barDerivAlong_single_eq`; the
Dolbeault–Grothendieck lemma for `(0, 1)`-forms): let `R < S` and let `f₀, …, fₙ₋₁` be smooth
functions on the polydisc `ball 0 S` satisfying the compatibility conditions `∂̄ᵢ fⱼ = ∂̄ⱼ fᵢ`
there (that is, the `(0, 1)`-form `∑ fⱼ dz̄ⱼ` is `∂̄`-closed). Then there is a function `u`, smooth
on the smaller polydisc `ball 0 R`, with `∂̄ⱼ u = fⱼ` on `ball 0 R` for every `j`.

The proof is the classical one: by induction on the number of possibly nonzero `fⱼ`. If
`fⱼ = 0` for `j > k`, then `fₖ` is holomorphic in `zⱼ` for `j > k`; the Cauchy–Green transform
in the variable `zₖ` of `fₖ` cut off in `zₖ` (`Complex.contDiffOn_cauchyGreenTransform_param`)
gives a smooth `G` with `∂̄ₖ G = fₖ` and `∂̄ⱼ G = 0` for `j > k` on a smaller polydisc, and
`fⱼ - ∂̄ⱼ G` vanishes for `j ≥ k` and is again compatible (`Complex.barDerivAlong_comm`).

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005), Proposition
  1.3.8 (for `(0, 1)`-forms).
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland
  (1990), Theorem 2.3.3.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Set Filter Topology Metric MathlibExt.Analysis.Complex.HartogsWanted
open scoped ContDiff

noncomputable section

namespace Complex

namespace DbarPoincare

variable {n : ℕ}

/-- `(z, w) ↦ Function.update z k w` as a complex-linear map. -/
private def updateCLM (k : Fin n) : ((Fin n → ℂ) × ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    if i = k then ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ
    else (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)

private theorem updateCLM_apply (k : Fin n) (q : (Fin n → ℂ) × ℂ) :
    updateCLM k q = Function.update q.1 k q.2 := by
  ext i
  by_cases h : i = k
  · subst h
    simp [updateCLM]
  · simp [updateCLM, h]

/-- `z ↦ (z, z k)` as a complex-linear map. -/
private def pairWithCoordCLM (k : Fin n) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) × ℂ :=
  (ContinuousLinearMap.id ℂ _).prod (ContinuousLinearMap.proj k)

private theorem pairWithCoordCLM_apply (k : Fin n) (z : Fin n → ℂ) :
    pairWithCoordCLM k z = (z, z k) :=
  rfl

private theorem norm_update_lt {S : ℝ} (hS : 0 < S) {z : Fin n → ℂ} (hz : ‖z‖ < S) (k : Fin n)
    {w : ℂ} (hw : ‖w‖ < S) : ‖Function.update z k w‖ < S := by
  rw [pi_norm_lt_iff hS]
  intro i
  by_cases h : i = k
  · subst h
    simpa using hw
  · simpa [h] using (norm_le_pi_norm z i).trans_lt hz

private theorem differentiableAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℂ} {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) {x : E}
    (hx : x ∈ s) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)

/-- A function vanishing on an open set has vanishing Wirtinger derivatives there. -/
private theorem barDerivAlong_eq_zero_of_eqOn_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {s : Set E} (hs : IsOpen s) (hf : ∀ x ∈ s, f x = 0) {x : E}
    (hx : x ∈ s) (v : E) : barDerivAlong f v x = 0 := by
  have h : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) := eventually_of_mem (hs.mem_nhds hx) hf
  rw [h.barDerivAlong_eq, barDerivAlong_const]

/-- **One step of the induction.** Let `0 ≤ R < S` and `h` smooth on the polydisc `ball 0 S` with
`∂̄ⱼ h = 0` there for `j > k`. Then some `G`, smooth on `ball 0 S`, has `∂̄ₖ G = h` on `ball 0 R`
and `∂̄ⱼ G = 0` on `ball 0 S` for `j > k`. -/
private theorem exists_step (k : Fin n) {R S : ℝ} (hR : 0 ≤ R) (hRS : R < S)
    {h : (Fin n → ℂ) → ℂ} (hh : ContDiffOn ℝ ∞ h (ball 0 S))
    (hhol : ∀ j, k < j → ∀ z ∈ ball (0 : Fin n → ℂ) S,
      barDerivAlong h (Pi.single j 1) z = 0) :
    ∃ G : (Fin n → ℂ) → ℂ, ContDiffOn ℝ ∞ G (ball 0 S) ∧
      (∀ z ∈ ball (0 : Fin n → ℂ) R, barDerivAlong G (Pi.single k 1) z = h z) ∧
      ∀ j, k < j → ∀ z ∈ ball (0 : Fin n → ℂ) S, barDerivAlong G (Pi.single j 1) z = 0 := by
  have hS : 0 < S := hR.trans_lt hRS
  -- A cutoff in the variable `zₖ`: `1` on `‖w‖ ≤ (2R + S)/3`, `0` on `‖w‖ ≥ (R + 2S)/3`.
  set χ : ContDiffBump (0 : ℂ) := ⟨(2 * R + S) / 3, (R + 2 * S) / 3, by linarith, by linarith⟩
  set c : ℂ → ℂ := fun w => (χ w : ℂ)
  have hc : ContDiff ℝ ∞ c := ofRealCLM.contDiff.comp χ.contDiff
  have hc0 : ∀ w : ℂ, (R + 2 * S) / 3 ≤ ‖w‖ → c w = 0 := fun w hw => by
    simp [c, χ.zero_of_le_dist (by simpa [χ] using hw)]
  have hc1 : ∀ w : ℂ, ‖w‖ ≤ (2 * R + S) / 3 → c w = 1 := fun w hw => by
    simp [c, χ.one_of_mem_closedBall (by simpa [χ] using hw)]
  set g : (Fin n → ℂ) → ℂ → ℂ := fun z w => c w * h (Function.update z k w)
  have hgq : ↿g = fun q => c q.2 * h (updateCLM k q) := by
    funext q
    rw [updateCLM_apply]
    rfl
  set K : Set ℂ := closedBall 0 ((R + 2 * S) / 3)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hgs : ∀ z ∈ ball (0 : Fin n → ℂ) S, ∀ w ∉ K, g z w = 0 := fun z _ w hw => by
    simp only [g, hc0 w (le_of_lt (by simpa [K] using hw)), zero_mul]
  -- `↿g` vanishes near points `(z, w)` with `‖w‖ > (R + 2S)/3`.
  have hgzero : ∀ q : (Fin n → ℂ) × ℂ, (R + 2 * S) / 3 < ‖q.2‖ →
      ↿g =ᶠ[𝓝 q] fun _ => (0 : ℂ) := by
    intro q hq
    have hopen : IsOpen {q : (Fin n → ℂ) × ℂ | (R + 2 * S) / 3 < ‖q.2‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    simp only [hgq, hc0 q'.2 hq'.le, zero_mul]
  have hupd : ∀ q : (Fin n → ℂ) × ℂ, q.1 ∈ ball (0 : Fin n → ℂ) S → ‖q.2‖ < S →
      updateCLM k q ∈ ball (0 : Fin n → ℂ) S := fun q hq1 hq2 => by
    rw [updateCLM_apply, mem_ball_zero_iff]
    exact norm_update_lt hS (mem_ball_zero_iff.mp hq1) k hq2
  have hgat : ∀ q : (Fin n → ℂ) × ℂ, q.1 ∈ ball (0 : Fin n → ℂ) S → ContDiffAt ℝ ∞ ↿g q := by
    intro q hq
    by_cases hq2 : ‖q.2‖ < S
    · rw [hgq]
      exact (hc.contDiffAt.comp q contDiffAt_snd).mul
        ((hh.contDiffAt (isOpen_ball.mem_nhds (hupd q hq hq2))).comp q
          ((updateCLM k).restrictScalars ℝ).contDiff.contDiffAt)
    · exact contDiffAt_const.congr_of_eventuallyEq (hgzero q (by linarith [not_lt.mp hq2]))
  have hg : ContDiffOn ℝ ∞ ↿g (ball (0 : Fin n → ℂ) S ×ˢ univ) := fun q hq =>
    (hgat q hq.1).contDiffWithinAt
  have hg1 : ContDiffOn ℝ 1 ↿g (ball (0 : Fin n → ℂ) S ×ˢ univ) := hg.of_le (by simp)
  -- The Wirtinger derivatives of `↿g` along `(v, 0)`.
  have hgdir : ∀ z ∈ ball (0 : Fin n → ℂ) S, ∀ (v : Fin n → ℂ) (w : ℂ),
      barDerivAlong ↿g (v, 0) (z, w) = c w * barDerivAlong h (Function.update v k 0)
        (Function.update z k w) := by
    intro z hz v w
    by_cases hw : ‖w‖ < S
    · have hdc : DifferentiableAt ℝ (fun q : (Fin n → ℂ) × ℂ => c q.2) (z, w) := by
        have := (hc.comp contDiff_snd).differentiable (by simp) (z, w)
        exact this
      have hdh : DifferentiableAt ℝ h (updateCLM k (z, w)) :=
        differentiableAt_of_contDiffOn hh isOpen_ball (hupd (z, w) hz hw)
      have hdhU : DifferentiableAt ℝ (fun q => h (updateCLM k q)) (z, w) :=
        hdh.comp (z, w) ((updateCLM k).restrictScalars ℝ).differentiableAt
      have h1 : barDerivAlong (fun q : (Fin n → ℂ) × ℂ => c q.2) (v, 0) (z, w) = 0 := by
        have := barDerivAlong_comp_clm (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ) (f := c)
          (x := (z, w)) (hc.differentiable (by simp) w) (v, 0)
        simpa [barDerivAlong_zero_right] using this
      have h2 : barDerivAlong (fun q => h (updateCLM k q)) (v, 0) (z, w) =
          barDerivAlong h (Function.update v k 0) (Function.update z k w) := by
        rw [barDerivAlong_comp_clm (updateCLM k) hdh, updateCLM_apply, updateCLM_apply]
      rw [hgq, barDerivAlong_fun_mul hdc hdhU, h1, h2, updateCLM_apply]
      simp
    · rw [(hgzero (z, w) (by simp only; linarith [not_lt.mp hw])).barDerivAlong_eq,
        barDerivAlong_const, hc0 w (by linarith [not_lt.mp hw]), zero_mul]
  -- The transform and the solution `G z = T (g z) (z k)`.
  set F : (Fin n → ℂ) × ℂ → ℂ := fun q => cauchyGreenTransform (g q.1) q.2
  have hF : ContDiffOn ℝ ∞ F (ball (0 : Fin n → ℂ) S ×ˢ univ) :=
    contDiffOn_cauchyGreenTransform_param (n := ⊤) isOpen_ball hK hgs hg
  have hFd : ∀ z ∈ ball (0 : Fin n → ℂ) S, ∀ w, DifferentiableAt ℝ F (z, w) := fun z hz w =>
    differentiableAt_of_contDiffOn hF (isOpen_ball.prod isOpen_univ) ⟨hz, mem_univ w⟩
  set G : (Fin n → ℂ) → ℂ := fun z => F (pairWithCoordCLM k z)
  have hGd : ∀ (v : Fin n → ℂ), ∀ z ∈ ball (0 : Fin n → ℂ) S,
      barDerivAlong G v z = barDerivAlong F (v, v k) (z, z k) := fun v z hz =>
    barDerivAlong_comp_clm (pairWithCoordCLM k) (hFd z hz (z k)) v
  have hT0 : ∀ z : Fin n → ℂ, ∀ v : Fin n → ℂ, Function.update v k 0 = 0 ∨
      (∀ y ∈ ball (0 : Fin n → ℂ) S, barDerivAlong h (Function.update v k 0) y = 0) →
      z ∈ ball (0 : Fin n → ℂ) S → barDerivAlong F (v, 0) (z, z k) = 0 := by
    intro z v hv hz
    rw [barDerivAlong_cauchyGreenTransform_param isOpen_ball hK hgs hg1 hz]
    have : (fun w => barDerivAlong ↿g (v, 0) (z, w)) = fun _ => 0 := by
      funext w
      rw [hgdir z hz v w]
      rcases hv with hv | hv
      · rw [hv, barDerivAlong_zero_right, mul_zero]
      · by_cases hw : ‖w‖ < S
        · have hy : Function.update z k w ∈ ball (0 : Fin n → ℂ) S := by
            rw [mem_ball_zero_iff]
            exact norm_update_lt hS (mem_ball_zero_iff.mp hz) k hw
          rw [hv _ hy, mul_zero]
        · rw [hc0 w (by linarith [not_lt.mp hw]), zero_mul]
    rw [this]
    simp [cauchyGreenTransform_apply]
  have hGs : ContDiffOn ℝ ∞ G (ball 0 S) := by
    have := hF.comp ((pairWithCoordCLM k).restrictScalars ℝ).contDiff.contDiffOn
      fun z hz => ⟨hz, mem_univ (z k)⟩
    exact this
  refine ⟨G, hGs, ?_, ?_⟩
  · intro z hz
    have hzS : z ∈ ball (0 : Fin n → ℂ) S := ball_subset_ball hRS.le hz
    rw [hGd _ z hzS, Pi.single_eq_same, show ((Pi.single k (1 : ℂ) : Fin n → ℂ), (1 : ℂ)) =
      (Pi.single k 1, 0) + (0, 1) by simp, barDerivAlong_add_right,
      hT0 z _ (Or.inl (by ext i; by_cases hi : i = k <;> simp [hi])) hzS,
      zero_add, barDerivAlong_zero_one (hFd z hzS (z k))]
    change barDeriv (cauchyGreenTransform (g z)) (z k) = h z
    rw [barDeriv_cauchyGreenTransform_param hK hgs hg1 hzS]
    have hzk : ‖z k‖ ≤ (2 * R + S) / 3 :=
      ((norm_le_pi_norm z k).trans (mem_ball_zero_iff.mp hz).le).trans (by linarith)
    simp [g, hc1 _ hzk]
  · intro j hj z hz
    have hjk : j ≠ k := (ne_of_lt hj).symm
    rw [hGd _ z hz, Pi.single_eq_of_ne hjk.symm]
    refine hT0 z _ (Or.inr fun y hy => ?_) hz
    have hupd0 : Function.update (Pi.single j (1 : ℂ)) k 0 = (Pi.single j 1 : Fin n → ℂ) := by
      ext i
      by_cases hi : i = k
      · subst hi
        simp [Pi.single_eq_of_ne hjk.symm]
      · simp [hi]
    rw [hupd0]
    exact hhol j hj y hy

/-- The induction: the `∂̄`-Poincaré lemma for data with `fⱼ = 0` for `j ≥ m`. -/
private theorem main_aux (m : ℕ) : ∀ {R S : ℝ}, 0 ≤ R → R < S →
    ∀ {f : Fin n → (Fin n → ℂ) → ℂ}, (∀ j, ContDiffOn ℝ ∞ (f j) (ball 0 S)) →
    (∀ i j, ∀ z ∈ ball (0 : Fin n → ℂ) S,
      barDerivAlong (f j) (Pi.single i 1) z = barDerivAlong (f i) (Pi.single j 1) z) →
    (∀ j : Fin n, m ≤ j.val → ∀ z ∈ ball (0 : Fin n → ℂ) S, f j z = 0) →
    ∃ u : (Fin n → ℂ) → ℂ, ContDiffOn ℝ ∞ u (ball 0 R) ∧
      ∀ j, ∀ z ∈ ball (0 : Fin n → ℂ) R, barDerivAlong u (Pi.single j 1) z = f j z := by
  induction m with
  | zero =>
    intro R S _ hRS f _ _ hvan
    refine ⟨fun _ => 0, contDiffOn_const, fun j z hz => ?_⟩
    rw [barDerivAlong_const, hvan j (Nat.zero_le _) z (ball_subset_ball hRS.le hz)]
  | succ m ih =>
    intro R S hR hRS f hf hcomp hvan
    by_cases hm : m < n
    swap
    · exact ih hR hRS hf hcomp fun j hj => absurd j.isLt (by omega)
    set k : Fin n := ⟨m, hm⟩
    set R' := (R + S) / 2
    have hRR' : R < R' := by simp only [R']; linarith
    have hR'S : R' < S := by simp only [R']; linarith
    have hR' : 0 ≤ R' := hR.trans hRR'.le
    have hbR' : ball (0 : Fin n → ℂ) R' ⊆ ball 0 S := ball_subset_ball hR'S.le
    -- `fₖ` is holomorphic in the later variables.
    have hhol : ∀ j, k < j → ∀ z ∈ ball (0 : Fin n → ℂ) S,
        barDerivAlong (f k) (Pi.single j 1) z = 0 := by
      intro j hj z hz
      rw [hcomp j k z hz]
      exact barDerivAlong_eq_zero_of_eqOn_zero isOpen_ball
        (hvan j (by simp only [Fin.lt_def, k] at hj; omega)) hz _
    obtain ⟨G, hG, hGk, hGj⟩ := exists_step k hR' hR'S (hf k) hhol
    have hG2 : ∀ z ∈ ball (0 : Fin n → ℂ) S, ContDiffAt ℝ 2 G z := fun z hz =>
      (hG.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp)
    have hdG : ∀ j, ContDiffOn ℝ ∞ (barDerivAlong G (Pi.single j 1)) (ball 0 S) := fun j =>
      hG.barDerivAlong isOpen_ball (by simp) _
    set f' : Fin n → (Fin n → ℂ) → ℂ := fun j z => f j z - barDerivAlong G (Pi.single j 1) z
    have hf' : ∀ j, ContDiffOn ℝ ∞ (f' j) (ball 0 R') := fun j =>
      ((hf j).sub (hdG j)).mono hbR'
    have hcomp' : ∀ i j, ∀ z ∈ ball (0 : Fin n → ℂ) R',
        barDerivAlong (f' j) (Pi.single i 1) z = barDerivAlong (f' i) (Pi.single j 1) z := by
      intro i j z hz
      have hzS := hbR' hz
      rw [barDerivAlong_fun_sub (differentiableAt_of_contDiffOn (hf j) isOpen_ball hzS)
          (differentiableAt_of_contDiffOn (hdG j) isOpen_ball hzS),
        barDerivAlong_fun_sub (differentiableAt_of_contDiffOn (hf i) isOpen_ball hzS)
          (differentiableAt_of_contDiffOn (hdG i) isOpen_ball hzS),
        hcomp i j z hzS, barDerivAlong_comm (hG2 z hzS)]
    have hvan' : ∀ j : Fin n, m ≤ j.val → ∀ z ∈ ball (0 : Fin n → ℂ) R', f' j z = 0 := by
      intro j hj z hz
      simp only [f']
      rcases eq_or_lt_of_le hj with hj | hj
      · have hjk : j = k := Fin.ext hj.symm
        subst hjk
        rw [hGk z hz, sub_self]
      · rw [hvan j hj z (hbR' hz), hGj j (by simp only [Fin.lt_def, k]; omega) z (hbR' hz),
          sub_self]
    obtain ⟨u', hu', hu'j⟩ := ih hR hRR' hf' hcomp' hvan'
    refine ⟨fun z => u' z + G z, hu'.add (hG.mono (ball_subset_ball (hRR'.trans hR'S).le)),
      fun j z hz => ?_⟩
    rw [barDerivAlong_fun_add (differentiableAt_of_contDiffOn hu' isOpen_ball hz)
      (differentiableAt_of_contDiffOn hG isOpen_ball (ball_subset_ball (hRR'.trans hR'S).le hz)),
      hu'j j z hz]
    simp only [f']
    ring

end DbarPoincare

/-- **The `∂̄`-Poincaré lemma on polydiscs** (Dolbeault–Grothendieck lemma for `(0, 1)`-forms).
Let `R < S` and let `f : Fin n → (Fin n → ℂ) → ℂ` be smooth on the polydisc `ball 0 S` of
`ℂⁿ` (for the sup norm), with `∂̄ᵢ fⱼ = ∂̄ⱼ fᵢ` on `ball 0 S` for all `i, j`, where
`∂̄ᵢ = barDerivAlong · (Pi.single i 1)` is `∂/∂z̄ᵢ`. Then there is a function `u`, smooth on the
polydisc `ball 0 R`, with `∂̄ⱼ u = fⱼ` on `ball 0 R` for every `j`. -/
theorem exists_contDiffOn_barDerivAlong_single_eq {n : ℕ} {R S : ℝ} (hRS : R < S)
    {f : Fin n → (Fin n → ℂ) → ℂ} (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (Metric.ball 0 S))
    (hcomp : ∀ i j, ∀ z ∈ Metric.ball (0 : Fin n → ℂ) S,
      barDerivAlong (f j) (Pi.single i 1) z = barDerivAlong (f i) (Pi.single j 1) z) :
    ∃ u : (Fin n → ℂ) → ℂ, ContDiffOn ℝ ∞ u (Metric.ball 0 R) ∧
      ∀ j, ∀ z ∈ Metric.ball (0 : Fin n → ℂ) R, barDerivAlong u (Pi.single j 1) z = f j z := by
  rcases lt_or_ge R 0 with hR | hR
  · refine ⟨0, by simp [Metric.ball_eq_empty.mpr hR.le], fun j z hz => ?_⟩
    rw [Metric.ball_eq_empty.mpr hR.le] at hz
    exact absurd hz (Set.notMem_empty z)
  · exact DbarPoincare.main_aux n hR hRS hf hcomp fun j hj => absurd j.isLt (by omega)

end Complex
