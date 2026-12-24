/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import MathlibExt.Probability.Quantile
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# Kotlarski identification from repeated measurements

Two readings of one signal with independent additive errors determine the three laws up to a
single location shift. Only the first observed marginal needs a dense nonvanishing set.
-/

noncomputable section
open MeasureTheory Set Filter Complex Metric
open scoped Topology RealInnerProductSpace ComplexConjugate
namespace ProbabilityTheory.RepeatedMeasurements

private def phase (c t : ℝ) := Complex.exp ((c : ℂ) * t * I)
private lemma phase_add (c s t : ℝ) : phase c (s + t) = phase c s * phase c t := by
  rw [phase, phase, phase, ← Complex.exp_add]; push_cast; ring_nf
private lemma phase_neg (c t : ℝ) : phase c (-t) = conj (phase c t) := by
  simp [phase, ← Complex.exp_conj]

-- A continuous local solution of Cauchy's additive equation agrees with a linear function.
private lemma slope {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hc : ∀ x ∈ Icc 0 a, ContinuousAt f x)
    (h : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 a, f (x + y) = f x + f y) :
    ∀ x ∈ Ioo 0 a, f x = (f a / a) * x := by
  have natval (u : ℝ) (hu : 0 ≤ u) (n : ℕ) (hn : n * u ≤ a) : f (n * u) = n * f u := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hn ⊢
      rw [h _ ⟨by positivity, by linarith⟩ _ ⟨hu, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩,
        ih (by linarith)]; ring
  let S := Ioo (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)
  have rat : EqOn (fun t ↦ f (t * a)) (fun t ↦ t * f a) S := by
    rintro _ ⟨ht, q, rfl⟩
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have hq : (q : ℝ) = q.num.natAbs / (q.den : ℝ) := by
      rw [Rat.cast_def, ← Int.cast_natCast (R := ℝ) q.num.natAbs, Int.natCast_natAbs, Int.cast_abs,
        abs_of_nonneg (by
          have := ht.1; rw [Rat.cast_def] at this; exact ((div_pos_iff_of_pos_right hd).1 this).le)]
    let u := a / q.den
    have d : (q.den : ℝ) * u = a := by dsimp [u]; field_simp
    have nu : (q.num.natAbs : ℝ) * u = (q : ℝ) * a := by rw [hq]; dsimp [u]; ring
    have D := natval u (by dsimp [u]; positivity) q.den d.le
    have N := natval u (by dsimp [u]; positivity) q.num.natAbs (by rw [nu]; nlinarith [ht.2])
    rw [d] at D; rw [nu] at N; dsimp only; rw [N, hq, D]; field_simp
  have eq := rat.of_subset_closure (t := Ioo 0 1) (by
    intro t ht; exact ((hc _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).comp
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ t * a) t)).continuousWithinAt) (by fun_prop)
    inter_subset_left (fun x hx ↦ isOpen_Ioo.inter_closure ⟨hx, Rat.denseRange_cast x⟩)
  intro x hx; have e := eq (show x / a ∈ Ioo 0 1 from ⟨div_pos hx.1 ha, (div_lt_one ha).2 hx.2⟩)
  dsimp at e; rw [div_mul_cancel₀ _ ha.ne'] at e; rw [e]; ring

private lemma local_phase (r : ℝ → ℂ) (h0 : r 0 = 1) (hs : ∀ t, r (-t) = conj (r t))
    {d : ℝ} (hd : 0 < d) (hc : ∀ t, |t| < d → ContinuousAt r t)
    (hm : ∀ s t, |s| < d → |t| < d → r (s + t) = r s * r t) :
    ∃ c a : ℝ, 0 < a ∧ ∀ t, |t| < a → r t = phase c t := by
  have hz := hc 0 (by simpa using hd)
  have harg : ContinuousAt (fun t ↦ (r t).arg) 0 :=
    (Complex.continuousAt_arg (by simp [h0])).comp hz
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), r t ∈ Complex.slitPlane ∧ |(r t).arg| < Real.pi / 3 ∧ |t| < d := by
    filter_upwards [hz.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp [h0])),
      harg.abs.eventually_lt_const (by simpa only [h0, Complex.arg_one, abs_zero] using
        (by positivity : (0 : ℝ) < Real.pi / 3) : |(r 0).arg| < Real.pi / 3),
      continuous_abs.continuousAt.eventually_lt_const (by simpa using hd : |(0 : ℝ)| < d)]
      with t ht ht' ht''
    exact ⟨ht, ht', ht''⟩
  obtain ⟨b, hb, H⟩ := Metric.mem_nhds_iff.1 near
  let a := b / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a]; linarith
  have info (t) (ht : |t| ≤ a) := H (show t ∈ ball (0 : ℝ) b by
    simpa [Real.dist_eq] using ht.trans_lt hab)
  have ph (t) (ht : |t| ≤ a) : ‖r t‖ = 1 := by
    have eq := hm t (-t) (info t ht).2.2 (by simpa using (info t ht).2.2)
    have e := congrArg norm eq; simp [hs, h0] at e; nlinarith [norm_nonneg (r t)]
  let f (x : ℝ) := (r x).arg
  have info' (x) (hx : x ∈ Icc 0 a) := info x (by simpa [abs_of_nonneg hx.1] using hx.2)
  have lin := slope ha (f := f) (by simp [f, h0]) (fun x hx ↦
    (Complex.continuousAt_arg (info' x hx).1).comp (hc x (info' x hx).2.2)) (by
      intro x hx y hy; rw [show f (x + y) = (r x * r y).arg by
        dsimp [f]; rw [hm x y (info' x hx).2.2 (info' y hy).2.2]]
      apply Complex.arg_mul (Complex.slitPlane_ne_zero (info' x hx).1)
        (Complex.slitPlane_ne_zero (info' y hy).1)
      have h₁ := abs_lt.1 (info' x hx).2.1; have h₂ := abs_lt.1 (info' y hy).2.1
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  let c := f a / a
  have pos (x) (hx : x ∈ Ioo 0 a) : r x = phase c x := by
    have e := (Complex.norm_mul_exp_arg_mul_I (r x)).symm
    rw [ph x (by simpa [abs_of_pos hx.1] using hx.2.le), Complex.ofReal_one, one_mul] at e
    rw [e]; congr 1; change ((f x : ℂ) * Complex.I) = _; rw [lin x hx]; simp [c]
  refine ⟨c, a, ha, fun x hx ↦ ?_⟩
  rcases lt_trichotomy 0 x with h | rfl | h
  · exact pos x ⟨h, by rwa [abs_of_pos h] at hx⟩
  · simp [phase, h0]
  · have e := congrArg conj (pos (-x) ⟨by linarith, by rwa [abs_of_neg h] at hx⟩)
    simpa [hs, phase_neg] using e

-- Local equality advances a fixed radius from any nonzero point; density prevents a gap
-- where an unrelated phase could begin.
private lemma propagate {D S : Set ℝ} (hD : Dense D) {a : ℝ} (ha : 0 < a)
    (h0 : 0 ∈ S) (hD0 : 0 ∈ D) (step : ∀ x ∈ D, x ∈ S → ball x a ⊆ S) : S = univ := by
  have base : (interior S).Nonempty := ⟨0, mem_interior_iff_mem_nhds.2
    (mem_of_superset (ball_mem_nhds _ ha) (step 0 hD0 h0))⟩
  have hc : IsClosed (interior S) := isClosed_of_closure_subset (by
    intro x hx; obtain ⟨z, hz, hzx⟩ := mem_closure_iff.1 hx (a / 2) (by linarith)
    obtain ⟨u, hu, hi, hux⟩ := hD.exists_mem_open (isOpen_interior.inter (isOpen_ball (x := x)))
      (show (interior S ∩ ball x (a / 2)).Nonempty from ⟨z, hz, by rwa [mem_ball, dist_comm]⟩)
    apply mem_interior_iff_mem_nhds.2
    apply mem_of_superset (ball_mem_nhds x (by linarith : 0 < a / 2))
    intro y hy; apply step u hu (interior_subset hi)
    have hx' := mem_ball.1 hux; have hy' := mem_ball.1 hy
    exact (dist_triangle y x u).trans_lt (by rw [dist_comm x u]; linarith))
  exact univ_subset_iff.1 ((show univ ⊆ interior S by rw [(show IsClopen (interior S) from
    ⟨hc, isOpen_interior⟩).eq_univ base]).trans interior_subset)

private abbrev readings (x : ℝ × ℝ × ℝ) := (x.1 + x.2.1, x.1 + x.2.2)

/-- **Joint law of two additive readings.** Draw a real signal and two errors independently,
with respective laws $\mu,\nu,\xi$. The two coordinates observed are signal plus first error
and signal plus second error; the signal is shared, not redrawn.

Source: I. Kotlarski, *On characterizing the gamma and the normal distribution*,
[Lemma 1, (6), p. 70, and Remark 4, p. 73](https://msp.org/pjm/1967/20-1/pjm-v20-n1-p08-s.pdf#page=3),
for two differences with a shared component and the corresponding sum version. -/
@[expose] public def readingLaw (μ ν ξ : Measure ℝ) : Measure (ℝ × ℝ) :=
  (μ.prod (ν.prod ξ)).map fun x ↦ (x.1 + x.2.1, x.1 + x.2.2)

private abbrev probe (s t : ℝ) : StrongDual ℝ (ℝ × ℝ) :=
  s • ContinuousLinearMap.fst ℝ ℝ ℝ + t • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma transform (μ ν ξ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ξ] (s t : ℝ) :
    charFunDual (readingLaw μ ν ξ) (probe s t) = charFun μ (s + t) * charFun ν s * charFun ξ t := by
  let x := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let errors := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let R := (x + (ContinuousLinearMap.fst ℝ ℝ ℝ).comp errors).prod
    (x + (ContinuousLinearMap.snd ℝ ℝ ℝ).comp errors)
  have scalar (ρ : Measure ℝ) (L : StrongDual ℝ ℝ) : charFunDual ρ L = charFun ρ (L 1) := by
    rw [charFunDual_apply, charFun_apply_real]; congr 1; funext z
    have hz : L z = z * L 1 := by simpa using L.map_smul z (1 : ℝ)
    rw [hz, mul_comm z, Complex.ofReal_mul]
  change charFunDual ((μ.prod (ν.prod ξ)).map R) (probe s t) = _
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod, scalar, scalar, scalar, mul_assoc]
  simp [probe, R, x, errors]

public instance (μ ν ξ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ξ] : IsProbabilityMeasure (readingLaw μ ν ξ) := by
  unfold readingLaw; infer_instance

/-- **First reading's characteristic function.** For probability laws of the signal and the
independent errors, the first marginal has characteristic function equal to the product of
the signal and first-error characteristic functions. The second error does not enter it.

Source: I. Kotlarski, *On characterizing the gamma and the normal distribution*,
[(7), p. 70 and Remark 4, p. 73](https://msp.org/pjm/1967/20-1/pjm-v20-n1-p08-s.pdf#page=3),
for the joint factorization and its sum version; this marginal follows by setting the second
frequency to zero. -/
public theorem charFun_fst_readingLaw (μ ν ξ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] (s : ℝ) :
    charFun (readingLaw μ ν ξ).fst s = charFun μ s * charFun ν s := by
  change charFun ((readingLaw μ ν ξ).map (ContinuousLinearMap.fst ℝ ℝ ℝ)) s = _
  rw [charFun_map_eq_charFunDual_smul]; simpa [probe] using transform μ ν ξ s 0

private lemma shift (μ ν ξ : Measure ℝ) [SFinite ν] [SFinite ξ] (c : ℝ) :
    readingLaw (μ.map (· + c)) (ν.map (· + -c)) (ξ.map (· + -c)) = readingLaw μ ν ξ := by
  rw [readingLaw, readingLaw, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext x <;> simp [Prod.map] <;> ring

private lemma cancel_cf {F G A B C D : ℝ → ℂ}
    (joint : ∀ s t, F (s + t) * A s * B t = G (s + t) * C s * D t)
    (fst : ∀ s, F s * A s = G s * C s) (snd : ∀ t, F t * B t = G t * D t)
    {s t : ℝ} (hs : F s * A s ≠ 0) (ht : F t * B t ≠ 0) :
    G (s + t) * F s * F t = F (s + t) * G s * G t := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero_iff.1 hs).2 (mul_ne_zero_iff.1 ht).2)
  calc
    _ = G (s + t) * (F s * A s) * (F t * B t) := by ring
    _ = G s * G t * (G (s + t) * C s * D t) := by rw [fst, snd]; ring
    _ = _ := by rw [← joint]; ring

private lemma identify_signal {F G A B C D : ℝ → ℂ} (cf : Continuous F) (cg : Continuous G)
    (ca : Continuous A) (cb : Continuous B) (f0 : F 0 = 1) (g0 : G 0 = 1) (a0 : A 0 = 1)
    (b0 : B 0 = 1) (fs : ∀ t, F (-t) = conj (F t)) (gs : ∀ t, G (-t) = conj (G t))
    (joint : ∀ s t, F (s + t) * A s * B t = G (s + t) * C s * D t)
    (fst : ∀ s, F s * A s = G s * C s) (snd : ∀ t, F t * B t = G t * D t)
    (hd : Dense {s | F s * A s ≠ 0}) : ∃ c : ℝ, ∀ x, G x = F x * phase c x := by
  let r (t : ℝ) := G t / F t
  obtain ⟨b, hb, H⟩ := Metric.mem_nhds_iff.1 (((cf.mul ca).continuousAt.eventually_ne
    (by simp [f0, a0] : F 0 * A 0 ≠ 0)).and ((cf.mul cb).continuousAt.eventually_ne
      (by simp [f0, b0] : F 0 * B 0 ≠ 0)))
  have good {t : ℝ} (ht : |t| < b) : F t * A t ≠ 0 ∧ F t * B t ≠ 0 :=
    H (show t ∈ ball 0 b by simpa [Real.dist_eq] using ht)
  have hb' : 0 < b / 2 := by positivity
  obtain ⟨c, a, ha, hc⟩ := local_phase r (by simp [r, f0, g0]) (fun t ↦ by simp [r, fs, gs]) hb'
    (fun t ht ↦ cg.continuousAt.div cf.continuousAt
      (mul_ne_zero_iff.1 (good (by linarith : |t| < b)).1).1)
    (by
      intro s t hs ht
      have hst := good (t := s + t) ((abs_add_le s t).trans_lt (by linarith))
      have h₁ := good (by linarith : |s| < b); have h₂ := good (by linarith : |t| < b)
      dsimp only [r]; rw [div_mul_div_comm]; apply (div_eq_div_iff (mul_ne_zero_iff.1 hst.1).1
        (mul_ne_zero (mul_ne_zero_iff.1 h₁.1).1 (mul_ne_zero_iff.1 h₂.1).1)).2
      linear_combination cancel_cf joint fst snd h₁.1 h₂.2)
  refine ⟨c, ?_⟩
  let S := {x | G x = F x * phase c x}
  have univS := propagate (S := S) hd (lt_min ha hb)
    (by simp [S, phase, f0, g0]) (by simp [f0, a0]) (by
    intro x hx he y hy; let t := y - x
    have ht : |t| < min a b := by simpa [t, Real.dist_eq] using mem_ball.1 hy
    have eq := cancel_cf joint fst snd hx (good (lt_of_lt_of_le ht (min_le_right ..))).2
    have hf := (mul_ne_zero_iff.1 hx).1
    have ht' := (mul_ne_zero_iff.1 (good (lt_of_lt_of_le ht (min_le_right ..))).1).1
    have e : G t = F t * phase c t := by
      have := (div_eq_iff ht').1 (hc t (lt_of_lt_of_le ht (min_le_left ..)))
      simpa [mul_comm] using this
    change G x = F x * phase c x at he
    have xy : x + t = y := by dsimp [t]; ring
    change G y = F y * phase c y
    rw [← xy, phase_add]; rw [he, e] at eq
    apply mul_right_cancel₀ (mul_ne_zero hf ht'); linear_combination eq)
  intro x; exact (show x ∈ S from univS ▸ mem_univ x)

private lemma inverse_phase (c t : ℝ) : phase c t * phase (-c) t = 1 := by
  rw [phase, phase, ← Complex.exp_add]; push_cast; ring_nf; simp

/-- **Kotlarski identification from two additive readings.** Let the joint law of two readings
be generated by a shared real signal and two independent errors, all three variables mutually
independent. Assume the characteristic function of the first observed reading is nonzero on
a dense set of frequencies. Two such specifications give the same joint law if and only if
the second shifts the signal by a constant and shifts each error by its negative. No moments,
densities or restrictions on the zeros of the second reading's characteristic function are needed.

Sources:
- I. Kotlarski, [Lemma 1, (6)–(18), pp. 70–72, and Remarks 1, 2 and 4, pp. 72–73](https://msp.org/pjm/1967/20-1/pjm-v20-n1-p08-s.pdf#page=3), proves identification up to location for shared differences with nowhere-zero joint characteristic function and allows sums. Remark 1 already permits zeros when all three characteristic functions are analytic; Remark 2 gives a counterexample without restrictions.
- M. H. Neumann, [*Deconvolution from panel data with unknown error distribution*, (A1)(i), Lemma 2.1, p. 1958; proof (3.1)–(3.4), pp. 1962–1963](https://www.fmi.uni-jena.de/fmi_femedia/18150/deconvolution-panel-data.pdf#page=4), proves the dense-set result for a common error law. His dyadic nonzero condition is equivalent to dense nonvanishing of the marginal by the Baire theorem. Here the two error laws may differ and the second need not satisfy a zero-set condition. -/
public theorem readingLaw_eq_iff_shift (μ ν ξ μ' ν' ξ' : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] [IsProbabilityMeasure ξ']
    (hd : Dense {s | charFun (readingLaw μ ν ξ).fst s ≠ 0}) :
    readingLaw μ ν ξ = readingLaw μ' ν' ξ' ↔ ∃ c : ℝ,
      μ' = μ.map (· + c) ∧ ν' = ν.map (· + -c) ∧ ξ' = ξ.map (· + -c) := by
  constructor
  · intro eq
    have joint (s t) := (transform μ ν ξ s t).symm.trans
      ((congrArg (fun m ↦ charFunDual m (probe s t)) eq).trans (transform μ' ν' ξ' s t))
    have fst (s : ℝ) := joint s 0; have snd (t : ℝ) := joint 0 t
    simp only [charFun_zero, probReal_univ, Complex.ofReal_one, mul_one, add_zero] at fst
    simp only [charFun_zero, probReal_univ, Complex.ofReal_one, mul_one, zero_add] at snd
    simp_rw [charFun_fst_readingLaw] at hd
    obtain ⟨c, hc⟩ := identify_signal continuous_charFun continuous_charFun continuous_charFun
      continuous_charFun (by simp) (by simp) (by simp) (by simp) charFun_neg charFun_neg
      joint fst snd hd
    have translate (ρ σ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] (d : ℝ)
        (h : ∀ t, charFun σ t = charFun ρ t * phase d t) : σ = ρ.map (· + d) := by
      apply Measure.ext_of_charFun; ext t; rw [charFun_map_add_const, h]; simp [phase, mul_comm]
    have err (ρ σ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
        (marg : ∀ t, charFun μ t * charFun ρ t = charFun μ' t * charFun σ t) :
        σ = ρ.map (· + -c) := by
      apply translate
      let S := {t | charFun μ t * charFun ν t ≠ 0}
      have H : EqOn (charFun σ) (fun t ↦ charFun ρ t * phase (-c) t) S := by
        intro t ht; have hf := (mul_ne_zero_iff.1 ht).1; have e := marg t; rw [hc t, mul_assoc] at e
        have e' := mul_left_cancel₀ hf e
        change charFun σ t = charFun ρ t * phase (-c) t
        rw [e', mul_comm (phase c t), mul_assoc, inverse_phase, mul_one]
      have he := H.closure continuous_charFun (continuous_charFun.mul (by unfold phase; fun_prop))
      intro t; exact he (hd t)
    exact ⟨c, translate μ μ' c hc, err ν ν' fst, err ξ ξ' snd⟩
  · rintro ⟨c, rfl, rfl, rfl⟩; exact (shift μ ν ξ c).symm

/-- **Joint reading law on an underlying probability space.** Suppose the two errors are
independent and the signal is independent of the error pair. Their three marginal laws then
give the observed law by `readingLaw`.

Source: I. Kotlarski, *On characterizing the gamma and the normal distribution*,
[Lemma 1, (6)–(7), p. 70 and Remark 4, p. 73](https://msp.org/pjm/1967/20-1/pjm-v20-n1-p08-s.pdf#page=3),
for the independent three-variable model, with sums in place of differences. The product-law
pushforward here is its measure-theoretic formulation. -/
public theorem hasLaw_readings {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X U V : Ω → ℝ} {μ ν ξ : Measure ℝ} (hx : HasLaw X μ P) (hu : HasLaw U ν P)
    (hv : HasLaw V ξ P) (huv : IndepFun U V P) (hxuv : IndepFun X (fun ω ↦ (U ω, V ω)) P) :
    HasLaw (fun ω ↦ (X ω + U ω, X ω + V ω)) (readingLaw μ ν ξ) P := by
  have h := hxuv.hasLaw_prod hx (huv.hasLaw_prod hu hv)
  exact (show HasLaw readings (readingLaw μ ν ξ) (μ.prod (ν.prod ξ)) from ⟨by fun_prop, rfl⟩).comp h

private lemma quantile_shift (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) {p : ℝ}
    (hp : p ∈ Ioo 0 1) : cdfQuantile (μ.map (· + c)) p = cdfQuantile μ p + c := by
  apply eq_of_forall_ge_iff; intro x
  rw [cdfQuantile_le_iff _ hp, ← le_sub_iff_add_le, cdfQuantile_le_iff _ hp, cdf_eq_real,
    cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic, preimage_add_const_Iic]

/-- **Identification after fixing one error quantile.** Assume the characteristic function of
the first reading is nonzero on a dense set of frequencies. Prescribing the same
generalized-inverse quantile at one interior probability level for the first error removes the
common location ambiguity. Equality of the two-reading laws then gives equality of all three
component laws.
This does not require any of the means to exist, and permits atoms at the chosen quantile.

Source: M. H. Neumann, [§2, (A2)(i), p. 1959](https://www.fmi.uni-jena.de/fmi_femedia/18150/deconvolution-panel-data.pdf#page=5), uses the error median to fix location, with strict crossing for consistency. Here equality of the chosen generalized-inverse quantiles at any one interior level fixes location for identification, without strict crossing and for possibly different errors. -/
public theorem eq_of_readingLaw_eq_of_error_quantile (μ ν ξ μ' ν' ξ' : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] [IsProbabilityMeasure ξ']
    (hd : Dense {s | charFun (readingLaw μ ν ξ).fst s ≠ 0}) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hq : cdfQuantile ν' p = cdfQuantile ν p) (he : readingLaw μ ν ξ = readingLaw μ' ν' ξ') :
    μ' = μ ∧ ν' = ν ∧ ξ' = ξ := by
  obtain ⟨c, hμ, hν, hξ⟩ := (readingLaw_eq_iff_shift μ ν ξ μ' ν' ξ' hd).1 he
  rw [hν, quantile_shift _ _ hp] at hq; have z : c = 0 := by linarith
  simpa [z] using And.intro hμ (And.intro hν hξ)

end ProbabilityTheory.RepeatedMeasurements
