/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Lamperti's correspondence

Dilation on the positive half-line is conjugate to translation on the real line. The law
statements below concern arbitrary finite-dimensional distributions, not just covariances.
For persistence we recover the sign of a continuous path on a closed interval from countably
many evaluations; finite-dimensional stationarity is sufficient for this comparison.
-/

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory.Lamperti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Self-similarity in finite-dimensional law.**
For any real $H$ and any measure $P$, a real-valued process $Y$ on positive times is
$H$-self-similar if for every $c>0$ and every finite list of positive times $t_i$, the vectors
$(Y_{ct_i})_i$ and $(c^H Y_{t_i})_i$ are $P$-almost everywhere measurable and have the same
pushforward measure under $P$.

Source: Flandrin, Borgnat and Amblard, *From stationarity to self-similarity, and back*,
[§2.1, Definition 4, p. 3](https://perso.ens-lyon.fr/patrick.flandrin/0201_Lamperti.pdf#page=3).
The source assumes $H>0$ and uses probability laws. -/
@[expose] public def SelfSimilar (H : ℝ) (Y : Ioi (0 : ℝ) → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (c : Ioi (0 : ℝ)) (I : Type) [Finite I] (t : I → Ioi (0 : ℝ)),
    IdentDistrib (fun ω i ↦ Y ⟨c.val * (t i).val, mul_pos c.2 (t i).2⟩ ω)
      (fun ω i ↦ c.val ^ H * Y (t i) ω) P P

/-- **Strict stationarity in finite-dimensional law.**
For any measure $P$, a real-valued process $X$ indexed by $\mathbb R$ is strictly stationary if,
for every shift $h\in\mathbb R$ and every finite list of real times $t_i$, the vectors
$(X_{t_i+h})_i$ and $(X_{t_i})_i$ are $P$-almost everywhere measurable and have the same
pushforward measure under $P$.

Source: Flandrin, Borgnat and Amblard, *From stationarity to self-similarity, and back*,
[§2.1, Definition 3, p. 3](https://perso.ens-lyon.fr/patrick.flandrin/0201_Lamperti.pdf#page=3).
The source states stationarity in terms of probability laws. -/
@[expose] public def StrictStationary (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (h : ℝ) (I : Type) [Finite I] (t : I → ℝ),
    IdentDistrib (fun ω i ↦ X (t i + h) ω) (fun ω i ↦ X (t i) ω) P P

/-- **Normalization in logarithmic time.**
For any real $H$ and any real-valued process $Y$ on positive times, its log-time transform is
$X_T=e^{-HT}Y_{e^T}$ for $T\in\mathbb R$.

Source: Flandrin, Borgnat and Amblard, *From stationarity to self-similarity, and back*,
[§2.2, Definition 5, (7), p. 4](https://perso.ens-lyon.fr/patrick.flandrin/0201_Lamperti.pdf#page=4).
The source assumes $H>0$. -/
@[expose] public noncomputable def toLogTime (H : ℝ) (Y : Ioi (0 : ℝ) → Ω → ℝ)
    (T : ℝ) (ω : Ω) : ℝ :=
  exp (-H * T) * Y (expOrderIso T) ω

/-- **Reconstruction on positive times.**
For any real $H$ and any real-valued process $X$ on the real line, the reconstructed process is
$Y_t=t^H X_{\log t}$ for $t>0$.

Source: Flandrin, Borgnat and Amblard, *From stationarity to self-similarity, and back*,
[§2.2, Definition 5, (6), p. 4](https://perso.ens-lyon.fr/patrick.flandrin/0201_Lamperti.pdf#page=4).
The source assumes $H>0$. -/
@[expose] public noncomputable def fromLogTime (H : ℝ) (X : ℝ → Ω → ℝ)
    (t : Ioi (0 : ℝ)) (ω : Ω) : ℝ :=
  (t : ℝ) ^ H * X (log t) ω

private lemma forward {H : ℝ} {Y : Ioi (0 : ℝ) → Ω → ℝ} (hY : SelfSimilar H Y P) :
    StrictStationary (toLogTime H Y) P := by
  intro h I _ t
  have hvec := hY (expOrderIso h) I (fun i ↦ expOrderIso (t i))
  let F (z : I → ℝ) (i : I) := exp (-H * (t i + h)) * z i
  have hm : Measurable F := Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have htime (i : I) : (⟨(expOrderIso h : ℝ) * (expOrderIso (t i) : ℝ),
      mul_pos (expOrderIso h).2 (expOrderIso (t i)).2⟩ : Ioi (0 : ℝ)) = expOrderIso (t i + h) := by
    apply Subtype.ext; simp [exp_add, mul_comm]
  have hscale (i : I) : exp (-H * (t i + h)) * (expOrderIso h : ℝ) ^ H = exp (-H * t i) := by
    rw [coe_expOrderIso_apply, rpow_def_of_pos (exp_pos h), log_exp, ← exp_add]; congr 1; ring
  simpa only [F, Function.comp_def, htime, ← mul_assoc, hscale, toLogTime] using hvec.comp hm

private lemma backward {H : ℝ} {X : ℝ → Ω → ℝ} (hX : StrictStationary X P) :
    SelfSimilar H (fromLogTime H X) P := by
  intro c I _ t
  let F (z : I → ℝ) (i : I) := ((c : ℝ) * (t i : ℝ)) ^ H * z i
  have hm : Measurable F := Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have h := (hX (log c) I (fun i ↦ log (t i))).comp hm
  simpa only [Function.comp_def, F, fromLogTime, log_mul c.2.ne' (t _).2.ne',
    mul_rpow c.2.le (t _).2.le, mul_assoc, add_comm (log c)] using h

omit [MeasurableSpace Ω] in
private lemma left_inv (H : ℝ) (Y : Ioi (0 : ℝ) → Ω → ℝ) : fromLogTime H (toLogTime H Y) = Y := by
  funext t ω
  have h : expOrderIso (log (t : ℝ)) = t := Subtype.ext (exp_log t.2)
  simp only [fromLogTime, toLogTime, h, ← mul_assoc, rpow_def_of_pos t.2, ← exp_add]
  rw [show log (t : ℝ) * H + -H * log t = 0 by ring, exp_zero, one_mul]

omit [MeasurableSpace Ω] in
private lemma right_inv (H : ℝ) (X : ℝ → Ω → ℝ) : toLogTime H (fromLogTime H X) = X := by
  funext t ω
  simp only [toLogTime, fromLogTime, coe_expOrderIso_apply, log_exp, rpow_def_of_pos (exp_pos t),
    ← mul_assoc, ← exp_add]
  rw [show -H * t + t * H = 0 by ring, exp_zero, one_mul]

/-- **Lamperti’s correspondence.**
Fix $H>0$ and any measure $P$. The map $X_T=e^{-HT}Y_{e^T}$ is a bijection from real-valued
$H$-self-similar processes $Y$ on positive times to strictly stationary processes $X$ on the real
line, with both properties understood in finite-dimensional law under $P$. Its inverse is
$Y_t=t^H X_{\log t}$. The maps are inverses pointwise at every time and sample, not just in law.

Source: Flandrin, Borgnat and Amblard, *From stationarity to self-similarity, and back*,
[§§2.2–2.3, Definition 5 and Theorem 1, pp. 4–5](https://perso.ens-lyon.fr/patrick.flandrin/0201_Lamperti.pdf#page=4).
The source states the correspondence for probability laws. -/
public theorem correspondence (H : Ioi (0 : ℝ)) (P : Measure Ω) :
    ∃ e : {Y // SelfSimilar H Y P} ≃ {X // StrictStationary X P},
      (∀ Y, (e Y).val = toLogTime H Y.val) ∧ (∀ X, (e.symm X).val = fromLogTime H X.val) := by
  let e : {Y // SelfSimilar H Y P} ≃ {X // StrictStationary X P} := {
    toFun Y := ⟨toLogTime H Y.val, forward Y.property⟩
    invFun X := ⟨fromLogTime H X.val, backward X.property⟩
    left_inv Y := Subtype.ext (left_inv _ _)
    right_inv X := Subtype.ext (right_inv _ _) }
  exact ⟨e, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma sample_law [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hX : StrictStationary X P)
    (h : ℝ) (d : ℕ → ℝ) :
    IdentDistrib (fun ω n ↦ X (d n + h) ω) (fun ω n ↦ X (d n) ω) P P := by
  have hm (s : ℝ) : AEMeasurable (X s) P := by
    have hsingle := (hX 0 Unit (fun _ ↦ s)).aemeasurable_snd
    exact (measurable_pi_apply ()).comp_aemeasurable hsingle
  apply (identDistrib_iff_forall_finset_identDistrib
    (X := fun n ↦ X (d n + h)) (Y := fun n ↦ X (d n))
    (aemeasurable_pi_iff.2 fun n ↦ hm _) (aemeasurable_pi_iff.2 fun n ↦ hm _)).2
  intro J
  exact hX h J (fun j ↦ d j)

private lemma shift_survival [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hX : StrictStationary X P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun T ↦ X T ω)) (h L : ℝ) (hL : 0 ≤ L) :
    P {ω | ∀ T ∈ Icc 0 L, 0 ≤ X (T + h) ω} = P {ω | ∀ T ∈ Icc 0 L, 0 ≤ X T ω} := by
  have : Nonempty (Icc (0 : ℝ) L) := ⟨⟨0, le_rfl, hL⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (Icc (0 : ℝ) L)
  have htest (g : ℝ → ℝ) (hg : Continuous g) :
      (∀ T ∈ Icc 0 L, 0 ≤ g T) ↔ ∀ n, 0 ≤ g (q n) := by
    refine ⟨fun hh n ↦ hh _ (q n).2, fun hh T hT ↦ ?_⟩
    exact hq.induction_on (p := fun s ↦ 0 ≤ g s) ⟨T, hT⟩
      (isClosed_le continuous_const (hg.comp continuous_subtype_val)) hh
  have hs : MeasurableSet {v : ℕ → ℝ | ∀ n, 0 ≤ v n} := by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun n ↦
      measurableSet_le measurable_const (measurable_pi_apply n)
  refine (measure_congr ?_).trans ((sample_law hX h (fun n ↦ q n)).measure_mem_eq hs |>.trans
    (measure_congr ?_))
  · filter_upwards [hc] with ω hω
    exact htest (fun T ↦ X (T + h) ω) (hω.comp (continuous_id.add_const h))
  · filter_upwards [hc] with ω hω
    exact (htest (fun T ↦ X T ω) hω).symm

omit [MeasurableSpace Ω] in
private lemma continuous_log_time (H : ℝ) {Y : Ioi (0 : ℝ) → Ω → ℝ} (ω : Ω)
    (hc : Continuous fun s ↦ Y s ω) : Continuous fun T ↦ toLogTime H Y T ω :=
  (continuous_exp.comp (continuous_const.mul continuous_id)).mul (hc.comp expOrderIso.continuous)

omit [MeasurableSpace Ω] in
/-- **Path continuity and sign under the Lamperti transform.**
For any real $H$ and any real-valued path $Y$ on positive times, put $X_T=e^{-HT}Y_{e^T}$.
Then $Y$ is continuous on $(0,\infty)$ if and only if $X$ is continuous on $\mathbb R$.
For every $T\in\mathbb R$, the values $Y_{e^T}$ and $X_T$ have the same sign, including zero.

Source: Flandrin, Borgnat and Amblard, *From stationarity to self-similarity, and back*,
[§2.2, (6)–(7), p. 4](https://perso.ens-lyon.fr/patrick.flandrin/0201_Lamperti.pdf#page=4),
for the change of variables. The source assumes $H>0$; the pathwise conclusions are proved here
for all real $H$. -/
public theorem continuous_iff_and_sign (H : ℝ) (Y : Ioi (0 : ℝ) → Ω → ℝ) (ω : Ω) :
    (Continuous (fun t ↦ Y t ω) ↔ Continuous (fun T ↦ toLogTime H Y T ω)) ∧
      ∀ T, SignType.sign (toLogTime H Y T ω) = SignType.sign (Y (expOrderIso T) ω) := by
  refine ⟨⟨continuous_log_time H ω, fun h ↦ ?_⟩, fun T ↦ ?_⟩
  · have hlog : Continuous (fun t : Ioi (0 : ℝ) ↦ log t) :=
      continuous_subtype_val.log (fun t ↦ t.2.ne')
    have hpow : Continuous (fun t : Ioi (0 : ℝ) ↦ (t : ℝ) ^ H) :=
      continuous_subtype_val.rpow_const (fun t ↦ Or.inl t.2.ne')
    change Continuous (fun t : Ioi (0 : ℝ) ↦ Y t ω)
    conv in Y _ _ => rw [← left_inv H Y]
    exact hpow.mul (h.comp hlog)
  · simp [toLogTime, sign_mul, sign_pos (exp_pos _)]

/-- **Lamperti persistence correspondence.**
Let $H>0$ and let $Y$ be a real-valued $H$-self-similar process with almost surely continuous
paths. Write $X_T=e^{-HT}Y_{e^T}$ for its log-time transform. For $0<t_0\le t$,
the probability that $Y$ stays nonnegative throughout $[t_0,t]$ equals the probability that $X$
stays nonnegative throughout $[0,\log(t/t_0)]$.

Source: Kilian, *Persistence problems for fractional processes*,
[§2.2, (2.2), p. 23](https://tuprints.ulb.tu-darmstadt.de/server/api/core/bitstreams/2d23720a-9850-4dbc-b58f-038e13b57022/content#page=33).
At barrier zero, Kilian uses nonpositive paths and starts at $1$. Here the sign convention is
reversed by applying the identity to the negated process, without assuming symmetry in law.
Stationarity gives the extension to arbitrary $t_0>0$. -/
public theorem persistence [IsProbabilityMeasure P] (H : Ioi (0 : ℝ))
    {Y : Ioi (0 : ℝ) → Ω → ℝ} (hY : SelfSimilar H Y P) (hc : ∀ᵐ ω ∂P, Continuous fun s ↦ Y s ω)
    (t₀ t : Ioi (0 : ℝ)) (ht : t₀ ≤ t) :
    P {ω | ∀ s ∈ Icc t₀ t, 0 ≤ Y s ω} =
      P {ω | ∀ T ∈ Icc 0 (log ((t : ℝ) / t₀)), 0 ≤ toLogTime H Y T ω} := by
  let b := log (t₀ : ℝ)
  let L := log ((t : ℝ) / t₀)
  have hL : L = log (t : ℝ) - b := log_div t.2.ne' t₀.2.ne'
  have hpos : 0 ≤ L := hL ▸ sub_nonneg.mpr ((log_le_log_iff t₀.2 t.2).2 ht)
  have hsign (s : ℝ) (ω : Ω) : 0 ≤ toLogTime H Y s ω ↔ 0 ≤ Y (expOrderIso s) ω :=
    mul_nonneg_iff_of_pos_left (exp_pos _)
  refine (congrArg P (Set.ext fun ω ↦ ?_)).trans
    (shift_survival (forward hY) (hc.mono fun ω hω ↦ continuous_log_time H ω hω) b L hpos)
  constructor
  · intro hs T hT
    apply (hsign _ _).2 (hs _ ?_)
    rcases hT with ⟨h₁, h₂⟩
    change (t₀ : ℝ) ≤ exp (T + b) ∧ exp (T + b) ≤ t
    rw [← log_le_iff_le_exp t₀.2, ← le_log_iff_exp_le t.2]
    dsimp [b] at *; grind
  · intro hx s hs
    let u := log (s : ℝ) - b
    have htime : u ∈ Icc 0 L := by
      rw [hL]; exact ⟨sub_nonneg.mpr ((log_le_log_iff t₀.2 s.2).2 hs.1),
        sub_le_sub_right ((log_le_log_iff s.2 t.2).2 hs.2) _⟩
    have h := (hsign _ _).1 (hx u htime)
    have he : expOrderIso (u + b) = s := by apply Subtype.ext; simp [u, exp_log s.2]
    simpa only [he] using h

/-- **Exponential and algebraic persistence rates.**
Fix $H>0$ and $t_0>0$. Let $Y$ be an $H$-self-similar process with almost surely continuous
paths, and put $X_T=e^{-HT}Y_{e^T}$. Let $Q(r)$ be the probability that $Y$ stays nonnegative
throughout $[t_0,t_0r]$ and $p(L)$ the probability that $X$ stays nonnegative throughout $[0,L]$.
For any finite real $\theta$, $p(L)=\exp((-\theta+o(1))L)$ as $L\to\infty$ if and only if
$Q(r)=r^{-\theta+o(1)}$ as $r\to\infty$.

Source: Kilian, *Persistence problems for fractional processes*, §2.2,
[paragraph after Proposition 2.2, p. 26](https://tuprints.ulb.tu-darmstadt.de/server/api/core/bitstreams/2d23720a-9850-4dbc-b58f-038e13b57022/content#page=36),
for the direction from the exponential rate of the Lamperti transform $X$ to the algebraic rate,
for separable self-similar centred Gaussian processes with a nonnegative covariance function and
the event that the path stays nonpositive throughout $[1,r]$ (that is, $t_0=1$). The converse
direction, self-similar processes with almost surely continuous paths that need not be Gaussian,
the event that the path stays nonnegative, and arbitrary $t_0>0$ are derived here. The
equivalence keeps the barrier zero and does not assert that a rate exists.
-/
public theorem persistence_rate [IsProbabilityMeasure P] (H : Ioi (0 : ℝ))
    {Y : Ioi (0 : ℝ) → Ω → ℝ} (hY : SelfSimilar H Y P) (hc : ∀ᵐ ω ∂P, Continuous fun s ↦ Y s ω)
    (t₀ : Ioi (0 : ℝ)) (θ : ℝ) :
    let p := fun L ↦ P.real {ω | ∀ T ∈ Icc (0 : ℝ) L, 0 ≤ toLogTime H Y T ω}
    let Q := fun r ↦ P.real {ω | ∀ s : Ioi (0 : ℝ),
      (s : ℝ) ∈ Icc t₀.val (t₀.val * r) → 0 ≤ Y s ω}
    (∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ L in atTop, p L = exp ((-θ + e L) * L)) ↔
      ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ r in atTop, Q r = r ^ (-θ + e r) := by
  intro p Q
  have he (r : ℝ) (hr : 1 ≤ r) : Q r = p (log r) := by
    have ht : 0 < (t₀ : ℝ) * r := mul_pos t₀.2 (zero_lt_one.trans_le hr)
    let t : Ioi (0 : ℝ) := ⟨t₀.val * r, ht⟩
    have hh : t₀ ≤ t := by change t₀.val ≤ t₀.val * r; exact le_mul_of_one_le_right t₀.2.le hr
    have h := congrArg ENNReal.toReal (persistence H hY hc t₀ t hh)
    have hrat : (t : ℝ) / t₀ = r := (eq_div_iff t₀.2.ne').2 (mul_comm ..) |>.symm
    rw [hrat] at h
    exact h
  constructor
  · rintro ⟨e, hlim, h⟩
    refine ⟨e ∘ log, hlim.comp tendsto_log_atTop, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually h] with r hr hh
    rw [he r hr, hh, rpow_def_of_pos (zero_lt_one.trans_le hr)]; simp [mul_comm]
  · rintro ⟨e, hlim, h⟩
    refine ⟨e ∘ exp, hlim.comp tendsto_exp_atTop, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ), tendsto_exp_atTop.eventually h] with L hL hh
    have h₁ := he (exp L) (one_le_exp_iff.2 hL)
    rw [log_exp] at h₁
    rw [← h₁, hh, rpow_def_of_pos (exp_pos L), log_exp]; simp [mul_comm]

end ProbabilityTheory.Lamperti
