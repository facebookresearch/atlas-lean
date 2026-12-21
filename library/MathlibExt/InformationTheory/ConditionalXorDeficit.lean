/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalEntropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Integral.Prod
public import MathlibExt.InformationTheory.MutualInformation
import MathlibExt.InformationTheory.Pinsker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional XOR contracts entropy deficit quadratically

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–334 (upper endpoint on p. 332); §16.8, Exercise 16.16, p.
343; The lemma states high-entropy contraction for two iid observed binary sources, and the
exercise asks for its proof. Here a global product-of-deficits bound for independent, possibly
different inputs gives the iid result with an explicit threshold. -/

public section

namespace InformationTheory.ConditionalXorDeficit

open Real Finset MeasureTheory

/-- **Missing entropy of a Bernoulli bit.**
For success probability $p\in[0,1]$, subtract its binary Shannon entropy in bits from one.
Mathlib's `binEntropy` uses natural logarithms, so the conversion divides by $\ln 2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–334 (upper endpoint on p. 332); §16.8, Exercise 16.16, p.
343; The lemma measures proximity of conditional entropy to one bit, and the exercise asks for
the high-entropy case. Here an individual Bernoulli deficit is defined by subtracting its
entropy in bits from one, converting natural-log entropy by division by ln 2. -/
@[expose] noncomputable def deficit (p : ℝ) := 1 - binEntropy p / log 2

private lemma d_nonneg (p : ℝ) : 0 ≤ deficit p :=
  sub_nonneg.mpr ((div_le_one (log_pos one_lt_two)).mpr binEntropy_le_log_two)

private lemma xlog (x : ℝ) : x * log (2 * x) = x * log 2 + x * log x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [log_mul (by norm_num) hx]; ring

private lemma upper_term {x : ℝ} (hx : 0 ≤ x) : x * log (2 * x) ≤ x * (2 * x - 1) := by
  rcases hx.eq_or_lt with rfl | hp
  · simp
  · exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) hp.le

/-- **Quadratic bounds in signed bias.**
If a Bernoulli bit has probability $p\in[0,1]$ of one and signed bias $u=1-2p$, then
$u^2/2\le (\ln 2)D(p)\le u^2$ for its missing entropy $D$. The lower bound uses binary
Pinsker at the fair prior and the upper bound uses $\log x\le x-1$ with zero masses omitted.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–334 (upper endpoint on p. 332); §16.8, Exercise 16.16, p.
343; The source's upper-endpoint assertion is for iid observed bits, not a two-sided comparison
for each Bernoulli law. Here the signed bias u=1−2p satisfies u²/2≤(ln 2)D(p)≤u² on the closed
probability interval, with D measured in bits. -/
theorem bias_bounds {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (1 - 2 * p) ^ 2 / 2 ≤ deficit p * log 2 ∧ deficit p * log 2 ≤ (1 - 2 * p) ^ 2 := by
  have hkl : deficit p * log 2 = p * log (2 * p) + (1 - p) * log (2 * (1 - p)) := by
    rw [deficit, sub_mul, div_mul_cancel₀ _ (log_pos one_lt_two).ne',
      binEntropy_eq_negMulLog_add_negMulLog_one_sub, xlog p, xlog (1 - p)]
    simp only [negMulLog]; ring
  rw [hkl]
  have lo := MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc hp.1 hp.2
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [show p / (1 / 2) = 2 * p by ring, show (1 - p) / (1 - 1 / 2) = 2 * (1 - p) by ring] at lo
  exact ⟨by nlinarith only [lo],
    by nlinarith only [upper_term hp.1, upper_term (sub_nonneg.mpr hp.2)]⟩

private noncomputable abbrev mix (p q : ℝ) := p * (1 - q) + (1 - p) * q

private lemma mix_mem {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    mix p q ∈ Set.Icc 0 1 := by
  dsimp [mix]; constructor
  · exact add_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hq.2)) (mul_nonneg (sub_nonneg.mpr hp.2) hq.1)
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2), mul_nonneg hp.1 hq.1]

private lemma d_mix {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    deficit (mix p q) ≤ 4 * log 2 * deficit p * deficit q := by
  have hl := log_pos one_lt_two
  have h₁ := (bias_bounds hp).1
  have h₂ := (bias_bounds hq).1
  have h₃ := (bias_bounds (mix_mem hp hq)).2
  rw [show 1 - 2 * mix p q = (1 - 2 * p) * (1 - 2 * q) by dsimp [mix]; ring, mul_pow] at h₃
  apply (mul_le_mul_iff_left₀ hl).mp
  have hh := mul_le_mul h₁ h₂ (by positivity) (mul_nonneg (d_nonneg p) hl.le)
  nlinarith only [hh, h₃]

/-- **Product bound for independent posterior families.**
For finite index types, nonnegative weights $w_a, v_b$ and $p_a, q_b \in [0,1]$,
$\sum_{a,b} w_a v_b D(p_a(1-q_b)+(1-p_a)q_b) \le 4\ln 2\,(\sum_a w_a D(p_a))(\sum_b v_b D(q_b))$,
where $D$ is `deficit`. The weights need not be normalized; when
$\sum_a w_a = \sum_b v_b = 1$ the two sides are expectations under independent draws.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–334 (upper endpoint on p. 332); §16.8, Exercise 16.16, p.
343; The lemma concerns iid joint laws and its proof uses conditional Bernoulli parameters. Here
arbitrary independent finite posterior families give an upper bound of 4 ln 2 times the product
of the parent deficits, even for unnormalized nonnegative weights. -/
theorem posterior_product {A B : Type*} [Fintype A] [Fintype B] (w p : A → ℝ) (v q : B → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hv : ∀ b, 0 ≤ v b)
    (hp : ∀ a, p a ∈ Set.Icc 0 1) (hq : ∀ b, q b ∈ Set.Icc 0 1) :
    (∑ a, ∑ b, (w a * v b) * deficit (p a * (1 - q b) + (1 - p a) * q b)) ≤
      4 * log 2 * (∑ a, w a * deficit (p a)) * (∑ b, v b * deficit (q b)) := by
  calc _ ≤ ∑ a, ∑ b, w a * v b * (4 * log 2 * deficit (p a) * deficit (q b)) :=
           sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦
             mul_le_mul_of_nonneg_left (d_mix (hp a) (hq b)) (mul_nonneg (hw a) (hv b))
       _ = _ := by
         rw [mul_sum (s := univ) (fun a ↦ w a * deficit (p a)) (4 * log 2), sum_mul]
         apply sum_congr rfl; intro a _
         rw [mul_sum]; apply sum_congr rfl; intro b _; ring

private lemma integrable_def {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {p : X → ℝ} (hm : Measurable p) (hp : ∀ x, p x ∈ Set.Icc 0 1) :
    Integrable (fun x ↦ deficit (p x)) μ := by
  have hd : Continuous deficit := continuous_const.sub (binEntropy_continuous.div_const _)
  apply Integrable.of_bound (hd.measurable.comp hm).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall; intro x
  change ‖deficit (p x)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (d_nonneg _), deficit]
  have hx := div_nonneg (binEntropy_nonneg (hp x).1 (hp x).2) (log_pos one_lt_two).le
  linarith

/-- **Independent posterior laws with arbitrary side spaces.**
For probability measures on two measurable spaces and measurable success probabilities $p,q$
valued in $[0,1]$, integrate the conditional XOR deficit against their product measure.
It is bounded by $4\ln 2$ times the product of the marginal mean deficits. This posterior-law
form allows continuous side observations; it makes no choice of a regular conditional law.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–334 (upper endpoint on p. 332); §16.8, Exercise 16.16, p.
343; The source states a high-entropy conclusion for iid observed bits. Here the product bound
with coefficient 4 ln 2 is integrated over arbitrary independent side probability spaces with
measurable success parameters, without constructing regular conditional laws. -/
theorem posterior_laws {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : X → ℝ) (q : Y → ℝ) (hm : Measurable p) (hn : Measurable q)
    (hp : ∀ x, p x ∈ Set.Icc 0 1) (hq : ∀ y, q y ∈ Set.Icc 0 1) :
    (∫ z, deficit (p z.1 * (1 - q z.2) + (1 - p z.1) * q z.2) ∂μ.prod ν) ≤
      4 * log 2 * (∫ x, deficit (p x) ∂μ) * (∫ y, deficit (q y) ∂ν) := by
  let f (z : X × Y) := mix (p z.1) (q z.2)
  have hmeas : Measurable f := by
    apply Measurable.add
    · exact (hm.comp measurable_fst).mul (measurable_const.sub (hn.comp measurable_snd))
    · exact (measurable_const.sub (hm.comp measurable_fst)).mul (hn.comp measurable_snd)
  have hi := integrable_def (μ.prod ν) hmeas (fun z ↦ mix_mem (hp z.1) (hq z.2))
  have hj := ((integrable_def μ hm hp).const_mul (4 * log 2)).mul_prod (integrable_def ν hn hq)
  calc _ ≤ ∫ z, (4 * log 2 * deficit (p z.1)) * deficit (q z.2) ∂μ.prod ν :=
           integral_mono hi hj (fun z ↦ d_mix (hp z.1) (hq z.2))
       _ = _ := by
         rw [integral_prod_mul (fun x ↦ 4 * log 2 * deficit (p x)) (fun y ↦ deficit (q y)),
           integral_const_mul]

/-- **Law of the observed XOR output.**
Independently draw $(a,u)$ from the finite joint law $P$ and $(b,v)$ from $Q$. Output the
side pair $(a,b)$ together with the Boolean XOR of $u$ and $v$. The two input joint laws
need not coincide; within either joint law its bit may depend arbitrarily on its side value.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–334 (upper endpoint on p. 332); §16.8, Exercise 16.16, p.
343; The lemma conditions the binary sum on both side observations for iid pairs. Here a finite
pushforward law for the observed XOR is constructed from any two independent joint laws, which
need not be identical. -/
@[expose] noncomputable def xorLaw {A B : Type*} (P : PMF (A × Bool)) (Q : PMF (B × Bool)) :
    PMF ((A × B) × Bool) := P.bind (fun x ↦ Q.map (fun y ↦ ((x.1, y.1), xor x.2 y.2)))

/-- **The observed XOR law as a pushforward of the product law.**
For joint laws $P$ on $A\times\mathrm{Bool}$ and $Q$ on $B\times\mathrm{Bool}$, `xorLaw P Q` is
the image of the independent product law `prodJoint P Q` under
$((a,u),(b,v)) \mapsto ((a,b), u \mathbin{\mathrm{xor}} v)$. -/
theorem xorLaw_eq_map_prodJoint {A B : Type*} (P : PMF (A × Bool)) (Q : PMF (B × Bool)) :
    xorLaw P Q = (prodJoint P Q).map (fun z ↦ ((z.1.1, z.2.1), xor z.1.2 z.2.2)) := by
  unfold xorLaw prodJoint
  rw [PMF.map_bind]
  congr 1
  funext x
  rw [PMF.map_comp]
  rfl

variable {A B : Type*} [Fintype A] [Fintype B]

omit [Fintype A] [Fintype B] in
private lemma atom [Finite A] [Finite B] (P : PMF (A × Bool)) (Q : PMF (B × Bool))
    (a : A) (b : B) (t : Bool) :
    ((xorLaw P Q) ((a, b), t)).toReal =
    (P (a, true)).toReal * (Q (b, !t)).toReal + (P (a, false)).toReal * (Q (b, t)).toReal := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  have hmap (a' : A) (u : Bool) :
      (Q.map (fun y ↦ ((a', y.1), xor u y.2))) ((a, b), t) =
        if a = a' then Q (b, xor u t) else 0 := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    by_cases h : a = a' <;> cases u <;> cases t <;> simp [h]
  rw [xorLaw, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hmap]
  rw [sum_eq_single a]
  · simp only [ite_true, eq_self, Bool.true_xor, Bool.false_xor]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (P.apply_ne_top _) (Q.apply_ne_top _))
      (ENNReal.mul_ne_top (P.apply_ne_top _) (Q.apply_ne_top _))]
    simp only [ENNReal.toReal_mul]
  · intro j _ hj; simp [Ne.symm hj]
  · simp

private noncomputable abbrev wt (P : PMF (A × Bool)) (a : A) := ((P.map Prod.fst) a).toReal
private noncomputable abbrev post (P : PMF (A × Bool)) (a : A) := (P (a, true)).toReal / wt P a

omit [Fintype A] in
private lemma parts [Finite A] (P : PMF (A × Bool)) (a : A) :
    post P a ∈ Set.Icc 0 1 ∧ (P (a, true)).toReal = wt P a * post P a ∧
      (P (a, false)).toReal = wt P a * (1 - post P a) := by
  have hh := PMF.toReal_map_fst_apply P a
  rw [Fintype.sum_bool] at hh
  change wt P a = _ at hh
  have h₁ : 0 ≤ (P (a, true)).toReal := ENNReal.toReal_nonneg
  have h₂ : 0 ≤ (P (a, false)).toReal := ENNReal.toReal_nonneg
  rcases (ENNReal.toReal_nonneg : 0 ≤ wt P a).eq_or_lt with h | h
  · simp only [post, ← h, div_zero, zero_mul]
    exact ⟨⟨le_rfl, zero_le_one⟩, by linarith, by linarith⟩
  · have he : wt P a * post P a = (P (a, true)).toReal := by dsimp [post]; field_simp
    exact ⟨⟨div_nonneg h₁ h.le, (div_le_one h).mpr (by linarith)⟩, he.symm, by linarith⟩

private lemma deficit_factors (P : PMF (A × Bool)) (w p : A → ℝ)
    (ht : ∀ a, (P (a, true)).toReal = w a * p a)
    (hf : ∀ a, (P (a, false)).toReal = w a * (1 - p a)) :
    1 - finiteConditionalEntropy P = ∑ a, w a * deficit (p a) := by
  have hw (a) : ((P.map Prod.fst) a).toReal = w a := by
    rw [PMF.toReal_map_fst_apply, Fintype.sum_bool, ht, hf]; ring
  have hnorm : ∑ a, w a = 1 := by
    calc _ = ∑ a, ((P.map Prod.fst) a).toReal := sum_congr rfl (fun a _ ↦ (hw a).symm)
         _ = 1 := by rw [← ENNReal.toReal_sum (fun a _ ↦ (P.map Prod.fst).apply_ne_top a),
           ← tsum_fintype (L := .unconditional A), (P.map Prod.fst).tsum_coe, ENNReal.toReal_one]
  have term (a) :
      -(∑ t, (P (a, t)).toReal * logb 2 ((P (a, t)).toReal / ((P.map Prod.fst) a).toReal)) =
      w a * (binEntropy (p a) / log 2) := by
    rw [Fintype.sum_bool, ht, hf, hw, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    by_cases h : w a = 0
    · simp [h]
    · rw [mul_div_cancel_left₀ _ h, mul_div_cancel_left₀ _ h]; simp only [logb, negMulLog]; ring
  have hH : finiteConditionalEntropy P = ∑ a, w a * (binEntropy (p a) / log 2) := by
    rw [finiteConditionalEntropy, ← sum_neg_distrib]; exact sum_congr rfl (fun a _ ↦ term a)
  rw [hH, ← hnorm]; simp only [deficit, mul_sub, mul_one, sum_sub_distrib]

/-- **Parent deficit from its actual conditional probabilities.**
For a finite joint law of a side value and a bit, average $D$ at the posterior probability
of true against the actual side marginal. The result is exactly one minus the conditional
Shannon entropy in bits, including zero-mass observations via zero weights.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–334 (upper endpoint on p. 332); §16.8, Exercise 16.16, p.
343; The book's proof averages the binary posterior entropies over side observations. Here this
yields an exact finite formula for the deficit of conditional entropy in bits, assigning zero
weight to zero-mass observations. -/
theorem parent_average (P : PMF (A × Bool)) :
    1 - finiteConditionalEntropy P = ∑ a, ((P.map Prod.fst) a).toReal *
      deficit ((P (a, true)).toReal / ((P.map Prod.fst) a).toReal) :=
  deficit_factors P (wt P) (post P) (fun a ↦ (parts P a).2.1) (fun a ↦ (parts P a).2.2)

/-- **Conditional XOR law as an average over posteriors.**
For arbitrary finite joint bit laws $P$ and $Q$, sample their pairs independently. At each
observed pair of side values use their marginal masses and the posterior probabilities of
one. The XOR conditional deficit is exactly the average of the Bernoulli XOR deficits with
these product weights. A posterior ratio at zero marginal mass is totalized to zero, and
that term has weight zero; no positive-mass hypothesis is imposed on all side values.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–334 (upper endpoint on p. 332); §16.8, Exercise 16.16, p.
343; The book analyzes the conditional binary sum of iid observed pairs. Here an exact posterior
average for the XOR of two independent finite laws uses the product of their side marginals and
also handles zero-mass side values. -/
theorem joint_average (P : PMF (A × Bool)) (Q : PMF (B × Bool)) :
    let w a := ((P.map Prod.fst) a).toReal
    let v b := ((Q.map Prod.fst) b).toReal
    let p a := (P (a, true)).toReal / w a
    let q b := (Q (b, true)).toReal / v b
    1 - finiteConditionalEntropy (xorLaw P Q) =
      ∑ a, ∑ b, w a * v b * deficit (p a * (1 - q b) + (1 - p a) * q b) := by
  intro w v p q
  let W (ab : A × B) := w ab.1 * v ab.2
  let K (ab : A × B) := mix (p ab.1) (q ab.2)
  have h (a b t) := atom P Q a b t
  rw [← Fintype.sum_prod_type (fun ab ↦ W ab * deficit (K ab))]
  apply deficit_factors
  · rintro ⟨a, b⟩; rw [h]; simp only [Bool.not_true]
    rw [(parts P a).2.1, (parts P a).2.2, (parts Q b).2.1, (parts Q b).2.2]
    change _ = (wt P a * wt Q b) * mix (post P a) (post Q b); dsimp only [mix]; ring
  · rintro ⟨a, b⟩; rw [h]; simp only [Bool.not_false]
    rw [(parts P a).2.1, (parts P a).2.2, (parts Q b).2.1, (parts Q b).2.2]
    change _ = (wt P a * wt Q b) * (1 - mix (post P a) (post Q b)); dsimp only [mix]; ring

/-- **Product bound for actual finite joint laws.**
For independent draws from arbitrary laws of $(A,U)$ and $(B,V)$, with finite side spaces
and Boolean bits, the deficit of $H(U\mathbin{\mathrm{xor}}V\mid A,B)$ in bits is at most
$4\ln 2$ times the product of the two parent conditional deficits. In particular, sampling
twice from one joint law gives a quadratic bound with no hypothesis on its posterior family.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–334 (upper endpoint on p. 332); §16.8, Exercise 16.16, p.
343; The lemma states an upper-endpoint contraction for iid pairs and Exercise 16.16 asks for
the proof. Here for arbitrary independent finite observed-bit laws the XOR deficit is at most 4
ln 2 times the product of the parent deficits, a global strengthening rather than a stated
source constant. -/
theorem joint_product (P : PMF (A × Bool)) (Q : PMF (B × Bool)) :
    1 - finiteConditionalEntropy (xorLaw P Q) ≤ 4 * log 2 * (1 - finiteConditionalEntropy P)*
      (1 - finiteConditionalEntropy Q) := by
  rw [joint_average, parent_average P, parent_average Q]
  exact posterior_product _ _ _ _ (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun a ↦ (parts P a).1) (fun b ↦ (parts Q b).1)

/-- **High-entropy suction for iid observed bits.**
Draw $(A,U)$ and $(B,V)$ independently from the same finite joint law. For any $c>0$, if
the parent conditional entropy in bits is at least $1-1/(4c\ln 2)$, then the conditional
entropy of the XOR given both observations is at least $1-(1-H(U\mid A))/c$. This concerns
only the high-entropy clause, not the corresponding low-entropy amplification.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–334 (upper endpoint on p. 332); §16.8, Exercise 16.16, p.
343; The lemma states that sufficiently high parent entropy in the iid case contracts its
deficit by any prescribed factor 1/c, and the exercise asks for that clause. Here for c>0 the
explicit sufficient parent-entropy threshold is 1−1/(4c ln 2) bits; no low-entropy clause is
proved. -/
theorem iid_suction (P : PMF (A × Bool)) {c : ℝ} (hc : 0 < c)
    (h : 1 - 1 / (4 * log 2 * c) ≤ finiteConditionalEntropy P) :
    1 - (1 - finiteConditionalEntropy P) / c ≤ finiteConditionalEntropy (xorLaw P P) := by
  let d := 1 - finiteConditionalEntropy P
  have hn : 0 ≤ d := by
    rw [show d = _ from deficit_factors P (wt P) (post P) (fun a ↦ (parts P a).2.1)
      (fun a ↦ (parts P a).2.2)]
    exact sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (d_nonneg _)
  have hpos : 0 < 4 * log 2 * c := by have := log_pos one_lt_two; positivity
  have hd : d ≤ 1 / (4 * log 2 * c) := by dsimp [d]; linarith
  have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hpos).mp hd) hn
  have hsq : 4 * log 2 * d * d ≤ d / c := (le_div_iff₀ hc).mpr (by nlinarith only [hh])
  exact sub_le_comm.mp ((joint_product P P).trans hsq)

end InformationTheory.ConditionalXorDeficit
