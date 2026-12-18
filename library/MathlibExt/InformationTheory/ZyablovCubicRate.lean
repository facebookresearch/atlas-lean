/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import MathlibExt.InformationTheory.Pinsker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cubic scale of the binary Zyablov rate expression

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.2, Theorem 10.2.1, pp. 190–192, and §10.5, Exercise 10.3, p.
196, supply the code-rate setting and ask for the binary cubic lower rate. Here the two-sided
cubic bounds and the slack limit concern the analytic objective only; no code is constructed.
-/

public section

namespace InformationTheory.Zyablov

open Real Set

/-- **Binary inner rate.** At a candidate inner distance $x$ on the increasing entropy branch
$0<x<1/2$, take $1-H_2(x)$. Here `Real.binEntropy` is in nats; division by $\ln 2$ gives bits.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.2, Theorem 10.2.1, pp. 190–192 (binary distance
parametrization). -/
@[expose] noncomputable def innerRate (x : ℝ) : ℝ := 1 - binEntropy x / log 2

/-- **Binary rate at one parameter choice.** For target distance $\delta\ge0$, slack $s\ge0$,
and $\delta+s<x<1/2$, the outer rate is $1-\delta/(x-s)$. Multiply this by the binary inner
rate at $x$. No code or algorithm is part of this real-valued expression.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.2, Theorem 10.2.1, pp. 190–192 (rate objective only). -/
@[expose] noncomputable def rateAt (δ s x : ℝ) : ℝ := innerRate x * (1 - δ / (x - s))

/-- **Optimized objective with fixed slack.** For $\delta,s\ge0$ and $\delta+s<1/2$, take
the supremum of `rateAt` over $\delta+s<x<1/2$. Using the open interval enforces positive
inner and outer rates; this supremum does not presume a maximizing choice exists.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.2, Theorem 10.2.1, pp. 190–192 (supremum form of the binary
expression). -/
@[expose] noncomputable def optimizedRate (δ s : ℝ) : ℝ :=
  sSup (rateAt δ s '' Ioo (δ + s) (1 / 2))

private lemma inner_scale {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    2 * (1 / 2 - x) ^ 2 ≤ log 2 * innerRate x ∧
    log 2 * innerRate x ≤ 4 * (1 / 2 - x) ^ 2 := by
  have hy : 0 < 1 - x := by linarith
  have he : log 2 * innerRate x = x * log (2 * x) + (1 - x) * log (2 * (1 - x)) := by
    rw [innerRate, mul_sub, mul_one, mul_comm (log 2), div_mul_cancel₀ _ (log_pos one_lt_two).ne',
      binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      log_mul (by norm_num) hx.ne', log_mul (by norm_num) hy.ne']
    simp only [negMulLog]; ring
  rw [he]
  constructor
  · have h := MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc hx.le hx'.le
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    norm_num at h
    convert h using 1 <;> ring_nf
  · have h₁ := log_le_sub_one_of_pos (by linarith : 0 < 2 * x)
    have h₂ := log_le_sub_one_of_pos (by linarith : 0 < 2 * (1 - x))
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hx.le, mul_le_mul_of_nonneg_left h₂ hy.le]

private lemma inner_branch {δ s x : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hx : δ + s < x)
    (ht : x < 1 / 2) : 0 < innerRate x ∧ innerRate x < innerRate (δ + s) := by
  have h := binEntropy_strictMonoOn (show δ + s ∈ Icc 0 2⁻¹ by constructor <;> linarith)
    (show x ∈ Icc 0 2⁻¹ by constructor <;> linarith) hx
  have htop := binEntropy_strictMonoOn (show x ∈ Icc 0 2⁻¹ by constructor <;> linarith)
    (show (2⁻¹ : ℝ) ∈ Icc 0 2⁻¹ by constructor <;> norm_num) (by linarith : x < 2⁻¹)
  rw [binEntropy_two_inv] at htop
  exact ⟨sub_pos.mpr ((div_lt_one (log_pos one_lt_two)).mpr htop),
    sub_lt_sub_left (div_lt_div_of_pos_right h (log_pos one_lt_two)) _⟩

/-- **Positive-slack cubic witness.** Write $\delta=1/2-\gamma$, with $0<\gamma\le1/2$.
Choose $x=1/2-\gamma/2$. Every slack $0<s\le\gamma/4$ gives an admissible $x$ and an inner
rate strictly between zero and $1-H_2(\delta+s)$. The product of inner and outer rates is
at least $\gamma^3/4$; in particular one can take the positive slack $s=\gamma/4$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.2, Theorem 10.2.1, pp. 190–192, and §10.5, Exercise 10.3, p.
196, give the rate formula and ask for a positive constant in a cubic lower bound. The
particular witness $x=1/2-\gamma/2$, slack range $0<s\le\gamma/4$, and lower constant $1/4$ are
verified here, not a code construction. -/
theorem cubic_witness {γ s : ℝ} (hγ : 0 < γ) (hg : γ ≤ 1 / 2) (hs : 0 < s) (hs' : s ≤ γ / 4) :
    let δ := 1 / 2 - γ
    let x := 1 / 2 - γ / 2
    x ∈ Ioo (δ + s) (1 / 2) ∧ 0 < innerRate x ∧ innerRate x < innerRate (δ + s) ∧
      γ ^ 3 / 4 ≤ rateAt δ s x := by
  intro δ x
  have hd : 0 ≤ δ := by dsimp [δ]; linarith
  have hm : x ∈ Ioo (δ + s) (1 / 2) := by dsimp [x, δ]; constructor <;> linarith
  have hx : 0 < x := by linarith [hm.1]
  obtain ⟨hi, hj⟩ := inner_branch hd hs.le hm.1 hm.2
  refine ⟨hm, hi, hj, ?_⟩
  have hI := (inner_scale hx (by linarith [hm.2])).1
  have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hinner : γ ^ 2 / 2 ≤ innerRate x := by
    rw [show 1 / 2 - x = γ / 2 by dsimp [x]; ring] at hI
    nlinarith only [hI, mul_le_mul_of_nonneg_right hlog hi.le]
  have hden : 0 < x - s := by linarith [hm.1]
  have hout : γ / 2 ≤ 1 - δ / (x - s) := by
    rw [le_sub_comm, div_le_iff₀ hden]
    dsimp [δ, x]
    nlinarith only [hs', sq_nonneg γ, mul_nonneg hγ.le hs.le]
  calc γ ^ 3 / 4 = (γ ^ 2 / 2) * (γ / 2) := by ring
       _ ≤ rateAt δ s x := mul_le_mul hinner hout (by positivity) hi.le

/-- **Existence of admissible positive parameters.** For each $0<\gamma\le1/2$ there are a
positive distance slack $s$ and a positive inner distance $x<1/2$ with $1/2-\gamma+s<x$.
The inner rate at $x$ lies in the open interval prescribed by the binary Zyablov formula, the
outer rate is positive, and their product is at least $\gamma^3/4$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.2, Theorem 10.2.1, pp. 190–192, and §10.5, Exercise 10.3, p.
196, give the formula and ask for explicit binary codes of rate $\Omega(\gamma^3)$. Here the
existence statement is about positive parameters yielding the specific objective bound
$\gamma^3/4$, not existence of codes. -/
theorem exists_cubic_parameters {γ : ℝ} (hγ : 0 < γ) (hg : γ ≤ 1 / 2) :
    let δ := 1 / 2 - γ
    ∃ x s : ℝ, 0 < x ∧ 0 < s ∧ x ∈ Ioo (δ + s) (1 / 2) ∧
      innerRate x ∈ Ioo 0 (innerRate (δ + s)) ∧ 0 < 1 - δ / (x - s) ∧ γ ^ 3 / 4 ≤ rateAt δ s x := by
  intro δ
  obtain ⟨hx, hi, hj, h⟩ := cubic_witness hγ hg (s := γ / 4) (by positivity) le_rfl
  refine ⟨1 / 2 - γ / 2, γ / 4, by linarith, by positivity, hx, ⟨hi, hj⟩, ?_, h⟩
  apply sub_pos.mpr ((div_lt_one (by linarith)).mpr ?_)
  dsimp [δ]; linarith

/-- **Cubic ceiling for every parameter choice.** For $0<\gamma\le1/2$, set
$\delta=1/2-\gamma$. If $s\ge0$ and $\delta+s<x<1/2$, the binary rate expression is at most
$8\gamma^3/\ln 2$. The assertion concerns this expression, not the rates of all binary codes.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.2, pp. 190–192 and Exercise 10.3, p. 196 (objective analyzed;
the upper estimate is additional). -/
theorem rateAt_le_cubic {γ s x : ℝ} (hγ : 0 < γ) (hg : γ ≤ 1 / 2) (hs : 0 ≤ s)
    (hx : 1 / 2 - γ + s < x) (hx' : x < 1 / 2) : rateAt (1 / 2 - γ) s x ≤ 8 * γ ^ 3 / log 2 := by
  have hd : 0 ≤ 1 / 2 - γ := by linarith
  have hden : 0 < x - s := by linarith
  have hx0 : 0 < x := by linarith
  have hxg : (1 / 2 - x) ^ 2 ≤ γ ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have hI := (inner_scale hx0 (by linarith)).2
  have hi : innerRate x ≤ 4 * γ ^ 2 / log 2 := by
    rw [le_div_iff₀ (log_pos one_lt_two)]; nlinarith
  have hout : 1 - (1 / 2 - γ) / (x - s) ≤ 2 * γ := by
    rw [sub_le_comm, le_div_iff₀ hden]
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith : x - s ≤ 1 / 2) hd]
  have hpos : 0 ≤ 1 - (1 / 2 - γ) / (x - s) := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
  calc
    rateAt (1 / 2 - γ) s x ≤ (4 * γ ^ 2 / log 2) * (2 * γ) :=
      mul_le_mul hi hout hpos (by positivity)
    _ = _ := by ring

/-- **Two-sided bounds for the optimized rate.** For any gap $0<\gamma\le1/2$ and any fixed
slack $0<s\le\gamma/4$, optimize over admissible inner distances at target $1/2-\gamma$.
The resulting supremum lies between $\gamma^3/4$ and $8\gamma^3/\ln 2$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.2, Theorem 10.2.1, pp. 190–192, and Exercise 10.3, p. 196
(cubic lower order; the upper bound is for the objective only). -/
theorem optimized_cubic_bounds {γ s : ℝ} (hγ : 0 < γ) (hg : γ ≤ 1 / 2)
    (hs : 0 < s) (hs' : s ≤ γ / 4) :
    γ ^ 3 / 4 ≤ optimizedRate (1 / 2 - γ) s ∧ optimizedRate (1 / 2 - γ) s ≤ 8 * γ ^ 3 / log 2 := by
  obtain ⟨hm, _, _, hl⟩ := cubic_witness hγ hg hs hs'
  let S := rateAt (1 / 2 - γ) s '' Ioo (1 / 2 - γ + s) (1 / 2)
  have hu : ∀ y ∈ S, y ≤ 8 * γ ^ 3 / log 2 := by
    rintro _ ⟨x, hx, rfl⟩; exact rateAt_le_cubic hγ hg hs.le hx.1 hx.2
  have hmem : rateAt (1 / 2 - γ) s (1 / 2 - γ / 2) ∈ S := ⟨_, hm, rfl⟩
  exact ⟨hl.trans (le_csSup ⟨_, hu⟩ hmem), csSup_le ⟨_, hmem⟩ hu⟩

open Filter Topology

/-- **Vanishing-slack objective.** For a binary distance $\delta=1/2-\gamma$ with
$0<\gamma\le1/2$, the optimized positive-slack expressions converge to the zero-slack
supremum. For a fixed admissible $x$, shrinking the slack preserves admissibility eventually;
no optimizer at the limit is required.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.2, pp. 190–192, displays a limit as slack tends to zero in the
Zyablov rate bound. The convergence of the open-interval suprema to the zero-slack supremum
without an optimizer is proved here. -/
theorem tendsto_optimizedRate_zero {γ : ℝ} (hγ : 0 < γ) (hg : γ ≤ 1 / 2) :
    Tendsto (optimizedRate (1 / 2 - γ)) (𝓝[>] 0) (𝓝 (optimizedRate (1 / 2 - γ) 0)) := by
  let δ := 1 / 2 - γ
  let S (s : ℝ) := rateAt δ s '' Ioo (δ + s) (1 / 2)
  change Tendsto (fun s ↦ sSup (S s)) _ (𝓝 (sSup (S 0)))
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have bb {s : ℝ} (hs : 0 ≤ s) : BddAbove (S s) := by
    refine ⟨8 * γ ^ 3 / log 2, ?_⟩
    rintro y ⟨x, hx, rfl⟩; exact rateAt_le_cubic hγ hg hs hx.1 hx.2
  have ne {s : ℝ} (hs : s < γ) : (S s).Nonempty := by
    have hx : (δ + s + 1 / 2) / 2 ∈ Ioo (δ + s) (1 / 2) := by dsimp [δ]; constructor <;> linarith
    exact ⟨_, _, hx, rfl⟩
  have pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨_, ⟨x, hx, rfl⟩, hbx⟩ := exists_lt_of_lt_csSup (ne hγ) hb
    have hd : 0 < x - δ := by linarith [hx.1]
    have hx0 : x - 0 ≠ 0 := by linarith
    have hc : ContinuousAt (fun s ↦ rateAt δ s x) 0 := by unfold rateAt; fun_prop
    filter_upwards [pos, (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds,
      (hc.tendsto.eventually_const_lt hbx).filter_mono nhdsWithin_le_nhds] with s hs hsmall hval
    exact lt_csSup_of_lt (bb hs.le) ⟨x, ⟨by linarith, hx.2⟩, rfl⟩ hval
  · intro b hb
    filter_upwards [pos, (eventually_lt_nhds hγ).filter_mono nhdsWithin_le_nhds] with s hs hsmall
    apply lt_of_le_of_lt (csSup_le (ne hsmall) ?_) hb
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : δ + 0 < x := by linarith [hx.1]
    have hi := (inner_branch hδ hs.le hx.1 hx.2).1
    apply le_trans _ (le_csSup (bb le_rfl) ⟨x, ⟨hx0, hx.2⟩, rfl⟩)
    apply mul_le_mul_of_nonneg_left _ hi.le
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left hδ (by linarith [hx.1]) (by linarith)

/-- **Cubic bounds at the slack limit.** For $0<\gamma\le1/2$, the zero-slack supremum at
$\delta=1/2-\gamma$ is bounded below by $\gamma^3/4$ and above by $8\gamma^3/\ln 2$.
The same bounds apply to the right-hand limit of the optimized positive-slack objectives.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.2, Theorem 10.2.1, pp. 190–192, and Exercise 10.3, p. 196
(rate-expression lower bound; the matching upper order is additional). -/
theorem limit_cubic_bounds {γ : ℝ} (hγ : 0 < γ) (hg : γ ≤ 1 / 2) :
    γ ^ 3 / 4 ≤ optimizedRate (1 / 2 - γ) 0 ∧ optimizedRate (1 / 2 - γ) 0 ≤ 8 * γ ^ 3 / log 2 := by
  have h := tendsto_optimizedRate_zero hγ hg
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, γ ^ 3 / 4 ≤ optimizedRate (1 / 2 - γ) s ∧
      optimizedRate (1 / 2 - γ) s ≤ 8 * γ ^ 3 / log 2 := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      (eventually_lt_nhds (by linarith : 0 < γ / 4)).filter_mono nhdsWithin_le_nhds] with s hs ht
    exact optimized_cubic_bounds hγ hg hs ht.le
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds h (he.mono fun _ v ↦ v.1),
    le_of_tendsto_of_tendsto h tendsto_const_nhds (he.mono fun _ v ↦ v.2)⟩

end InformationTheory.Zyablov
