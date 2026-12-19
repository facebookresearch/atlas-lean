/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import MathlibExt.InformationTheory.InformationMeasures
public import MathlibExt.InformationTheory.MutualInformation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Near doubling of small conditional bit entropy

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–334, gives near-doubling below some positive
conditional-entropy threshold for iid bit/side pairs. Here only that low-entropy clause is
proved, for finite posterior models with an explicit sufficient threshold in bits. -/

public section

namespace InformationTheory.ConditionalXorSmallEntropy

open Real Finset

private noncomputable abbrev xprob (p q : ℝ) := p + q - 2 * p * q
private noncomputable abbrev minority (p : ℝ) := min p (1 - p)

private lemma fold_mem {p : ℝ} (hp : p ∈ Set.Icc 0 1) : minority p ∈ Set.Icc 0 (1 / 2) := by
  constructor
  · exact le_min hp.1 (sub_nonneg.mpr hp.2)
  · by_cases h : p ≤ 1 / 2
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)

private lemma fold_entropy (p : ℝ) : binEntropy (minority p) = binEntropy p := by
  rcases le_total p (1 - p) with h | h <;> simp [minority, h]

private lemma flip_left (p q : ℝ) : binEntropy (xprob (1 - p) q) = binEntropy (xprob p q) := by
  rw [show xprob (1 - p) q = 1 - xprob p q by dsimp [xprob]; ring, binEntropy_one_sub]

private lemma fold_xor (p q : ℝ) :
    binEntropy (xprob (minority p) (minority q)) = binEntropy (xprob p q) := by
  have flip (a b : ℝ) : binEntropy (xprob a (1 - b)) = binEntropy (xprob a b) := by
    rw [show xprob a (1 - b) = 1 - xprob a b by dsimp [xprob]; ring, binEntropy_one_sub]
  rcases le_total p (1 - p) with h | h <;> rcases le_total q (1 - q) with g | g <;>
    simp [minority, h, g, flip_left, flip]

private lemma xor_bounds {p q : ℝ} (hp : p ∈ Set.Icc 0 (1 / 2)) (hq : q ∈ Set.Icc 0 (1 / 2)) :
    p ≤ xprob p q ∧ q ≤ xprob p q ∧ xprob p q ≤ 1 / 2 := by
  have ha : 0 ≤ 1 - 2 * p := by linarith [hp.2]
  have hb : 0 ≤ 1 - 2 * q := by linarith [hq.2]
  dsimp [xprob]
  exact ⟨by nlinarith only [mul_nonneg hq.1 ha], by nlinarith only [mul_nonneg hp.1 hb],
    by nlinarith only [mul_nonneg ha hb]⟩

private lemma neg_log_le {x : ℝ} (hx : 0 ≤ x) : -x * log x ≤ 1 - x := by
  rcases hx.eq_or_lt with rfl | h
  · norm_num
  · have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr h)) h.le
    rw [log_inv] at hh
    have he : x * x⁻¹ = 1 := mul_inv_cancel₀ h.ne'
    nlinarith only [hh, he]

private lemma compare_log {p x : ℝ} (hp : 0 ≤ p) (hx : 0 < x) :
    -p * log p ≤ -p * log x + x - p := by
  rcases hp.eq_or_lt with rfl | h
  · simp [hx.le]
  · have hh := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hx h)) h.le
    rw [log_div hx.ne' h.ne'] at hh
    have he : x / p * p = x := div_mul_cancel₀ _ h.ne'
    nlinarith only [hh, he]

private lemma low_linear {p q : ℝ} (hp : p ∈ Set.Icc 0 (1 / 2)) (hq : q ∈ Set.Icc 0 (1 / 2)) :
    binEntropy p + binEntropy q - binEntropy (xprob p q) ≤ 4 * (p + q) := by
  obtain ⟨hpx, hqx, hhalf⟩ := xor_bounds hp hq
  let x := xprob p q
  rcases (hp.1.trans hpx).eq_or_lt with hzero | hx
  · have h₁ := le_antisymm (hpx.trans hzero.ge) hp.1
    have h₂ := le_antisymm (hqx.trans hzero.ge) hq.1
    simp [h₁, h₂, xprob]
  · have hpart (a : ℝ) (ha : a ∈ Set.Icc 0 (1 / 2)) : binEntropy a ≤ -a * log x + x := by
      rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [negMulLog]
      linarith [compare_log ha.1 hx, neg_log_le (show 0 ≤ 1 - a by linarith [ha.2])]
    have hlow : -x * log x ≤ binEntropy x := by
      rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      exact le_add_of_nonneg_right
        (negMulLog_nonneg (by linarith [hhalf] : 0 ≤ 1 - x) (by linarith))
    have hlog : 0 ≤ -log x := neg_nonneg.mpr (log_nonpos hx.le (by linarith [hhalf]))
    have hpl : p * (-log x) ≤ 1 := (mul_le_mul_of_nonneg_right hpx hlog).trans (by
      linarith [neg_log_le hx.le])
    have hcross := mul_le_mul_of_nonneg_left hpl hq.1
    have hxl : x ≤ p + q := by dsimp [x, xprob]; nlinarith only [mul_nonneg hp.1 hq.1]
    have he : x * log x = (p + q - 2 * p * q) * log x := rfl
    change binEntropy p + binEntropy q - binEntropy x ≤ _
    nlinarith only [hpart p hp, hpart q hq, hlow, hcross, hxl, he, hp.1]

private noncomputable abbrev cutoff (c : ℝ) := min (1 / 2) (exp (-16 * c))

private lemma cutoff_mem (c : ℝ) : cutoff c ∈ Set.Ioc 0 (1 / 2) :=
  ⟨lt_min (by norm_num) (exp_pos _), min_le_left ..⟩

private lemma small_cost {p c : ℝ} (hp : p ∈ Set.Icc 0 (cutoff c)) :
    16 * c * p ≤ binEntropy p := by
  rcases hp.1.eq_or_lt with rfl | h
  · simp
  · have hh := log_le_log h (hp.2.trans (min_le_right ..))
    rw [log_exp] at hh
    have hle := mul_le_mul_of_nonneg_left hh h.le
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hl := negMulLog_nonneg (show 0 ≤ 1 - p by linarith [hp.2, (cutoff_mem c).2])
      (show 1 - p ≤ 1 by linarith)
    simp only [negMulLog] at *; nlinarith

private lemma local_loss {p q c : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 < c) :
    binEntropy p + binEntropy q - binEntropy (xprob p q) ≤
    (binEntropy p + binEntropy q) / (4 * c) +
      binEntropy p * binEntropy q / binEntropy (cutoff c) := by
  let a := minority p
  let b := minority q
  have ha := fold_mem hp
  have hb := fold_mem hq
  rw [← fold_entropy p, ← fold_entropy q, ← fold_xor p q]
  change binEntropy a + binEntropy b - binEntropy (xprob a b) ≤ _
  have ht := cutoff_mem c
  have hpos := binEntropy_pos ht.1 (by linarith [ht.2])
  have h₁ : 0 ≤ binEntropy a := binEntropy_nonneg ha.1 (by linarith [ha.2])
  have h₂ : 0 ≤ binEntropy b := binEntropy_nonneg hb.1 (by linarith [hb.2])
  have hsum : 0 ≤ (binEntropy a + binEntropy b) / (4 * c) := by positivity
  obtain ⟨hx, hy, hz⟩ := xor_bounds ha hb
  have mono := binEntropy_strictMonoOn.monotoneOn
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at mono
  have hab : xprob a b ∈ Set.Icc 0 (1 / 2) := ⟨ha.1.trans hx, hz⟩
  by_cases h : a ≤ cutoff c ∧ b ≤ cutoff c
  · have hlin := low_linear ha hb
    have hle : 4 * (a + b) ≤ (binEntropy a + binEntropy b) / (4 * c) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [small_cost ⟨ha.1, h.1⟩, small_cost ⟨hb.1, h.2⟩]
    exact (hlin.trans hle).trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg h₁ h₂) hpos.le))
  · push Not at h
    by_cases h' : a ≤ cutoff c
    · have H := mono ⟨ht.1.le, ht.2⟩ hb (h h').le
      have hle : binEntropy a ≤ binEntropy a * binEntropy b / binEntropy (cutoff c) :=
        (le_div_iff₀ hpos).mpr (mul_le_mul_of_nonneg_left H h₁)
      linarith [mono hb hab hy]
    · have H := mono ⟨ht.1.le, ht.2⟩ ha (le_of_not_ge h')
      have hle : binEntropy b ≤ binEntropy a * binEntropy b / binEntropy (cutoff c) := by
        apply (le_div_iff₀ hpos).mpr; rw [mul_comm (binEntropy b)]
        exact mul_le_mul_of_nonneg_right H h₂
      linarith [mono ha hab hx]

/-- **Loss bound for a pair of arbitrary posterior bits.**
Fix $c>0$ and $s=\min(1/2,\exp(-16c))$. For success probabilities $p,q\in[0,1]$, write
$h$ for binary entropy in nats. The shortfall of the independent XOR from $h(p)+h(q)$ is
bounded by $(h(p)+h(q))/(4c)+h(p)h(q)/h(s)$. The product term handles pairs where at least
one folded probability exceeds $s$; neither input needs to lie on the increasing branch.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Proof of Lemma 16.5.11(2), pp. 332–334, averages over conditional bit laws. Here a
pointwise loss envelope for arbitrary p,q∈[0,1] uses entropy in nats, s=min(1/2,exp(−16c)) and a
product term; this is a supporting estimate, not the lemma’s statement. -/
theorem loss_envelope {p q c : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 < c) :
    binEntropy p + binEntropy q - binEntropy (p + q - 2 * p * q) ≤
      (binEntropy p + binEntropy q) / (4 * c) +
        binEntropy p * binEntropy q / binEntropy (min (1 / 2) (exp (-16 * c))) :=
  local_loss hp hq hc

private lemma sum_mass {A : Type*} [Fintype A] (μ : PMF A) : ∑ a, μ a = 1 := by
  rw [← tsum_fintype (L := .unconditional A), μ.tsum_coe]

private lemma sum_real {A : Type*} [Fintype A] (μ : PMF A) : ∑ a, (μ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ μ.apply_ne_top a), sum_mass, ENNReal.toReal_one]

/-- **Joint law specified by finite posterior rows.**
Draw a side value $a$ from $\mu$ and then an output from the row $K_a$. This defines a joint
PMF on the product, even if some rows have zero marginal weight. Rows at unobserved side
values do not contribute to its conditional entropy.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11 and proof, pp. 331–332: the side observation indexes conditional bit
probabilities. Here a marginal and a finite posterior kernel specify a joint law, allowing
arbitrary unused rows at zero-mass observations. -/
@[expose] noncomputable def observed {A B : Type*} [Fintype A] [Fintype B] (μ : PMF A)
    (K : A → PMF B) : PMF (A × B) := PMF.ofFintype (fun x ↦ μ x.1 * K x.1 x.2) (by
  rw [Fintype.sum_prod_type]; simp only [← mul_sum, sum_mass, mul_one])

/-- **Entropy of the prescribed posterior rows.**
For a finite side law $\mu$ and finite conditional PMFs $K_a$, the conditional entropy of
their joint law, in bits, equals the marginally weighted mean of the row entropies.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Proof of Lemma 16.5.11, p. 332: conditional bit entropy is the side-weighted mean of
binary entropies. Here the averaging identity is proved for the specified finite posterior PMFs
and is stated in bits. -/
theorem entropy_observed {A B : Type*} [Fintype A] [Fintype B] (μ : PMF A) (K : A → PMF B) :
    finiteConditionalEntropy (observed μ K) = ∑ a, (μ a).toReal * shannonEntropy (K a) := by
  have hm : (observed μ K).map Prod.fst = μ := by
    ext a; rw [PMF.map_fst_apply]
    simp only [observed, PMF.ofFintype_apply, ← mul_sum, sum_mass, mul_one]
  rw [finiteConditionalEntropy, hm, ← sum_neg_distrib]
  apply sum_congr rfl; intro a _
  simp only [observed, PMF.ofFintype_apply, ENNReal.toReal_mul]
  by_cases hz : (μ a).toReal = 0
  · simp [hz]
  · simp only [mul_div_cancel_left₀ _ hz, shannonEntropy, sum_div, mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl; intro b _; rw [logb, negMulLog]; ring

/-- **Conditional XOR law for two draws from the same model.**
Draw two independent side values with law $\mu$. Given the two sides $a,b$, draw bits
independently from their respective rows $K_a,K_b$ and keep their XOR. The joint output
includes both side values, so its conditional entropy conditions on both observations.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–332: two independent copies of the bit and its side
information are added over F₂. Here their product law and the XOR conditioned on both
observations are explicitly constructed. -/
@[expose] noncomputable def observedXor {A : Type*} [Fintype A] (μ : PMF A) (K : A → PMF Bool) :
    PMF ((A × A) × Bool) := observed (observed μ (fun _ ↦ μ))
      (fun x ↦ (K x.1).bind (fun u ↦ (K x.2).map (fun v ↦ xor u v)))

/-- **The XOR law of two independent copies of the joint law.**
For a side law $\mu$ on a finite type and Boolean rows $K_a$, let $P$ be the joint law of
$(A,U)$ given by `observed μ K`. Then `observedXor μ K` is the image of the product law
$P\otimes P$ under $((a,u),(b,v))\mapsto((a,b),u\mathbin{\mathrm{xor}}v)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–332: two independent copies of the bit and its side
information are added over F₂. Here the identification with the product law is proved. -/
theorem observedXor_eq_map_prodJoint {A : Type*} [Fintype A] (μ : PMF A) (K : A → PMF Bool) :
    observedXor μ K = (prodJoint (observed μ K) (observed μ K)).map
      (fun z ↦ ((z.1.1, z.2.1), xor z.1.2 z.2.2)) := by
  classical
  ext ⟨⟨a, b⟩, w⟩
  rw [PMF.map_apply, tsum_fintype]
  simp only [observedXor, observed, PMF.ofFintype_apply, prodJoint_apply, PMF.bind_apply,
    PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
  cases w <;> simp [Prod.ext_iff, ite_and, sum_add_distrib, sum_ite_eq] <;> ring

private lemma xor_mass (P Q : PMF Bool) :
    ((P.bind (fun u ↦ Q.map (fun v ↦ xor u v))) true).toReal =
    xprob (P true).toReal (Q true).toReal := by
  have he : (P.bind (fun u ↦ Q.map (fun v ↦ xor u v))) true =
      P true * Q false + P false * Q true := by
    simp [PMF.bind_apply, PMF.map_apply, tsum_fintype]
  rw [he, ENNReal.toReal_add (ENNReal.mul_ne_top (P.apply_ne_top _) (Q.apply_ne_top _))
    (ENNReal.mul_ne_top (P.apply_ne_top _) (Q.apply_ne_top _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hh (R : PMF Bool) : (R false).toReal = 1 - (R true).toReal := by
    have h := sum_real R; rw [Fintype.sum_bool] at h; linarith
  rw [hh P, hh Q]; dsimp [xprob]; ring

private noncomputable abbrev mean {A : Type*} [Fintype A] (w : A → ℝ) (f : A → ℝ) := ∑ a, w a * f a

private lemma mean_aff {A : Type*} [Fintype A] (w f : A → ℝ) (hw : ∑ a, w a = 1) (a b : ℝ) :
    mean w (fun i ↦ a * f i + b) = a * mean w f + b := by
  dsimp only [mean]; simp_rw [mul_add, ← mul_assoc, mul_comm _ a, mul_assoc, sum_add_distrib,
    ← mul_sum, ← sum_mul, hw, one_mul]

private lemma mean_ge {A : Type*} [Fintype A] (w p : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (hp : ∀ a, p a ∈ Set.Icc 0 1) {c : ℝ} (hc : 0 < c) :
    let h := mean w (fun a ↦ binEntropy (p a))
    h ≤ binEntropy (cutoff c) / (2 * c) → (2 - 1 / c) * h ≤
      mean w (fun a ↦ mean w (fun b ↦ binEntropy (xprob (p a) (p b)))) := by
  intro h hsmall
  let E a := binEntropy (p a)
  let v := 1 / (4 * c)
  let u := 1 / binEntropy (cutoff c)
  have h₁ (a b) : (1 - v - E a * u) * E b + (1 - v) * E a ≤ binEntropy (xprob (p a) (p b)) := by
    have hloc := local_loss (hp a) (hp b) hc
    dsimp only [E, v, u]; simp only [div_eq_mul_inv] at hloc ⊢; linarith only [hloc]
  have h₂ (a) : (1 - v - h * u) * E a + (1 - v) * h ≤
      mean w (fun b ↦ binEntropy (xprob (p a) (p b))) := by
    have hh := sum_le_sum (s := univ) (fun b _ ↦ mul_le_mul_of_nonneg_left (h₁ a b) (hw b))
    change mean w (fun b ↦ (1 - v - E a * u) * E b + (1 - v) * E a) ≤ _ at hh
    rw [mean_aff w E hs (1 - v - E a * u) ((1 - v) * E a)] at hh
    change _ ≤ _; exact le_trans (le_of_eq (by dsimp [h, E]; ring)) hh
  have hh := sum_le_sum (s := univ) (fun a _ ↦ mul_le_mul_of_nonneg_left (h₂ a) (hw a))
  change mean w (fun a ↦ (1 - v - h * u) * E a + (1 - v) * h) ≤ _ at hh
  rw [mean_aff w E hs (1 - v - h * u) ((1 - v) * h)] at hh
  have hp' : 0 < binEntropy (cutoff c) :=
    binEntropy_pos (cutoff_mem c).1 (by linarith [(cutoff_mem c).2])
  have hn : 0 ≤ h := sum_nonneg (fun a _ ↦ mul_nonneg (hw a) (binEntropy_nonneg (hp a).1 (hp a).2))
  have hdiv : h * u ≤ 1 / (2 * c) := by
    change h * (1 / binEntropy (cutoff c)) ≤ _
    rw [mul_one_div, div_le_div_iff₀ hp' (by positivity)]
    simpa using (le_div_iff₀ (by positivity)).mp hsmall
  apply le_trans _ hh; change (2 - 1 / c) * h ≤ (1 - v - h * u) * h + (1 - v) * h
  have he : 2 * v + 1 / (2 * c) = 1 / c := by dsimp [v]; ring
  nlinarith only [mul_le_mul_of_nonneg_right hdiv hn, congrArg (fun z : ℝ ↦ z * h) he]

/-- **Conditional entropies evaluated from the posterior probabilities.**
For a side law $\mu$ on a finite type and Boolean posterior PMFs $K_a$, let $w_a=\mu(a)$
and $p_a=K_a(1)$. The parent entropy is the $w$-average of binary entropy. The XOR entropy
for independent copies is its $w_aw_b$-average at $p_a+p_b-2p_ap_b$. Both displayed sums
use natural binary entropy and divide by $\ln 2$ to yield bits.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Proof of Lemma 16.5.11(2), pp. 332–334: GRS average over the two posteriors. Here both
PMF entropies are evaluated as finite sums, using p+q−2pq for XOR and dividing the natural
entropy by ln 2 to obtain bits. -/
theorem posterior_values {A : Type*} [Fintype A] (μ : PMF A) (K : A → PMF Bool) :
    let w a := (μ a).toReal
    let p a := (K a true).toReal
    finiteConditionalEntropy (observed μ K) = (∑ a, w a * binEntropy (p a)) / log 2 ∧
    finiteConditionalEntropy (observedXor μ K) =
      (∑ a, w a * ∑ b, w b * binEntropy (p a + p b - 2 * p a * p b)) / log 2 := by
  intro w p
  constructor
  · simp only [entropy_observed, shannonEntropy_eq_binEntropy_div_log_two, sum_div, mul_div_assoc]
    rfl
  · rw [observedXor, entropy_observed, Fintype.sum_prod_type, sum_div]
    apply sum_congr rfl; intro a _
    rw [mul_sum, sum_div]; apply sum_congr rfl; intro b _
    simp only [observed, PMF.ofFintype_apply, ENNReal.toReal_mul,
      shannonEntropy_eq_binEntropy_div_log_two, xor_mass, xprob, w, p]; ring

/-- **A positive small-entropy threshold in bits.**
For any $c>0$ put $s=\min(1/2,\exp(-16c))$. Then $\tau=h_2(s)/(2c)>0$ is a sufficient
upper bound on parent conditional entropy for the near-doubling conclusion below.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), p. 332, with proof pp. 333–334: the low-entropy clause requires the
existence of τ>0. Here τ=h₂(min(1/2,exp(−16c)))/(2c) is proved positive and used as a sufficient
threshold, not as an optimal threshold. -/
theorem threshold_pos {c : ℝ} (hc : 0 < c) :
    0 < binEntropy (min (1 / 2) (exp (-16 * c))) / (2 * c * log 2) :=
  div_pos (binEntropy_pos (cutoff_mem c).1 (by linarith [(cutoff_mem c).2]))
    (mul_pos (mul_pos (by norm_num) hc) (log_pos one_lt_two))

/-- **Near doubling for iid bits of small conditional entropy.**
Generate independent pairs from a finite side law $\mu$ and arbitrary Boolean posterior
rows $K_a$; write $h=H(U\mid A)$ in bits. For $c>0$, if $h\le h_2(s)/(2c)$ with
$s=\min(1/2,\exp(-16c))$, then $H(U\mathbin{\mathrm{xor}}V\mid A,B)\ge(2-1/c)h$. Only
the average entropy must be small. Posterior probabilities may approach either endpoint,
and individual posteriors may be fair. No high-entropy or middle-range claim is made.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§16.5.2, Lemma 16.5.11(2), pp. 331–334: for sufficiently low parent entropy the source gives the
factor 2−1/c. Here c>0 has an explicit bit threshold for finite iid bit/side pairs; it restricts
only average entropy, not every posterior, and neither of the other entropy regimes is proved.
-/
theorem iid_growth {A : Type*} [Fintype A] (μ : PMF A) (K : A → PMF Bool) {c : ℝ} (hc : 0 < c)
    (h : finiteConditionalEntropy (observed μ K) ≤ binEntropy (min (1 / 2) (exp (-16 * c))) /
      (2 * c * log 2)) : (2 - 1 / c) * finiteConditionalEntropy (observed μ K) ≤
        finiteConditionalEntropy (observedXor μ K) := by
  obtain ⟨hpar, hxor⟩ := posterior_values μ K
  rw [hpar] at h ⊢; rw [hxor, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (log_pos one_lt_two).le
  let p a := (K a true).toReal
  have hp (a) : p a ∈ Set.Icc 0 1 := by
    have hsum := sum_real (K a); rw [Fintype.sum_bool] at hsum
    exact ⟨ENNReal.toReal_nonneg, by dsimp [p]; linarith [ENNReal.toReal_nonneg (a := K a false)]⟩
  apply mean_ge (fun a ↦ (μ a).toReal) p (fun _ ↦ ENNReal.toReal_nonneg) (sum_real μ) hp hc
  rw [← div_div] at h
  exact (div_le_div_iff_of_pos_right (log_pos one_lt_two)).mp h

end InformationTheory.ConditionalXorSmallEntropy
