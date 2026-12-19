/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBallVolume
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alphabet dependence of normalized entropy

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§3.3, Definition 3.3.1, p. 61; §3.4, Exercise 3.6, p. 68; the book defines H_q for integer q≥2
and asks for H_Q≤H_q on p≤1−1/q; here the comparison is strengthened to strictness, a real-size
turning point and an inverse-radius comparison. -/

public section

namespace InformationTheory.EntropyAlphabet

open Real Set

/-- **Normalized entropy with real alphabet parameter.**
For $q>1$ and $0\le p\le1$, divide the sum of the binary entropy in nats and
$p\log(q-1)$ by $\log q$. A real $q$ interpolates the formula; only integer sizes represent
actual finite alphabets.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§3.3, Definition 3.3.1, p. 61; §3.4, Exercise 3.6, p. 68; the book defines H_q for integer q≥2
and asks for H_Q≤H_q on p≤1−1/q; here dividing binary entropy in nats plus p ln(q−1) by ln q
extends the base-q formula to real q>1; nonintegers are not alphabet sizes. -/
@[expose] noncomputable def normalized (q p : ℝ) := (binEntropy p + p * log (q - 1)) / log q

/-- **Agreement with Mathlib at integer alphabet sizes.**
For integer $q$ the real-parameter formula equals `Real.qaryEntropy` divided by the natural
logarithm of $q$; this converts the natural-log units to alphabet units. Its intended range
is $q\ge2$ and $p\in[0,1]$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§3.3, Definition 3.3.1, p. 61; the entropy uses logarithms to integer base q≥2; here division of
Mathlib’s q-ary entropy in nats by ln q recovers that normalization. -/
theorem normalized_nat (q : ℕ) (p : ℝ) : normalized q p = qaryEntropy q p / log q := by
  rw [normalized, MathlibExt.InformationTheory.HammingBallVolume.qaryEntropy_eq,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [negMulLog]; ring

private noncomputable def slope (q : ℝ) := q * log q / (q - 1) - log (q - 1)

private lemma slope_deriv {q : ℝ} (hq : 1 < q) :
    HasDerivAt slope (-log q / (q - 1) ^ 2) q := by
  have hz : q ≠ 0 := by linarith
  have h1 : q - 1 ≠ 0 := by linarith
  have hsub := (hasDerivAt_id q).sub_const 1
  have hh := (((hasDerivAt_id q).mul (hasDerivAt_log hz)).div hsub h1).sub (hsub.log h1)
  convert hh using 1 <;> first | rfl | dsimp; field_simp; ring

private lemma slope_anti : StrictAntiOn slope (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun q h ↦ (slope_deriv h).continuousAt.continuousWithinAt)
  intro q hq
  have h : 1 < q := interior_subset hq
  rw [(slope_deriv h).deriv]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (log_pos h))
    (sq_pos_of_pos (sub_pos.mpr h))

private lemma value_deriv (p : ℝ) {q : ℝ} (hq : 1 < q) : HasDerivAt (fun z ↦ normalized z p)
    ((p * slope q - binEntropy p) / (q * (log q) ^ 2)) q := by
  have hz : q ≠ 0 := by linarith
  have h1 : q - 1 ≠ 0 := by linarith
  have hl := (log_pos hq).ne'
  have h := (((((hasDerivAt_id q).sub_const 1).log h1).const_mul p).const_add (binEntropy p)).div
    (hasDerivAt_log hz) hl
  convert h using 1 <;> first | rfl | dsimp [slope]; field_simp; ring

private lemma at_transition {q : ℝ} (hq : 1 < q) :
    binEntropy (1 - 1 / q) + (1 - 1 / q) * log (q - 1) = log q := by
  have hz : 0 < q := by linarith
  have h1 := (sub_pos.mpr hq).ne'
  have hlog : log (1 - 1 / q) = log (q - 1) - log q := by
    rw [← log_div h1 hz.ne']; congr 1; field_simp
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [negMulLog, sub_sub_cancel]
  rw [hlog, one_div, log_inv]; ring

private lemma critical_gt {p : ℝ} (hp : p ∈ Ioo 0 1) : 1 < 1 / (1 - p) := by
  rw [lt_div_iff₀ (sub_pos.mpr hp.2)]; linarith [hp.1]

private lemma entropy_slope {p : ℝ} (hp : p ∈ Ioo 0 1) :
    p * slope (1 / (1 - p)) = binEntropy p := by
  let t := 1 / (1 - p)
  have ht : 1 < t := critical_gt hp
  have he : 1 - 1 / t = p := by simp [t]
  have h := at_transition ht
  rw [he] at h
  have hh : p * t = t - 1 := by rw [← he]; field_simp
  change p * (t * log t / (t - 1) - log (t - 1)) = _
  field_simp [(sub_pos.mpr ht).ne']; nlinarith only [h, congrArg (fun x : ℝ ↦ x * log t) hh,
    congrArg (fun x : ℝ ↦ x * (t - 1)) h]

/-- **Turning point in the alphabet parameter.**
For fixed $0<p<1$, write $t=1/(1-p)$. As a function of the real size $q>1$, normalized
entropy is strictly increasing up to $t$, then strictly decreasing on $[t,\infty)$. Its
value at $t$ is one, and the derivative with respect to size is zero there.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§3.4, Exercise 3.6, p. 68; the exercise asks for weak monotonicity in integer alphabet size on
0≤p≤1−1/q; here, for fixed 0<p<1, the real-size curve increases then decreases at q=1/(1−p),
where its value is one and its derivative vanishes. -/
theorem turning_point {p : ℝ} (hp : p ∈ Ioo 0 1) :
    let t := 1 / (1 - p)
    StrictMonoOn (fun q ↦ normalized q p) (Ioc 1 t) ∧
      StrictAntiOn (fun q ↦ normalized q p) (Ici t) ∧ normalized t p = 1 ∧
      deriv (fun q ↦ normalized q p) t = 0 := by
  intro t
  have ht : 1 < t := critical_gt hp
  have hs : p * slope t = binEntropy p := entropy_slope hp
  have he : 1 - 1 / t = p := by simp [t]
  have den (q : ℝ) (hq : 1 < q) : 0 < q * (log q) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos (log_pos hq))
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioc ..)
      (fun q h ↦ (value_deriv p h.1).continuousAt.continuousWithinAt)
    intro q h; rw [interior_Ioc] at h
    rw [(value_deriv p h.1).deriv, ← hs]
    exact div_pos (sub_pos.mpr (mul_lt_mul_of_pos_left (slope_anti h.1 ht h.2) hp.1)) (den q h.1)
  · apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun q h ↦ (value_deriv p (ht.trans_le h)).continuousAt.continuousWithinAt)
    intro q h; rw [interior_Ici] at h
    rw [(value_deriv p (ht.trans h)).deriv, ← hs]
    have hslope := mul_lt_mul_of_pos_left (slope_anti ht (ht.trans h) h) hp.1
    exact div_neg_of_neg_of_pos (sub_neg.mpr hslope) (den q (ht.trans h))
  · rw [normalized, ← he, at_transition ht, div_self (log_pos ht).ne']
  · rw [(value_deriv p ht).deriv, hs, sub_self, zero_div]

private lemma branch {q p : ℝ} (hq : 1 < q) (hb : p ≤ 1 - 1 / q) : p < 1 ∧ 1 / (1 - p) ≤ q := by
  have hpos : 0 < q := by linarith
  have hp : p < 1 := by linarith [one_div_pos.mpr hpos]
  refine ⟨hp, (div_le_iff₀ (sub_pos.mpr hp)).mpr ?_⟩
  have hh := mul_le_mul_of_nonneg_right hb hpos.le
  have he : 1 / q * q = 1 := div_mul_cancel₀ _ hpos.ne'
  nlinarith only [hh, he]

/-- **Strict alphabet comparison on the increasing probability branch.**
If $1<q<Q$ and $0<p\le1-1/q$, then entropy normalized in alphabet units is smaller for
$Q$ than for $q$. The upper probability endpoint is included: at that endpoint only the
initial derivative vanishes, not the difference between two distinct sizes.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§3.4, Exercise 3.6, p. 68; the exercise asks for weak monotonicity in integer alphabet size on
0≤p≤1−1/q; here the comparison is strict for real 1<q<Q and 0<p≤1−1/q, including the upper
probability endpoint. -/
theorem strict_compare {q Q p : ℝ} (hq : 1 < q) (hQ : q < Q) (hp : 0 < p) (hb : p ≤ 1 - 1 / q) :
    normalized Q p < normalized q p := by
  obtain ⟨hpt, ht⟩ := branch hq hb
  exact (turning_point ⟨hp, hpt⟩).2.1 ht (ht.trans hQ.le) hQ

/-- **Alphabet monotonicity and equality cases.**
For $1<q\le Q$ and $0\le p\le1-1/q$, increasing the size parameter cannot raise normalized
entropy. Equality holds exactly when $p=0$ or the two sizes agree.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§3.4, Exercise 3.6, p. 68; the exercise asks for weak monotonicity in integer alphabet size on
0≤p≤1−1/q; here for real 1<q≤Q equality on that branch is equivalent to p=0 or Q=q. -/
theorem compare_iff {q Q p : ℝ} (hq : 1 < q) (hQ : q ≤ Q) (hp : p ∈ Icc 0 (1 - 1 / q)) :
    normalized Q p ≤ normalized q p ∧ (normalized Q p = normalized q p ↔ p = 0 ∨ q = Q) := by
  rcases hp.1.eq_or_lt with he | h
  · subst p; simp [normalized]
  rcases hQ.eq_or_lt with rfl | hQ
  · simp
  have hh := strict_compare hq hQ h hp.2
  exact ⟨hh.le, ⟨fun e ↦ (hh.ne e).elim, fun e ↦ (e.elim h.ne' hQ.ne).elim⟩⟩

/-- **Comparison of integer-alphabet entropies.**
Let $2\le q\le Q$ be natural sizes with $0\le p\le1-1/q$. Then Mathlib's normalized $Q$-ary
entropy is at most its normalized $q$-ary entropy, with equality precisely for zero error or
identical sizes. No divisibility, power relation or strict inequality at the radius is needed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§3.4, Exercise 3.6, p. 68; the exercise asks for weak monotonicity in integer alphabet size on
0≤p≤1−1/q; here the integer comparison is proved for all 2≤q≤Q, with equality exactly at p=0 or
Q=q; no relation by powers is needed. -/
theorem nat_compare {q Q : ℕ} (hq : 2 ≤ q) (hQ : q ≤ Q) {p : ℝ} (hp : p ∈ Icc 0 (1 - 1 / (q : ℝ))) :
    qaryEntropy Q p / log Q ≤ qaryEntropy q p / log q ∧
    (qaryEntropy Q p / log Q = qaryEntropy q p / log q ↔ p = 0 ∨ q = Q) := by
  have hh := compare_iff (by exact_mod_cast (show 1 < q by omega) : (1 : ℝ) < q)
    (show (q : ℝ) ≤ Q by exact_mod_cast hQ) hp
  simpa only [normalized_nat, Nat.cast_inj] using hh

/-- **Unique maximizing real alphabet parameter.**
Fix $0<p<1$ and consider all real $q>1$. The value one is attained only at
$q=1/(1-p)$; every other size yields a value strictly below one. When the critical size
is below two, the maximum stated here is on the real domain, not on the integer alphabets.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§3.4, Exercise 3.6, p. 68; the exercise asks for weak monotonicity in integer alphabet size on
0≤p≤1−1/q; here the real-size interpolation attains one only at q=1/(1−p), which need not be an
integer or at least two. -/
theorem unique_peak {p q : ℝ} (hp : p ∈ Ioo 0 1) (hq : 1 < q) : normalized q p ≤ 1 ∧
    (normalized q p = 1 ↔ q = 1 / (1 - p)) := by
  let t := 1 / (1 - p)
  obtain ⟨inc, dec, hval, _⟩ := turning_point hp
  have ht : 1 < t := critical_gt hp
  rcases lt_trichotomy q t with h | h | h
  · have hh := inc (show q ∈ Ioc 1 t from ⟨hq, h.le⟩) ⟨ht, le_rfl⟩ h
    have hh' : normalized q p < 1 := hh.trans_eq hval
    exact ⟨hh'.le, iff_of_false hh'.ne h.ne⟩
  · exact ⟨h ▸ hval.le, iff_of_true (h ▸ hval) h⟩
  · have hh := dec (show t ∈ Ici t from le_rfl) h.le h
    have hh' : normalized q p < 1 := hh.trans_eq hval
    exact ⟨hh'.le, iff_of_false hh'.ne h.ne'⟩

private lemma prob_inc {q : ℝ} (hq : 1 < q) : StrictMonoOn (normalized q) (Icc 0 (1 - 1 / q)) := by
  have hpos : 0 < q := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    ((binEntropy_continuous.add (continuous_id.mul continuous_const)).div_const _).continuousOn
  intro p h; rw [interior_Icc] at h
  have hp : p < 1 := by linarith [h.2, one_div_pos.mpr hpos]
  have dlog := (hasDerivAt_id p).mul_const (log (q - 1))
  have hh := ((hasDerivAt_binEntropy h.1.ne' hp.ne).add dlog).div_const (log q)
  have heq : deriv (normalized q) p =
      (log (1 - p) - log p + 1 * log (q - 1)) / log q := hh.deriv
  change 0 < deriv (normalized q) p
  rw [heq]; apply div_pos _ (log_pos hq)
  have he := mul_lt_mul_of_pos_right h.2 hpos
  have he' : 1 / q * q = 1 := div_mul_cancel₀ _ hpos.ne'
  have hl := log_lt_log h.1 (show p < (q - 1) * (1 - p) by nlinarith only [he, he'])
  rw [log_mul (sub_pos.mpr hq).ne' (sub_pos.mpr hp).ne'] at hl; linarith

private theorem exists_probability {q s : ℝ} (hq : 1 < q) (hs : s ∈ Icc 0 1) :
    ∃ p ∈ Icc 0 (1 - 1 / q), normalized q p = s := by
  have hpos : 0 < q := by linarith
  have he : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_one hpos).mpr hq.le)
  apply intermediate_value_Icc he (f := normalized q)
    ((binEntropy_continuous.add (continuous_id.mul continuous_const)).div_const _).continuousOn
  have hend : normalized q (1 - 1 / q) = 1 := by
    rw [normalized, at_transition hq, div_self (log_pos hq).ne']
  rwa [hend, show normalized q 0 = 0 by simp [normalized]]

/-- **Inverse on the increasing probability branch.**
For real $q>1$ and normalized entropy level $s\in[0,1]$, select the probability in
$[0,1-1/q]$ whose entropy is $s$. The specification below proves that this value is unique;
no solution on the decreasing probability branch is used.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§3.3, pp. 61, 67 (Definition 3.3.1 and the branch inverse); §3.4, Exercise 3.6, p. 68; the book
inverts integer-size H_q on [0,1−1/q] and asks for forward size monotonicity; here the inverse
is selected on that same closed probability branch for each real q>1. -/
noncomputable def branchInverse (q s : ℝ) (hq : 1 < q) (hs : s ∈ Icc 0 1) : ℝ :=
  (exists_probability hq hs).choose

/-- **Branch, evaluation and uniqueness of the inverse.**
For real $q>1$ and $s\in[0,1]$, the inverse belongs to the closed increasing branch and
has entropy $s$. Any other point on that branch with entropy $s$ equals the inverse.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§3.3, pp. 61, 67 (Definition 3.3.1 and the branch inverse); §3.4, Exercise 3.6, p. 68; the book
inverts integer-size H_q on [0,1−1/q] and asks for forward size monotonicity; here existence,
range, evaluation and uniqueness are proved on the real-size branch for all levels in [0,1]. -/
theorem branchInverse_spec {q s : ℝ} (hq : 1 < q) (hs : s ∈ Icc 0 1) :
    let x := branchInverse q s hq hs
    x ∈ Icc 0 (1 - 1 / q) ∧ normalized q x = s ∧
      ∀ p ∈ Icc 0 (1 - 1 / q), normalized q p = s → p = x := by
  obtain ⟨hm, he⟩ := (exists_probability hq hs).choose_spec
  exact ⟨hm, he, fun _ hp h ↦ (prob_inc hq).injOn hp hm (h.trans he.symm)⟩

/-- **Strict growth of the inverse with alphabet size.**
For $1<q<Q$ and any common positive entropy level $0<s\le1$, the error probability on the
increasing branch is strictly larger at $Q$ than at $q$. In particular this covers $s=1$,
where the two radii are their respective branch endpoints.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§3.3, pp. 61, 67 (Definition 3.3.1 and the branch inverse); §3.4, Exercise 3.6, p. 68; the book
inverts integer-size H_q on [0,1−1/q] and asks for forward size monotonicity; here for real
1<q<Q the inverse radius grows strictly at each common level 0<s≤1, including the peak level. -/
theorem branchInverse_lt {q Q s : ℝ} (hq : 1 < q) (hQ : q < Q) (hs : s ∈ Ioc 0 1) :
    branchInverse q s hq ⟨hs.1.le, hs.2⟩ < branchInverse Q s (hq.trans hQ) ⟨hs.1.le, hs.2⟩ := by
  let x := branchInverse q s hq ⟨hs.1.le, hs.2⟩
  obtain ⟨hx, hval, _⟩ := branchInverse_spec hq ⟨hs.1.le, hs.2⟩
  obtain ⟨hy, hyval, _⟩ := branchInverse_spec (hq.trans hQ) ⟨hs.1.le, hs.2⟩
  have hpos : 0 < x := hx.1.lt_of_ne (by
    intro h; rw [← h] at hval; simp [normalized] at hval; linarith [hs.1])
  have hbig : x ∈ Icc 0 (1 - 1 / Q) := ⟨hx.1, hx.2.trans (sub_le_sub_left
    (one_div_le_one_div_of_le (by linarith) hQ.le) _)⟩
  exact ((prob_inc (hq.trans hQ)).lt_iff_lt hbig hy).mp
    ((strict_compare hq hQ hpos hx.2).trans_eq (hval.trans hyval.symm))

/-- **Inverse values at zero and one.**
For every real size $q>1$, zero entropy inverts to probability zero, and entropy one inverts
to $1-1/q$. These are the two endpoints of the increasing probability branch.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§3.3, pp. 61, 67 (Definition 3.3.1 and the branch inverse); §3.4, Exercise 3.6, p. 68; the book
inverts integer-size H_q on [0,1−1/q] and asks for forward size monotonicity; here the inverse
for each real q>1 takes levels 0 and 1 to 0 and 1−1/q, respectively. -/
theorem inverse_endpoints {q : ℝ} (hq : 1 < q) :
    branchInverse q 0 hq (by constructor <;> norm_num) = 0 ∧
    branchInverse q 1 hq (by constructor <;> norm_num) = 1 - 1 / q := by
  have h : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hq.le)
  refine ⟨((branchInverse_spec hq (s := 0) (by constructor <;> norm_num)).2.2 0 ⟨le_rfl, h⟩
    (by simp [normalized])).symm, ?_⟩
  symm; apply (branchInverse_spec hq (s := 1) (by constructor <;> norm_num)).2.2 _ ⟨h, le_rfl⟩
  rw [normalized, at_transition hq, div_self (log_pos hq).ne']

end InformationTheory.EntropyAlphabet
