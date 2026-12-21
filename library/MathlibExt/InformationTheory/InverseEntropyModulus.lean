/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# A modulus of continuity for inverse $q$-ary entropy

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3.2, Lemma 3.3.9, p. 67, gives a small-perturbation inverse
bound with a constant depending on $q$. The global finite-difference modulus and explicit
constant are proved here.
-/

public section

namespace MathlibExt.InformationTheory.InverseEntropyModulus

open Set Real

private noncomputable def slope (q : ℕ) (x : ℝ) := log ((q : ℝ) - 1) + log (1 - x) - log x

-- The second derivative is at most -4 because x(1-x) ≤ 1/4.
private theorem correctedSlope_antitone (q : ℕ) :
    AntitoneOn (fun x ↦ slope q x + 4 * x) (Ioo 0 1) := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt (fun y ↦ slope q y + 4 * y)
      ((-1) / (1 - x) - x⁻¹ + 4) x := by
    have h₁ := ((hasDerivAt_id x).const_sub 1).log (sub_pos.mpr hx.2).ne'
    have h₂ := hasDerivAt_log hx.1.ne'
    simpa [slope, Pi.add_def, Pi.sub_def] using
      ((h₁.const_add (log ((q : ℝ) - 1))).sub h₂).add ((hasDerivAt_id x).const_mul 4)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 1)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  obtain ⟨hx₀, hx₁⟩ := interior_subset hx
  have hx' : 0 < 1 - x := sub_pos.mpr hx₁
  field_simp [hx₀, hx']
  nlinarith [sq_nonneg (2 * x - 1)]

/-- **Entropy increase on its increasing branch.** For an integer $q\ge2$, define
$h(p)=p\ln(q-1)-p\ln p-(1-p)\ln(1-p)$, with $0\ln0=0$. When $0\le a\le b\le1-1/q$, the entropy
difference in nats satisfies $2(b-a)^2\le h(b)-h(a)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3.2, Lemma 3.3.9, p. 67, bounds inverse entropy for sufficiently
small perturbations. The direct global inequality $2(b-a)^2\le h(b)-h(a)$ in nats on the
increasing branch is proved here. -/
theorem sq_le_qaryEntropy_sub {q : ℕ} (hq : 2 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 - 1 / (q : ℝ)) : (b - a)^2 ≤ (qaryEntropy q b - qaryEntropy q a) / 2 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq₀ := zero_lt_one.trans hq'
  have hb₀ := ha.trans_lt hab
  have hb₁ : b < 1 := hb.trans_lt (sub_lt_self _ (one_div_pos.mpr hq₀))
  have hs : 0 ≤ slope q b := by
    rw [slope, ← log_mul (sub_pos.mpr hq').ne' (sub_pos.mpr hb₁).ne', sub_nonneg]
    apply log_le_log hb₀
    have h := mul_le_mul_of_nonneg_right hb hq₀.le
    rw [sub_mul, one_mul, one_div_mul_cancel hq₀.ne'] at h
    nlinarith
  let f (x : ℝ) := qaryEntropy q x + 2 * (b - x)^2
  have hmono : MonotoneOn f (Icc a b) := by
    have hd (x : ℝ) (hx : x ∈ interior (Icc a b)) : HasDerivAt f (slope q x - 4 * (b - x)) x := by
      rw [interior_Icc] at hx
      have h₁ := hasDerivAt_qaryEntropy (q := q) (ha.trans_lt hx.1).ne' (hx.2.trans hb₁).ne
      have h₂ := ((((hasDerivAt_id x).const_sub b).pow 2).const_mul 2)
      convert h₁.add h₂ using 1
      · rfl
      · simp [slope]; ring
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (by unfold f; fun_prop)
      (fun x hx ↦ (hd x hx).hasDerivWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have h := correctedSlope_antitone q ⟨ha.trans_lt hx.1, hx.2.trans hb₁⟩ ⟨hb₀, hb₁⟩ hx.2.le
    linarith
  have h := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  dsimp [f] at h
  nlinarith

/-- **Square-root bound for inverse values.** For an integer $q\ge2$, set $h(p)=p\ln(q-1)-p\ln
p-(1-p)\ln(1-p)$, with $0\ln0=0$ and $H=h/\ln q$. Suppose $a,b\in[0,1-1/q]$ have normalized
entropies $H(a)=u$, $H(b)=v$ with $u\le v$. Then $b-a\le\sqrt{(v-u)\ln(q)/2}$, including the
endpoint $v=1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3.2, Lemma 3.3.9, p. 67, states a local lower bound for
$0<y\le1-1/q$ and sufficiently small positive $\varepsilon$. The normalized global modulus
$b-a\le\sqrt{(v-u)\ln(q)/2}$, including $v=1$, is derived here. -/
theorem preimage_sub_le_sqrt {q : ℕ} (hq : 2 ≤ q) {a b u v : ℝ}
    (ha : a ∈ Icc 0 (1 - 1 / (q : ℝ))) (hb : b ∈ Icc 0 (1 - 1 / (q : ℝ)))
    (hu : qaryEntropy q a / log q = u) (hv : qaryEntropy q b / log q = v) (huv : u ≤ v) :
    b - a ≤ √((v - u) * log q / 2) := by
  have hlog : 0 < log (q : ℝ) := log_pos (by exact_mod_cast (show 1 < q by omega))
  have hA := (div_eq_iff hlog.ne').mp hu
  have hB := (div_eq_iff hlog.ne').mp hv
  have hab : a ≤ b := ((qaryEntropy_strictMonoOn hq).le_iff_le ha hb).mp (by
    rw [hA, hB]; exact mul_le_mul_of_nonneg_right huv hlog.le)
  apply le_sqrt_of_sq_le
  rw [sub_mul, ← hA, ← hB]
  exact sq_le_qaryEntropy_sub hq ha.1 hab hb.2

/-- **Perturbation of inverse entropy.** For an integer $q\ge2$, define $h(p)=p\ln(q-1)-p\ln
p-(1-p)\ln(1-p)$, with $0\ln0=0$, the normalized entropy $H=h/\ln q$, and $c=\max\{1,(\ln
q)/2\}$. Let $\varepsilon\ge0$ and $y\in\mathbb R$. If $a,b\in[0,1-1/q]$ satisfy
$H(a)=y-\varepsilon^2/c$ and $H(b)=y$, respectively, then $a\ge b-\varepsilon$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3.2, Lemma 3.3.9, p. 67, uses a $q$-dependent constant for
sufficiently small positive perturbations. Here $c=\max(1,\ln(q)/2)$ is explicit and no
smallness assumption is needed when both stipulated preimages exist on the increasing branch. -/
theorem sub_le_preimage_of_qaryEntropy {q : ℕ} (hq : 2 ≤ q) {a b ε y : ℝ} (hε : 0 ≤ ε)
    (ha : a ∈ Icc 0 (1 - 1 / (q : ℝ))) (hb : b ∈ Icc 0 (1 - 1 / (q : ℝ)))
    (hA : qaryEntropy q a / log q = y - ε ^ 2 / max 1 (log q / 2))
    (hB : qaryEntropy q b / log q = y) : b - ε ≤ a := by
  have hlog : 0 < log (q : ℝ) := log_pos (by exact_mod_cast (show 1 < q by omega))
  let c := max 1 (log (q : ℝ) / 2)
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left ..)
  have hd : qaryEntropy q b - qaryEntropy q a = ε^2 / c * log q := by
    have hA' := (div_eq_iff hlog.ne').mp hA
    have hB' := (div_eq_iff hlog.ne').mp hB
    dsimp [c]; rw [hA', hB']; ring
  have hle : a ≤ b := (qaryEntropy_strictMonoOn hq).le_iff_le ha hb |>.mp (by
    have := mul_nonneg (div_nonneg (sq_nonneg ε) hc.le) hlog.le; linarith)
  have h := sq_le_qaryEntropy_sub hq ha.1 hle hb.2
  have hratio := mul_le_mul_of_nonneg_left (show log (q : ℝ) / 2 ≤ c from le_max_right ..)
    (div_nonneg (sq_nonneg ε) hc.le)
  rw [div_mul_cancel₀ _ hc.ne'] at hratio
  have hsq : (b-a)^2 ≤ ε^2 := by rw [hd] at h; linarith
  linarith [(sq_le_sq₀ (sub_nonneg.mpr hle) hε).mp hsq]

end MathlibExt.InformationTheory.InverseEntropyModulus
