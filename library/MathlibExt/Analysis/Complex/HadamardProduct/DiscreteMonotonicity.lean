/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HadamardProduct.KoebeBounds
import MathlibExt.Analysis.Complex.HadamardProduct.WeightFlow
import MathlibExt.Analysis.Complex.HadamardProduct.TransitionEstimate
import MathlibExt.Analysis.Complex.HadamardProduct.LinearVariation
import Mathlib.Topology.Algebra.Polynomial

/-!
# A discrete variation of the weighted coefficient sum

The exact finite difference factors into the relative step size and a continuous
function of bounded data. At step size zero that function is nonnegative for
transition coefficients. Compactness gives a uniform lower estimate for small
steps. Summing over equal subdivisions and passing to the limit gives the
logarithmic coefficient inequality for holomorphic injections on disks about
zero of radius greater than one, fixing zero with derivative one.
-/

noncomputable section

namespace MathlibExt.Analysis.Complex.HadamardProduct

local notation "J" => Complex.wimanTaylorCoefficient
local notation "cj" => starRingEnd ℂ
local notation "𝔻" => Metric.ball (0 : ℂ) 1

private lemma poly_step (P : Polynomial ℝ) :
    ∃ q : ℝ → ℝ → ℝ, (Continuous fun u : ℝ × ℝ => q u.1 u.2) ∧
      (∀ x h, P.eval (x * (1 - h)) = P.eval x + h * q h x) ∧
      ∀ x, q 0 x = -x * (Polynomial.derivative P).eval x := by
  induction P using Polynomial.induction_on with
  | C c => exact ⟨fun _ _ => 0, continuous_const, by simp, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨a, ha, ha', ha₀⟩ := hP
    obtain ⟨b, hb, hb', hb₀⟩ := hQ
    refine ⟨fun h x => a h x + b h x, ha.add hb, ?_, ?_⟩
    · intro x h
      rw [Polynomial.eval_add, ha', hb', Polynomial.eval_add]
      ring
    · intro x
      dsimp only
      rw [ha₀, hb₀, Polynomial.derivative_add, Polynomial.eval_add, mul_add]
  | monomial n c ih =>
    let P := Polynomial.C c * Polynomial.X ^ n
    obtain ⟨a, ha, ha', ha₀⟩ := ih
    rw [pow_succ, ← mul_assoc]
    refine ⟨fun h x => a h x * (x * (1 - h)) - P.eval x * x,
      (ha.mul (by fun_prop)).sub ((P.continuous.comp continuous_snd).mul continuous_snd), ?_, ?_⟩
    · intro x h
      rw [Polynomial.eval_mul, ha', Polynomial.eval_X, Polynomial.eval_mul (q := Polynomial.X),
        Polynomial.eval_X]
      unfold P
      ring
    · intro x
      dsimp only
      rw [Polynomial.derivative_mul, ha₀]
      unfold P
      simp only [Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_one]
      ring

private abbrev Seq := ℕ → ℂ
private abbrev Data := ℝ × Seq × Seq
private abbrev Increment := ℝ → Seq → Seq → Seq

private def energy (m : ℕ) (τ : ℕ → Polynomial ℝ) (x : ℝ) (a : Seq) : ℝ :=
  ∑ k ∈ Finset.range m, ((k + 1 : ℝ) * ‖a (k + 1)‖ ^ 2 - 1 / (k + 1 : ℝ)) *
    (τ (k + 1)).eval x

private def variation (m : ℕ) (τ : ℕ → Polynomial ℝ) (q : ℕ → ℝ → ℝ → ℝ) (Δ : Increment)
    (h : ℝ) (x : ℝ) (p a : Seq) : ℝ :=
  ∑ k ∈ Finset.range m,
    (((k + 1 : ℝ) * ‖a (k + 1)‖ ^ 2 - 1 / (k + 1 : ℝ)) * q (k + 1) h x +
      (2 * (cj ((k + 1 : ℂ) * a (k + 1)) * Δ h p a (k + 1)).re -
        h * (k + 1 : ℝ) * ‖Δ h p a (k + 1)‖ ^ 2) * (τ (k + 1)).eval x)

variable {m : ℕ} {τ w : ℕ → Polynomial ℝ} {q : ℕ → ℝ → ℝ → ℝ} {Δ : Increment}

private lemma variation_cont (m : ℕ) (τ : ℕ → Polynomial ℝ)
    (hq : ∀ k, Continuous fun u : ℝ × ℝ => q k u.1 u.2)
    (hΔ : ∀ k, Continuous fun u : Data => Δ u.1 u.2.1 u.2.2 k) :
    Continuous fun u : ℝ × Data => variation m τ q Δ u.1 u.2.1 u.2.2.1 u.2.2.2 := by
  unfold variation
  refine continuous_finsetSum _ fun k _ => ?_
  have h1 : Continuous (fun u : ℝ × Data => q (k + 1) u.1 u.2.1) :=
    (hq _).comp (show Continuous (fun u : ℝ × Data => (u.1, u.2.1)) by fun_prop)
  have h2 : Continuous (fun u : ℝ × Data => Δ u.1 u.2.2.1 u.2.2.2 (k + 1)) :=
    (hΔ _).comp (show Continuous (fun u : ℝ × Data => (u.1, u.2.2)) by fun_prop)
  have h3 : Continuous (fun u : ℝ × Data => (τ (k + 1)).eval u.2.1) :=
    (τ (k + 1)).continuous.comp continuous_snd.fst
  fun_prop

private lemma scalar_step (r t q h : ℝ) (a b : ℂ) :
    (r * ‖a‖ ^ 2 - 1 / r) * (t + h * q) - (r * ‖a - h * b‖ ^ 2 - 1 / r) * t =
      h * ((r * ‖a‖ ^ 2 - 1 / r) * q +
        (2 * (cj ((r : ℂ) * a) * b).re - h * r * ‖b‖ ^ 2) * t) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_ofReal, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma variation_eq (m : ℕ) (h x : ℝ) (p a b : Seq)
    (hq : ∀ k x h, (τ k).eval (x * (1 - h)) = (τ k).eval x + h * q k h x)
    (hb : ∀ k, 0 < k → b k = a k - h * Δ h p a k) :
    energy m τ (x * (1 - h)) a - energy m τ x b = h * variation m τ q Δ h x p a := by
  unfold energy variation
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hb _ (Nat.succ_pos k), hq, scalar_step, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one]

private lemma variation_nonneg (a : Seq) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hw : w (m + 1) = 0) (ht : τ (m + 1) = 0)
    (hs : ∀ k, 1 ≤ k → k ≤ m →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (w k).eval t) ∧
      τ k - τ (k + 1) = w k + w (k + 1) ∧
      Polynomial.X * Polynomial.derivative (τ k) = Polynomial.C (k : ℝ) * w k)
    (hq : ∀ k x, q k 0 x = -x * (Polynomial.derivative (τ k)).eval x)
    (hΔ : ∀ p a k, 0 < k → Δ 0 p a k = direction a p k)
    {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p 𝔻) (hp₀ : p 0 = 1)
    (hpos : ∀ z ∈ 𝔻, 0 ≤ (p z).re) : 0 ≤ variation m τ q Δ 0 x (J p) a := by
  have hstep (k : ℕ) (hk : k < m) := hs (k + 1) (Nat.succ_pos _) hk
  refine (linear_variation_nonneg m (fun k => (w k).eval x) (fun k => (τ k).eval x) a
    (by simp [hw]) (by simp [ht]) ?_ hp hp₀ hpos).trans_eq ?_
  · intro k hk
    refine ⟨(hstep k hk).1 _ hx, ?_⟩
    rw [← Polynomial.eval_sub, (hstep k hk).2.1, Polynomial.eval_add]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have h := congrArg (Polynomial.eval x) (hstep k (Finset.mem_range.mp hk)).2.2
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Nat.cast_add, Nat.cast_one] at h
    rw [hq, neg_mul, h, hΔ _ _ _ (Nat.succ_pos k), norm_mul,
      show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by simp, Complex.norm_natCast, Nat.cast_add,
      Nat.cast_one]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private def seqBox (b : ℕ → ℝ) : Set Seq :=
  Set.univ.pi (fun k => Metric.closedBall (0 : ℂ) (b k))

private lemma compact_box (b : ℕ → ℝ) : IsCompact (seqBox b) :=
  isCompact_univ_pi fun _ => isCompact_closedBall _ _

private lemma uniform_step {V : ℝ → ℝ → Seq → Seq → ℝ}
    (hc : Continuous fun u : ℝ × Data => V u.1 u.2.1 u.2.2.1 u.2.2.2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ seqBox (fun _ => 2), ∀ a ∈ seqBox (fun k => 10 ^ k),
        V 0 x p a < V h x p a + ε := by
  let K : Set Data := Set.Icc 0 1 ×ˢ seqBox (fun _ => 2) ×ˢ seqBox (fun k => 10 ^ k)
  have hk : IsCompact K := isCompact_Icc.prod ((compact_box _).prod (compact_box _))
  let U := {u : ℝ × Data | V 0 u.2.1 u.2.2.1 u.2.2.2 < V u.1 u.2.1 u.2.2.1 u.2.2.2 + ε}
  have ho : IsOpen U :=
    isOpen_lt (hc.comp (show Continuous fun u : ℝ × Data => ((0 : ℝ), u.2) by fun_prop))
      (hc.add continuous_const)
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨h, y⟩ ⟨hh, -⟩
    have he : h = 0 := hh
    subst h
    exact lt_add_of_pos_right _ hε
  obtain ⟨s, t, hso, -, hs, ht, hu⟩ :=
    generalized_tube_lemma isCompact_singleton hk ho hsub
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (hso.mem_nhds (hs (Set.mem_singleton _)))
  refine ⟨δ, hδ, fun h hh x hx p hp a ha => ?_⟩
  have hb : h ∈ Metric.ball (0 : ℝ) δ := by simpa [abs_of_pos hh.1] using hh.2
  exact hu (show (h, x, p, a) ∈ s ×ˢ t from ⟨hd hb, ht ⟨hx, hp, ha⟩⟩)

private lemma mesh (E : ℝ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ d e : ℝ, 1 ≤ d → d < e → e - d < δ →
      E d ≤ E e + ε * (e - d)) {T : ℝ} (hT : 1 ≤ T) : E 1 ≤ E T := by
  rcases hT.eq_or_lt with rfl | hT
  · exact le_rfl
  have ht := sub_pos.mpr hT
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let r := ε / (T - 1)
  obtain ⟨δ, hδ, hs⟩ := h r (div_pos hε ht)
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - 1) / δ)
  have hn' := (div_pos ht hδ).trans hn
  let u := (T - 1) / n
  have hu : 0 < u := div_pos ht hn'
  have hsmall : u < δ := (div_lt_iff₀ hn').mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp hn)
  let t (i : ℕ) := 1 + i * u
  have step (i : ℕ) : E 1 ≤ E (t i) + r * (i * u) := by
    induction i with
    | zero => simp [t]
    | succ i ih =>
      have hi : 1 ≤ t i := le_add_of_nonneg_right (by positivity)
      have he : t (i + 1) - t i = u := by simp [t]; ring
      have hstep := hs (t i) (t (i + 1)) hi (sub_pos.mp (he.symm ▸ hu))
        (he.trans_lt hsmall)
      rw [he] at hstep
      push_cast
      linarith
  have hu' : (n : ℝ) * u = T - 1 := mul_div_cancel₀ _ hn'.ne'
  simpa only [t, hu', add_sub_cancel, add_sub_cancel_left, r, div_mul_cancel₀ _ ht.ne',
    add_comm (1 : ℝ), sub_add_cancel] using step n

private lemma box_mem {b : ℕ → ℝ} {a : Seq} (h : ∀ k, ‖a k‖ ≤ b k) : a ∈ seqBox b :=
  Set.mem_pi.mpr fun k _ => by simpa using h k

private lemma energy_le (m : ℕ) (hw : w (m + 1) = 0) (ht : τ (m + 1) = 0)
    (hs : ∀ k, 1 ≤ k → k ≤ m →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (w k).eval t) ∧
      τ k - τ (k + 1) = w k + w (k + 1) ∧
      Polynomial.X * Polynomial.derivative (τ k) = Polynomial.C (k : ℝ) * w k)
    {F : ℝ → ℂ → ℂ} (hF : ∀ d, 1 ≤ d → DiskMap (F d) d)
    (hsub : ∀ d e, 1 ≤ d → d ≤ e → F d '' 𝔻 ⊆ F e '' 𝔻) {T : ℝ} (hT : 1 ≤ T) :
    energy m τ 1 (J (halfLog (F 1) 1)) ≤ energy m τ T⁻¹ (J (halfLog (F T) T)) := by
  let A (d : ℝ) := J (halfLog (F d) d)
  suffices energy m τ (1 : ℝ)⁻¹ (A 1) ≤ energy m τ T⁻¹ (A T) by simpa using this
  choose q hqc hq hq₀ using fun k => poly_step (τ k)
  obtain ⟨Δ, hc, hΔ₀, hΔ⟩ := exists_increment
  refine mesh (fun d => energy m τ d⁻¹ (A d)) (fun ε hε => ?_) hT
  obtain ⟨δ, hδ, hu⟩ := uniform_step (variation_cont m τ hqc hc) hε
  refine ⟨min δ (1 / 2), by positivity, fun d e hd hde hsmall => ?_⟩
  let h := (e - d) / e
  have he := hd.trans hde.le
  have hd' := zero_lt_one.trans_le hd
  have he' := hd'.trans hde
  have hh : 0 < h := div_pos (sub_pos.mpr hde) he'
  have hle : h ≤ e - d := div_le_self (sub_nonneg.mpr hde.le) he
  have hr : 1 - h = d / e := by unfold h; field_simp; ring
  obtain ⟨p, hp, hp₀, hpos, ha⟩ := hΔ (hF d hd) (hF e he) (hsub d e hd hde.le) hh
    (hle.trans (lt_min_iff.mp hsmall).2.le) hr
  have hx : d⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ hd⟩
  have hvar := variation_nonneg (A e) hx hw ht hs hq₀ (Δ := Δ) hΔ₀ hp hp₀ hpos
  have hv := hu h ⟨hh, hle.trans_lt (lt_min_iff.mp hsmall).1⟩ _ hx (J p)
    (box_mem (coeff_norm_le_two hp hp₀ hpos)) (A e) (box_mem (hF e he).halfLog_bound)
  have hv' := variation_eq m h d⁻¹ (J p) (A e) (A d) hq (Δ := Δ) ha
  rw [show d⁻¹ * (1 - h) = e⁻¹ by rw [hr]; field_simp] at hv'
  linarith [mul_nonneg hh.le (hvar.trans hv.le), mul_le_mul_of_nonneg_left hle hε.le]

private lemma energy_limit (m : ℕ)
    (hz : ∀ k, 1 ≤ k → k ≤ m → (τ k).eval 0 = 0) {A : ℝ → Seq} {b : ℝ}
    (ha : ∀ d, 1 ≤ d → A d ∈ seqBox (fun k => 10 ^ k))
    (hb : ∀ d, 1 ≤ d → b ≤ energy m τ d⁻¹ (A d)) : b ≤ 0 := by
  let t (i : ℕ) := (i : ℝ) + 1
  have ht (n : ℕ) : 1 ≤ t n := le_add_of_nonneg_left (by positivity)
  obtain ⟨a, -, φ, hφ, hlim⟩ := (compact_box _).tendsto_subseq fun n => ha _ (ht n)
  have ht' : Filter.Tendsto t Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hc : Continuous (fun u : ℝ × Seq => energy m τ u.1 u.2) := by
    unfold energy
    exact continuous_finsetSum _ fun k _ =>
      Continuous.mul (by fun_prop) ((τ (k + 1)).continuous.comp continuous_fst)
  have h := hc.continuousAt.tendsto.comp
    ((tendsto_inv_atTop_zero.comp (ht'.comp hφ.tendsto_atTop)).prodMk_nhds hlim)
  have he : energy m τ 0 a = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hz _ (Nat.succ_pos k) (Finset.mem_range.mp hk), mul_zero]
  exact (ge_of_tendsto' h fun i => hb _ (ht (φ i))).trans_eq he

/-- For a holomorphic injection on a disk about zero of radius greater than one
with value zero and derivative one at zero, let `γ j` be the Taylor coefficients of
`halfLog f 1` at zero. For every natural `m`, the sum of `j ‖γ j‖² - 1/j` with weights
`m + 1 - j` over `1 ≤ j ≤ m` is nonpositive. -/
public theorem logarithmic_inequality {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hi : Set.InjOn f (Metric.ball 0 R))
    (hz : f 0 = 0) (hd : HasDerivAt f 1 0) (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k + 1 : ℝ) * ‖J (halfLog f 1) (k + 1)‖ ^ 2 -
      1 / (k + 1 : ℝ)) * ((m : ℝ) - k) ≤ 0 := by
  obtain ⟨F, rfl, hF, hsub⟩ := exists_nested_maps hR hf hi hz hd
  obtain ⟨w, τ, hw, ht, hs⟩ := exists_polynomial_weights m
  refine le_trans (b := energy m τ 1 (J (halfLog (F 1) 1))) (le_of_eq ?_) ?_
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [(hs _ (Nat.succ_pos k) (Finset.mem_range.mp hk)).2.1]
    push_cast
    ring
  · refine energy_limit m (τ := τ) (fun k hk hkm => (hs k hk hkm).1)
      (A := fun d => J (halfLog (F d) d)) (fun d h => box_mem (hF d h).halfLog_bound)
      fun _ h => energy_le m hw ht (fun k hk hkm => (hs k hk hkm).2.2) hF hsub h

end MathlibExt.Analysis.Complex.HadamardProduct
