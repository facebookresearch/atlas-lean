/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteRateDistortion
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Probability.Distributions.Bernoulli
import MathlibExt.InformationTheory.InformationMeasures
import MathlibExt.InformationTheory.PolarTransform

/-!
# Bernoulli sources under Hamming distortion

Reference: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
§26.1.1, Theorem 26.1 and its proof, pp. 507–508.
-/

@[expose] public section

namespace InformationTheory

open scoped NNReal ENNReal
open ProbabilityTheory MeasureTheory

private noncomputable def rdBernoulli (u : ℝ≥0) (hu : u ≤ 1) : PMF Bool :=
  (bernoulliMeasure true false ⟨(u : ℝ), u.2, by exact_mod_cast hu⟩).toPMF

private theorem rdAchBerTrue (u : ℝ≥0) (hu : u ≤ 1) :
    (rdBernoulli u hu true).toReal = u := by
  change (bernoulliMeasure true false _).real {true} = _
  simp

private theorem rdAchBerFalse (u : ℝ≥0) (hu : u ≤ 1) :
    (rdBernoulli u hu false).toReal = 1 - (u : ℝ) := by
  change (bernoulliMeasure true false _).real {false} = _
  simp

private theorem rdAchBerEntropy (u : ℝ≥0) (hu : u ≤ 1) :
    shannonEntropy (rdBernoulli u hu) = Real.binEntropy u / Real.log 2 := by
  simp only [shannonEntropy, Fintype.sum_bool, rdAchBerTrue, rdAchBerFalse,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Law of `(Z xor Ŝ, Ŝ)` for independent `Z ∼ noise`, `Ŝ ∼ recon`. -/
private noncomputable def rdAchJoint (noise recon : PMF Bool) : PMF (Bool × Bool) :=
  (prodJoint noise recon).map PolarTransform.polarBits

private theorem rdAchJointMass (noise recon : PMF Bool) (x y : Bool) :
    rdAchJoint noise recon (x, y) = noise (Bool.xor x y) * recon y := by
  cases x <;> cases y <;>
    simp [rdAchJoint, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
      PolarTransform.polarBits, prodJoint_apply]

private theorem rdAchFirst (p d r : ℝ≥0) (hp : p ≤ 1) (hd : d ≤ 1) (hr : r ≤ 1)
    (h : (d : ℝ) * (1 - r) + (1 - d) * r = p) :
    (rdAchJoint (rdBernoulli d hd) (rdBernoulli r hr)).map Prod.fst = rdBernoulli p hp := by
  ext x
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (.map Prod.fst _) x),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (rdBernoulli p hp) x)]
  congr 1
  rw [PMF.toReal_map_fst_apply, Fintype.sum_bool]
  cases x <;> simp [rdAchJointMass, ENNReal.toReal_mul, rdAchBerFalse, rdAchBerTrue] <;>
    linarith only [h]

private theorem rdAchDistortion (d r : ℝ≥0) (hd : d ≤ 1) (hr : r ≤ 1) :
    distortionMean (fun x y : Bool ↦ if x = y then (0 : ℝ≥0) else 1)
      (rdAchJoint (rdBernoulli d hd) (rdBernoulli r hr)) = d := by
  simp [distortionMean, Fintype.sum_prod_type, rdAchJointMass,
    ENNReal.toReal_mul, rdAchBerFalse, rdAchBerTrue]
  ring

private theorem rdAchMI (noise recon : PMF Bool) :
    finiteMutualInformation (rdAchJoint noise recon) =
      shannonEntropy ((rdAchJoint noise recon).map Prod.fst) - shannonEntropy noise := by
  have hH := shannonEntropy_map_equiv (prodJoint noise recon) PolarTransform.polarBits
  have hs : (rdAchJoint noise recon).map Prod.snd = (prodJoint noise recon).map Prod.snd := by
    rw [rdAchJoint, PMF.map_comp]; rfl
  have hf : (prodJoint noise recon).map Prod.fst = noise := by
    ext x
    rw [PMF.map_fst_apply]
    have hsum : ∑ b, recon b = 1 := by simpa only [tsum_fintype] using recon.tsum_coe
    simp only [prodJoint_apply, ← Finset.mul_sum, hsum, mul_one]
  have h0 := mutualInfo_prodJoint noise recon
  rw [mutualInfo, mul_eq_zero] at h0
  have hi := h0.resolve_right (Real.log_pos one_lt_two).ne'
  rw [finiteMutualInformation_eq, hf] at hi
  rw [finiteMutualInformation_eq, hs]
  change shannonEntropy (rdAchJoint noise recon) = _ at hH
  linarith

/-- Normalize each nonempty source row to get a forward reconstruction channel. -/
private theorem rdAchForward (q : PMF (Bool × Bool)) (s : PMF Bool) (hf : q.map Prod.fst = s)
    (hs : ∀ x, s x ≠ 0) : ∃ W : Bool → PMF Bool, (s.bind fun x ↦ (W x).map (Prod.mk x)) = q := by
  have hrow (x : Bool) : ∑ y, q (x, y) = s x := by rw [← PMF.map_fst_apply, hf]
  let W (x : Bool) := PMF.ofFintype (fun y ↦ q (x, y) / s x) (by
    calc
      ∑ y, q (x, y) / s x = (s x)⁻¹ * ∑ y, q (x, y) := by
        simp only [ENNReal.div_eq_inv_mul, Finset.mul_sum]
      _ = s x / s x := by rw [hrow, ENNReal.div_eq_inv_mul]
      _ = 1 := ENNReal.div_self (hs x) (s.apply_ne_top x))
  refine ⟨W, ?_⟩
  ext ⟨x, y⟩
  have h : (s.bind fun a ↦ (W a).map (Prod.mk a)) (x, y) = s x * W x y := by
    cases x <;> cases y <;> simp [PMF.bind_apply, PMF.map_apply, tsum_fintype]
  rw [h]
  exact ENNReal.mul_div_cancel (hs x) (s.apply_ne_top x)

/-- For `0 ≤ D < p ≤ 1/2`, the Bernoulli–Hamming backward test channel attains the
binary-entropy difference, hence bounds the finite rate–distortion function from above. -/
private theorem finiteRateDistortion_bernoulli_hamming_le {p : ℝ≥0} (hp : p ≤ 1) {D : ℝ}
    (hD : 0 ≤ D) (hDp : D < p) (hpHalf : (p : ℝ) ≤ 1 / 2) :
    finiteRateDistortion (rdBernoulli p hp)
      (fun x y : Bool ↦ if x = y then (0 : ℝ≥0) else 1) D ≤
        ENNReal.ofReal ((Real.binEntropy p - Real.binEntropy D) / Real.log 2) := by
  have hden : 0 < 1 - 2 * D := by linarith
  let d : ℝ≥0 := ⟨D, hD⟩
  let r : ℝ≥0 := ⟨((p : ℝ) - D) / (1 - 2 * D), div_nonneg (sub_nonneg.mpr hDp.le) hden.le⟩
  have hd : d ≤ 1 := by change D ≤ (1 : ℝ); linarith
  have hr : r ≤ 1 := by
    change ((p : ℝ) - D) / (1 - 2 * D) ≤ 1
    apply (div_le_iff₀ hden).2; linarith
  have he : (d : ℝ) * (1 - r) + (1 - d) * r = p := by
    have hmul : (r : ℝ) * (1 - 2 * D) = p - D := div_mul_cancel₀ _ hden.ne'
    change D * (1 - (r : ℝ)) + (1 - D) * r = p
    linarith only [hmul]
  let q := rdAchJoint (rdBernoulli d hd) (rdBernoulli r hr)
  have hf : q.map Prod.fst = rdBernoulli p hp := rdAchFirst p d r hp hd hr he
  have hs (x : Bool) : rdBernoulli p hp x ≠ 0 := by
    suffices h : 0 < (rdBernoulli p hp x).toReal from (ENNReal.toReal_pos_iff.mp h).1.ne'
    cases x <;> simp only [rdAchBerTrue, rdAchBerFalse] <;> linarith
  obtain ⟨W, hW⟩ := rdAchForward q _ hf hs
  unfold finiteRateDistortion
  apply iInf_le_of_le W
  dsimp only
  rw [hW]
  apply iInf_le_of_le (rdAchDistortion d r hd hr).le
  have hi := rdAchMI (rdBernoulli d hd) (rdBernoulli r hr)
  change finiteMutualInformation q = shannonEntropy (q.map Prod.fst) - _ at hi
  rw [hi, hf, rdAchBerEntropy, rdAchBerEntropy, ← sub_div]
  exact le_rfl

/-- For any joint binary law, mutual information is at least the source entropy minus
binary entropy (in bits) of the probability of a Hamming error. -/
private theorem shannonEntropy_sub_binEntropy_hamming_le_finiteMutualInformation
    (q : PMF (Bool × Bool)) :
    shannonEntropy (q.map Prod.fst) - Real.binEntropy
      (distortionMean (fun a b : Bool ↦ if a = b then (0 : ℝ≥0) else 1) q) / Real.log 2 ≤
        finiteMutualInformation q := by
  let f (t : Bool × Bool) := (xor t.1 t.2, t.2)
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have h := shannonEntropy_le_add (q.map f)
  rw [shannonEntropy_map_of_injective q f hf, PMF.map_comp, PMF.map_comp] at h
  change shannonEntropy q ≤ shannonEntropy (q.map fun t ↦ xor t.1 t.2) +
    shannonEntropy (q.map Prod.snd) at h
  have he : ((q.map fun t ↦ xor t.1 t.2) true).toReal =
      distortionMean (fun a b : Bool ↦ if a = b then (0 : ℝ≥0) else 1) q := by
    simp [distortionMean, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
      ENNReal.toReal_add, PMF.apply_ne_top]
  rw [shannonEntropy_eq_binEntropy_div_log_two (q.map fun t ↦ xor t.1 t.2), he] at h
  rw [finiteMutualInformation_eq]
  linarith

/-- Converse for the Bernoulli rate-distortion function under Hamming distortion
(Polyanskiy–Wu, §26.1.1, Theorem 26.1). A negative budget is harmless: it is infeasible. -/
private theorem bernoulli_hamming_lower_bound {p : ℝ≥0} {D : ℝ}
    (hDp : D ≤ p) (hp : (p : ℝ) ≤ 1 / 2) :
    ENNReal.ofReal ((Real.binEntropy p - Real.binEntropy D) / Real.log 2) ≤
      finiteRateDistortion (rdBernoulli p (by exact_mod_cast (show (p : ℝ) ≤ 1 by linarith)))
        (fun a b : Bool ↦ if a = b then (0 : ℝ≥0) else 1) D := by
  let r := rdBernoulli p (by exact_mod_cast (show (p : ℝ) ≤ 1 by linarith))
  let d := fun a b : Bool ↦ if a = b then (0 : ℝ≥0) else 1
  refine le_iInf fun W ↦ le_iInf fun hW ↦ ENNReal.ofReal_le_ofReal ?_
  let q := r.bind fun x ↦ (W x).map (Prod.mk x)
  change distortionMean d q ≤ D at hW
  change _ ≤ finiteMutualInformation q
  have hfst : q.map Prod.fst = r := by
    have hconst (x : Bool) : Prod.fst ∘ (Prod.mk x : Bool → Bool × Bool) =
        Function.const Bool x := rfl
    simp only [q, PMF.map_bind, PMF.map_comp, hconst, PMF.map_const, PMF.bind_pure]
  have he₀ : 0 ≤ distortionMean d q := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (NNReal.coe_nonneg _)
  have hD : D ≤ (2 : ℝ)⁻¹ := by simpa only [one_div] using hDp.trans hp
  have hmono := Real.binEntropy_strictMonoOn.monotoneOn
    ⟨he₀, hW.trans hD⟩ ⟨he₀.trans hW, hD⟩ hW
  have h := shannonEntropy_sub_binEntropy_hamming_le_finiteMutualInformation q
  rw [hfst, shannonEntropy_eq_binEntropy_div_log_two] at h
  have hr : (r true).toReal = p := rdAchBerTrue _ _
  rw [hr] at h
  rw [sub_div]
  exact (sub_le_sub_left (div_le_div_of_nonneg_right hmono (Real.log_nonneg one_le_two)) _).trans h

private theorem zeroRate {p : ℝ≥0} (hp : p ≤ 1) {D : ℝ} (hD : (p : ℝ) ≤ D) :
    finiteRateDistortion (rdBernoulli p hp) (fun x y : Bool ↦ if x = y then (0 : ℝ≥0) else 1) D
      = 0 := by
  let P := rdBernoulli p hp
  let q := P.map (fun x ↦ (x, false))
  have hfix : (P.bind fun x ↦ (PMF.pure false).map (Prod.mk x)) = q := by
    simp [q, PMF.map, Function.comp_def]
  have hmean : distortionMean (fun x y : Bool ↦ if x = y then (0 : ℝ≥0) else 1) q = p := by
    simp [q, P, distortionMean, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, rdAchBerTrue]
  have hi : finiteMutualInformation q = 0 := by
    rw [finiteMutualInformation_eq]
    have hfst : q.map Prod.fst = P := by simp only [q, PMF.map_comp]; exact PMF.map_id P
    have hsnd : q.map Prod.snd = PMF.pure false := by
      simp only [q, PMF.map_comp]; exact PMF.map_const P false
    have hH := shannonEntropy_map_of_injective P (fun x ↦ (x, false))
      (fun _ _ he ↦ congrArg Prod.fst he)
    rw [hfst, hsnd, shannonEntropy_pure, add_zero, ← hH, sub_self]
  apply le_antisymm _ zero_le
  refine iInf_le_of_le (fun _ : Bool ↦ PMF.pure false) ?_
  rw [hfix]
  exact iInf_le_of_le (hmean.trans_le hD) (by simp [hi])

/-- **Bernoulli rate–distortion function.** Let $X$ be a random variable on $\{0,1\}$ with
probability $p\le1/2$ of a one, let $d(x,\hat x)=1$ if $x\ne\hat x$ and $d(x,\hat x)=0$
otherwise (Hamming distortion), and let $D\ge0$. Let $R(D)\in[0,\infty]$ be the infimum of the
mutual information $I(X;\hat X)$ in bits over channels from $X$ to $\hat X\in\{0,1\}$ with
$\mathbb{E}\,d(X,\hat X)\le D$. Then $R(D)=h(p)-h(D)$ when $0\le D<p$ and $R(D)=0$ when
$D\ge p$, where $h$ is binary entropy in bits.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §26.1.1, Theorem 26.1, (26.1) and its proof, pp. 507–508, gives the
Bernoulli–Hamming entropy difference below the threshold and obtains zero rate at the
threshold. The piecewise statement for every nonnegative distortion budget in bits is proved
here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem bernoulli_rate_distortion (p : PMF Bool) {D : ℝ} (hD : 0 ≤ D)
    (hp : (p true).toReal ≤ 1 / 2) :
    finiteRateDistortion p (fun x y : Bool ↦ if x = y then (0 : ℝ≥0) else 1) D =
      if D < (p true).toReal then ENNReal.ofReal ((Real.binEntropy (p true).toReal -
        Real.binEntropy D) / Real.log 2) else 0 := by
  let u := (p true).toNNReal
  have hu : u ≤ 1 := by simpa [u] using ENNReal.toNNReal_mono (by simp) (p.coe_le_one true)
  have heq : p = rdBernoulli u hu := by
    have htrue : (p true).toReal = (rdBernoulli u hu true).toReal := by rw [rdAchBerTrue]; rfl
    ext b
    apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top _) (PMF.apply_ne_top _ _)).mp
    cases b
    · have h₁ := congrArg ENNReal.toReal p.tsum_coe
      have h₂ := congrArg ENNReal.toReal (rdBernoulli u hu).tsum_coe
      simp only [tsum_fintype, Fintype.sum_bool, ENNReal.toReal_one] at h₁ h₂
      rw [ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _)] at h₁
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at h₂
      linarith
    · exact htrue
  rw [heq, rdAchBerTrue]
  split_ifs with h
  · exact le_antisymm (finiteRateDistortion_bernoulli_hamming_le hu hD h hp)
      (bernoulli_hamming_lower_bound h.le hp)
  · exact zeroRate hu (le_of_not_gt h)

/-- **Positive-part formula for a Bernoulli source.** Let $X$ be a random variable on $\{0,1\}$
with probability $p\le1/2$ of a one, let $d(x,\hat x)=1$ if $x\ne\hat x$ and $d(x,\hat x)=0$
otherwise (Hamming distortion), and let $0\le D\le1/2$. Let $R(D)\in[0,\infty]$ be the infimum
of the mutual information $I(X;\hat X)$ in bits over channels from $X$ to $\hat X\in\{0,1\}$
with $\mathbb{E}\,d(X,\hat X)\le D$. Then $R(D)=[h(p)-h(D)]^+$, where $h$ is binary entropy in
bits.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §26.1.1, Theorem 26.1, (26.1), pp. 507–508, gives the positive-part
formula for binary Hamming distortion. Its finite-law version in bits for budgets between zero
and one half is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem bernoulli_rate_distortion_posPart (p : PMF Bool) {D : ℝ} (hD : D ∈ Set.Icc 0 (1 / 2))
    (hp : (p true).toReal ≤ 1 / 2) :
    finiteRateDistortion p (fun x y : Bool ↦ if x = y then (0 : ℝ≥0) else 1) D =
      ENNReal.ofReal ((Real.binEntropy (p true).toReal - Real.binEntropy D) / Real.log 2) := by
  rw [bernoulli_rate_distortion p hD.1 hp]
  split_ifs with h
  · rfl
  · apply (ENNReal.ofReal_eq_zero.mpr _).symm
    apply div_nonpos_of_nonpos_of_nonneg _ (Real.log_nonneg one_le_two)
    exact sub_nonpos.mpr (Real.binEntropy_strictMonoOn.monotoneOn
      ⟨ENNReal.toReal_nonneg, by simpa only [one_div] using hp⟩
      ⟨hD.1, by simpa only [one_div] using hD.2⟩ (le_of_not_gt h))

end InformationTheory
