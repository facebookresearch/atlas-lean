/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ChannelCapacity
public import MathlibExt.InformationTheory.InformationMeasures

/-!
# Mutual-information capacity of finite symmetric channels

For a finite channel whose rows are permutations of one another and whose column sums are
constant, the uniform input attains the maximum mutual information. This is a statement
about maximization over input laws, not a proof of the operational channel coding theorem.

Source: T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006.
The weakly symmetric formula is proved here. For the binary symmetric and erasure examples see
Polyanskiy and Wu, *Information Theory: From Coding to Learning*, 16 August 2024, §19.3,
pp. 379–380. Entropies are in bits.
-/

namespace InformationTheory

open scoped BigOperators ENNReal

-- Joint input-output law of a discrete memoryless channel.
@[expose] public noncomputable def channelJoint {α β : Type*} (W : α → PMF β) (p : PMF α) :
    PMF (α × β) := p.bind fun x => (W x).map (Prod.mk x)

public theorem channelJoint_apply {α β : Type*} (W : α → PMF β) (p : PMF α)
    (x : α) (y : β) : channelJoint W p (x, y) = p x * W x y := by
  classical
  rw [channelJoint, PMF.bind_apply, tsum_eq_single x]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro z hz
      simp [Ne.symm hz]
  · intro a ha
    simp [PMF.map_apply, Ne.symm ha]

public theorem channelJoint_fst {α β : Type*} (W : α → PMF β) (p : PMF α) :
    (channelJoint W p).map Prod.fst = p := by
  rw [channelJoint, PMF.map_bind]
  calc
    (p.bind fun x => ((W x).map (Prod.mk x)).map Prod.fst) = p.bind PMF.pure := by
      congr 1
      funext x
      rw [PMF.map_comp]
      exact PMF.map_const _ _
    _ = p := PMF.bind_pure _

private theorem channelJoint_snd_apply {α β : Type*} [Fintype α] (W : α → PMF β)
    (p : PMF α) (y : β) : (channelJoint W p).map Prod.snd y = ∑ x, p x * W x y := by
  rw [channelJoint, PMF.map_bind]
  have h (x : α) : ((W x).map (Prod.mk x)).map Prod.snd = W x := by
    rw [PMF.map_comp]
    exact PMF.map_id _
  simp only [h, PMF.bind_apply, tsum_fintype]

private theorem sum_mass {α : Type*} [Fintype α] (p : PMF α) : ∑ x, p x = 1 := by
  simpa only [tsum_fintype] using p.tsum_coe

private theorem sum_toReal_mass {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x, (p x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), sum_mass, ENNReal.toReal_one]

private theorem entropy_channelJoint {α β : Type*} [Fintype α] [Fintype β]
    (W : α → PMF β) (p : PMF α) :
    shannonEntropy (channelJoint W p) =
      shannonEntropy p + ∑ x, (p x).toReal * shannonEntropy (W x) := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  simp_rw [channelJoint_apply, ENNReal.toReal_mul, Real.negMulLog_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, sum_toReal_mass, one_mul]
  simp only [add_div, Finset.sum_div, mul_div_assoc]

private theorem information_channelJoint {α β : Type*} [Fintype α] [Fintype β]
    (W : α → PMF β) (p : PMF α) :
    finiteMutualInformation (channelJoint W p) =
      shannonEntropy ((channelJoint W p).map Prod.snd) -
        ∑ x, (p x).toReal * shannonEntropy (W x) := by
  rw [finiteMutualInformation_eq, channelJoint_fst, entropy_channelJoint]
  ring

private theorem uniform_of_constant_mass {α : Type*} [Fintype α] [Nonempty α]
    (p : PMF α) (hc : ∀ a b, p a = p b) : p = PMF.uniformFintype α := by
  refine PMF.ext fun a => ?_
  have ha : (Fintype.card α : ℝ≥0∞) * p a = 1 := by
    calc
      (Fintype.card α : ℝ≥0∞) * p a = ∑ b, p b := by
        simp only [hc _ a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 1 := sum_mass p
  have hn : (Fintype.card α : ℝ≥0∞) ≠ 0 := by
    simpa only [Ne, Nat.cast_eq_zero] using (Fintype.card_ne_zero (α := α))
  rw [PMF.uniformFintype_apply]
  calc
    p a = ((Fintype.card α : ℝ≥0∞)⁻¹ * Fintype.card α) * p a := by
      rw [ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]
    _ = _ := by rw [mul_assoc, ha, mul_one]

/-- **Mutual-information capacity of weakly symmetric channels.** If each row of a finite
channel `W` is a permutation of its row at `a₀` and all column sums are equal, the maximum
input-output mutual information is `log₂ (card β) - H(W a₀)`. The uniform input attains it.

Source: T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006.
The row-permutation and equal-column-sum formula, including uniform attainment, is proved here. -/
public theorem weaklySymmetric_finiteMutualInformation_max {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] (W : α → PMF β) (a₀ : α)
    (hRow : ∀ a, ∃ e : β ≃ β, W a = (W a₀).map e)
    (hCol : ∀ y z, (∑ a, W a y) = ∑ a, W a z) :
    (∀ p : PMF α, finiteMutualInformation (p.bind fun a => (W a).map (Prod.mk a)) ≤
      Real.logb 2 (Fintype.card β) - shannonEntropy (W a₀)) ∧
    finiteMutualInformation ((PMF.uniformFintype α).bind fun a => (W a).map (Prod.mk a)) =
      Real.logb 2 (Fintype.card β) - shannonEntropy (W a₀) := by
  have : Nonempty β := by
    obtain ⟨y, _⟩ := (W a₀).support_nonempty
    exact ⟨y⟩
  have hH (a : α) : shannonEntropy (W a) = shannonEntropy (W a₀) := by
    obtain ⟨e, he⟩ := hRow a
    rw [he, shannonEntropy_map_equiv]
  have hI (p : PMF α) : finiteMutualInformation (channelJoint W p) =
      shannonEntropy ((channelJoint W p).map Prod.snd) - shannonEntropy (W a₀) := by
    rw [information_channelJoint]
    simp_rw [hH, ← Finset.sum_mul, sum_toReal_mass, one_mul]
  refine ⟨fun p => ?_, ?_⟩
  · change finiteMutualInformation (channelJoint W p) ≤ _
    rw [hI]
    exact sub_le_sub_right (shannonEntropy_le_logb_card _) _
  · change finiteMutualInformation (channelJoint W (PMF.uniformFintype α)) = _
    have hU : (channelJoint W (PMF.uniformFintype α)).map Prod.snd = PMF.uniformFintype β := by
      apply uniform_of_constant_mass
      intro y z
      simp only [channelJoint_snd_apply, PMF.uniformFintype_apply, ← Finset.mul_sum]
      rw [hCol y z]
    rw [hI, hU, (shannonEntropy_eq_logb_card_iff _).2 rfl]

private noncomputable def bscRow (δ : ℝ≥0∞) (hδ : δ ≤ 1) (x : Fin 2) : PMF (Fin 2) :=
  PMF.ofFintype (fun y => if y = x then 1 - δ else δ) (by
    fin_cases x
    · simpa [Fin.sum_univ_two] using tsub_add_cancel_of_le hδ
    · simpa [Fin.sum_univ_two] using (add_comm δ (1 - δ)).trans (tsub_add_cancel_of_le hδ))

/-- **Mutual-information capacity of the binary symmetric channel.** For crossover probability
`δ ≤ 1`, every input law has mutual information at most
`1 - Real.binEntropy δ.toReal / Real.log 2` bits, with equality for the uniform input.
`Real.binEntropy` uses natural logarithms.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, §19.3. -/
public theorem bsc_finiteMutualInformation_max {δ : ℝ≥0∞} (hδ : δ ≤ 1) :
    (∀ p : PMF (Fin 2), finiteMutualInformation (bscJoint δ hδ p) ≤
      1 - Real.binEntropy δ.toReal / Real.log 2) ∧
    finiteMutualInformation (bscJoint δ hδ (PMF.uniformFintype (Fin 2))) =
      1 - Real.binEntropy δ.toReal / Real.log 2 := by
  have hRow (x : Fin 2) : ∃ e : Fin 2 ≃ Fin 2, bscRow δ hδ x = (bscRow δ hδ 0).map e := by
    fin_cases x
    · exact ⟨Equiv.refl _, (PMF.map_id _).symm⟩
    · refine ⟨Equiv.swap 0 1, PMF.ext fun y => ?_⟩
      rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
      fin_cases y <;> simp [bscRow]
  have hCol (y z : Fin 2) : (∑ x, bscRow δ hδ x y) = ∑ x, bscRow δ hδ x z := by
    fin_cases y <;> fin_cases z <;> simp [bscRow, Fin.sum_univ_two, add_comm]
  obtain ⟨hAll, hUniform⟩ :=
    weaklySymmetric_finiteMutualInformation_max (bscRow δ hδ) 0 hRow hCol
  have hJoin (p : PMF (Fin 2)) : bscJoint δ hδ p = channelJoint (bscRow δ hδ) p := rfl
  have hExact := bsc_finiteMutualInformation_uniform hδ
  refine ⟨fun p => ?_, hExact⟩
  rw [hJoin] at hExact ⊢
  change finiteMutualInformation (channelJoint (bscRow δ hδ) _) = _ at hUniform
  rw [hUniform] at hExact
  rw [← hExact]
  exact hAll p

/-- The erasure channel with probability `ε ≤ 1` assigns mass `ε` to `none`, mass `1 - ε` to
`some x` for the transmitted symbol `x`, and mass `0` to every `some a` with `a ≠ x`. -/
@[expose] public noncomputable def erasureChannel {α : Type*} [Fintype α] [DecidableEq α]
    (ε : ℝ≥0∞) (hε : ε ≤ 1) (x : α) : PMF (Option α) :=
  PMF.ofFintype (fun y => match y with
    | none => ε
    | some a => if a = x then 1 - ε else 0) (by
      simpa [Fintype.sum_option] using (add_comm ε (1 - ε)).trans (tsub_add_cancel_of_le hε))

/-- For every transmitted symbol, the erasure output `none` has mass `ε`. -/
public theorem erasureChannel_none {α : Type*} [Fintype α] [DecidableEq α]
    (ε : ℝ≥0∞) (hε : ε ≤ 1) (x : α) : erasureChannel ε hε x none = ε := by
  simp [erasureChannel, PMF.ofFintype_apply]

/-- The mass of output `some a` is `1 - ε` if `a = x`, and `0` otherwise. -/
public theorem erasureChannel_some {α : Type*} [Fintype α] [DecidableEq α]
    (ε : ℝ≥0∞) (hε : ε ≤ 1) (x a : α) :
    erasureChannel ε hε x (some a) = if a = x then 1 - ε else 0 := by
  simp [erasureChannel, PMF.ofFintype_apply]

private theorem entropy_erased {α : Type*} [Fintype α] (ε : ℝ≥0∞) (p : PMF α)
    (q : PMF (Option α)) (hnone : q none = ε)
    (hsome : ∀ a, q (some a) = (1 - ε) * p a) :
    shannonEntropy q =
      (Real.negMulLog ε.toReal + Real.negMulLog (1 - ε).toReal) / Real.log 2 +
        (1 - ε).toReal * shannonEntropy p := by
  unfold shannonEntropy
  rw [Fintype.sum_option, hnone]
  simp_rw [hsome, ENNReal.toReal_mul, Real.negMulLog_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, sum_toReal_mass, one_mul]
  rw [← add_assoc, add_div, mul_div_assoc]

/-- For every input law `p` and `ε ≤ 1`, the joint law with mass `p x * erasureChannel ε hε x y`
at `(x, y)` has mutual information `(1 - ε.toReal) * shannonEntropy p` in bits. This includes
both endpoint probabilities. -/
public theorem erasureChannel_finiteMutualInformation {α : Type*} [Fintype α] [DecidableEq α]
    (ε : ℝ≥0∞) (hε : ε ≤ 1) (p : PMF α) :
    finiteMutualInformation (p.bind fun a => (erasureChannel ε hε a).map (Prod.mk a)) =
      (1 - ε.toReal) * shannonEntropy p := by
  let W := erasureChannel (α := α) ε hε
  let e := (Real.negMulLog ε.toReal + Real.negMulLog (1 - ε).toReal) / Real.log 2
  change finiteMutualInformation (channelJoint W p) = _
  have hRow (x : α) : shannonEntropy (W x) = e := by
    have hh : shannonEntropy (W x) = e + (1 - ε).toReal * shannonEntropy (PMF.pure x) := by
      apply entropy_erased ε (PMF.pure x) (W x) (erasureChannel_none ε hε x)
      intro a
      simp only [W, erasureChannel_some, PMF.pure_apply]
      split <;> simp_all
    simpa using hh
  have ho : shannonEntropy ((channelJoint W p).map Prod.snd) =
      e + (1 - ε).toReal * shannonEntropy p := by
    apply entropy_erased ε p
    · simp_rw [channelJoint_snd_apply, W, erasureChannel_none, ← Finset.sum_mul, sum_mass, one_mul]
    · intro y
      rw [channelJoint_snd_apply]
      simp only [W, erasureChannel_some, mul_ite, mul_zero]
      rw [Finset.sum_eq_single y]
      · simp [mul_comm]
      · intro x _ hx
        simp [Ne.symm hx]
      · simp
  rw [information_channelJoint, ho]
  simp_rw [hRow, ← Finset.sum_mul, sum_toReal_mass, one_mul]
  rw [ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top, ENNReal.toReal_one]
  ring

/-- **Mutual-information capacity of the binary erasure channel.** For erasure probability
`ε ≤ 1`, the largest mutual information over binary input laws is `1 - ε.toReal` bits,
attained by the uniform input.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, §19.3. -/
public theorem bec_finiteMutualInformation_max (ε : ℝ≥0∞) (hε : ε ≤ 1) :
    (∀ p : PMF (Fin 2), finiteMutualInformation
      (p.bind fun a => (erasureChannel ε hε a).map (Prod.mk a)) ≤ 1 - ε.toReal) ∧
    finiteMutualInformation ((PMF.uniformFintype (Fin 2)).bind fun a =>
      (erasureChannel ε hε a).map (Prod.mk a)) = 1 - ε.toReal := by
  have hLog : Real.logb 2 (Fintype.card (Fin 2) : ℝ) = 1 := by
    simp [Real.logb_self_eq_one]
  have hNonneg : 0 ≤ 1 - ε.toReal := by
    apply sub_nonneg.mpr
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hε)
  refine ⟨fun p => ?_, ?_⟩
  · rw [erasureChannel_finiteMutualInformation]
    have hp := shannonEntropy_le_logb_card p
    rw [hLog] at hp
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hNonneg
  · rw [erasureChannel_finiteMutualInformation, (shannonEntropy_eq_logb_card_iff _).2 rfl,
      hLog, mul_one]

end InformationTheory
