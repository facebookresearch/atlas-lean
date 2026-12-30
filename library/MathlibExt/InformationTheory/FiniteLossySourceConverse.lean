/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FiniteRateDistortion
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import MathlibExt.InformationTheory.ConditionalXorSmallEntropy
import MathlibExt.InformationTheory.EntropyReduction
import MathlibExt.InformationTheory.GallagerExponent
import MathlibExt.InformationTheory.IndependentInputInformation
import MathlibExt.Probability.IIDRepeatProbability
import MathlibExt.Probability.ProbabilityMassFunction.MapBind
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Converse for lossy coding of a finite memoryless source

A block encoder takes values among `M` messages. The decoder sees only that message. Both
may randomize. The source block has product probabilities, and distortion is averaged over
source words, the message, the reconstruction word, and the coordinates. This is a converse,
not a claim of achievability.

## References

* [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (Theorem 24.3,
  Corollary 24.6, Theorem 24.7 and Theorem 24.8)][polyanskiy2024itbook] (not read; unverified)
-/

public section

open scoped NNReal ENNReal

namespace InformationTheory

open Real
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)
open ConditionalXorSmallEntropy (entropy_observed)

variable {α β γ ι : Type*}

-- Expected distortion of a mixture of joint laws is the mixture of the expected distortions.
private theorem distortionMean_bind [Fintype α] [Fintype β] [Fintype ι] (d : α → β → ℝ≥0)
    (w : PMF ι) (J : ι → PMF (α × β)) :
    distortionMean d (w.bind J) = ∑ z, (w z).toReal * distortionMean d (J z) := by
  unfold distortionMean
  simp_rw [PMF.toReal_bind_apply_of_fintype, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun xy _ ↦ by ring

-- Mixing channels through an independent label: information is at most the average.
private theorem finiteMutualInformation_mix_le [Finite α] [Finite β] [Fintype ι]
    (p : PMF α) (w : PMF ι) (W : ι → α → PMF β) :
    finiteMutualInformation (channelJoint (fun x ↦ w.bind fun z ↦ W z x) p) ≤
      ∑ z, (w z).toReal * finiteMutualInformation (channelJoint (W z) p) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hmix : channelJoint (fun x ↦ w.bind fun z ↦ W z x) p =
      w.bind fun z ↦ channelJoint (W z) p := by
    simp only [channelJoint, PMF.map_bind]; exact PMF.bind_comm p w _
  rw [hmix]
  set J : ι → PMF (α × β) := fun z ↦ channelJoint (W z) p with hJ
  have h0 := finiteConditionalMutualInformation_nonneg
    (w.bind fun z ↦ (J z).map fun xy ↦ (xy.1, z, xy.2))
  rw [finiteConditionalMutualInformation_eq] at h0
  have e1 : (w.bind fun z ↦ (J z).map fun xy ↦ (xy.1, z, xy.2)).map (fun t ↦ (t.1, t.2.2)) =
      w.bind J := by
    rw [PMF.map_bind]; congr 1; funext z; rw [PMF.map_comp]; exact PMF.map_id (J z)
  have e2 : (w.bind fun z ↦ (J z).map fun xy ↦ (xy.1, z, xy.2)).map (fun t ↦ t.2) =
      channelJoint (fun z ↦ (J z).map Prod.snd) w := by
    rw [channelJoint, PMF.map_bind]; congr 1; funext z; rw [PMF.map_comp, PMF.map_comp]; rfl
  have e3 : (w.bind fun z ↦ (J z).map fun xy ↦ (xy.1, z, xy.2)) =
      (channelJoint J w).map (fun s ↦ (s.2.1, s.1, s.2.2)) := by
    rw [channelJoint, PMF.map_bind]; congr 1; funext z; rw [PMF.map_comp]; rfl
  have e4 : (w.bind fun z ↦ (J z).map fun xy ↦ (xy.1, z, xy.2)).map (fun t ↦ t.2.2) =
      (w.bind J).map Prod.snd := by
    rw [PMF.map_bind, PMF.map_bind]; congr 1; funext z; rw [PMF.map_comp]; rfl
  have hinj : Function.Injective (fun s : ι × α × β ↦ (s.2.1, s.1, s.2.2)) := fun a b h ↦ by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
  rw [e1, e2, e4, e3, shannonEntropy_map_of_injective _ _ hinj,
    shannonEntropy_eq_add_finiteConditionalEntropy (channelJoint _ w), channelJoint_fst,
    entropy_observed, shannonEntropy_eq_add_finiteConditionalEntropy (channelJoint J w),
    channelJoint_fst, entropy_observed] at h0
  have h : ∀ z, (J z).map Prod.fst = p := fun z ↦ channelJoint_fst (W z) p
  have hfst : (w.bind J).map Prod.fst = w.bind fun _ ↦ p := by
    rw [PMF.map_bind]; congr 1; funext z; exact h z
  have hI : ∀ z, finiteMutualInformation (channelJoint (W z) p) =
      shannonEntropy p + shannonEntropy ((J z).map Prod.snd) - shannonEntropy (J z) := fun z ↦ by
    rw [finiteMutualInformation_eq, channelJoint_fst]
  rw [finiteMutualInformation_eq, hfst, PMF.bind_const]
  simp_rw [hI]
  have hw := sum_toReal_eq_one w
  have hs : ∑ z, (w z).toReal * (shannonEntropy p + shannonEntropy ((J z).map Prod.snd) -
      shannonEntropy (J z)) = shannonEntropy p * ∑ z, (w z).toReal +
      ∑ z, (w z).toReal * shannonEntropy ((J z).map Prod.snd) -
      ∑ z, (w z).toReal * shannonEntropy (J z) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hs, hw]
  linarith

-- The two-point law with weight `t` on `true`.
private noncomputable def boolLaw (t : ℝ≥0) (ht : t ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun z ↦ cond z (t : ℝ≥0∞) ((1 - t : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← ENNReal.coe_add,
      add_tsub_cancel_of_le ht, ENNReal.coe_one])

private theorem finiteRateDistortion_convex [Fintype α] [Fintype β] (p : PMF α)
    (d : α → β → ℝ≥0) (a b : ℝ) (t : ℝ≥0) (ht : t ≤ 1) :
    finiteRateDistortion p d (t * a + (1 - (t : ℝ)) * b) ≤
      (t : ℝ≥0∞) * finiteRateDistortion p d a +
        ((1 - t : ℝ≥0) : ℝ≥0∞) * finiteRateDistortion p d b := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne t 1 with rfl | ht1
  · simp
  have hlt : t < 1 := lt_of_le_of_ne ht ht1
  have h1t : ((1 - t : ℝ≥0) : ℝ) = 1 - t := by rw [NNReal.coe_sub ht, NNReal.coe_one]
  have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  have key : ∀ W₁ : α → PMF β, distortionMean d (channelJoint W₁ p) ≤ a →
      ∀ W₂ : α → PMF β, distortionMean d (channelJoint W₂ p) ≤ b →
      finiteRateDistortion p d (t * a + (1 - (t : ℝ)) * b) ≤
        (t : ℝ≥0∞) * ENNReal.ofReal (finiteMutualInformation (channelJoint W₁ p)) +
          ((1 - t : ℝ≥0) : ℝ≥0∞) *
            ENNReal.ofReal (finiteMutualInformation (channelJoint W₂ p)) := by
    intro W₁ h₁ W₂ h₂
    have hw : ∀ z, ((boolLaw t ht) z).toReal = cond z (t : ℝ) (1 - t) := by
      intro z; cases z
      · change (((1 - t : ℝ≥0) : ℝ≥0∞)).toReal = 1 - t
        rw [ENNReal.coe_toReal, h1t]
      · change ((t : ℝ≥0∞)).toReal = t
        rw [ENNReal.coe_toReal]
    have hmix : channelJoint (fun x ↦ (boolLaw t ht).bind fun z ↦ cond z W₁ W₂ x) p =
        (boolLaw t ht).bind fun z ↦ channelJoint (cond z W₁ W₂) p := by
      simp only [channelJoint, PMF.map_bind]; exact PMF.bind_comm p _ _
    have hD := distortionMean_bind d (boolLaw t ht) (fun z ↦ channelJoint (cond z W₁ W₂) p)
    rw [← hmix, Fintype.sum_bool, hw, hw] at hD
    have hmI := finiteMutualInformation_mix_le p (boolLaw t ht) (fun z ↦ cond z W₁ W₂)
    rw [Fintype.sum_bool, hw, hw] at hmI
    simp only [Bool.cond_true, Bool.cond_false] at hD hmI
    have hI₁ := finiteMutualInformation_nonneg (channelJoint W₁ p)
    have hI₂ := finiteMutualInformation_nonneg (channelJoint W₂ p)
    refine le_trans (show finiteRateDistortion p d _ ≤ ENNReal.ofReal (finiteMutualInformation
      (channelJoint (fun x ↦ (boolLaw t ht).bind fun z ↦ cond z W₁ W₂ x) p)) from
        iInf_le_of_le (fun x ↦ (boolLaw t ht).bind fun z ↦ cond z W₁ W₂ x)
          (iInf_le_of_le ?_ le_rfl)) ?_
    · change distortionMean d (channelJoint _ p) ≤ _
      rw [hD]
      have h1 := sub_nonneg.mpr ht'
      nlinarith [mul_le_mul_of_nonneg_left h₁ (NNReal.coe_nonneg t),
        mul_le_mul_of_nonneg_left h₂ h1]
    · refine (ENNReal.ofReal_le_ofReal hmI).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg t) hI₁)
          (mul_nonneg (sub_nonneg.mpr ht') hI₂),
        ENNReal.ofReal_mul (NNReal.coe_nonneg t), ENNReal.ofReal_mul (sub_nonneg.mpr ht'), ← h1t,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  have hu0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht0
  have hv0 : ((1 - t : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (tsub_pos_of_lt hlt).ne'
  have hR : ∀ D, finiteRateDistortion p d D = ⨅ (W : α → PMF β)
      (_ : distortionMean d (channelJoint W p) ≤ D),
      ENNReal.ofReal (finiteMutualInformation (channelJoint W p)) := fun D ↦ rfl
  rw [hR a, hR b]
  simp only [ENNReal.mul_iInf_of_ne hu0 ENNReal.coe_ne_top,
    ENNReal.mul_iInf_of_ne hv0 ENNReal.coe_ne_top, ENNReal.iInf_add, ENNReal.add_iInf,
    le_iInf_iff]
  intros
  apply key <;> assumption

-- Each letter of a block of independent letters has the letter law.
private theorem iidTuple_map_eval [Fintype α] (p : PMF α) (n : ℕ) (i : Fin n) :
    (p.iidTuple n).map (fun x ↦ x i) = p := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype]
  have key : ∀ x : Fin n → α, (if a = x i then p.iidTuple n x else 0) =
      ∏ j, (if j = i then (if x j = a then p (x j) else 0) else p (x j)) := by
    intro x
    split_ifs with h
    · rw [PMF.iidTuple_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj; simp [h.symm]
      · simp [hj]
    · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm h])).symm
  simp_rw [key]
  have h := Finset.prod_univ_sum (fun _ : Fin n ↦ (Finset.univ : Finset α))
    (fun j b ↦ if j = i then (if b = a then p b else 0) else p b)
  rw [Fintype.piFinset_univ] at h
  have hp := p.tsum_coe
  rw [tsum_fintype] at hp
  rw [← h, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, hp]
  · simp

-- Conditioning on a function of the observation leaves at least as much uncertainty.
private theorem condEntropy_le_map [Fintype α] [Fintype β] [Fintype γ] (μ : PMF (α × β))
    (g : β → γ) :
    shannonEntropy μ - shannonEntropy (μ.map Prod.snd) ≤
      shannonEntropy (μ.map fun s ↦ (s.1, g s.2)) - shannonEntropy (μ.map fun s ↦ g s.2) := by
  have h0 := finiteConditionalMutualInformation_nonneg (μ.map fun s ↦ (s.1, s.2, g s.2))
  rw [finiteConditionalMutualInformation_eq,
    shannonEntropy_map_of_injective μ (fun s ↦ (s.1, s.2, g s.2)) (fun s s' h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)] at h0
  simp only [PMF.map_comp, Function.comp_def] at h0
  have e : shannonEntropy (μ.map fun s ↦ (s.2, g s.2)) = shannonEntropy (μ.map Prod.snd) := by
    rw [show (fun s : α × β ↦ (s.2, g s.2)) = (fun b ↦ (b, g b)) ∘ Prod.snd from rfl,
      ← PMF.map_comp, shannonEntropy_map_of_injective _ _ (fun b b' h ↦ (Prod.mk.inj h).1)]
  linarith

-- A joint law whose first marginal is `p` comes from a channel.
private theorem exists_channel [Finite α] [Finite β] [Nonempty β] (p : PMF α)
    (q : PMF (α × β)) (hq : q.map Prod.fst = p) : ∃ W : α → PMF β, channelJoint W p = q := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hsum : ∀ x, ∑ y, q (x, y) = p x := fun x ↦ by rw [← map_fst_apply, hq]
  refine ⟨fun x ↦ if hx : p x = 0 then PMF.pure (Classical.arbitrary β) else
    PMF.ofFintype (fun y ↦ q (x, y) / p x) (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hsum, ENNReal.mul_inv_cancel hx (p.apply_ne_top x)]), ?_⟩
  ext ⟨x, y⟩
  rw [channelJoint_apply]
  by_cases hx : p x = 0
  · have hq0 : q (x, y) = 0 := le_antisymm ((Finset.single_le_sum (f := fun y' ↦ q (x, y'))
      (fun _ _ ↦ bot_le) (Finset.mem_univ y)).trans ((hsum x).trans hx).le) bot_le
    rw [hq0]; simp [hx]
  · simp only [hx, ↓reduceDIte, PMF.ofFintype_apply]
    exact ENNReal.mul_div_cancel hx (p.apply_ne_top x)

-- The reconstruction depends on the source only through the message.
private theorem codeLaw_markov {A B : Type*} [Fintype A] [Fintype B] {M : ℕ} (P : PMF A)
    (enc : A → PMF (Fin M)) (dec : Fin M → PMF B) :
    finiteConditionalMutualInformation ((channelJoint (fun x ↦ channelJoint dec (enc x)) P).map
      fun t ↦ (t.1, t.2.2, t.2.1)) = 0 := by
  set code := channelJoint (fun x ↦ channelJoint dec (enc x)) P with hcode
  have hperm : Function.Injective (fun t : A × Fin M × B ↦ (t.1, t.2.2, t.2.1)) :=
    fun s s' h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
  have hXM : code.map (fun t ↦ (t.1, t.2.1)) = channelJoint enc P := by
    change (P.bind fun x ↦ (channelJoint dec (enc x)).map (Prod.mk x)).map
      (fun t ↦ (t.1, t.2.1)) = P.bind fun x ↦ (enc x).map (Prod.mk x)
    rw [PMF.map_bind]
    congr 1
    funext x
    rw [PMF.map_comp, show ((fun t : A × Fin M × B ↦ (t.1, t.2.1)) ∘ Prod.mk x) =
      Prod.mk x ∘ Prod.fst from rfl, ← PMF.map_comp, channelJoint_fst]
  have hM : code.map (fun t ↦ t.2.1) = P.bind enc := by
    rw [show (fun t : A × Fin M × B ↦ t.2.1) = Prod.snd ∘ (fun t ↦ (t.1, t.2.1)) from rfl,
      ← PMF.map_comp, hXM]
    change (P.bind fun x ↦ (enc x).map (Prod.mk x)).map Prod.snd = P.bind enc
    rw [PMF.map_bind]
    congr 1
    funext x
    rw [PMF.map_comp]
    exact PMF.map_id (enc x)
  have hMY : code.map (fun t ↦ t.2) = channelJoint dec (P.bind enc) := by
    change (P.bind fun x ↦ (channelJoint dec (enc x)).map (Prod.mk x)).map (fun t ↦ t.2) =
      (P.bind enc).bind fun m ↦ (dec m).map (Prod.mk m)
    rw [PMF.map_bind, PMF.bind_bind]
    congr 1
    funext x
    rw [PMF.map_comp]
    exact PMF.map_id _
  have hYM : shannonEntropy (code.map fun t ↦ (t.2.2, t.2.1)) =
      shannonEntropy (code.map fun t ↦ t.2) := by
    rw [show (fun t : A × Fin M × B ↦ (t.2.2, t.2.1)) = Prod.swap ∘ (fun t ↦ t.2) from rfl,
      ← PMF.map_comp, shannonEntropy_map_of_injective _ _ Prod.swap_injective]
  have hHXM : shannonEntropy (channelJoint enc P) =
      shannonEntropy P + ∑ x, (P x).toReal * shannonEntropy (enc x) := by
    rw [shannonEntropy_eq_add_finiteConditionalEntropy, channelJoint_fst, entropy_observed]
  have hHMY : shannonEntropy (channelJoint dec (P.bind enc)) = shannonEntropy (P.bind enc) +
      ∑ m, ((P.bind enc) m).toReal * shannonEntropy (dec m) := by
    rw [shannonEntropy_eq_add_finiteConditionalEntropy, channelJoint_fst, entropy_observed]
  have hHcode : shannonEntropy code = shannonEntropy P + ∑ x, (P x).toReal *
      (shannonEntropy (enc x) + ∑ m, ((enc x) m).toReal * shannonEntropy (dec m)) := by
    rw [hcode, shannonEntropy_eq_add_finiteConditionalEntropy, channelJoint_fst, entropy_observed]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shannonEntropy_eq_add_finiteConditionalEntropy, channelJoint_fst, entropy_observed]
  rw [finiteConditionalMutualInformation_eq]
  simp only [PMF.map_comp, Function.comp_def]
  rw [shannonEntropy_map_of_injective _ _ hperm, hYM, hXM, hM, hMY, hHXM, hHMY, hHcode]
  simp_rw [PMF.toReal_bind_apply_of_fintype]
  have hb : ∑ m, (∑ x, (P x).toReal * ((enc x) m).toReal) * shannonEntropy (dec m) =
      ∑ x, (P x).toReal * ∑ m, ((enc x) m).toReal * shannonEntropy (dec m) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hb]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

-- For a product source, the block information is at least the sum of the letter informations.
private theorem sum_finiteMutualInformation_le [Fintype α] [Finite β] (p : PMF α) (n : ℕ)
    (Q : PMF ((Fin n → α) × (Fin n → β))) (hQ : Q.map Prod.fst = p.iidTuple n) :
    ∑ i, finiteMutualInformation (Q.map fun s ↦ (s.1 i, s.2 i)) ≤ finiteMutualInformation Q := by
  classical
  have := Fintype.ofFinite β
  have hcoord : ∀ i, Q.map (fun t ↦ t.1 i) = p := fun i ↦ by
    rw [show (fun t : (Fin n → α) × (Fin n → β) ↦ t.1 i) = (fun x ↦ x i) ∘ Prod.fst from rfl,
      ← PMF.map_comp, hQ, iidTuple_map_eval]
  have hind : ∀ x, Q.map Prod.fst x = ∏ i, Q.map (fun t ↦ t.1 i) (x i) := fun x ↦ by
    rw [hQ, PMF.iidTuple_apply]
    simp only [hcoord]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
    (sum_finiteMutualInformation_le_of_independent_inputs Q hind).1
  have h := condEntropy_le_map (Q.map fun t ↦ (t.1 i, t.2)) (fun y ↦ y i)
  simp only [PMF.map_comp, Function.comp_def] at h
  simp only [finiteMutualInformation_eq, PMF.map_comp, Function.comp_def]
  linarith

/-- The finite-alphabet rate-distortion function is nonincreasing and convex (including
infeasible budgets), and a block code attaining a distortion budget has at least this rate.
The blocklength and message count are positive. The two logarithms use the same bit unit. -/
theorem finiteLossySourceConverse {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (p : PMF X) (d : X → Y → ℝ≥0) :
    Antitone (finiteRateDistortion p d) ∧
    (∀ (a b : ℝ) (t : ℝ≥0), t ≤ 1 →
      finiteRateDistortion p d (t * a + (1 - (t : ℝ)) * b) ≤
        (t : ℝ≥0∞) * finiteRateDistortion p d a +
          ((1 - t : ℝ≥0) : ℝ≥0∞) * finiteRateDistortion p d b) ∧
    (∀ (n M : ℕ), 0 < n → 0 < M →
      ∀ (enc : (Fin n → X) → PMF (Fin M)) (dec : Fin M → PMF (Fin n → Y)) (D : ℝ),
        (∑ x : Fin n → X, (∏ i, (p (x i)).toReal) *
          ∑ m : Fin M, ((enc x) m).toReal *
            ∑ y : Fin n → Y, ((dec m) y).toReal * ((∑ i, (d (x i) (y i) : ℝ)) / n)) ≤ D →
          finiteRateDistortion p d D ≤ ENNReal.ofReal (Real.logb 2 M / n)) := by
  refine ⟨finiteRateDistortion_antitone p d,
    fun a b t ht ↦ finiteRateDistortion_convex p d a b t ht, ?_⟩
  intro n M hn hM enc dec D hD
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set code := channelJoint (fun x ↦ channelJoint dec (enc x)) (p.iidTuple n) with hcode
  set Q : Fin n → PMF (X × Y) := fun i ↦ code.map fun t ↦ (t.1 i, t.2.2 i) with hQ
  have hQfst : ∀ i, (Q i).map Prod.fst = p := fun i ↦ by
    rw [hQ, PMF.map_comp, show (Prod.fst ∘ fun t : (Fin n → X) × Fin M × (Fin n → Y) ↦
      (t.1 i, t.2.2 i)) = (fun x ↦ x i) ∘ Prod.fst from rfl, ← PMF.map_comp, hcode,
      channelJoint_fst, iidTuple_map_eval]
  choose W hW using fun i ↦ exists_channel p (Q i) (hQfst i)
  have hw : ∀ i, ((PMF.uniformFintype (Fin n)) i).toReal = (n : ℝ)⁻¹ := fun i ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  -- The hypothesis is the mean of the per-letter distortions.
  have hexp : ∀ i, distortionMean d (Q i) =
      ∑ s, (code s).toReal * (d (s.1 i) (s.2.2 i) : ℝ) := fun i ↦
    (sum_toReal_mul_comp code (fun t ↦ (t.1 i, t.2.2 i)) (fun ab ↦ (d ab.1 ab.2 : ℝ))).symm
  have hsum : ∑ i, distortionMean d (Q i) =
      ∑ s, (code s).toReal * ∑ i, (d (s.1 i) (s.2.2 i) : ℝ) := by
    simp_rw [hexp, Finset.mul_sum]
    exact Finset.sum_comm
  have hhyp : (∑ x : Fin n → X, (∏ i, (p (x i)).toReal) * ∑ m : Fin M, ((enc x) m).toReal *
      ∑ y : Fin n → Y, ((dec m) y).toReal * ((∑ i, (d (x i) (y i) : ℝ)) / n)) =
      (∑ i, distortionMean d (Q i)) / n := by
    rw [hsum, Finset.sum_div]
    simp only [Fintype.sum_prod_type, hcode, channelJoint_apply, ENNReal.toReal_mul,
      PMF.iidTuple_apply, ENNReal.toReal_prod, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  -- The uniform mixture of the letter channels meets the budget.
  have hmj : channelJoint (fun x ↦ (PMF.uniformFintype (Fin n)).bind fun i ↦ W i x) p =
      (PMF.uniformFintype (Fin n)).bind fun i ↦ channelJoint (W i) p := by
    simp only [channelJoint, PMF.map_bind]; exact PMF.bind_comm p _ _
  have hfeas : distortionMean d
      (channelJoint (fun x ↦ (PMF.uniformFintype (Fin n)).bind fun i ↦ W i x) p) ≤ D := by
    rw [hmj, distortionMean_bind]
    simp_rw [hW, hw]
    rw [← Finset.mul_sum, inv_mul_eq_div, ← hhyp]
    exact hD
  have hmix := finiteMutualInformation_mix_le p (PMF.uniformFintype (Fin n)) W
  simp_rw [hW, hw] at hmix
  -- Data processing through the message, then the size of the message set.
  have hdpi := finiteMutualInformation_le_left_of_markov code (codeLaw_markov _ enc dec)
  have hXM : finiteMutualInformation (code.map fun t ↦ (t.1, t.2.1)) ≤ Real.logb 2 M := by
    rw [finiteMutualInformation_eq]
    have h1 := shannonEntropy_map_le (code.map fun t ↦ (t.1, t.2.1)) Prod.fst
    have h2 := shannonEntropy_le_logb_card ((code.map fun t ↦ (t.1, t.2.1)).map Prod.snd)
    rw [Fintype.card_fin] at h2
    linarith
  have hsl := sum_finiteMutualInformation_le p n (code.map fun t ↦ (t.1, t.2.2))
    (by rw [PMF.map_comp]; exact channelJoint_fst _ _)
  simp only [PMF.map_comp, Function.comp_def] at hsl
  refine le_trans (show finiteRateDistortion p d D ≤ ENNReal.ofReal (finiteMutualInformation
    (channelJoint (fun x ↦ (PMF.uniformFintype (Fin n)).bind fun i ↦ W i x) p)) from
      iInf_le_of_le (fun x ↦ (PMF.uniformFintype (Fin n)).bind fun i ↦ W i x)
        (iInf_le_of_le hfeas le_rfl)) (ENNReal.ofReal_le_ofReal (hmix.trans ?_))
  rw [← Finset.mul_sum, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hsl.trans (hdpi.trans hXM)) (Nat.cast_nonneg n)

end InformationTheory
