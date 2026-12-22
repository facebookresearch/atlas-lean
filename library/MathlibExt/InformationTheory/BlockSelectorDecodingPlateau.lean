/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith



open Filter Topology
open scoped BigOperators ENNReal

namespace InformationTheory
namespace BlockSelector

private abbrev Weight := Set.Icc (0 : ℝ) 1

variable {A M : Type*}

private theorem mass_sum {J : Type*} [Fintype J] (p : PMF J) :
    (∑ j, (p j).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun j _ => p.apply_ne_top j),
    ← tsum_fintype (L := .unconditional J), p.tsum_coe, ENNReal.toReal_one]

private theorem mass_le_one {J : Type*} [Finite J] (p : PMF J) (j : J) :
    (p j).toReal ≤ 1 := by
  classical
  let _ := Fintype.ofFinite J
  calc
    _ ≤ ∑ i, (p i).toReal :=
      Finset.single_le_sum (f := fun i => (p i).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
    _ = 1 := mass_sum p

variable [Fintype A]

private noncomputable def channel (θ : Weight) (Q : PMF A) (x : A) : PMF A :=
  PMF.ofFintype
    (fun y => ENNReal.ofReal
      (θ.val * ((PMF.pure x) y).toReal + (1 - θ.val) * (Q y).toReal))
    (by
      have hn (y : A) :
          0 ≤ θ.val * ((PMF.pure x) y).toReal + (1 - θ.val) * (Q y).toReal :=
        add_nonneg (mul_nonneg θ.property.1 ENNReal.toReal_nonneg)
          (mul_nonneg (sub_nonneg.mpr θ.property.2) ENNReal.toReal_nonneg)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hn y)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mass_sum, mul_one]
      simp)

private theorem channel_real (θ : Weight) (Q : PMF A) (x y : A) :
    ((channel θ Q x) y).toReal =
      θ.val * ((PMF.pure x) y).toReal + (1 - θ.val) * (Q y).toReal := by
  exact ENNReal.toReal_ofReal (add_nonneg
    (mul_nonneg θ.property.1 ENNReal.toReal_nonneg)
    (mul_nonneg (sub_nonneg.mpr θ.property.2) ENNReal.toReal_nonneg))

private theorem delta_sum (p : PMF A) (y : A) :
    (∑ x, (p x).toReal * ((PMF.pure x) y).toReal) = (p y).toReal := by
  classical
  rw [Finset.sum_eq_single y]
  · simp [PMF.pure_apply]
  · intro x _ hxy
    simp [PMF.pure_apply, Ne.symm hxy]
  · simp

private theorem output_mass (θ : Weight) (Q p : PMF A) (y : A) :
    (∑ x, (p x).toReal * ((channel θ Q x) y).toReal) =
      θ.val * (p y).toReal + (1 - θ.val) * (Q y).toReal := by
  simp_rw [channel_real]
  calc
    _ = θ.val * (∑ x, (p x).toReal * ((PMF.pure x) y).toReal) +
          ((1 - θ.val) * (Q y).toReal) * ∑ x, (p x).toReal := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [delta_sum, mass_sum, mul_one]

variable [Fintype M]

private noncomputable def success (θ : Weight) (Q : PMF A)
    (E : M → PMF A) (D : A → PMF M) : ℝ :=
  (∑ m, ∑ y, (∑ x, ((E m) x).toReal * ((channel θ Q x) y).toReal) *
    ((D y) m).toReal) / (Fintype.card M : ℝ)

-- Total success on the noiseless branch before division by message count.
private noncomputable def identityScore (E : M → PMF A) (D : A → PMF M) : ℝ :=
  ∑ m, ∑ y, ((E m) y).toReal * ((D y) m).toReal

private theorem noise_score (Q : PMF A) (D : A → PMF M) :
    (∑ m, ∑ y, (Q y).toReal * ((D y) m).toReal) = 1 := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, mass_sum, mul_one]

private theorem success_eq (θ : Weight) (Q : PMF A) (E : M → PMF A) (D : A → PMF M) :
    success θ Q E D =
      (θ.val * identityScore E D + (1 - θ.val)) / (Fintype.card M : ℝ) := by
  unfold success
  simp_rw [output_mass]
  calc
    _ = (θ.val * identityScore E D +
          (1 - θ.val) * (∑ m, ∑ y, (Q y).toReal * ((D y) m).toReal)) /
            (Fintype.card M : ℝ) := by
      simp only [identityScore, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by rw [noise_score, mul_one]

private theorem score_swap (E : M → PMF A) (D : A → PMF M) :
    identityScore E D = identityScore D E := by
  unfold identityScore
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m _ => mul_comm _ _

private theorem score_le_messages (E : M → PMF A) (D : A → PMF M) :
    identityScore E D ≤ (Fintype.card M : ℝ) := by
  calc
    _ ≤ ∑ m, ∑ y, ((E m) y).toReal := by
      refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun y _ => ?_
      calc
        _ ≤ ((E m) y).toReal * 1 :=
          mul_le_mul_of_nonneg_left (mass_le_one (D y) m) ENNReal.toReal_nonneg
        _ = _ := mul_one _
    _ = _ := by simp [mass_sum]

private theorem score_le (E : M → PMF A) (D : A → PMF M) :
    identityScore E D ≤ min (Fintype.card M : ℝ) (Fintype.card A : ℝ) := by
  apply le_min (score_le_messages E D)
  rw [score_swap]
  exact score_le_messages D E

private theorem score_left_inverse (f : M → A) (g : A → M)
    (h : Function.LeftInverse g f) :
    identityScore (fun m => PMF.pure (f m)) (fun y => PMF.pure (g y)) =
      (Fintype.card M : ℝ) := by
  classical
  have row (m : M) :
      (∑ y : A, ((PMF.pure (f m)) y).toReal * ((PMF.pure (g y)) m).toReal) = 1 := by
    rw [Finset.sum_eq_single (f m)]
    · simp [PMF.pure_apply, h m]
    · intro y _ hy
      simp [PMF.pure_apply, hy]
    · simp
  unfold identityScore
  simp only [row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private theorem deterministic_attainment [Nonempty M] [Nonempty A] :
    ∃ (f : M → A) (g : A → M),
      identityScore (fun m => PMF.pure (f m)) (fun y => PMF.pure (g y)) =
        min (Fintype.card M : ℝ) (Fintype.card A : ℝ) := by
  classical
  rcases le_total (Fintype.card M) (Fintype.card A) with h | h
  · let f : M ↪ A := Classical.choice (Function.Embedding.nonempty_of_card_le h)
    let g : A → M := Function.invFun f
    refine ⟨f, g, ?_⟩
    rw [min_eq_left (by exact_mod_cast h : (Fintype.card M : ℝ) ≤ Fintype.card A)]
    exact score_left_inverse f g (Function.leftInverse_invFun f.injective)
  · let g : A ↪ M := Classical.choice (Function.Embedding.nonempty_of_card_le h)
    let f : M → A := Function.invFun g
    refine ⟨f, g, ?_⟩
    rw [min_eq_right (by exact_mod_cast h : (Fintype.card A : ℝ) ≤ Fintype.card M),
      score_swap]
    exact score_left_inverse g f (Function.leftInverse_invFun g.injective)

private noncomputable def optimum (θ : Weight) (m a : ℕ) : ℝ :=
  (θ.val * min (m : ℝ) (a : ℝ) + (1 - θ.val)) / (m : ℝ)

end BlockSelector

open BlockSelector

private theorem finite_opt {M A : Type*} [Fintype M] [Fintype A]
    [Nonempty M] [Nonempty A] (θ : Weight) (Q : PMF A) :
    IsGreatest {s : ℝ | ∃ (E : M → PMF A) (D : A → PMF M), success θ Q E D = s}
      (optimum θ (Fintype.card M) (Fintype.card A)) ∧
    ∃ (f : M → A) (g : A → M),
      success θ Q (fun m => PMF.pure (f m)) (fun y => PMF.pure (g y)) =
        optimum θ (Fintype.card M) (Fintype.card A) := by
  obtain ⟨f, g, hfg⟩ := BlockSelector.deterministic_attainment (M := M) (A := A)
  have hdet :
      success θ Q (fun m => PMF.pure (f m)) (fun y => PMF.pure (g y)) =
        optimum θ (Fintype.card M) (Fintype.card A) := by
    rw [BlockSelector.success_eq, hfg, optimum]
  refine ⟨⟨⟨_, _, hdet⟩, ?_⟩, ⟨f, g, hdet⟩⟩
  rintro _ ⟨E, D, rfl⟩
  rw [BlockSelector.success_eq, optimum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left (BlockSelector.score_le E D) θ.property.1) _

private theorem block_selector_binary_error_limit (θ : Weight) :
    Tendsto (fun n : ℕ => 1 - optimum θ (2 ^ n) (2 ^ n)) atTop (𝓝 (1 - θ.val)) := by
  have heq (n : ℕ) : optimum θ (2 ^ n) (2 ^ n) =
      θ.val + (1 - θ.val) / (2 : ℝ) ^ n := by
    unfold optimum
    rw [min_self]
    push_cast
    have hd : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hd]
  have hp : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hz : Tendsto (fun n : ℕ => (1 - θ.val) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := 1 - θ.val)).div_atTop hp
  have hs : Tendsto (fun n : ℕ => θ.val + (1 - θ.val) / (2 : ℝ) ^ n)
      atTop (𝓝 (θ.val + 0)) := (tendsto_const_nhds (x := θ.val)).add hz
  simpa only [heq, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hs

/-- **A hidden copy-or-redraw switch gives an exact finite decoding plateau.**
With probability $\theta\in[0,1]$ the whole input word is copied; otherwise the output is
sampled from an input-independent law $Q$. For $m>0$ equiprobable messages and $a>0$ words, the
largest average success is $[\theta\min(m,a)+1-\theta]/m$, attained by deterministic encoding
and decoding. Thus at one bit per binary symbol ($m=a=2^n$) the best error tends to $1-\theta$,
which is below one when $\theta>0$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.18(b,d), (IV.5), p. 465, asks for a capacity converse
and failure of the strong converse for a fair blockwise mixture. The exact finite optimum
and full-rate error limit for a noiseless branch mixed with independent redraw are proved
here for all mixing probabilities.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem block_selector_decoding_plateau {M A : Type*} [Fintype M] [Fintype A]
    [Nonempty M] [Nonempty A] (θ : Set.Icc (0 : ℝ) 1) (Q : PMF A) :
    let S := fun (E : M → PMF A) (D : A → PMF M) =>
      (∑ m,∑ y, (θ.val*((E m) y).toReal+(1-θ.val)*(Q y).toReal)*((D y) m).toReal) /
        (Fintype.card M:ℝ)
    let V := fun m a : ℕ => (θ.val * min (m:ℝ) (a:ℝ) + (1-θ.val))/m
    IsGreatest {s : ℝ | ∃ E D, S E D = s} (V (Fintype.card M) (Fintype.card A)) ∧
      (∃ (f : M → A) (g : A → M), S (fun m => PMF.pure (f m)) (fun y => PMF.pure (g y)) =
        V (Fintype.card M) (Fintype.card A)) ∧
      Tendsto (fun n : ℕ => 1-V (2^n) (2^n)) atTop (𝓝 (1-θ.val)) := by
  intro S V
  have eq (E : M → PMF A) (D : A → PMF M) : success θ Q E D = S E D := by
    unfold success; simp_rw [BlockSelector.output_mass];rfl
  have h := finite_opt (M := M) θ Q
  simp_rw [eq] at h
  exact ⟨h.1,h.2,block_selector_binary_error_limit θ⟩

end InformationTheory
