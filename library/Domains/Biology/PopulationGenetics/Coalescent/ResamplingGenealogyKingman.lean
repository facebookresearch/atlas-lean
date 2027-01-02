/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.ResamplingGenealogy
public import Mathlib.Basic.Real.ENatENNReal
import MathlibExt.Analysis.Normed.Algebra.TrotterProductFormula
import MathlibExt.RingTheory.Polynomial.BernsteinConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Kingman limit under random assignment

Condition on all offspring counts by averaging finite histories. The horizon used in the
proof is deterministic. On prefixes that reach the last observation, the counts fix all
observation indices. The partition transitions can then be compared with the Kingman
semigroup one generation at a time, even if the counts depend on one another.

The credits in the theorem below are inherited (not read; unverified).
-/

noncomputable section

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace WantedExt.Biology.PopulationGenetics.Coalescent.ResamplingGenealogyKingmanWanted

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.CanningsKingman
open Domains.Biology.PopulationGenetics.Coalescent.ResamplingGenealogy
open Cannings CanningsModel

variable {n N h k : ℕ}

private abbrev Parent (N : ℕ) := Fin N → Fin N
private abbrev History (N : ℕ) := ℕ → Parent N

-- The conditional law of one generation, before any relabeling of the parents.
private def mass (f g : Parent N) : ℝ :=
  if offspring f = offspring g then
    (#{a : Parent N | offspring a = offspring g} : ℝ)⁻¹ else 0

private lemma mass_nonneg (f g : Parent N) : 0 ≤ mass f g := by
  unfold mass
  split <;> positivity

private lemma sum_mass (f : Parent N) : ∑ g, mass f g = 1 := by
  let S : Finset (Parent N) := {g | offspring g = offspring f}
  have hS : S.Nonempty := ⟨f, by simp [S]⟩
  have e (g : Parent N) : mass f g = if offspring g = offspring f then (S.card : ℝ)⁻¹ else 0 := by
    by_cases hg : offspring g = offspring f
    · simp [mass, hg, S]
    simp [mass, hg, Ne.symm hg]
  simp_rw [e]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hS.card_pos.ne' : (S.card : ℝ) ≠ 0)

private def pad (z : Fin h → Parent N) : History N :=
  fun r => if hr : r < h then z ⟨r, hr⟩ else id

private def firstMaps (h : ℕ) (a : History N) : Fin h → Parent N := fun i => a i

private def Reads (h : ℕ) {β : Type*} (F : History N → β) : Prop :=
  ∀ a b, (∀ r < h, a r = b r) → F a = F b

private lemma Reads.mono {β : Type*} {F : History N → β} (hf : Reads h F) (hk : h ≤ k) :
    Reads k F := fun a b he => hf a b fun i hi => he i (hi.trans_le hk)

private lemma Reads.pad_firstMaps {β : Type*} {F : History N → β} (hf : Reads h F) (a : History N) :
    F (pad (firstMaps h a)) = F a := hf _ _ fun r hr => by simp [pad, hr, firstMaps]

private def avg (a : History N) (h : ℕ) (F : History N → ℝ) : ℝ :=
  ∑ z : Fin h → Parent N, (∏ i : Fin h, mass (a i) (z i)) * F (pad z)

private lemma pad_snoc (z : Fin h → Parent N) (g : Parent N) :
    pad (Fin.snoc z g) = Function.update (pad z) h g := by
  funext r
  rcases lt_trichotomy r h with hr | rfl | hr
  · rw [Function.update_of_ne hr.ne, pad, dite_eq_left (by omega), pad, dite_eq_left hr]
    exact Fin.snoc_castSucc (α := fun _ => Parent N) g z ⟨r, hr⟩
  · rw [Function.update_self, pad, dite_eq_left (by omega)]
    exact Fin.snoc_last (α := fun _ => Parent N) g z
  · simp [pad, Function.update_of_ne hr.ne', hr.not_gt, show ¬r < h + 1 by omega]

private lemma avg_succ (a : History N) (h : ℕ) (F : History N → ℝ) :
    avg a (h + 1) F = avg a h fun b => ∑ g, mass (a h) g * F (Function.update b h g) := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (h + 1) => Parent N)),
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  simp [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, pad_snoc, mul_assoc]

private lemma avg_of_le (a : History N) {F : History N → ℝ} (hf : Reads h F) (hk : h ≤ k) :
    avg a k F = avg a h F := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [avg_succ, ← ih]
    congr 1
    ext b
    have e (g) : F (Function.update b k g) = F b := by
      exact hf _ _ fun r hr => Function.update_of_ne (hr.trans_le hk).ne _ _
    simp_rw [e, ← sum_mul, sum_mass, one_mul]

private lemma avg_zero (a : History N) (F : History N → ℝ) :
    avg a 0 F = F (fun _ => id) := by
  have he (z : Fin 0 → Parent N) : pad z = fun _ => id := by funext; simp [pad]
  simp [avg, he]

section Conditioning

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → History N}

private lemma reads_measurable {β : Type*} [MeasurableSpace β] (hA : Measurable A)
    {F : History N → β} (hf : Reads h F) : Measurable fun ω => F (A ω) := by
  have hp : Measurable fun ω => firstMaps h (A ω) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_iff.mp hA) i
  simpa only [Function.comp_def, hf.pad_firstMaps] using
    (measurable_of_finite fun z : Fin h → Parent N => F (pad z)).comp hp

-- Apply the assumption at a fixed finite set of steps. The clock need not be independent
-- of these steps, and no stopping rule occurs inside the conditional expectation.
private lemma integral_avg (hA : Measurable A) (hr : RandomAssignment μ A)
    {F : History N → ℝ} (hf : Reads h F) :
    (∫ ω, F (A ω) ∂μ) = ∫ ω, avg (A ω) h F ∂μ := by
  let m := MeasurableSpace.comap (fun ω r => offspring (A ω r)) inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ := by
    apply Measurable.comap_le
    exact measurable_pi_iff.mpr fun r =>
      (measurable_of_finite (offspring (N := N))).comp (measurable_pi_iff.mp hA r)
  let event (z : Fin h → Parent N) := {ω | firstMaps h (A ω) = z}
  let q (z : Fin h → Parent N) (ω : Ω) := ∏ i : Fin h, mass (A ω i) (z i)
  have hq (z : Fin h → Parent N) : μ[(event z).indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ] q z := by
    have he : event z = {ω | ∀ r ∈ range h, A ω r = pad z r} := by
      ext ω
      simp only [event, Set.mem_ofPred_eq, funext_iff, firstMaps, mem_range]
      constructor
      · intro hh r hr'
        simpa [pad, hr'] using hh ⟨r, hr'⟩
      · intro hh i
        simpa [pad, i.isLt] using hh i.val i.isLt
    rw [he]
    have h0 := hr (range h) (pad z)
    filter_upwards [h0] with ω hw
    rw [hw, Finset.prod_range]
    simp [pad, q, mass]
  have he (z : Fin h → Parent N) : MeasurableSet (event z) := by
    have hp : Measurable fun ω => firstMaps h (A ω) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_iff.mp hA) i
    exact hp (measurableSet_singleton z)
  have expand (ω : Ω) : F (A ω) = ∑ z : Fin h → Parent N,
      (event z).indicator (fun _ => (1 : ℝ)) ω * F (pad z) := by
    simp [event, Set.indicator, hf.pad_firstMaps]
  conv_lhs => arg 2; ext ω; rw [expand ω]
  change _ = ∫ ω, ∑ z : Fin h → Parent N, q z ω * F (pad z) ∂μ
  rw [integral_finsetSum _ (fun z _ => ((integrable_const _).indicator (he z)).mul_const _),
    integral_finsetSum _ (fun z _ => (integrable_condExp.congr (hq z)).mul_const _)]
  refine sum_congr rfl fun z _ => ?_
  rw [integral_mul_const, integral_mul_const, ← integral_congr_ae (hq z), integral_condExp hm]

end Conditioning

-- Conditional counts need not be exchangeable in the parent labels. Average over these
-- labels only for tests that depend on the partition or on symmetric offspring statistics.
private def relabelMass (f g : Parent N) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), mass f (σ ∘ g)

private lemma relabelMass_nonneg (f g : Parent N) : 0 ≤ relabelMass f g :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => mass_nonneg _ _)

private lemma relabel_expect (f : Parent N) (F : Parent N → ℝ)
    (hF : ∀ (σ : Equiv.Perm (Fin N)) g, F (σ ∘ g) = F g) :
    ∑ g, relabelMass f g * F g = ∑ g, mass f g * F g := by
  simp only [relabelMass, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  have he (σ : Equiv.Perm (Fin N)) : ∑ g, mass f (σ ∘ g) * F g = ∑ g, mass f g * F g := by
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) σ) _ _ fun g => ?_
    change _ = mass f (σ ∘ g) * F (σ ∘ g)
    rw [hF]
  simp_rw [he]
  rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

private def profile (f : Parent N) : CanningsModel N where
  law := PMF.ofFintype (fun g => ENNReal.ofReal (relabelMass f g)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => relabelMass_nonneg f g)]
    have hu := relabel_expect f (fun _ => 1) (by intros; rfl)
    simp only [mul_one, sum_mass] at hu
    rw [hu, ENNReal.ofReal_one])
  law_comp_perm τ g := by
    simp only [PMF.ofFintype_apply]
    congr 1
    unfold relabelMass
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    have e : offspring (σ ∘ (g ∘ τ)) = offspring (σ ∘ g) :=
      funext (offspring_comp_perm (σ ∘ g) τ)
    simp [mass, e]
  law_perm_comp τ g := by
    simp only [PMF.ofFintype_apply]
    congr 1
    unfold relabelMass
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ => rfl

private lemma profile_expect (f : Parent N) (F : Parent N → ℝ)
    (hF : ∀ (σ : Equiv.Perm (Fin N)) g, F (σ ∘ g) = F g) :
    (profile f).expect F = ∑ g, mass f g * F g := by
  rw [← relabel_expect f F hF]
  simp only [CanningsModel.expect, profile, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (relabelMass_nonneg _ _)]

private lemma reads_genealogy (n h : ℕ) : Reads h (genealogy (N := N) n · h) := by
  intro a b he
  by_cases hn : n ≤ N
  · have ha : ancestor a h = ancestor b h := by
      induction h with
      | zero => rfl
      | succ h ih =>
        rw [ancestor_succ, ancestor_succ, he h (by omega), ih (fun i hi => he i (by omega))]
    refine eq_of_mem_part_iff fun i j => ?_
    rw [mem_part_genealogy a h hn, mem_part_genealogy b h hn, ha]
  · exact (genealogy_of_lt a h (Nat.lt_of_not_ge hn)).trans
      (genealogy_of_lt b h (Nat.lt_of_not_ge hn)).symm

private abbrev kernel (n : ℕ) (f : Parent N) := ancestralMatrix (profile f) n

private lemma next_partition (hn : n ≤ N) (a : History N) (r : ℕ) (f : Parent N)
    (η : SamplePartition n) :
    (∑ g, mass f g * if genealogy n (Function.update a r g) (r + 1) = η then 1 else 0) =
      kernel n f (genealogy n a r) η := by
  classical
  let ξ := genealogy n a r
  have h : #ξ.parts ≤ N := ξ.card_parts_le_card.trans (by simpa using hn)
  obtain ⟨s, hs⟩ := (blockIndex_surjective ξ).hasRightInverse
  let e : Fin #ξ.parts ↪ Fin N :=
    ⟨fun i => ancestor a r (Fin.castLE hn (s i)), fun i j hij => by
      rw [← hs i, ← hs j, blockIndex_eq_iff]
      exact (mem_part_genealogy a r hn).mpr hij⟩
  have he (i : Fin n) : e (blockIndex ξ i) = ancestor a r (Fin.castLE hn i) := by
    apply (mem_part_genealogy a r hn).mp
    exact (blockIndex_eq_iff ξ _ _).mp (hs _)
  let part := fun v : Fin #ξ.parts → Fin N =>
    Finpartition.ofSetoid (Setoid.ker fun i => v (blockIndex ξ i))
  have hnext (g) : genealogy n (Function.update a r g) (r + 1) = part (g ∘ e) := by
    have ha (j) (hj : j ≤ r) : ancestor (Function.update a r g) j = ancestor a j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [ancestor_succ, ancestor_succ, Function.update_of_ne (by omega), ih (by omega)]
    refine eq_of_mem_part_iff fun i j => ?_
    rw [mem_part_genealogy _ _ hn, ancestor_succ, ha r le_rfl, Function.update_self]
    simp only [part, Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def,
      Function.comp_apply, he]
  have hinv (σ : Equiv.Perm (Fin N)) (g : Parent N) : part ((σ ∘ g) ∘ e) = part (g ∘ e) := by
    refine eq_of_mem_part_iff fun i j => ?_
    simp only [part, Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def, Function.comp_apply,
      Equiv.apply_eq_iff_eq]
  simp_rw [hnext]
  rw [← profile_expect f (fun g => if part (g ∘ e) = η then 1 else 0)
    (by intro σ g; rw [hinv])]
  change _ = ancestralMatrix (profile f) n ξ η
  unfold CanningsModel.expect
  rw [sum_law_comp_emb (profile f) e (fun v => part v = η), sampleProb_of_le _ _ h]
  rw [ancestralMatrix, Matrix.of_apply, dite_eq_left h]
  rfl

-- Chronological products. The first index is inclusive and the second exclusive.
private def segment (n : ℕ) (a : History N) (s : ℕ) :
    ℕ → Matrix (SamplePartition n) (SamplePartition n) ℝ
  | 0 => 1
  | r + 1 => if s ≤ r then segment n a s r * kernel n (a r) else 1

private lemma segment_self (n : ℕ) (a : History N) (s : ℕ) : segment n a s s = 1 := by
  cases s <;> simp [segment]

open scoped Classical in
private def flag (P : Prop) : ℝ := if P then 1 else 0

private lemma flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  classical
  by_cases h : P <;> simp [flag, h]

private lemma avg_sum_mul {ι : Type*} [Fintype ι] (a : History N) (s : ℕ)
    (F : ι → History N → ℝ) (c : ι → ℝ) :
    avg a s (fun z => ∑ i, F i z * c i) = ∑ i, avg a s (F i) * c i := by
  simp only [avg, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

private lemma avg_step (hn : n ≤ N) (a : History N) (r : ℕ) (η : SamplePartition n)
    {F : History N → ℝ} (hf : Reads r F) :
    avg a (r + 1) (fun z => F z * flag (genealogy n z (r + 1) = η)) =
      ∑ ξ, avg a r (fun z => F z * flag (genealogy n z r = ξ)) * kernel n (a r) ξ η := by
  rw [avg_succ, ← avg_sum_mul a r (fun ξ z => F z * flag (genealogy n z r = ξ))
    (fun ξ => kernel n (a r) ξ η)]
  congr 1
  funext b
  have e (g : Parent N) : F (Function.update b r g) = F b :=
    hf _ _ fun i hi => Function.update_of_ne hi.ne _ _
  simp_rw [e, mul_left_comm (mass _ _) (F b), ← mul_sum]
  have he : (∑ g, mass (a r) g * flag (genealogy n (Function.update b r g) (r + 1) = η)) =
      kernel n (a r) (genealogy n b r) η := by
    simpa [flag] using next_partition hn b r (a r) η
  rw [he]
  simp [flag, mul_ite, ite_mul]

-- Earlier observations are retained as a weight until the segment is summed out.
private lemma avg_segment (hn : n ≤ N) (a : History N) {s r : ℕ} {F : History N → ℝ}
    (hf : Reads s F) (hs : s ≤ r) (η : SamplePartition n) :
    avg a r (fun z => F z * flag (genealogy n z r = η)) =
      avg a s (fun z => F z * segment n a s r (genealogy n z s) η) := by
  induction r, hs using Nat.le_induction generalizing η with
  | base => simp [segment_self, Matrix.one_apply, flag]
  | succ r hr ih =>
    rw [avg_step hn a r η (hf.mono hr)]
    simp_rw [ih]
    rw [← avg_sum_mul a s (fun ξ z => F z * segment n a s r (genealogy n z s) ξ)
      (fun ξ => kernel n (a r) ξ η)]
    simp only [segment, ite_eq_left hr, Matrix.mul_apply, mul_sum, mul_assoc]

private lemma avg_segment_from (hn : n ≤ N) (a : History N) {s r : ℕ} {F : History N → ℝ}
    (hf : Reads s F) (hs : s ≤ r) (ξ η : SamplePartition n)
    (hstart : ∀ z, F z ≠ 0 → genealogy n z s = ξ) :
    avg a r (fun z => F z * flag (genealogy n z r = η)) = avg a s F * segment n a s r ξ η := by
  rw [avg_segment hn a hf hs, avg, avg, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : F (pad z) = 0
  · simp [h]
  rw [hstart _ h, mul_assoc]

private def observed (m : Fin (k + 1) → ℕ) (x : Fin (k + 1) → SamplePartition n)
    (a : History N) : ℝ := flag (∀ i, genealogy n a (m i) = x i)

private lemma reads_observed (m : Fin (k + 1) → ℕ) (x : Fin (k + 1) → SamplePartition n)
    (hm : ∀ i, m i ≤ h) : Reads (N := N) h (observed m x) := by
  intro a b he
  have e (i) : genealogy n a (m i) = genealogy n b (m i) :=
    ((reads_genealogy n (m i)).mono (hm i)) a b he
  simp only [observed, e]

private def productFDD (a : History N) (m : Fin (k + 1) → ℕ)
    (x : Fin (k + 1) → SamplePartition n) : ℝ :=
  segment n a 0 (m 0) ⊥ (x 0) * ∏ i : Fin k,
    segment n a (m i.castSucc) (m i.succ) (x i.castSucc) (x i.succ)

private lemma avg_observed (hn : n ≤ N) (a : History N) (m : Fin (k + 1) → ℕ)
    (x : Fin (k + 1) → SamplePartition n) (hm : Monotone m) :
    avg a (m (Fin.last k)) (observed m x) = productFDD a m x := by
  induction k with
  | zero =>
    have hf : Reads 0 (fun _ : History N => (1 : ℝ)) := fun _ _ _ => rfl
    have h0 := avg_segment_from hn a hf (Nat.zero_le (m 0)) ⊥ (x 0)
      (fun z _ => genealogy_zero z)
    have he : (observed m x : History N → ℝ) =
        fun z => flag (genealogy n z (m 0) = x 0) := by
      funext z
      simp [observed, Fin.forall_fin_one]
    rw [he]
    simpa [productFDD, avg_zero] using h0
  | succ k ih =>
    let u : Fin (k + 1) → ℕ := fun i => m i.castSucc
    let y : Fin (k + 1) → SamplePartition n := fun i => x i.castSucc
    have hu : Monotone u := fun _ _ h => hm (Fin.castSucc_le_castSucc_iff.mpr h)
    have hs := hm (Fin.castSucc_lt_last (Fin.last k)).le
    have hf := reads_observed (N := N) u y (fun i => hu (Fin.le_last i))
    have hstart (z : History N) (hz : observed u y z ≠ 0) :
        genealogy n z (u (Fin.last k)) = y (Fin.last k) := by
      have H : ∀ i, genealogy n z (u i) = y i := by
        by_contra hh
        simp [observed, flag, hh] at hz
      exact H _
    have he : (observed m x : History N → ℝ) = fun z => observed u y z *
        flag (genealogy n z (m (Fin.last (k + 1))) = x (Fin.last (k + 1))) := by
      funext z
      unfold observed
      rw [Fin.forall_fin_succ', flag_and]
    rw [he, avg_segment_from hn a hf hs _ _ hstart, ih u y hu, productFDD, productFDD,
      Fin.prod_univ_castSucc, mul_assoc]
    rfl

private lemma avg_congr_counts (a : History N) (h : ℕ) {F G : History N → ℝ}
    (he : ∀ b, (∀ r < h, offspring (a r) = offspring (b r)) → F b = G b) :
    avg a h F = avg a h G := by
  refine sum_congr rfl fun z _ => ?_
  by_cases ho : ∀ r < h, offspring (a r) = offspring (pad z r)
  · rw [he _ ho]
  push Not at ho
  obtain ⟨r, hr, hn⟩ := ho
  have hz : mass (a r) (z ⟨r, hr⟩) = 0 := by
    simp only [pad, dite_eq_left hr] at hn
    exact ite_eq_right hn
  have hp := prod_eq_zero (s := univ) (f := fun i : Fin h => mass (a i) (z i))
    (mem_univ ⟨r, hr⟩) hz
  simp only [hp, zero_mul]

private lemma avg_stopped (hn : n ≤ N) (a : History N) (m : History N → Fin (k + 1) → ℕ)
    (x : Fin (k + 1) → SamplePartition n) (hm : Monotone (m a)) (hh : ∀ i, m a i ≤ h)
    (hf : ∀ b, (∀ r < h, offspring (a r) = offspring (b r)) → m b = m a) :
    avg a h (fun b => observed (m b) x b) = productFDD a (m a) x := by
  rw [avg_congr_counts a h (G := observed (m a) x) (by intro b he; rw [hf b he]),
    avg_of_le a (reads_observed (m a) x (fun i => hm (Fin.le_last i))) (hh _),
    avg_observed hn a _ _ hm]

section Collisions

private lemma mass_constant (f : Parent N) (F : Parent N → ℝ)
    (hf : ∀ g, offspring f = offspring g → F g = F f) :
    ∑ g, mass f g * F g = F f := by
  calc
    _ = ∑ g, mass f g * F f := by
      refine sum_congr rfl fun g _ => ?_
      by_cases h : offspring f = offspring g
      · rw [hf g h]
      simp [mass, h]
    _ = _ := by rw [← sum_mul, sum_mass, one_mul]

private lemma profile_factorial (f : Parent N) (k : ℕ) :
    N * (profile f).factorialMoment k =
      ∑ i, ((offspring f i).descFactorial k : ℝ) := by
  rw [natCast_mul_factorialMoment, profile_expect]
  · exact mass_constant f (fun g => ∑ i, ((offspring g i).descFactorial k : ℝ))
      (fun g h => by rw [h])
  · intro σ g
    simp only [offspring_perm_comp]
    exact Equiv.sum_comp σ.symm (fun i => ((offspring g i).descFactorial k : ℝ))

private lemma profile_pair (hN : 2 ≤ N) (f : Parent N) :
    (profile f).pairCoalescence = pairMergerProb f := by
  have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [pairCoalescence, pairMergerProb, pairCount, ← profile_factorial, Nat.cast_descFactorial_two]
  exact (mul_div_mul_left _ _ h0).symm

private lemma profile_triple (hN : 6 ≤ N) (f : Parent N) :
    (profile f).tripleCoalescence ≤ 2 * multipleMergerBound f := by
  have h6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 0 < (N.descFactorial 2 : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 2 ≤ N)
  have h3 : 0 < (N.descFactorial 3 : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 3 ≤ N)
  have h0 : 0 < (N : ℝ) := by linarith
  have hD := multipleMergerBound_nonneg f
  rw [tripleCoalescence, profile_factorial, div_le_iff₀ h3]
  calc
    _ ≤ (N * (N.descFactorial 2 : ℝ)) * multipleMergerBound f := by
      rw [multipleMergerBound, mul_inv_cancel_left₀ (by positivity)]
      refine sum_le_sum fun i _ => ?_
      rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := by
      rw [mul_comm _ (multipleMergerBound f), mul_comm (2 : ℝ) (multipleMergerBound f),
        mul_assoc (multipleMergerBound f)]
      apply mul_le_mul_of_nonneg_left _ hD
      rw [show N.descFactorial 3 = (N - 2) * N.descFactorial 2 from Nat.descFactorial_succ N 2,
        Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) h2.le

private lemma profile_double (hN : 6 ≤ N) (f : Parent N) :
    (profile f).doubleBound ≤ 3 * pairMergerProb f ^ 2 := by
  have h : (profile f).expect (fun g => pairCount g ^ 2) = pairCount f ^ 2 := by
    rw [profile_expect]
    · exact mass_constant f (fun g => pairCount g ^ 2) (fun g h => by simp only [pairCount, h])
    · intro σ g
      simp only [pairCount, offspring_perm_comp]
      rw [Equiv.sum_comp σ.symm (fun i => ((offspring g i).descFactorial 2 : ℝ))]
  have h6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : 0 < (N.descFactorial 4 : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 4 ≤ N)
  have h2 : 0 < (N.descFactorial 2 : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 2 ≤ N)
  rw [doubleBound, h, pairMergerProb, div_pow, ← mul_div_assoc,
    div_le_div_iff₀ h4 (sq_pos_of_pos h2), mul_comm (3 : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [show N.descFactorial 4 = (N - 3) * ((N - 2) * N.descFactorial 2) by
    rw [Nat.descFactorial_succ N 3, Nat.descFactorial_succ N 2], Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega : 3 ≤ N), Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat,
    Nat.cast_ofNat, sq, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h2.le
  rw [Nat.cast_descFactorial_two]
  nlinarith [sq_nonneg ((N : ℝ) - 6)]

private def localError (f : Parent N) := multipleMergerBound f + pairMergerProb f ^ 2

private lemma error_nonneg (f : Parent N) : 0 ≤ localError f :=
  add_nonneg (multipleMergerBound_nonneg _) (sq_nonneg _)

private lemma pair_nonneg (f : Parent N) : 0 ≤ pairMergerProb f :=
  (multipleMergerBound_nonneg _).trans (multipleMergerBound_le_pairMergerProb _)

private lemma entry_error (hn : n ≤ N) (hN : 6 ≤ N) (f : Parent N) (ξ η : SamplePartition n) :
    |(kernel n f - (1 + pairMergerProb f • partitionRate n)) ξ η| ≤
      3 * (n.choose 2 : ℝ) ^ 2 * localError f := by
  classical
  let W := profile f
  have h : #ξ.parts ≤ N := ξ.card_parts_le_card.trans (by simpa using hn)
  let B : ℝ := #(lineagePairs #ξ.parts)
  let d := W.tripleCoalescence + W.doubleBound
  have hB : B ≤ (n.choose 2 : ℝ) := by
    rw [show B = ((#ξ.parts).choose 2 : ℝ) by simp [B, card_lineagePairs]]
    exact_mod_cast Nat.choose_le_choose 2 (by simpa using ξ.card_parts_le_card : #ξ.parts ≤ n)
  have hd : d ≤ 3 * localError f := by
    unfold d W localError
    linarith only [profile_triple hN f, profile_double hN f, multipleMergerBound_nonneg f]
  have hd0 : 0 ≤ d := add_nonneg W.tripleCoalescence_nonneg W.doubleBound_nonneg
  have hb : 0 ≤ B := Nat.cast_nonneg _
  have hc : W.pairCoalescence = pairMergerProb f := profile_pair (by omega) f
  have hc0 : 0 ≤ W.pairCoalescence := hc.symm ▸ pair_nonneg f
  have hk : kernel n f ξ η = stepProb W h η := by
    simp [kernel, ancestralMatrix, h, stepProb, W]
  have hq : partitionRate n ξ η = if IsMerge ξ η then 1 else if ξ = η then -B else 0 := by
    simp [partitionRate, B, card_lineagePairs]
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    hk, hq, ← hc]
  refine le_trans (b := B * (B - 1) * d) ?_ ?_
  · by_cases hm : IsMerge ξ η
    · have he : ξ ≠ η := fun e => not_isMerge_self ξ (e ▸ hm)
      rw [ite_eq_left hm, ite_eq_right he, mul_one, zero_add]
      have lo := stepProb_ge_of_isMerge W h hc0 hm
      have hi := stepProb_le_of_isMerge W h hc0 hm
      unfold B d
      exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi, lo]⟩
    rw [ite_eq_right hm]
    by_cases he : ξ = η
    · subst η
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have hs := one_sub_stepProb_self_le W h
      have hu := (sum_stepProb_isMerge_ge W h).trans (sum_stepProb_isMerge_le W h)
      unfold B d
      exact abs_le.mpr ⟨by linarith only [hs, hu], by linarith only [hu]⟩
    rw [ite_eq_right he, ite_eq_right he, mul_zero, add_zero, sub_zero,
      abs_of_nonneg (stepProb_nonneg W h η)]
    exact stepProb_le_of_not_isMerge W h hm (Ne.symm he)
  · calc
      _ ≤ (n.choose 2 : ℝ) ^ 2 * (3 * localError f) :=
        mul_le_mul (by nlinarith) hd hd0 (sq_nonneg _)
      _ = _ := by ring

end Collisions

private def clock (a : History N) (r : ℕ) : ℝ := ∑ i ∈ range r, pairMergerProb (a i)

private lemma clock_mono (a : History N) : Monotone (clock a) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => pair_nonneg _

private lemma clock_step (a : History N) (r : ℕ) :
    clock a (r + 1) = clock a r + pairMergerProb (a r) := sum_range_succ _ _

section Semigroup

open Matrix ProbabilityTheory
open scoped Matrix.Norms.Operator

private abbrev Mat (n : ℕ) := Matrix (SamplePartition n) (SamplePartition n) ℝ
private abbrev semigroup (n : ℕ) := ctmcTransition (partitionRate n)

private lemma kernel_stochastic (n : ℕ) (f : Parent N) : kernel n f ∈ rowStochastic ℝ _ :=
  mem_rowStochastic_iff_sum.mpr ⟨ancestralMatrix_nonneg _, sum_ancestralMatrix _⟩

private lemma segment_stochastic (n : ℕ) (a : History N) (s r : ℕ) :
    segment n a s r ∈ rowStochastic ℝ _ := by
  induction r with
  | zero => exact (rowStochastic ℝ _).one_mem
  | succ r ih =>
    rw [segment]
    split
    · exact (rowStochastic ℝ _).mul_mem ih (kernel_stochastic n (a r))
    exact (rowStochastic ℝ _).one_mem

private lemma norm_le_by_rows {A : Mat n} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, ∑ j, |A i j| ≤ C) : ‖A‖ ≤ C := by
  rw [linfty_opNorm_def]
  change _ ≤ ((⟨C, hc⟩ : NNReal) : ℝ)
  apply NNReal.coe_le_coe.mpr
  refine Finset.sup_le fun i _ => NNReal.coe_le_coe.mp ?_
  simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
  exact h i

private lemma stochastic_norm {A : Mat n} (ha : A ∈ rowStochastic ℝ _) : ‖A‖ ≤ 1 := by
  refine norm_le_by_rows zero_le_one fun i => ?_
  simp only [abs_of_nonneg (nonneg_of_mem_rowStochastic ha), sum_row_of_mem_rowStochastic ha]
  exact le_rfl

private def taylor (n : ℕ) := ‖partitionRate n‖ ^ 2 * Real.exp ‖partitionRate n‖
private def lipschitzCost (n : ℕ) := taylor n + ‖partitionRate n‖
private def stepCost (n : ℕ) :=
  Fintype.card (SamplePartition n) * (3 * (n.choose 2 : ℝ) ^ 2) + taylor n

private lemma stepCost_nonneg (n : ℕ) : 0 ≤ stepCost n := by unfold stepCost taylor; positivity

private lemma lipschitzCost_nonneg (n : ℕ) : 0 ≤ lipschitzCost n := by
  unfold lipschitzCost taylor
  positivity

private lemma taylor_error (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    ‖semigroup n c - (1 + c • partitionRate n)‖ ≤ taylor n * c ^ 2 := by
  let _ : NormedAlgebra ℚ (Mat n) := .restrictScalars ℚ ℝ (Mat n)
  rw [← sub_sub]
  refine (MathlibExt.Analysis.Normed.Algebra.TrotterProductFormula.norm_exp_sub_one_sub_id_le
    (c • partitionRate n)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hc' : c * ‖partitionRate n‖ ≤ ‖partitionRate n‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hc1
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc') (sq_nonneg _)).trans ?_
  unfold taylor
  exact le_of_eq (by ring)

private lemma semigroup_sub_one (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    ‖semigroup n c - 1‖ ≤ lipschitzCost n * c := by
  have h := norm_sub_le_norm_sub_add_norm_sub (semigroup n c) (1 + c • partitionRate n) 1
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] at h
  have ht : 0 ≤ taylor n := by unfold taylor; positivity
  unfold lipschitzCost
  nlinarith only [h, taylor_error n hc hc1,
    mul_le_mul_of_nonneg_left (sq_le hc hc1) ht]

private lemma semigroup_diff_of_le (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (h : v - u ≤ 1) : ‖semigroup n v - semigroup n u‖ ≤ lipschitzCost n * (v - u) := by
  have he : semigroup n v = semigroup n u * semigroup n (v - u) := by
    rw [← ctmcTransition_add, add_sub_cancel]
  rw [he]
  have e : semigroup n u * semigroup n (v - u) - semigroup n u =
      semigroup n u * (semigroup n (v - u) - 1) := by rw [mul_sub, mul_one]
  rw [e]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (stochastic_norm (ctmcTransition_partitionRate_mem_rowStochastic hu))).trans
      (semigroup_sub_one n (sub_nonneg.mpr huv) h))

private lemma semigroup_diff (n : ℕ) {u v δ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : |u - v| ≤ δ)
    (hδ : δ ≤ 1) : ‖semigroup n u - semigroup n v‖ ≤ lipschitzCost n * δ := by
  refine le_trans (b := lipschitzCost n * |u - v|) ?_
    (mul_le_mul_of_nonneg_left h (lipschitzCost_nonneg _))
  rcases le_total v u with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h ⊢
    exact semigroup_diff_of_le n hv hle (h.trans hδ)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h ⊢
    rw [norm_sub_rev]
    exact semigroup_diff_of_le n hu hle (h.trans hδ)

private lemma kernel_error (hn : n ≤ N) (hN : 6 ≤ N) (f : Parent N) :
    ‖kernel n f - semigroup n (pairMergerProb f)‖ ≤ stepCost n * localError f := by
  let B := 3 * (n.choose 2 : ℝ) ^ 2
  let M := (1 : Mat n) + pairMergerProb f • partitionRate n
  have he : ‖kernel n f - M‖ ≤ Fintype.card (SamplePartition n) * (B * localError f) := by
    have h0 := error_nonneg f
    refine norm_le_by_rows (by unfold B; positivity) fun ξ => ?_
    simpa only [card_univ, nsmul_eq_mul] using sum_le_card_nsmul univ
      (fun η => |(kernel n f - M) ξ η|) (B * localError f) (fun η _ => entry_error hn hN f ξ η)
  have ht : ‖M - semigroup n (pairMergerProb f)‖ ≤ taylor n * localError f := by
    rw [norm_sub_rev]
    refine (taylor_error n (pair_nonneg f) (pairMergerProb_le_one _)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (multipleMergerBound_nonneg _))
      (by unfold taylor; positivity)
  exact (norm_sub_le_norm_sub_add_norm_sub _ M _).trans
    ((add_le_add he ht).trans (by unfold stepCost B; ring_nf; exact le_rfl))

private lemma segment_error (hn : n ≤ N) (hN : 6 ≤ N) (a : History N) {s r : ℕ} (hs : s ≤ r) :
    ‖segment n a s r - semigroup n (clock a r - clock a s)‖ ≤
      stepCost n * ∑ i ∈ Ico s r, localError (a i) := by
  induction r, hs using Nat.le_induction with
  | base => simp [segment_self, semigroup]
  | succ r hr ih =>
    rw [segment, ite_eq_left hr, clock_step, add_sub_right_comm, semigroup,
      ctmcTransition_add, sum_Ico_succ_top hr, mul_add]
    let A := segment n a s r
    let B := semigroup n (clock a r - clock a s)
    let P := kernel n (a r)
    let E := semigroup n (pairMergerProb (a r))
    have hp : ‖P‖ ≤ 1 := stochastic_norm (kernel_stochastic _ _)
    have hb : ‖B‖ ≤ 1 := stochastic_norm
      (ctmcTransition_partitionRate_mem_rowStochastic (sub_nonneg.mpr (clock_mono a hr)))
    have he : A * P - B * E = (A - B) * P + B * (P - E) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    change ‖A * P - B * E‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans ih)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans
      (kernel_error hn hN (a r)))

end Semigroup

section Clock

-- The only information used to decide whether a prefix is good is its count history.
private def SameCounts (h : ℕ) (a b : History N) :=
  ∀ r < h, offspring (a r) = offspring (b r)

private lemma same_of_eq {a b : History N} (he : ∀ r < h, a r = b r) : SameCounts h a b :=
  fun r hr => congrArg offspring (he r hr)

private lemma SameCounts.pair {a b : History N} (he : SameCounts h a b) {r : ℕ} (hr : r < h) :
    pairMergerProb (a r) = pairMergerProb (b r) := by
  simp only [pairMergerProb, pairCount, he r hr]

private lemma SameCounts.bound {a b : History N} (he : SameCounts h a b) {r : ℕ} (hr : r < h) :
    multipleMergerBound (a r) = multipleMergerBound (b r) := by
  simp only [multipleMergerBound, he r hr]

private lemma SameCounts.clock_eq {a b : History N} (he : SameCounts h a b) {r : ℕ} (hr : r ≤ h) :
    clock a r = clock b r :=
  sum_congr rfl fun _ hi => he.pair ((mem_range.mp hi).trans_le hr)

private lemma hit_iff (a : History N) (t : ℝ) (r : ℕ) :
    timeChange a t ≤ (r : ℕ∞) ↔ 1 ≤ r ∧ t ≤ clock a r := by
  refine (hittingAfter_le_iff (u := fun s (b : History N) => clock b s) (s := Set.Ici t)
    (n := 1) (i := r) (ω := a)).trans ?_
  constructor
  · rintro ⟨j, ⟨hj, hjr⟩, hjt⟩
    exact ⟨hj.trans hjr, le_trans hjt (clock_mono a hjr)⟩
  · rintro ⟨hr, ht⟩
    exact ⟨r, ⟨hr, le_rfl⟩, ht⟩

private def index (a : History N) (t : ℝ) : ℕ := (timeChange a t).toNat

private lemma hit_eq {a : History N} {t : ℝ} (ht : timeChange a t ≤ (h : ℕ∞)) :
    (index a t : ℕ∞) = timeChange a t :=
  ENat.natCast_toNat (ht.trans_lt (ENat.natCast_lt_top _)).ne

private lemma hit_spec {a : History N} {t : ℝ} (ht : timeChange a t ≤ (h : ℕ∞)) :
    1 ≤ index a t ∧ t ≤ clock a (index a t) :=
  (hit_iff _ _ _).mp (hit_eq ht).ge

private lemma SameCounts.index_eq {a b : History N} (he : SameCounts h a b) {t : ℝ}
    (ha : timeChange a t ≤ (h : ℕ∞)) : index b t = index a t := by
  have aux {x y : History N} (hc : SameCounts h x y) (hx : timeChange x t ≤ (h : ℕ∞)) :
      timeChange y t ≤ timeChange x t := by
    have hs := hit_spec hx
    have hj : index x t ≤ h := ENat.toNat_le_of_le_natCast hx
    exact ((hit_iff y t _).mpr ⟨hs.1, hs.2.trans_eq (hc.clock_eq hj)⟩).trans_eq (hit_eq hx)
  have hb := aux he ha
  exact congrArg ENat.toNat (le_antisymm hb (aux (fun i hi => (he i hi).symm) (hb.trans ha)))

-- These finite sums exclude the first generation, as do the moment assumptions. They
-- remain defined on paths on which the total clock never reaches T.
private def window (h : ℕ) (T : ℝ) (a : History N) : Finset ℕ :=
  (Ico 1 h).filter fun i => clock a i < T

private def tailSum (h : ℕ) (T : ℝ) (g : Parent N → ℝ) (a : History N) : ℝ :=
  ∑ i ∈ window h T a, g (a i)

private def spent (h : ℕ) (T : ℝ) (a : History N) : ℝ :=
  localError (a 0) + tailSum h T multipleMergerBound a +
    tailSum h T (fun f => pairMergerProb f ^ 2) a

private def Good (h : ℕ) (T δ : ℝ) (a : History N) : Prop :=
  T ≤ clock a h ∧ spent h T a ≤ δ ^ 2

private lemma SameCounts.window_eq {a b : History N} (he : SameCounts h a b) (T : ℝ) :
    window h T a = window h T b := by
  refine filter_congr fun i hi => ?_
  rw [he.clock_eq (mem_Ico.mp hi).2.le]

private lemma reads_tailSum (h : ℕ) (T : ℝ) (g : Parent N → ℝ) : Reads h (tailSum h T g) := by
  intro a b he
  unfold tailSum
  rw [← (same_of_eq he).window_eq]
  exact sum_congr rfl fun i hi => congrArg g (he i (mem_Ico.mp (mem_filter.mp hi).1).2)

private lemma SameCounts.good_iff {a b : History N} (he : SameCounts h a b) (hh : 0 < h)
    (T δ : ℝ) : Good h T δ a ↔ Good h T δ b := by
  have aux {g : Parent N → ℝ} (hg : ∀ i < h, g (a i) = g (b i)) :
      tailSum h T g a = tailSum h T g b := by
    unfold tailSum
    rw [← he.window_eq]
    exact sum_congr rfl fun i hi => hg i (mem_Ico.mp (mem_filter.mp hi).1).2
  have hd := aux (g := multipleMergerBound) fun _ hi => he.bound hi
  have hs := aux (g := fun f => pairMergerProb f ^ 2) fun _ hi => by rw [he.pair hi]
  unfold Good spent localError
  rw [hd, hs, he.clock_eq le_rfl, he.bound hh, he.pair hh]

variable {T δ : ℝ} {a : History N}

private lemma Good.hit (ha : Good h T δ a) (hh : 1 ≤ h) {t : ℝ} (ht : t ≤ T) :
    timeChange a t ≤ (h : ℕ∞) := (hit_iff a t h).mpr ⟨hh, ht.trans ha.1⟩

private lemma Good.index_mono (ha : Good h T δ a) (hh : 1 ≤ h) {u v : ℝ}
    (huv : u ≤ v) (hv : v ≤ T) : index a u ≤ index a v :=
  ENat.toNat_le_toNat (timeChange_mono a huv) ((ha.hit hh hv).trans_lt (ENat.natCast_lt_top _)).ne

private lemma Good.cost (ha : Good h T δ a) (hh : 1 ≤ h) :
    ∑ i ∈ range (index a T), localError (a i) ≤ δ ^ 2 := by
  have ht := ha.hit hh le_rfl
  have hw : Ico 1 (index a T) ⊆ window h T a := by
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_Ico.mp hi
    have hl : (i : ℕ∞) < timeChange a T := (ENat.natCast_lt_natCast.mpr hi').trans_eq (hit_eq ht)
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hi, hi'.trans_le (ENat.toNat_le_of_le_natCast ht)⟩, ?_⟩
    exact lt_of_not_ge fun hu => hl.not_ge ((hit_iff a T i).mpr ⟨hi, hu⟩)
  rw [← sum_range_add_sum_Ico _ (hit_spec ht).1, sum_range_one]
  apply le_trans _ ha.2
  unfold spent tailSum
  rw [add_assoc, ← sum_add_distrib]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hw fun _ _ _ => error_nonneg _)

private lemma Good.overshoot (ha : Good h T δ a) (hh : 1 ≤ h) (hδ : 0 ≤ δ)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) : clock a (index a t) - t ∈ Set.Icc 0 δ := by
  have hl := ha.hit hh htT
  obtain ⟨hi, hi'⟩ := hit_spec hl
  refine ⟨sub_nonneg.mpr hi', ?_⟩
  have hm := ha.index_mono hh htT le_rfl
  have he := hit_eq hl
  generalize index a t = j at *
  cases j with
  | zero => omega
  | succ j =>
    have hb : clock a j ≤ t := by
      by_cases hj : 1 ≤ j
      · have hj' : (j : ℕ∞) < timeChange a t := by
          rw [← he]
          exact ENat.natCast_lt_natCast.mpr (by omega)
        exact (lt_of_not_ge fun hle => hj'.not_ge ((hit_iff _ _ _).mpr ⟨hj, hle⟩)).le
      have hj0 : j = 0 := by omega
      simpa [hj0, clock] using ht
    have hc : pairMergerProb (a j) ≤ δ := by
      apply le_of_sq_le_sq _ hδ
      refine (le_add_of_nonneg_left (multipleMergerBound_nonneg (a j))).trans ?_
      exact (single_le_sum (f := fun i => localError (a i)) (fun _ _ => error_nonneg _)
        (mem_range.mpr (show j < index a T from hm))).trans (ha.cost hh)
    rw [clock_step]
    linarith

end Clock

section Joint

open Matrix
open scoped Matrix.Norms.Operator

private def schedule (t : Fin (k + 1) → ℝ) (a : History N) := fun i => index a (t i)

private def tolerance (n k : ℕ) (δ : ℝ) :=
  ((k : ℝ) + 1) * (stepCost n * δ ^ 2 + lipschitzCost n * δ)

private lemma tolerance_nonneg (n k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ tolerance n k δ := by
  have := stepCost_nonneg n
  have := lipschitzCost_nonneg n
  unfold tolerance
  positivity

private lemma tolerance_zero (n k : ℕ) : Tendsto (tolerance n k) (𝓝 0) (𝓝 0) := by
  have h : Continuous (tolerance n k) := by unfold tolerance; fun_prop
  simpa [tolerance] using h.tendsto 0

private lemma segment_unit (n : ℕ) (a : History N) (s r : ℕ) (ξ η : SamplePartition n) :
    segment n a s r ξ η ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨nonneg_of_mem_rowStochastic (segment_stochastic n a s r),
    le_one_of_mem_rowStochastic (segment_stochastic n a s r)⟩

private lemma transition_unit (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (ξ η : SamplePartition n) :
    semigroup n u ξ η ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨nonneg_of_mem_rowStochastic (ctmcTransition_partitionRate_mem_rowStochastic hu),
    le_one_of_mem_rowStochastic (ctmcTransition_partitionRate_mem_rowStochastic hu)⟩

variable {T δ : ℝ} {a : History N} {t : Fin (k + 1) → ℝ}

private lemma Good.approx (ha : Good h T δ a) (hh : 1 ≤ h) (hn : n ≤ N) (hN : 6 ≤ N)
    (h1 : δ ≤ 1) {s r : ℕ} {u v : ℝ} (hsr : s ≤ r) (hr : r ≤ index a T)
    (huv : u ≤ v) (hu : clock a s - u ∈ Set.Icc 0 δ) (hv : clock a r - v ∈ Set.Icc 0 δ)
    (ξ η : SamplePartition n) :
    |segment n a s r ξ η - semigroup n (v - u) ξ η| ≤
      stepCost n * δ ^ 2 + lipschitzCost n * δ := by
  have he : |(clock a r - clock a s) - (v - u)| ≤ δ := by
    rw [abs_le]
    constructor <;> linarith only [hu.1, hu.2, hv.1, hv.2]
  have hsum : ∑ i ∈ Ico s r, localError (a i) ≤ δ ^ 2 := by
    refine le_trans ?_ (ha.cost hh)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => error_nonneg _)
    exact fun _ hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le hr)
  rw [← Real.norm_eq_abs, ← Matrix.sub_apply]
  refine (norm_apply_le_linfty_opNorm _ _ _).trans ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (semigroup n (clock a r - clock a s)) _).trans ?_
  exact add_le_add ((segment_error hn hN a hsr).trans
    (mul_le_mul_of_nonneg_left hsum (stepCost_nonneg _)))
    (semigroup_diff n (sub_nonneg.mpr (clock_mono a hsr)) (sub_nonneg.mpr huv) he h1)

private lemma kingman_unit (ht0 : 0 ≤ t 0) (ht : Monotone t)
    (x : Fin (k + 1) → SamplePartition n) : kingmanFDD n t x ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := transition_unit n ht0 ⊥ (x 0)
  have h (i : Fin k) := transition_unit n (sub_nonneg.mpr (ht (Fin.castSucc_le_succ i)))
    (x i.castSucc) (x i.succ)
  unfold kingmanFDD
  exact ⟨mul_nonneg h0.1 (prod_nonneg fun i _ => (h i).1),
    (mul_le_of_le_one_left (prod_nonneg fun i _ => (h i).1) h0.2).trans
      (prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2))⟩

private lemma Good.product_error (ha : Good h T δ a) (hh : 1 ≤ h) (hn : n ≤ N) (hN : 6 ≤ N)
    (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (ht0 : 0 ≤ t 0) (ht : Monotone t) (hT : ∀ i, t i ≤ T)
    (x : Fin (k + 1) → SamplePartition n) :
    |productFDD a (schedule t a) x - kingmanFDD n t x| ≤ tolerance n k δ := by
  let m := schedule t a
  let F : Fin (k + 1) → ℝ := Fin.cons (segment n a 0 (m 0) ⊥ (x 0)) fun i : Fin k =>
    segment n a (m i.castSucc) (m i.succ) (x i.castSucc) (x i.succ)
  let G : Fin (k + 1) → ℝ := Fin.cons (semigroup n (t 0) ⊥ (x 0)) fun i : Fin k =>
    semigroup n (t i.succ - t i.castSucc) (x i.castSucc) (x i.succ)
  have hf : ∀ i, F i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Fin.forall_fin_succ]
    exact ⟨segment_unit _ _ _ _ _ _, fun _ => segment_unit _ _ _ _ _ _⟩
  have hg : ∀ i, G i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Fin.forall_fin_succ]
    exact ⟨transition_unit _ ht0 _ _, fun i =>
      transition_unit _ (sub_nonneg.mpr (ht (Fin.castSucc_le_succ i))) _ _⟩
  have hb (i) := ha.index_mono hh (hT i) le_rfl
  have ho (i) := ha.overshoot hh hδ (ht0.trans (ht (Fin.zero_le i))) (hT i)
  have he : ∀ i, |F i - G i| ≤ stepCost n * δ ^ 2 + lipschitzCost n * δ := by
    rw [Fin.forall_fin_succ]
    constructor
    · simpa only [F, G, m, schedule, Fin.cons_zero, sub_zero] using
        ha.approx hh hn hN h1 (Nat.zero_le _) (hb 0) ht0
          (by simp [clock, hδ]) (ho 0) ⊥ (x 0)
    · intro i
      have hu := ht (Fin.castSucc_le_succ i)
      exact ha.approx hh hn hN h1 (ha.index_mono hh hu (hT _)) (hb _) hu
        (ho _) (ho _) (x i.castSucc) (x i.succ)
  have hprod := (abs_prod_sub_prod_le_sum_of_mem_Icc univ (fun i _ => hf i)
    (fun i _ => hg i)).trans (sum_le_card_nsmul _ _ _ fun i _ => he i)
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hprod
  simp only [F, G, m, Fin.cons_zero, Fin.cons_succ] at hprod
  exact hprod

end Joint

section Truncation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → History N} {a : History N} {T δ : ℝ} {t : Fin (k + 1) → ℝ}

private lemma reads_good (N : ℕ) (hh : 1 ≤ h) (T δ : ℝ) : Reads (N := N) h (Good h T δ) :=
  fun _ _ he => propext ((same_of_eq he).good_iff hh T δ)

private lemma reads_clock (N h : ℕ) : Reads h (fun a : History N => clock a h) :=
  fun _ _ he => (same_of_eq he).clock_eq le_rfl

private lemma reads_spent (N : ℕ) (hh : 1 ≤ h) (T : ℝ) : Reads (N := N) h (spent h T) := by
  intro a b he
  unfold spent
  rw [he 0 hh, reads_tailSum h T multipleMergerBound a b he,
    reads_tailSum h T (fun f => pairMergerProb f ^ 2) a b he]

private lemma Good.schedule_eq (ha : Good h T δ a) (hh : 1 ≤ h) (hT : ∀ i, t i ≤ T)
    {b : History N} (he : SameCounts h a b) : schedule t b = schedule t a :=
  funext fun i => he.index_eq (ha.hit hh (hT i))

private lemma Good.schedule_le (ha : Good h T δ a) (hh : 1 ≤ h) (hT : ∀ i, t i ≤ T) :
    ∀ i, schedule t a i ≤ h := fun i => ENat.toNat_le_of_le_natCast (ha.hit hh (hT i))

open scoped Classical in
private def truncated (h : ℕ) (T δ : ℝ) (t : Fin (k + 1) → ℝ)
    (x : Fin (k + 1) → SamplePartition n) (a : History N) : ℝ :=
  if Good h T δ a then observed (schedule t a) x a else 0

private lemma reads_truncated (N : ℕ) (hh : 1 ≤ h) (hT : ∀ i, t i ≤ T) (δ : ℝ)
    (x : Fin (k + 1) → SamplePartition n) : Reads (N := N) h (truncated h T δ t x) := by
  intro a b he
  have hc := same_of_eq he
  unfold truncated
  by_cases ha : Good h T δ a
  · rw [ite_eq_left ha, ite_eq_left ((hc.good_iff hh T δ).mp ha), ha.schedule_eq hh hT hc]
    exact reads_observed _ _ (ha.schedule_le hh hT) a b he
  rw [ite_eq_right ha, ite_eq_right (mt (hc.good_iff hh T δ).mpr ha)]

private lemma avg_truncated (a : History N) (hh : 1 ≤ h) (hn : n ≤ N) (ht : Monotone t)
    (hT : ∀ i, t i ≤ T) (δ : ℝ) (x : Fin (k + 1) → SamplePartition n) :
    avg a h (truncated h T δ t x) =
      {b | Good h T δ b}.indicator (fun b => productFDD b (schedule t b) x) a := by
  by_cases ha : Good h T δ a
  · rw [Set.indicator_of_mem (show a ∈ {b | Good h T δ b} from ha)]
    have hm : Monotone (schedule t a) := fun _ j hij => ha.index_mono hh (ht hij) (hT j)
    rw [← avg_stopped hn a (schedule t) x hm (ha.schedule_le hh hT)
      (fun _ he => ha.schedule_eq hh hT he)]
    refine avg_congr_counts a h fun b he => ?_
    exact ite_eq_left ((SameCounts.good_iff he hh T δ).mp ha)
  rw [Set.indicator_of_notMem (show a ∉ {b | Good h T δ b} from ha)]
  have h0 : avg a h (truncated h T δ t x) = avg a h (fun _ => 0) := by
    refine avg_congr_counts a h fun b he => ?_
    exact ite_eq_right (mt (SameCounts.good_iff he hh T δ).mpr ha)
  rw [h0]
  simp [avg]

private lemma integrable_avg (hA : Measurable A) (h : ℕ) (F : History N → ℝ) :
    Integrable (fun ω => avg (A ω) h F) μ := by
  have hf : Reads h (fun a : History N => avg a h F) := by
    intro a b he
    refine sum_congr rfl fun z _ => ?_
    exact congrArg (· * F (pad z)) (prod_congr rfl fun i _ => by rw [he i i.isLt])
  apply Integrable.of_bound (reads_measurable hA hf).aestronglyMeasurable
    (∑ z : Fin h → Parent N, ‖avg (pad z) h F‖)
  refine Eventually.of_forall fun ω => ?_
  have he := single_le_sum (f := fun z : Fin h → Parent N => ‖avg (pad z) h F‖)
    (fun _ _ => norm_nonneg _) (mem_univ (firstMaps h (A ω)))
  rw [show avg (pad (firstMaps h (A ω))) h F = avg (A ω) h F from hf.pad_firstMaps _] at he
  exact he

-- Compare with the limit on the good event only. The original event on its complement
-- costs at most the complement's probability, whatever value an infinite clock returns.
private lemma good_probability (hA : Measurable A) (hr : RandomAssignment μ A)
    (hn : n ≤ N) (hN : 6 ≤ N) (hh : 1 ≤ h) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (ht0 : 0 ≤ t 0) (ht : Monotone t) (hT : ∀ i, t i ≤ T)
    (x : Fin (k + 1) → SamplePartition n) :
    |μ.real {ω | ∀ i, genealogy n (A ω) (index (A ω) (t i)) = x i} - kingmanFDD n t x| ≤
      tolerance n k δ + μ.real {ω | ¬ Good h T δ (A ω)} := by
  classical
  let G := {ω | Good h T δ (A ω)}
  let E := {ω | ∀ i, genealogy n (A ω) (index (A ω) (t i)) = x i}
  let p := kingmanFDD n t x
  let F := truncated (N := N) h T δ t x
  have mg : MeasurableSet G :=
    measurableSet_setOfPred.mpr (reads_measurable hA (reads_good N hh T δ))
  have hf : Reads h F := reads_truncated N hh hT δ x
  have mf := reads_measurable hA hf
  have me : MeasurableSet (E ∩ G) := by
    have e : E ∩ G = (fun ω => F (A ω)) ⁻¹' {1} := by
      ext ω
      by_cases hw : Good h T δ (A ω) <;>
        by_cases hE : ∀ i, genealogy n (A ω) (index (A ω) (t i)) = x i <;>
        simp [E, G, F, truncated, hw, observed, flag, schedule, hE]
    exact e.symm ▸ mf (measurableSet_singleton 1)
  have hi : μ.real (E ∩ G) = ∫ ω, avg (A ω) h F ∂μ := by
    rw [← integral_avg hA hr hf, ← integral_indicator_one me]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    by_cases hw : Good h T δ (A ω) <;>
      by_cases hE : ∀ i, genealogy n (A ω) (index (A ω) (t i)) = x i <;>
      simp [E, G, F, truncated, hw, Set.indicator, observed, flag, schedule, hE]
  have hb : |μ.real (E ∩ G) - μ.real G * p| ≤ tolerance n k δ := by
    rw [hi, ← smul_eq_mul, ← integral_indicator_const p mg,
      ← integral_sub (integrable_avg hA h F) ((integrable_const p).indicator mg)]
    apply abs_integral_le_integral_abs.trans
    have hle : ∀ ω, |avg (A ω) h F - G.indicator (fun _ => p) ω| ≤ tolerance n k δ := by
      intro ω
      unfold F
      rw [avg_truncated _ hh hn ht hT]
      by_cases hw : Good h T δ (A ω)
      · rw [Set.indicator_of_mem (show A ω ∈ {b | Good h T δ b} from hw),
          Set.indicator_of_mem (show ω ∈ G from hw)]
        exact hw.product_error hh hn hN hδ h1 ht0 ht hT x
      · rw [Set.indicator_of_notMem (show A ω ∉ {b | Good h T δ b} from hw),
          Set.indicator_of_notMem (show ω ∉ G from hw), sub_zero, abs_zero]
        exact tolerance_nonneg _ _ hδ
    simpa using integral_mono (μ := μ) ((integrable_avg hA h F).sub
      ((integrable_const p).indicator mg)).abs (integrable_const (tolerance n k δ)) hle
  have hlow : μ.real (E ∩ G) ≤ μ.real E := measureReal_mono Set.inter_subset_left
  have hu : μ.real E ≤ μ.real (E ∩ G) + μ.real Gᶜ := by
    refine (measureReal_mono (show E ⊆ E ∩ G ∪ Gᶜ from ?_)).trans (measureReal_union_le _ _)
    intro ω hω
    exact if hg : ω ∈ G then Or.inl ⟨hω, hg⟩ else Or.inr hg
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := kingman_unit ht0 ht x
  have hgc : μ.real Gᶜ = 1 - μ.real G := by simp [measureReal_compl mg]
  have hc : 0 ≤ μ.real Gᶜ := measureReal_nonneg
  have hp' := mul_le_of_le_one_right hc hp.2
  have hp0 := mul_nonneg hc hp.1
  rw [hgc, sub_mul, one_mul] at hp' hp0
  change |μ.real E - p| ≤ tolerance n k δ + μ.real Gᶜ
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [hb.1, hb.2, hp', hp0, hgc, hlow, hu]

end Truncation

section Bounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private def horizon (N : ℕ) := N * N + 1

private lemma horizon_pos (N : ℕ) : 1 ≤ horizon N := Nat.succ_pos _

private lemma tail_nonneg (h : ℕ) (T : ℝ) {g : Parent N → ℝ} (hg : ∀ f, 0 ≤ g f)
    (a : History N) : 0 ≤ tailSum h T g a := sum_nonneg fun i _ => hg (a i)

private lemma tail_le_window (h : ℕ) (T : ℝ) {g : Parent N → ℝ} (hg : ∀ f, 0 ≤ g f)
    (a : History N) : ENNReal.ofReal (tailSum h T g a) ≤
      windowSum (fun r => ENNReal.ofReal (g (a r))) (timeChange a 0) (timeChange a T) := by
  rw [tailSum, ENNReal.ofReal_sum_of_nonneg (fun i _ => hg (a i)), windowSum]
  refine le_trans ?_ (sum_le_tsum (window h T a))
  apply sum_le_sum
  intro i hi
  obtain ⟨hi, hlt⟩ := mem_filter.mp hi
  have h1 := (mem_Ico.mp hi).1
  have hu : (i : ℕ∞) < timeChange a T :=
    lt_of_not_ge fun hh => hlt.not_ge ((hit_iff _ _ _).mp hh).2
  have hl : timeChange a 0 ≤ (i : ℕ∞) := by
    rw [timeChange_of_nonpos _ le_rfl]
    exact_mod_cast h1
  rw [ite_eq_left ⟨hl, hu⟩]

private lemma spent_bound (h : ℕ) (T : ℝ) {A : Ω → History N} (hA : Measurable A) :
    (∫⁻ ω, ENNReal.ofReal (spent h T (A ω)) ∂μ) ≤
      (∫⁻ ω, ENNReal.ofReal (pairMergerProb (A ω 0)) ∂μ) +
      (∫⁻ ω, ENNReal.ofReal (pairMergerProb (A ω 0)) ∂μ) +
      (∫⁻ ω, windowSum (fun r => ENNReal.ofReal (multipleMergerBound (A ω r)))
        (timeChange (A ω) 0) (timeChange (A ω) T) ∂μ) +
      (∫⁻ ω, windowSum (fun r => ENNReal.ofReal (pairMergerProb (A ω r) ^ 2))
        (timeChange (A ω) 0) (timeChange (A ω) T) ∂μ) := by
  let g := fun f : Parent N => pairMergerProb f ^ 2
  let c := fun ω => ENNReal.ofReal (pairMergerProb (A ω 0))
  let D := fun ω => ENNReal.ofReal (tailSum h T multipleMergerBound (A ω))
  let B := fun ω => ENNReal.ofReal (tailSum h T g (A ω))
  have mc : Measurable c := ((measurable_of_finite pairMergerProb).comp
    (measurable_pi_iff.mp hA 0)).ennreal_ofReal
  have md : Measurable D :=
    (reads_measurable hA (reads_tailSum h T multipleMergerBound)).ennreal_ofReal
  have hg (f) : 0 ≤ g f := sq_nonneg _
  have hd := tail_nonneg h T (multipleMergerBound_nonneg (N := N))
  have hb := tail_nonneg h T hg
  calc
    _ ≤ ∫⁻ ω, c ω + c ω + D ω + B ω ∂μ := by
      refine lintegral_mono fun ω => ?_
      have hc := pair_nonneg (A ω 0)
      have hu : localError (A ω 0) ≤ pairMergerProb (A ω 0) + pairMergerProb (A ω 0) :=
        add_le_add (multipleMergerBound_le_pairMergerProb _) (sq_le hc (pairMergerProb_le_one _))
      unfold c D B spent
      rw [ENNReal.ofReal_add (add_nonneg (error_nonneg _) (hd _)) (hb _),
        ENNReal.ofReal_add (error_nonneg _) (hd _), ← ENNReal.ofReal_add hc hc]
      exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hu) le_rfl) le_rfl
    _ ≤ _ := by
      have mc2 : Measurable (fun ω => c ω + c ω) := mc.add mc
      have mcD : Measurable (fun ω => c ω + c ω + D ω) := mc2.add md
      rw [lintegral_add_left mcD, lintegral_add_left mc2, lintegral_add_left mc]
      exact add_le_add (add_le_add le_rfl (lintegral_mono fun ω =>
        tail_le_window h T multipleMergerBound_nonneg (A ω)))
        (lintegral_mono fun ω => tail_le_window h T hg (A ω))

-- A missing hit is charged in ℕ∞, before taking any natural-number observation index.
private lemma clock_bound {A : Ω → History N} (hA : Measurable A) (hN : 0 < N)
    {T C : ℝ} (hc : 0 < C)
    (ht : (∫⁻ ω, ((timeChange (A ω) T - timeChange (A ω) 0 : ℕ∞) : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (C * N)) :
    μ.real {ω | clock (A ω) (horizon N) < T} ≤ C / N := by
  let B := {ω | clock (A ω) (horizon N) < T}
  have hm : MeasurableSet B :=
    measurableSet_lt (reads_measurable hA (reads_clock _ _)) measurable_const
  have he : (↑(N * N) : ℝ≥0∞) * μ B ≤ ENNReal.ofReal (C * N) := by
    rw [← lintegral_indicator_const hm]
    refine le_trans (lintegral_mono ?_) ht
    intro ω
    by_cases hw : ω ∈ B
    · rw [Set.indicator_of_mem hw]
      change (↑(N * N) : ℝ≥0∞) ≤ ((timeChange (A ω) T - timeChange (A ω) 0 : ℕ∞) : ℝ≥0∞)
      rw [timeChange_of_nonpos _ le_rfl]
      have hh : (horizon N : ℕ∞) ≤ timeChange (A ω) T := le_of_not_ge fun hle =>
        (show clock (A ω) (horizon N) < T from hw).not_ge ((hit_iff _ _ _).mp hle).2
      have hl := tsub_le_tsub_right hh 1
      rw [show (horizon N : ℕ∞) = ↑(N * N) + (1 : ℕ∞) by simp [horizon],
        show (↑(N * N) : ℕ∞) + 1 - 1 = ↑(N * N) by
          simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
            (ENat.natCast_sub (N * N + 1) 1).symm] at hl
      simpa only [ENat.toENNReal_coe] using ENat.toENNReal_mono hl
    rw [Set.indicator_of_notMem hw]
    exact bot_le
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    Nat.cast_mul] at hr
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hn]
  apply le_of_mul_le_mul_right _ hn
  change μ.real B * N * N ≤ _
  rw [measureReal_def]
  exact (le_of_eq (by ring : (μ B).toReal * N * N = (N : ℝ) * N * (μ B).toReal)).trans hr

private lemma large_spent {A : Ω → History N} (hA : Measurable A) {T δ : ℝ} (hδ : 0 < δ)
    (hf : (∫⁻ ω, ENNReal.ofReal (spent (horizon N) T (A ω)) ∂μ) ≠ ⊤) :
    μ.real {ω | δ ^ 2 < spent (horizon N) T (A ω)} ≤
      (∫⁻ ω, ENNReal.ofReal (spent (horizon N) T (A ω)) ∂μ).toReal / δ ^ 2 := by
  let B := {ω | δ ^ 2 < spent (horizon N) T (A ω)}
  have hm : MeasurableSet B := measurableSet_lt measurable_const
    (reads_measurable hA (reads_spent N (horizon_pos N) T))
  have he : ENNReal.ofReal (δ ^ 2) * μ B ≤
      ∫⁻ ω, ENNReal.ofReal (spent (horizon N) T (A ω)) ∂μ := by
    rw [← lintegral_indicator_const hm]
    refine lintegral_mono fun ω => ?_
    by_cases hw : ω ∈ B
    · rw [Set.indicator_of_mem hw]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hw)
    rw [Set.indicator_of_notMem hw]
    exact bot_le
  have hr := ENNReal.toReal_mono hf he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), mul_comm] at hr
  exact (le_div_iff₀ (sq_pos_of_pos hδ)).mpr hr

end Bounds

/-- **Kingman limit of genealogies of weighted resampling particle systems** (Koskela, Jenkins,
Johansen and Spanò 2020, Theorem 1, with the standing assumption in the form its proof uses). For
each `N`, let `A N` be the random parent maps of an interacting particle system with `N` particles
per generation, on a probability space `(Ω, μ)`: `A N ω r j` is the parent in generation `r + 1` of
particle `j` of generation `r`, generations being labelled backwards in time from the last one,
`0`, and the system running for infinitely many generations. Assume that `A N` is measurable and
satisfies the standing assumption `RandomAssignment μ (A N)`: given the offspring counts of all the
generations, the parental index vectors of distinct generations are independent, each uniform over
the vectors with its offspring counts.

Write `c_N(r)` and `D_N(r)` for the source's pair-merger probability and multiple-merger bound of
generation `r ≥ 1`, which are `pairMergerProb (A N ω (r - 1))` and
`multipleMergerBound (A N ω (r - 1))`, read from the parent map of the step from generation
`r - 1` to generation `r`, and `τ_N` for the time change `timeChange (A N ω)`; the sums
`∑_{r = τ_N(s) + 1}^{τ_N(t)}` are `windowSum` over the steps from generation `τ_N(s)` to
generation `τ_N(t)`. Suppose that, for all `0 ≤ s < t`, as `N → ∞`:

1. `E[∑_{r = τ_N(s) + 1}^{τ_N(t)} D_N(r)] → 0`;
2. `E[c_N(r)] → 0` for every generation `r ≥ 1`;
3. `E[∑_{r = τ_N(s) + 1}^{τ_N(t)} c_N(r)²] → 0`;
4. there is a constant `C = C_{t,s} > 0`, independent of `N`, with `E[τ_N(t) - τ_N(s)] ≤ C N`.

Then for every sample size `n`, all times `0 ≤ t_0 ≤ t_1 ≤ ⋯ ≤ t_k` and partitions
`x_0, …, x_k` of the sample `{0, …, n - 1}`, the probability that the genealogy
`G_{τ_N(t_i)}^{(n,N)}` (`genealogy n (A N ω)`) of the first `n` particles of generation `0` is `x_i`
for every `i` converges to `kingmanFDD n t x`, the probability that Kingman's `n`-coalescent,
started from the partition into singletons, is at `x_i` at time `t_i` for every `i`. That is,
`(G_{τ_N(t)}^{(n,N)})_{t ≥ 0}` converges to Kingman's `n`-coalescent in the sense of
finite-dimensional distributions.

Expectations are lower Lebesgue integrals of the nonnegative quantities, so an infinite expectation
violates conditions 1, 3 and 4; the difference of condition 4 is taken in `ℕ∞`. Condition 4 is
required for all large `N`, which is all the limit can see. Condition 4 with `s = 0` makes
`τ_N(t)` finite almost surely for large `N`, so the value `ENat.toNat ⊤ = 0` read where it is
infinite does not affect the probabilities. The formula of `τ_N(t)` gives `τ_N(0) = 1`, so at
`t_0 = 0` the conclusion concerns `G_1`. For `N < n` the sample does not fit and `genealogy` returns
the partition into singletons by convention.

Background, not part of the statement. Random assignment given all the offspring counts is the form
of the standing assumption that the source's proof uses. It is strictly stronger than the source's
statement for each generation separately, which does not give the conclusion, and it fails in
general when fitness is inherited, as in sequential Monte Carlo (Rubenthaler 2023; Koskela, Jenkins,
Johansen and Spanò 2024, Section 1), so the theorem does not give the source's Corollary 1. The
source writes the formula of `τ_N(t)` for `t > 0`; with `τ_N(0) = 1`, the sums of conditions 1 and 3
at `s = 0` leave out generation `1`, which condition 2 controls (`D_N ≤ c_N` and `c_N² ≤ c_N`).

Source: J. Koskela, P. A. Jenkins, A. M. Johansen and D. Spanò, "Asymptotic genealogies of
interacting particle systems with an application to sequential Monte Carlo", Ann. Statist. 48
(2020), 560–583, Theorem 1, with the standing assumption and the definitions of `c_N`, `D_N` and
`τ_N` from Section 2; erratum, Ann. Statist. 50 (2022), 2467–2468. Numbering of the preprint
arXiv:1804.01811v7. On the standing assumption: S. Rubenthaler, preprint arXiv:2305.03560 (2023);
J. Koskela, P. A. Jenkins, A. M. Johansen and D. Spanò, preprint arXiv:2406.16465v3, Section 1. -/
public theorem tendsto_fdd_genealogy_timeChange {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : (N : ℕ) → Ω → ℕ → Fin N → Fin N)
    (hA : ∀ N, Measurable (A N)) (hRA : ∀ N, RandomAssignment μ (A N))
    (hD : ∀ s t : ℝ, 0 ≤ s → s < t → Tendsto (fun N => ∫⁻ ω,
      windowSum (fun r => ENNReal.ofReal (multipleMergerBound (A N ω r)))
        (timeChange (A N ω) s) (timeChange (A N ω) t) ∂μ) atTop (𝓝 0))
    (hc : ∀ r : ℕ, Tendsto (fun N => ∫⁻ ω, ENNReal.ofReal (pairMergerProb (A N ω r)) ∂μ)
      atTop (𝓝 0))
    (hc2 : ∀ s t : ℝ, 0 ≤ s → s < t → Tendsto (fun N => ∫⁻ ω,
      windowSum (fun r => ENNReal.ofReal (pairMergerProb (A N ω r) ^ 2))
        (timeChange (A N ω) s) (timeChange (A N ω) t) ∂μ) atTop (𝓝 0))
    (hτ : ∀ s t : ℝ, 0 ≤ s → s < t → ∃ C > 0, ∀ᶠ N in atTop,
      ∫⁻ ω, ((timeChange (A N ω) t - timeChange (A N ω) s : ℕ∞) : ℝ≥0∞) ∂μ ≤
        ENNReal.ofReal (C * N))
    (n : ℕ) {k : ℕ} (t : Fin (k + 1) → ℝ) (ht0 : 0 ≤ t 0) (ht : Monotone t)
    (x : Fin (k + 1) → SamplePartition n) :
    Tendsto (fun N => μ.real
        {ω | ∀ i, genealogy n (A N ω) (timeChange (A N ω) (t i)).toNat = x i})
      atTop (𝓝 (kingmanFDD n t x)) := by
  let T := t (Fin.last k) + 1
  have hT (i) : t i ≤ T := (ht (Fin.le_last i)).trans (le_add_of_nonneg_right zero_le_one)
  have hp : 0 < T := by
    have := ht0.trans (ht (Fin.zero_le (Fin.last k)))
    exact add_pos_of_nonneg_of_pos this zero_lt_one
  obtain ⟨C, hC, hclock⟩ := hτ 0 T le_rfl hp
  let D := fun N => ∫⁻ ω, ENNReal.ofReal (spent (horizon N) T (A N ω)) ∂μ
  have hlim : Tendsto D atTop (𝓝 0) := by
    have he := (((hc 0).add (hc 0)).add (hD 0 T le_rfl hp)).add (hc2 0 T le_rfl hp)
    simp only [zero_add] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => bot_le) (fun N => spent_bound (horizon N) T (hA N))
  have hfin : ∀ᶠ N in atTop, D N < ⊤ := hlim.eventually_lt_const ENNReal.zero_lt_top
  have hd : Tendsto (fun N => (D N).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hlim
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have htol : Tendsto (tolerance n k) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tolerance_zero n k)
  obtain ⟨δ, hδ, hsmall, h1⟩ := (eventually_mem_nhdsWithin.and
    ((htol.eventually_lt_const (half_pos hε)).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))))).exists
  have hδ0 : 0 < δ := hδ
  have hrate : Tendsto (fun N : ℕ => C / (N : ℝ) + (D N).toReal / δ ^ 2) atTop (𝓝 0) := by
    have hcN : Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [zero_div, add_zero] using hcN.add (hd.div_const (δ ^ 2))
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 6, hclock, hfin,
    hrate.eventually_lt_const (half_pos hε)] with N hn hN hclockN hf hr
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (good_probability (hA N) (hRA N) hn hN (horizon_pos N) hδ0.le
    h1.le ht0 ht hT x) ?_
  have hb : μ.real {ω | ¬ Good (horizon N) T δ (A N ω)} ≤ C / N + (D N).toReal / δ ^ 2 := by
    let B := {ω | clock (A N ω) (horizon N) < T}
    let U := {ω | δ ^ 2 < spent (horizon N) T (A N ω)}
    have hu : {ω | ¬ Good (horizon N) T δ (A N ω)} ⊆ B ∪ U := by
      intro ω hω
      by_cases h : T ≤ clock (A N ω) (horizon N)
      · exact Or.inr (lt_of_not_ge fun hle => hω ⟨h, hle⟩)
      exact Or.inl (lt_of_not_ge h)
    exact ((measureReal_mono hu).trans (measureReal_union_le B U)).trans
      (add_le_add (clock_bound (hA N) (by omega) hC hclockN) (large_spent (hA N) hδ0 hf.ne))
  exact (add_lt_add hsmall (lt_of_le_of_lt hb hr)).trans_eq (add_halves ε)

end WantedExt.Biology.PopulationGenetics.Coalescent.ResamplingGenealogyKingmanWanted
