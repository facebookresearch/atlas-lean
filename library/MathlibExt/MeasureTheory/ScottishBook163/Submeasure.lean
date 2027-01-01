/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Disjointed
public import Mathlib.Order.PartialSups

/-!
# Disjoint families and diagonal choices for Boolean submeasures

An exhaustive function that is strictly positive on nonbottom elements makes every disjoint
family countable. A continuous submeasure that is strictly positive on nonbottom elements
satisfies the diagonal distributivity law for countably many increasing rows.

## References

* [M. Talagrand, *Maharam's problem* (§7, Lemma 7.1 and proof of Theorem 1.3)][talagrand2006maharam]
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MathlibExt.MeasureTheory.BooleanSubmeasure

/-- A positive exhaustive function bounds the cardinality of any disjoint family by `ℵ₀`. -/
theorem countable_of_exhaustive {B : Type*} [SemilatticeInf B] [OrderBot B] (φ : B → ℝ)
    (hpos : ∀ a, a ≠ ⊥ → 0 < φ a)
    (hexh : ∀ a : ℕ → B, Pairwise (fun i j ↦ Disjoint (a i) (a j)) →
      Tendsto (fun n ↦ φ (a n)) atTop (𝓝 0)) (S : Set B)
    (hS : S.Pairwise Disjoint) : S.Countable := by
  let E (n : ℕ) := {a ∈ S | 1 / (n + 1 : ℝ) ≤ φ a}
  have hfin (n : ℕ) : (E n).Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding (E n) hinf
    have hd : Pairwise (fun i j ↦ Disjoint (e i : B) (e j : B)) := fun i j hij ↦
      hS (e i).property.1 (e j).property.1 fun h ↦ hij (e.injective (Subtype.ext h))
    have hlim := hexh (fun i ↦ (e i : B)) hd
    have hlt : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨i, hi⟩ := (hlim.eventually_lt_const hlt).exists
    exact hi.not_ge (e i).property.2
  refine ((Set.countable_iUnion fun n ↦ (hfin n).countable).insert ⊥).mono ?_
  intro a ha
  by_cases h : a = ⊥
  · exact Or.inl h
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos a h)
    exact Or.inr (Set.mem_iUnion.mpr ⟨n, ha, hn.le⟩)

/-- A real submeasure with continuity from above at the bottom element. -/
structure ContinuousSubmeasure (B : Type*) [CompleteBooleanAlgebra B] where
  /-- The submeasure as a monotone function. -/
  val : B →o ℝ
  /-- The empty join has mass zero. -/
  map_bot : val ⊥ = 0
  /-- A binary join has mass at most the sum of the two masses. -/
  sup_le : ∀ a b, val (a ⊔ b) ≤ val a + val b
  /-- The masses of a decreasing sequence with zero infimum tend to zero. -/
  continuous_bot : ∀ a : ℕ → B, Antitone a → iInf a = ⊥ →
    Tendsto (fun n ↦ val (a n)) atTop (𝓝 0)

namespace ContinuousSubmeasure

variable {B : Type*} [CompleteBooleanAlgebra B] (ν : ContinuousSubmeasure B)

/-- The deficit from the join of an increasing sequence tends to zero. -/
theorem tendsto_sdiff (a : ℕ → B) (ha : Monotone a) {b : B} (hb : b ≤ iSup a) :
    Tendsto (fun n ↦ ν.val (b \ a n)) atTop (𝓝 0) := by
  apply ν.continuous_bot _ (fun _ _ h ↦ sdiff_le_sdiff_left (ha h))
  apply bot_unique
  refine le_trans (le_inf ?_ ?_) (inf_compl_eq_bot (a := iSup a)).le
  · exact (iInf_le (fun n ↦ b \ a n) 0).trans (sdiff_le.trans hb)
  · rw [compl_iSup]
    refine le_iInf fun n ↦ (iInf_le (fun i ↦ b \ a i) n).trans ?_
    rw [_root_.sdiff_eq]
    exact inf_le_right

/-- Any uniform bound on the finite sums of masses bounds the countable join. -/
theorem iSup_le_of_sum_le (a : ℕ → B) {c : ℝ}
    (hc : ∀ s : Finset ℕ, ∑ i ∈ s, ν.val (a i) ≤ c) : ν.val (iSup a) ≤ c := by
  have hfin (s : Finset ℕ) : ν.val (s.sup a) ≤ ∑ i ∈ s, ν.val (a i) := by
    induction s using Finset.induction_on with
    | empty => simp [ν.map_bot]
    | @insert i s hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi]
      exact (ν.sup_le _ _).trans (add_le_add le_rfl ih)
  let p := partialSups a
  have hlim := ν.tendsto_sdiff p p.monotone (b := iSup a) (iSup_partialSups_eq a).ge
  have bound (n : ℕ) : ν.val (iSup a) ≤ c + ν.val (iSup a \ p n) := calc
    _ ≤ ν.val (p n ⊔ (iSup a \ p n)) := ν.val.monotone le_sup_sdiff
    _ ≤ _ := (ν.sup_le _ _).trans (add_le_add (by
      rw [show p n = (Finset.range (n + 1)).sup a from partialSups_eq_sup_range a n]
      exact (hfin _).trans (hc _)) le_rfl)
  exact ge_of_tendsto' (by simpa only [add_zero] using tendsto_const_nhds.add hlim) bound

/-- A strictly positive continuous submeasure gives the diagonal distributivity law for
countably many increasing rows. -/
theorem diagonal (hpos : ∀ x, x ≠ ⊥ → 0 < ν.val x) (a : ℕ → ℕ → B)
    (ha : ∀ i, Monotone (a i)) :
    (⨅ i, ⨆ j, a i j) = ⨆ f : ℕ → ℕ, ⨅ i, a i (f i) := by
  refine le_antisymm ?_ le_iInf_iSup
  let b := ⨅ i, ⨆ j, a i j
  let t := ⨆ f : ℕ → ℕ, ⨅ i, a i (f i)
  change b ≤ t
  by_contra hbt
  have h := hpos (b \ t) (fun hd ↦ hbt (sdiff_eq_bot_iff.mp hd))
  obtain ⟨δ, hδ, hsum⟩ := (Set.countable_univ (α := ℕ)).exists_pos_forall_sum_le (half_pos h)
  have hrow (i : ℕ) : ∃ j, ν.val (b \ a i j) < δ i :=
    ((ν.tendsto_sdiff (a i) (ha i) (iInf_le _ i)).eventually_lt_const (hδ i)).exists
  choose f hf using hrow
  have hb : b \ t ≤ ⨆ i, b \ a i (f i) := by
    rw [← sdiff_iInf_eq]
    exact sdiff_le_sdiff_left (le_iSup (fun g : ℕ → ℕ ↦ ⨅ i, a i (g i)) f)
  have hs : ν.val (b \ t) ≤ ν.val (b \ t) / 2 := (ν.val.monotone hb).trans <|
    ν.iSup_le_of_sum_le _ fun s ↦ (Finset.sum_le_sum fun i _ ↦ (hf i).le).trans
      (hsum s (Set.subset_univ _))
  exact (half_lt_self h).not_ge hs

/-- Continuity from above implies exhaustivity: the joins of the tails of a disjoint
sequence decrease to bottom. -/
theorem exhaustive (a : ℕ → B) (ha : Pairwise (fun i j ↦ Disjoint (a i) (a j))) :
    Tendsto (fun n ↦ ν.val (a n)) atTop (𝓝 0) := by
  let r (n : ℕ) := ⨆ j ≥ n, a j
  have hr : Antitone r := fun m _ h ↦ iSup_le fun j ↦ iSup_le fun hj ↦
    le_iSup_of_le j (le_iSup (fun _ : m ≤ j ↦ a j) (h.trans hj))
  have hzero : iInf r = ⊥ := by
    refine Disjoint.eq_bot_of_le (b := r 0) ?_ (iInf_le r 0)
    refine disjoint_iSup_iff.mpr fun j ↦ disjoint_iSup_iff.mpr fun _ ↦ ?_
    apply Disjoint.mono_left (iInf_le r (j + 1))
    exact iSup_disjoint_iff.mpr fun k ↦ iSup_disjoint_iff.mpr fun hk ↦
      ha (Nat.ne_of_gt hk)
  refine squeeze_zero' ?_ ?_ (ν.continuous_bot r hr hzero)
  · exact Eventually.of_forall fun n ↦ ν.map_bot ▸ ν.val.monotone (bot_le : ⊥ ≤ a n)
  · exact Eventually.of_forall fun n ↦ ν.val.monotone
      (le_iSup_of_le n (le_iSup (fun _ : n ≤ n ↦ a n) le_rfl))

/-- Every continuous submeasure is absolutely continuous with respect to a strictly positive
continuous submeasure on the same complete Boolean algebra. -/
theorem absolutelyContinuous (hpos : ∀ x, x ≠ ⊥ → 0 < ν.val x) (μ : ContinuousSubmeasure B)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x, ν.val x ≤ δ → μ.val x ≤ ε := by
  by_contra! h
  let g (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hg (n : ℕ) : 0 < g n := by dsimp [g]; positivity
  choose a hν hμ using fun n ↦ h (g n) (hg n)
  let r (n : ℕ) := ⨆ k, a (k + n)
  have hr : Antitone r := by
    intro m n hmn
    refine iSup_le fun k ↦ le_iSup_of_le (k + (n - m)) ?_
    exact le_of_eq (congrArg a (by omega))
  have hsmall (n : ℕ) : ν.val (r n) ≤ ∑' k, g (k + n) := by
    apply ν.iSup_le_of_sum_le
    intro s
    refine (Finset.sum_le_sum fun i _ ↦ hν (i + n)).trans ?_
    exact Summable.sum_le_tsum s (fun _ _ ↦ (hg _).le)
      (summable_geometric_two.comp_injective (add_left_injective n))
  have hzero : iInf r = ⊥ := by
    by_contra hn
    exact (hpos _ hn).not_ge (ge_of_tendsto' (tendsto_sum_nat_add g) fun n ↦
      (ν.val.monotone (iInf_le r n)).trans (hsmall n))
  apply hε.not_ge (ge_of_tendsto' (μ.continuous_bot r hr hzero) fun n ↦ ?_)
  exact (hμ n).le.trans (μ.val.monotone (by simpa using le_iSup (fun k ↦ a (k + n)) 0))

end ContinuousSubmeasure

section Additive

variable {B : Type*} [CompleteBooleanAlgebra B] {μ : B → ℝ}

/-- Countable additivity specializes to additivity on disjoint pairs. -/
theorem map_disjoint_sup (hzero : μ ⊥ = 0)
    (hadd : ∀ a : ℕ → B, Pairwise (fun i j ↦ Disjoint (a i) (a j)) →
      HasSum (fun n ↦ μ (a n)) (μ (iSup a))) {x y : B} (hd : Disjoint x y) :
    μ (x ⊔ y) = μ x + μ y := by
  let a : ℕ → B | 0 => x | 1 => y | _ + 2 => ⊥
  have ha : Pairwise (fun i j ↦ Disjoint (a i) (a j)) := by
    rintro (_ | _ | i) (_ | _ | j) hij <;>
      first | exact (hij rfl).elim | exact hd | exact hd.symm | exact disjoint_bot_left
            | exact disjoint_bot_right
  have hsup : iSup a = x ⊔ y := by
    refine le_antisymm (iSup_le ?_) (sup_le (le_iSup a 0) (le_iSup a 1))
    rintro (_ | _ | i) <;> simp [a]
  have ht : HasSum (fun n ↦ μ (a (n + 2))) 0 := by simp [a, hzero]
  have hsum := HasSum.sum_range_add (f := fun n ↦ μ (a n)) (k := 2) ht
  simpa only [hsup, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] using
    (hadd a ha).unique hsum

/-- For an increasing sequence, countable additivity computes the mass of its join as a limit. -/
theorem tendsto_additive_iSup (hzero : μ ⊥ = 0)
    (hadd : ∀ a : ℕ → B, Pairwise (fun i j ↦ Disjoint (a i) (a j)) →
      HasSum (fun n ↦ μ (a n)) (μ (iSup a))) (a : ℕ → B) (ha : Monotone a) :
    Tendsto (fun n ↦ μ (a n)) atTop (𝓝 (μ (iSup a))) := by
  let d := disjointed a
  have hd := disjoint_disjointed a
  have hs (n : ℕ) : μ (partialSups d n) = ∑ i ∈ Finset.range (n + 1), μ (d i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, ← Nat.succ_eq_add_one,
        show partialSups d n.succ = partialSups d n ⊔ d n.succ from partialSups_succ d n]
      exact map_disjoint_sup hzero hadd (partialSups_disjoint_of_disjoint d hd n.lt_succ_self)
  have hlim := ((hadd d hd).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), μ (d i)) atTop (𝓝 (μ (iSup d))) at hlim
  simp only [← hs, d, partialSups_disjointed, iSup_disjointed] at hlim
  exact (show (fun n ↦ μ (partialSups a n)) = fun n ↦ μ (a n) from
    funext fun n ↦ congrArg μ (congrFun ha.partialSups_eq n)) ▸ hlim

/-- A nonnegative, real-valued, countably additive function on a complete Boolean algebra is
an order-continuous submeasure with the same values. -/
def ContinuousSubmeasure.ofCountablyAdditive (hzero : μ ⊥ = 0) (hnonneg : ∀ x, 0 ≤ μ x)
    (hadd : ∀ a : ℕ → B, Pairwise (fun i j ↦ Disjoint (a i) (a j)) →
      HasSum (fun n ↦ μ (a n)) (μ (iSup a))) : ContinuousSubmeasure B := by
  have hmono : Monotone μ := by
    intro x y hxy
    calc μ x ≤ μ x + μ (y \ x) := le_add_of_nonneg_right (hnonneg _)
         _ = μ (x ⊔ y \ x) := (map_disjoint_sup hzero hadd disjoint_sdiff_self_right).symm
         _ = μ y := congrArg μ (sup_sdiff_cancel_right hxy)
  refine ⟨⟨μ, hmono⟩, hzero, ?_, ?_⟩
  · intro x y
    change μ (x ⊔ y) ≤ μ x + μ y
    calc μ (x ⊔ y) = μ (x ⊔ y \ x) := congrArg μ (sup_sdiff_eq_sup (c := x) le_rfl).symm
         _ = μ x + μ (y \ x) := map_disjoint_sup hzero hadd disjoint_sdiff_self_right
         _ ≤ _ := add_le_add le_rfl (hmono sdiff_le)
  · intro a ha hbot
    let p (n : ℕ) := (a n)ᶜ
    have hp : Monotone p := fun _ _ h ↦ compl_le_compl (ha h)
    have hsup : iSup p = ⊤ := by rw [show iSup p = (iInf a)ᶜ from compl_iInf.symm, hbot, compl_bot]
    have heq (n : ℕ) : μ ⊤ - μ (p n) = μ (a n) := by
      apply sub_eq_iff_eq_add.mpr
      simpa [p] using map_disjoint_sup hzero hadd (disjoint_compl_right (a := a n))
    have hlim := tendsto_additive_iSup hzero hadd p hp
    rw [hsup] at hlim
    change Tendsto (fun n ↦ μ (a n)) atTop (𝓝 0)
    simpa only [heq, sub_self] using (tendsto_const_nhds (x := μ ⊤)).sub hlim

end Additive

end MathlibExt.MeasureTheory.BooleanSubmeasure
