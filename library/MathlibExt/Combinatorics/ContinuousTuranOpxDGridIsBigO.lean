/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuranGrid
public import MathlibExt.Combinatorics.ContinuousTuranMonotonicity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Computability.Ackermann
public import MathlibExt.Combinatorics.ContinuousTuranRectangleAlteration
public import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound

public import MathlibExt.Combinatorics.ContinuousTuranPlanarIncrement
public import MathlibExt.Combinatorics.ContinuousTuranProjection
public import MathlibExt.Combinatorics.ContinuousTuranStaircase
public import MathlibExt.Combinatorics.ContinuousTuranSuperadditivity
public import MathlibExt.Combinatorics.ContinuousTuran
public import MathlibExt.Combinatorics.ContinuousTuranOpxUnionSegmentLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxDDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridTwoColumnsIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDRationalPointsEmbedIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridIsBigO
public import MathlibExt.Combinatorics.ContinuousTuranExistsOpxIsBigORpow
public import MathlibExt.Combinatorics.ContinuousTuranOpxRationalPointsIsTheta
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
/-!
# Upper bound for higher-dimensional grid patterns

The theorem `MetaMathlibExt.opxD_grid_isBigO` bounds the continuous Turán number of a finite
Cartesian grid by the power determined by its coordinate cardinalities.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Set MeasureTheory
open scoped ENNReal

private theorem zero_of_subsingleton {d : ℕ} (n : ℝ) {P : Set (Fin d → ℝ)}
    (hP : P.Subsingleton) : opxD d n P = 0 := by
  refine le_antisymm ((opxD_le_iff le_rfl).2 ?_) (opxD_nonneg ..)
  intro S _ _ hfree
  have hS : S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    apply hfree
    refine ⟨fun i _ => x i, ?_, fun _ _ => hx⟩
    intro i p hp q hq hqp
    have hpq := hP hp hq
    subst q
    exact (lt_irrefl _ hqp).elim
  rw [hS, measureReal_empty]

private theorem grid_subsingleton {d : ℕ} (X : Fin d → Finset ℝ)
    (hX : ∀ i, (X i).card ≤ 1) :
    (Set.univ.pi fun i => (X i : Set ℝ)).Subsingleton := by
  intro p hp q hq
  apply funext
  intro i
  exact (Finset.card_le_one_iff_subsingleton.mp (hX i))
    (Set.mem_univ_pi.mp hp i) (Set.mem_univ_pi.mp hq i)

private theorem grid_empty {d : ℕ} (X : Fin d → Finset ℝ) {i : Fin d}
    (hi : X i = ∅) : Set.univ.pi (fun j => (X j : Set ℝ)) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  have := Set.mem_univ_pi.mp hp i
  simp [hi] at this

/-- A finite set of lattice points contains no combinatorial box with side sizes `k`. -/
private def BoxFree {ι : Type} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (A : Finset (ι → ℕ)) : Prop :=
  ∀ C : ι → Finset ℕ, (∀ i, (C i).card = k i) → ¬ Fintype.piFinset C ⊆ A

private theorem peel_count {β : Type} [DecidableEq β] (Z : Finset β) (n t : ℕ) (ht : 1 ≤ t)
    (A : Finset (ℕ × β)) (hA : A ⊆ Finset.range n ×ˢ Z) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ D ∈ (Finset.range n).powersetCard t,
      ((Z.filter fun z => ∀ x ∈ D, (x, z) ∈ A).card : ℝ) ≤ M) :
    ∃ u : ℝ, 0 ≤ u ∧ (A.card : ℝ) ≤ t * Z.card + u ∧
      u ^ t ≤ (Z.card : ℝ) ^ (t - 1) * ((n : ℝ) ^ t * M) := by
  classical
  let N (z : β) := (Finset.range n).filter fun x => (x, z) ∈ A
  have hcard : A.card = ∑ z ∈ Z, (N z).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Z)
      (fun p hp => (Finset.mem_product.mp (hA hp)).2)]
    refine Finset.sum_congr rfl fun z _ => ?_
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      obtain ⟨hpA, hpz⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (hA hpA)).1,
        by simpa only [← hpz, Prod.mk.eta] using hpA⟩
    · intro p hp q hq heq
      exact Prod.ext heq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
    · intro x hx
      exact ⟨(x, z), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩, rfl⟩
  let S := (Finset.range n).powersetCard t
  let rel (z : β) (D : Finset ℕ) := D ⊆ N z
  have habove (z : β) : (S.bipartiteAbove rel z).card = (N z).card.choose t := by
    have heq : S.bipartiteAbove rel z = (N z).powersetCard t := by
      ext D
      simp only [Finset.mem_bipartiteAbove, Finset.mem_powersetCard, rel, S]
      exact ⟨fun h => ⟨h.2, h.1.2⟩,
        fun h => ⟨⟨h.1.trans (Finset.filter_subset _ _), h.2⟩, h.1⟩⟩
    rw [heq, Finset.card_powersetCard]
  have hbelow (D : Finset ℕ) (hD : D ∈ S) : ((Z.bipartiteBelow rel D).card : ℝ) ≤ M := by
    have heq : Z.bipartiteBelow rel D = Z.filter fun z => ∀ x ∈ D, (x, z) ∈ A := by
      ext z
      simp only [Finset.mem_bipartiteBelow, Finset.mem_filter, rel, N]
      constructor
      · rintro ⟨hz, h⟩
        exact ⟨hz, fun x hx => (Finset.mem_filter.mp (h hx)).2⟩
      · rintro ⟨hz, h⟩
        exact ⟨hz, fun x hx =>
          Finset.mem_filter.mpr ⟨(Finset.mem_powersetCard.mp hD).1 hx, h x hx⟩⟩
    rw [heq]
    exact hM D hD
  have hchoose : (∑ z ∈ Z, ((N z).card.choose t : ℝ)) ≤ (n.choose t : ℝ) * M := by
    calc (∑ z ∈ Z, ((N z).card.choose t : ℝ))
        = ∑ z ∈ Z, ((S.bipartiteAbove rel z).card : ℝ) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [habove]
      _ = ∑ D ∈ S, ((Z.bipartiteBelow rel D).card : ℝ) := by
          exact_mod_cast Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
      _ ≤ ∑ _D ∈ S, M := Finset.sum_le_sum hbelow
      _ = (n.choose t : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_range]
  let v (z : β) : ℝ := ((N z).card + 1 - t : ℕ)
  refine ⟨∑ z ∈ Z, v z, Finset.sum_nonneg fun z _ => Nat.cast_nonneg _, ?_, ?_⟩
  · rw [hcard, Nat.cast_sum]
    calc (∑ z ∈ Z, ((N z).card : ℝ)) ≤ ∑ z ∈ Z, ((t : ℝ) + v z) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have h : (N z).card ≤ t + ((N z).card + 1 - t) := by omega
          dsimp only [v]
          exact_mod_cast h
      _ = t * Z.card + ∑ z ∈ Z, v z := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · have hvpow (z : β) : v z ^ t ≤ ((N z).card.choose t : ℝ) * t.factorial :=
      (div_le_iff₀ (by positivity)).mp (Nat.pow_le_choose (α := ℝ) t (N z).card)
    have h2 : (n.choose t : ℝ) * t.factorial ≤ (n : ℝ) ^ t := by
      have h1 := Nat.choose_le_pow_div (α := ℝ) t n
      rwa [le_div_iff₀ (by positivity)] at h1
    have hsumpow : ∑ z ∈ Z, v z ^ t ≤ (n : ℝ) ^ t * M := by
      calc ∑ z ∈ Z, v z ^ t ≤ ∑ z ∈ Z, ((N z).card.choose t : ℝ) * t.factorial :=
            Finset.sum_le_sum fun z _ => hvpow z
        _ = (∑ z ∈ Z, ((N z).card.choose t : ℝ)) * t.factorial := by rw [Finset.sum_mul]
        _ ≤ ((n.choose t : ℝ) * M) * t.factorial :=
            mul_le_mul_of_nonneg_right hchoose (by positivity)
        _ = ((n.choose t : ℝ) * t.factorial) * M := by ring
        _ ≤ (n : ℝ) ^ t * M := mul_le_mul_of_nonneg_right h2 hM0
    have hpm : (∑ z ∈ Z, v z) ^ (t - 1 + 1) ≤
        (Z.card : ℝ) ^ (t - 1) * ∑ z ∈ Z, v z ^ (t - 1 + 1) :=
      pow_sum_le_card_mul_sum_pow (fun z _ => Nat.cast_nonneg _) (t - 1)
    rw [Nat.sub_add_cancel ht] at hpm
    exact hpm.trans (mul_le_mul_of_nonneg_left hsumpow (by positivity))

private theorem exponent_step (n m t : ℕ) {T c : ℝ} (hn : 0 < (n : ℝ)) (ht : 1 ≤ t)
    (hT : 0 < T) (hc : 0 ≤ c) :
    ((n : ℝ) ^ (m + 1)) ^ (t - 1) * ((n : ℝ) ^ t * (c * (n : ℝ) ^ ((m : ℝ) + 1 - 1 / T))) =
      (c ^ ((t : ℝ)⁻¹) * (n : ℝ) ^ ((m : ℝ) + 1 + 1 - 1 / ((t : ℝ) * T))) ^ t := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  rw [mul_pow, Real.rpow_inv_natCast_pow hc (by omega), ← pow_mul,
    ← Real.rpow_natCast ((n : ℝ) ^ _) t, ← Real.rpow_mul hn.le,
    ← Real.rpow_natCast (n : ℝ) ((m + 1) * (t - 1)), ← Real.rpow_natCast (n : ℝ) t,
    show ∀ a b e : ℝ, a * (b * (c * e)) = c * (a * b * e) from fun _ _ _ => by ring,
    ← Real.rpow_add hn, ← Real.rpow_add hn]
  congr 2
  push_cast [Nat.cast_sub ht]
  field_simp
  ring

private theorem box_bound (m : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    Fintype.card ι = m + 1 → ∀ (j : ι) (k : ι → ℕ), (∀ i, 1 ≤ k i) →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 1 ≤ n → ∀ A : Finset (ι → ℕ),
        A ⊆ Fintype.piFinset (fun _ => Finset.range n) → BoxFree k A →
          (A.card : ℝ) ≤ c * (n : ℝ) ^ ((Fintype.card ι : ℝ) -
            1 / ((∏ i, if i = j then 1 else k i : ℕ) : ℝ)) := by
  induction m with
  | zero =>
    intro ι _ _ hcard j k _
    have hsub : ∀ a b : ι, a = b := Fintype.card_le_one_iff.mp (by omega)
    have hprod : (∏ i, if i = j then 1 else k i) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [hsub i j]
    refine ⟨k j, Nat.cast_nonneg _, fun n _ A _ hfree => ?_⟩
    have he : ((Fintype.card ι : ℕ) : ℝ) - 1 / ((1 : ℕ) : ℝ) = 0 := by
      rw [hcard]
      norm_num
    rw [hprod, he, Real.rpow_zero, mul_one]
    by_contra! hlt
    obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (show k j ≤ A.card by exact_mod_cast hlt.le)
    refine hfree (fun i => B.image fun x => x i) (fun i => ?_) (fun x hx => ?_)
    · rw [Finset.card_image_of_injOn, hB, hsub i j]
      intro x _ y _ hxy
      funext l
      rw [hsub l i]
      exact hxy
    · obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hx j)
      have hbx' : b = x := funext fun l => by rw [hsub l j]; exact hbx
      exact hBA (hbx' ▸ hb)
  | succ m ih =>
    intro ι _ _ hcard j k hk
    obtain ⟨i0, hi0⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) j
    have hcard' : Fintype.card {i : ι // i ≠ i0} = m + 1 := by
      have h := Fintype.sum_eq_add_sum_subtype_ne (fun _ : ι => (1 : ℕ)) i0
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
      omega
    obtain ⟨c', hc', hbound'⟩ := ih {i : ι // i ≠ i0} hcard' ⟨j, hi0.symm⟩
      (fun i => k i.1) (fun i => hk i.1)
    simp only [hcard'] at hbound'
    set T' : ℕ := ∏ i : {i : ι // i ≠ i0}, if i = ⟨j, hi0.symm⟩ then 1 else k i.1 with hT'
    have hprod : (∏ i, if i = j then 1 else k i) = k i0 * T' := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i0]
      simp only [hi0, ite_false]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Subtype.ext_iff]
    have hT'pos : 0 < T' := Finset.prod_pos fun i _ => by
      split_ifs
      exacts [Nat.one_pos, lt_of_lt_of_le Nat.zero_lt_one (hk _)]
    refine ⟨k i0 + c' ^ ((k i0 : ℝ)⁻¹), by positivity, fun n hn A hA hfree => ?_⟩
    let e := Equiv.piSplitAt i0 (fun _ : ι => ℕ)
    let Z := Fintype.piFinset fun _ : {i : ι // i ≠ i0} => Finset.range n
    let A' := A.map e.toEmbedding
    have hA' : A' ⊆ Finset.range n ×ˢ Z := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      have hx' := Fintype.mem_piFinset.mp (hA hx)
      exact Finset.mem_product.mpr ⟨hx' i0, Fintype.mem_piFinset.mpr fun i => hx' i.1⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hT1 : (1 : ℝ) ≤ T' := by exact_mod_cast hT'pos
    have hk1 : (1 : ℝ) ≤ k i0 := by exact_mod_cast hk i0
    have hslice : ∀ D ∈ (Finset.range n).powersetCard (k i0),
        ((Z.filter fun z => ∀ x ∈ D, (x, z) ∈ A').card : ℝ) ≤
          c' * (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 1 / (T' : ℝ)) := by
      intro D hD
      apply hbound' n hn _ (Finset.filter_subset _ _)
      intro C hC hsub
      refine hfree (fun i => if h : i = i0 then D else C ⟨i, h⟩) (fun i => ?_) ?_
      · by_cases h : i = i0
        · subst h
          simpa using (Finset.mem_powersetCard.mp hD).2
        · simp [h, hC]
      · intro x hx
        have hx' := Fintype.mem_piFinset.mp hx
        have hxD : x i0 ∈ D := by simpa using hx' i0
        have hz : (fun i : {i : ι // i ≠ i0} => x i.1) ∈ Fintype.piFinset C :=
          Fintype.mem_piFinset.mpr fun i => by simpa [i.2] using hx' i.1
        have hmem := (Finset.mem_filter.mp (hsub hz)).2 (x i0) hxD
        exact (Finset.mem_map' e.toEmbedding).mp hmem
    obtain ⟨u, hu0, hAu, hupow⟩ := peel_count Z n (k i0) (hk i0) A' hA' _ (by positivity) hslice
    rw [Finset.card_map] at hAu
    have hZ : (Z.card : ℝ) = (n : ℝ) ^ (m + 1) := by
      rw [Fintype.card_piFinset]
      simp [hcard']
    rw [hZ] at hAu hupow
    rw [hprod, hcard]
    have hE1 : ((m + 1 : ℕ) : ℝ) ≤
        ((m + 1 + 1 : ℕ) : ℝ) - 1 / (((k i0 * T' : ℕ) : ℝ)) := by
      have h : 1 / (((k i0 * T' : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (Nat.mul_pos (hk i0) hT'pos))]
        push_cast
        nlinarith
      push_cast at h ⊢
      linarith
    have hpow1 : (n : ℝ) ^ (m + 1) ≤
        (n : ℝ) ^ (((m + 1 + 1 : ℕ) : ℝ) - 1 / (((k i0 * T' : ℕ) : ℝ))) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hE1
    have hu : u ≤ c' ^ ((k i0 : ℝ)⁻¹) *
        (n : ℝ) ^ (((m + 1 + 1 : ℕ) : ℝ) - 1 / (((k i0 * T' : ℕ) : ℝ))) := by
      rw [← pow_le_pow_iff_left₀ hu0 (by positivity) (show k i0 ≠ 0 by have := hk i0; omega)]
      refine hupow.trans_eq ?_
      have h := exponent_step n m (k i0) hn0 (hk i0) (by positivity : (0 : ℝ) < T') hc'
      push_cast at h ⊢
      exact h
    calc (A.card : ℝ) ≤ k i0 * (n : ℝ) ^ (m + 1) + u := hAu
      _ ≤ k i0 * (n : ℝ) ^ (((m + 1 + 1 : ℕ) : ℝ) - 1 / (((k i0 * T' : ℕ) : ℝ))) +
          c' ^ ((k i0 : ℝ)⁻¹) *
            (n : ℝ) ^ (((m + 1 + 1 : ℕ) : ℝ) - 1 / (((k i0 * T' : ℕ) : ℝ))) := by
          gcongr
      _ = _ := by ring

private theorem prod_ite_eq_prod_erase {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι)
    (k : ι → ℕ) : (∏ i, if i = j then 1 else k i) = ∏ i ∈ Finset.univ.erase j, k i := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [ite_true, one_mul]
  exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]

open scoped Classical in
private theorem card_sample_boxFree {d : ℕ} (X : Fin d → Finset ℝ) {S : Set (Fin d → ℝ)}
    {L : ℝ} (hL : 0 ≤ L) (hX : ∀ l, ∀ x ∈ X l, ∀ y ∈ X l, y - x ≤ L)
    (hfree : ¬ ContainsPatternD S (Set.univ.pi fun i => (X i : Set ℝ))) (n : ℕ)
    (t : Fin d → ℝ) :
    BoxFree (fun l => (X l).card) ((Fintype.piFinset fun _ : Fin d => Finset.range n).filter
      (fun i : Fin d → ℕ => (fun l => (i l : ℝ) * L + t l) ∈ S)) := by
  classical
  intro C hC hsub
  apply hfree
  let e (l : Fin d) := ((X l).orderIsoOfFin rfl).symm.trans ((C l).orderIsoOfFin (hC l))
  let f (l : Fin d) (x : ℝ) : ℝ :=
    if hx : x ∈ X l then ((e l ⟨x, hx⟩ : ℕ) : ℝ) * L + t l else 0
  have hf (l : Fin d) {x : ℝ} (hx : x ∈ X l) : f l x = ((e l ⟨x, hx⟩ : ℕ) : ℝ) * L + t l := by
    simp only [f, hx, dite_true]
  refine ⟨f, ?_, ?_⟩
  · intro l p hp q hq hqp
    have hpX : p l ∈ X l := Set.mem_univ_pi.mp hp l
    have hqX : q l ∈ X l := Set.mem_univ_pi.mp hq l
    have hlt : (e l ⟨q l, hqX⟩ : ℕ) < e l ⟨p l, hpX⟩ :=
      (e l).strictMono (show (⟨q l, hqX⟩ : X l) < ⟨p l, hpX⟩ from hqp)
    have hstep : ((e l ⟨q l, hqX⟩ : ℕ) : ℝ) + 1 ≤ (e l ⟨p l, hpX⟩ : ℕ) := by
      exact_mod_cast hlt
    rw [hf l hpX, hf l hqX]
    have hmul := mul_le_mul_of_nonneg_right hstep hL
    linarith [hX l (q l) hqX (p l) hpX]
  · intro p hp
    have hpX (l : Fin d) : p l ∈ X l := Set.mem_univ_pi.mp hp l
    have hmem : (fun l => (e l ⟨p l, hpX l⟩ : ℕ)) ∈ Fintype.piFinset C :=
      Fintype.mem_piFinset.mpr fun l => (e l ⟨p l, hpX l⟩).property
    have h := (Finset.mem_filter.mp (hsub hmem)).2
    convert h using 1
    funext l
    exact hf l (hpX l)

open scoped Classical in
private theorem volume_le_of_samples {d n : ℕ} {S : Set (Fin d → ℝ)} {L B : ℝ}
    (hL : 1 < L) (hn : 1 ≤ n) (hS : MeasurableSet S) (hSn : S ⊆ Icc 0 (fun _ => (n : ℝ)))
    (hB : ∀ t : Fin d → ℝ, (((Fintype.piFinset fun _ : Fin d => Finset.range n).filter
        (fun i : Fin d → ℕ => (fun l => (i l : ℝ) * L + t l) ∈ S)).card : ℝ) ≤ B) :
    volume.real S ≤ L ^ d * B := by
  classical
  have hL₀ : 0 < L := by linarith
  have hB₀ : 0 ≤ B := (Nat.cast_nonneg _).trans (hB 0)
  let G := Fintype.piFinset fun _ : Fin d => Finset.range n
  let corner (i : Fin d → ℕ) : Fin d → ℝ := fun l => (i l : ℝ) * L
  let W : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Ico 0 L
  let sample (i : Fin d → ℕ) := (corner i + ·) ⁻¹' S
  let μ := (volume : Measure (Fin d → ℝ)).restrict W
  have hpres (i : Fin d → ℕ) : MeasurePreserving (corner i + ·) volume volume :=
    measurePreserving_add_left _ _
  have hpres' (i : Fin d → ℕ) : MeasurePreserving (-corner i + ·) volume volume :=
    measurePreserving_add_left _ _
  have hsample (i : Fin d → ℕ) : MeasurableSet (sample i) := (hpres i).measurable hS
  have hW : MeasurableSet W := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hcover : S ⊆ ⋃ i ∈ G, (-corner i + ·) ⁻¹' (sample i ∩ W) := by
    intro x hx
    have hxn := hSn hx
    have hidx (l : Fin d) : ⌊x l / L⌋₊ < n := by
      apply (Nat.floor_lt (div_nonneg (hxn.1 l) hL₀.le)).2
      apply (div_lt_iff₀ hL₀).2
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [hxn.2 l]
    refine Set.mem_iUnion₂.mpr ⟨fun l => ⌊x l / L⌋₊,
      Fintype.mem_piFinset.mpr fun l => Finset.mem_range.mpr (hidx l), ?_, ?_⟩
    · change corner _ + (-corner _ + x) ∈ S
      rwa [add_neg_cancel_left]
    · intro l _
      have hfloor := Nat.floor_le (div_nonneg (hxn.1 l) hL₀.le)
      have hlt := Nat.lt_floor_add_one (x l / L)
      have h1 := (le_div_iff₀ hL₀).mp hfloor
      have h2 := (div_lt_iff₀ hL₀).mp hlt
      simp only [Pi.add_apply, Pi.neg_apply, corner]
      constructor <;> nlinarith
  have hsum : volume S ≤ ∑ i ∈ G, μ (sample i) := by
    calc volume S ≤ volume (⋃ i ∈ G, (-corner i + ·) ⁻¹' (sample i ∩ W)) :=
          measure_mono hcover
      _ ≤ ∑ i ∈ G, volume ((-corner i + ·) ⁻¹' (sample i ∩ W)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ i ∈ G, μ (sample i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(hpres' i).measure_preimage ((hsample i).inter hW).nullMeasurableSet,
            Measure.restrict_apply (hsample i)]
  let f (i : Fin d → ℕ) := (sample i).indicator (fun _ => (1 : ℝ≥0∞))
  have hf (i : Fin d → ℕ) : Measurable (f i) := measurable_const.indicator (hsample i)
  have havg : volume S ≤ ENNReal.ofReal B * volume W := by
    calc volume S ≤ ∑ i ∈ G, μ (sample i) := hsum
      _ = ∫⁻ t, (∑ i ∈ G, f i t) ∂μ := by
        rw [lintegral_finsetSum _ (fun i _ => hf i)]
        exact Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hsample i)).symm
      _ ≤ ∫⁻ _, ENNReal.ofReal B ∂μ := by
        apply lintegral_mono
        intro t
        have hcard : ∑ i ∈ G, f i t =
            ((G.filter fun i => corner i + t ∈ S).card : ℝ≥0∞) := by
          rw [← Finset.sum_boole]
          exact Finset.sum_congr rfl fun i _ => by simp [f, sample, Set.indicator_apply]
        change ∑ i ∈ G, f i t ≤ ENNReal.ofReal B
        rw [hcard, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (hB t)
      _ = ENNReal.ofReal B * volume W := by
        rw [lintegral_const, Measure.restrict_apply_univ]
  have hWvol : volume W = ENNReal.ofReal L ^ d := by
    have h := Real.volume_pi_Ico (a := fun _ : Fin d => (0 : ℝ)) (b := fun _ => L)
    simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h
  rw [hWvol] at havg
  have hfinite : ENNReal.ofReal B * ENNReal.ofReal L ^ d ≠ ∞ := by finiteness
  have h := ENNReal.toReal_mono hfinite havg
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hB₀,
    ENNReal.toReal_ofReal hL₀.le] at h
  rw [measureReal_def, mul_comm]
  exact h

private theorem card_ratio {d : ℕ} (X : Fin d → Finset ℝ)
    (hX : ∀ i, 0 < (X i).card) (j : Fin d)
    (hj : (Finset.univ.sup fun i => (X i).card) = (X j).card) :
    ((Finset.univ.sup fun i => (X i).card : ℕ) : ℝ) / ((∏ i, (X i).card : ℕ) : ℝ) =
      1 / ((∏ i ∈ Finset.univ.erase j, (X i).card : ℕ) : ℝ) := by
  have hr : ((X j).card : ℝ) ≠ 0 := by exact_mod_cast (hX j).ne'
  have hK : (∏ i ∈ Finset.univ.erase j, (X i).card : ℕ) ≠ 0 := by
    exact (Finset.prod_pos fun i _ => hX i).ne'
  have hKr : ((∏ i ∈ Finset.univ.erase j, (X i).card : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast hK
  rw [hj, ← Finset.mul_prod_erase Finset.univ (fun i => (X i).card) (Finset.mem_univ j)]
  push_cast
  field_simp

end Helpers

/-- **Upper bound for higher-dimensional grid patterns.** Let $X_1, \dots, X_d$ be finite sets of
real numbers, $k_i = |X_i|$, and $P = X_1 \times \dots \times X_d \subseteq \mathbb{R}^d$. Put
$\alpha = \max_i k_i / \prod_i k_i$ if $d \ge 1$ and every $k_i$ is positive, and $\alpha = 0$
otherwise. Then $\mathrm{opx}(n, P, d) = O(n^{d - \alpha})$ as the natural number $n \to \infty$.

When some $k_i = 0$ the grid $P$ is empty and the bound reads $O(n^d)$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 5.13
(`integers-2024-A1-cor-5-13`). -/
public theorem opxD_grid_isBigO {d : ℕ} (X : Fin d → Finset ℝ) :
    (fun n : ℕ => opxD d n (Set.univ.pi fun i => (X i : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ ((d : ℝ) -
        ((Finset.univ.sup fun i => (X i).card : ℕ) : ℝ) / ((∏ i, (X i).card : ℕ) : ℝ)))
    := by
  classical
  by_cases hsmall : ∀ i, (X i).card ≤ 1
  · have hz (n : ℕ) : opxD d n (Set.univ.pi fun i => (X i : Set ℝ)) = 0 :=
      zero_of_subsingleton n (grid_subsingleton X hsmall)
    simp only [hz]
    exact Asymptotics.isBigO_zero _ _
  by_cases hempty : ∃ i, X i = ∅
  · obtain ⟨i, hi⟩ := hempty
    rw [grid_empty X hi]
    simp only [opxD_empty]
    exact Asymptotics.isBigO_zero _ _
  have hX : ∀ i, 0 < (X i).card := by
    intro i
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun hi => hempty ⟨i, hi⟩)
  have hd : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    subst d
    exact hsmall (by intro i; exact Fin.elim0 i)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i => (X i).card)
  rw [card_ratio X hX j hj]
  obtain ⟨c, hc0, hbound⟩ := box_bound (d - 1) (Fin d) (by simp; omega) j
    (fun i => (X i).card) hX
  rw [prod_ite_eq_prod_erase, Fintype.card_fin] at hbound
  let R : ℝ := ∑ l, ∑ x ∈ X l, |x|
  have hR (l : Fin d) {x : ℝ} (hx : x ∈ X l) : |x| ≤ R :=
    (Finset.single_le_sum (f := fun x => |x|) (fun z _ => abs_nonneg z) hx).trans
      (Finset.single_le_sum (f := fun l => ∑ x ∈ X l, |x|)
        (fun l _ => Finset.sum_nonneg fun z _ => abs_nonneg z) (Finset.mem_univ l))
  let L : ℝ := 2 + 2 * R
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun z _ => abs_nonneg z
  have hL : 1 < L := by linarith
  have hXL (l : Fin d) (x : ℝ) (hx : x ∈ X l) (y : ℝ) (hy : y ∈ X l) : y - x ≤ L := by
    have h1 := hR l hx
    have h2 := hR l hy
    have h3 := le_abs_self y
    have h4 := neg_abs_le x
    linarith
  refine Asymptotics.IsBigO.of_bound (L ^ d * c) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (opxD_nonneg ..), Real.norm_of_nonneg (by positivity), mul_assoc]
  apply (opxD_le_iff (by positivity)).2
  intro S hS hSn hfree
  apply volume_le_of_samples hL hn hS.measurableSet hSn
  intro t
  exact hbound n hn _ (Finset.filter_subset _ _)
    (card_sample_boxFree X (by linarith) hXL hfree n t)

end

end MetaMathlibExt
