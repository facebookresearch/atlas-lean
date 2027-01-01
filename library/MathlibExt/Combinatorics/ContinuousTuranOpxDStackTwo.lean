/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import MathlibExt.Combinatorics.ContinuousTuranAvoidance
import MathlibExt.Combinatorics.ContinuousTuranOpxGridTwoColumnsIsTheta
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Two-layer stacks of planar patterns

For a nontrivial planar pattern with continuous Turán number $O(n)$, the stack at
heights $c$ and $2c$, where $c>0$, has continuous Turán number $\Theta(n^{5/2})$.
-/

namespace MetaMathlibExt

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal

namespace opxD_stack_two_isTheta

private abbrev layers (P : Set (ℝ × ℝ)) (c : ℝ) : Set (Fin 3 → ℝ) :=
  {v | (v 0, v 1) ∈ P ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ v 2 = i * c}

private abbrev slice (S : Set (Fin 3 → ℝ)) (z : ℝ) : Set (ℝ × ℝ) :=
  {p | ![p.1, p.2, z] ∈ S}

variable {P : Set (ℝ × ℝ)} {S : Set (Fin 3 → ℝ)} {n c K : ℝ}

private lemma slice_subset (hSn : S ⊆ Icc 0 (fun _ => n)) {z : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ slice S z) : p ∈ Icc 0 n ×ˢ Icc 0 n ∧ z ∈ Icc 0 n :=
  ⟨⟨⟨(hSn hp).1 0, (hSn hp).2 0⟩, ⟨(hSn hp).1 1, (hSn hp).2 1⟩⟩,
    ⟨(hSn hp).1 2, (hSn hp).2 2⟩⟩

private lemma open_incidence (hS : IsOpen S) :
    IsOpen {q : (ℝ × ℝ) × ℝ | q.1 ∈ slice S q.2} := by
  apply hS.preimage (f := fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2, q.2])
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst.fst
  · exact continuous_fst.snd
  · exact continuous_snd

-- A common copy at separated heights lifts by sending c to a and 2c to b.
private lemma separated_free (hc : 0 < c) (hfree : ¬ ContainsPatternD S (layers P c))
    {a b : ℝ} (hab : a + c ≤ b) : ¬ PointSetContainsPattern (slice S a ∩ slice S b) P := by
  rintro ⟨f, g, hf, hg, h⟩
  let k (t : ℝ) := if t = c then a else b
  have heights {v : Fin 3 → ℝ} (hv : v ∈ layers P c) : v 2 = c ∨ v 2 = 2 * c := by
    obtain ⟨_, i, hi, hi', he⟩ := hv
    rcases show i = 1 ∨ i = 2 by omega with rfl | rfl <;> simp [he]
  have hne : 2 * c ≠ c := by linarith
  apply hfree
  refine ⟨![f, g, k], ?_, ?_⟩
  · intro i p hp q hq hlt
    fin_cases i
    · exact hf _ hp.1 _ hq.1 hlt
    · exact hg _ hp.1 _ hq.1 hlt
    · change q 2 < p 2 at hlt
      change p 2 - q 2 ≤ k (p 2) - k (q 2)
      rcases heights hp with h₁ | h₁ <;> rcases heights hq with h₂ | h₂ <;>
        simp only [h₁, h₂, k, hne, ↓reduceIte] <;> linarith
  · intro v hv
    have he : (fun i => ![f, g, k] i (v i)) = ![f (v 0), g (v 1), k (v 2)] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    rcases heights hv with hz | hz
    · rw [hz, show k c = a by simp [k]]
      exact (h _ hv.1).1
    · rw [hz, show k (2 * c) = b by simp [k, hne]]
      exact (h _ hv.1).2

private lemma square_volume (hn : 0 ≤ n) :
    volume (Icc 0 n ×ˢ Icc 0 n) = ENNReal.ofReal (n ^ 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_pow hn, sq]

-- For each height z the exceptional heights lie in an interval of length 2c.
private lemma slice_integral (hn : 0 < n) (hc : 0 < c) (hK : 0 < K) (hlin : opx n P ≤ K * n)
    (hS : IsOpen S) (hSn : S ⊆ Icc 0 (fun _ => n)) (hfree : ¬ ContainsPatternD S (layers P c))
    (z : ℝ) :
    ∫⁻ w, volume (slice S z ∩ slice S w) ≤
      (Icc 0 n).indicator (fun _ => ENNReal.ofReal ((K + 2 * c) * n ^ 2)) z := by
  by_cases hz : z ∈ Icc 0 n
  · rw [indicator_of_mem hz]
    let I := Icc 0 n
    let J := Icc (z - c) (z + c)
    calc
      _ ≤ ∫⁻ w, I.indicator (fun _ => ENNReal.ofReal (K * n)) w +
          J.indicator (fun _ => ENNReal.ofReal (n ^ 2)) w := by
        refine lintegral_mono fun w => ?_
        have hsub : slice S z ∩ slice S w ⊆ Icc 0 n ×ˢ Icc 0 n :=
          fun _ hp => (slice_subset hSn hp.1).1
        by_cases hw : w ∈ J
        · rw [indicator_of_mem hw, ← square_volume hn.le]
          exact le_add_left (measure_mono hsub)
        apply le_add_right
        by_cases hwi : w ∈ I
        · rw [indicator_of_mem hwi]
          have hav : ¬ PointSetContainsPattern (slice S z ∩ slice S w) P := by
            rcases lt_or_ge w (z - c) with h | h
            · rw [inter_comm]
              exact separated_free hc hfree (by linarith)
            · exact separated_free hc hfree (le_of_not_ge fun h' => hw ⟨h, h'⟩)
          have ho (t : ℝ) : IsOpen (slice S t) :=
            (open_incidence hS).preimage (continuous_id.prodMk (continuous_const (y := t)))
          have harea := (volume_real_le_opx_of_avoids ((ho z).inter (ho w)) hsub hav).trans hlin
          exact (ENNReal.le_ofReal_iff_toReal_le
            (measure_ne_top_of_subset hsub (isCompact_Icc.prod isCompact_Icc).measure_ne_top)
            (by positivity)).mpr harea
        · have he : slice S w = ∅ := eq_empty_of_forall_notMem fun _ hp =>
            hwi (slice_subset hSn hp).2
          simp [he]
      _ = ENNReal.ofReal ((K + 2 * c) * n ^ 2) := by
        dsimp [I, J]
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Icc),
          lintegral_indicator_const measurableSet_Icc, lintegral_indicator_const measurableSet_Icc,
          Real.volume_Icc, Real.volume_Icc, sub_zero, show z + c - (z - c) = 2 * c by ring,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
  · have he : slice S z = ∅ := eq_empty_of_forall_notMem fun _ hp => hz (slice_subset hSn hp).2
    simp [he]

-- Integrate over pairs of heights and over planar points in the opposite order.
private lemma second_moment (hn : 0 < n) (hc : 0 < c) (hK : 0 < K) (hlin : opx n P ≤ K * n)
    (hS : IsOpen S) (hSn : S ⊆ Icc 0 (fun _ => n)) (hfree : ¬ ContainsPatternD S (layers P c)) :
    ∫⁻ p, volume {z | p ∈ slice S z} ^ 2 ≤ ENNReal.ofReal ((K + 2 * c) * n ^ 3) := by
  let W : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | q.1 ∈ slice S q.2.1 ∩ slice S q.2.2}
  have hm : MeasurableSet W := by
    have ho := (open_incidence hS).measurableSet
    exact (ho.preimage (measurable_fst.prodMk measurable_snd.fst)).inter
      (ho.preimage (measurable_fst.prodMk measurable_snd.snd))
  calc
    _ = volume W := by
      rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), Measure.prod_apply hm]
      refine lintegral_congr fun p => ?_
      let U := {z | p ∈ slice S z}
      change volume U ^ 2 = volume (U ×ˢ U)
      rw [Measure.volume_eq_prod, Measure.prod_prod, sq]
    _ ≤ ∫⁻ z, ∫⁻ w, volume (slice S z ∩ slice S w) := by
      rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), Measure.prod_apply_symm hm]
      exact lintegral_prod_le (μ := volume) (ν := volume)
        (fun q : ℝ × ℝ => volume (slice S q.1 ∩ slice S q.2))
    _ ≤ ∫⁻ z, (Icc 0 n).indicator (fun _ => ENNReal.ofReal ((K + 2 * c) * n ^ 2)) z :=
      lintegral_mono (slice_integral hn hc hK hlin hS hSn hfree)
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero,
        ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← pow_succ]

private lemma upper (hc : 0 < c) (hlin : (fun n : ℝ => opx n P) =O[atTop] (fun n : ℝ => n)) :
    (fun n : ℝ => opxD 3 n (layers P c)) =O[atTop] (fun n : ℝ => n ^ (5 / 2 : ℝ)) := by
  obtain ⟨K, hK, h⟩ := hlin.exists_pos
  refine IsBigO.of_bound (K + 2 * c + 1) ?_
  filter_upwards [h.bound, eventually_gt_atTop 0] with n hKn hn
  rw [Real.norm_of_nonneg (opx_nonneg ..), Real.norm_of_nonneg hn.le] at hKn
  rw [Real.norm_of_nonneg (opxD_nonneg ..), Real.norm_of_nonneg (by positivity)]
  refine (opxD_le_iff (by positivity)).mpr fun S hS hSn hfree => ?_
  let m (p : ℝ × ℝ) := volume {z | p ∈ slice S z}
  let A := Icc 0 n ×ˢ Icc 0 n
  have hm : volume S = ∫⁻ p, m p := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
    have hv : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
    rw [← hv.measure_preimage hS.measurableSet.nullMeasurableSet,
      Measure.volume_eq_prod ℝ (Fin 2 → ℝ),
      Measure.prod_apply_symm (hv.measurable hS.measurableSet),
      ← (volume_preserving_finTwoArrow ℝ).lintegral_comp_emb
        MeasurableEquiv.finTwoArrow.measurableEmbedding]
    refine lintegral_congr fun p => ?_
    have he (z : ℝ) : e.symm (z, p) = ![p 0, p 1, z] := by funext i; fin_cases i <;> rfl
    congr 1
    ext z
    exact iff_of_eq (congrArg (· ∈ S) (he z))
  have hb : volume S * ENNReal.ofReal (√n) ≤ ENNReal.ofReal ((K + 2 * c + 1) * n ^ 3) := by
    rw [hm, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ p, m p ^ 2 + A.indicator (fun _ => ENNReal.ofReal n) p := by
        refine lintegral_mono fun p => ?_
        by_cases hp : p ∈ A
        · rw [indicator_of_mem hp]
          rcases le_total (m p) (ENNReal.ofReal (√n)) with hle | hle
          · apply le_add_left
            exact (mul_le_mul_left hle _).trans (by
              rw [← sq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg n), Real.sq_sqrt hn.le])
          · rw [sq]
            exact le_add_right (mul_le_mul_right hle _)
        · have he : {z | p ∈ slice S z} = ∅ := eq_empty_of_forall_notMem fun _ hz =>
            hp (slice_subset hSn hz).1
          rw [show m p = 0 by unfold m; rw [he, measure_empty], zero_mul]
          exact zero_le
      _ ≤ ENNReal.ofReal ((K + 2 * c) * n ^ 3) + ENNReal.ofReal n * volume A := by
        have hA : MeasurableSet A := measurableSet_Icc.prod measurableSet_Icc
        rw [lintegral_add_right _ (measurable_const.indicator hA), lintegral_indicator_const hA]
        exact add_le_add_left (second_moment hn hc hK hKn hS hSn hfree) _
      _ = _ := by
        rw [show volume A = _ from square_volume hn.le, ← ENNReal.ofReal_mul hn.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
  have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hreal
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hn)
  rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hn,
    show (5 / 2 + 1 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [Real.sqrt_eq_rpow] at hreal
  exact hreal

-- Project onto the vertical axis and a horizontal coordinate separating two points.
private lemma projected_grid (hP : P.Nontrivial) (hc : 0 < c) :
    ∃ (σ : Equiv.Perm (Fin 3)) (X Y : Finset ℝ), X.card = 2 ∧ Y.card = 2 ∧
      (X : Set ℝ) ×ˢ (Y : Set ℝ) ⊆ (fun v => (v (σ 0), v (σ 1))) '' layers P c := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hP
  have hcoord : ∃ (σ : Equiv.Perm (Fin 3)) (f : ℝ × ℝ → ℝ), σ 1 = 2 ∧ f p ≠ f q ∧
      ∀ r : ℝ × ℝ, ∀ z : ℝ, ![r.1, r.2, z] (σ 0) = f r := by
    by_cases h : p.1 = q.1
    · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), Prod.snd, rfl,
        fun he => hpq (Prod.ext h he), fun _ _ => rfl⟩
    · exact ⟨Equiv.swap 1 2, Prod.fst, rfl, h, fun _ _ => rfl⟩
  obtain ⟨σ, f, hσ, hne, hf⟩ := hcoord
  refine ⟨σ, {f p, f q}, {c, 2 * c}, Finset.card_pair hne, Finset.card_pair (by linarith), ?_⟩
  rintro ⟨x, z⟩ ⟨hx, hz⟩
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hz
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ P, f r = x := by
    rcases hx with rfl | rfl
    · exact ⟨p, hp, rfl⟩
    · exact ⟨q, hq, rfl⟩
  refine ⟨![r.1, r.2, z], ⟨hr, ?_⟩, Prod.ext (hf r z) ?_⟩
  · rcases hz with rfl | rfl
    · exact ⟨1, le_rfl, by decide, by simp⟩
    · exact ⟨2, by decide, le_rfl, by simp⟩
  · rw [hσ]; rfl

-- A cylinder over a competitor for the projected grid avoids the stack.
private lemma grid_le (hn : 0 < n) (σ : Equiv.Perm (Fin 3)) {G : Set (ℝ × ℝ)}
    (hG : G ⊆ (fun v => (v (σ 0), v (σ 1))) '' layers P c) :
    opx n G * n ≤ opxD 3 n (layers P c) := by
  rw [← le_div_iff₀ hn]
  refine (opx_le_iff (div_nonneg (opxD_nonneg ..) hn.le)).mpr fun U hU hUn hfree => ?_
  let T := {v : Fin 3 → ℝ | (v (σ 0), v (σ 1)) ∈ U ∧ v (σ 2) ∈ Ioo 0 n}
  have hT : IsOpen T := (hU.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
  have hTn : T ⊆ Icc 0 (fun _ => n) := by
    intro v hv
    have h : ∀ i, v i ∈ Icc 0 n := by
      intro i
      obtain ⟨j, rfl⟩ := σ.surjective i
      fin_cases j
      · exact (hUn hv.1).1
      · exact (hUn hv.1).2
      · exact Ioo_subset_Icc_self hv.2
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  have hav : ¬ ContainsPatternD T (layers P c) := by
    rintro ⟨f, hf, hmem⟩
    apply hfree
    refine ⟨f (σ 0), f (σ 1), ?_, ?_, ?_⟩
    · intro p hp q hq hlt
      obtain ⟨v, hv, rfl⟩ := hG hp
      obtain ⟨w, hw, rfl⟩ := hG hq
      exact hf _ _ hv _ hw hlt
    · intro p hp q hq hlt
      obtain ⟨v, hv, rfl⟩ := hG hp
      obtain ⟨w, hw, rfl⟩ := hG hq
      exact hf _ _ hv _ hw hlt
    · intro p hp
      obtain ⟨v, hv, rfl⟩ := hG hp
      exact (hmem v hv).1
  have hv : MeasurePreserving (fun v : Fin 3 → ℝ => ((v (σ 0), v (σ 1)), v (σ 2)))
      volume volume := by
    have hp := volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume)
    have hs := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp hp
    exact ((volume_preserving_finTwoArrow ℝ).prod (MeasurePreserving.id volume)).comp
      (Measure.measurePreserving_swap.comp hs)
  have hvol : volume.real T = volume.real U * n := by
    calc
      _ = volume.real (U ×ˢ Ioo 0 n) :=
        hv.measureReal_preimage (hU.measurableSet.prod measurableSet_Ioo).nullMeasurableSet
      _ = _ := by
        rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioo_of_le hn.le,
          sub_zero]
  rw [le_div_iff₀ hn, ← hvol]
  exact volumeReal_le_opxD hT hTn hav

private lemma lower (hP : P.Nontrivial) (hc : 0 < c) :
    (fun n : ℝ => n ^ (5 / 2 : ℝ)) =O[atTop] (fun n : ℝ => opxD 3 n (layers P c)) := by
  obtain ⟨σ, X, Y, hX, hY, hG⟩ := projected_grid hP hc
  let G := (X : Set ℝ) ×ˢ (Y : Set ℝ)
  have hfloor : (fun n : ℝ => n ^ (3 / 2 : ℝ)) =O[atTop]
      (fun n => (⌊n⌋₊ : ℝ) ^ (3 / 2 : ℝ)) :=
    (isEquivalent_nat_floor (R := ℝ)).symm.isBigO.rpow (by norm_num)
      (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  have hgrid : (fun n : ℝ => n ^ (3 / 2 : ℝ)) =O[atTop] (fun n : ℝ => opx ⌊n⌋₊ G) :=
    hfloor.trans ((opx_grid_two_columns_isTheta hX hY.ge).isBigO_symm.comp_tendsto
      tendsto_nat_floor_atTop)
  calc
    _ =ᶠ[atTop] (fun n : ℝ => n ^ (3 / 2 : ℝ) * n) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [← Real.rpow_add_one hn.ne', show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num]
    _ =O[atTop] (fun n : ℝ => opx ⌊n⌋₊ G * n) := hgrid.mul (isBigO_refl _ _)
    _ =O[atTop] (fun n : ℝ => opxD 3 n (layers P c)) := by
      apply IsBigO.of_norm_eventuallyLE
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Real.norm_of_nonneg (mul_nonneg (opx_nonneg ..) hn.le)]
      exact (mul_le_mul_of_nonneg_right (opx_mono_left G (Nat.floor_le hn.le)) hn.le).trans
        (grid_le hn σ hG)

end opxD_stack_two_isTheta

/-- **Two-layer stacks of patterns with linear continuous Turán number.** Let
$P \subseteq \mathbb{R}^2$ have at least two points, and suppose that
$\mathrm{opx}(n, P) = O(n)$ as the real number $n$ tends to infinity. Let $c > 0$ and
$Q_{P,2,c} = \{(x, y, z) : (x, y) \in P,\ z \in \{c, 2c\}\} \subseteq \mathbb{R}^3$. Then
$\mathrm{opx}(n, Q_{P,2,c}, 3) = \Theta(n^{5/2})$ as the real number $n$ tends to infinity.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 5.17
(`integers-2024-A1-cor-5-17`), first sentence. -/
public theorem opxD_stack_two_isTheta {P : Set (ℝ × ℝ)} (hP : P.Nontrivial)
    (hlin : (fun n : ℝ => opx n P) =O[Filter.atTop] (fun n : ℝ => n)) {c : ℝ} (hc : 0 < c) :
    (fun n : ℝ => opxD 3 n {v | (v 0, v 1) ∈ P ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ v 2 = i * c})
      =Θ[Filter.atTop] (fun n : ℝ => n ^ (5 / 2 : ℝ)) :=
  ⟨opxD_stack_two_isTheta.upper hc hlin, opxD_stack_two_isTheta.lower hP hc⟩

end MetaMathlibExt
