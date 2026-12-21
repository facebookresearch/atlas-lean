/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.MeasureTheory.Measure.Real

/-!
# Extending a pattern by a horizontal segment

Adjoining a closed horizontal segment of length `c ≥ 0` at a rightmost point of a planar
pattern increases its continuous Turán number in a square of side length `n > 0` by at most
`c * n`. The proof retains points with more than `c` measure to their right in their horizontal
section. Compact inner regularity proves openness and bounds the discarded area; the section
bound for horizontal segments extends a copy of the pattern from the retained set.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 2.9
  (`integers-2024-A1-lem-2-9`); primary text: arXiv:2105.04864.
-/

namespace MetaMathlibExt

open Set MeasureTheory Topology

private def rightRoom (S : Set (ℝ × ℝ)) (c : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ S ∧ ENNReal.ofReal c < volume {x : ℝ | (x, p.2) ∈ S ∧ p.1 < x}}

private theorem isOpen_rightRoom {S : Set (ℝ × ℝ)} {c n : ℝ}
    (hS : IsOpen S) (hSn : S ⊆ Icc 0 n ×ˢ Icc 0 n) : IsOpen (rightRoom S c) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let U : Set ℝ := {x | (x, p.2) ∈ S ∧ p.1 < x}
  have hU : IsOpen U :=
    (hS.preimage (continuous_id.prodMk continuous_const)).inter isOpen_Ioi
  have hUn : U ⊆ Icc 0 n := fun x hx => (hSn hx.1).1
  obtain ⟨K, hKU, hK, hvol⟩ := hU.measurableSet.exists_lt_isCompact_of_ne_top
    (measure_ne_top_of_subset hUn isCompact_Icc.measure_ne_top) hp.2
  have hG : IsOpen {z : (ℝ × ℝ) × ℝ | (z.2, z.1.2) ∈ S ∧ z.1.1 < z.2} :=
    (hS.preimage (continuous_snd.prodMk continuous_fst.snd)).inter
      (isOpen_lt continuous_fst.fst continuous_snd)
  have hnear : ∀ᶠ q in nhds p, ∀ x ∈ K, (x, q.2) ∈ S ∧ q.1 < x :=
    hK.eventually_forall_of_forall_eventually fun x hx => hG.mem_nhds (hKU hx)
  filter_upwards [hS.mem_nhds hp.1, hnear] with q hq hKq
  exact ⟨hq, hvol.trans_le (measure_mono hKq)⟩

/-- If `(x₀, y₀) ∈ P`, every point of `P ∪ Icc x₀ (x₀ + c) ×ˢ {y₀}` with `p.1 ≤ x₀` is in `P`. -/
private theorem mem_of_mem_union_segment_of_le {P : Set (ℝ × ℝ)} {x₀ y₀ c : ℝ} {p : ℝ × ℝ}
    (hmem : (x₀, y₀) ∈ P) (hp : p ∈ P ∪ Icc x₀ (x₀ + c) ×ˢ {y₀}) (hpx : p.1 ≤ x₀) : p ∈ P :=
  hp.elim id fun hs => by
    have he : p = (x₀, y₀) := Prod.ext (le_antisymm hpx hs.1.1) hs.2
    exact he.symm ▸ hmem

private theorem rightRoom_avoids {S P : Set (ℝ × ℝ)} {x₀ y₀ c n : ℝ}
    (hmem : (x₀, y₀) ∈ P) (hright : ∀ p ∈ P, p.1 ≤ x₀) (hc : 0 ≤ c) (hn : 0 < n)
    (hS : IsOpen S) (hSn : S ⊆ Icc 0 n ×ˢ Icc 0 n)
    (hfree : ¬ PointSetContainsPattern S (P ∪ Icc x₀ (x₀ + c) ×ˢ {y₀})) :
    ¬ PointSetContainsPattern (rightRoom S c) P := by
  classical
  rintro ⟨f, g, hf, hg, hfg⟩
  let U : Set ℝ := {x | (x, g y₀) ∈ S ∧ f x₀ < x}
  have hU : IsOpen U :=
    (hS.preimage (continuous_id.prodMk continuous_const)).inter isOpen_Ioi
  have hUn : U ⊆ Icc 0 n := fun x hx => (hSn hx.1).1
  have hvol : ENNReal.ofReal c < volume U := (hfg (x₀, y₀) hmem).2
  let T := U ×ˢ Ioo 0 n
  have hT : IsOpen T := hU.prod isOpen_Ioo
  have hTn : T ⊆ Icc 0 n ×ˢ Icc 0 n := prod_mono hUn Ioo_subset_Icc_self
  have hcopy : PointSetContainsPattern T (Icc 0 c ×ˢ ({0} : Set ℝ)) := by
    by_contra hnot
    have h := volume_section_le_of_segment_free (a := 0) (b := 0) hc hT hTn
      (by simpa only [zero_add] using hnot)
      (n / 2) ⟨by positivity, by linarith⟩
    have he : {x : ℝ | (x, n / 2) ∈ T} = U := by
      ext x
      simp [T, show 0 < n / 2 by positivity, show n / 2 < n by linarith]
    rw [he] at h
    exact hvol.not_ge h
  obtain ⟨u, v, hu, -, huv⟩ := hcopy
  have huU (t : ℝ) (ht : t ∈ Icc 0 c) : u t ∈ U :=
    (huv (t, 0) ⟨ht, rfl⟩).1
  have hu₀ : f x₀ < u 0 := (huU 0 ⟨le_rfl, hc⟩).2
  have hshift (x : ℝ) (hx : x ∈ Icc x₀ (x₀ + c)) : x - x₀ ∈ Icc 0 c :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let F : ℝ → ℝ := fun x => if x ≤ x₀ then f x else u (x - x₀)
  have hF (x : ℝ) (hx : x ≤ x₀) : F x = f x := ite_eq_left hx
  have hF' (x : ℝ) (hx : x₀ < x) : F x = u (x - x₀) := ite_eq_right hx.not_ge
  apply hfree
  refine ⟨F, g, ?_, ?_, ?_⟩
  · intro p hp q hq hqp
    by_cases hpx : p.1 ≤ x₀
    · have hpP : p ∈ P := mem_of_mem_union_segment_of_le hmem hp hpx
      have hqx : q.1 ≤ x₀ := hqp.le.trans hpx
      have hqP : q ∈ P := mem_of_mem_union_segment_of_le hmem hq hqx
      rw [hF _ hpx, hF _ hqx]
      exact hf p hpP q hqP hqp
    · have hpx' : x₀ < p.1 := lt_of_not_ge hpx
      have hpseg := hp.resolve_left fun hpP => hpx (hright p hpP)
      by_cases hqx : q.1 ≤ x₀
      · have hqP : q ∈ P := mem_of_mem_union_segment_of_le hmem hq hqx
        have hqf : x₀ - q.1 ≤ f x₀ - f q.1 := by
          rcases hqx.eq_or_lt with he | hlt
          · simp [he]
          · exact hf (x₀, y₀) hmem q hqP hlt
        have hup := hu (p.1 - x₀, 0) ⟨hshift p.1 hpseg.1, rfl⟩ (0, 0)
          ⟨⟨le_rfl, hc⟩, rfl⟩ (by dsimp; linarith)
        rw [hF' _ hpx', hF _ hqx]
        dsimp only at hup
        linarith
      · have hqx' : x₀ < q.1 := lt_of_not_ge hqx
        have hqseg := hq.resolve_left fun hqP => hqx (hright q hqP)
        have hup := hu (p.1 - x₀, 0) ⟨hshift p.1 hpseg.1, rfl⟩
          (q.1 - x₀, 0) ⟨hshift q.1 hqseg.1, rfl⟩ (by dsimp; linarith)
        rw [hF' _ hpx', hF' _ hqx']
        dsimp only at hup
        linarith
  · intro p hp q hq hqp
    have hp' : (if p ∈ P then p else (x₀, y₀)) ∈ P := by
      split_ifs with h
      · exact h
      · exact hmem
    have hq' : (if q ∈ P then q else (x₀, y₀)) ∈ P := by
      split_ifs with h
      · exact h
      · exact hmem
    have hpy : (if p ∈ P then p else (x₀, y₀)).2 = p.2 := by
      split_ifs with h
      · rfl
      · exact (hp.resolve_left h).2.symm
    have hqy : (if q ∈ P then q else (x₀, y₀)).2 = q.2 := by
      split_ifs with h
      · rfl
      · exact (hq.resolve_left h).2.symm
    simpa only [hpy, hqy] using hg _ hp' _ hq' (by simpa only [hpy, hqy] using hqp)
  · intro p hp
    by_cases hpx : p.1 ≤ x₀
    · rw [hF _ hpx]
      exact (hfg p (mem_of_mem_union_segment_of_le hmem hp hpx)).1
    · have hpseg := hp.resolve_left fun hpP => hpx (hright p hpP)
      rw [hF' _ (lt_of_not_ge hpx), mem_singleton_iff.1 hpseg.2]
      exact (huU _ (hshift _ hpseg.1)).1

private theorem volume_rightRoom_loss_le {S : Set (ℝ × ℝ)} {c n : ℝ}
    (hS : IsOpen S) (hSn : S ⊆ Icc 0 n ×ˢ Icc 0 n) (hc : 0 ≤ c) (hn : 0 ≤ n) :
    volume.real (S \ rightRoom S c) ≤ c * n := by
  have hD : MeasurableSet (S \ rightRoom S c) :=
    hS.measurableSet.diff (isOpen_rightRoom hS hSn).measurableSet
  have hsec (y : ℝ) : volume ((fun x : ℝ => (x, y)) ⁻¹' (S \ rightRoom S c)) ≤
      (Icc 0 n).indicator (fun _ => ENNReal.ofReal c) y := by
    by_cases hy : y ∈ Icc 0 n
    · rw [indicator_of_mem hy]
      let E := (fun x : ℝ => (x, y)) ⁻¹' (S \ rightRoom S c)
      have hE : MeasurableSet E := hD.preimage (measurable_id.prodMk measurable_const)
      have hEn : E ⊆ Icc 0 n := fun x hx => (hSn hx.1).1
      change volume E ≤ ENNReal.ofReal c
      by_contra! hbad
      obtain ⟨K, hKE, hK, hvol⟩ := hE.exists_lt_isCompact_of_ne_top
        (measure_ne_top_of_subset hEn isCompact_Icc.measure_ne_top) hbad
      have hKne : K.Nonempty := by
        rw [nonempty_iff_ne_empty]
        rintro rfl
        simp at hvol
      obtain ⟨m, hmK, hmin⟩ := hK.exists_isMinOn hKne continuous_id.continuousOn
      have hmE := hKE hmK
      have htail : volume {x : ℝ | (x, y) ∈ S ∧ m < x} ≤ ENNReal.ofReal c := by
        by_contra! htail
        exact hmE.2 ⟨hmE.1, htail⟩
      have hKsub : K ⊆ {x : ℝ | (x, y) ∈ S ∧ m < x} ∪ {m} := by
        intro x hx
        rcases (hmin hx).eq_or_lt with he | hlt
        · exact Or.inr he.symm
        · exact Or.inl ⟨(hKE hx).1, hlt⟩
      have hbound : volume K ≤ ENNReal.ofReal c := calc
        volume K ≤ volume {x : ℝ | (x, y) ∈ S ∧ m < x} + volume ({m} : Set ℝ) :=
          (measure_mono hKsub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal c := by simpa only [measure_singleton, add_zero] using htail
      exact hvol.not_ge hbound
    · rw [indicator_of_notMem hy]
      have he : (fun x : ℝ => (x, y)) ⁻¹' (S \ rightRoom S c) = ∅ :=
        eq_empty_of_forall_notMem fun x hx => hy (hSn hx.1).2
      simp only [he, measure_empty, le_refl]
  have hvol : volume (S \ rightRoom S c) ≤ ENNReal.ofReal c * ENNReal.ofReal n := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hD]
    calc
      _ ≤ ∫⁻ y, (Icc 0 n).indicator (fun _ => ENNReal.ofReal c) y := lintegral_mono hsec
      _ = _ := by rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul hc] at hvol
  simpa only [measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hc hn)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol

/-- **Extending a pattern by a horizontal segment at its right edge.** Let
$P \subseteq \mathbb{R}^2$ and $(x_0, y_0) \in P$ with $x \le x_0$ for every $(x, y) \in P$, and let
$c \ge 0$ and $n > 0$ be real numbers. Then
$$\operatorname{opx}(n, P \cup ([x_0, x_0 + c] \times \{y_0\})) \le \operatorname{opx}(n, P) + cn.$$

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 2.9
(`integers-2024-A1-lem-2-9`). -/
public theorem opx_union_segment_le {P : Set (ℝ × ℝ)} {x₀ y₀ c n : ℝ}
    (hmem : (x₀, y₀) ∈ P)
    (hright : ∀ p ∈ P, p.1 ≤ x₀)
    (hc : 0 ≤ c) (hn : 0 < n) :
    opx n (P ∪ Set.Icc x₀ (x₀ + c) ×ˢ {y₀}) ≤ opx n P + c * n := by
  apply (opx_le_iff (add_nonneg (opx_nonneg n P) (mul_nonneg hc hn.le))).2
  intro S hS hSn hfree
  have hR : IsOpen (rightRoom S c) := isOpen_rightRoom hS hSn
  have hRS : rightRoom S c ⊆ S := fun p hp => hp.1
  have hRn : rightRoom S c ⊆ Icc 0 n ×ˢ Icc 0 n := hRS.trans hSn
  have hinner : volume.real (rightRoom S c) ≤ opx n P :=
    (opx_le_iff (opx_nonneg n P)).1 le_rfl hR hRn
      (rightRoom_avoids hmem hright hc hn hS hSn hfree)
  have hloss := volume_rightRoom_loss_le hS hSn hc hn.le
  have hfinite : volume S ≠ ⊤ :=
    measure_ne_top_of_subset hSn (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hsplit : volume.real (rightRoom S c) + volume.real (S \ rightRoom S c) =
      volume.real S := by
    simpa only [inter_eq_right.mpr hRS] using measureReal_inter_add_sdiff hR.measurableSet hfinite
  exact hsplit.ge.trans (add_le_add hinner hloss)

end MetaMathlibExt
