/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.MiddlePrice
public import MathlibExt.Combinatorics.Erdos625.RelevantPairs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real Filter Topology

private abbrev Fam (n : ℕ) := Finset (Finset (Fin n))
private abbrev core {n : ℕ} (P Q : Fam n) (z : P × Q) :=
  if 2 ≤ (z.1.val ∩ z.2.val).card then (z.1.val ∩ z.2.val).card else 0

/-- **Vertex volume of a residual histogram.** The sum of the intersection sizes recorded in
the histogram of two block families is the sum of $|A\cap B|$ over pairs of blocks whose
intersection has size at least two. Multiplicities are counted on both sides.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The bounds here retain the volume occupied by nonsingleton cells. -/
public theorem histogram_volume_eq {n : ℕ} (P Q : Finset (Finset (Fin n))) :
    ((blockOverlapHistogram P Q).map (fun k => k.2.2)).sum =
      ∑ A ∈ P, ∑ B ∈ Q, if 2 ≤ (A ∩ B).card then (A ∩ B).card else 0 := by
  let T := univ.filter (fun z : P × Q => 0 < core P Q z)
  change ((T.val.map (fun z : P × Q => (z.1.val.card, z.2.val.card, core P Q z))).map _).sum = _
  rw [Multiset.map_map]
  change (∑ z ∈ T, core P Q z) = _
  have he : (∑ z ∈ T, core P Q z) = ∑ z, core P Q z :=
    sum_subset (subset_univ _) (fun z _ hz => by simpa only [T, mem_filter, mem_univ, true_and,
      not_lt, Nat.le_zero] using hz)
  rw [he, Fintype.sum_prod_type]
  let f (A B : Finset (Fin n)) := if 2 ≤ (A ∩ B).card then (A ∩ B).card else 0
  change (∑ A : P, ∑ B : Q, f A.val B.val) = ∑ A ∈ P, ∑ B ∈ Q, f A B
  rw [← sum_coe_sort P (fun A => ∑ B ∈ Q, f A B)]
  exact sum_congr rfl fun A _ => sum_coe_sort Q (f A.val)

private theorem histogram_members {n b w t : ℕ} (H T : Fam n) (r : Multiset ℕ)
    (hH : ∀ S ∈ H, S.card ∈ r ∧ S.card ≤ t) (hT : ∀ B ∈ T, B.card ∈ r ∧ B.card ≤ t)
    (hne : ∀ S ∈ H, S ∉ T) (hclose : ∀ S ∈ H, ∀ B ∈ T, 2 * w + 2 < (S ∩ B).card →
      (S \ B).card ≤ 1 ∧ (B \ S).card ≤ 1 ∧ b - 1 ≤ (S ∩ B).card) :
    (blockOverlapHistogram H T).toFinset ⊆ scrambledTypes r b w t := by
  intro k hk
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hk)
  let S := z.1.val
  let B := z.2.val
  let x := (S ∩ B).card
  have hx0 := (mem_filter.mp hz).2
  change 0 < (if 2 ≤ x then x else 0) at hx0
  have hx : 2 ≤ x := by split_ifs at hx0 <;> omega
  change (S.card, B.card, if 2 ≤ x then x else 0) ∈ _
  rw [ite_eq_left hx]
  have hS := hH S z.1.property
  have hB := hT B z.2.property
  have hxt : x < t := by
    by_contra! ht
    have he : S ∩ B = S := eq_of_subset_of_card_le inter_subset_left (hS.2.trans ht)
    have he' : S ∩ B = B := eq_of_subset_of_card_le inter_subset_right (hB.2.trans ht)
    exact hne S z.1.property (he.symm.trans he' ▸ z.2.property)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨Multiset.mem_toFinset.mpr hS.1,
    mem_product.mpr ⟨Multiset.mem_toFinset.mpr hB.1, mem_Ico.mpr ⟨hx, hxt⟩⟩⟩, ?_⟩
  change x ≤ 2 * w + 2 ∨ b - 1 ≤ x ∧ S.card ≤ x+1 ∧ B.card ≤ x+1
  by_cases h : x ≤ 2 * w + 2
  · exact Or.inl h
  · obtain ⟨hs, hb, hmin⟩ := hclose S z.1.property B z.2.property (lt_of_not_ge h)
    have h₁ := card_inter_add_card_sdiff S B
    have h₂ := card_inter_add_card_sdiff B S
    rw [inter_comm B S] at h₂
    change (S ∩ B).card < _ at hxt
    dsimp only [x]; exact Or.inr ⟨hmin, by omega, by omega⟩

private noncomputable abbrev price (n : ℕ) := 999 / 1000 * (n : ℝ)
private abbrev vol (h : Multiset (ℕ × ℕ × ℕ)) := (h.map (fun k => k.2.2)).sum
private noncomputable abbrev αN (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev width (n : ℕ) := retainedWidth n
private noncomputable abbrev lo (n : ℕ) := αN n - width n
private noncomputable abbrev cap (n : ℕ) := ⌊(log n)^3⌋₊

private theorem slack : ∀ᶠ n : ℕ in atTop, αN n - lo n = width n ∧
    2 * (2 * (αN n - lo n) + 2) < lo n ∧ phaseCap n - 1 ≤ αN n ∧
    ∀ v D k : ℕ, (v : ℝ) * (log n)^3 ≤ n → k * lo n ≤ n →
      D ≤ 2 * (2 * width n + 1) * k + 2 * cap n * αN n →
      price n ≤ ((n - v + 1 - D : ℕ) : ℝ) := by
  obtain ⟨_, _, hA⟩ := alpha_scale_control
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound
      (by norm_num : (0 : ℝ) < 1/160000))
  filter_upwards [retainedWidth_sublinear (by norm_num : (0 : ℝ) < 100000), hA, hsmall,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 100]
    with n hw hα hsmall hX
  change 100 ≤ log n at hX
  have hnat : 100000 * (width n + 1) ≤ αN n := by exact_mod_cast hw
  have hW : αN n - lo n = width n := by dsimp only [lo]; omega
  have hg : 2 * (2 * (αN n - lo n) + 2) < lo n := by dsimp only [lo]; omega
  have ht : phaseCap n - 1 ≤ αN n := by dsimp only [phaseCap, αN]; split_ifs <;> omega
  refine ⟨hW, hg, ht, ?_⟩
  intro v D k hv hk hD
  have h₁ : 10000 * (2 * (2 * width n + 1) * k) ≤ n := by
    have hh : 10000 * (2 * (2 * width n + 1)) ≤ lo n := by dsimp only [lo]; omega
    simpa only [mul_assoc, mul_comm, mul_left_comm] using (Nat.mul_le_mul_right k hh).trans
      ((Nat.mul_comm ..).trans_le hk)
  have hx : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
  have hl : (2 : ℝ) / log 2 ≤ 4 := (div_le_iff₀ (log_pos (by norm_num))).mpr
    (by linarith [log_two_gt_d9])
  have h8 : (αN n : ℝ) ≤ 8 * log n := by
    nlinarith only [hα.2.2.2.2, mul_le_mul_of_nonneg_right hl hx]
  rw [show (log n) ^ (4 : ℝ) = (log n)^4 from rpow_natCast ..] at hsmall
  simp only [rpow_one, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx 4),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hsmall
  have hcap := Nat.floor_le (pow_nonneg hx 3)
  have h₂ : (10000 : ℝ) * (2 * cap n * αN n) ≤ n := by
    nlinarith only [mul_le_mul hcap h8 (Nat.cast_nonneg (α := ℝ) (αN n)) (pow_nonneg hx 3), hsmall]
  have hbig : (10000 : ℝ) ≤ (log n)^3 := (by norm_num : (10000 : ℝ) ≤ 100^3).trans
    (pow_le_pow_left₀ (by norm_num) hX 3)
  have h₃ := (mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg (α := ℝ) v)).trans hv
  have hh : n ≤ n - v + 1 - D + v + D := by omega
  dsimp only [price]
  exact_mod_cast (show 999 / 1000 * (n : ℝ) ≤ ((n - v + 1 - D : ℕ) : ℝ) by
    have j₁ := (Nat.cast_le (α := ℝ)).mpr h₁
    have j₂ := (Nat.cast_le (α := ℝ)).mpr hD
    have j₃ := (Nat.cast_le (α := ℝ)).mpr hh
    push_cast only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at j₁ j₂ j₃
    linarith only [j₁, j₂, j₃, h₂, h₃, Nat.cast_nonneg (α := ℝ) n])

open scoped Classical in
/-- **Allowed residual histograms with scrambled price.** Consider histograms realized by some
pair of block families on $n$ vertices. Keep those supported on the admissible scrambled types
for $r$, with $b=\lfloor\alpha_0(n)\rfloor-w$, $w=\lceil8\sqrt{\log n}\rceil$, and $t$ one
below the phase cutoff, for which $999n/1000\le\max(\sum r+1-D_h,0)$. Here $D_h$ is the number
of vertices recorded by the histogram, counted with multiplicity.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public noncomputable def scrambledHistograms (n : ℕ) (r : Multiset ℕ) :=
  let w := retainedWidth n
  let K := scrambledTypes r (⌊alphaReal n⌋₊ - w) w (phaseCap n - 1)
  let all := (univ : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n)))).image
    (fun z => blockOverlapHistogram z.1 z.2)
  all.filter (fun h => h.toFinset ⊆ K ∧ (999/1000 : ℝ) * n ≤
    ((r.sum + 1 - (h.map (fun z => z.2.2)).sum : ℕ) : ℝ))

/-- **Admissibility of the residual histogram of a scrambled good pair.** For large $n$ take
two jointly good homogeneous partitions $P,Q$ with all sizes between the retained lower cutoff
and the phase-dependent maximum. Take subfamilies $H\subseteq P$ of noncommon rows and
$T\subseteq Q$, with all their sizes occurring in $r$. If $v+\sum r=n$ and
$v(\log n)^3\le n$, their histogram belongs to the allowed set with price $999n/1000$. In
particular its without-replacement denominator has the price bound used in the Poisson sum.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The bounds here retain the volume occupied by nonsingleton cells. -/
public theorem scrambled_good_admissible : ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
    let b := a - retainedWidth n
    let t := phaseCap n - 1
    ∀ (P Q H T : Finset (Finset (Fin n))) (G : SimpleGraph (Fin n)) (r : Multiset ℕ) (v : ℕ),
      (P : Set (Finset (Fin n))).PairwiseDisjoint id → P.biUnion id = univ →
      (Q : Set (Finset (Fin n))).PairwiseDisjoint id → Q.biUnion id = univ →
      (∀ S ∈ P, b ≤ S.card ∧ S.card ≤ t ∧ (G.IsIndepSet S ∨ G.IsClique S)) →
      (∀ S ∈ Q, b ≤ S.card ∧ S.card ≤ t ∧ (G.IsIndepSet S ∨ G.IsClique S)) →
      passesBlockTests P b a G → passesBlockTests Q b a G → H ⊆ P → T ⊆ Q →
      (∀ S ∈ H, S ∉ Q) → (∀ S ∈ H, S.card ∈ r) → (∀ S ∈ T, S.card ∈ r) →
      v + r.sum = n → (v : ℝ) * (log n) ^ 3 ≤ n →
      blockOverlapHistogram H T ∈ scrambledHistograms n r := by
  filter_upwards [slack] with n hs
  intro a b t P Q H T G r v hPd hPc hQd hQc hP hQ gp gq hH hT hnot hsizeH hsizeT hsum hv
  have hP' S (h : S ∈ P) := And.intro (hP S h).1
    (And.intro ((hP S h).2.1.trans hs.2.2.1) (hP S h).2.2)
  have hQ' S (h : S ∈ Q) := And.intro (hQ S h).1
    (And.intro ((hQ S h).2.1.trans hs.2.2.1) (hQ S h).2.2)
  have hlarge := (good_large_overlap_cells P Q H G hs.2.1 hPd hPc hQd hQc hP' hQ' gp gq hH hnot).1
  have hvol := good_residual_volume P Q H T G hs.2.1 hPd hPc hQd hQc hP' hQ' gp gq hH hnot hT
  rw [hs.1, ← histogram_volume_eq] at hvol
  have hbound : H.card * b ≤ n := calc
    _ = ∑ _ ∈ H, b := by simp
    _ ≤ ∑ S ∈ H, S.card := sum_le_sum fun S hh => (hP S (hH hh)).1
    _ ≤ ∑ S ∈ P, S.card := sum_le_sum_of_subset hH
    _ = (P.biUnion id).card := (card_biUnion hPd).symm
    _ = n := by rw [hPc, card_univ, Fintype.card_fin]
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(H,T), mem_univ _, rfl⟩, ?_, ?_⟩
  · apply histogram_members H T r (fun S hh => ⟨hsizeH S hh, (hP S (hH hh)).2.1⟩)
      (fun B hh => ⟨hsizeT B hh, (hQ B (hT hh)).2.1⟩) (fun S hh hB => hnot S hh (hT hB))
    intro S hS B hB hx
    apply hlarge (S,B) (mem_filter.mpr ⟨mem_product.mpr ⟨hS,hT hB⟩, ?_⟩)
    simpa only [hs.1] using hx
  · have he := hs.2.2.2 v _ H.card hv hbound hvol
    rw [show n - v = r.sum by omega] at he; exact he

/-- **Summed residual weight for the scrambled class.** With the phase-dependent maximum $t$,
for every sufficiently large $n$ the following holds uniformly over residual vertex sets $s$
and profiles $r$ summing to $|s|$, with at most $n$ classes of sizes at most $t$. The average
of $2^g$ over the allowed scrambled histograms, normalized by the square of the total number of
unordered residual partitions, is at most $\exp(1024(\log n)^2+1)$.
If there are no realizations of $r$, this normalized residual weight is zero, not a
conditional average over a nonempty event.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The bounds here retain the volume occupied by nonsingleton cells. -/
public theorem scrambled_residual_weight : ∀ᶠ n : ℕ in atTop,
    ∀ (s : Finset (Fin n)) (r : Multiset ℕ), r.sum = s.card → r.card ≤ n →
    (∀ u ∈ r, u ≤ phaseCap n - 1) →
    residualPairWeight s r (fun A B => blockOverlapHistogram A B ∈ scrambledHistograms n r) ≤
      exp (1024 * (log n)^2 + 1) := by
  filter_upwards [scrambled_activity_sum, eventually_ge_atTop 1] with n ha hn
  intro s r hm hcard hs
  have hp : 0 < price n := by dsimp [price]; positivity
  let K := scrambledTypes r (lo n) (width n) (phaseCap n - 1)
  apply (residual_histogram_price_bound s r hm (price n) hp K (scrambledHistograms n r)
    (fun h hh => (mem_filter.mp hh).2.1)
    (fun h hh => by rw [← hm]; exact (mem_filter.mp hh).2.2)).trans
  have hsum : r.sum ≤ n := hm.trans_le (by simpa using s.card_le_univ)
  exact exp_le_exp.mpr (ha r (price n) hsum hcard hs le_rfl)

private theorem typed_volume {n : ℕ} (H T Q : Fam n) (d a : ℕ) (hT : T ⊆ Q)
    (ha : ∀ A ∈ H, A.card ≤ a) :
    vol (blockOverlapHistogram H T) ≤ d * (blockOverlapHistogram H T).card +
      ((H ×ˢ Q).filter (fun z => d < (z.1 ∩ z.2).card)).card * a := by
  let C := core H T
  let U := univ.filter (fun z : H × T => 0 < C z)
  let E := U.filter (fun z => d < C z)
  let Y := (H ×ˢ Q).filter (fun z => d < (z.1 ∩ z.2).card)
  have hcard : (blockOverlapHistogram H T).card = U.card := Multiset.card_map ..
  have hvol : vol (blockOverlapHistogram H T) = ∑ z ∈ U, C z := by
    change (((U.val.map (fun z : H × T => (z.1.val.card, z.2.val.card, C z))).map _).sum) = _
    rw [Multiset.map_map]; rfl
  have cell (z : H × T) : C z ≤ (z.1.val ∩ z.2.val).card := by
    dsimp [C, core]; split_ifs <;> omega
  let lift (z : H × T) := (z.1.val, z.2.val)
  have hi : Set.InjOn lift (E : Set (H × T)) := fun z _ y _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hE : E.card ≤ Y.card := card_le_card_of_injOn lift (fun z hz =>
    mem_filter.mpr ⟨mem_product.mpr ⟨z.1.2, hT z.2.2⟩, ((mem_filter.mp hz).2).trans_le (cell z)⟩) hi
  rw [hvol, hcard]
  have term (z : H × T) (hz : z ∈ U) : C z ≤ d + (if d < C z then a else 0) := by
    split_ifs with h
    · exact (cell z).trans ((card_le_card inter_subset_left).trans
        ((ha _ z.1.2).trans (Nat.le_add_left ..)))
    · omega
  apply (sum_le_sum term).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  exact add_le_add (Nat.mul_comm ..).le (Nat.mul_le_mul_right a hE)

/-- **Admissibility of middle histograms for good pairs.** For all large $n$, let $P,Q$ be
jointly good homogeneous partitions with all sizes between the retained lower cutoff and the
phase-dependent maximum. Take noncommon rows $H\subseteq P$ and any columns $T\subseteq Q$.
If all sizes in $H,T$ occur in a residual profile $r$, the resulting histogram belongs to its
middle set. No lower or upper bound on the common volume is needed for this statement.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The bounds here retain the volume occupied by nonsingleton cells. -/
public theorem middle_good_admissible : ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
    let b := a - retainedWidth n
    let t := phaseCap n - 1
    ∀ (P Q H T : Finset (Finset (Fin n))) (G : SimpleGraph (Fin n)) (r : Multiset ℕ),
      (P : Set (Finset (Fin n))).PairwiseDisjoint id → P.biUnion id = univ →
      (Q : Set (Finset (Fin n))).PairwiseDisjoint id → Q.biUnion id = univ →
      (∀ S ∈ P, b ≤ S.card ∧ S.card ≤ t ∧ (G.IsIndepSet S ∨ G.IsClique S)) →
      (∀ S ∈ Q, b ≤ S.card ∧ S.card ≤ t ∧ (G.IsIndepSet S ∨ G.IsClique S)) →
      passesBlockTests P b a G → passesBlockTests Q b a G → H ⊆ P → T ⊆ Q →
      (∀ S ∈ H, S ∉ Q) → (∀ S ∈ H, S.card ∈ r) → (∀ S ∈ T, S.card ∈ r) →
      blockOverlapHistogram H T ∈ middleHistograms n r := by
  filter_upwards [slack] with n hs
  intro a b t P Q H T G r hPd hPc hQd hQc hP hQ gp gq hH hT hnot hsizeH hsizeT
  have hP' S (h : S ∈ P) := And.intro (hP S h).1
    (And.intro ((hP S h).2.1.trans hs.2.2.1) (hP S h).2.2)
  have hQ' S (h : S ∈ Q) := And.intro (hQ S h).1
    (And.intro ((hQ S h).2.1.trans hs.2.2.1) (hQ S h).2.2)
  obtain ⟨shape,count⟩ :=
    good_large_overlap_cells P Q H G hs.2.1 hPd hPc hQd hQc hP' hQ' gp gq hH hnot
  rw [hs.1] at shape count
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(H,T), mem_univ _, rfl⟩, ?_, ?_⟩
  · apply histogram_members H T r (fun S hh => ⟨hsizeH S hh, (hP S (hH hh)).2.1⟩)
      (fun B hh => ⟨hsizeT B hh, (hQ B (hT hh)).2.1⟩) (fun S hh hB => hnot S hh (hT hB))
    exact fun S hS B hB hx => shape (S,B) (mem_filter.mpr ⟨mem_product.mpr ⟨hS,hT hB⟩, hx⟩)
  · apply (typed_volume H T Q (2 * width n + 2) a hT (fun S hS => (hP' S (hH hS)).2.1)).trans
    exact add_le_add le_rfl (Nat.mul_le_mul_right a count)

end SimpleGraph.BoundedColoring
