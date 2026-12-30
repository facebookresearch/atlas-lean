/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.OverlapHistogram
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset

/-- **Overlap histogram of actual block families.** For every $A\in P$ and $B\in Q$ with
$x=|A\cap B|\ge2$, include one copy of $(|A|,|B|,x)$. Cells of size zero or one do not
constrain any internal edge, so they are omitted.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public def blockOverlapHistogram {V : Type*} [DecidableEq V] (P Q : Finset (Finset V)) :=
  overlapHistogram (fun A : P => A.val.card) (fun B : Q => B.val.card)
    (fun z : P × Q => (z.1.val ∩ z.2.val).card)

/-- **Residual histogram coefficient.** For a residual size profile $r$ on $s$ vertices and a
histogram $h$ of nontrivial cells, let $m_k$ be the multiplicity of $k=(u,v,x)$ and
$D=\sum_k x m_k$. For $D\le s$ the coefficient is
$\frac{1}{(s)_D}\prod_k(r_u r_v W(u,v,x))^{m_k}/m_k!$ with $(s)_D=s!/(s-D)!$;
it is zero if $D>s$. All products over triples run over distinct types occurring in $h$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public noncomputable def histogramCoefficient (s : ℕ) (r : Multiset ℕ)
    (h : Multiset (ℕ × ℕ × ℕ)) : ℝ := (∏ k ∈ h.toFinset,
      (((r.count k.1 * r.count k.2.1 : ℕ) : ℝ) * overlapBlockWeight k.1 k.2.1 k.2.2) ^ h.count k /
        (h.count k).factorial) / s.descFactorial (h.map (fun k => k.2.2)).sum

private abbrev family (V : Type*) := Finset (Finset V)
private abbrev F {V : Type*} (s : Finset V) (r : Multiset ℕ) := s.profileFamilies r
private abbrev size {V : Type*} {P : family V} (A : P) := A.val.card
private abbrev grid {V : Type*} [DecidableEq V] (P Q : family V) (z : P × Q) :=
  (z.1.val ∩ z.2.val).card

private theorem covers {V : Type*} [DecidableEq V] {s : Finset V} {r : Multiset ℕ}
    (hm : r.sum = s.card) (B : F s r) : B.val.biUnion id = s := by
  apply eq_of_subset_of_card_le (biUnion_subset.mpr fun C h => (B.property.2.1 C h).2)
  change s.card ≤ (B.val.biUnion id).card
  rw [card_biUnion B.property.2.2]; exact ((congrArg Multiset.sum B.property.1).trans hm).ge

private theorem row_sum {V : Type*} [DecidableEq V] {s : Finset V} {r : Multiset ℕ}
    (hm : r.sum = s.card) (B : F s r) (A : Finset V) (hs : A ⊆ s) :
    (∑ C : B.val, (A ∩ C.val).card) = A.card := by
  rw [sum_coe_sort B.val (fun C => (A ∩ C).card), ← card_biUnion]
  · have he : B.val.biUnion (fun C => A ∩ C) = A := by
      ext x; constructor
      · intro hx; obtain ⟨C, _, h⟩ := mem_biUnion.mp hx; exact (mem_inter.mp h).1
      · intro hx
        have hxs : x ∈ B.val.biUnion id := by rw [covers hm]; exact hs hx
        obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hxs
        exact mem_biUnion.mpr ⟨C, hC, mem_inter.mpr ⟨hx,hxC⟩⟩
    rw [he]
  · exact fun C hC T hT hne => (B.property.2.2 hC hT hne).mono inter_subset_right inter_subset_right

private theorem reindex {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] (k : J ≃ K)
    (a : I → ℕ) (b : J → ℕ) (c : K → ℕ) (hk : ∀ j, c (k j) = b j) (t : I × K → ℕ) :
    overlapHistogram a b (fun z => t (z.1, k z.2)) = overlapHistogram a c t := by
  let e := Equiv.prodCongr (Equiv.refl I) k
  let X := univ.filter (fun x : I × J => 0 < overlapCore t (e x))
  let Y := univ.filter (fun y : I × K => 0 < overlapCore t y)
  have hXY : X.map e.toEmbedding = Y := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    change e.toEmbedding x ∈ X.map e.toEmbedding ↔ e x ∈ Y
    rw [mem_map']; simp only [X, Y, mem_filter, mem_univ, true_and]
  change X.val.map (fun x => (a x.1, b x.2, overlapCore t (e x))) =
    Y.val.map (fun y => (a y.1, c y.2, overlapCore t y))
  rw [← hXY]
  change _ = (X.val.map e).map _
  rw [Multiset.map_map]
  apply congrArg (fun u : I × J → ℕ × ℕ × ℕ => X.val.map u)
  funext x; change _ = (a x.1, c (k x.2), overlapCore t (e x)); rw [hk]

private abbrev Table {V : Type*} (P Q : family V) := P × Q → ℕ

open scoped Classical in
private noncomputable def tables {V : Type*} [DecidableEq V] (n : ℕ) (P Q : family V)
    (h : Multiset (ℕ × ℕ × ℕ)) :=
  (Fintype.piFinset (fun _ : P × Q => range (n + 1))).filter (fun t : Table P Q =>
    (∀ i, ∑ j, t (i, j) = size i) ∧ (∀ j, ∑ i, t (i, j) = size j) ∧
      overlapHistogram size size t = h)

private theorem admissible {V : Type*} [DecidableEq V] {s : Finset V} {r : Multiset ℕ}
    (hm : r.sum = s.card) (P Q B : F s r) (k : Q.val ≃ B.val) (hk : ∀ C, size (k C) = size C) :
    (fun z : P.val × Q.val => (z.1.val ∩ (k z.2).val).card) ∈
      tables s.card P.val Q.val (blockOverlapHistogram P.val B.val) := by
  classical
  apply mem_filter.mpr; refine ⟨?_, ?_, ?_, ?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro z; apply mem_range.mpr
    exact Nat.lt_succ_of_le (card_le_card (inter_subset_left.trans (P.property.2.1 _ z.1.2).2))
  · intro A
    rw [Equiv.sum_comp k (fun C : B.val => (A.val ∩ C.val).card)]
    exact row_sum hm B A.val (P.property.2.1 _ A.2).2
  · intro C
    rw [← hk]
    simpa only [inter_comm (k C).val] using row_sum hm P (k C).val (B.property.2.1 _ (k C).2).2
  · exact reindex k size size size hk (grid P.val B.val)

private theorem hist_nonneg (s : ℕ) (r : Multiset ℕ) (h : Multiset (ℕ × ℕ × ℕ)) :
    0 ≤ histogramCoefficient s r h := by unfold histogramCoefficient; positivity

private theorem table_bound {V : Type*} [DecidableEq V] {s : Finset V} {r : Multiset ℕ}
    (hm : r.sum = s.card) (P Q : F s r) (h : Multiset (ℕ × ℕ × ℕ)) :
    overlapTableMass s.card (size (P := P.val)) size (tables s.card P.val Q.val h) ≤
      histogramCoefficient s.card r h := by
  have ha : (∑ i : P.val, size i) = s.card := (sum_coe_sort P.val Finset.card).trans
    ((congrArg Multiset.sum P.property.1).trans hm)
  have count (A : F s r) (u : ℕ) :
      (univ.filter (fun i : A.val => size i = u)).card = r.count u := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact profile_block_multiplicity A u
  apply (weighted_overlap_histogram_bound s.card size size (tables s.card P.val Q.val h) h ha
    (fun t ht => (mem_filter.mp ht).2.1) (fun t ht => (mem_filter.mp ht).2.2.1)
    (fun t ht => (mem_filter.mp ht).2.2.2)).trans_eq
  dsimp only [histogramCoefficient]; simp only [count P, count Q]

/-- **Unordered residual moment at one histogram.** Let $r$ be any profile whose sizes sum to
$|s|$. The average of $2^g$ restricted to pairs of unordered partitions of $s$ with histogram
$h$ is at most the residual histogram coefficient for $(|s|,r,h)$. The average has denominator
the square of the total number of partitions, not the number in the restricted event.
If no partition realizes $r$, both the numerator and its normalizing denominator are zero;
the residual weight is defined to be zero. Matching total size alone does not ensure a realization.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions. -/
public theorem residual_histogram_bound {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V)
    (r : Multiset ℕ) (hm : r.sum = s.card) (h : Multiset (ℕ × ℕ × ℕ)) :
    residualPairWeight s r (fun A B => blockOverlapHistogram A B = h) ≤
      histogramCoefficient s.card r h := by
  classical
  let N := (Nat.card (F s r) : ℝ)
  let H := histogramCoefficient s.card r h
  cases isEmpty_or_nonempty (F s r) with
  | inl hem =>
    unfold residualPairWeight; simp only [Nat.card_of_isEmpty, Nat.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]; exact hist_nonneg ..
  | inr hne =>
    obtain ⟨Q⟩ := hne
    have hp : 0 < N := Nat.cast_pos.mpr (@Nat.card_pos (F s r) ⟨Q⟩ _)
    let S (P : F s r) := tables s.card P.val Q.val h
    apply (residual_pair_weight_le_tables hm Q (fun A B => blockOverlapHistogram A B = h) S
      (fun _ _ ht => (mem_filter.mp ht).2.1) (fun _ _ ht => (mem_filter.mp ht).2.2.1)
      (fun P B he k hk => by dsimp only [S]; rw [← he]; exact admissible hm P Q B k hk)).trans
    apply (div_le_iff₀ hp).mpr
    apply (sum_le_sum fun P _ => table_bound hm P Q h).trans_eq
    rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]; exact mul_comm ..

/-- **Good-pair master bound with specified common profile and residual histogram.** Split a
complete positive profile into $l+r$ and put $s=\sum r$. For good cocoloring pairs sharing
exactly profile $l$, with residual histogram $h$, divide their joint contribution by the square
of $U=2^{|l+r|}M(n,l+r)$. It is bounded by
$B(l,r)^2 H(s,r,h)/(2^{|l|} M(n,l))$, where $H$ is the residual histogram coefficient. If the
actual good mean is at least $U/2$, using its square instead costs at most a factor of four.
The numerator counts both cocolorings in a single uniform graph on $n$ labeled vertices.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
Here the index is an unordered block family, and both witnesses use the same graph. -/
public theorem good_overlap_histogram_bound {n : ℕ} (b a : ℕ) (l r : Multiset ℕ)
    (hf : l.sum + r.sum = n) (hl : 0 ∉ l) (hr : 0 ∉ r) (h : Multiset (ℕ × ℕ × ℕ)) :
    let U := (2 : ℝ) ^ (l + r).card * profileMean n (l + r)
    let Z := goodProfileMean n b a (l + r)
    let E := goodPairMoment n b a (l + r)
      (commonProfileRegion l (fun A B => blockOverlapHistogram A B = h))
    let K := (profileMarkings l r : ℝ) ^ 2 / (2 ^ l.card * profileMean n l)
    E / U ^ 2 ≤ histogramCoefficient r.sum r h * K ∧
      (U / 2 ≤ Z → E / Z ^ 2 ≤ 4 * histogramCoefficient r.sum r h * K) := by
  apply good_common_profile_bound b a l r _ hl hr hf.le (hist_nonneg ..)
  intro L
  let s := univ \ L.val.biUnion id
  have hc : (L.val.biUnion id).card = l.sum := (card_biUnion L.property.2.2).trans
    (congrArg Multiset.sum L.property.1)
  have hs : s.card = r.sum := by
    dsimp only [s]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc]; omega
  exact (residual_histogram_bound s r hs.symm h).trans_eq
    (congrArg (fun z => histogramCoefficient z r h) hs)

end SimpleGraph.BoundedColoring
