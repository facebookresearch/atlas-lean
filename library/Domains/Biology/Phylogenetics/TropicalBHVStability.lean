/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.Geometry.Metric.TropicalProjectiveDistance
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tropical stability for rooted phylogenetic trees

The coordinate of an edge is indexed by the clade below it. Singletons are pendant edges;
the full leaf set has no edge above it. Complementary clades at the root are separate
coordinates, even though they make the same cut in the unrooted tree. Nonnegative lengths
allow a point on a common face to be represented in either incident orthant.
-/

@[expose] public section

namespace Phylogenetics.Tropical

open Finset
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open Cslib.Bioinformatics.Phylogenetics.Splits (exists_isBinaryHierarchy_superset)

/-- A rooted metric tree on `n` labeled leaves assigns nonnegative lengths to clades in
some binary hierarchy on the full leaf set. Clades outside that hierarchy have length zero,
as does the full leaf set. A singleton indexes an external edge, including next to the root.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, §§2.1–2.2;
Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, §§2–3. -/
structure Tree (n : ℕ) where
  /-- The length of the edge subtending each clade, zero when absent.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, §§2.1–2.2. -/
  length : Finset (Fin n) → ℝ
  /-- All branch lengths are nonnegative.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, §2.1. -/
  nonneg : ∀ C, 0 ≤ length C
  /-- There is no edge above the root, so the full leaf set has length zero.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, §2.1. -/
  root_zero : length univ = 0
  /-- There is a binary hierarchy on all leaves outside of which every length is zero.

Sources: Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, §3.2. -/
  supported : ∃ H, IsBinaryHierarchy univ H ∧ ∀ C ∉ H, length C = 0

variable {n : ℕ}

/-- Two rooted trees on the same `n` leaves are in a common closed BHV orthant when both
length functions vanish outside a single binary hierarchy.

Sources: Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, §§2, 4;
Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, §2.2. -/
def CommonOrthant (x y : Tree n) : Prop :=
  ∃ H, IsBinaryHierarchy univ H ∧ ∀ C ∉ H, x.length C = 0 ∧ y.length C = 0

/-- The Euclidean cost of a segment between rooted tree coordinates is the square root
of the sum of squared clade-length differences, including singleton (external) coordinates.
It measures the straight BHV segment when the trees share a closed orthant.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, proof of Theorem 11, p. 9. -/
noncomputable def euclideanCost (x y : Tree n) : ℝ :=
  √(∑ C, (x.length C - y.length C) ^ 2)

/-- A polygonal path from `x` to `y` of length `L` consists of a finite sequence of
segments in closed BHV orthants, with the costs of those segments summing to `L`.
The empty path at `x` has cost zero.

Sources: Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, §4;
Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, proof of Theorem 11. -/
inductive OrthantPath (x : Tree n) : Tree n → ℝ → Prop where
  /-- The path at `x` with no segments has cost zero.

Sources: Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, §4. -/
  | nil : OrthantPath x x 0
  /-- A path of cost `L` ending at `y` extends to `z` in one common closed orthant,
  adding the Euclidean cost of that segment.

Sources: Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, §4. -/
  | snoc {y z L} : OrthantPath x y L → CommonOrthant y z →
      OrthantPath x z (L + euclideanCost y z)

/-- Extended BHV distance on rooted trees with `n` labeled leaves is the infimum of the
lengths of finite paths whose successive endpoints share a closed orthant. Each segment
is Euclidean in all of its coordinates, including the pendant lengths.

Sources: Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, §4;
Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, §3.1, after Theorem 11. -/
noncomputable def bhvDistance (x y : Tree n) : ℝ := sInf {L | OrthantPath x y L}

private theorem path_exists (x y : Tree n) : ∃ L, OrthantPath x y L := by
  obtain ⟨H, hh, hx⟩ := x.supported
  obtain ⟨K, hk, hy⟩ := y.supported
  let o : Tree n := ⟨fun _ => 0, fun _ => le_rfl, rfl, H, hh, fun _ _ => rfl⟩
  have hxo : CommonOrthant x o := ⟨H, hh, fun C hC => ⟨hx C hC, rfl⟩⟩
  have hoy : CommonOrthant o y := ⟨K, hk, fun C hC => ⟨rfl, hy C hC⟩⟩
  exact ⟨_, ((OrthantPath.nil (x := x)).snoc hxo).snoc hoy⟩

private theorem path_nonneg {x y : Tree n} {L : ℝ} (h : OrthantPath x y L) : 0 ≤ L := by
  induction h with
  | nil => exact le_rfl
  | snoc _ _ ih => exact add_nonneg ih (Real.sqrt_nonneg _)

private theorem bhv_le_cost {x y : Tree n} (h : CommonOrthant x y) :
    bhvDistance x y ≤ euclideanCost x y := by
  apply csInf_le ⟨0, fun _ hL => path_nonneg hL⟩
  change OrthantPath x y (euclideanCost x y)
  simpa only [zero_add] using (OrthantPath.nil (x := x)).snoc h

/-- For distinct leaves comprising the pair `p`, their distance is the sum of the lengths
of clades containing exactly one member of `p`, namely the edges on the path joining them.
The same formula is used for arbitrary finite `p` without a path interpretation.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, §2.1, equation (3). -/
noncomputable def leafDistance (x : Tree n) (p : Finset (Fin n)) : ℝ :=
  ∑ C ∈ univ.filter (fun C : Finset (Fin n) => (C ∩ p).card = 1), x.length C

/-- The tropical distance between trees on `n ≥ 2` leaves is the maximum minus the minimum
of the leaf-distance differences over all unordered pairs of distinct leaves.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, equation (3) and Definitions 7, 9. -/
noncomputable def tropicalDistance (hn : 2 ≤ n) (x y : Tree n) : ℝ :=
  TropicalProjective.distance (univ.powersetCard 2)
    (powersetCard_nonempty.mpr (by simpa using hn)) (leafDistance x) (leafDistance y)

private def rows (H : Finset (Finset (Fin n))) (P : Finset (Fin n)) :=
  H.filter fun C => (C ∩ P).card = 1

private def active (H : Finset (Finset (Fin n))) (p q : Finset (Fin n)) :=
  (rows H p \ rows H q) ∪ (rows H q \ rows H p)

private noncomputable def truncatedDistance (keep : Finset (Fin n) → Bool) (x : Tree n)
    (p : Finset (Fin n)) : ℝ :=
  ∑ C ∈ (univ.filter fun C => keep C = true ∧ (C ∩ p).card = 1), x.length C

private theorem sum_on_chart (keep : Finset (Fin n) → Bool) (x : Tree n)
    (H : Finset (Finset (Fin n))) (hx : ∀ C ∉ H, x.length C = 0) (p : Finset (Fin n)) :
    truncatedDistance keep x p = ∑ C ∈ rows (H.filter fun C => keep C) p, x.length C := by
  symm
  apply sum_subset
  · intro C hC
    simp only [rows, mem_filter, mem_univ, true_and] at hC ⊢
    exact ⟨hC.1.2, hC.2⟩
  · intro C hC hnot
    apply hx C
    intro hm
    exact hnot (by simpa [rows, hm] using hC)

private theorem contrast_local (keep : Finset (Fin n) → Bool) (x y : Tree n)
    (H : Finset (Finset (Fin n))) (hout : ∀ C ∉ H, x.length C = 0 ∧ y.length C = 0)
    (p q : Finset (Fin n)) :
    (truncatedDistance keep x p - truncatedDistance keep y p) -
      (truncatedDistance keep x q - truncatedDistance keep y q) ≤
      √((active (H.filter fun C => keep C) p q).card : ℝ) * euclideanCost x y := by
  simp_rw [sum_on_chart keep x H (fun C h => (hout C h).1),
    sum_on_chart keep y H (fun C h => (hout C h).2), ← sum_sub_distrib]
  exact TropicalProjective.sum_sub_sum_le _ _ _

private theorem contrast_global (keep : Finset (Fin n) → Bool) (x y : Tree n)
    (p q : Finset (Fin n)) (k : ℕ) (hk : 0 < k)
    (hcount : ∀ H, IsBinaryHierarchy univ H → (active (H.filter fun C => keep C) p q).card ≤ k) :
    (truncatedDistance keep x p - truncatedDistance keep y p) -
      (truncatedDistance keep x q - truncatedDistance keep y q) ≤ √(k : ℝ) * bhvDistance x y := by
  let f := fun z => truncatedDistance keep z p - truncatedDistance keep z q
  have hlocal {a b : Tree n} (hab : CommonOrthant a b) :
      f a - f b ≤ √(k : ℝ) * euclideanCost a b := by
    obtain ⟨H, hH, ho⟩ := hab
    have h := contrast_local keep a b H ho p q
    have hc : √((active (H.filter fun C => keep C) p q).card : ℝ) ≤ √(k : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hcount H hH)
    have hl := h.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
    dsimp [f]
    linarith
  have hpath {z L} (h : OrthantPath x z L) : f x - f z ≤ √(k : ℝ) * L := by
    induction h with
    | nil => simp
    | snoc _ hab ih => have hs := hlocal hab; rw [mul_add]; linarith
  have hpos : 0 < √(k : ℝ) := by positivity
  have hinf : (f x - f y) / √(k : ℝ) ≤ bhvDistance x y :=
    le_csInf (path_exists x y) fun L hL => (div_le_iff₀ hpos).2 (by simpa [mul_comm] using hpath hL)
  have hh := (div_le_iff₀ hpos).1 hinf
  dsimp [f] at hh
  linarith [mul_comm (bhvDistance x y) (√(k : ℝ))]

private theorem active_mono {H K : Finset (Finset (Fin n))} (h : H ⊆ K) (p q : Finset (Fin n)) :
    active H p q ⊆ active K p q := by
  intro C hC
  simp only [active, rows, mem_union, mem_sdiff, mem_filter] at hC ⊢
  grind

private theorem truncate_eq_leaf {x : Tree n} {keep : Finset (Fin n) → Bool}
    (h : ∀ C, keep C = false → x.length C = 0) (p : Finset (Fin n)) :
    truncatedDistance keep x p = leafDistance x p := by
  apply sum_subset
  · intro C hC
    simp only [mem_filter, mem_univ, true_and] at hC ⊢
    exact hC.2
  · intro C hC hn
    apply h C
    simp only [mem_filter, mem_univ, true_and] at hC hn
    cases he : keep C <;> simp_all

/-- On four labeled leaves, having no nonzero clade of size greater than two is the
closed subspace with both edges at the root internal: two cherries meet the root, and
one or both of their lengths may collapse to zero.

Sources: derived here from the rooted clade coordinates of Monod, Lin, Yoshida and Kang,
arXiv:1805.12400v8, §2.2 and Figure 5. -/
def CentralRoot (x : Tree 4) : Prop := ∀ C, 2 < C.card → x.length C = 0

private def quartetMask (A : Finset (Fin 4)) : Finset (Finset (Fin 4)) :=
  univ.filter fun C => C.card ≤ 1 ∨ C = A ∨ C = Aᶜ

private theorem compatible_pair {A B : Finset (Fin 4)} (hA : A.card = 2) (hB : B.card = 2)
    (h : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) : B = A ∨ B = Aᶜ := by
  revert hA hB h A B
  decide

private theorem quartet_mask_count {A p q : Finset (Fin 4)} (ha : A.card = 2)
    (hp : p.card = 2) (hq : q.card = 2) : (active (quartetMask A) p q).card ≤ 4 := by
  revert ha hp hq A p q
  set_option maxRecDepth 16000 in decide +kernel

private theorem central_active (H : Finset (Finset (Fin 4))) (hH : IsBinaryHierarchy univ H)
    {p q : Finset (Fin 4)} (hp : p.card = 2) (hq : q.card = 2) :
    (active (H.filter fun C => decide (C.card ≤ 2) = true) p q).card ≤ 4 := by
  have step (A : Finset (Fin 4)) (ha : A.card = 2)
      (h : ∀ B ∈ H, B.card = 2 → B = A ∨ B = Aᶜ) :
      (active (H.filter fun C => decide (C.card ≤ 2) = true) p q).card ≤ 4 := by
    apply le_trans _ (quartet_mask_count ha hp hq)
    apply card_le_card (active_mono _ p q)
    intro B hB
    obtain ⟨hm, hb⟩ := mem_filter.mp hB
    simp only [decide_eq_true_eq] at hb
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases h2 : B.card = 2
    · exact Or.inr (h B hm h2)
    · exact Or.inl (by omega)
  by_cases hex : ∃ A ∈ H, A.card = 2
  · obtain ⟨A, hm, ha⟩ := hex
    exact step A ha fun B hB hb => compatible_pair ha hb (hH.2.2.2.1 A hm B hB)
  · exact step {0, 1} (by decide) fun B hm hb => (hex ⟨B, hm, hb⟩).elim

/-- For any two rooted four-leaf trees whose positive internal clades all have size two,
tropical distance is at most twice their extended BHV distance. The BHV infimum still ranges
over all rooted orthants, including paths leaving this restricted subspace.

Sources: derived here from Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8,
Definitions 7 and 9 and the polygonal argument of Theorem 11; the factor two on this
restricted subspace is not asserted there. -/
theorem central_quartet_stability (x y : Tree 4) (hx : CentralRoot x) (hy : CentralRoot y) :
    tropicalDistance (by decide) x y ≤ 2 * bhvDistance x y := by
  apply (TropicalProjective.distance_le_iff _).2
  intro p hp q hq
  let keep := fun C : Finset (Fin 4) => decide (C.card ≤ 2)
  have hx' (C : Finset (Fin 4)) (h : keep C = false) := hx C (by simpa [keep] using h)
  have hy' (C : Finset (Fin 4)) (h : keep C = false) := hy C (by simpa [keep] using h)
  have h := contrast_global keep x y p q 4 (by decide)
    (fun H hH => central_active H hH (mem_powersetCard.mp hp).2 (mem_powersetCard.mp hq).2)
  rw [truncate_eq_leaf hx', truncate_eq_leaf hy', truncate_eq_leaf hx', truncate_eq_leaf hy'] at h
  have hs : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [Nat.cast_ofNat, hs] using h

private theorem exists_two_marked {H : Finset (Finset (Fin n))} (hH : IsBinaryHierarchy univ H)
    {S : Finset (Fin n)} (hS : S.card = 4) : ∃ C ∈ H, (C ∩ S).card = 2 := by
  classical
  let P := fun k : ℕ => ∃ C ∈ H, C.card = k ∧ 2 ≤ (C ∩ S).card
  have he : ∃ k, P k := ⟨n, univ, hH.1, by simp, by simp [hS]⟩
  obtain ⟨C, hc, hmin, hc2⟩ := Nat.find_spec he
  refine ⟨C, hc, ?_⟩
  by_contra hne
  have hcard := card_le_card (inter_subset_left (s₁ := C) (s₂ := S))
  obtain ⟨A, ha, B, hb, hd, hU⟩ := hH.2.2.2.2 C hc (by omega)
  have hcnt : (A ∩ S).card + (B ∩ S).card = (C ∩ S).card := by
    rw [← card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left),
      ← union_inter_distrib_right, hU]
  have htot : A.card + B.card = C.card := by rw [← card_union_of_disjoint hd, hU]
  have hApos := card_pos.mpr (hH.2.1 A ha).1
  have hBpos := card_pos.mpr (hH.2.1 B hb).1
  by_cases hA : 2 ≤ (A ∩ S).card
  · have := Nat.find_min' he (show P A.card from ⟨A, ha, rfl, hA⟩)
    omega
  · have := Nat.find_min' he (show P B.card from ⟨B, hb, rfl, by omega⟩)
    omega

private theorem active_spec {H : Finset (Finset (Fin n))} {C p q : Finset (Fin n)} :
    C ∈ active H p q ↔ C ∈ H ∧
      ((C ∩ p).card = 1 ∧ (C ∩ q).card ≠ 1 ∨ (C ∩ q).card = 1 ∧ (C ∩ p).card ≠ 1) := by
  simp only [active, rows, mem_union, mem_sdiff, mem_filter]
  tauto

private theorem count_active (hn : 4 ≤ n) {H : Finset (Finset (Fin n))}
    (hH : IsBinaryHierarchy univ H) {p q : Finset (Fin n)} (hp : p.card = 2) (hq : q.card = 2) :
    (active H p q).card ≤ n + 1 := by
  classical
  let S := p ∪ q
  let U : Finset (Fin n) := univ
  let D : Finset (Finset (Fin n)) := (U \ S).image fun a => {a}
  have hU : U.card = n := by simp [U]
  have hD : D.card = n - S.card := by
    rw [show D.card = (U \ S).card from card_image_of_injective _ singleton_injective,
      card_sdiff_of_subset (t := U) (by exact subset_univ _), hU]
  have hUD : U ∉ D := by
    intro h
    obtain ⟨a, _, ha⟩ := mem_image.mp h
    have := congrArg card ha
    simp only [card_singleton, hU] at this
    omega
  let B := insert U D
  have hb : B.card = n - S.card + 1 := (card_insert_of_notMem hUD).trans (by rw [hD])
  have hBH : B ⊆ H := by
    intro C hc
    rcases mem_insert.mp hc with rfl | hc
    · exact hH.1
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hc
      exact hH.2.2.1 a (mem_univ _)
  have hdis : Disjoint B (active H p q) := by
    apply Finset.disjoint_left.mpr
    intro C hC hh
    have hact := (active_spec.mp hh).2
    rcases mem_insert.mp hC with rfl | hC
    · simp [U, hp, hq] at hact
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hC
      have hnot := (mem_sdiff.mp ha).2
      have hap : a ∉ p := fun h => hnot (mem_union_left _ h)
      have haq : a ∉ q := fun h => hnot (mem_union_right _ h)
      simp [hap, haq] at hact
  have hbnd (A : Finset (Finset (Fin n))) (ha : A ⊆ H) (hd : Disjoint A (active H p q)) :
      A.card + (active H p q).card ≤ H.card := by
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset ha fun _ hm => (active_spec.mp hm).1)
  have hcH : H.card + 1 = 2 * n := by
    simpa using Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.card_add_one hH
  have hSu : S.card ≤ 4 := (card_union_le p q).trans (by omega)
  by_cases hS : S.card = 4
  · have hd : Disjoint p q := by
      apply card_union_eq_card_add_card.mp
      change S.card = _
      omega
    obtain ⟨C, hc, htwo⟩ := exists_two_marked hH hS
    have hCC : 2 ≤ C.card := htwo ▸ card_le_card (inter_subset_left (s₁ := C) (s₂ := S))
    have hCB : C ∉ B := by
      intro hm
      rcases mem_insert.mp hm with rfl | hmem
      · simp [U, hS] at htwo
      · obtain ⟨a, _, rfl⟩ := mem_image.mp hmem
        simp at hCC
    have hnot : C ∉ active H p q := by
      intro hm
      have hsum : (C ∩ p).card + (C ∩ q).card = 2 := by
        rw [← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left]
        exact htwo
      rcases (active_spec.mp hm).2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hh := hbnd (insert C B) (insert_subset hc hBH) (disjoint_insert_left.mpr ⟨hnot, hdis⟩)
    rw [card_insert_of_notMem hCB] at hh
    omega
  · have hh := hbnd B hBH hdis
    omega

/-- For every pair of rooted trees on the same `n ≥ 4` labeled leaves with nonnegative
lengths on all edges, tropical distance is at most `√(n+1)` times extended BHV distance.
The root may be adjacent to a leaf; that edge has its ordinary singleton coordinate.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, Theorem 11; published
version, *Vietnam Journal of Mathematics*, Theorem 1. -/
theorem stability (hn : 4 ≤ n) (x y : Tree n) :
    tropicalDistance (by omega) x y ≤ √((n : ℝ) + 1) * bhvDistance x y := by
  apply (TropicalProjective.distance_le_iff _).2
  intro p hp q hq
  have h := contrast_global (fun _ => true) x y p q (n + 1) (by omega) fun H hH => by
    simpa using count_active hn hH (mem_powersetCard.mp hp).2 (mem_powersetCard.mp hq).2
  simpa [truncatedDistance, leafDistance] using h

private noncomputable def perturbedTree (F : Finset (Finset (Fin n))) (p : Finset (Fin n))
    (hroot : univ ∉ F) (fit : ∃ H, IsBinaryHierarchy univ H ∧ F ⊆ H) : Tree n where
  length C := (if C ∈ F then 1 else 0) + (if C ∈ rows F p then 1 else 0)
  nonneg C := by positivity
  root_zero := by simp [rows, hroot]
  supported := by
    obtain ⟨H, hH, hsub⟩ := fit
    refine ⟨H, hH, fun C hC => ?_⟩
    have hf : C ∉ F := fun hm => hC (hsub hm)
    simp [rows, hf]

private theorem perturbed_data (F : Finset (Finset (Fin n))) (p q : Finset (Fin n))
    (hroot : univ ∉ F) (fit : ∃ H, IsBinaryHierarchy univ H ∧ F ⊆ H) :
    let x := perturbedTree F p hroot fit
    let y := perturbedTree F q hroot fit
    bhvDistance x y ≤ √((active F p q).card : ℝ) ∧
      (leafDistance x p - leafDistance y p) - (leafDistance x q - leafDistance y q) =
        ((active F p q).card : ℝ) := by
  classical
  dsimp only
  let x := perturbedTree F p hroot fit
  let y := perturbedTree F q hroot fit
  let d := fun C => x.length C - y.length C
  have hd (C) : d C = (if C ∈ rows F p then (1 : ℝ) else 0) -
      (if C ∈ rows F q then 1 else 0) := by
    simp [d, x, y, perturbedTree]
  have hs (C) : d C ^ 2 = if C ∈ active F p q then 1 else 0 := by
    by_cases ha : C ∈ rows F p <;> by_cases hb : C ∈ rows F q <;> simp [hd, active, ha, hb]
  have hsum : ∑ C, d C ^ 2 = ((active F p q).card : ℝ) := by
    simp_rw [hs]
    generalize active F p q = t
    simp
  have hout (r : Finset (Fin n)) (C : Finset (Fin n)) (hc : C ∉ F) :
      (perturbedTree F r hroot fit).length C = 0 := by simp [perturbedTree, rows, hc]
  constructor
  · obtain ⟨H, hH, hsub⟩ := fit
    have ho : CommonOrthant x y := ⟨H, hH, fun C hc =>
      ⟨hout p C (fun h => hc (hsub h)), hout q C (fun h => hc (hsub h))⟩⟩
    refine (bhv_le_cost ho).trans_eq ?_
    exact congrArg Real.sqrt hsum
  · have hleaf (r s : Finset (Fin n)) : leafDistance (perturbedTree F r hroot fit) s =
        ∑ C ∈ rows F s, (perturbedTree F r hroot fit).length C := by
      simpa [truncatedDistance, leafDistance] using
        sum_on_chart (fun _ => true) (perturbedTree F r hroot fit) F (hout r) s
    simp_rw [hleaf, ← sum_sub_distrib]
    change ∑ C ∈ rows F p, d C - ∑ C ∈ rows F q, d C = _
    rw [← hsum]
    calc
      _ = ∑ C, ((if C ∈ rows F p then (1 : ℝ) else 0) -
          (if C ∈ rows F q then 1 else 0)) * d C := by
        simp [sub_mul, sum_sub_distrib, ite_mul, sum_ite_mem]
      _ = _ := sum_congr rfl fun C _ => by rw [← hd]; ring

private theorem attained {k t b : ℝ} (hk : 0 < k) (ht : k ≤ t) (hb : b ≤ √k)
    (hupper : t ≤ √k * b) : t = k ∧ b = √k := by
  have hp := Real.sqrt_pos.mpr hk
  have he : √k * √k = k := Real.mul_self_sqrt hk.le
  have hu := hupper.trans (mul_le_mul_of_nonneg_left hb hp.le)
  have ht' : t = k := le_antisymm (hu.trans_eq he) ht
  exact ⟨ht', le_antisymm hb ((mul_le_mul_iff_right₀ hp).mp (by linarith))⟩

/-- On the quartet with split `01|23`, there are two trees in the same orthant with tropical
 distance four and BHV distance two. Their pendant differences are `(1,1,-1,-1)` and all four
 root-edge lengths (two in each tree) are one. Thus the restricted factor two is attained.

Sources: derived here for the quartet orthant of Monod, Lin, Yoshida and Kang,
arXiv:1805.12400v8, Figure 5 and Definition 7. -/
theorem central_quartet_attains : ∃ x y : Tree 4, CentralRoot x ∧ CentralRoot y ∧
    (∀ a, x.length {a} - y.length {a} = if a.val < 2 then 1 else -1) ∧
    x.length {0, 1} = y.length {0, 1} ∧ x.length {2, 3} = y.length {2, 3} ∧
    x.length {0, 1} = 1 ∧ x.length {2, 3} = 1 ∧
    tropicalDistance (by decide) x y = 4 ∧ bhvDistance x y = 2 := by
  let p : Finset (Fin 4) := {0, 1}
  let q : Finset (Fin 4) := {2, 3}
  let F : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}, p, q}
  have hroot : univ ∉ F := by decide
  have fit : ∃ H, IsBinaryHierarchy univ H ∧ F ⊆ H := by
    apply exists_isBinaryHierarchy_superset univ_nonempty
    · decide
    · decide
  let x := perturbedTree F p hroot fit
  let y := perturbedTree F q hroot fit
  have hcen (r : Finset (Fin 4)) : CentralRoot (perturbedTree F r hroot fit) := by
    intro C hc
    have h : ∀ C ∈ F, C.card ≤ 2 := by decide
    have hn : C ∉ F := fun hm => (not_lt_of_ge (h C hm)) hc
    simp [perturbedTree, rows, hn]
  have hcard : (active F p q).card = 4 := by decide
  obtain ⟨hb, ht⟩ := perturbed_data F p q hroot fit
  have hlo := (TropicalProjective.distance_le_iff _).1 (le_refl (tropicalDistance (by decide) x y))
    p (by decide) q (by decide)
  change _ = ((active F p q).card : ℝ) at ht
  change leafDistance x p - leafDistance y p - (leafDistance x q - leafDistance y q) ≤ _ at hlo
  rw [ht, hcard] at hlo
  rw [hcard] at hb
  have hs : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hu := central_quartet_stability x y (hcen p) (hcen q)
  have he := attained (k := 4) (by norm_num) hlo hb (hs ▸ hu)
  have hones (r : Finset (Fin 4)) (hr : r ∈ F) (hrow : r ∉ rows F p) : x.length r = 1 := by
    simp [x, perturbedTree, hr, hrow]
  refine ⟨x, y, hcen p, hcen q, ?_, ?_, ?_, hones p (by decide) (by decide),
    hones q (by decide) (by decide), he.1, he.2.trans hs⟩
  · have hmem : ∀ a : Fin 4, ({a} ∈ rows F p ↔ a.val < 2) ∧
        ({a} ∈ rows F q ↔ ¬ a.val < 2) := by decide
    intro a
    by_cases ha : a.val < 2 <;> simp [x, y, perturbedTree, (hmem a).1, (hmem a).2, ha]
  · have h : p ∉ rows F p ∧ p ∉ rows F q := by decide
    change x.length p = y.length p
    simp [x, y, perturbedTree, h.1, h.2]
  · have h : q ∉ rows F p ∧ q ∉ rows F q := by decide
    change x.length q = y.length q
    simp [x, y, perturbedTree, h.1, h.2]

private theorem singleton_laminar {α : Type*} (a : α) (C : Finset α) :
    {a} ⊆ C ∨ C ⊆ {a} ∨ Disjoint {a} C := by
  classical
  by_cases ha : a ∈ C
  · exact Or.inl (singleton_subset_iff.mpr ha)
  · exact Or.inr (Or.inr (disjoint_singleton_left.mpr ha))

/-- For each `n ≥ 4` there are two rooted trees on `n` labeled leaves at tropical distance
`n+1` and extended BHV distance `√(n+1)`. Thus no smaller uniform constant works for that
`n`. The construction uses a caterpillar with one root child a leaf.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, Theorem 11, optimality clause;
the explicit realizing lengths here are derived for the same clade-coordinate convention. -/
theorem stability_attains (hn : 4 ≤ n) : ∃ x y : Tree n,
    tropicalDistance (by omega) x y = (n : ℝ) + 1 ∧ bhvDistance x y = √((n : ℝ) + 1) := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let z : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hac : a ≠ c := by simp [a, c]
  have hbc : b ≠ c := by simp [b, c]
  have haz : a ≠ z := fun h => by have e := congrArg Fin.val h; dsimp [a, z] at e; omega
  have hbz : b ≠ z := fun h => by have e := congrArg Fin.val h; dsimp [b, z] at e; omega
  have hcz : c ≠ z := fun h => by have e := congrArg Fin.val h; dsimp [c, z] at e; omega
  let p : Finset (Fin n) := {a, z}
  let q : Finset (Fin n) := {b, c}
  let M : Finset (Fin n) := {a, b, c, z}
  let S : Finset (Finset (Fin n)) := M.image fun i => {i}
  let idx (i : Fin (n - 3)) : Fin n := ⟨i.val + 3, by omega⟩
  let K (i : Fin (n - 3)) := Iio (idx i)
  let T := univ.image K
  let F := S ∪ T
  have hK (i) : (K i).card = i.val + 3 := Fin.card_Iio _
  have hinj : Function.Injective K := by
    intro i j h
    have h' := congrArg card h
    rw [hK, hK] at h'
    exact Fin.ext (by omega)
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro C hs ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    obtain ⟨j, _, he⟩ := mem_image.mp hs
    have h := congrArg card he
    rw [card_singleton, hK] at h
    omega
  have hF : F.card = n + 1 := by
    have hM : M.card = 4 := by simp [M, hab, hac, haz, hbc, hbz, hcz]
    have hS : S.card = M.card := card_image_of_injective _ singleton_injective
    have hT : T.card = n - 3 := (card_image_of_injective _ hinj).trans (by simp)
    change (S ∪ T).card = _
    rw [card_union_of_disjoint hdis, hS, hM, hT]
    omega
  have hroot : univ ∉ F := by
    intro hf
    rcases mem_union.mp hf with hs | ht
    · obtain ⟨j, _, he⟩ := mem_image.mp hs
      have := congrArg card he
      simp at this
      omega
    · obtain ⟨i, _, he⟩ := mem_image.mp ht
      have := congrArg card he
      rw [hK, card_univ, Fintype.card_fin] at this
      omega
  have fit : ∃ H, IsBinaryHierarchy univ H ∧ F ⊆ H := by
    apply exists_isBinaryHierarchy_superset (by exact ⟨a, mem_univ _⟩)
    · intro C hC
      refine ⟨?_, subset_univ _⟩
      rcases mem_union.mp hC with hs | ht
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hs
        exact singleton_nonempty _
      · obtain ⟨i, _, rfl⟩ := mem_image.mp ht
        exact card_pos.mp (by rw [hK]; omega)
    · intro C hC D hD
      rcases mem_union.mp hC with hs | ht
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hs
        exact singleton_laminar j D
      obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      rcases mem_union.mp hD with hs | ht
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hs
        rcases singleton_laminar j (K i) with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
      · obtain ⟨j, _, rfl⟩ := mem_image.mp ht
        rcases le_total (idx i) (idx j) with h | h
        · exact Or.inl fun k hk => mem_Iio.mpr ((mem_Iio.mp hk).trans_le h)
        · exact Or.inr (Or.inl fun k hk => mem_Iio.mpr ((mem_Iio.mp hk).trans_le h))
  have hact : active F p q = F := by
    apply Subset.antisymm (fun _ hm => (active_spec.mp hm).1)
    intro C hC
    apply active_spec.mpr ⟨hC, ?_⟩
    rcases mem_union.mp hC with hs | ht
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hs
      simp only [M, mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;>
        simp [p, q, hab, hac, haz, hbc, hbz, hcz, Ne.symm hab, Ne.symm hac,
          Ne.symm hbz, Ne.symm hcz]
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      have ha : a ∈ K i := mem_Iio.mpr (show a.val < (idx i).val by dsimp [a, idx]; omega)
      have hb : b ∈ K i := mem_Iio.mpr (show b.val < (idx i).val by dsimp [b, idx]; omega)
      have hc : c ∈ K i := mem_Iio.mpr (show c.val < (idx i).val by dsimp [c, idx]; omega)
      have hz : z ∉ K i := fun hm => by
        have h : z < idx i := mem_Iio.mp hm
        change z.val < (idx i).val at h
        dsimp [z, idx] at h
        omega
      have h1 : K i ∩ p = {a} := by ext t; simp [p]; grind
      have h2 : K i ∩ q = q := inter_eq_right.mpr (insert_subset hb (singleton_subset_iff.mpr hc))
      simp [h1, h2, q, hbc]
  let x := perturbedTree F p hroot fit
  let y := perturbedTree F q hroot fit
  obtain ⟨hb, he⟩ := perturbed_data F p q hroot fit
  have hp : p ∈ univ.powersetCard 2 := mem_powersetCard.mpr ⟨subset_univ _, by simp [p, haz]⟩
  have hq : q ∈ univ.powersetCard 2 := mem_powersetCard.mpr ⟨subset_univ _, by simp [q, hbc]⟩
  have hl := (TropicalProjective.distance_le_iff _).1
    (le_refl (tropicalDistance (by omega) x y)) p hp q hq
  change leafDistance x p - leafDistance y p - (leafDistance x q - leafDistance y q) ≤ _ at hl
  rw [he, hact, hF, Nat.cast_add_one] at hl
  rw [hact, hF, Nat.cast_add_one] at hb
  exact ⟨x, y, attained (by positivity) hl hb (stability hn x y)⟩

private theorem coordinate_le_bhv (x y : Tree n) (C : Finset (Fin n)) :
    x.length C - y.length C ≤ bhvDistance x y := by
  apply le_csInf (s := {L | OrthantPath x y L}) (path_exists x y)
  intro L hL
  change OrthantPath x y L at hL
  induction hL with
  | nil => simp
  | @snoc u v t _ _ ih =>
    have hs : u.length C - v.length C ≤ euclideanCost u v := Real.le_sqrt_of_sq_le
      (single_le_sum (f := fun D => (u.length D - v.length D) ^ 2)
        (fun D _ => sq_nonneg _) (mem_univ C))
    linarith

/-- Two centrally rooted four-leaf trees can have identical pairwise leaf distances but
positive extended BHV distance. In the `01|23` orthant their root lengths are `(2,1)` and
`(1,2)`, respectively, and the trees agree on every other clade length. In particular no
finite multiple of tropical distance can bound BHV distance.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, Figure 5 and the discussion
following Theorem 11. -/
theorem root_swap : ∃ x y : Tree 4, CentralRoot x ∧ CentralRoot y ∧
    x.length {0, 1} = 2 ∧ x.length {2, 3} = 1 ∧ y.length {0, 1} = 1 ∧ y.length {2, 3} = 2 ∧
    (∀ C, C ≠ {0, 1} → C ≠ {2, 3} → x.length C = y.length C) ∧
    (∀ p ∈ univ.powersetCard 2, leafDistance x p = leafDistance y p) ∧
    tropicalDistance (by decide) x y = 0 ∧ 0 < bhvDistance x y := by
  let A : Finset (Fin 4) := {0, 1}
  let B : Finset (Fin 4) := {2, 3}
  have hab : A ≠ B := by decide
  obtain ⟨H, hH, hsub⟩ : ∃ H, IsBinaryHierarchy univ H ∧ ({A, B} : Finset _) ⊆ H := by
    apply exists_isBinaryHierarchy_superset univ_nonempty <;> decide
  let mk (P Q : Finset (Fin 4)) (hp : P ∈ H) (hq : Q ∈ H) (hu : P ≠ univ) (hv : Q ≠ univ) :
      Tree 4 := {
    length := fun C => (if C = P then 2 else 0) + (if C = Q then 1 else 0)
    nonneg := fun _ => by positivity
    root_zero := by simp [Ne.symm hu, Ne.symm hv]
    supported := ⟨H, hH, fun C hc => by
      have hp' : C ≠ P := fun he => hc (he ▸ hp)
      have hq' : C ≠ Q := fun he => hc (he ▸ hq)
      simp [hp', hq']⟩ }
  have ha : A ∈ H := hsub (by simp)
  have hb : B ∈ H := hsub (by simp)
  let x := mk A B ha hb (by decide) (by decide)
  let y := mk B A hb ha (by decide) (by decide)
  have hcent (C : Finset (Fin 4)) (hc : 2 < C.card) : C ≠ A ∧ C ≠ B := by
    have ha' : A.card = 2 := by decide
    have hb' : B.card = 2 := by decide
    constructor <;> rintro rfl <;> omega
  have heq (p : Finset (Fin 4)) (hp : p ∈ univ.powersetCard 2) :
      leafDistance x p = leafDistance y p := by
    have ht : ∀ p ∈ univ.powersetCard 2, (A ∩ p).card = 1 ↔ (B ∩ p).card = 1 := by decide
    simp [x, y, mk, leafDistance, sum_add_distrib, ht p hp, add_comm]
  have hle : tropicalDistance (by decide) x y ≤ 0 := by
    apply (TropicalProjective.distance_le_iff _).2
    intro p hp q hq
    simp [heq p hp, heq q hq]
  have hge := (TropicalProjective.distance_le_iff _).1 (le_refl (tropicalDistance (by decide) x y))
    A (by decide) A (by decide)
  have hxA : x.length A = 2 := by simp [x, mk, hab]
  have hxB : x.length B = 1 := by simp [x, mk, hab.symm]
  have hyA : y.length A = 1 := by simp [y, mk, hab]
  have hyB : y.length B = 2 := by simp [y, mk, hab.symm]
  have hrest (C : Finset (Fin 4)) (hA : C ≠ A) (hB : C ≠ B) : x.length C = y.length C := by
    simp [x, y, mk, hA, hB]
  refine ⟨x, y, fun C hc => ?_, fun C hc => ?_, hxA, hxB, hyA, hyB, hrest, heq,
    le_antisymm hle (by simpa using hge), ?_⟩
  · simp [x, mk, (hcent C hc).1, (hcent C hc).2]
  · simp [y, mk, (hcent C hc).1, (hcent C hc).2]
  · have h := coordinate_le_bhv x y A
    rw [hxA, hyA] at h
    linarith

/-- For `n ≥ 4`, the least uniform constant bounding tropical distance by a multiple of
extended BHV distance on all rooted `n`-leaf trees is `√(n+1)`.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, Theorem 11; published
version, *Vietnam Journal of Mathematics*, Theorem 1. -/
theorem optimal_stability_constant (hn : 4 ≤ n) : IsLeast
    {K : ℝ | ∀ x y : Tree n, tropicalDistance (by omega) x y ≤ K * bhvDistance x y}
    (√((n : ℝ) + 1)) := by
  refine ⟨stability hn, ?_⟩
  intro K hK
  obtain ⟨x, y, ht, hb⟩ := stability_attains hn
  have h := hK x y
  rw [ht, hb] at h
  have hp : 0 < (n : ℝ) + 1 := by positivity
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hp)).mp
  simpa only [Real.mul_self_sqrt hp.le] using h

/-- The least uniform constant bounding tropical distance by a multiple of extended BHV
distance between two centrally rooted four-leaf trees is two.

Sources: derived here for the restricted quartet orthants of Monod, Lin, Yoshida and Kang,
arXiv:1805.12400v8, Figure 5, with the metric of Definition 7. -/
theorem optimal_central_quartet_constant : IsLeast
    {K : ℝ | ∀ x y : Tree 4, CentralRoot x → CentralRoot y →
      tropicalDistance (by decide) x y ≤ K * bhvDistance x y} 2 := by
  refine ⟨central_quartet_stability, ?_⟩
  intro K hK
  obtain ⟨x, y, hx, hy, _, _, _, _, _, ht, hb⟩ := central_quartet_attains
  have h := hK x y hx hy
  rw [ht, hb] at h
  linarith

end Phylogenetics.Tropical
