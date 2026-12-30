/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Biology.ComputationalBiology.RootedSPRAgreementForestDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to rSPR DISTANCE

`satDec_polyManyOneRed_rsprDistance`: SAT has a polynomial-time many-one reduction to the decision
problem of the rooted subtree prune and regraft distance between two rooted binary phylogenetic
trees.

For the NP-hardness of the problem: M. Bordewich and C. Semple, *On the computational complexity of
the rooted subtree prune and regraft distance*, Annals of Combinatorics 8 (2005) 409–423,
doi:10.1007/s00026-004-0229-z, Theorem 1.1 and Corollary 2.2 (not read; unverified).
-/

namespace WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-! ### Quartets -/

private theorem quartet_symm {T : UnrootedBinaryTree Y} {x y z w : Y}
    (h : DisplaysQuartet T x y z w) : DisplaysQuartet T z w x y := by
  obtain ⟨A, hA, hx, hy, hz, hw⟩ := h
  exact ⟨Aᶜ, compl_mem_edgeSplits hA, by simpa using hz, by simpa using hw, by simpa using hx,
    by simpa using hy⟩

-- Two splits around the same pair combine, since they are nested.
private theorem quartet_combine {T : UnrootedBinaryTree Y} {x y z w r : Y}
    (h₁ : DisplaysQuartet T x y z r) (h₂ : DisplaysQuartet T x y w r) :
    DisplaysQuartet T x y z w := by
  obtain ⟨A, hA, hx, hy, hz, hr⟩ := h₁
  obtain ⟨B, hB, hx', hy', hw, hr'⟩ := h₂
  rcases compatible_of_mem_edgeSplits hA hB with h | h | h | h
  · exact absurd hx' (Finset.disjoint_left.mp h hx)
  · exact ⟨A, hA, hx, hy, hz, fun hc =>
      Finset.disjoint_left.mp h hc (Finset.mem_compl.mpr hw)⟩
  · exact ⟨B, hB, hx', hy', fun hc =>
      Finset.disjoint_left.mp h (Finset.mem_compl.mpr hz) hc, hw⟩
  · exact absurd (Finset.mem_compl.mpr hr') (Finset.disjoint_left.mp h (Finset.mem_compl.mpr hr))

-- A quartet splits into two triplets seen from `ρ`.
private theorem quartet_cases {T : UnrootedBinaryTree Y} (ρ : Y) {x y z w : Y}
    (h : DisplaysQuartet T x y z w) :
    (DisplaysQuartet T x y z ρ ∧ DisplaysQuartet T x y w ρ) ∨
      (DisplaysQuartet T z w x ρ ∧ DisplaysQuartet T z w y ρ) := by
  obtain ⟨A, hA, hx, hy, hz, hw⟩ := h
  by_cases hr : ρ ∈ A
  · right
    have hA' := compl_mem_edgeSplits hA
    exact ⟨⟨Aᶜ, hA', by simpa, by simpa, by simpa, by simpa⟩,
      ⟨Aᶜ, hA', by simpa, by simpa, by simpa, by simpa⟩⟩
  · exact Or.inl ⟨⟨A, hA, hx, hy, hz, hr⟩, ⟨A, hA, hx, hy, hw, hr⟩⟩

private theorem triplet_iff {ρ : Y} {T T' : UnrootedBinaryTree Y} {L : Finset Y}
    (h : RootedRestrictionsAgree ρ T T' L) {x y z : Y} (hx : x ∈ insert ρ L)
    (hy : y ∈ insert ρ L) (hz : z ∈ insert ρ L) :
    DisplaysQuartet T x y z ρ ↔ DisplaysQuartet T' x y z ρ := by
  by_cases hn : x ≠ y ∧ x ≠ z ∧ x ≠ ρ ∧ y ≠ z ∧ y ≠ ρ ∧ z ≠ ρ
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
    exact h x (Finset.mem_of_mem_insert_of_ne hx h3) y (Finset.mem_of_mem_insert_of_ne hy h5) z
      (Finset.mem_of_mem_insert_of_ne hz h6) (by simp [h1, h2, h3, h4, h5, h6])
  · rw [displaysQuartet_iff_of_not_distinct T hn, displaysQuartet_iff_of_not_distinct T' hn]

private theorem quartet_transfer {ρ : Y} {T T' : UnrootedBinaryTree Y} {L : Finset Y}
    (h : RootedRestrictionsAgree ρ T T' L) {x y z w : Y} (hx : x ∈ insert ρ L)
    (hy : y ∈ insert ρ L) (hz : z ∈ insert ρ L) (hw : w ∈ insert ρ L)
    (hq : DisplaysQuartet T x y z w) : DisplaysQuartet T' x y z w := by
  rcases quartet_cases ρ hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact quartet_combine ((triplet_iff h hx hy hz).mp h1) ((triplet_iff h hx hy hw).mp h2)
  · exact quartet_symm
      (quartet_combine ((triplet_iff h hz hw hx).mp h1) ((triplet_iff h hz hw hy).mp h2))

/-! ### Agreement forests as colorings -/

-- The classes of the coloring `c` form an agreement forest of `T` and `T'`: inside a class the
-- two trees display the same triplets, and distinct classes are separated in both trees.
private structure Forest (ρ : Y) (T T' : UnrootedBinaryTree Y) {κ : Type} (c : Y → κ) : Prop where
  agree : ∀ x y z, c x = c y → c x = c z →
    (DisplaysQuartet T x y z ρ ↔ DisplaysQuartet T' x y z ρ)
  left : ∀ x y z w, c x = c y → c z = c w → c x ≠ c z → DisplaysQuartet T x y z w
  right : ∀ x y z w, c x = c y → c z = c w → c x ≠ c z → DisplaysQuartet T' x y z w

-- One rSPR operation splits at most one class of the forest.
private theorem Forest.step {ρ : Y} {T T' T'' : UnrootedBinaryTree Y} {κ : Type} [DecidableEq κ]
    {c : Y → κ} (h : Forest ρ T T' c) (hs : IsRSPRStep ρ T' T'') :
    ∃ c' : Y → κ × Bool, Forest ρ T T'' c' ∧
      (Finset.univ.image c').card ≤ (Finset.univ.image c).card + 1 := by
  obtain ⟨A, hρ, hA, hA', hc, hi⟩ := hs
  -- the agreement of `T'` and `T''` on each side of the cut
  have side : ∀ x y z w, (x ∈ A ↔ z ∈ A) → (x ∈ A ↔ y ∈ A) → (z ∈ A ↔ w ∈ A) →
      DisplaysQuartet T' x y z w → DisplaysQuartet T'' x y z w := by
    intro x y z w hxz hxy hzw hq
    by_cases hx : x ∈ A
    · have m : ∀ u ∈ A, u ∈ insert ρ (insert ρ A) := fun u hu =>
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
      exact quartet_transfer hi (m _ hx) (m _ (hxy.mp hx)) (m _ (hxz.mp hx))
        (m _ (hzw.mp (hxz.mp hx))) hq
    · have m : ∀ u, u ∉ A → u ∈ insert ρ Aᶜ := fun u hu =>
        Finset.mem_insert_of_mem (Finset.mem_compl.mpr hu)
      exact quartet_transfer hc (m _ hx) (m _ (hxy.not.mp hx)) (m _ (hxz.not.mp hx))
        (m _ (hzw.not.mp (hxz.not.mp hx))) hq
  -- one class split by the cut: the two parts are separated in `T`
  have cut : ∀ x y z w, x ∈ A → y ∈ A → z ∉ A → w ∉ A → c x = c y → c z = c w → c x = c z →
      DisplaysQuartet T x y z w := by
    intro x y z w hx hy hz hw h1 h2 h3
    exact quartet_combine
      ((h.agree x y z h1 h3).mpr ⟨A, hA, hx, hy, hz, hρ⟩)
      ((h.agree x y w h1 (h3.trans h2)).mpr ⟨A, hA, hx, hy, hw, hρ⟩)
  refine ⟨fun y => (c y, decide (y ∈ A)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y z hxy hxz
    simp only [Prod.mk.injEq, decide_eq_decide] at hxy hxz
    rw [h.agree x y z hxy.1 hxz.1]
    by_cases hx : x ∈ A
    · have m : ∀ u ∈ A, u ∈ insert ρ (insert ρ A) := fun u hu =>
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
      exact triplet_iff hi (m _ hx) (m _ (hxy.2.mp hx)) (m _ (hxz.2.mp hx))
    · have m : ∀ u, u ∉ A → u ∈ insert ρ Aᶜ := fun u hu =>
        Finset.mem_insert_of_mem (Finset.mem_compl.mpr hu)
      exact triplet_iff hc (m _ hx) (m _ (hxy.2.not.mp hx)) (m _ (hxz.2.not.mp hx))
  · intro x y z w hxy hzw hne
    simp only [Prod.mk.injEq, decide_eq_decide, ne_eq] at hxy hzw hne
    by_cases hcz : c x = c z
    · have hxz : ¬(x ∈ A ↔ z ∈ A) := fun e => hne ⟨hcz, e⟩
      by_cases hx : x ∈ A
      · have hz : z ∉ A := fun hz => hxz (iff_of_true hx hz)
        exact cut x y z w hx (hxy.2.mp hx) hz (hzw.2.not.mp hz) hxy.1 hzw.1 hcz
      · have hz : z ∈ A := by_contra fun hz => hxz (iff_of_false hx hz)
        exact quartet_symm (cut z w x y hz (hzw.2.mp hz) hx (hxy.2.not.mp hx) hzw.1 hxy.1
          hcz.symm)
    · exact h.left x y z w hxy.1 hzw.1 hcz
  · intro x y z w hxy hzw hne
    simp only [Prod.mk.injEq, decide_eq_decide, ne_eq] at hxy hzw hne
    by_cases hxz : x ∈ A ↔ z ∈ A
    · exact side x y z w hxz hxy.2 hzw.2 (h.right x y z w hxy.1 hzw.1 fun e => hne ⟨e, hxz⟩)
    · by_cases hx : x ∈ A
      · have hz : z ∉ A := fun hz => hxz (iff_of_true hx hz)
        exact ⟨A, hA', hx, hxy.2.mp hx, hz, hzw.2.not.mp hz⟩
      · have hz : z ∈ A := by_contra fun hz => hxz (iff_of_false hx hz)
        exact quartet_symm ⟨A, hA', hz, hzw.2.mp hz, hx, hxy.2.not.mp hx⟩
  · -- counting: all split classes coincide
    have uniq : ∀ a y a' y', a ∈ A → y ∉ A → a' ∈ A → y' ∉ A → c a = c y → c a' = c y' →
        c y = c y' := by
      intro a y a' y' ha hy ha' hy' e e'
      by_contra hne
      obtain ⟨C, hC, h1, h2, h3, h4⟩ := h.right a y a' y' e e' (by rw [e, e']; exact hne)
      rcases compatible_of_mem_edgeSplits hA hC with hd | hd | hd | hd
      · exact Finset.disjoint_left.mp hd ha h1
      · exact Finset.disjoint_left.mp hd ha' (Finset.mem_compl.mpr h3)
      · exact Finset.disjoint_left.mp hd (Finset.mem_compl.mpr hy) h2
      · exact Finset.disjoint_left.mp hd (Finset.mem_compl.mpr hy') (Finset.mem_compl.mpr h4)
    -- so forgetting the side of the cut identifies at most one pair of colors
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : κ × Bool, ∀ y a, y ∉ A → a ∈ A → c a = c y → (c y, false) = p₀ := by
      by_cases hex : ∃ y, y ∉ A ∧ ∃ a ∈ A, c a = c y
      · obtain ⟨y₀, hy₀, a₀, ha₀, e₀⟩ := hex
        exact ⟨(c y₀, false), fun y a hy ha e => by rw [uniq a y a₀ y₀ ha hy ha₀ hy₀ e e₀]⟩
      · exact ⟨(c ρ, false), fun y a hy ha e => absurd ⟨y, hy, a, ha, e⟩ hex⟩
    set s := Finset.univ.image fun y => (c y, decide (y ∈ A)) with hs
    have hinj : Set.InjOn Prod.fst (s.erase p₀ : Set (κ × Bool)) := by
      intro p hp q hq e
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_erase.mp hp
      obtain ⟨hq₁, hq₂⟩ := Finset.mem_erase.mp hq
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hp₂
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hq₂
      dsimp only at e
      by_cases hy : y ∈ A <;> by_cases hz : z ∈ A
      · simp [e, hy, hz]
      · exact absurd (by simpa [hz] using hp₀ z y hz hy e) hq₁
      · exact absurd (by simpa [hy] using hp₀ y z hy hz e.symm) hp₁
      · simp [e, hy, hz]
    have hsub : (s.erase p₀).image Prod.fst ⊆ Finset.univ.image c := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hp)
      exact Finset.mem_image_of_mem c (Finset.mem_univ y)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at h1
    have h2 := Finset.pred_card_le_card_erase (s := s) (a := p₀)
    omega

private theorem edgeSplits_eq_of_iso {T T' : UnrootedBinaryTree Y} (a : Y) (h : T.Iso T') :
    edgeSplits T = edgeSplits T' := by
  rw [← splitSet_eq_edgeSplits T a, ← splitSet_eq_edgeSplits T' a]
  unfold splitSet
  rw [clusterSet_eq_of_iso h a]

-- A tree reached by `k` rSPR operations has an agreement forest with at most `k + 1` classes.
private theorem exists_forest_of_reach {ρ : Y} {k : ℕ} {T T' : UnrootedBinaryTree Y}
    (h : RSPRReachIn ρ k T T') : ∃ (κ : Type) (_ : DecidableEq κ) (c : Y → κ),
      Forest ρ T T' c ∧ (Finset.univ.image c).card ≤ k + 1 := by
  obtain ⟨f, h0, hl, hs⟩ := h
  have key : ∀ i : ℕ, ∀ hi : i ≤ k, ∃ (κ : Type) (_ : DecidableEq κ) (c : Y → κ),
      Forest ρ T (f ⟨i, by omega⟩) c ∧ (Finset.univ.image c).card ≤ i + 1 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨Unit, inferInstance, fun _ => (), ⟨?_, by simp, by simp⟩, ?_⟩
      · intro x y z _ _
        rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, h0]
      · exact Finset.card_le_one_iff_subsingleton_coe.mpr inferInstance
    | succ i ih =>
      intro hi
      obtain ⟨κ, hκ, c, hc, hcard⟩ := ih (by omega)
      obtain ⟨c', hc', hcard'⟩ := hc.step (hs ⟨i, by omega⟩)
      exact ⟨κ × Bool, inferInstance, c', hc', by omega⟩
  obtain ⟨κ, hκ, c, hc, hcard⟩ := key k le_rfl
  refine ⟨κ, hκ, c, ?_, hcard⟩
  have he := edgeSplits_eq_of_iso ρ hl
  have hd : ∀ x y z w, DisplaysQuartet (f (Fin.last k)) x y z w ↔ DisplaysQuartet T' x y z w := by
    intro x y z w
    unfold DisplaysQuartet
    rw [he]
  exact ⟨fun x y z h1 h2 => (hc.agree x y z h1 h2).trans (hd _ _ _ _), hc.left,
    fun x y z w h1 h2 h3 => (hd _ _ _ _).mp (hc.right x y z w h1 h2 h3)⟩

/-! ### Trees given by keys -/

section Keys

variable {Λ : Type} [Fintype Λ] {f g : Λ → ℕ × ℕ} {ρ : Y} {ι : Λ → Y} {T T' : UnrootedBinaryTree Y}

-- `ι` names the taxa other than `ρ`.
private structure Names (ρ : Y) (ι : Λ → Y) : Prop where
  inj : Function.Injective ι
  mem : ∀ y, y ≠ ρ ↔ ∃ x, ι x = y

omit [Fintype Y] [DecidableEq Y] [Fintype Λ] in
private theorem Names.ne (h : Names ρ ι) (x : Λ) : ι x ≠ ρ := (h.mem _).mpr ⟨x, rfl⟩

-- Keys describe a caterpillar of caterpillars: the first key of a leaf gives the place of its
-- small caterpillar on the backbone, and the second key the place inside the small caterpillar.
-- `front` is the part of the tree below a point of the backbone.
private def front (ι : Λ → Y) (f : Λ → ℕ × ℕ) (x : Λ) : Finset Y :=
  (Finset.univ.filter fun y => (f y).1 ≤ (f x).1).image ι

-- The part of the small caterpillar of `x` up to `x`.
private def part (ι : Λ → Y) (f : Λ → ℕ × ℕ) (x : Λ) : Finset Y :=
  (Finset.univ.filter fun y => (f y).1 = (f x).1 ∧ (f y).2 ≤ (f x).2).image ι

-- The tree `T` has the keys `f`: all these parts are sides of its edges.
private def KeyTree (ι : Λ → Y) (f : Λ → ℕ × ℕ) (T : UnrootedBinaryTree Y) : Prop :=
  ∀ x, front ι f x ∈ edgeSplits T ∧ part ι f x ∈ edgeSplits T

-- The triplet `xy|z` of the tree with keys `f`.
private def KeyTriplet (f : Λ → ℕ × ℕ) (x y z : Λ) : Prop :=
  (x = y ∧ x ≠ z) ∨ ((f x).1 < (f z).1 ∧ (f y).1 < (f z).1) ∨
    ((f x).1 = (f y).1 ∧ ((f z).1 ≠ (f x).1 ∨ ((f x).2 < (f z).2 ∧ (f y).2 < (f z).2)))

omit [Fintype Y] in
private theorem mem_front (hι : Names ρ ι) {x y : Λ} : ι y ∈ front ι f x ↔ (f y).1 ≤ (f x).1 := by
  simp [front, hι.inj.eq_iff]

omit [Fintype Y] in
private theorem mem_part (hι : Names ρ ι) {x y : Λ} :
    ι y ∈ part ι f x ↔ (f y).1 = (f x).1 ∧ (f y).2 ≤ (f x).2 := by
  simp [part, hι.inj.eq_iff]

omit [Fintype Y] [Fintype Λ] in
private theorem root_notMem (hι : Names ρ ι) (s : Finset Λ) : ρ ∉ s.image ι := by
  rw [Finset.mem_image]
  rintro ⟨x, -, hx⟩
  exact hι.ne x hx

-- Every choice of keys describes some tree.
private theorem exists_keyTree [Nonempty Λ] (hι : Names ρ ι) (f : Λ → ℕ × ℕ) :
    ∃ T : UnrootedBinaryTree Y, KeyTree ι f T := by
  have hsub : ∀ s : Finset Λ, s.Nonempty →
      (s.image ι).Nonempty ∧ s.image ι ⊆ Finset.univ.erase ρ := fun s hs =>
    ⟨hs.image ι, fun y hy => Finset.mem_erase.mpr
      ⟨fun e => root_notMem hι s (e ▸ hy), Finset.mem_univ y⟩⟩
  have mono : ∀ {p q : Λ → Prop} [DecidablePred p] [DecidablePred q], (∀ y, p y → q y) →
      (Finset.univ.filter p).image ι ⊆ (Finset.univ.filter q).image ι := fun h =>
    Finset.image_subset_image (Finset.monotone_filter_right _ fun y _ => h y)
  have disj : ∀ {p q : Λ → Prop} [DecidablePred p] [DecidablePred q], (∀ y, p y → ¬q y) →
      Disjoint ((Finset.univ.filter p).image ι) ((Finset.univ.filter q).image ι) := fun h =>
    (Finset.disjoint_image hι.inj).mpr (Finset.disjoint_filter.mpr fun y _ => h y)
  have pf : ∀ x y, part ι f x ⊆ front ι f y ∨ Disjoint (part ι f x) (front ι f y) := by
    intro x y
    by_cases h : (f x).1 ≤ (f y).1
    · exact Or.inl (mono fun z hz => hz.1.le.trans h)
    · exact Or.inr (disj fun z hz hz' => h (hz.1 ▸ hz'))
  obtain ⟨H, hH, hF⟩ := exists_isBinaryHierarchy_superset
    (S := (Finset.univ.erase ρ : Finset Y))
    (F := Finset.univ.image (front ι f) ∪ Finset.univ.image (part ι f))
    ((hsub Finset.univ Finset.univ_nonempty).1.mono (hsub Finset.univ Finset.univ_nonempty).2)
    (by
      intro C hC
      rcases Finset.mem_union.mp hC with hC | hC <;> obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
      · exact hsub _ ⟨x, by simp⟩
      · exact hsub _ ⟨x, by simp⟩)
    (by
      intro C hC D hD
      rcases Finset.mem_union.mp hC with hC | hC <;>
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC <;>
        rcases Finset.mem_union.mp hD with hD | hD <;>
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hD
      · rcases le_total (f x).1 (f y).1 with h | h
        · exact Or.inl (mono fun z hz => hz.trans h)
        · exact Or.inr (Or.inl (mono fun z hz => hz.trans h))
      · exact Or.inr ((pf y x).imp_right fun h => h.symm)
      · exact (pf x y).imp_right Or.inr
      · by_cases h : (f x).1 = (f y).1
        · rcases le_total (f x).2 (f y).2 with h' | h'
          · exact Or.inl (mono fun z hz => ⟨hz.1.trans h, hz.2.trans h'⟩)
          · exact Or.inr (Or.inl (mono fun z hz => ⟨hz.1.trans h.symm, hz.2.trans h'⟩))
        · exact Or.inr (Or.inr (disj fun z hz hz' => h (hz.1.symm.trans hz'.1))))
  obtain ⟨T, rfl⟩ := exists_clusterSet_eq ρ H hH
  exact ⟨T, fun x => ⟨mem_edgeSplits_of_mem_clusterSet (hF (by simp)),
    mem_edgeSplits_of_mem_clusterSet (hF (by simp))⟩⟩

-- A tree displays at most one resolution of four taxa.
private theorem quartet_exclusive {x y z r : Y} (h : DisplaysQuartet T x y z r)
    (h' : DisplaysQuartet T x z y r) : False := by
  obtain ⟨A, hA, h1, h2, h3, h4⟩ := h
  obtain ⟨C, hC, h5, h6, h7, h8⟩ := h'
  rcases compatible_of_mem_edgeSplits hA hC with hd | hd | hd | hd
  · exact Finset.disjoint_left.mp hd h1 h5
  · exact Finset.disjoint_left.mp hd h2 (Finset.mem_compl.mpr h7)
  · exact Finset.disjoint_left.mp hd (Finset.mem_compl.mpr h3) h6
  · exact Finset.disjoint_left.mp hd (Finset.mem_compl.mpr h4) (Finset.mem_compl.mpr h8)

-- The keys determine the triplets, since three distinct leaves carry exactly one of them.
private theorem KeyTree.triplet (h : KeyTree ι f T) (hι : Names ρ ι) (hf : Function.Injective f)
    (x y z : Λ) : DisplaysQuartet T (ι x) (ι y) (ι z) ρ ↔ KeyTriplet f x y z := by
  have hback : ∀ x y z, KeyTriplet f x y z → DisplaysQuartet T (ι x) (ι y) (ι z) ρ := by
    rintro x y z (⟨rfl, h'⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hne : ι x ≠ ι z := fun e => h' (hι.inj e)
      exact (displaysQuartet_iff_of_not_distinct T (fun h'' => h''.1 rfl)).mpr
        ⟨hne, hι.ne x, hne, hι.ne x⟩
    · rcases le_total (f x).1 (f y).1 with h' | h'
      · exact ⟨_, (h y).1, (mem_front hι).mpr h', (mem_front hι).mpr le_rfl,
          by rw [mem_front hι]; omega, root_notMem hι _⟩
      · exact ⟨_, (h x).1, (mem_front hι).mpr le_rfl, (mem_front hι).mpr h',
          by rw [mem_front hι]; omega, root_notMem hι _⟩
    · rcases le_total (f x).2 (f y).2 with h' | h'
      · exact ⟨_, (h y).2, (mem_part hι).mpr ⟨h1, h'⟩, (mem_part hι).mpr ⟨rfl, le_rfl⟩,
          by rw [mem_part hι]; omega, root_notMem hι _⟩
      · exact ⟨_, (h x).2, (mem_part hι).mpr ⟨rfl, le_rfl⟩, (mem_part hι).mpr ⟨h1.symm, h'⟩,
          by rw [mem_part hι]; omega, root_notMem hι _⟩
  refine ⟨fun hq => ?_, hback x y z⟩
  obtain ⟨A, hA, h1, h2, h3, h4⟩ := hq
  have hxz : x ≠ z := fun e => h3 (e ▸ h1)
  have hyz : y ≠ z := fun e => h3 (e ▸ h2)
  by_cases hxy : x = y
  · exact Or.inl ⟨hxy, hxz⟩
  have key : ∀ {a b}, a ≠ b → (f a).1 ≠ (f b).1 ∨ (f a).2 ≠ (f b).2 := fun {a b} hab => by
    by_contra! e
    exact hab (hf (Prod.ext e.1 e.2))
  have k1 := key hxy
  have k2 := key hxz
  have k3 := key hyz
  have : KeyTriplet f x y z ∨ KeyTriplet f x z y ∨ KeyTriplet f y z x := by
    unfold KeyTriplet
    omega
  rcases this with h' | h' | h'
  · exact h'
  · exact (quartet_exclusive ⟨A, hA, h1, h2, h3, h4⟩ (hback _ _ _ h')).elim
  · exact (quartet_exclusive ⟨A, hA, h2, h1, h3, h4⟩ (hback _ _ _ h')).elim

-- Distinct keys determine the tree up to isomorphism.
private theorem KeyTree.iso (h : KeyTree ι f T) (h' : KeyTree ι f T') (hι : Names ρ ι)
    (hf : Function.Injective f) : T.Iso T' := by
  refine iso_of_displaysQuartet_iff ρ fun x y z => ?_
  by_cases hd : x ≠ y ∧ x ≠ z ∧ x ≠ ρ ∧ y ≠ z ∧ y ≠ ρ ∧ z ≠ ρ
  · obtain ⟨x, rfl⟩ := (hι.mem x).mp hd.2.2.1
    obtain ⟨y, rfl⟩ := (hι.mem y).mp hd.2.2.2.2.1
    obtain ⟨z, rfl⟩ := (hι.mem z).mp hd.2.2.2.2.2
    rw [h.triplet hι hf, h'.triplet hι hf]
  · rw [displaysQuartet_iff_of_not_distinct T hd, displaysQuartet_iff_of_not_distinct T' hd]

-- `A` is a cluster with one or two leaves of the tree with keys `f`.
private def SmallCluster [DecidableEq Λ] (f : Λ → ℕ × ℕ) (A : Finset Λ) : Prop :=
  (∃ x, A = {x}) ∨ ∃ x x', A = {x, x'} ∧ (f x).1 = (f x').1 ∧ (f x).2 ≤ (f x').2 ∧
    ∀ y, (f y).1 = (f x').1 → (f y).2 ≤ (f x').2 → y = x ∨ y = x'

private theorem SmallCluster.mem_edgeSplits [DecidableEq Λ] (h : KeyTree ι f T) (hι : Names ρ ι)
    {A : Finset Λ} (hA : SmallCluster f A) : A.image ι ∈ edgeSplits T := by
  rcases hA with ⟨x, rfl⟩ | ⟨x, x', rfl, h1, h2, h3⟩
  · refine mem_edgeSplits_of_mem_clusterSet (a := ρ) ?_
    simpa using (isBinaryHierarchy_clusterSet T ρ).2.2.1 (ι x) (by simp [hι.ne x])
  · convert (h x').2 using 1
    rw [part]
    congr 1
    ext y
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨h1, h2⟩
      · exact ⟨rfl, le_rfl⟩
    · exact fun h4 => h3 y h4.1 h4.2

-- Changing the keys of a small cluster only is one rSPR operation.
private theorem isRSPRStep_of_keys [DecidableEq Λ] (h : KeyTree ι f T) (h' : KeyTree ι g T')
    (hι : Names ρ ι) (hf : Function.Injective f) (hg : Function.Injective g) {A : Finset Λ}
    (hA : SmallCluster f A) (hA' : SmallCluster g A) (hfg : ∀ x, x ∉ A → f x = g x) :
    IsRSPRStep ρ T T' := by
  refine ⟨A.image ι, root_notMem hι A, hA.mem_edgeSplits h hι, hA'.mem_edgeSplits h' hι, ?_, ?_⟩
  · intro a ha b hb c hc hn
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨x, rfl⟩ := (hι.mem a).mp hn.1.2.2
    obtain ⟨y, rfl⟩ := (hι.mem b).mp hn.2.1.2
    obtain ⟨z, rfl⟩ := (hι.mem c).mp hn.2.2.1
    have m : ∀ w, ι w ∈ (A.image ι)ᶜ → w ∉ A := fun w hw hwA =>
      Finset.mem_compl.mp hw (Finset.mem_image_of_mem ι hwA)
    rw [h.triplet hι hf, h'.triplet hι hg, KeyTriplet, KeyTriplet, hfg x (m x ha),
      hfg y (m y hb), hfg z (m z hc)]
  · -- there are no three distinct taxa in `A`
    intro a ha b hb c hc hn
    exfalso
    have hc2 : (A.image ι).card ≤ 2 := by
      refine Finset.card_image_le.trans ?_
      rcases hA with ⟨x, rfl⟩ | ⟨x, x', rfl, -⟩
      · simp
      · exact Finset.card_le_two
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := hn
    have hsub : ({a, b, c} : Finset Y) ⊆ A.image ι := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_of_mem_insert_of_ne ha h3
      · exact Finset.mem_of_mem_insert_of_ne hb h5
      · exact Finset.mem_of_mem_insert_of_ne hc h6
    have := Finset.card_le_card hsub
    rw [Finset.card_eq_three.mpr ⟨a, b, c, h1, h2, h4, rfl⟩] at this
    omega

private theorem reach_zero (h : T.Iso T') : RSPRReachIn ρ 0 T T' :=
  ⟨fun _ => T, rfl, h, fun i => i.elim0⟩

private theorem reach_succ {T'' : UnrootedBinaryTree Y} {k : ℕ} (h : IsRSPRStep ρ T T')
    (h' : RSPRReachIn ρ k T' T'') : RSPRReachIn ρ (k + 1) T T'' := by
  obtain ⟨F, h0, hl, hs⟩ := h'
  refine ⟨Fin.cons T F, rfl, ?_, ?_⟩
  · rw [← Fin.succ_last, Fin.cons_succ]
    exact hl
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [h0] using h
    · simpa using hs j

end Keys

/-! ### The leaves of the gadgets and their keys -/

-- The leaves of both trees other than the root: separators `z i`, a pair `a u ·` for each vertex
-- `u` and a pair `b j s ·` for each side `s` of each edge `j`.
private inductive Leaf (Z N M : ℕ)
  | z (i : Fin Z)
  | a (u : Fin N) (p : Bool)
  | b (j : Fin M) (s p : Bool)
  deriving DecidableEq, Fintype

section Gadgets

variable {N M B : ℕ}

-- The number of separators: `2 N + M + 1` blocks of `B`.
private abbrev seps (N M B : ℕ) : ℕ := B * (2 * N + M + 1)

-- Keys in the first tree: the pairs of the edge sides at `u` lie between the two leaves of the
-- pair of `u`, in a small caterpillar behind the block `u` of separators.
private def keyF (B : ℕ) (v : Fin M → Bool → Fin N) : Leaf (seps N M B) N M → ℕ × ℕ
  | .z i => (2 * i + 1, 0)
  | .a u p => (2 * (B * (u + 1)), p.toNat * (2 * M + 1))
  | .b j s p => (2 * (B * (v j s + 1)), 2 * j + 1 + p.toNat)

-- Keys in the second tree: the pairs of the vertices, then for each edge the pairs of its two
-- sides interleaved, each in a small caterpillar behind a later block of separators.
private def keyG (B : ℕ) : Leaf (seps N M B) N M → ℕ × ℕ
  | .z i => (2 * i + 1, 0)
  | .a u p => (2 * (B * (N + u + 1)), p.toNat)
  | .b j s p => (2 * (B * (2 * N + j + 1)), 2 * p.toNat + s.toNat)

-- Keys after the leaves of `S` have moved to their places in the second tree.
private def keyM (B : ℕ) (v : Fin M → Bool → Fin N) (S : Finset (Leaf (seps N M B) N M))
    (x : Leaf (seps N M B) N M) : ℕ × ℕ :=
  if x ∈ S then keyG B x else keyF B v x

variable {v : Fin M → Bool → Fin N} {S : Finset (Leaf (seps N M B) N M)}

private theorem block_eq (hB : 0 < B) {s t : ℕ} :
    2 * (B * (s + 1)) = 2 * (B * (t + 1)) ↔ s = t := by
  constructor
  · intro h
    have := Nat.eq_of_mul_eq_mul_left hB (Nat.eq_of_mul_eq_mul_left (by norm_num) h)
    omega
  · rintro rfl
    rfl

private theorem bool_eq_of_toNat {p q : Bool} (h : p.toNat = q.toNat) : p = q := by
  cases p <;> cases q <;> simp_all

private theorem side_eq (hv : ∀ j, v j false ≠ v j true) {j : Fin M} {s s' : Bool}
    (h : (v j s : ℕ) = v j s') : s = s' := by
  have h' := Fin.ext h
  cases s <;> cases s' <;> first | rfl | exact absurd h' (hv j) | exact absurd h'.symm (hv j)

private theorem keyM_injective (hB : 0 < B) (hv : ∀ j, v j false ≠ v j true) :
    Function.Injective (keyM B v S) := by
  intro x y h
  rcases x with i | ⟨u, p⟩ | ⟨j, s, p⟩ <;> rcases y with i' | ⟨u', p'⟩ | ⟨j', s', p'⟩ <;>
    simp only [keyM, keyF, keyG] at h <;> split_ifs at h <;>
    simp only [Prod.mk.injEq, block_eq hB] at h <;> obtain ⟨h1, h2⟩ := h
  all_goals first
    | rw [show i = i' from Fin.ext (by omega)]
    | (exfalso; have := u.isLt; have := u'.isLt; omega)
    | (exfalso; have := u.isLt; omega)
    | (exfalso; have := u'.isLt; omega)
    | (exfalso; have := (v j s).isLt; omega)
    | (exfalso; have := (v j' s').isLt; omega)
    | rw [show u = u' from Fin.ext (by omega), bool_eq_of_toNat h2]
    | (rw [show u = u' from Fin.ext h1]; cases p <;> cases p' <;> simp at h2 ⊢)
    | (exfalso; have := j'.isLt; cases p <;> cases p' <;> simp at h2 <;> omega)
    | (exfalso; have := j.isLt; cases p <;> cases p' <;> simp at h2 <;> omega)
    | (rw [show j = j' from Fin.ext (by omega)]
       cases p <;> cases p' <;> cases s <;> cases s' <;> simp at h2 ⊢)
    | (obtain rfl : p = p' := by cases p <;> cases p' <;> simp at h2 ⊢ <;> omega
       obtain rfl : j = j' := Fin.ext (by omega)
       rw [side_eq hv h1])

/-! ### From an independent set to a sequence of operations -/

-- The leaf `x` lies in the small caterpillar of the vertex `u` in the first tree.
private def At (v : Fin M → Bool → Fin N) (u : Fin N) : Leaf (seps N M B) N M → Prop
  | .z _ => False
  | .a u' _ => u' = u
  | .b j s _ => v j s = u

-- One leaf for each class of gadget leaves, when the pairs of `I` and `J` are kept together and
-- all other gadget leaves are alone.
private def reps (B : ℕ) (I : Finset (Fin N)) (J : Finset (Fin M × Bool)) :
    Finset (Leaf (seps N M B) N M) :=
  ((Finset.univ.image fun u => .a u false) ∪ Iᶜ.image fun u => .a u true) ∪
    ((Finset.univ.image fun q : Fin M × Bool => .b q.1 q.2 false) ∪
      Jᶜ.image fun q => .b q.1 q.2 true)

variable {I : Finset (Fin N)} {J : Finset (Fin M × Bool)} {σ : Fin M → Bool}

@[simp] private theorem z_mem_reps (i : Fin (seps N M B)) : .z i ∉ reps B I J := by simp [reps]

@[simp] private theorem a_mem_reps {u : Fin N} {p : Bool} :
    .a u p ∈ reps B I J ↔ (p = true → u ∉ I) := by
  cases p <;> simp [reps]

@[simp] private theorem b_mem_reps {j : Fin M} {s p : Bool} :
    .b j s p ∈ reps B I J ↔ (p = true → (j, s) ∉ J) := by
  cases p <;> simp [reps]

-- Each pair kept together saves one class.
private theorem card_reps (I : Finset (Fin N)) (J : Finset (Fin M × Bool)) :
    (reps B I J).card + I.card + J.card = 2 * N + 4 * M := by
  have h1 : Function.Injective fun q : Fin M × Bool => (.b q.1 q.2 false : Leaf (seps N M B) N M) :=
    fun q q' h => by simpa [Prod.ext_iff] using h
  have h2 : Function.Injective fun q : Fin M × Bool => (.b q.1 q.2 true : Leaf (seps N M B) N M) :=
    fun q q' h => by simpa [Prod.ext_iff] using h
  have h3 : Function.Injective fun u : Fin N => (.a u false : Leaf (seps N M B) N M) :=
    fun q q' h => by simpa using h
  have h4 : Function.Injective fun u : Fin N => (.a u true : Leaf (seps N M B) N M) :=
    fun q q' h => by simpa using h
  have hI := Finset.card_compl_add_card I
  have hJ := Finset.card_compl_add_card J
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hI hJ
  rw [reps, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_image_of_injective _ h1,
    Finset.card_image_of_injective _ h2, Finset.card_image_of_injective _ h3,
    Finset.card_image_of_injective _ h4]
  · simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    omega
  all_goals
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_image]
    aesop

-- The moved leaves `S` are closed under the pairs that stay together, and the two leaves of a
-- side that is not chosen move after the pair of the chosen side.
private structure Ready (I : Finset (Fin N)) (σ : Fin M → Bool)
    (S : Finset (Leaf (seps N M B) N M)) : Prop where
  pa : ∀ u ∈ I, (.a u true ∈ S ↔ .a u false ∈ S)
  pb : ∀ j, (.b j (σ j) true ∈ S ↔ .b j (σ j) false ∈ S)
  ord : ∀ j p, .b j (!σ j) p ∈ S → .b j (σ j) false ∈ S

-- The pairs of the chosen sides.
private def chosen (σ : Fin M → Bool) : Finset (Fin M × Bool) := Finset.univ.image fun j => (j, σ j)

@[simp] private theorem mem_chosen {j : Fin M} {s : Bool} : (j, s) ∈ chosen σ ↔ s = σ j := by
  simp [chosen, eq_comm]

private theorem card_chosen : (chosen σ).card = M := by
  rw [chosen, Finset.card_image_of_injective _ fun j j' h => (Prod.ext_iff.mp h).1]
  simp

-- The next class to move.
private structure Move (B : ℕ) (v : Fin M → Bool → Fin N) (I : Finset (Fin N)) (σ : Fin M → Bool)
    (S A : Finset (Leaf (seps N M B) N M)) (r : Leaf (seps N M B) N M) : Prop where
  rep : r ∈ reps B I (chosen σ)
  notMem : r ∉ S
  mem : r ∈ A
  uniq : ∀ x ∈ A, x ∈ reps B I (chosen σ) → x = r
  before : SmallCluster (keyM B v S) A
  after : SmallCluster (keyM B v (S ∪ A)) A
  ready : Ready I σ (S ∪ A)

private theorem move_single {r : Leaf (seps N M B) N M} (h : r ∈ reps B I (chosen σ)) (hr : r ∉ S)
    (hS : Ready I σ (S ∪ {r})) : Move B v I σ S {r} r :=
  ⟨h, hr, Finset.mem_singleton_self r, fun _ hx _ => Finset.mem_singleton.mp hx,
    Or.inl ⟨r, rfl⟩, Or.inl ⟨r, rfl⟩, hS⟩

-- While a class is left to move, one of them is a small cluster both before and after its move.
private theorem exists_move (hB : 0 < B) (hv : ∀ j, v j false ≠ v j true) (hI : ∀ j, v j (σ j) ∉ I)
    (hσ : ∀ j, v j (!σ j) ∉ I → v j (σ j) < v j (!σ j)) (hS : Ready I σ S)
    {r₀ : Leaf (seps N M B) N M} (hr₀ : r₀ ∈ reps B I (chosen σ)) (hr₀S : r₀ ∉ S) :
    ∃ A r, Move B v I σ S A r := by
  classical
  have hne : ∀ b : Bool, (!b) ≠ b := by decide
  have hnot : ∀ {s b : Bool}, s ≠ b → s = !b := by decide
  by_cases h1 : ∃ u, u ∉ I ∧ ∃ y, y ∉ S ∧ At v u y
  · -- the least vertex outside `I` with a leaf still in place, and its lowest leaf
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun u => u ∉ I ∧ ∃ y, y ∉ S ∧ At v u y) id
      (let ⟨u, hu⟩ := h1; ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩)
    obtain ⟨-, huI, y₀, hy₀, hy₀u⟩ := Finset.mem_filter.mp hu
    obtain ⟨y, hy, hlow⟩ := Finset.exists_min_image
      (Finset.univ.filter fun y => y ∉ S ∧ At v u y) (fun y => (keyF B v y).2)
      ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀, hy₀u⟩⟩
    obtain ⟨-, hyS, hyu⟩ := Finset.mem_filter.mp hy
    rcases y with i | ⟨u', p⟩ | ⟨j, s, p⟩
    · exact hyu.elim
    · obtain rfl : u' = u := hyu
      refine ⟨_, _, move_single (r := .a u' p) (by simp [huI]) hyS ⟨?_, ?_, ?_⟩⟩
      · intro w hw
        have : w ≠ u' := fun e => huI (e ▸ hw)
        simpa [this] using hS.pa w hw
      · intro j
        simpa using hS.pb j
      · intro j q
        simpa using hS.ord j q
    · have hyu' : v j s = u := hyu
      by_cases hs : s = σ j
      · -- a chosen pair: everything below it has moved
        have hf : p = false := by
          cases p with
          | false => rfl
          | true =>
            have : (.b j s false : Leaf (seps N M B) N M) ∉ S := fun h =>
              hyS (by rw [hs] at h ⊢; exact (hS.pb j).mpr h)
            have := hlow (.b j s false) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this, hyu⟩)
            simp [keyF] at this
        subst hf
        have ht : (.b j s true : Leaf (seps N M B) N M) ∉ S := fun h =>
          hyS (by rw [hs] at h ⊢; exact (hS.pb j).mp h)
        refine ⟨{.b j s false, .b j s true}, .b j s false, by simp, hyS, by simp, ?_, ?_, ?_, ?_⟩
        · intro x hx hxr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · rfl
          · simp [hs] at hxr
        · refine Or.inr ⟨.b j s false, .b j s true, rfl, ?_, ?_, ?_⟩
          · simp [keyM, hyS, ht, keyF]
          · simp [keyM, hyS, ht, keyF]
          · intro x hx1 hx2
            have hjM := j.isLt
            have hvN := (v j s).isLt
            rcases x with i | ⟨u', q⟩ | ⟨j', s', q⟩
            · simp only [keyM, ht, ite_false, keyF, keyG, ite_self] at hx1
              omega
            · by_cases hm : (.a u' q : Leaf (seps N M B) N M) ∈ S
              · simp only [keyM, ht, hm, ite_false, ite_true, keyF, keyG, block_eq hB] at hx1
                omega
              · simp only [keyM, ht, hm, ite_false, keyF, block_eq hB] at hx1
                have := hlow (.a u' q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm,
                  (Fin.ext hx1).trans hyu'⟩)
                simp only [keyM, ht, hm, ite_false, keyF] at hx2 this
                cases q <;> simp at hx2 this
                omega
            · by_cases hm : (.b j' s' q : Leaf (seps N M B) N M) ∈ S
              · simp only [keyM, ht, hm, ite_false, ite_true, keyF, keyG, block_eq hB] at hx1
                omega
              · simp only [keyM, ht, hm, ite_false, keyF, block_eq hB] at hx1
                have := hlow (.b j' s' q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm,
                  (Fin.ext hx1).trans hyu'⟩)
                simp only [keyM, ht, hm, ite_false, keyF] at hx2 this
                have hjj : j' = j := by
                  apply Fin.ext
                  cases q <;> simp at hx2 this <;> omega
                subst hjj
                rw [side_eq hv hx1]
                cases q <;> simp
        · refine Or.inr ⟨.b j s false, .b j s true, rfl, ?_, ?_, ?_⟩
          · simp [keyM, keyG]
          · simp [keyM, keyG]
          · intro x hx1 _
            rcases x with i | ⟨u', q⟩ | ⟨j', s', q⟩
            · simp only [keyM, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                or_true, ite_true, keyF, keyG, ite_self] at hx1
              omega
            · have := u'.isLt
              have hm : (.b j s true : Leaf (seps N M B) N M) ∈
                S ∪ {.b j s false, .b j s true} := by simp
              simp only [keyM, hm, ite_true, keyF, keyG] at hx1
              split_ifs at hx1 <;> simp only [block_eq hB] at hx1 <;> omega
            · have := (v j' s').isLt
              have hm : (.b j s true : Leaf (seps N M B) N M) ∈
                S ∪ {.b j s false, .b j s true} := by simp
              by_cases hm' : (.b j' s' q : Leaf (seps N M B) N M) ∈
                  S ∪ {.b j s false, .b j s true}
              · simp only [keyM, hm, hm', ite_true, keyG, block_eq hB] at hx1
                have hjj : j' = j := Fin.ext (by omega)
                subst hjj
                by_cases hss : s' = s
                · subst hss
                  cases q <;> simp
                · exfalso
                  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                    Leaf.b.injEq, hss, false_and, and_false, or_false] at hm'
                  rw [hs] at hss hyS
                  rw [hnot hss] at hm'
                  exact hyS (hS.ord _ _ hm')
              · simp only [keyM, hm, hm', ite_true, ite_false, keyF, keyG, block_eq hB] at hx1
                omega
        · subst hs
          refine ⟨?_, ?_, ?_⟩
          · intro w hw
            simpa using hS.pa w hw
          · intro j'
            by_cases e : j' = j
            · subst e; simp
            · simpa [e] using hS.pb j'
          · intro j' q hq
            by_cases e : j' = j
            · subst e; simp
            · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Leaf.b.injEq, e,
                false_and, or_false] at hq ⊢
              exact hS.ord j' q hq
      · -- a leaf of a side that is not chosen: the chosen pair of its edge has moved
        have hs' := hnot hs
        subst hs'
        have hlt : v j (σ j) < u := hyu' ▸ hσ j (hyu' ▸ huI)
        have hcm : (.b j (σ j) false : Leaf (seps N M B) N M) ∈ S := by
          by_contra hc
          have := hmin (v j (σ j)) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hI j, _, hc, rfl⟩)
          exact absurd hlt (not_lt.mpr this)
        refine ⟨_, _, move_single (r := .b j (!σ j) p) (by simp) hyS ⟨?_, ?_, ?_⟩⟩
        · intro w hw
          simpa using hS.pa w hw
        · intro j'
          by_cases e : j' = j
          · subst e
            simpa [(hne _).symm] using hS.pb j'
          · simpa [e] using hS.pb j'
        · intro j' q hq
          by_cases e : j' = j
          · subst e
            exact Finset.mem_union_left _ hcm
          · simp only [Finset.mem_union, Finset.mem_singleton, Leaf.b.injEq, e,
              false_and, or_false] at hq ⊢
            exact hS.ord j' q hq
  · have h1' : ∀ u, u ∉ I → ∀ y, At v u y → y ∈ S := fun u hu y hy =>
      by_contra fun h => h1 ⟨u, hu, y, h, hy⟩
    have hch : ∀ j q, (.b j (σ j) q : Leaf (seps N M B) N M) ∈ S := fun j q =>
      h1' _ (hI j) _ rfl
    by_cases h2 : ∃ j s q, (.b j s q : Leaf (seps N M B) N M) ∉ S
    · obtain ⟨j, s, q, hq⟩ := h2
      have hs : s ≠ σ j := fun e => hq (e ▸ hch j q)
      have hs' := hnot hs
      subst hs'
      refine ⟨_, _, move_single (r := .b j (!σ j) q) (by simp) hq ⟨?_, ?_, ?_⟩⟩
      · intro w hw
        simpa using hS.pa w hw
      · intro j'
        exact iff_of_true (Finset.mem_union_left _ (hch _ _)) (Finset.mem_union_left _ (hch _ _))
      · exact fun j' _ _ => Finset.mem_union_left _ (hch _ _)
    · have hb : ∀ j s q, (.b j s q : Leaf (seps N M B) N M) ∈ S := fun j s q =>
        by_contra fun h => h2 ⟨j, s, q, h⟩
      rcases r₀ with i | ⟨u, p⟩ | ⟨j, s, q⟩
      · exact absurd hr₀ (z_mem_reps i)
      · have huI : u ∈ I := by_contra fun h => hr₀S (h1' u h _ rfl)
        have hp : p = false := by
          cases p with
          | false => rfl
          | true => exact absurd huI (by simpa using hr₀)
        subst hp
        have ht : (.a u true : Leaf (seps N M B) N M) ∉ S := fun h => hr₀S ((hS.pa u huI).mp h)
        have hu := u.isLt
        refine ⟨{.a u false, .a u true}, .a u false, hr₀, hr₀S, by simp, ?_, ?_, ?_, ?_⟩
        · intro x hx hxr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · rfl
          · simp [huI] at hxr
        · refine Or.inr ⟨.a u false, .a u true, rfl, ?_, ?_, ?_⟩
          · simp [keyM, hr₀S, ht, keyF]
          · simp [keyM, hr₀S, ht, keyF]
          · intro x hx1 _
            rcases x with i | ⟨u', q⟩ | ⟨j', s', q⟩
            · simp only [keyM, ht, ite_false, keyF, keyG, ite_self] at hx1
              omega
            · simp only [keyM, ht, ite_false, keyF, keyG] at hx1
              split_ifs at hx1 <;> simp only [block_eq hB] at hx1
              · omega
              · rw [Fin.ext hx1]
                cases q <;> simp
            · simp only [keyM, ht, hb, ite_false, ite_true, keyF, keyG, block_eq hB] at hx1
              omega
        · have hm : (.a u true : Leaf (seps N M B) N M) ∈ S ∪ {.a u false, .a u true} := by simp
          refine Or.inr ⟨.a u false, .a u true, rfl, ?_, ?_, ?_⟩
          · simp [keyM, keyG]
          · simp [keyM, keyG]
          · intro x hx1 _
            rcases x with i | ⟨u', q⟩ | ⟨j', s', q⟩
            · simp only [keyM, hm, ite_true, keyF, keyG, ite_self] at hx1
              omega
            · have := u'.isLt
              simp only [keyM, hm, ite_true, keyF, keyG] at hx1
              split_ifs at hx1 <;> simp only [block_eq hB] at hx1
              · rw [show u' = u from Fin.ext (by omega)]
                cases q <;> simp
              · omega
            · simp only [keyM, hm, Finset.mem_union, hb, true_or, ite_true, keyG, block_eq hB]
                at hx1
              omega
        · refine ⟨?_, ?_, ?_⟩
          · intro w hw
            by_cases e : w = u
            · subst e; simp
            · simpa [e] using hS.pa w hw
          · exact fun j' => iff_of_true (Finset.mem_union_left _ (hb _ _ _))
              (Finset.mem_union_left _ (hb _ _ _))
          · exact fun j' _ _ => Finset.mem_union_left _ (hb _ _ _)
      · exact absurd (hb j s q) hr₀S

private theorem keyM_empty : keyM B v ∅ = keyF B v := by
  funext x
  simp [keyM]

private theorem keyG_injective (hB : 0 < B) (hv : ∀ j, v j false ≠ v j true) :
    Function.Injective (keyG B : Leaf (seps N M B) N M → ℕ × ℕ) := by
  have h : keyM B v Finset.univ = keyG B := by
    funext x
    simp [keyM]
  exact h ▸ keyM_injective hB hv

variable {Y : Type} [Fintype Y] [DecidableEq Y] {ρ : Y} {ι : Leaf (seps N M B) N M → Y}
  {T T' : UnrootedBinaryTree Y}

-- Moving the remaining `n` classes one after the other reaches the second tree.
private theorem reach_of_ready (hB : 0 < B) (hv : ∀ j, v j false ≠ v j true)
    (hI : ∀ j, v j (σ j) ∉ I) (hσ : ∀ j, v j (!σ j) ∉ I → v j (σ j) < v j (!σ j)) (hι : Names ρ ι)
    (hT' : KeyTree ι (keyG B) T') (n : ℕ) :
    ∀ (S : Finset (Leaf (seps N M B) N M)) (T : UnrootedBinaryTree Y), Ready I σ S →
      (reps B I (chosen σ) \ S).card = n → KeyTree ι (keyM B v S) T → RSPRReachIn ρ n T T' := by
  have : Nonempty (Leaf (seps N M B) N M) := ⟨.z ⟨0, Nat.mul_pos hB (by omega)⟩⟩
  induction n with
  | zero =>
    intro S T hS hc hT
    have hsub : reps B I (chosen σ) ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hc)
    have hall : keyM B v S = keyG B := by
      funext x
      rcases x with i | ⟨u, p⟩ | ⟨j, s, p⟩
      · simp [keyM, keyF, keyG]
      · have : (.a u p : Leaf (seps N M B) N M) ∈ S := by
          have h0 : (.a u false : Leaf (seps N M B) N M) ∈ S := hsub (by simp)
          cases p with
          | false => exact h0
          | true =>
            by_cases hu : u ∈ I
            · exact (hS.pa u hu).mpr h0
            · exact hsub (by simp [hu])
        simp [keyM, this]
      · have : (.b j s p : Leaf (seps N M B) N M) ∈ S := by
          have h0 : (.b j s false : Leaf (seps N M B) N M) ∈ S := hsub (by simp)
          cases p with
          | false => exact h0
          | true =>
            by_cases hs : s = σ j
            · subst hs
              exact (hS.pb j).mpr h0
            · exact hsub (by simp [hs])
        simp [keyM, this]
    rw [hall] at hT
    exact reach_zero (hT.iso hT' hι (keyG_injective hB hv))
  | succ n ih =>
    intro S T hS hc hT
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < (reps B I (chosen σ) \ S).card)
    rw [Finset.mem_sdiff] at hr₀
    obtain ⟨A, r, hm⟩ := exists_move hB hv hI hσ hS hr₀.1 hr₀.2
    obtain ⟨T₁, hT₁⟩ := exists_keyTree hι (keyM B v (S ∪ A))
    refine reach_succ (isRSPRStep_of_keys hT hT₁ hι (keyM_injective hB hv) (keyM_injective hB hv)
      hm.before hm.after ?_) (ih _ _ hm.ready ?_ hT₁)
    · intro x hx
      simp [keyM, hx]
    · have he : reps B I (chosen σ) \ (S ∪ A) = (reps B I (chosen σ) \ S).erase r := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, not_or]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨fun e => h3 (e ▸ hm.mem), h1, h2⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h2, h3, fun h4 => h1 (hm.uniq x h4 h2)⟩
      rw [he, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hm.rep, hm.notMem⟩), hc]
      rfl

-- An independent set of `m` vertices gives a sequence of `2 N + 3 M - m` rSPR operations.
private theorem reach_of_independent (hB : 0 < B) (hv : ∀ j, v j false ≠ v j true)
    (hI : ∀ j, ¬(v j false ∈ I ∧ v j true ∈ I)) (hι : Names ρ ι) (hT : KeyTree ι (keyF B v) T)
    (hT' : KeyTree ι (keyG B) T') :
    ∃ n, RSPRReachIn ρ n T T' ∧ n + I.card = 2 * N + 3 * M := by
  let σ : Fin M → Bool := fun j =>
    if v j false ∈ I then true else if v j true ∈ I then false else decide (v j true < v j false)
  have h1 : ∀ j, v j (σ j) ∉ I := by
    intro j
    by_cases h : v j false ∈ I
    · simpa [σ, h] using fun h' => hI j ⟨h, h'⟩
    · by_cases h' : v j true ∈ I
      · simp [σ, h, h']
      · by_cases h'' : v j true < v j false <;> simp [σ, h, h', h'']
  have h2 : ∀ j, v j (!σ j) ∉ I → v j (σ j) < v j (!σ j) := by
    intro j hj
    by_cases h : v j false ∈ I
    · simp [σ, h] at hj
    · by_cases h' : v j true ∈ I
      · simp [σ, h, h'] at hj
      · by_cases h'' : v j true < v j false
        · simp [σ, h, h', h'']
        · simpa [σ, h, h', h''] using lt_of_le_of_ne (not_lt.mp h'') (hv j)
  refine ⟨_, reach_of_ready hB hv h1 h2 hι hT' _ ∅ T ⟨by simp, by simp, by simp⟩ rfl
    (by rwa [keyM_empty]), ?_⟩
  have := card_reps (B := B) I (chosen σ)
  rw [card_chosen] at this
  rw [Finset.sdiff_empty]
  omega

/-! ### From an agreement forest to an independent set -/

-- The tree `T` displays the triplets given by the keys `f`.
private def Triplets {Λ : Type} (ρ : Y) (ι : Λ → Y) (f : Λ → ℕ × ℕ) (T : UnrootedBinaryTree Y) :
    Prop :=
  ∀ x y z, DisplaysQuartet T (ι x) (ι y) (ι z) ρ ↔ KeyTriplet f x y z

private theorem Triplets.separated {Λ : Type} {ι : Λ → Y} {f : Λ → ℕ × ℕ} (h : Triplets ρ ι f T)
    {x y z w : Λ} (hq : DisplaysQuartet T (ι x) (ι y) (ι z) (ι w)) :
    (KeyTriplet f x y z ∧ KeyTriplet f x y w) ∨ (KeyTriplet f z w x ∧ KeyTriplet f z w y) := by
  rcases quartet_cases ρ hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨(h _ _ _).mp h1, (h _ _ _).mp h2⟩
  · exact Or.inr ⟨(h _ _ _).mp h1, (h _ _ _).mp h2⟩

-- The leaf `x` is not a separator.
private def Gad : Leaf (seps N M B) N M → Prop
  | .z _ => False
  | _ => True

private theorem Gad.keyF_fst {x : Leaf (seps N M B) N M} (h : Gad x) :
    ∃ t < N, (keyF B v x).1 = 2 * (B * (t + 1)) := by
  rcases x with i | ⟨u, p⟩ | ⟨j, s, p⟩
  · exact h.elim
  · exact ⟨u, u.isLt, rfl⟩
  · exact ⟨v j s, (v j s).isLt, rfl⟩

private theorem Gad.keyG_fst {x : Leaf (seps N M B) N M} (h : Gad x) :
    ∃ t, N ≤ t ∧ t < 2 * N + M ∧ (keyG B x).1 = 2 * (B * (t + 1)) := by
  rcases x with i | ⟨u, p⟩ | ⟨j, s, p⟩
  · exact h.elim
  · exact ⟨N + u, by omega, by omega, rfl⟩
  · exact ⟨2 * N + j, by omega, by omega, rfl⟩

section Converse

variable {κ : Type} [DecidableEq κ] {c : Y → κ}

omit [DecidableEq Y] in
-- Two separators of one block have the same color when there are fewer colors than separators in
-- a block.
private theorem exists_same_color (hc : (Finset.univ.image c).card < B) {t : ℕ}
    (ht : t < 2 * N + M + 1) : ∃ i i' : Fin (seps N M B),
      B * t ≤ i ∧ i < i' ∧ (i' : ℕ) < B * (t + 1) ∧ c (ι (.z i)) = c (ι (.z i')) := by
  have hb : ∀ k : Fin B, B * t + k < seps N M B := by
    intro k
    have h1 : B * t + k < B * (t + 1) := by
      have := k.isLt
      rw [Nat.mul_succ]
      omega
    exact h1.trans_le (Nat.mul_le_mul_left B (by omega))
  obtain ⟨k, -, k', -, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin B))) (t := Finset.univ.image c)
    (f := fun k => c (ι (.z ⟨B * t + k, hb k⟩))) (by simpa using hc)
    (fun k _ => Finset.mem_image_of_mem c (Finset.mem_univ _))
  have hlt : ∀ k : Fin B, B * t + (k : ℕ) < B * (t + 1) := by
    intro k
    have := k.isLt
    rw [Nat.mul_succ]
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨⟨B * t + k, hb k⟩, ⟨B * t + k', hb k'⟩, by simp, by simpa using h, hlt k', he⟩
  · exact ⟨⟨B * t + k', hb k'⟩, ⟨B * t + k, hb k⟩, by simp, by simpa using h, hlt k, he.symm⟩

variable (hF : Forest ρ T T' c) (hT : Triplets ρ ι (keyF B v) T) (hT' : Triplets ρ ι (keyG B) T')
  (hc : (Finset.univ.image c).card < B)

include hF hT hT' hc

-- A gadget leaf shares its class with no separator and not with the root.
private theorem gadget_ne {x : Leaf (seps N M B) N M} (hx : Gad x) :
    c (ι x) ≠ c ρ ∧ ∀ i, c (ι x) ≠ c (ι (.z i)) := by
  obtain ⟨i, i', h1, h2, h3, he⟩ := exists_same_color (ι := ι) (N := N) (M := M) hc
    (t := N) (by omega)
  obtain ⟨t, ht, hxF⟩ := hx.keyF_fst (v := v)
  obtain ⟨t', ht', -, hxG⟩ := hx.keyG_fst
  have h4 : B * (t + 1) ≤ B * N := Nat.mul_le_mul_left B (by omega)
  have h5 : B * (N + 1) ≤ B * (t' + 1) := Nat.mul_le_mul_left B (by omega)
  have h2' : (i : ℕ) < i' := h2
  have hne : ∀ k, x ≠ .z k := by
    rintro k rfl
    exact hx
  have hii : i ≠ i' := h2.ne
  have hz : ∀ k : Fin (seps N M B), keyF B v (.z k) = (2 * (k : ℕ) + 1, 0) := fun _ => rfl
  have hz' : ∀ k : Fin (seps N M B),
      keyG B (.z k : Leaf (seps N M B) N M) = (2 * (k : ℕ) + 1, 0) := fun _ => rfl
  -- the two separators are not in the class of `x`
  have hnot : c (ι x) ≠ c (ι (.z i)) := by
    intro e
    have h := hF.agree (ι x) (ι (.z i)) (ι (.z i')) e (e.trans he)
    rw [hT, hT'] at h
    simp only [KeyTriplet, hne, hxF, hxG, hz, hz', false_and, false_or] at h
    omega
  have hnoF : ¬KeyTriplet (keyF B v) (.z i) (.z i') x := by
    simp only [KeyTriplet, Leaf.z.injEq, hii, hxF, hz, false_and, false_or]
    omega
  refine ⟨fun e => hnoF ((hT _ _ _).mp (quartet_symm (hF.left (ι x) ρ (ι (.z i)) (ι (.z i'))
    e he hnot))), fun k hk => ?_⟩
  have hki : (k : ℕ) ≠ i := fun e => hnot (Fin.ext e ▸ hk)
  have hki' : (k : ℕ) ≠ i' := fun e => hnot (hk.trans (Fin.ext e ▸ he.symm))
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · -- the separator is below the two: use the second tree
    have h := hT'.separated (hF.right (ι x) (ι (.z k)) (ι (.z i)) (ι (.z i')) hk he hnot)
    simp only [KeyTriplet, hne, Leaf.z.injEq, hii, hxG, hz', false_and, false_or] at h
    omega
  · have h := hT.separated (hF.left (ι x) (ι (.z k)) (ι (.z i)) (ι (.z i')) hk he hnot)
    simp only [KeyTriplet, hne, Leaf.z.injEq, hii, hxF, hz, false_and, false_or] at h
    omega

-- Two gadget leaves in one class lie in the same small caterpillar in both trees.
private theorem gadget_same {x y : Leaf (seps N M B) N M} (hx : Gad x) (hy : Gad y)
    (hxy : c (ι x) = c (ι y)) :
    (keyF B v x).1 = (keyF B v y).1 ∧ (keyG B x).1 = (keyG B y).1 := by
  -- a class reaching from one block to a later one crosses the separators in between
  have cross : ∀ (K : Leaf (seps N M B) N M → ℕ × ℕ), (∀ k, K (.z k) = (2 * (k : ℕ) + 1, 0)) →
      (∀ x y z w, c (ι x) = c (ι y) → c (ι z) = c (ι w) → c (ι x) ≠ c (ι z) →
        (KeyTriplet K x y z ∧ KeyTriplet K x y w) ∨ (KeyTriplet K z w x ∧ KeyTriplet K z w y)) →
      ∀ {x y}, Gad x → c (ι x) = c (ι y) → ∀ {s t}, t < 2 * N + M + 1 →
        (K x).1 = 2 * (B * (s + 1)) → (K y).1 = 2 * (B * (t + 1)) → ¬s < t := by
    intro K hz hsep x y hx hxy s t ht hs' ht' hst
    obtain ⟨i, i', h1, h2, h3, he⟩ := exists_same_color (ι := ι) (N := N) (M := M) hc
      (t := s + 1) (by omega)
    have h2' : (i : ℕ) < i' := h2
    have h4 : B * (s + 1 + 1) ≤ B * (t + 1) := Nat.mul_le_mul_left B (by omega)
    have hne : x ≠ y := by
      rintro rfl
      omega
    have h := hsep x y (.z i) (.z i') hxy he ((gadget_ne hF hT hT' hc hx).2 i)
    simp only [KeyTriplet, hne, Leaf.z.injEq, h2.ne, hz, hs', ht', false_and, false_or] at h
    omega
  have hsF : ∀ x y z w, c (ι x) = c (ι y) → c (ι z) = c (ι w) → c (ι x) ≠ c (ι z) →
      (KeyTriplet (keyF B v) x y z ∧ KeyTriplet (keyF B v) x y w) ∨
        (KeyTriplet (keyF B v) z w x ∧ KeyTriplet (keyF B v) z w y) :=
    fun x y z w h1 h2 h3 => hT.separated (hF.left _ _ _ _ h1 h2 h3)
  have hsG : ∀ x y z w, c (ι x) = c (ι y) → c (ι z) = c (ι w) → c (ι x) ≠ c (ι z) →
      (KeyTriplet (keyG B) x y z ∧ KeyTriplet (keyG B) x y w) ∨
        (KeyTriplet (keyG B) z w x ∧ KeyTriplet (keyG B) z w y) :=
    fun x y z w h1 h2 h3 => hT'.separated (hF.right _ _ _ _ h1 h2 h3)
  constructor
  · obtain ⟨s, hs, es⟩ := hx.keyF_fst (v := v)
    obtain ⟨t, ht, et⟩ := hy.keyF_fst (v := v)
    have h1 := cross _ (fun _ => rfl) hsF hx hxy (by omega) es et
    have h2 := cross _ (fun _ => rfl) hsF hy hxy.symm (by omega) et es
    rw [es, et, show s = t by omega]
  · obtain ⟨s, -, hs, es⟩ := hx.keyG_fst
    obtain ⟨t, -, ht, et⟩ := hy.keyG_fst
    have h1 := cross _ (fun _ => rfl) hsG hx hxy (by omega) es et
    have h2 := cross _ (fun _ => rfl) hsG hy hxy.symm (by omega) et es
    rw [es, et, show s = t by omega]

-- An agreement forest with at most `2 N + 3 M + 1 - k` classes gives an independent set of `k`
-- vertices.
private theorem exists_independent (hB : 0 < B) (hv : ∀ j, v j false ≠ v j true) {k : ℕ}
    (hk : (Finset.univ.image c).card + k ≤ 2 * N + 3 * M + 1) :
    ∃ I : Finset (Fin N), k ≤ I.card ∧ ∀ j, ¬(v j false ∈ I ∧ v j true ∈ I) := by
  classical
  let I₀ : Finset (Fin N) := Finset.univ.filter fun u => c (ι (.a u false)) = c (ι (.a u true))
  let J₀ : Finset (Fin M × Bool) := Finset.univ.filter fun q =>
    c (ι (.b q.1 q.2 false)) = c (ι (.b q.1 q.2 true))
  have gad : ∀ {x : Leaf (seps N M B) N M}, x ∈ reps B I₀ J₀ → Gad x := by
    rintro (i | ⟨u, p⟩ | ⟨j, s, p⟩) hx
    · exact absurd hx (z_mem_reps i)
    · trivial
    · trivial
  -- the representatives have distinct colors, none of which is the color of the root
  have hinj : Set.InjOn (fun x => c (ι x)) (reps B I₀ J₀ : Set (Leaf (seps N M B) N M)) := by
    intro x hx y hy hxy
    dsimp only at hxy
    obtain ⟨h1, h2⟩ := gadget_same hF hT hT' hc (gad hx) (gad hy) hxy
    rcases x with i | ⟨u, p⟩ | ⟨j, s, p⟩
    · exact absurd hx (z_mem_reps i)
    · rcases y with i | ⟨u', p'⟩ | ⟨j', s', p'⟩
      · exact absurd hy (z_mem_reps i)
      · simp only [keyF, block_eq hB] at h1
        obtain rfl : u = u' := Fin.ext h1
        have hx' := a_mem_reps.mp hx
        have hy' := a_mem_reps.mp hy
        cases p <;> cases p'
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hxy⟩) (hy' rfl)
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hxy.symm⟩) (hx' rfl)
        · rfl
      · simp only [keyG, block_eq hB] at h2
        omega
    · rcases y with i | ⟨u', p'⟩ | ⟨j', s', p'⟩
      · exact absurd hy (z_mem_reps i)
      · simp only [keyG, block_eq hB] at h2
        omega
      · simp only [keyG, block_eq hB] at h2
        obtain rfl : j = j' := Fin.ext (by omega)
        simp only [keyF, block_eq hB] at h1
        obtain rfl := side_eq hv h1
        have hx' := b_mem_reps.mp hx
        have hy' := b_mem_reps.mp hy
        cases p <;> cases p'
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, s), hxy⟩) (hy' rfl)
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, s), hxy.symm⟩) (hx' rfl)
        · rfl
  have hcard : (reps B I₀ J₀).card + 1 ≤ (Finset.univ.image c).card := by
    have hnot : c ρ ∉ (reps B I₀ J₀).image fun x => c (ι x) := by
      rw [Finset.mem_image]
      rintro ⟨x, hx, e⟩
      exact (gadget_ne hF hT hT' hc (gad hx)).1 e
    rw [← Finset.card_image_of_injOn hinj, ← Finset.card_insert_of_notMem hnot]
    refine Finset.card_le_card (Finset.insert_subset (Finset.mem_image_of_mem c
      (Finset.mem_univ ρ)) fun q hq => ?_)
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image_of_mem c (Finset.mem_univ _)
  have hreps := card_reps (B := B) I₀ J₀
  -- the edges with both ends in `I₀` keep neither of their pairs
  let bad : Finset (Fin M) := Finset.univ.filter fun j => v j false ∈ I₀ ∧ v j true ∈ I₀
  have hJ1 : ∀ j s, (j, s) ∈ J₀ → v j s ∉ I₀ := by
    intro j s h1 h2
    have e1 : c (ι (.b j s false)) = c (ι (.b j s true)) := (Finset.mem_filter.mp h1).2
    have e2 : c (ι (.a (v j s) false)) = c (ι (.a (v j s) true)) := (Finset.mem_filter.mp h2).2
    have hne : c (ι (.a (v j s) false)) ≠ c (ι (.b j s false)) := by
      intro e
      have := (gadget_same hF hT hT' hc (x := .a (v j s) false) (y := .b j s false) trivial
        trivial e).2
      simp only [keyG, block_eq hB] at this
      have := (v j s).isLt
      omega
    have hj := j.isLt
    rcases hT.separated (hF.left _ _ _ _ e2 e1 hne) with ⟨h, -⟩ | ⟨h, -⟩
    · simp [KeyTriplet, keyF] at h
      omega
    · simp [KeyTriplet, keyF] at h
  have hJ2 : ∀ j, (j, false) ∈ J₀ → (j, true) ∈ J₀ → False := by
    intro j h1 h2
    have e1 : c (ι (.b j false false)) = c (ι (.b j false true)) := (Finset.mem_filter.mp h1).2
    have e2 : c (ι (.b j true false)) = c (ι (.b j true true)) := (Finset.mem_filter.mp h2).2
    have hne : c (ι (.b j false false)) ≠ c (ι (.b j true false)) := by
      intro e
      have := (gadget_same hF hT hT' hc (x := .b j false false) (y := .b j true false) trivial
        trivial e).1
      simp only [keyF, block_eq hB] at this
      exact hv j (Fin.ext this)
    rcases hT'.separated (hF.right _ _ _ _ e1 e2 hne) with ⟨h, -⟩ | ⟨h, h'⟩
    · simp [KeyTriplet, keyG] at h
    · simp [KeyTriplet, keyG] at h'
  have hJcard : J₀.card + bad.card ≤ M := by
    have hinjJ : Set.InjOn Prod.fst (J₀ : Set (Fin M × Bool)) := by
      rintro ⟨j, s⟩ h1 ⟨j', s'⟩ h2 (rfl : j = j')
      cases s <;> cases s'
      · rfl
      · exact (hJ2 j h1 h2).elim
      · exact (hJ2 j h2 h1).elim
      · rfl
    have hdis : Disjoint (J₀.image Prod.fst) bad := by
      rw [Finset.disjoint_left]
      rintro j hj hb
      obtain ⟨⟨j', s⟩, hq, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨-, b1, b2⟩ := Finset.mem_filter.mp hb
      cases s
      · exact hJ1 _ _ hq b1
      · exact hJ1 _ _ hq b2
    rw [← Finset.card_image_of_injOn hinjJ, ← Finset.card_union_of_disjoint hdis]
    simpa using Finset.card_le_univ (J₀.image Prod.fst ∪ bad)
  refine ⟨I₀ \ bad.image fun j => v j false, ?_, ?_⟩
  · have h1 := Finset.le_card_sdiff (bad.image fun j => v j false) I₀
    have h2 : (bad.image fun j => v j false).card ≤ bad.card := Finset.card_image_le
    omega
  · rintro j ⟨h1, h2⟩
    rw [Finset.mem_sdiff] at h1 h2
    exact h1.2 (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1.1, h2.1⟩,
      rfl⟩)

end Converse

-- The tree with keys `keyF` is within `K` rSPR operations of the tree with keys `keyG` exactly
-- when the graph with edges `v` has an independent set of `k` vertices, where `K + k = 2 N + 3 M`.
private theorem rsprDist_le_iff (hv : ∀ j, v j false ≠ v j true) (hι : Names ρ ι)
    (hT : KeyTree ι (keyF B v) T) (hT' : KeyTree ι (keyG B) T') {K k : ℕ}
    (hK : K + k = 2 * N + 3 * M) (hB : K + 1 < B) :
    rsprDist ρ T T' ≤ K ↔
      ∃ I : Finset (Fin N), k ≤ I.card ∧ ∀ j, ¬(v j false ∈ I ∧ v j true ∈ I) := by
  constructor
  · intro h
    have hne : {n | RSPRReachIn ρ n T T'}.Nonempty := by
      obtain ⟨n, hn, -⟩ := reach_of_independent (I := ∅) (by omega) hv (by simp) hι hT hT'
      exact ⟨n, hn⟩
    obtain ⟨κ, hκ, c, hF, hc⟩ := exists_forest_of_reach (Nat.sInf_mem hne)
    change (Finset.univ.image c).card ≤ rsprDist ρ T T' + 1 at hc
    have hf : Function.Injective (keyF B v) := keyM_empty (v := v) ▸ keyM_injective (by omega) hv
    exact exists_independent hF (hT.triplet hι hf) (hT'.triplet hι (keyG_injective (by omega) hv))
      (by omega) (by omega) hv (by omega)
  · rintro ⟨I, hI, hind⟩
    obtain ⟨n, hn, he⟩ := reach_of_independent (by omega) hv hind hι hT hT'
    exact (Nat.sInf_le hn).trans (by omega)

end Gadgets

/-! ### Binary trees with named vertices -/

-- Rooted binary trees whose vertices carry numbers.
private inductive NTree
  | leaf (x : ℕ)
  | node (w : ℕ) (l r : NTree)

namespace NTree

-- The number of the root.
private def top : NTree → ℕ
  | leaf x => x
  | node w _ _ => w

-- The numbers of all vertices, children before parents.
private def nodes : NTree → List ℕ
  | leaf x => [x]
  | node w l r => l.nodes ++ r.nodes ++ [w]

-- The numbers of the interior vertices.
private def inner : NTree → List ℕ
  | leaf _ => []
  | node w l r => l.inner ++ r.inner ++ [w]

-- The edges, each written as child and parent.
private def edges : NTree → List (ℕ × ℕ)
  | leaf _ => []
  | node w l r => (l.top, w) :: (r.top, w) :: (l.edges ++ r.edges)

-- The subtrees.
private def subs : NTree → List NTree
  | leaf x => [leaf x]
  | node w l r => node w l r :: (l.subs ++ r.subs)

private theorem top_mem (t : NTree) : t.top ∈ t.nodes := by
  cases t <;> simp [top, nodes]

private theorem self_mem_subs (t : NTree) : t ∈ t.subs := by
  cases t <;> simp [subs]

private theorem edges_fst (t : NTree) : (t.edges.map Prod.fst ++ [t.top]).Perm t.nodes := by
  induction t with
  | leaf x => simp [edges, top, nodes]
  | node w l r hl hr =>
    change (l.top :: r.top :: (l.edges ++ r.edges).map Prod.fst ++ [w]).Perm
      (l.nodes ++ r.nodes ++ [w])
    refine List.Perm.append_right _ ?_
    refine List.Perm.trans ?_ (hl.append hr)
    rw [List.perm_iff_count]
    intro a
    simp only [List.map_append, List.count_cons, List.count_append, List.count_nil]
    omega

private theorem edges_snd (t : NTree) : (t.edges.map Prod.snd).Perm (t.inner ++ t.inner) := by
  induction t with
  | leaf x => simp [edges, inner]
  | node w l r hl hr =>
    rw [List.perm_iff_count] at hl hr ⊢
    intro a
    have h1 := hl a
    have h2 := hr a
    simp only [edges, inner, List.map_cons, List.map_append, List.count_cons, List.count_append,
      List.count_nil] at h1 h2 ⊢
    omega

private theorem edges_order (t : NTree) : ∀ e ∈ t.edges, [e.1, e.2].Sublist t.nodes := by
  induction t with
  | leaf x => simp [edges]
  | node w l r hl hr =>
    intro e he
    simp only [edges, List.mem_cons, List.mem_append] at he
    have key : ∀ x ∈ l.nodes ++ r.nodes, [x, w].Sublist (l.nodes ++ r.nodes ++ [w]) := fun x hx =>
      (List.singleton_sublist.mpr hx).append (List.Sublist.refl [w])
    rcases he with rfl | rfl | he | he
    · exact key _ (List.mem_append_left _ l.top_mem)
    · exact key _ (List.mem_append_right _ r.top_mem)
    · exact ((hl e he).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    · exact ((hr e he).trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)

private theorem edges_mem (t : NTree) : ∀ e ∈ t.edges, e.1 ∈ t.nodes ∧ e.2 ∈ t.nodes := fun e he =>
  ⟨(t.edges_order e he).subset (by simp), (t.edges_order e he).subset (by simp)⟩

private theorem subs_nodes (t : NTree) : ∀ s ∈ t.subs, s.nodes ⊆ t.nodes := by
  induction t with
  | leaf x => simp [subs]
  | node w l r hl hr =>
    intro s hs
    simp only [subs, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact List.Subset.refl _
    · exact fun x hx => List.mem_append_left _ (List.mem_append_left _ (hl s hs hx))
    · exact fun x hx => List.mem_append_left _ (List.mem_append_right _ (hr s hs hx))

private theorem eq_of_top_mem (t : NTree) (hn : t.nodes.Nodup) :
    ∀ s ∈ t.subs, t.top ∈ s.nodes → s = t := by
  cases t with
  | leaf x => simp [subs]
  | node w l r =>
    intro s hs h
    simp only [subs, List.mem_cons, List.mem_append] at hs
    have hw := (List.nodup_append.mp hn).2.2
    rcases hs with rfl | hs | hs
    · rfl
    · exact absurd rfl (hw w (List.mem_append_left _ (l.subs_nodes s hs h)) w (by simp))
    · exact absurd rfl (hw w (List.mem_append_right _ (r.subs_nodes s hs h)) w (by simp))

private theorem subs_spec_child {w : ℕ} {q o s : NTree} {E : List (ℕ × ℕ)}
    (hE : ∀ e, e ∈ E ↔ e = (q.top, w) ∨ e = (o.top, w) ∨ e ∈ q.edges ∨ e ∈ o.edges)
    (hq : q.nodes.Nodup) (hd : ∀ x ∈ q.nodes, x ∉ o.nodes) (hw : w ∉ q.nodes) (hs : s ∈ q.subs)
    (h1 : ∀ e ∈ q.edges, (e.1 ∈ s.nodes → e.2 ∈ s.nodes ∨ e.1 = s.top) ∧
      (e.2 ∈ s.nodes → e.1 ∈ s.nodes))
    (h2 : s = q ∨ ∃ p, p ∉ s.nodes ∧ (s.top, p) ∈ q.edges) :
    (∀ e ∈ E, (e.1 ∈ s.nodes → e.2 ∈ s.nodes ∨ e.1 = s.top) ∧ (e.2 ∈ s.nodes → e.1 ∈ s.nodes)) ∧
      ∃ p, p ∉ s.nodes ∧ (s.top, p) ∈ E := by
  have hsub := q.subs_nodes s hs
  refine ⟨fun e he => ?_, ?_⟩
  · rcases (hE e).mp he with rfl | rfl | he | he
    · exact ⟨fun h => Or.inr (by rw [q.eq_of_top_mem hq s hs h]), fun h => absurd (hsub h) hw⟩
    · exact ⟨fun h => absurd o.top_mem (hd _ (hsub h)), fun h => absurd (hsub h) hw⟩
    · exact h1 e he
    · obtain ⟨h3, h4⟩ := o.edges_mem e he
      exact ⟨fun h => absurd h3 (hd _ (hsub h)), fun h => absurd h4 (hd _ (hsub h))⟩
  · rcases h2 with rfl | ⟨p, hp, hpe⟩
    · exact ⟨w, hw, (hE _).mpr (Or.inl rfl)⟩
    · exact ⟨p, hp, (hE _).mpr (Or.inr (Or.inr (Or.inl hpe)))⟩

-- A subtree is joined to the rest of the tree by the edge above its root only.
private theorem subs_spec (t : NTree) (hn : t.nodes.Nodup) : ∀ s ∈ t.subs,
    (∀ e ∈ t.edges, (e.1 ∈ s.nodes → e.2 ∈ s.nodes ∨ e.1 = s.top) ∧
      (e.2 ∈ s.nodes → e.1 ∈ s.nodes)) ∧
    (s = t ∨ ∃ p, p ∉ s.nodes ∧ (s.top, p) ∈ t.edges) := by
  induction t with
  | leaf x => simp [subs, edges]
  | node w l r hl hr =>
    obtain ⟨hlr, -, hw⟩ := List.nodup_append.mp hn
    obtain ⟨hnl, hnr, hd⟩ := List.nodup_append.mp hlr
    have hwl : w ∉ l.nodes := fun h => hw w (List.mem_append_left _ h) w (by simp) rfl
    have hwr : w ∉ r.nodes := fun h => hw w (List.mem_append_right _ h) w (by simp) rfl
    intro s hs
    simp only [subs, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact ⟨fun e he => ⟨fun _ => Or.inl (edges_mem _ e he).2, fun _ => (edges_mem _ e he).1⟩,
        Or.inl rfl⟩
    · obtain ⟨h1, h2⟩ := hl hnl s hs
      obtain ⟨h3, h4⟩ := subs_spec_child (w := w) (o := r) (E := (node w l r).edges)
        (fun e => by simp [edges]) hnl (fun x hx hx' => hd x hx x hx' rfl) hwl hs h1 h2
      exact ⟨h3, Or.inr h4⟩
    · obtain ⟨h1, h2⟩ := hr hnr s hs
      obtain ⟨h3, h4⟩ := subs_spec_child (w := w) (o := l) (E := (node w l r).edges)
        (fun e => by simp [edges]; tauto) hnr (fun x hx hx' => hd x hx' x hx rfl) hwr hs h1 h2
      exact ⟨h3, Or.inr h4⟩

end NTree

/-! ### Oriented edge lists -/

private theorem idxOf_lt_of_sublist {L : List ℕ} (hL : L.Nodup) {a b : ℕ} (h : [a, b].Sublist L) :
    L.idxOf a < L.idxOf b := by
  have hp : L.Pairwise fun a b => L.idxOf a < L.idxOf b := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hL.idxOf_getElem i hi, hL.idxOf_getElem j hj]
    exact hij
  simpa using hp.sublist h

-- `E` lists the edges of a tree on `Fin n` with root `m`, each as child and parent, and `L`
-- lists the vertices other than the root, children before parents.
private structure Oriented (n m : ℕ) (E : List (ℕ × ℕ)) (L : List ℕ) : Prop where
  perm : (L ++ [m]).Perm (List.range n)
  fst : (E.map Prod.fst).Perm L
  order : ∀ e ∈ E, [e.1, e.2].Sublist (L ++ [m])

namespace Oriented

variable {n m : ℕ} {E : List (ℕ × ℕ)} {L : List ℕ} (h : Oriented n m E L)

include h

private theorem nodup : (L ++ [m]).Nodup := h.perm.nodup_iff.mpr List.nodup_range

private theorem mem_iff (v : ℕ) : v ∈ L ++ [m] ↔ v < n := by rw [h.perm.mem_iff, List.mem_range]

private theorem lt_of_mem {e : ℕ × ℕ} (he : e ∈ E) : e.1 < n ∧ e.2 < n :=
  ⟨(h.mem_iff _).mp ((h.order e he).subset (by simp)),
    (h.mem_iff _).mp ((h.order e he).subset (by simp))⟩

private theorem idx_lt {e : ℕ × ℕ} (he : e ∈ E) : (L ++ [m]).idxOf e.1 < (L ++ [m]).idxOf e.2 :=
  idxOf_lt_of_sublist h.nodup (h.order e he)

private theorem nodup_fst : (E.map Prod.fst).Nodup :=
  h.fst.nodup_iff.mpr (List.nodup_append.mp h.nodup).1

private theorem simple : E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := by
  refine ⟨h.nodup_fst.of_map, fun e he => ⟨(h.lt_of_mem he).1, (h.lt_of_mem he).2, fun e' => ?_,
    fun he' => ?_⟩⟩
  · have := h.idx_lt he
    rw [e'] at this
    exact lt_irrefl _ this
  · have h1 := h.idx_lt he
    have h2 := h.idx_lt he'
    dsimp only at h2
    omega

private theorem adj_iff {ls : List ℕ} (u v : Fin n) :
    (graph (n, E, ls)).Adj u v ↔ ((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E := by
  change (SimpleGraph.fromRel fun i j : Fin n => ((i : ℕ), (j : ℕ)) ∈ E).Adj u v ↔ _
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h' => h'.2, fun h' => ⟨?_, h'⟩⟩
  rintro rfl
  rcases h' with h' | h' <;> exact (h.simple.2 _ h').2.2.1 rfl

private theorem degree_eq {ls : List ℕ} (v : Fin n) :
    (graph (n, E, ls)).degree v =
      (E.map Prod.fst).count (v : ℕ) + (E.map Prod.snd).count (v : ℕ) := by
  let P := (E.filter fun e => e.1 = (v : ℕ)).map Prod.snd
  let C := (E.filter fun e => e.2 = (v : ℕ)).map Prod.fst
  have hmP : ∀ u, u ∈ P ↔ ((v : ℕ), u) ∈ E := by
    intro u
    simp only [P, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h1, rfl⟩, rfl⟩
      exact h1
    · exact fun h1 => ⟨_, ⟨h1, rfl⟩, rfl⟩
  have hmC : ∀ u, u ∈ C ↔ (u, (v : ℕ)) ∈ E := by
    intro u
    simp only [C, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h1, rfl⟩, rfl⟩
      exact h1
    · exact fun h1 => ⟨_, ⟨h1, rfl⟩, rfl⟩
  have hnd : (P ++ C).Nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · refine List.Nodup.map_on ?_ (h.simple.1.filter _)
      rintro ⟨a, b⟩ h1 ⟨a', b'⟩ h2 (rfl : b = b')
      simp only [List.mem_filter, decide_eq_true_eq] at h1 h2
      rw [h1.2, h2.2]
    · exact h.nodup_fst.sublist (List.filter_sublist.map _)
    · rintro a ha b hb rfl
      exact (h.simple.2 _ ((hmP a).mp ha)).2.2.2 ((hmC a).mp hb)
  have he : ((graph (n, E, ls)).neighborFinset v).map Fin.valEmbedding = (P ++ C).toFinset := by
    ext u
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, List.mem_toFinset, List.mem_append,
      hmP, hmC, h.adj_iff, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨w, h1, rfl⟩
      exact h1
    · intro h1
      have hu : u < n := by
        rcases h1 with h1 | h1
        · exact (h.lt_of_mem h1).2
        · exact (h.lt_of_mem h1).1
      exact ⟨⟨u, hu⟩, h1, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding, he,
    List.toFinset_card_of_nodup hnd, List.length_append]
  simp only [P, C, List.length_map, List.count_eq_countP, List.countP_map,
    ← List.countP_eq_length_filter]
  rfl

private theorem connected {ls : List ℕ} : (graph (n, E, ls)).Connected := by
  have hm : m < n := (h.mem_iff m).mp (by simp)
  have key : ∀ (k : ℕ) (v : Fin n), n - (L ++ [m]).idxOf (v : ℕ) = k →
      (graph (n, E, ls)).Reachable v ⟨m, hm⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hk
      by_cases hv : (v : ℕ) = m
      · rw [show v = ⟨m, hm⟩ from Fin.ext hv]
      · have hvL : (v : ℕ) ∈ L := by
          have := (h.mem_iff v).mpr v.isLt
          simpa [hv] using this
        obtain ⟨e, he, hev⟩ := List.mem_map.mp (h.fst.mem_iff.mpr hvL)
        have hlt := h.idx_lt he
        have hp := (h.lt_of_mem he).2
        have hlen : (L ++ [m]).length = n := by simpa using h.perm.length_eq
        have hidx : (L ++ [m]).idxOf e.2 < n := hlen ▸ List.idxOf_lt_length_of_mem
          ((h.mem_iff _).mpr hp)
        have hadj : (graph (n, E, ls)).Adj v ⟨e.2, hp⟩ :=
          (h.adj_iff _ _).mpr (Or.inl (by rw [← hev]; exact he))
        rw [hev] at hlt
        exact hadj.reachable.trans (ih _ (by dsimp only; omega) ⟨e.2, hp⟩ rfl)
  have : Nonempty (Fin n) := ⟨⟨m, hm⟩⟩
  exact ⟨fun u v => (key _ u rfl).trans (key _ v rfl).symm⟩

private theorem isTree {ls : List ℕ} : (graph (n, E, ls)).IsTree := by
  have hsum : ∀ l : List ℕ, (∀ x ∈ l, x < n) → ∑ v : Fin n, l.count (v : ℕ) = l.length := by
    intro l hl
    rw [Fin.sum_univ_eq_sum_range fun v => l.count v]
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := hl a (by simp)
      simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons,
        ih fun x hx => hl x (by simp [hx])]
      simp [ha]
  have hdeg := (graph (n, E, ls)).sum_degrees_eq_twice_card_edges
  simp only [h.degree_eq, Finset.sum_add_distrib] at hdeg
  rw [hsum _ (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact (h.lt_of_mem he).1), hsum _ (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact (h.lt_of_mem he).2), List.length_map, List.length_map] at hdeg
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨h.connected, ?_⟩
  have h1 : E.length = L.length := by simpa using h.fst.length_eq
  have h2 : L.length + 1 = n := by simpa using h.perm.length_eq
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← SimpleGraph.edgeFinset_card]
  omega

-- An oriented edge list whose vertices below `m` have no child, whose root `m` has one child and
-- whose other vertices have two describes a phylogenetic tree with leaves `0, …, m`.
private theorem isPhyloTree (h0 : ∀ v < m, (E.map Prod.snd).count v = 0)
    (h1 : (E.map Prod.snd).count m = 1) (h2 : ∀ v < n, m < v → (E.map Prod.snd).count v = 2) :
    IsPhyloTree (m + 1) (n, E, List.range (m + 1)) := by
  have hm : m < n := (h.mem_iff m).mp (by simp)
  have hf : ∀ v < n, (E.map Prod.fst).count v = if v = m then 0 else 1 := by
    intro v hv
    rw [h.fst.count_eq]
    have hnd := h.nodup
    split_ifs with e
    · subst e
      exact List.count_eq_zero.mpr fun h' => (List.nodup_append.mp hnd).2.2 _ h' _ (by simp) rfl
    · have : v ∈ L := by simpa [e] using (h.mem_iff v).mpr hv
      exact List.count_eq_one_of_mem (List.nodup_append.mp hnd).1 this
  have hdeg : ∀ v : Fin n, (graph (n, E, List.range (m + 1))).degree v =
      if (v : ℕ) ≤ m then 1 else 3 := by
    intro v
    rw [h.degree_eq, hf v v.isLt]
    rcases lt_trichotomy (v : ℕ) m with hv | hv | hv
    · rw [h0 v hv]
      simp [hv.ne, hv.le]
    · rw [hv, h1]
      simp
    · rw [h2 v v.isLt hv]
      simp [hv.ne', hv]
  refine ⟨h.simple, h.isTree, by simp, ?_, List.nodup_range, ?_, ?_⟩
  · intro v hv
    have := List.mem_range.mp hv
    dsimp only
    omega
  · intro v
    rw [hdeg]
    simp only [List.mem_range]
    split_ifs with hv
    · simp; omega
    · simp; omega
  · intro v hv
    rw [hdeg] at hv ⊢
    split_ifs at hv ⊢ with h'
    · exact absurd rfl hv
    · rfl

end Oriented

-- A set of vertices joined to the rest of the tree by a single edge gives the split of that
-- edge.
private theorem mem_edgeSplits_of_cut {Y : Type} [Fintype Y] [DecidableEq Y]
    (T : UnrootedBinaryTree Y) {W : Set T.V} {c p : T.V} (hcp : T.G.Adj c p) (hc : c ∈ W)
    (hp : p ∉ W) (h : ∀ a b, T.G.Adj a b → a ∈ W → b ∉ W → a = c ∧ b = p) {A : Finset Y}
    (hA : ∀ x, x ∈ A ↔ (T.label x : T.V) ∈ W) : A ∈ edgeSplits T := by
  have key : ∀ x, x ∈ A ↔ T.G.dist (T.label x) c < T.G.dist (T.label x) p := by
    intro x
    rw [hA]
    constructor
    · intro hx
      by_contra hlt
      obtain ⟨q, hq⟩ := T.isTree.connected.exists_walk_length_eq_dist (T.label x : T.V) p
      obtain ⟨d, hd, h1, h2⟩ := q.exists_boundary_dart W hx hp
      obtain ⟨h3, h4⟩ := h _ _ d.adj h1 h2
      have := dist_add_dist_le_length q (h3 ▸ q.dart_fst_mem_support_of_mem_darts hd)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hcp] at this
      omega
    · intro hlt
      by_contra hx
      obtain ⟨q, hq⟩ := T.isTree.connected.exists_walk_length_eq_dist (T.label x : T.V) c
      obtain ⟨d, hd, h1, h2⟩ := q.exists_boundary_dart Wᶜ hx (fun h' => h' hc)
      obtain ⟨h3, h4⟩ := h _ _ d.adj.symm (not_not.mp h2) h1
      have := dist_add_dist_le_length q (h4 ▸ q.dart_fst_mem_support_of_mem_darts hd)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hcp.symm] at this
      omega
  refine Finset.mem_image.mpr ⟨(p, c), Finset.mem_filter.mpr ⟨by simp, hcp.symm⟩, ?_⟩
  ext x
  rw [key, edgeSide]
  simp

namespace NTree

-- The tree data of a named tree `t` on `n` vertices, with the root `m` joined to the top of `t`.
private theorem oriented {t : NTree} {n m : ℕ} {E : List (ℕ × ℕ)}
    (hn : (t.nodes ++ [m]).Perm (List.range n)) (hE : E.Perm (t.edges ++ [(t.top, m)])) :
    Oriented n m E t.nodes := by
  refine ⟨hn, ?_, ?_⟩
  · refine (hE.map Prod.fst).trans ?_
    simpa using t.edges_fst
  · intro e he
    rcases List.mem_append.mp (hE.mem_iff.mp he) with he | he
    · exact (t.edges_order e he).trans (List.sublist_append_left _ _)
    · obtain rfl := List.mem_singleton.mp he
      exact (List.singleton_sublist.mpr t.top_mem).append (List.Sublist.refl [m])

private theorem isPhyloTree {t : NTree} {n m : ℕ} {E : List (ℕ × ℕ)}
    (hn : (t.nodes ++ [m]).Perm (List.range n)) (hE : E.Perm (t.edges ++ [(t.top, m)]))
    (hi : ∀ v, t.inner.count v = if m < v ∧ v < n then 1 else 0) :
    IsPhyloTree (m + 1) (n, E, List.range (m + 1)) := by
  have hs : ∀ v, (E.map Prod.snd).count v =
      2 * (if m < v ∧ v < n then 1 else 0) + if v = m then 1 else 0 := by
    intro v
    rw [(hE.map Prod.snd).count_eq, List.map_append, List.count_append, t.edges_snd.count_eq,
      List.count_append, hi]
    simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil, beq_iff_eq,
      eq_comm (a := m)]
    omega
  refine (oriented hn hE).isPhyloTree ?_ ?_ ?_
  · intro v hv
    rw [hs, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hs]
    simp
  · intro v hv hv'
    rw [hs, ite_eq_left ⟨hv', hv⟩, ite_eq_right (by omega)]

-- The leaves of a subtree form a side of an edge.
private theorem mem_edgeSplits {t : NTree} {n m : ℕ} {E : List (ℕ × ℕ)}
    (hn : (t.nodes ++ [m]).Perm (List.range n)) (hE : E.Perm (t.edges ++ [(t.top, m)]))
    (h : IsPhyloTree (m + 1) (n, E, List.range (m + 1))) {s : NTree} (hs : s ∈ t.subs)
    {A : Finset (Fin (m + 1))} (hA : ∀ x, x ∈ A ↔ (x : ℕ) ∈ s.nodes) :
    A ∈ edgeSplits (toTree h) := by
  have hO := oriented hn hE
  have hnd := List.nodup_append.mp hO.nodup
  have hm : m ∉ t.nodes := fun h' => hnd.2.2 m h' m (by simp) rfl
  have hsub := t.subs_nodes s hs
  obtain ⟨h1, h2⟩ := t.subs_spec hnd.1 s hs
  have hlt : ∀ x ∈ t.nodes, x < n := fun x hx => (hO.mem_iff x).mp (List.mem_append_left _ hx)
  obtain ⟨p, hp, hpE⟩ : ∃ p, p ∉ s.nodes ∧ (s.top, p) ∈ E := by
    rcases h2 with rfl | ⟨p, hp, hpe⟩
    · exact ⟨m, hm, hE.mem_iff.mpr (by simp)⟩
    · exact ⟨p, hp, hE.mem_iff.mpr (List.mem_append_left _ hpe)⟩
  have h1' : ∀ e ∈ E, (e.1 ∈ s.nodes → e.2 ∈ s.nodes ∨ e.1 = s.top) ∧
      (e.2 ∈ s.nodes → e.1 ∈ s.nodes) := by
    intro e he
    rcases List.mem_append.mp (hE.mem_iff.mp he) with he | he
    · exact h1 e he
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨fun h' => Or.inr (by rw [t.eq_of_top_mem hnd.1 s hs h']),
        fun h' => absurd (hsub h') hm⟩
  -- the parent of the root of `s` is unique
  have uniq : ∀ q, (s.top, q) ∈ E → q = p := by
    intro q hq
    have := List.inj_on_of_nodup_map hO.nodup_fst hq hpE rfl
    exact (Prod.ext_iff.mp this).2
  refine mem_edgeSplits_of_cut (toTree h) (W := {w : Fin n | (w : ℕ) ∈ s.nodes})
    (c := (⟨s.top, hlt _ (hsub s.top_mem)⟩ : Fin n)) (p := (⟨p, (hO.lt_of_mem hpE).2⟩ : Fin n))
    ((hO.adj_iff _ _).mpr (Or.inl hpE)) s.top_mem hp ?_ ?_
  · rintro (a : Fin n) (b : Fin n) hab (ha : (a : ℕ) ∈ s.nodes) (hb : (b : ℕ) ∉ s.nodes)
    rcases (hO.adj_iff a b).mp hab with he | he
    · rcases (h1' _ he).1 ha with h' | h'
      · exact absurd h' hb
      · refine ⟨Fin.ext h', Fin.ext (uniq _ ?_)⟩
        rw [← h']
        exact he
    · exact absurd ((h1' _ he).2 ha) hb
  · intro x
    rw [hA]
    change _ ↔ (List.range (m + 1))[x.val]'(by rw [List.length_range]; exact x.isLt) ∈ s.nodes
    rw [List.getElem_range]

end NTree

/-! ### Caterpillars of caterpillars from lists -/

namespace NTree

-- Hang the leaves `l` one after the other above `t`. The vertex that joins a leaf carries the
-- number `m + x` of the preceding leaf `x`.
private def hang (m : ℕ) (t : NTree) (x : ℕ) : List ℕ → NTree
  | [] => t
  | y :: l => hang m (node (m + x) t (leaf y)) y l

-- The caterpillar with leaves `l`.
private def block (m : ℕ) : List ℕ → NTree
  | [] => leaf 0
  | x :: l => hang m (leaf x) x l

-- Hang the caterpillars `W` one after the other above `t`. The vertex that joins a caterpillar
-- carries the number `m + x` of its last leaf `x`.
private def join (m : ℕ) (t : NTree) : List (List ℕ) → NTree
  | [] => t
  | l :: W => join m (node (m + l.getLastD 0) t (block m l)) W

end NTree

-- The edges at the leaves of a caterpillar `l` and above them.
private def blockEdges (m : ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  (l.take 1).map (fun x => (x, m + x)) ++
    (l.zip l.tail).flatMap fun q => [(q.2, m + q.1), (m + q.1, m + q.2)]

-- The edges of the tree with first leaf `0` and then the caterpillars `W`, with root `m`.
private def treeEdges (m : ℕ) (W : List (List ℕ)) : List (ℕ × ℕ) :=
  W.flatMap (blockEdges m) ++
    (0 :: W.map fun l => m + l.getLastD 0).zip ((W.map fun l => m + l.getLastD 0) ++ [m])

namespace NTree

variable {m : ℕ}

private theorem hang_edges (l : List ℕ) : ∀ (t : NTree) (x : ℕ),
    ((hang m t x l).edges ++ [((hang m t x l).top, m + (x :: l).getLastD 0)]).Perm
      (t.edges ++ (t.top, m + x) ::
        ((x :: l).zip l).flatMap fun q => [(q.2, m + q.1), (m + q.1, m + q.2)]) := by
  induction l with
  | nil => intro t x; simp [hang]
  | cons y l ih =>
    intro t x
    refine List.Perm.trans (ih (node (m + x) t (leaf y)) y) ?_
    rw [List.perm_iff_count]
    intro a
    simp only [edges, top, List.zip_cons_cons, List.flatMap_cons, List.count_append,
      List.count_cons, List.count_nil]
    omega

private theorem block_edges {l : List ℕ} (hl : l ≠ []) :
    ((block m l).edges ++ [((block m l).top, m + l.getLastD 0)]).Perm (blockEdges m l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x l => simpa [block, blockEdges, edges, top] using hang_edges (m := m) l (leaf x) x

private theorem join_edges (W : List (List ℕ)) : ∀ (t : NTree), (∀ l ∈ W, l ≠ []) →
    ((join m t W).edges ++ [((join m t W).top, m)]).Perm
      (t.edges ++ (W.flatMap (blockEdges m) ++
        (t.top :: W.map fun l => m + l.getLastD 0).zip
          ((W.map fun l => m + l.getLastD 0) ++ [m]))) := by
  induction W with
  | nil => intro t _; simp [join]
  | cons l W ih =>
    intro t hW
    refine List.Perm.trans (ih (node (m + l.getLastD 0) t (block m l))
      fun l' hl' => hW l' (List.mem_cons_of_mem _ hl')) ?_
    have hb := block_edges (m := m) (hW l (by simp))
    rw [List.perm_iff_count] at hb ⊢
    intro a
    have := hb a
    simp only [edges, top, List.flatMap_cons, List.map_cons, List.cons_append, List.zip_cons_cons,
      List.count_append, List.count_cons, List.count_nil] at this ⊢
    omega

private theorem hang_nodes (l : List ℕ) : ∀ (t : NTree) (x : ℕ),
    ((hang m t x l).nodes ++ [m + (x :: l).getLastD 0]).Perm
      (t.nodes ++ (l ++ (x :: l).map (m + ·))) := by
  induction l with
  | nil => intro t x; simp [hang]
  | cons y l ih =>
    intro t x
    refine List.Perm.trans (ih (node (m + x) t (leaf y)) y) ?_
    rw [List.perm_iff_count]
    intro a
    simp only [nodes, List.map_cons, List.count_append, List.count_cons, List.count_nil]
    omega

private theorem block_nodes {l : List ℕ} (hl : l ≠ []) :
    ((block m l).nodes ++ [m + l.getLastD 0]).Perm (l ++ l.map (m + ·)) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x l => simpa [block, nodes] using hang_nodes (m := m) l (leaf x) x

private theorem join_nodes (W : List (List ℕ)) : ∀ (t : NTree), (∀ l ∈ W, l ≠ []) →
    (join m t W).nodes.Perm (t.nodes ++ (W.flatten ++ W.flatten.map (m + ·))) := by
  induction W with
  | nil => intro t _; simp [join]
  | cons l W ih =>
    intro t hW
    refine List.Perm.trans (ih (node (m + l.getLastD 0) t (block m l))
      fun l' hl' => hW l' (List.mem_cons_of_mem _ hl')) ?_
    have hb := block_nodes (m := m) (hW l (by simp))
    rw [List.perm_iff_count] at hb ⊢
    intro a
    have := hb a
    simp only [nodes, List.flatten_cons, List.map_append, List.count_append, List.count_cons,
      List.count_nil] at this ⊢
    omega

private theorem hang_inner (l : List ℕ) : ∀ (t : NTree) (x : ℕ),
    ((hang m t x l).inner ++ [m + (x :: l).getLastD 0]).Perm
      (t.inner ++ (x :: l).map (m + ·)) := by
  induction l with
  | nil => intro t x; simp [hang]
  | cons y l ih =>
    intro t x
    refine List.Perm.trans (ih (node (m + x) t (leaf y)) y) ?_
    rw [List.perm_iff_count]
    intro a
    simp only [inner, List.map_cons, List.count_append, List.count_cons, List.count_nil]
    omega

private theorem block_inner {l : List ℕ} (hl : l ≠ []) :
    ((block m l).inner ++ [m + l.getLastD 0]).Perm (l.map (m + ·)) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x l => simpa [block, inner] using hang_inner (m := m) l (leaf x) x

private theorem join_inner (W : List (List ℕ)) : ∀ (t : NTree), (∀ l ∈ W, l ≠ []) →
    (join m t W).inner.Perm (t.inner ++ W.flatten.map (m + ·)) := by
  induction W with
  | nil => intro t _; simp [join]
  | cons l W ih =>
    intro t hW
    refine List.Perm.trans (ih (node (m + l.getLastD 0) t (block m l))
      fun l' hl' => hW l' (List.mem_cons_of_mem _ hl')) ?_
    have hb := block_inner (m := m) (hW l (by simp))
    rw [List.perm_iff_count] at hb ⊢
    intro a
    have := hb a
    simp only [inner, List.flatten_cons, List.map_append, List.count_append, List.count_cons,
      List.count_nil] at this ⊢
    omega

private theorem subs_hang (l : List ℕ) : ∀ (t : NTree) (x : ℕ), t.subs ⊆ (hang m t x l).subs := by
  induction l with
  | nil => exact fun t x => List.Subset.refl _
  | cons y l ih =>
    exact fun t x s hs => ih (node (m + x) t (leaf y)) y (by simp [subs, hs])

-- Every initial part of a caterpillar is a subtree.
private theorem hang_prefix {g : ℕ → ℕ} (l : List ℕ) : ∀ (t : NTree) (x : ℕ),
    (x :: l).Pairwise (fun a b => g a < g b) → ∀ x' ∈ x :: l,
      ∃ s ∈ (hang m t x l).subs, ∀ y < m, y ∈ s.nodes ↔ y ∈ t.nodes ∨ (y ∈ l ∧ g y ≤ g x') := by
  induction l with
  | nil =>
    intro t x _ x' _
    exact ⟨t, t.self_mem_subs, by simp⟩
  | cons z l ih =>
    intro t x hp x' hx'
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hx' with rfl | hx'
    · refine ⟨t, subs_hang _ _ _ t.self_mem_subs, fun y _ => ⟨Or.inl, ?_⟩⟩
      rintro (h | ⟨h1, h2⟩)
      · exact h
      · exact absurd (hp.1 y h1) (not_lt.mpr h2)
    · obtain ⟨s, hs, h⟩ := ih (node (m + x) t (leaf z)) z hp.2 x' hx'
      refine ⟨s, hs, fun y hy => (h y hy).trans ?_⟩
      have hz : g z ≤ g x' := by
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hp.2).1 x' hx').le
      have hne : y ≠ m + x := by omega
      simp only [nodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hne]
      constructor
      · rintro ((h' | rfl) | h')
        · exact Or.inl h'
        · exact Or.inr ⟨Or.inl rfl, hz⟩
        · exact Or.inr ⟨Or.inr h'.1, h'.2⟩
      · rintro (h' | ⟨rfl | h', h''⟩)
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨h', h''⟩

private theorem block_prefix {g : ℕ → ℕ} {l : List ℕ} (hp : l.Pairwise fun a b => g a < g b) {x : ℕ}
    (hx : x ∈ l) : ∃ s ∈ (block m l).subs, ∀ y < m, y ∈ s.nodes ↔ y ∈ l ∧ g y ≤ g x := by
  cases l with
  | nil => simp at hx
  | cons z l =>
    obtain ⟨s, hs, h⟩ := hang_prefix (m := m) l (leaf z) z hp x hx
    refine ⟨s, hs, fun y hy => (h y hy).trans ?_⟩
    have hz : g z ≤ g x := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hp).1 x hx).le
    simp only [nodes, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | h')
      · exact ⟨Or.inl rfl, hz⟩
      · exact ⟨Or.inr h'.1, h'.2⟩
    · rintro ⟨rfl | h', h''⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h', h''⟩

private theorem subs_join (W : List (List ℕ)) : ∀ (t : NTree), t.subs ⊆ (join m t W).subs := by
  induction W with
  | nil => exact fun t => List.Subset.refl _
  | cons l W ih =>
    exact fun t s hs => ih (node (m + l.getLastD 0) t (block m l)) (by simp [subs, hs])

private theorem block_subs_join (W : List (List ℕ)) : ∀ (t : NTree), ∀ l ∈ W,
    (block m l).subs ⊆ (join m t W).subs := by
  induction W with
  | nil => simp
  | cons l' W ih =>
    intro t l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact fun s hs => subs_join W (node (m + l.getLastD 0) t (block m l)) (by simp [subs, hs])
    · exact ih _ l hl

private theorem mem_block_nodes {l : List ℕ} (hl : l ≠ []) {y : ℕ} (hy : y < m) :
    y ∈ (block m l).nodes ↔ y ∈ l := by
  have h := (block_nodes (m := m) hl).mem_iff (a := y)
  have h1 : y ≠ m + l.getLastD 0 := by omega
  have h2 : y ∉ l.map (m + ·) := by
    rw [List.mem_map]
    rintro ⟨z, -, hz⟩
    omega
  rwa [List.mem_append, List.mem_append, List.mem_singleton, or_iff_left h1, or_iff_left h2] at h

-- Every initial part of the backbone is a subtree.
private theorem join_prefix {g : ℕ → ℕ} (W : List (List ℕ)) : ∀ (t : NTree), (∀ l ∈ W, l ≠ []) →
    (∀ l ∈ W, ∀ x ∈ l, ∀ y ∈ l, g x = g y) →
    W.Pairwise (fun l l' => ∀ x ∈ l, ∀ y ∈ l', g x < g y) → ∀ x ∈ W.flatten,
      ∃ s ∈ (join m t W).subs, ∀ y < m,
        y ∈ s.nodes ↔ y ∈ t.nodes ∨ (y ∈ W.flatten ∧ g y ≤ g x) := by
  induction W with
  | nil => simp
  | cons l W ih =>
    intro t hne hc hp x hx
    rw [List.pairwise_cons] at hp
    have hl := hne l (by simp)
    have hnode : ∀ y < m, y ∈ (node (m + l.getLastD 0) t (block m l)).nodes ↔
        y ∈ t.nodes ∨ y ∈ l := by
      intro y hy
      have : y ≠ m + l.getLastD 0 := by omega
      simp only [nodes, List.mem_append, List.mem_singleton, this, or_false, mem_block_nodes hl hy]
    rw [List.flatten_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · refine ⟨_, subs_join W _ (self_mem_subs _), fun y hy => (hnode y hy).trans ?_⟩
      simp only [List.flatten_cons, List.mem_append]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl h, (hc l (by simp) y h x hx).le⟩
      · rintro (h | ⟨h | h, h'⟩)
        · exact Or.inl h
        · exact Or.inr h
        · obtain ⟨l', hl', hy'⟩ := List.mem_flatten.mp h
          exact absurd (hp.1 l' hl' x hx y hy') (not_lt.mpr h')
    · obtain ⟨s, hs, h⟩ := ih (node (m + l.getLastD 0) t (block m l))
        (fun l' hl' => hne l' (List.mem_cons_of_mem _ hl'))
        (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl')) hp.2 x hx
      refine ⟨s, hs, fun y hy => (h y hy).trans ?_⟩
      rw [hnode y hy]
      simp only [List.flatten_cons, List.mem_append]
      obtain ⟨l', hl', hx'⟩ := List.mem_flatten.mp hx
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl h, (hp.1 l' hl' y h x hx').le⟩
        · exact Or.inr ⟨Or.inr h.1, h.2⟩
      · rintro (h | ⟨h | h, h'⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨h, h'⟩

end NTree

-- The list `0, W` of the leaves is a list of blocks for the keys `f`: every leaf below `m`
-- occurs once, the first key is constant on a block and increases from block to block, starting
-- with the block `0`, and the second key increases inside a block.
private structure Sorted (m : ℕ) (W : List (List ℕ)) (f : ℕ → ℕ × ℕ) : Prop where
  perm : (0 :: W.flatten).Perm (List.range m)
  ne : ∀ l ∈ W, l ≠ []
  const : ∀ l ∈ W, ∀ x ∈ l, ∀ y ∈ l, (f x).1 = (f y).1
  first : ∀ y ∈ W.flatten, (f 0).1 < (f y).1
  blocks : W.Pairwise fun l l' => ∀ x ∈ l, ∀ y ∈ l', (f x).1 < (f y).1
  inside : ∀ l ∈ W, l.Pairwise fun x y => (f x).2 < (f y).2

namespace Sorted

variable {m : ℕ} {W : List (List ℕ)} {f : ℕ → ℕ × ℕ} (h : Sorted m W f)

include h

private theorem nodes_perm :
    (((NTree.leaf 0).join m W).nodes ++ [m]).Perm (List.range (2 * m)) := by
  have h1 := NTree.join_nodes (m := m) W (NTree.leaf 0) h.ne
  have h2 : ((0 :: W.flatten) ++ (0 :: W.flatten).map (m + ·)).Perm (List.range (2 * m)) := by
    rw [two_mul, List.range_add]
    exact h.perm.append (h.perm.map _)
  refine List.Perm.trans ?_ h2
  rw [List.perm_iff_count] at h1 ⊢
  intro a
  have := h1 a
  simp only [NTree.nodes, List.map_cons, List.count_append, List.count_cons, List.count_nil,
    Nat.add_zero] at this ⊢
  omega

private theorem edges_perm : (treeEdges m W).Perm
    (((NTree.leaf 0).join m W).edges ++ [(((NTree.leaf 0).join m W).top, m)]) := by
  have := (NTree.join_edges (m := m) W (NTree.leaf 0) h.ne).symm
  simpa [NTree.edges, NTree.top, treeEdges] using this

private theorem isPhyloTree : IsPhyloTree (m + 1) (2 * m, treeEdges m W, List.range (m + 1)) := by
  refine NTree.isPhyloTree h.nodes_perm h.edges_perm ?_
  intro v
  rw [(NTree.join_inner (m := m) W (NTree.leaf 0) h.ne).count_eq]
  have hnd : (0 :: W.flatten).Nodup := h.perm.nodup_iff.mpr List.nodup_range
  have hmem : ∀ x, x ∈ W.flatten ↔ x ≠ 0 ∧ x < m := by
    intro x
    have h1 := h.perm.mem_iff (a := x)
    rw [List.mem_range, List.mem_cons] at h1
    constructor
    · intro hx
      exact ⟨fun e => (List.nodup_cons.mp hnd).1 (e ▸ hx), h1.mp (Or.inr hx)⟩
    · rintro ⟨h2, h3⟩
      exact (h1.mpr h3).resolve_left h2
  simp only [NTree.inner, List.nil_append]
  have hnd' : (W.flatten.map (m + ·)).Nodup :=
    (List.nodup_cons.mp hnd).2.map fun a b hab => Nat.add_left_cancel hab
  split_ifs with hv
  · refine List.count_eq_one_of_mem hnd' (List.mem_map.mpr ⟨v - m, (hmem _).mpr ?_, ?_⟩)
    · exact ⟨by omega, by omega⟩
    · omega
  · refine List.count_eq_zero.mpr fun hv' => hv ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv'
    have := (hmem x).mp hx
    omega

private theorem mem_or (x : ℕ) (hx : x < m) : x = 0 ∨ x ∈ W.flatten := by
  have := h.perm.mem_iff.mpr (List.mem_range.mpr hx)
  simpa using this

-- The leaves of a subtree are a side of an edge.
private theorem mem_edgeSplits (hD : IsPhyloTree (m + 1) (2 * m, treeEdges m W, List.range (m + 1)))
    {s : NTree} (hs : s ∈ ((NTree.leaf 0).join m W).subs) {p : ℕ → Prop}
    (hp : ∀ y < m, y ∈ s.nodes ↔ p y) {A : Finset (Fin (m + 1))}
    (hA : ∀ y, y ∈ A ↔ (y : ℕ) < m ∧ p y) : A ∈ edgeSplits (toTree hD) := by
  have hm : m ∉ ((NTree.leaf 0).join m W).nodes := fun h' =>
    (List.nodup_append.mp (h.nodes_perm.nodup_iff.mpr List.nodup_range)).2.2 m h' m (by simp) rfl
  refine NTree.mem_edgeSplits h.nodes_perm h.edges_perm hD hs fun y => (hA y).trans ?_
  by_cases hy : (y : ℕ) < m
  · rw [and_iff_right hy, hp y hy]
  · have : (y : ℕ) = m := by have := y.isLt; omega
    refine iff_of_false (fun h' => hy h'.1) fun h' => hm ?_
    have h'' := NTree.subs_nodes _ s hs h'
    rwa [this] at h''

-- The initial parts of the backbone are sides of edges.
private theorem front_mem (hD : IsPhyloTree (m + 1) (2 * m, treeEdges m W, List.range (m + 1)))
    {x : ℕ} (hx : x < m) {A : Finset (Fin (m + 1))}
    (hA : ∀ y, y ∈ A ↔ (y : ℕ) < m ∧ (f y).1 ≤ (f x).1) : A ∈ edgeSplits (toTree hD) := by
  rcases h.mem_or x hx with rfl | hx'
  · refine h.mem_edgeSplits hD (NTree.subs_join W _ (NTree.self_mem_subs _))
      (p := fun y => (f y).1 ≤ (f 0).1) (fun y hy => ?_) hA
    simp only [NTree.nodes, List.mem_singleton]
    refine ⟨fun e => by rw [e], fun hle => (h.mem_or y hy).resolve_right fun h' => ?_⟩
    exact absurd (h.first y h') (not_lt.mpr hle)
  · obtain ⟨s, hs, hs'⟩ := NTree.join_prefix (m := m) (g := fun y => (f y).1) W (NTree.leaf 0)
      h.ne h.const h.blocks x hx'
    refine h.mem_edgeSplits hD hs (p := fun y => (f y).1 ≤ (f x).1)
      (fun y hy => (hs' y hy).trans ?_) hA
    simp only [NTree.nodes, List.mem_singleton]
    constructor
    · rintro (rfl | h')
      · exact (h.first x hx').le
      · exact h'.2
    · intro hle
      rcases h.mem_or y hy with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', hle⟩

-- The initial parts of the small caterpillars are sides of edges.
private theorem part_mem (hD : IsPhyloTree (m + 1) (2 * m, treeEdges m W, List.range (m + 1)))
    {x : ℕ} (hx : x < m) {A : Finset (Fin (m + 1))}
    (hA : ∀ y, y ∈ A ↔ (y : ℕ) < m ∧ (f y).1 = (f x).1 ∧ (f y).2 ≤ (f x).2) :
    A ∈ edgeSplits (toTree hD) := by
  rcases h.mem_or x hx with rfl | hx'
  · refine h.mem_edgeSplits hD (NTree.subs_join W _ (NTree.self_mem_subs _))
      (p := fun y => (f y).1 = (f 0).1 ∧ (f y).2 ≤ (f 0).2) (fun y hy => ?_) hA
    simp only [NTree.nodes, List.mem_singleton]
    refine ⟨fun e => by rw [e]; exact ⟨rfl, le_rfl⟩,
      fun hle => (h.mem_or y hy).resolve_right fun h' => ?_⟩
    exact absurd hle.1 (h.first y h').ne'
  · obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx'
    obtain ⟨s, hs, hs'⟩ := NTree.block_prefix (m := m) (h.inside l hl) hxl
    refine h.mem_edgeSplits hD (NTree.block_subs_join W _ l hl hs)
      (p := fun y => (f y).1 = (f x).1 ∧ (f y).2 ≤ (f x).2) (fun y hy => (hs' y hy).trans ?_) hA
    refine and_congr_left fun _ => ⟨fun hy' => h.const l hl y hy' x hxl, fun e => ?_⟩
    -- a leaf with the first key of `x` lies in the block of `x`
    rcases h.mem_or y hy with rfl | hy'
    · exact absurd e (h.first x hx').ne
    · obtain ⟨l', hl', hyl'⟩ := List.mem_flatten.mp hy'
      by_contra hyl
      have hll : l' ≠ l := fun e => hyl (e ▸ hyl')
      have : Std.Symm fun l l' : List ℕ => (∀ x ∈ l, ∀ y ∈ l', (f x).1 < (f y).1) ∨
        (∀ x ∈ l', ∀ y ∈ l, (f x).1 < (f y).1) := ⟨fun _ _ h' => h'.symm⟩
      have hW := h.blocks.imp (S := fun l l' => (∀ x ∈ l, ∀ y ∈ l', (f x).1 < (f y).1) ∨
        (∀ x ∈ l', ∀ y ∈ l, (f x).1 < (f y).1)) fun h' => Or.inl h'
      rcases hW.forall hl' hl hll with h' | h'
      · exact absurd e (h' y hyl' x hxl).ne
      · exact absurd e (h' x hxl y hyl').ne'

end Sorted

/-! ### Numbering the leaves -/

section Numbering

variable {N M B : ℕ}

-- The number of leaves other than the root.
private abbrev leaves (N M B : ℕ) : ℕ := seps N M B + 2 * N + 4 * M

-- The number of a leaf: separators first, then the pairs of the vertices, then those of the
-- edges.
private def num : Leaf (seps N M B) N M → ℕ
  | .z i => i
  | .a u p => seps N M B + 2 * u + p.toNat
  | .b j s p => seps N M B + 2 * N + 4 * j + (2 * p.toNat + s.toNat)

private theorem num_lt (x : Leaf (seps N M B) N M) : num x < leaves N M B := by
  rcases x with i | ⟨u, p⟩ | ⟨j, s, p⟩
  · have := i.isLt
    simp only [num, leaves]
    omega
  · have := u.isLt
    simp only [num, leaves]
    cases p <;> simp <;> omega
  · have := j.isLt
    simp only [num, leaves]
    cases p <;> cases s <;> simp <;> omega

private theorem num_injective : Function.Injective (num : Leaf (seps N M B) N M → ℕ) := by
  intro x y h
  rcases x with i | ⟨u, p⟩ | ⟨j, s, p⟩ <;> rcases y with i' | ⟨u', p'⟩ | ⟨j', s', p'⟩ <;>
    simp only [num] at h
  · rw [Fin.ext h]
  · have := i.isLt; omega
  · have := i.isLt; omega
  · have := i'.isLt; omega
  · have : (u : ℕ) = u' ∧ p = p' := by
      cases p <;> cases p' <;> simp at h ⊢ <;> omega
    rw [Fin.ext this.1, this.2]
  · have := u.isLt
    exfalso
    cases p <;> simp at h <;> omega
  · have := i'.isLt; omega
  · have := u'.isLt
    exfalso
    cases p' <;> simp at h <;> omega
  · have : (j : ℕ) = j' ∧ s = s' ∧ p = p' := by
      cases p <;> cases p' <;> cases s <;> cases s' <;> simp at h ⊢ <;> omega
    rw [Fin.ext this.1, this.2.1, this.2.2]

private theorem exists_num {y : ℕ} (hy : y < leaves N M B) :
    ∃ x : Leaf (seps N M B) N M, num x = y := by
  by_cases h1 : y < seps N M B
  · exact ⟨.z ⟨y, h1⟩, rfl⟩
  by_cases h2 : y < seps N M B + 2 * N
  · refine ⟨.a ⟨(y - seps N M B) / 2, by omega⟩ (decide ((y - seps N M B) % 2 = 1)), ?_⟩
    simp only [num]
    by_cases h : (y - seps N M B) % 2 = 1
    · simp only [h, decide_true, Bool.toNat_true]
      omega
    · simp only [h, decide_false, Bool.toNat_false]
      omega
  · simp only [leaves] at hy
    refine ⟨.b ⟨(y - seps N M B - 2 * N) / 4, by omega⟩
      (decide ((y - seps N M B - 2 * N) % 2 = 1))
      (decide (2 ≤ (y - seps N M B - 2 * N) % 4)), ?_⟩
    simp only [num]
    by_cases h : (y - seps N M B - 2 * N) % 2 = 1 <;>
      by_cases h' : 2 ≤ (y - seps N M B - 2 * N) % 4 <;>
      simp only [h, h', decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega

-- The taxon of a leaf.
private def taxon (x : Leaf (seps N M B) N M) : Fin (leaves N M B + 1) := ⟨num x, by
  have := num_lt x
  omega⟩

private theorem names_taxon : Names (Fin.last (leaves N M B))
    (taxon : Leaf (seps N M B) N M → Fin (leaves N M B + 1)) := by
  refine ⟨fun x y h => num_injective (congrArg Fin.val h), fun y => ⟨fun hy => ?_, ?_⟩⟩
  · have hlt : (y : ℕ) < leaves N M B := by
      have := y.isLt
      have : (y : ℕ) ≠ leaves N M B := fun e => hy (Fin.ext e)
      omega
    obtain ⟨x, hx⟩ := exists_num hlt
    exact ⟨x, Fin.ext hx⟩
  · rintro ⟨x, rfl⟩ e
    have := congrArg Fin.val e
    have h' := num_lt x
    simp only [taxon, Fin.val_last] at this
    omega

-- Blocks sorted by the keys of the leaves describe the tree with these keys.
private theorem keyTree_of_sorted {W : List (List ℕ)} {key : Leaf (seps N M B) N M → ℕ × ℕ}
    (h : Sorted (leaves N M B) W (Function.extend num key fun _ => (0, 0)))
    (hD : IsPhyloTree (leaves N M B + 1) (2 * leaves N M B, treeEdges (leaves N M B) W,
      List.range (leaves N M B + 1))) : KeyTree taxon key (toTree hD) := by
  have he : ∀ x, Function.extend num key (fun _ => (0, 0)) (num x) = key x := fun x =>
    num_injective.extend_apply key _ x
  -- a set of taxa of leaves is given by a condition on their numbers
  have hmem : ∀ (p : Leaf (seps N M B) N M → Prop) [DecidablePred p] (r : ℕ → Prop),
      (∀ x, r (num x) ↔ p x) → ∀ y : Fin (leaves N M B + 1),
        y ∈ (Finset.univ.filter p).image taxon ↔ (y : ℕ) < leaves N M B ∧ r y := by
    intro p _ r hr y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨num_lt x, (hr x).mpr hx⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx⟩ := exists_num h1
      exact ⟨x, (hr x).mp (hx ▸ h2), Fin.ext hx⟩
  exact fun x => ⟨h.front_mem hD (num_lt x) (hmem _
      (fun y => (Function.extend num key (fun _ => (0, 0)) y).1 ≤
        (Function.extend num key (fun _ => (0, 0)) (num x)).1) fun y => by rw [he, he]),
    h.part_mem hD (num_lt x) (hmem _
      (fun y => (Function.extend num key (fun _ => (0, 0)) y).1 =
        (Function.extend num key (fun _ => (0, 0)) (num x)).1 ∧
        (Function.extend num key (fun _ => (0, 0)) y).2 ≤
          (Function.extend num key (fun _ => (0, 0)) (num x)).2) fun y => by rw [he, he])⟩

end Numbering

/-! ### The blocks of the two trees -/

section Blocks

-- The block `t` of `B` separators, each a small caterpillar of its own.
private def sepBlock (B t : ℕ) : List (List ℕ) := (List.range B).map fun i => [B * t + i]

-- The blocks of separators, each followed by the small caterpillars `G t`, without the first
-- separator.
private def allBlocks (B R : ℕ) (G : ℕ → List (List ℕ)) : List (List ℕ) :=
  ((List.range R).flatMap fun t => sepBlock B t ++ G t).tail

variable {N M B : ℕ}

-- Blocks of separators, each followed by at most one caterpillar with the right keys, are sorted.
private theorem sorted_allBlocks {G : ℕ → List (List ℕ)} {key : Leaf (seps N M B) N M → ℕ × ℕ}
    (hB : 0 < B) (hz : ∀ i, key (.z i) = (2 * (i : ℕ) + 1, 0))
    (hG : ∀ t < 2 * N + M + 1, ∀ l ∈ G t, l ≠ [] ∧
      (∀ x ∈ l, ∃ y, num y = x ∧ (key y).1 = 2 * (B * (t + 1))) ∧
      l.Pairwise fun x y => (Function.extend num key (fun _ => (0, 0)) x).2 <
        (Function.extend num key (fun _ => (0, 0)) y).2)
    (hG1 : ∀ t, (G t).length ≤ 1)
    (hall : ∀ y : Leaf (seps N M B) N M, Gad y → ∃ t < 2 * N + M + 1, ∃ l ∈ G t, num y ∈ l) :
    Sorted (leaves N M B) (allBlocks B (2 * N + M + 1) G)
      (Function.extend num key fun _ => (0, 0)) := by
  set f : ℕ → ℕ × ℕ := Function.extend num key fun _ => (0, 0) with hf
  have he : ∀ x, f (num x) = key x := fun x => num_injective.extend_apply key _ x
  let W₀ := (List.range (2 * N + M + 1)).flatMap fun t => sepBlock B t ++ G t
  -- a separator of block `t`
  have hsep : ∀ t < 2 * N + M + 1, ∀ i < B, B * t + i < seps N M B := by
    intro t ht i hi
    have h1 : B * t + i < B * (t + 1) := by rw [Nat.mul_succ]; omega
    exact h1.trans_le (Nat.mul_le_mul_left B (by omega))
  have hfz : ∀ t < 2 * N + M + 1, ∀ i < B, f (B * t + i) = (2 * (B * t + i) + 1, 0) := by
    intro t ht i hi
    have := he (.z ⟨B * t + i, hsep t ht i hi⟩)
    rwa [hz] at this
  -- the first keys in the blocks at `t`
  have hrange : ∀ t < 2 * N + M + 1, ∀ l ∈ sepBlock B t ++ G t, ∀ x ∈ l,
      2 * (B * t) + 1 ≤ (f x).1 ∧ (f x).1 ≤ 2 * (B * (t + 1)) := by
    intro t ht l hl x hx
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      have hi := List.mem_range.mp hi
      obtain rfl := List.mem_singleton.mp hx
      rw [hfz t ht i hi, Nat.mul_succ]
      dsimp only
      omega
    · obtain ⟨y, rfl, hy⟩ := (hG t ht l hl).2.1 x hx
      rw [he, hy, Nat.mul_succ]
      omega
  have hmem : ∀ l, l ∈ W₀ ↔ ∃ t < 2 * N + M + 1, l ∈ sepBlock B t ++ G t := by
    intro l
    simp only [W₀, List.mem_flatMap, List.mem_range]
  have hne : ∀ l ∈ W₀, l ≠ [] := by
    intro l hl
    obtain ⟨t, ht, hl⟩ := (hmem l).mp hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
      simp
    · exact (hG t ht l hl).1
  have hconst : ∀ l ∈ W₀, ∀ x ∈ l, ∀ y ∈ l, (f x).1 = (f y).1 := by
    intro l hl x hx y hy
    obtain ⟨t, ht, hl⟩ := (hmem l).mp hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
      rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]
    · obtain ⟨x', rfl, hx'⟩ := (hG t ht l hl).2.1 x hx
      obtain ⟨y', rfl, hy'⟩ := (hG t ht l hl).2.1 y hy
      rw [he, he, hx', hy']
  have hinside : ∀ l ∈ W₀, l.Pairwise fun x y => (f x).2 < (f y).2 := by
    intro l hl
    obtain ⟨t, ht, hl⟩ := (hmem l).mp hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
      exact List.pairwise_singleton _ _
    · exact (hG t ht l hl).2.2
  have hblocks : W₀.Pairwise fun l l' => ∀ x ∈ l, ∀ y ∈ l', (f x).1 < (f y).1 := by
    refine List.pairwise_flatMap.mpr ⟨fun t ht => ?_, ?_⟩
    · have ht := List.mem_range.mp ht
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · rw [sepBlock, List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
        intro i i' hi hi' hlt x hx y hy
        rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy, hfz t ht i (List.mem_range.mp hi),
          hfz t ht i' (List.mem_range.mp hi')]
        dsimp only
        omega
      · have := hG1 t
        match hGt : G t with
        | [] => exact List.Pairwise.nil
        | [l] => exact List.pairwise_singleton _ _
        | l :: l' :: L => rw [hGt] at this; simp at this
      · intro l hl l' hl' x hx y hy
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
        have hi := List.mem_range.mp hi
        obtain ⟨y', rfl, hy'⟩ := (hG t ht l' hl').2.1 y hy
        rw [List.mem_singleton.mp hx, hfz t ht i hi, he, hy', Nat.mul_succ]
        dsimp only
        omega
    · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro t t' ht ht' hlt l hl l' hl' x hx y hy
      have h1 := (hrange t (List.mem_range.mp ht) l hl x hx).2
      have h2 := (hrange t' (List.mem_range.mp ht') l' hl' y hy).1
      have h3 : B * (t + 1) ≤ B * t' := Nat.mul_le_mul_left B hlt
      omega
  -- the list starts with the separator `0`
  have hhead : W₀ = [0] :: W₀.tail := by
    obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
    simp [W₀, List.range_succ_eq_map, sepBlock]
  have hflat : W₀.flatten = 0 :: W₀.tail.flatten := by
    conv_lhs => rw [hhead]
    simp
  have hperm : W₀.flatten.Perm (List.range (leaves N M B)) := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun x => ?_
    · refine List.nodup_flatten.mpr ⟨fun l hl => ?_, ?_⟩
      · refine (hinside l hl).imp ?_
        rintro a b hab rfl
        exact lt_irrefl _ hab
      · refine hblocks.imp ?_
        intro l l' h' x hx hx'
        exact lt_irrefl _ (h' x hx x hx')
    · rw [List.mem_range, List.mem_flatten]
      constructor
      · rintro ⟨l, hl, hx⟩
        obtain ⟨t, ht, hl⟩ := (hmem l).mp hl
        rcases List.mem_append.mp hl with hl | hl
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
          have := hsep t ht i (List.mem_range.mp hi)
          rw [List.mem_singleton.mp hx]
          simp only [leaves]
          omega
        · obtain ⟨y, rfl, -⟩ := (hG t ht l hl).2.1 x hx
          exact num_lt y
      · intro hx
        obtain ⟨y, rfl⟩ := exists_num hx
        by_cases hy : Gad y
        · obtain ⟨t, ht, l, hl, hyl⟩ := hall y hy
          exact ⟨l, (hmem l).mpr ⟨t, ht, List.mem_append_right _ hl⟩, hyl⟩
        · rcases y with i | ⟨u, p⟩ | ⟨j, s, p⟩
          · have hi := i.isLt
            have hd := Nat.div_add_mod (i : ℕ) B
            have ht : (i : ℕ) / B < 2 * N + M + 1 := Nat.div_lt_of_lt_mul hi
            refine ⟨[(i : ℕ)], (hmem _).mpr ⟨(i : ℕ) / B, ht, List.mem_append_left _ ?_⟩,
              List.mem_singleton_self _⟩
            exact List.mem_map.mpr ⟨(i : ℕ) % B, List.mem_range.mpr (Nat.mod_lt _ hB), by rw [hd]⟩
          · exact absurd trivial hy
          · exact absurd trivial hy
  have htail : allBlocks B (2 * N + M + 1) G = W₀.tail := rfl
  have hsub : ∀ l ∈ W₀.tail, l ∈ W₀ := fun l hl => List.mem_of_mem_tail hl
  rw [htail]
  rw [hhead, List.pairwise_cons] at hblocks
  refine ⟨hflat ▸ hperm, fun l hl => hne l (hsub l hl), fun l hl => hconst l (hsub l hl), ?_,
    hblocks.2, fun l hl => hinside l (hsub l hl)⟩
  intro y hy
  obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp hy
  exact hblocks.1 l hl 0 (by simp) y hyl

-- The caterpillar of the vertex `u` in the first tree: the pair of `u` with the pairs of the
-- edge sides at `u` in between. Here `S` is the number of separators and `N` that of vertices.
private def vertexBlock (S N : ℕ) (E : List (ℕ × ℕ)) (u : ℕ) : List ℕ :=
  (S + 2 * u) :: ((E.zipIdx.flatMap fun q =>
    (if decide (q.1.1 = u) then [S + 2 * N + 4 * q.2, S + 2 * N + 4 * q.2 + 2] else []) ++
      (if decide (q.1.2 = u) then [S + 2 * N + 4 * q.2 + 1, S + 2 * N + 4 * q.2 + 3] else [])) ++
        [S + 2 * u + 1])

-- The caterpillars behind the block `t` of separators in the first tree.
private def gadgetF (S N : ℕ) (E : List (ℕ × ℕ)) (t : ℕ) : List (List ℕ) :=
  if decide (t < N) then [vertexBlock S N E t] else []

-- The caterpillars behind the block `t` of separators in the second tree.
private def gadgetG (S N M : ℕ) (t : ℕ) : List (List ℕ) :=
  if decide (t < N) then [] else if decide (t < 2 * N) then
    [[S + 2 * (t - N), S + 2 * (t - N) + 1]] else if decide (t < 2 * N + M) then
    [[S + 2 * N + 4 * (t - 2 * N), S + 2 * N + 4 * (t - 2 * N) + 1,
      S + 2 * N + 4 * (t - 2 * N) + 2, S + 2 * N + 4 * (t - 2 * N) + 3]] else []

private theorem zipIdx_pairwise {α : Type} (l : List α) :
    l.zipIdx.Pairwise fun q q' => q.2 < q'.2 := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

variable {E : List (ℕ × ℕ)} {v : Fin E.length → Bool → Fin N}

-- The blocks of the first tree are sorted by the keys `keyF`.
private theorem sorted_first (hB : 0 < B) (hv : ∀ j, v j false ≠ v j true)
    (hE : ∀ j, (v j false : ℕ) = E[j].1 ∧ (v j true : ℕ) = E[j].2) :
    Sorted (leaves N E.length B)
      (allBlocks B (2 * N + E.length + 1) (gadgetF (seps N E.length B) N E))
      (Function.extend num (keyF B v) fun _ => (0, 0)) := by
  have he : ∀ x, Function.extend num (keyF B v) (fun _ => (0, 0)) (num x) = keyF B v x := fun x =>
    num_injective.extend_apply _ _ x
  set f : ℕ → ℕ × ℕ := Function.extend num (keyF B v) fun _ => (0, 0) with hf
  -- the leaves between the two leaves of the pair of `u`
  have hmid : ∀ u q, q ∈ E.zipIdx → ∀ x, x ∈
      (if decide (q.1.1 = u) then [seps N E.length B + 2 * N + 4 * q.2,
          seps N E.length B + 2 * N + 4 * q.2 + 2] else []) ++
        (if decide (q.1.2 = u) then [seps N E.length B + 2 * N + 4 * q.2 + 1,
          seps N E.length B + 2 * N + 4 * q.2 + 3] else []) →
      ∃ (j : Fin E.length) (s p : Bool), (j : ℕ) = q.2 ∧ (v j s : ℕ) = u ∧
        num (.b j s p : Leaf (seps N E.length B) N E.length) = x := by
    rintro u ⟨e, i⟩ hq x hx
    obtain ⟨hi, hei⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hq)
    dsimp only at hx hi hei
    subst hei
    obtain ⟨h1, h2⟩ := hE ⟨i, hi⟩
    dsimp only [Fin.getElem_fin] at h1 h2
    rcases List.mem_append.mp hx with hx | hx
    · split_ifs at hx with hu
      · have hu : E[i].1 = u := by simpa using hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨⟨i, hi⟩, false, false, rfl, h1.trans hu, by simp [num]⟩
        · exact ⟨⟨i, hi⟩, false, true, rfl, h1.trans hu, by simp [num, Nat.add_assoc]⟩
      · simp at hx
    · split_ifs at hx with hu
      · have hu : E[i].2 = u := by simpa using hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨⟨i, hi⟩, true, false, rfl, h2.trans hu, by simp [num, Nat.add_assoc]⟩
        · exact ⟨⟨i, hi⟩, true, true, rfl, h2.trans hu, by simp [num, Nat.add_assoc]⟩
      · simp at hx
  refine sorted_allBlocks hB (fun _ => rfl) ?_ ?_ ?_
  · intro t _ l hl
    unfold gadgetF at hl
    split_ifs at hl with htN
    swap
    · simp at hl
    have htN : t < N := by simpa using htN
    obtain rfl := List.mem_singleton.mp hl
    refine ⟨by simp [vertexBlock], ?_, ?_⟩
    · intro x hx
      simp only [vertexBlock, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
        List.mem_flatMap] at hx
      rcases hx with rfl | ⟨q, hq, hx⟩ | rfl
      · exact ⟨.a ⟨t, htN⟩ false, by simp [num], rfl⟩
      · obtain ⟨j, s, p, -, hjs, rfl⟩ := hmid t q hq x (List.mem_append.mpr hx)
        exact ⟨_, rfl, by simp [keyF, hjs]⟩
      · exact ⟨.a ⟨t, htN⟩ true, by simp [num], rfl⟩
    · change (vertexBlock _ N E t).Pairwise fun x y => (f x).2 < (f y).2
      have h0 : (f (seps N E.length B + 2 * t)).2 = 0 := by
        have := he (.a ⟨t, htN⟩ false)
        simp only [num, Bool.toNat_false, Nat.add_zero] at this
        rw [this]
        simp [keyF]
      have h1 : (f (seps N E.length B + 2 * t + 1)).2 = 2 * E.length + 1 := by
        have := he (.a ⟨t, htN⟩ true)
        simp only [num, Bool.toNat_true] at this
        rw [this]
        simp [keyF]
      have hb : ∀ q ∈ E.zipIdx, ∀ x, x ∈
          (if decide (q.1.1 = t) then [seps N E.length B + 2 * N + 4 * q.2,
              seps N E.length B + 2 * N + 4 * q.2 + 2] else []) ++
            (if decide (q.1.2 = t) then [seps N E.length B + 2 * N + 4 * q.2 + 1,
              seps N E.length B + 2 * N + 4 * q.2 + 3] else []) →
          2 * q.2 + 1 ≤ (f x).2 ∧ (f x).2 ≤ 2 * q.2 + 2 ∧ q.2 < E.length := by
        intro q hq x hx
        obtain ⟨j, s, p, hj, -, rfl⟩ := hmid t q hq x hx
        have := j.isLt
        rw [he]
        simp only [keyF]
        cases p <;> simp <;> omega
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ _,
        ?_⟩⟩
      · intro x hx
        rw [h0]
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp hx
          have := (hb q hq x hx).1
          omega
        · rw [List.mem_singleton.mp hx, h1]
          omega
      · refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
        · rintro ⟨e, i⟩ hq
          obtain ⟨hi, hei⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hq)
          dsimp only at hi hei ⊢
          subst hei
          obtain ⟨h3, h4⟩ := hE ⟨i, hi⟩
          dsimp only [Fin.getElem_fin] at h3 h4
          have hne : ¬(E[i].1 = t ∧ E[i].2 = t) := fun h =>
            hv ⟨i, hi⟩ (Fin.ext (by rw [h3, h4, h.1, h.2]))
          have k1 := he (.b ⟨i, hi⟩ false false)
          have k2 := he (.b ⟨i, hi⟩ false true)
          have k3 := he (.b ⟨i, hi⟩ true false)
          have k4 := he (.b ⟨i, hi⟩ true true)
          simp only [num, keyF, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one,
            Nat.add_zero, Nat.zero_add] at k1 k2 k3 k4
          by_cases h5 : E[i].1 = t
          · have h6 : E[i].2 ≠ t := fun h => hne ⟨h5, h⟩
            simp [h5, h6, k1, k2]
          · by_cases h6 : E[i].2 = t
            · simp [h5, h6, k3, show seps N E.length B + 2 * N + 4 * i + 3 =
                seps N E.length B + 2 * N + 4 * i + (2 + 1) from rfl, k4]
            · simp [h5, h6]
        · refine List.Pairwise.imp_of_mem ?_ (zipIdx_pairwise E)
          intro q q' hq hq' hlt x hx y hy
          have := (hb q hq x hx).2.1
          have := (hb q' hq' y hy).1
          omega
      · intro x hx y hy
        obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp hx
        have := hb q hq x hx
        rw [List.mem_singleton.mp hy, h1]
        omega
  · intro t
    unfold gadgetF
    split_ifs <;> simp
  · rintro (i | ⟨u, p⟩ | ⟨j, s, p⟩) hy
    · exact hy.elim
    · refine ⟨u, by omega, vertexBlock (seps N E.length B) N E u, by simp [gadgetF], ?_⟩
      cases p <;> simp [vertexBlock, num]
    · have hj := (v j s).isLt
      refine ⟨v j s, by omega, vertexBlock (seps N E.length B) N E (v j s), by simp [gadgetF], ?_⟩
      simp only [vertexBlock, List.mem_cons, List.mem_append, List.mem_flatMap]
      refine Or.inr (Or.inl ⟨(E[j], (j : ℕ)), ?_, ?_⟩)
      · exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem j.isLt)
      · obtain ⟨h1, h2⟩ := hE j
        cases s
        · left
          rw [h1]
          cases p <;> simp [num]
        · right
          rw [h2]
          cases p <;> simp [num, Nat.add_assoc]

-- The blocks of the second tree are sorted by the keys `keyG`.
private theorem sorted_second (hB : 0 < B) :
    Sorted (leaves N M B) (allBlocks B (2 * N + M + 1) (gadgetG (seps N M B) N M))
      (Function.extend num (keyG B : Leaf (seps N M B) N M → ℕ × ℕ) fun _ => (0, 0)) := by
  have he : ∀ x : Leaf (seps N M B) N M,
      Function.extend num (keyG B) (fun _ => (0, 0)) (num x) = keyG B x := fun x =>
    num_injective.extend_apply _ _ x
  set f : ℕ → ℕ × ℕ := Function.extend num (keyG B : Leaf (seps N M B) N M → ℕ × ℕ)
    fun _ => (0, 0) with hf
  refine sorted_allBlocks hB (fun _ => rfl) ?_ ?_ ?_
  · intro t _ l hl
    unfold gadgetG at hl
    split_ifs at hl with h1 h2 h3
    · simp at hl
    · simp only [decide_eq_true_eq] at h1 h2
      obtain rfl := List.mem_singleton.mp hl
      have hu : t - N < N := by omega
      have k1 := he (.a ⟨t - N, hu⟩ false)
      have k2 := he (.a ⟨t - N, hu⟩ true)
      simp only [num, keyG, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at k1 k2
      refine ⟨by simp, ?_, by simp [← hf, k1, k2]⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨.a ⟨t - N, hu⟩ false, by simp [num], by
          simp only [keyG]; rw [show N + (t - N) = t by omega]⟩
      · exact ⟨.a ⟨t - N, hu⟩ true, by simp [num], by
          simp only [keyG]; rw [show N + (t - N) = t by omega]⟩
    · simp only [decide_eq_true_eq] at h1 h2 h3
      obtain rfl := List.mem_singleton.mp hl
      have hj : t - 2 * N < M := by omega
      have k1 := he (.b ⟨t - 2 * N, hj⟩ false false)
      have k2 := he (.b ⟨t - 2 * N, hj⟩ true false)
      have k3 := he (.b ⟨t - 2 * N, hj⟩ false true)
      have k4 := he (.b ⟨t - 2 * N, hj⟩ true true)
      simp only [num, keyG, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one,
        Nat.add_zero, Nat.zero_add, Nat.reduceAdd] at k1 k2 k3 k4
      refine ⟨by simp, ?_, by simp [← hf, k1, k2, k3, k4]⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have ht : 2 * N + (t - 2 * N) = t := by omega
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨.b ⟨t - 2 * N, hj⟩ false false, by simp [num], by simp only [keyG]; rw [ht]⟩
      · exact ⟨.b ⟨t - 2 * N, hj⟩ true false, by simp [num], by simp only [keyG]; rw [ht]⟩
      · exact ⟨.b ⟨t - 2 * N, hj⟩ false true, by simp [num], by simp only [keyG]; rw [ht]⟩
      · exact ⟨.b ⟨t - 2 * N, hj⟩ true true, by simp [num], by simp only [keyG]; rw [ht]⟩
    · simp at hl
  · intro t
    unfold gadgetG
    split_ifs <;> simp
  · rintro (i | ⟨u, p⟩ | ⟨j, s, p⟩) hy
    · exact hy.elim
    · have hu := u.isLt
      refine ⟨N + u, by omega, [seps N M B + 2 * (N + u - N), seps N M B + 2 * (N + u - N) + 1],
        ?_, ?_⟩
      · simp [gadgetG, show N + (u : ℕ) < 2 * N by omega]
      · cases p <;> simp [num]
    · have hj := j.isLt
      refine ⟨2 * N + j, by omega, [seps N M B + 2 * N + 4 * (2 * N + j - 2 * N),
        seps N M B + 2 * N + 4 * (2 * N + j - 2 * N) + 1,
        seps N M B + 2 * N + 4 * (2 * N + j - 2 * N) + 2,
        seps N M B + 2 * N + 4 * (2 * N + j - 2 * N) + 3], ?_, ?_⟩
      · unfold gadgetG
        rw [ite_eq_right (by simp; omega), ite_eq_right (by simp), ite_eq_left (by simp)]
        exact List.mem_singleton_self _
      · cases p <;> cases s <;> simp [num]

end Blocks

/-! ### The instance -/

-- The rSPR DISTANCE instance of the graph with `N` vertices and edge list `E`, with `B` separators
-- in each block and the bound `K`.
private def graphInstance (N : ℕ) (E : List (ℕ × ℕ)) (B K : ℕ) : RSPRDistanceInstance :=
  let S := B * (2 * N + E.length + 1)
  let m := S + 2 * N + 4 * E.length
  (m, (2 * m, treeEdges m (allBlocks B (2 * N + E.length + 1) (gadgetF S N E)),
      List.range (m + 1)),
    (2 * m, treeEdges m (allBlocks B (2 * N + E.length + 1) (gadgetG S N E.length)),
      List.range (m + 1)), K)

-- The instance of a loopless graph is a yes-instance exactly when the graph has an independent
-- set of `k` vertices, where `K + k = 2 N + 3 |E|`.
private theorem graphInstance_correct {N : ℕ} {E : List (ℕ × ℕ)} {B K k : ℕ}
    (hE : ∀ e ∈ E, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2) (hK : K + k = 2 * N + 3 * E.length)
    (hB : K + 1 < B) :
    (2 ≤ (graphInstance N E B K).1 ∧ RSPRDistanceFeasible (graphInstance N E B K)) ↔
      ∃ I : Finset ℕ, (∀ u ∈ I, u < N) ∧ k ≤ I.card ∧ ∀ e ∈ E, ¬(e.1 ∈ I ∧ e.2 ∈ I) := by
  have hB0 : 0 < B := by omega
  have hEj : ∀ j : Fin E.length, E[j].1 < N ∧ E[j].2 < N ∧ E[j].1 ≠ E[j].2 := fun j =>
    hE _ (List.getElem_mem j.isLt)
  let v : Fin E.length → Bool → Fin N := fun j s =>
    if s then ⟨E[j].2, (hEj j).2.1⟩ else ⟨E[j].1, (hEj j).1⟩
  have hv : ∀ j, v j false ≠ v j true := fun j e => (hEj j).2.2 (by
    simpa [v] using congrArg Fin.val e)
  have hvE : ∀ j, (v j false : ℕ) = E[j].1 ∧ (v j true : ℕ) = E[j].2 := fun j => by simp [v]
  have s₁ := sorted_first hB0 hv hvE
  have s₂ := sorted_second (N := N) (M := E.length) hB0
  have h₁ := s₁.isPhyloTree
  have h₂ := s₂.isPhyloTree
  have k₁ := keyTree_of_sorted s₁ h₁
  have k₂ := keyTree_of_sorted s₂ h₂
  have hd := rsprDist_le_iff hv names_taxon k₁ k₂ hK hB
  have h2 : 2 ≤ (graphInstance N E B K).1 := by
    change 2 ≤ B * (2 * N + E.length + 1) + 2 * N + 4 * E.length
    have : B * 1 ≤ B * (2 * N + E.length + 1) := Nat.mul_le_mul_left B (by omega)
    omega
  have hfeas : RSPRDistanceFeasible (graphInstance N E B K) ↔
      ∃ I : Finset (Fin N), k ≤ I.card ∧ ∀ j, ¬(v j false ∈ I ∧ v j true ∈ I) := by
    rw [← hd]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨h₁, h₂, h⟩⟩
  rw [and_iff_right h2, hfeas]
  constructor
  · rintro ⟨I, hI, hind⟩
    refine ⟨I.map Fin.valEmbedding, ?_, by rwa [Finset.card_map], ?_⟩
    · intro u hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hu
      exact w.isLt
    · rintro e he ⟨h3, h4⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      obtain ⟨a, ha, ha'⟩ := Finset.mem_map.mp h3
      obtain ⟨b, hb, hb'⟩ := Finset.mem_map.mp h4
      refine hind ⟨j, hj⟩ ⟨?_, ?_⟩
      · rwa [show v ⟨j, hj⟩ false = a from Fin.ext ((hvE ⟨j, hj⟩).1.trans ha'.symm)]
      · rwa [show v ⟨j, hj⟩ true = b from Fin.ext ((hvE ⟨j, hj⟩).2.trans hb'.symm)]
  · rintro ⟨I, hlt, hI, hind⟩
    have hmap : (Finset.univ.filter fun u : Fin N => (u : ℕ) ∈ I).map Fin.valEmbedding = I := by
      ext u
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hu => ⟨⟨u, hlt u hu⟩, hu, rfl⟩⟩
    refine ⟨Finset.univ.filter fun u : Fin N => (u : ℕ) ∈ I, ?_, fun j => ?_⟩
    · rwa [← Finset.card_map Fin.valEmbedding, hmap]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hvE j).1, (hvE j).2]
      exact hind _ (List.getElem_mem j.isLt)

/-! ### From 3-colorings to independent sets -/

-- The graph on the pairs of a vertex below `n` and one of three colors, where `(u, c)` is the
-- number `3 u + c`: two colors of one vertex are joined, and so are equal colors at the ends of
-- an edge of `es`.
private def colorEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range n).flatMap fun u =>
    [(3 * u, 3 * u + 1), (3 * u, 3 * u + 2), (3 * u + 1, 3 * u + 2)]) ++
      es.flatMap fun e =>
        [(3 * e.1, 3 * e.2), (3 * e.1 + 1, 3 * e.2 + 1), (3 * e.1 + 2, 3 * e.2 + 2)]

private theorem length_colorEdges (n : ℕ) (es : List (ℕ × ℕ)) :
    (colorEdges n es).length = 3 * n + 3 * es.length := by
  simp only [colorEdges, List.length_append, List.length_flatMap, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  omega

private theorem mem_colorEdges {n : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ} : e ∈ colorEdges n es ↔
    (∃ u < n, e = (3 * u, 3 * u + 1) ∨ e = (3 * u, 3 * u + 2) ∨ e = (3 * u + 1, 3 * u + 2)) ∨
      ∃ d ∈ es, e = (3 * d.1, 3 * d.2) ∨ e = (3 * d.1 + 1, 3 * d.2 + 1) ∨
        e = (3 * d.1 + 2, 3 * d.2 + 2) := by
  simp [colorEdges]

private theorem colorEdges_valid {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ e ∈ colorEdges n es, e.1 < 3 * n ∧ e.2 < 3 * n ∧ e.1 ≠ e.2 := by
  intro e he
  rcases mem_colorEdges.mp he with ⟨u, hu, rfl | rfl | rfl⟩ | ⟨d, hd, rfl | rfl | rfl⟩
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  all_goals
    obtain ⟨h1, h2, h3⟩ := h d hd
    dsimp only
    omega

open Cslib.Complexity.Karp (ColProper) in
-- A loopless graph on `n` vertices is 3-colorable exactly when the graph of `colorEdges` has an
-- independent set of `n` vertices.
private theorem independent_iff_coloring {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : (∃ I : Finset ℕ, (∀ u ∈ I, u < 3 * n) ∧ n ≤ I.card ∧
      ∀ e ∈ colorEdges n es, ¬(e.1 ∈ I ∧ e.2 ∈ I)) ↔ ∃ c, ColProper c es := by
  constructor
  · rintro ⟨I, hlt, hcard, hind⟩
    -- the independent set contains at most one color of each vertex, hence exactly one
    have hinj : Set.InjOn (· / 3) (I : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      by_contra hne
      have hx3 := hlt x hx
      have key : ∀ a b, a ∈ I → b ∈ I → a / 3 = b / 3 → a < b → a < 3 * n → False := by
        intro a b ha hb hab hl hn
        have hu : a / 3 < n := by omega
        have := hind (a, b) (mem_colorEdges.mpr (Or.inl ⟨a / 3, hu, by
          simp only [Prod.mk.injEq]; omega⟩))
        exact this ⟨ha, hb⟩
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact key x y hx hy hxy hl hx3
      · exact key y x hy hx hxy.symm hl (hlt y hy)
    have himg : I.image (· / 3) = Finset.range n := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        have := hlt x hx
        rw [Finset.mem_range]
        omega
      · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
        exact hcard
    have hex : ∀ u, ∃ c : Fin 3, u < n → 3 * u + c ∈ I := by
      intro u
      by_cases hu : u < n
      · obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_range.mpr hu)
        refine ⟨⟨x % 3, by omega⟩, fun _ => ?_⟩
        rwa [show 3 * u + x % 3 = x by omega]
      · exact ⟨0, fun h' => absurd h' hu⟩
    choose c hc using hex
    refine ⟨c, fun e he heq => ?_⟩
    obtain ⟨h1, h2⟩ := h e he
    have h3 := hc _ h1
    have h4 := hc _ h2
    rw [← heq] at h4
    refine hind (3 * e.1 + c e.1, 3 * e.2 + c e.1)
      (mem_colorEdges.mpr (Or.inr ⟨e, he, ?_⟩)) ⟨h3, h4⟩
    have := (c e.1).isLt
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨c, hc⟩
    have hmem : ∀ x, x ∈ (Finset.range n).image (fun u => 3 * u + (c u : ℕ)) ↔
        ∃ u < n, 3 * u + (c u : ℕ) = x := by
      intro x
      simp
    refine ⟨(Finset.range n).image fun u => 3 * u + (c u : ℕ), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := (hmem x).mp hx
      have := (c u).isLt
      omega
    · rw [Finset.card_image_of_injective, Finset.card_range]
      intro u w huw
      dsimp only at huw
      have := (c u).isLt
      have := (c w).isLt
      omega
    · rintro e he ⟨h1, h2⟩
      obtain ⟨u, hu, h3⟩ := (hmem _).mp h1
      obtain ⟨w, hw, h4⟩ := (hmem _).mp h2
      have := (c u).isLt
      have := (c w).isLt
      rcases mem_colorEdges.mp he with ⟨a, ha, h'⟩ | ⟨d, hd, h'⟩
      · have huw : u = w := by rcases h' with rfl | rfl | rfl <;> dsimp only at h3 h4 <;> omega
        subst huw
        rcases h' with rfl | rfl | rfl <;> dsimp only at h3 h4 <;> omega
      · refine hc d hd (Fin.ext ?_)
        have h5 : u = d.1 := by rcases h' with rfl | rfl | rfl <;> dsimp only at h3 h4 <;> omega
        have h6 : w = d.2 := by rcases h' with rfl | rfl | rfl <;> dsimp only at h3 h4 <;> omega
        rw [← h5, ← h6]
        rcases h' with rfl | rfl | rfl <;> dsimp only at h3 h4 <;> omega

/-! ### Polynomial time -/

section Poly

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natSub const singleton cons append listMap
  listFlatMap listFlatMapIdx ite nil natLt natEq)

variable {α : Type} [BitstringEncoding α]

private theorem polyRaw_tail {β : Type} [BitstringEncoding β] :
    PolyRaw (fun l : List β => l.tail) := by
  refine ⟨afterFrame, polyAfterFrame, fun l => ?_⟩
  cases l with
  | nil => simp [PolyRaw.encode_nil]
  | cons b l => simp [PolyRaw.encode_cons]

private theorem length_encode_le_of_mem {β : Type} [BitstringEncoding β] {l : List β} {b : β}
    (h : b ∈ l) : (bitEncode b).length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [PolyRaw.encode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

private theorem polyRaw_last : PolyRaw (fun l : List ℕ => l.getLastD 0) := by
  have hf : ∀ (l : List ℕ) (c : ℕ), l.foldl (fun _ a => a) c = l.getLastD c := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro c
      rw [List.foldl_cons, ih, List.getLastD_cons]
  have h := PolyRaw.foldl (f := fun p : ℕ × ℕ => p.2) snd Polynomial.X (by
    intro c l
    rw [Polynomial.eval_X, hf, PolyRaw.encode_pair, List.length_append, length_delimit]
    cases l with
    | nil => simp; omega
    | cons a l =>
      have : (a :: l).getLastD c ∈ a :: l := by
        rw [List.getLastD_cons, List.getLastD_eq_getLast?]
        exact List.mem_of_getLast? (by simp [List.getLast?_cons])
      have := length_encode_le_of_mem this
      omega)
  refine ((pair (const 0) PolyRaw.id).comp h).congr fun l => hf l 0

private theorem polyRaw_blockEdges : PolyRaw (fun p : ℕ × List ℕ => blockEdges p.1 p.2) := by
  have h1 : PolyRaw (fun p : ℕ × List ℕ => p.2.take 1) :=
    ((pair snd (const 0)).comp PolyRaw.dropTakeOne).congr fun p => by simp
  have h2 : PolyRaw (fun p : ℕ × List ℕ => p.2.zip p.2.tail) :=
    (pair snd (snd.comp polyRaw_tail)).comp PolyRaw.zip
  have h3 : PolyRaw (fun a : (ℕ × List ℕ) × ℕ => a.1.1 + a.2) := natAdd (fst.comp fst) snd
  have h4 : PolyRaw (fun a : (ℕ × List ℕ) × (ℕ × ℕ) => a.1.1 + a.2.1) :=
    natAdd (fst.comp fst) (snd.comp fst)
  have h5 : PolyRaw (fun a : (ℕ × List ℕ) × (ℕ × ℕ) => a.1.1 + a.2.2) :=
    natAdd (fst.comp fst) (snd.comp snd)
  exact append (listMap (f := fun (p : ℕ × List ℕ) x => (x, p.1 + x)) h1 (pair snd h3))
    (listFlatMap (f := fun (p : ℕ × List ℕ) (q : ℕ × ℕ) =>
      [(q.2, p.1 + q.1), (p.1 + q.1, p.1 + q.2)]) h2
      (cons (pair (snd.comp snd) h4) (singleton (pair h4 h5))))

private theorem polyRaw_treeEdges : PolyRaw (fun p : ℕ × List (List ℕ) => treeEdges p.1 p.2) := by
  have h1 : PolyRaw (fun p : ℕ × List (List ℕ) => p.2.flatMap (blockEdges p.1)) :=
    listFlatMap (f := fun (p : ℕ × List (List ℕ)) l => blockEdges p.1 l) snd
      ((pair (fst.comp fst) snd).comp polyRaw_blockEdges)
  have h2 : PolyRaw (fun p : ℕ × List (List ℕ) => p.2.map fun l => p.1 + l.getLastD 0) :=
    listMap (f := fun (p : ℕ × List (List ℕ)) l => p.1 + l.getLastD 0) snd
      (natAdd (fst.comp fst) (snd.comp polyRaw_last))
  exact append h1 ((pair (cons (const 0) h2) (append h2 (singleton fst))).comp PolyRaw.zip)

variable {B S N M R K : α → ℕ} {E : α → List (ℕ × ℕ)}

private theorem polyRaw_allBlocks {G : α → ℕ → List (List ℕ)} (hB : PolyRaw B)
    (hBr : PolyRaw fun a => List.range (B a)) (hR : PolyRaw fun a => List.range (R a))
    (hG : PolyRaw fun p : α × ℕ => G p.1 p.2) :
    PolyRaw fun a => allBlocks (B a) (R a) (G a) := by
  have h1 : PolyRaw fun p : α × ℕ => sepBlock (B p.1) p.2 :=
    listMap (f := fun (p : α × ℕ) i => [B p.1 * p.2 + i]) (fst.comp hBr)
      (singleton (natAdd (natMul ((fst.comp fst).comp hB) (fst.comp snd)) snd))
  exact (listFlatMap (f := fun a t => sepBlock (B a) t ++ G a t) hR (append h1 hG)).comp
    polyRaw_tail

private theorem polyRaw_gadgetF (hS : PolyRaw S) (hN : PolyRaw N) (hE : PolyRaw E) :
    PolyRaw fun p : α × ℕ => gadgetF (S p.1) (N p.1) (E p.1) p.2 := by
  have hS' : PolyRaw fun p : α × ℕ => S p.1 + 2 * p.2 :=
    natAdd (fst.comp hS) (natMul (const 2) snd)
  -- the first leaf of the pairs of an edge, given a vertex and an indexed edge
  have hb : PolyRaw fun a : (α × ℕ) × ((ℕ × ℕ) × ℕ) => S a.1.1 + 2 * N a.1.1 + 4 * a.2.2 :=
    natAdd (natAdd ((fst.comp fst).comp hS) (natMul (const 2) ((fst.comp fst).comp hN)))
      (natMul (const 4) (snd.comp snd))
  have hc1 : PolyRaw fun a : (α × ℕ) × ((ℕ × ℕ) × ℕ) => decide (a.2.1.1 = a.1.2) :=
    (pair ((snd.comp fst).comp fst) (fst.comp snd)).comp natEq
  have hc2 : PolyRaw fun a : (α × ℕ) × ((ℕ × ℕ) × ℕ) => decide (a.2.1.2 = a.1.2) :=
    (pair ((snd.comp fst).comp snd) (fst.comp snd)).comp natEq
  have hmid : PolyRaw fun p : α × ℕ => (E p.1).zipIdx.flatMap fun q =>
      (if decide (q.1.1 = p.2) then [S p.1 + 2 * N p.1 + 4 * q.2,
        S p.1 + 2 * N p.1 + 4 * q.2 + 2] else []) ++
      (if decide (q.1.2 = p.2) then [S p.1 + 2 * N p.1 + 4 * q.2 + 1,
        S p.1 + 2 * N p.1 + 4 * q.2 + 3] else []) :=
    listFlatMapIdx (h := fun p : α × ℕ => E p.1) (f := fun (p : α × ℕ) (q : (ℕ × ℕ) × ℕ) =>
      (if decide (q.1.1 = p.2) then [S p.1 + 2 * N p.1 + 4 * q.2,
        S p.1 + 2 * N p.1 + 4 * q.2 + 2] else []) ++
      (if decide (q.1.2 = p.2) then [S p.1 + 2 * N p.1 + 4 * q.2 + 1,
        S p.1 + 2 * N p.1 + 4 * q.2 + 3] else [])) (fst.comp hE)
      (append (ite hc1 (cons hb (singleton (natAdd hb (const 2)))) nil)
        (ite hc2 (cons (natAdd hb (const 1)) (singleton (natAdd hb (const 3)))) nil))
  have hv : PolyRaw fun p : α × ℕ => vertexBlock (S p.1) (N p.1) (E p.1) p.2 :=
    cons hS' (append hmid (singleton (natAdd hS' (const 1))))
  exact ite ((pair snd (fst.comp hN)).comp natLt) (singleton hv) nil

private theorem polyRaw_gadgetG (hS : PolyRaw S) (hN : PolyRaw N) (hM : PolyRaw M) :
    PolyRaw fun p : α × ℕ => gadgetG (S p.1) (N p.1) (M p.1) p.2 := by
  have hS' : PolyRaw fun p : α × ℕ => S p.1 := fst.comp hS
  have hN' : PolyRaw fun p : α × ℕ => N p.1 := fst.comp hN
  have hN2 : PolyRaw fun p : α × ℕ => 2 * N p.1 := natMul (const 2) hN'
  have ha : PolyRaw fun p : α × ℕ => S p.1 + 2 * (p.2 - N p.1) :=
    natAdd hS' (natMul (const 2) (natSub snd hN'))
  have hb : PolyRaw fun p : α × ℕ => S p.1 + 2 * N p.1 + 4 * (p.2 - 2 * N p.1) :=
    natAdd (natAdd hS' hN2) (natMul (const 4) (natSub snd hN2))
  exact ite ((pair snd hN').comp natLt) nil (ite ((pair snd hN2).comp natLt)
    (singleton (cons ha (singleton (natAdd ha (const 1)))))
    (ite ((pair snd (natAdd hN2 (fst.comp hM))).comp natLt)
      (singleton (cons hb (cons (natAdd hb (const 1)) (cons (natAdd hb (const 2))
        (singleton (natAdd hb (const 3))))))) nil))

-- The instance is computed in polynomial time when its parameters are, and are polynomially
-- bounded in the length of the input.
private theorem polyRaw_graphInstance (hN : PolyRaw N) (hE : PolyRaw E) (hB : PolyRaw B)
    (hK : PolyRaw K) (q : Polynomial ℕ) (hNq : ∀ a, N a ≤ q.eval (bitEncode a).length)
    (hEq : ∀ a, (E a).length ≤ q.eval (bitEncode a).length)
    (hBq : ∀ a, B a ≤ q.eval (bitEncode a).length) :
    PolyRaw fun a => graphInstance (N a) (E a) (B a) (K a) := by
  have hM : PolyRaw fun a => (E a).length := hE.comp PolyRaw.length
  have hR : PolyRaw fun a => 2 * N a + (E a).length + 1 :=
    natAdd (natAdd (natMul (const 2) hN) hM) (const 1)
  have hS : PolyRaw fun a => B a * (2 * N a + (E a).length + 1) := natMul hB hR
  have hm : PolyRaw fun a => B a * (2 * N a + (E a).length + 1) + 2 * N a + 4 * (E a).length :=
    natAdd (natAdd hS (natMul (const 2) hN)) (natMul (const 4) hM)
  have hBr := PolyRaw.range hB q hBq
  have hRr := PolyRaw.range hR (Polynomial.C 3 * q + 1) (fun a => by
    have := hNq a
    have := hEq a
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    omega)
  have hmr := PolyRaw.range (natAdd hm (const 1)) (q * (Polynomial.C 3 * q + 1) +
      Polynomial.C 6 * q + 1) (fun a => by
    have h1 := hNq a
    have h2 := hEq a
    have h3 := Nat.mul_le_mul (hBq a) (show 2 * N a + (E a).length + 1 ≤
      3 * q.eval (bitEncode a).length + 1 by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    omega)
  have ht₁ := (pair hm (polyRaw_allBlocks (G := fun a => gadgetF
    (B a * (2 * N a + (E a).length + 1)) (N a) (E a)) hB hBr hRr
      (polyRaw_gadgetF hS hN hE))).comp polyRaw_treeEdges
  have ht₂ := (pair hm (polyRaw_allBlocks (G := fun a => gadgetG
    (B a * (2 * N a + (E a).length + 1)) (N a) (E a).length) hB hBr hRr
      (polyRaw_gadgetG hS hN hM))).comp polyRaw_treeEdges
  have h2m := natMul (const 2) hm
  exact pair hm (pair (pair h2m (pair ht₁ hmr)) (pair (pair h2m (pair ht₂ hmr)) hK))

private theorem polyRaw_colorEdges {n : α → ℕ} (hnr : PolyRaw fun a => List.range (n a))
    (hE : PolyRaw E) : PolyRaw fun a => colorEdges (n a) (E a) := by
  have h3 : PolyRaw fun p : α × ℕ => 3 * p.2 := natMul (const 3) snd
  have h4 : PolyRaw fun p : α × (ℕ × ℕ) => 3 * p.2.1 := natMul (const 3) (snd.comp fst)
  have h5 : PolyRaw fun p : α × (ℕ × ℕ) => 3 * p.2.2 := natMul (const 3) (snd.comp snd)
  exact append (listFlatMap (f := fun (_ : α) u =>
      [(3 * u, 3 * u + 1), (3 * u, 3 * u + 2), (3 * u + 1, 3 * u + 2)]) hnr
      (cons (pair h3 (natAdd h3 (const 1))) (cons (pair h3 (natAdd h3 (const 2)))
        (singleton (pair (natAdd h3 (const 1)) (natAdd h3 (const 2)))))))
    (listFlatMap (f := fun (_ : α) (e : ℕ × ℕ) =>
      [(3 * e.1, 3 * e.2), (3 * e.1 + 1, 3 * e.2 + 1), (3 * e.1 + 2, 3 * e.2 + 2)]) hE
      (cons (pair h4 h5) (cons (pair (natAdd h4 (const 1)) (natAdd h5 (const 1)))
        (singleton (pair (natAdd h4 (const 2)) (natAdd h5 (const 2)))))))

end Poly

/-! ### The reduction -/

section Reduction

open MetaMathlibExt BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Transducer
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

-- The instance made from a bit string `p.1`, whose length bounds the number of vertices, and a
-- graph `p.2`.
private def ofGraph (p : List Bool × GraphColoringInstance) : RSPRDistanceInstance :=
  let n := 3 * p.1.length
  let E := colorEdges n p.2.2.1
  graphInstance (3 * n) E (5 * n + 3 * E.length + 2) (5 * n + 3 * E.length)

private theorem polyRaw_ofGraph : PolyRaw ofGraph := by
  have hn : PolyRaw fun p : List Bool × GraphColoringInstance => 3 * p.1.length :=
    PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.fst.comp PolyRaw.length)
  have hes : PolyRaw fun p : List Bool × GraphColoringInstance => p.2.2.1 :=
    (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have h1 : ∀ p : List Bool × GraphColoringInstance, p.1.length ≤ (bitEncode p).length := by
    intro p
    have := PolyRaw.length_le_encode_list p.1
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have h2 : ∀ p : List Bool × GraphColoringInstance, p.2.2.1.length ≤ (bitEncode p).length := by
    intro p
    have := PolyRaw.length_le_encode_list p.2.2.1
    rw [PolyRaw.encode_prod, PolyRaw.encode_prod p.2, PolyRaw.encode_prod p.2.2,
      List.length_append, List.length_append, List.length_append, length_delimit, length_delimit,
      length_delimit]
    omega
  have hnr := PolyRaw.range hn (Polynomial.C 3 * Polynomial.X) (fun p => by
    have := h1 p
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have hE := polyRaw_colorEdges hnr hes
  have hK : PolyRaw fun p : List Bool × GraphColoringInstance =>
      5 * (3 * p.1.length) + 3 * (colorEdges (3 * p.1.length) p.2.2.1).length :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 5) hn)
      (PolyRaw.natMul (PolyRaw.const 3) (hE.comp PolyRaw.length))
  refine polyRaw_graphInstance (PolyRaw.natMul (PolyRaw.const 3) hn) hE
    (PolyRaw.natAdd hK (PolyRaw.const 2)) hK (Polynomial.C 51 * Polynomial.X + Polynomial.C 2)
    ?_ ?_ ?_ <;> intro p <;> have := h1 p <;> have := h2 p <;>
    simp only [length_colorEdges, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] <;> omega

private theorem length_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    n + es.length ≤ (encodeE n es).length := by
  have h : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem ofGraph_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = rsprDistanceDec (bitEncode (ofGraph (encodeE n es, target n es))) := by
  have hlen := length_encodeE n es
  have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hb' : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have hb'' : ∀ e ∈ gad n es, e.1 < 3 * (encodeE n es).length ∧
      e.2 < 3 * (encodeE n es).length ∧ e.1 ≠ e.2 := fun e he => by
    obtain ⟨h1, h2, h3⟩ := hb' e he
    exact ⟨by omega, by omega, h3⟩
  rw [← graphColoringDec_target hb, Bool.eq_iff_iff]
  simp only [MetaMathlibExt.Complexity.NPComplete.GraphColoring.graphColoringDec, rsprDistanceDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right hw]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hb', ← independent_iff_coloring
    (fun e he => ⟨(hb'' e he).1, (hb'' e he).2.1⟩)]
  set L := (encodeE n es).length
  exact (graphInstance_correct (N := 3 * (3 * L)) (k := 3 * L)
    (K := 5 * (3 * L) + 3 * (colorEdges (3 * L) (gad n es)).length)
    (B := 5 * (3 * L) + 3 * (colorEdges (3 * L) (gad n es)).length + 2)
    (colorEdges_valid hb'') (by omega) (by omega)).symm

end Reduction

/-- **SAT reduces to rSPR DISTANCE.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Bordewich and Semple (2005), Theorem 1.1 and Corollary 2.2.
-/
public theorem satDec_polyManyOneRed_rsprDistance :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rsprDistanceDec := by
  open MetaMathlibExt BitstringEncoding Cslib.Complexity.Karp in
  open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop in
  open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness in
  open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Transducer in
  open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode) in
  obtain ⟨F, hF, henc⟩ := polyRaw_ofGraph
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x)) ++ convF (reduceCol x)),
    isPolyTime_reduceCol.comp ((polyPack polyEncode isPolyTime_convF).comp hF), fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol]
  dsimp only
  rw [hx, convF_encodeE, ← PolyRaw.encode_pair, henc]
  exact ofGraph_correct hb

end WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted
