/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresGenusZero
public import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
public import Mathlib.Data.Finset.Sort

/-!
# RNA shape decomposition: pruning

The endpoints retained by pruning are those on crossed arcs or arcs enclosing a crossed endpoint.
This description gives a reversible decomposition into a core and independent noncrossing gaps.

## References

* [T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*
  (§3, Theorem 7 and Corollaries 1–2; §9, equation (18))][LiReidys2016Statistics].
-/

@[expose] public section

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures.GenusZero (sigma_sigma)

/-! ### Elementary insertions on the boundary permutation -/

open MetaMathlibExt Finset Equiv

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition

/-- Join two unpaired vertices by an arc without changing the backbone. -/
def pairAt {n : ℕ} (σ : PartialChordDiagram n) (a b : Fin n) (ha : σ.1 a = a) (hb : σ.1 b = b) :
    PartialChordDiagram n :=
  ⟨σ.1 * swap a b, by
    have hc := mul_swap_eq_swap_mul σ.1 a b
    rw [ha, hb] at hc
    calc
      (σ.1 * swap a b) * (σ.1 * swap a b) = (σ.1 * (swap a b * σ.1)) * swap a b :=
        by simp [mul_assoc]
      _ = 1 := by rw [← hc, ← mul_assoc, σ.2, one_mul, swap_mul_self]⟩

/-- Inserting an arc between unpaired vertices increases the number of arcs by one. -/
lemma arcCount_pairAt {n : ℕ} (σ : PartialChordDiagram n) (a b : Fin n)
    (ha : σ.1 a = a) (hb : σ.1 b = b) (hab : a < b) :
    (pairAt σ a b ha hb).arcCount = σ.arcCount + 1 := by
  let L := univ.filter fun i => i < σ.1 i
  have hnew : (univ.filter fun i => i < (pairAt σ a b ha hb).1 i) = insert a L := by
    apply Finset.ext
    intro i
    rw [Finset.mem_filter, Finset.mem_insert]
    change (_ ∧ i < σ.1 (swap a b i)) ↔ i = a ∨ i ∈ univ.filter _
    rw [Finset.mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
    by_cases hi : i = a
    · subst i
      simp [hb, hab]
    by_cases hj : i = b
    · subst i
      simp [ha, hb, hi, not_lt_of_gt hab]
    simp [swap_apply_of_ne_of_ne hi hj, hi]
  have haL : a ∉ L := by simp [L, ha]
  change #(univ.filter fun i => i < (pairAt σ a b ha hb).1 i) = #L + 1
  rw [hnew, card_insert_of_notMem haL]

/-- Pairing two vertices in the same boundary cycle creates one arc and one boundary cycle. -/
theorem genus_pairAt {n : ℕ} (σ : PartialChordDiagram n) (a b : Fin n) (ha : σ.1 a = a)
    (hb : σ.1 b = b) (hab : a < b) (h : σ.boundaryPerm.SameCycle a b) :
    (pairAt σ a b ha hb).genus = σ.genus := by
  have hperm : (pairAt σ a b ha hb).boundaryPerm = σ.boundaryPerm * swap a b :=
    (mul_assoc ..).symm
  have hc := cycleQuotientCount_mul_swap_of_sameCycle hab.ne h
  have hbnd : (pairAt σ a b ha hb).boundaryCount = σ.boundaryCount + 1 := by
    rwa [PartialChordDiagram.boundaryCount_eq_cycleQuotientCount,
      PartialChordDiagram.boundaryCount_eq_cycleQuotientCount, hperm]
  unfold PartialChordDiagram.genus
  rw [hbnd, arcCount_pairAt _ _ _ _ _ hab]
  omega

/-- An arc joining successive unpaired vertices preserves genus. -/
theorem genus_pairAt_short {n : ℕ} (σ : PartialChordDiagram n) (a b : Fin n) (ha : σ.1 a = a)
    (hb : σ.1 b = b) (hab : a < b) (hs : finRotate n a = b) :
    (pairAt σ a b ha hb).genus = σ.genus := by
  apply genus_pairAt _ _ _ _ _ hab
  have h : σ.boundaryPerm a = b := by rw [PartialChordDiagram.boundaryPerm, Perm.mul_apply, ha, hs]
  rw [← h]
  exact (Perm.SameCycle.refl _ a).apply_right

/-- Placing an arc immediately outside another arc preserves genus. -/
theorem genus_pairAt_parallel {n : ℕ} (σ : PartialChordDiagram n) (a b : Fin n) (ha : σ.1 a = a)
    (hb : σ.1 b = b) (hab : a < b) (hinner : finRotate n (σ.1 (finRotate n a)) = b) :
    (pairAt σ a b ha hb).genus = σ.genus := by
  apply genus_pairAt _ _ _ _ _ hab
  have h : σ.boundaryPerm (σ.boundaryPerm a) = b := by
    simpa only [PartialChordDiagram.boundaryPerm, Perm.mul_apply, ha] using hinner
  rw [← h]
  exact (Perm.SameCycle.refl _ a).apply_right.apply_right

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition

/-! ### The retained endpoints after pruning secondary intervals -/

open MetaMathlibExt Finset
namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Pruning

variable {n : ℕ}

/-- Strict betweenness on the linear backbone. -/
def btw (i j k : Fin n) := i < k ∧ k < j ∨ j < k ∧ k < i

/-- An arc with one end of another arc in its interior and the other end outside. -/
def crossed (s : PartialChordDiagram n) (i : Fin n) :=
  ∃ j, btw i (s.1 i) j ∧ ¬ btw i (s.1 i) (s.1 j)

/-- Keep the endpoints of crossed arcs and of arcs enclosing a crossed endpoint. -/
def keep (s : PartialChordDiagram n) (i : Fin n) :=
  crossed s i ∨ ∃ j, btw i (s.1 i) j ∧ crossed s j

private lemma btw_swap {a b x : Fin n} : btw a b x ↔ btw b a x := or_comm

/-- Both endpoints of a chord are kept or both are discarded. -/
lemma keep_partner {s : PartialChordDiagram n} {i : Fin n} : keep s (s.1 i) ↔ keep s i := by
  simp only [keep, crossed, sigma_sigma, btw_swap (a := s.1 i) (b := i)]

private lemma cross_witness {s : PartialChordDiagram n} {i j : Fin n}
    (hj : btw i (s.1 i) j) (hnot : ¬ btw i (s.1 i) (s.1 j)) : crossed s j := by
  have h₁ : s.1 j ≠ i := fun h => by
    have he := congrArg s.1 h
    rw [sigma_sigma] at he
    unfold btw at hj
    omega
  have h₂ : s.1 j ≠ s.1 i := fun h => by have he := s.1.injective h; unfold btw at hj; omega
  by_cases hi : btw j (s.1 j) i
  · exact ⟨i, hi, by unfold btw at *; omega⟩
  · refine ⟨s.1 i, ?_, by rwa [sigma_sigma]⟩
    unfold btw at *
    omega

/-- A kept chord contains another kept vertex in its strict interior. -/
lemma interior_of_keep {s : PartialChordDiagram n} {i : Fin n} (h : keep s i) :
    ∃ j, btw i (s.1 i) j ∧ keep s j := by
  rcases h with ⟨j, hj, hnot⟩ | ⟨j, hj, hc⟩
  · exact ⟨j, hj, Or.inl (cross_witness hj hnot)⟩
  · exact ⟨j, hj, Or.inl hc⟩

/-- The interior of a discarded chord is closed under pairing and contains no kept vertex. -/
lemma inside_discarded {s : PartialChordDiagram n} {i j : Fin n} (hi : ¬ keep s i)
    (hj : btw i (s.1 i) j) : btw i (s.1 i) (s.1 j) ∧ ¬ keep s j := by
  have hm : btw i (s.1 i) (s.1 j) := by
    by_contra h
    exact hi (Or.inl ⟨j, hj, h⟩)
  refine ⟨hm, ?_⟩
  rintro (hc | ⟨k, hk, hc⟩)
  · exact hi (Or.inr ⟨j, hj, hc⟩)
  · exact hi (Or.inr ⟨k, by unfold btw at *; omega, hc⟩)

/-- The retained vertices contain every collection in which each arc has another collection
member in its interior. This gives the maximality needed to recover the core after inflation. -/
theorem maximal {s : PartialChordDiagram n} (S : Fin n → Prop)
    (hS : ∀ i, S i → ∃ j, btw i (s.1 i) j ∧ S j) (i : Fin n) (hi : S i) : keep s i := by
  by_contra h
  obtain ⟨j, hj, hSj⟩ := hS i hi
  obtain ⟨hm, hn⟩ := inside_discarded h hj
  exact hn (maximal S hS j hSj)
termination_by (max (i : ℕ) (s.1 i) - min (i : ℕ) (s.1 i))
decreasing_by
  unfold btw at hj hm
  simp only [Fin.lt_def] at hj hm
  omega

/-- Number of distinguished vertices strictly to the left of `i`. -/
def rank (C : Finset (Fin n)) (i : Fin n) := (C.filter (· < i)).card

private lemma rank_mono (C : Finset (Fin n)) : Monotone (rank C) := by
  intro a b hab
  exact card_le_card (monotone_filter_right C fun _ _ ha => ha.trans_le hab)

private lemma rank_lt {C : Finset (Fin n)} {a b : Fin n} (ha : a ∈ C) (hab : a < b) :
    rank C a < rank C b := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨monotone_filter_right C fun _ _ h => h.trans hab, ?_⟩
  intro h
  have hm : a ∈ C.filter (· < b) := mem_filter.mpr ⟨ha, hab⟩
  rw [← h, mem_filter] at hm
  exact lt_irrefl _ hm.2

/-- `none` is the distinguished core. The gap of index `k` follows exactly `k` core vertices. -/
def tag (C : Finset (Fin n)) (i : Fin n) : Option ℕ :=
  if i ∈ C then none else some (rank C i)

private lemma rank_eq_of_no_core {C : Finset (Fin n)} {i j : Fin n} (hi : i ∉ C) (hj : j ∉ C)
    (h : ∀ k, btw i j k → k ∉ C) : rank C i = rank C j := by
  unfold rank
  congr 1
  ext k
  rw [mem_filter, mem_filter]
  by_cases hk : k ∈ C
  · have h₁ : k ≠ i := fun he => hi (he ▸ hk)
    have h₂ : k ≠ j := fun he => hj (he ▸ hk)
    have h₃ : ¬ btw i j k := fun hb => h k hb hk
    unfold btw at h₃
    exact and_congr_right' (by omega)
  · simp [hk]

/-- Each individual gap is convex in the backbone order. -/
lemma tag_between {C : Finset (Fin n)} {i j k : Fin n} {p : ℕ}
    (hi : tag C i = some p) (hj : tag C j = some p) (hk : btw i j k) : tag C k = some p := by
  have ranks {x : Fin n} (hx : tag C x = some p) : rank C x = p := by
    by_cases hm : x ∈ C
    · simp [tag, hm] at hx
    · simpa [tag, hm] using hx
  have hri := ranks hi
  have hrj := ranks hj
  obtain hor | hor := hk
  all_goals
    have h₁ := rank_mono C hor.1.le
    have h₂ := rank_mono C hor.2.le
    have hm : k ∉ C := fun hm => by have h₃ := rank_lt hm hor.2; omega
    simp [tag, hm, show rank C k = p by omega]

open Classical in
/-- The kept vertices of the backbone. -/
noncomputable def coreSet (s : PartialChordDiagram n) := univ.filter (keep s)

/-- Membership in the core is the crossing-witness condition. -/
@[simp] lemma mem_core {s : PartialChordDiagram n} {i : Fin n} : i ∈ coreSet s ↔ keep s i := by
  classical
  simp [coreSet]

/-- Core endpoints are paired together and every gap is invariant under pairing. -/
lemma tag_partner (s : PartialChordDiagram n) (i : Fin n) : tag (coreSet s) (s.1 i) = tag (coreSet
    s) i := by
  by_cases hi : keep s i
  · simp [tag, keep_partner, hi]
  · have hj : ¬ keep s (s.1 i) := fun h => hi (keep_partner.mp h)
    have he := rank_eq_of_no_core (C := coreSet s) (i := i) (j := s.1 i)
      (by simpa using hi) (by simpa using hj) (fun k hk => by
        simpa using (inside_discarded hi hk).2)
    simp [tag, hi, hj, he]

/-- Vertices in one specified core or gap piece. -/
abbrev V (C : Finset (Fin n)) (p : Option ℕ) := {i : Fin n // tag C i = p}
/-- Involutions internal to each piece of the partition. -/
abbrev Pieces (C : Finset (Fin n)) := ∀ p, {τ : Equiv.Perm (V C p) // τ * τ = 1}

/-- Partners lie in the same piece. -/
def Preserves (C : Finset (Fin n)) (s : PartialChordDiagram n) := ∀ i, tag C (s.1 i) = tag C i

/-- Restrict a piece-preserving involution to every piece. -/
def extract {C : Finset (Fin n)} (s : PartialChordDiagram n) (h : Preserves C s) : Pieces C :=
  fun p => ⟨s.1.subtypePerm (fun i => (h i).symm ▸ Iff.rfl : ∀ i, tag C (s.1 i) = p ↔ tag C i = p),
    by
    ext i
    exact congrArg Fin.val (sigma_sigma s i.val)⟩

/-- Act at a vertex by the local involution of its piece. -/
def glueFun {C : Finset (Fin n)} (F : Pieces C) (i : Fin n) : Fin n :=
  ((F (tag C i)).val ⟨i, rfl⟩).val

private lemma glue_at {C : Finset (Fin n)} (F : Pieces C) {p : Option ℕ} (x : V C p) :
    glueFun F x.val = ((F p).val x).val := by
  rcases x with ⟨i, rfl⟩
  rfl

/-- Assembling the local involutions produces an involution. -/
lemma glue_invol {C : Finset (Fin n)} (F : Pieces C) : Function.Involutive (glueFun F) := by
  intro i
  let x : V C (tag C i) := ⟨i, rfl⟩
  change glueFun F (((F _).val x).val) = i
  rw [glue_at]
  exact congrArg Subtype.val (DFunLike.congr_fun (F _).property x)

/-- Assemble the core and gap involutions on the full backbone. -/
def glue {C : Finset (Fin n)} (F : Pieces C) : PartialChordDiagram n :=
  ⟨(glue_invol F).toPerm _, Equiv.ext (glue_invol F)⟩

/-- The assembled pairing preserves all of its specified pieces. -/
lemma glue_preserves {C : Finset (Fin n)} (F : Pieces C) : Preserves C (glue F) :=
  fun i => ((F (tag C i)).val ⟨i, rfl⟩).property

/-- Piece-preserving pairings correspond to independent local involutions. -/
def partsEquiv (C : Finset (Fin n)) : {s : PartialChordDiagram n // Preserves C s} ≃ Pieces C where
  toFun x := extract x.val x.property
  invFun F := ⟨glue F, glue_preserves F⟩
  left_inv _ := by apply Subtype.ext; apply Subtype.ext; ext i; rfl
  right_inv F := by
    funext p
    apply Subtype.ext
    ext1 i
    exact Subtype.ext (glue_at F i)

private lemma tag_none {C : Finset (Fin n)} {i : Fin n} : tag C i = none ↔ i ∈ C := by
  simp [tag]

/-- The core has no unpaired vertex or short arc. Every other piece is noncrossing in its own
linear order. These are local conditions on the pieces, not conditions on their assembly. -/
def Reduced {C : Finset (Fin n)} (F : Pieces C) : Prop :=
  (∀ a : V C none, ∃ b : V C none, btw a.val (((F none).val a).val) b.val) ∧
  ∀ (p : ℕ) (a b : V C (some p)), btw a.val (((F (some p)).val a).val) b.val →
    btw a.val (((F (some p)).val a).val) (((F (some p)).val b).val)

/-- The core and gaps of the intrinsic pruning satisfy the reduced-piece conditions. -/
lemma extract_reduced (s : PartialChordDiagram n) : Reduced (extract s (tag_partner s)) := by
  constructor
  · intro a
    obtain ⟨b, hb, hkeep⟩ := interior_of_keep (mem_core.mp (tag_none.mp a.property))
    exact ⟨⟨b, tag_none.mpr (mem_core.mpr hkeep)⟩, hb⟩
  · intro p a b hab
    apply (inside_discarded (s := s) (i := a.val) (j := b.val) ?_ hab).1
    intro hk
    have hh := tag_none.mpr (mem_core.mpr hk)
    rw [a.property] at hh
    contradiction

private lemma gap_uncrossed {C : Finset (Fin n)} {F : Pieces C} (hr : Reduced F)
    {i : Fin n} {p : ℕ} (hi : tag C i = some p) : ¬ crossed (glue F) i := by
  rintro ⟨j, hj, hnot⟩
  have hp := glue_preserves F i
  have hjp := tag_between hi (hp.trans hi) hj
  let a : V C (some p) := ⟨i, hi⟩
  let b : V C (some p) := ⟨j, hjp⟩
  have ha : (glue F).1 i = ((F (some p)).1 a).val := glue_at F a
  have hb : (glue F).1 j = ((F (some p)).1 b).val := glue_at F b
  rw [ha] at hj
  rw [ha, hb] at hnot
  exact hnot (hr.2 p a b hj)

/-- Assembling reduced pieces recovers the exact prescribed core set. -/
lemma core_glue {C : Finset (Fin n)} {F : Pieces C} (hr : Reduced F) :
    coreSet (glue F) = C := by
  ext i
  rw [mem_core]
  constructor
  · intro hi
    by_contra hm
    have htag : tag C i = some (rank C i) := by simp [tag, hm]
    rcases hi with hc | ⟨j, hj, hc⟩
    · exact gap_uncrossed hr htag hc
    · exact gap_uncrossed hr (tag_between htag ((glue_preserves F i).trans htag) hj) hc
  · apply maximal (· ∈ C)
    intro j hj
    let a : V C none := ⟨j, tag_none.mpr hj⟩
    obtain ⟨b, hb⟩ := hr.1 a
    exact ⟨b.val, by rwa [show (glue F).1 j = ((F none).1 a).val from glue_at F a],
      tag_none.mp b.property⟩

/-- Exact pruning bijection on a fixed backbone with a specified set of retained vertices. -/
noncomputable def pruneEquiv (C : Finset (Fin n)) :
    {s : PartialChordDiagram n // coreSet s = C} ≃ {F : Pieces C // Reduced F} where
  toFun := fun ⟨s, he⟩ => he ▸ ⟨extract s (tag_partner s), extract_reduced s⟩
  invFun F := ⟨glue F.val, core_glue F.property⟩
  left_inv := by
    rintro ⟨s, he⟩
    subst C
    apply Subtype.ext
    apply Subtype.ext
    ext j
    rfl
  right_inv := by
    rintro ⟨F, hF⟩
    apply Subtype.ext
    have he := core_glue hF
    have alg {s : PartialChordDiagram n} (hc : coreSet s = C) (hp : Preserves C s) :
        (hc ▸ (⟨extract s (tag_partner s), extract_reduced s⟩ : {G // @Reduced n (coreSet s)
          G})).val =
          extract s hp := by subst C; rfl
    exact (alg he (glue_preserves F)).trans ((partsEquiv C).right_inv F)

/-- Unpruning the pieces acts on each physical vertex by exactly the specified local involution. -/
lemma assemble_apply {C : Finset (Fin n)} (F : {F : Pieces C // Reduced F}) {p : Option ℕ} (i
    : V C p) :
    ((pruneEquiv C).symm F).val.val i.val = ((F.val p).val i).val := glue_at F.val i

private lemma crossed_mate {s : PartialChordDiagram n} {i : Fin n} : crossed s (s.val i) ↔
    crossed s i := by
  simp only [crossed, sigma_sigma, btw_swap (a := s.1 i) (b := i)]

/-- Two consecutive parallel arcs survive pruning together, including when one surrounds a
crossing but is not crossed itself. -/
lemma keep_parallel {s : PartialChordDiagram n} {a b i j : Fin n} (ha : s.val a = b) (hi : s.val i
    = j)
    (h₁ : (a : ℕ) + 1 = i) (h₂ : (j : ℕ) + 1 = b) (hij : i < j) : keep s a ↔ keep s i := by
  have hj : s.val j = i := by rw [← hi, sigma_sigma]
  have hc : crossed s a → crossed s i := by
    rintro ⟨t, ht, ht'⟩
    rw [ha] at ht ht'
    have hti : t ≠ i := by rintro rfl; rw [hi] at ht'; unfold btw at *; omega
    have htj : t ≠ j := by rintro rfl; rw [hj] at ht'; unfold btw at *; omega
    exact ⟨t, by rw [hi]; unfold btw at *; omega, by rw [hi]; unfold btw at *; omega⟩
  constructor
  · rintro (h|⟨t, ht, hx⟩)
    · exact Or.inl (hc h)
    · rw [ha] at ht
      by_cases hti : t = i
      · exact Or.inl (hti ▸ hx)
      by_cases htj : t = j
      · exact Or.inl (crossed_mate.mp (hi ▸ (htj ▸ hx)))
      exact Or.inr ⟨t, by rw [hi]; unfold btw at *; omega, hx⟩
  · rintro (h|⟨t, ht, hx⟩)
    · exact Or.inr ⟨i, by rw [ha]; unfold btw; omega, h⟩
    · rw [hi] at ht
      exact Or.inr ⟨t, by rw [ha]; unfold btw at *; omega, hx⟩

/-- Adjacent parallel arcs lie either together in the core or together in one secondary interval. -/
theorem tag_parallel {s : PartialChordDiagram n} {a b i j : Fin n} (ha : s.val a = b) (hi : s.val i
    = j)
    (h₁ : (a : ℕ) + 1 = i) (h₂ : (j : ℕ) + 1 = b) (hij : i < j) :
    tag (coreSet s) a = tag (coreSet s) i := by
  have he := keep_parallel ha hi h₁ h₂ hij
  by_cases h : keep s a
  · simp [tag, h, he.mp h]
  · have hni := mt he.mpr h
    have hh := rank_eq_of_no_core (C := coreSet s) (i := a) (j := i) (by simpa using h)
      (by simpa using hni) (by intro k hk; unfold btw at hk; omega)
    simp [tag, h, hni, hh]

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Pruning

/-! ### Erasing secondary arcs on a fixed backbone -/

open MetaMathlibExt Finset Equiv
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Erasing
variable {n : ℕ}

/-- Keep exactly the pairs on the invariant set `K`; other vertices stay on the backbone
unpaired. -/
def mask (s : PartialChordDiagram n) (K : Finset (Fin n)) (hK : ∀ i, i ∈ K ↔ s.1 i ∈ K) :
    PartialChordDiagram n :=
  let f := fun i => if i ∈ K then s.1 i else i
  let hf : Function.Involutive f := fun i => by
    by_cases hi : i ∈ K <;> simp [f, hi, (hK i).mp, sigma_sigma]
  ⟨hf.toPerm f, Equiv.ext hf⟩

private lemma mask_apply (s : PartialChordDiagram n) (K : Finset (Fin n)) (hK) (i : Fin n) :
    (mask s K hK).val i = if i ∈ K then s.1 i else i := rfl

/-- The complement of a chord's two endpoints is invariant under the pairing. -/
lemma stable_pair (s : PartialChordDiagram n) {a b : Fin n} (hab : s.1 a = b) {i : Fin n} :
    i ∈ ({a, b} : Finset _)ᶜ ↔ s.1 i ∈ ({a, b} : Finset _)ᶜ := by
  have hba : s.1 b = a := by rw [← hab, sigma_sigma]
  simp only [mem_compl, mem_insert, mem_singleton]
  constructor
  · rintro h (ha|hb)
    · exact h (Or.inr (s.1.injective (ha.trans hba.symm)))
    · exact h (Or.inl (s.1.injective (hb.trans hab.symm)))
  · rintro h (rfl|rfl) <;> simp_all

/-- Replace the specified chord by two unpaired vertices without renumbering. -/
def unpair (s : PartialChordDiagram n) (a b : Fin n) (h : s.1 a = b) :=
  mask s ({a, b} : Finset _)ᶜ (fun _ => stable_pair s h)

/-- Unpairing changes only the values at the two endpoints. -/
lemma unpair_apply (s : PartialChordDiagram n) (a b : Fin n) (h : s.1 a = b) (i : Fin n) :
    (unpair s a b h).val i = if i = a ∨ i = b then i else s.val i := by
  rw [unpair, mask_apply]
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]

private lemma pair_unpair (s : PartialChordDiagram n) (a b : Fin n) (h : s.1 a = b) :
    pairAt (unpair s a b h) a b (by simp [unpair_apply]) (by simp [unpair_apply]) = s := by
  apply Subtype.ext
  ext1 i
  change (unpair s a b h).1 (swap a b i) = s.1 i
  by_cases ha : i = a
  · subst i; simp [unpair_apply, h]
  by_cases hb : i = b
  · subst i; simp [unpair_apply, ← h, sigma_sigma]
  simp [swap_apply_of_ne_of_ne ha hb, unpair_apply, ha, hb]

private lemma rot_step {a b : Fin n} (h : (b : ℕ) = a + 1) : finRotate n a = b := by
  cases n with
  | zero => exact a.elim0
  | succ k =>
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    · omega
    · intro he
      have hb := b.isLt
      rw [he, Fin.val_last] at h
      omega

/-- The boundary walk crosses an interval of unpaired vertices from left to right. -/
lemma face_for_empty_interval {s : PartialChordDiagram n} (a b : Fin n) (hab : a ≤ b)
    (hun : ∀ i, a ≤ i → i < b → s.val i = i) : s.boundaryPerm.SameCycle a b := by
  by_cases he : a = b
  · subst b; exact Equiv.Perm.SameCycle.refl ..
  let c : Fin n := ⟨b - 1, by have h := b.isLt; omega⟩
  have hc : (c : ℕ) = b - 1 := rfl
  have hle : a ≤ c := by omega
  have hlt : c < b := by omega
  have hf := face_for_empty_interval a c hle (fun i h₁ h₂ => hun i h₁ (h₂.trans hlt))
  have hnext : s.boundaryPerm c = b := by
    rw [PartialChordDiagram.boundaryPerm, Perm.mul_apply, hun c hle hlt, rot_step (by omega : (b
      : ℕ) = c + 1)]
  rwa [← hnext, Perm.sameCycle_apply_right]
termination_by (b : ℕ)

/-- Every discarded arc encloses only discarded vertices, all paired inside its interval. -/
def ClosedDiscarded (s : PartialChordDiagram n) (K : Finset (Fin n)) :=
  ∀ i ∉ K, ∀ j, Pruning.btw i (s.1 i) j → Pruning.btw i (s.1 i) (s.1 j) ∧ j ∉ K

private lemma min_discarded {s : PartialChordDiagram n} {K : Finset (Fin n)}
    (hs : ∀ i, i ∈ K ↔ s.1 i ∈ K) (hc : ClosedDiscarded s K) (hex : ∃ i ∉ K, i < s.1 i) :
    ∃ a ∉ K, a < s.1 a ∧ ∀ i, a < i → i < s.1 a → s.val i = i := by
  let D := univ.filter fun i => i ∉ K ∧ i < s.1 i
  have hD : D.Nonempty := by obtain ⟨i, hi, hh⟩ := hex; exact ⟨i, by simp [D, hi, hh]⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image D (fun i => (s.1 i : ℕ) - i) hD
  obtain ⟨haK, halt⟩ : a ∉ K ∧ a < s.1 a := by simpa [D] using ha
  refine ⟨a, haK, halt, ?_⟩
  intro i hi hb
  obtain ⟨hm, hk⟩ := hc a haK i (Or.inl ⟨hi, hb⟩)
  change _ ∨ _ at hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hsk := mt (hs i).mpr hk
    have hh := hmin (s.1 i) (by simp [D, hsk, sigma_sigma, h])
    rw [sigma_sigma] at hh
    omega
  · have hh := hmin i (by simp [D, hk, h])
    omega

private lemma unpair_preserves_genus_of_inner_fixed {s : PartialChordDiagram n}
    (a b : Fin n) (h : s.1 a = b) (hab : a < b) (hem : ∀ i, a < i → i < b → s.val i = i) :
    (unpair s a b h).genus = s.genus ∧ (unpair s a b h).arcCount + 1 = s.arcCount := by
  let t := unpair s a b h
  have ha : t.1 a = a := by simp [t, unpair_apply]
  have hb : t.1 b = b := by simp [t, unpair_apply]
  have hface := face_for_empty_interval (s := t) a b hab.le (by
    intro i hi hl
    rcases eq_or_lt_of_le hi with rfl | hh
    · exact ha
    · simp [t, unpair_apply, hh.ne', hl.ne, hem i hh hl])
  have hg := genus_pairAt t a b ha hb hab hface
  have hcnt := arcCount_pairAt t a b ha hb hab
  rw [pair_unpair] at hg hcnt
  exact ⟨hg.symm, hcnt.symm⟩

/-- Erasing secondary arcs preserves the genus before deleting the unpaired vertices. -/
theorem genus_mask (s : PartialChordDiagram n) (K : Finset (Fin n))
    (hs : ∀ i, i ∈ K ↔ s.1 i ∈ K) (hc : ClosedDiscarded s K) :
    s.genus = (mask s K hs).genus := by
  by_cases hex : ∃ i ∉ K, i < s.1 i
  · obtain ⟨a, ha, hab, hem⟩ := min_discarded hs hc hex
    let b := s.1 a
    let t := unpair s a b rfl
    have hb : b ∉ K := mt (hs a).mpr ha
    have hu (i : Fin n) : t.1 i = if i = a ∨ i = b then i else s.1 i := unpair_apply ..
    have hts : ∀ i, i ∈ K ↔ t.1 i ∈ K := fun i => by rw [hu]; split <;> first | rfl | exact hs i
    have htc : ClosedDiscarded t K := by
      intro i hi j hj
      rw [hu] at hj ⊢
      split at hj
      · unfold Pruning.btw at hj; omega
      · rename_i hn
        have hj' := hc i hi j hj
        rw [ite_eq_right hn, hu j]
        split <;> tauto
    have hh := unpair_preserves_genus_of_inner_fixed a b rfl hab hem
    have hsmall : t.arcCount < s.arcCount := Nat.lt_of_succ_le hh.2.le
    have hrec := genus_mask t K hts htc
    have he : mask t K hts = mask s K hs := by
      apply Subtype.ext
      ext1 i
      rw [mask_apply, mask_apply]
      by_cases hmem : i ∈ K
      · simp [hmem, hu, show i ≠ a by rintro rfl; exact ha hmem,
          show i ≠ b by rintro rfl; exact hb hmem]
      · simp [hmem]
    exact hh.1.symm.trans (hrec.trans (congrArg PartialChordDiagram.genus he))
  · have he : mask s K hs = s := by
      apply Subtype.ext
      ext1 i
      rw [mask_apply]
      split
      · rfl
      · rename_i hi
        rcases lt_trichotomy i (s.1 i) with h|h|h
        · exact False.elim (hex ⟨i, hi, h⟩)
        · exact h
        · exact False.elim (hex ⟨s.1 i, mt (hs i).mpr hi, by rwa [sigma_sigma]⟩)
    rw [he]
termination_by s.arcCount

/-- Erasing everything outside the retained vertices preserves the genus on the original
backbone. -/
theorem genus_mask_core (s : PartialChordDiagram n) : s.genus =
    (mask s (Pruning.coreSet s) (fun i => by simp [Pruning.keep_partner])).genus := by
  apply genus_mask
  intro i hi j hj
  simpa using Pruning.inside_discarded (by simpa using hi : ¬ Pruning.keep s i) hj

/-- An interval with no crossing has genus zero, including the empty interval. -/
theorem genus_zero_of_noncrossing (s : PartialChordDiagram n) (h : ∀ i, ¬ Pruning.crossed s i) :
    s.genus = 0 := by
  have hK : ∀ i : Fin n, i ∈ (∅ : Finset _) ↔ s.1 i ∈ (∅ : Finset _) := by simp
  have hc : ClosedDiscarded s ∅ := by
    intro i _ j hj
    exact ⟨by by_contra hh; exact h i ⟨j, hj, hh⟩, Finset.notMem_empty j⟩
  rw [genus_mask s ∅ hK hc, PartialChordDiagram.genus_eq_setPartitionGenus]
  have he : (mask s ∅ hK).1 = 1 := by ext1 i; simp [mask_apply]
  rw [he, setPartitionGenus_one]

/-- Every omitted left endpoint has its next parallel chord immediately inside it. -/
def ParallelExtras (s : PartialChordDiagram n) (K : Finset (Fin n)) :=
  ∀ a ∉ K, a < s.1 a → ∃ i j : Fin n, (i : ℕ) = a + 1 ∧ (j : ℕ) + 1 = s.1 a ∧ i < j ∧ s.1 i = j

/-- Collapsing ladders by erasing outer parallel arcs preserves the genus on the fixed backbone. -/
theorem genus_mask_parallel (s : PartialChordDiagram n) (K : Finset (Fin n))
    (hs : ∀ i, i ∈ K ↔ s.1 i ∈ K) (hc : ParallelExtras s K) :
    s.genus = (mask s K hs).genus := by
  let D := univ.filter fun i => i ∉ K ∧ i < s.1 i
  by_cases hex : D.Nonempty
  · let a := D.min' hex
    have hm : a ∉ K ∧ a < s.1 a := by simpa [D] using min'_mem D hex
    let b := s.1 a
    let t := unpair s a b rfl
    have hb : b ∉ K := mt (hs a).mpr hm.1
    have hu (i : Fin n) : t.1 i = if i = a ∨ i = b then i else s.1 i := unpair_apply ..
    have ha' : t.val a = a := by simp [hu]
    have hb' : t.val b = b := by simp [hu]
    obtain ⟨i, j, hi, hj, hij, hpair⟩ := hc a hm.1 hm.2
    have hbi : i < b := by dsimp [b]; omega
    have hinner : finRotate n (t.1 (finRotate n a)) = b := by
      rw [rot_step hi, hu, ite_eq_right (by omega), hpair, rot_step hj.symm]
    have hg := genus_pairAt_parallel t a b ha' hb' hm.2 hinner
    have hcnt := arcCount_pairAt t a b ha' hb' hm.2
    rw [pair_unpair] at hg hcnt
    have ht : ∀ x, x ∈ K ↔ t.1 x ∈ K := fun x => by rw [hu]; split <;> first | rfl | exact hs x
    have htc : ParallelExtras t K := by
      intro x hx hlt
      rw [hu] at hlt ⊢
      split at hlt
      · exact (lt_irrefl _ hlt).elim
      · rename_i hn
        rw [ite_eq_right hn]
        obtain ⟨y, z, hy, hz, hyz, hy'⟩ := hc x hx hlt
        have hax : a ≤ x := min'_le D x (by simp [D, hx, hlt])
        have hby : y ≠ b := by
          rintro rfl
          have h0 : s.1 b = a := sigma_sigma s a
          rw [h0] at hy'
          omega
        exact ⟨y, z, hy, hz, hyz, by rw [hu, ite_eq_right (by omega), hy']⟩
    have hsmall : t.arcCount < s.arcCount := by omega
    have hrec := genus_mask_parallel t K ht htc
    have he : mask t K ht = mask s K hs := by
      apply Subtype.ext
      ext1 x
      rw [mask_apply, mask_apply]
      by_cases hx : x ∈ K
      · simp [hx, hu, show x ≠ a by rintro rfl; exact hm.1 hx,
          show x ≠ b by rintro rfl; exact hb hx]
      · simp [hx]
    exact hg.trans (hrec.trans (congrArg PartialChordDiagram.genus he))
  · apply genus_mask
    intro i hi j hj
    have hfix : s.1 i = i := by
      by_contra hn
      apply hex
      rcases lt_or_gt_of_ne hn with h | h
      · exact ⟨s.1 i, by simp [D, sigma_sigma, h, mt (hs i).mpr hi]⟩
      · exact ⟨i, by simp [D, h, hi]⟩
    rw [hfix] at hj
    unfold Pruning.btw at hj
    omega
termination_by s.arcCount

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Erasing
