/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.PhylogeneticTreeSpaceDefs
public import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-!
# Vistal subdivisions in squared tree coordinates

We work directly with the bipartite incompatibility relation. For generic coordinates a
minimum-ratio cut gives the first support block; removing it leaves the same problem at
higher ratios. This gives coverage by taking closures.

To compare two closed facets we charge a price per unit of source mass. The maximum gain
from selecting incompatible splits and paying for their source neighbours is a sum of
positive parts, one per block. Inside a single facet this optimisation splits across a sum
of two points, after splitting the price as well. At the breakpoints of the other facet
this forces each summand to satisfy that facet's inequalities.
-/

@[expose] public section

namespace WantedExt.Biology.VistalSubdivisionWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted

/-- `Split n` is the type `Finset (Fin (n + 1))`; a split of the leaves `Fin (n + 1)` is
represented by its side not containing the leaf `0`. -/
abbrev Split (n : ℕ) := Finset (Fin (n + 1))

/-- `Coordinates n` is the type `Split n → ℝ` of real-valued functions on `Split n`. -/
abbrev Coordinates (n : ℕ) := Split n → ℝ

/-- The coordinatewise squaring map from BHV tree space. -/
def square {n : ℕ} (X : TreeSpace n) : Coordinates n := fun e => X.1 e ^ 2

/-- The range of `square`: the set of the vectors `square X` for `X : TreeSpace n`. -/
def squaredTreeSpace (n : ℕ) : Set (Coordinates n) := Set.range (square (n := n))

/-- The splits indexing a natural orthant are thick and pairwise compatible. -/
def IsOrthant {n : ℕ} (E : Finset (Split n)) : Prop :=
  (∀ e ∈ E, IsThick n e) ∧ ∀ e ∈ E, ∀ f ∈ E, Compatible e f

/-- A maximal natural orthant: an orthant index set `E` that no larger orthant index set
contains. -/
def IsMaximalOrthant {n : ℕ} (E : Finset (Split n)) : Prop :=
  IsOrthant E ∧ ∀ D : Finset (Split n), IsOrthant D → E ⊆ D → D = E

/-- The set of the `ξ : Coordinates n` with `0 ≤ ξ e` for every `e` and `ξ e = 0` for every
`e ∉ E`. -/
def orthant {n : ℕ} (E : Finset (Split n)) : Set (Coordinates n) :=
  {ξ | (∀ e, 0 ≤ ξ e) ∧ ∀ e, e ∉ E → ξ e = 0}

/-- The sum `∑ e ∈ A, ξ e` of the coordinates of `ξ` over `A`. -/
def mass {n : ℕ} (ξ : Coordinates n) (A : Finset (Split n)) : ℝ := ∑ e ∈ A, ξ e

/-- Positive-ratio support blocks `A = (A₁, …, A_k)`, `B = (B₁, …, B_k)` for the source tree `T`
and the orthant index set `E`: every block is nonempty; the `A i` together are the splits
`e ∈ E` incompatible with some split `f` of positive length in `T`; the `B i` together are the
splits `f` of positive length in `T` incompatible with some `e ∈ E`; the `A i` are pairwise
disjoint, and so are the `B i`; and (P1): for `j < i`, every split of `A i` is compatible with
every split of `B j` (Miller–Owen–Provan, Theorem 1.2 and Remark 1.5, arXiv:1211.7046v2
numbering) (not read; unverified). -/
def IsPositiveSupport {n k : ℕ} (T : TreeSpace n) (E : Finset (Split n))
    (A B : Fin k → Finset (Split n)) : Prop :=
  (∀ i, (A i).Nonempty ∧ (B i).Nonempty) ∧
    (∀ e, (∃ i, e ∈ A i) ↔ e ∈ E ∧ ∃ f, 0 < T.1 f ∧ ¬ Compatible e f) ∧
    (∀ f, (∃ i, f ∈ B i) ↔ 0 < T.1 f ∧ ∃ e ∈ E, ¬ Compatible e f) ∧
    (∀ i j, i ≠ j → Disjoint (A i) (A j) ∧ Disjoint (B i) (B j)) ∧
    ∀ i j, j < i → ∀ e ∈ A i, ∀ f ∈ B j, Compatible e f

/-- Strict (P2) in squared coordinates: for `i < j`,
`mass (square T) (B j) * mass ξ (A i) < mass (square T) (B i) * mass ξ (A j)`, the source
masses coming from the fixed tree `T`. -/
def IsStrictP2 {n k : ℕ} (T : TreeSpace n) (ξ : Coordinates n)
    (A B : Fin k → Finset (Split n)) : Prop :=
  ∀ i j, i < j → mass (square T) (B j) * mass ξ (A i) <
    mass (square T) (B i) * mass ξ (A j)

/-- (P3): for each block `i` and subsets `I ⊆ A i`, `J ⊆ B i` such that every split of `I` is
compatible with every split of `J`,
`mass (square T) J * mass ξ I ≤ mass (square T) (B i \ J) * mass ξ (A i \ I)`, strictly when
`I`, `A i \ I`, `J` and `B i \ J` are all nonempty (Miller–Owen–Provan, Proposition 3.5,
arXiv:1211.7046v2 numbering) (not read; unverified). -/
def IsStrictP3 {n k : ℕ} (T : TreeSpace n) (ξ : Coordinates n)
    (A B : Fin k → Finset (Split n)) : Prop :=
  ∀ i, ∀ I ⊆ A i, ∀ J ⊆ B i, (∀ e ∈ I, ∀ f ∈ J, Compatible e f) →
    mass (square T) J * mass ξ I ≤ mass (square T) (B i \ J) * mass ξ (A i \ I) ∧
      (I.Nonempty → (A i \ I).Nonempty → J.Nonempty → (B i \ J).Nonempty →
        mass (square T) J * mass ξ I < mass (square T) (B i \ J) * mass ξ (A i \ I))

/-- The vistal facet of `T`, `E`, `A`, `B`: the closure of the set of `ξ` in `orthant E` with
`ξ e > 0` for `e ∈ E` such that `A`, `B` is a positive support satisfying strict (P2) and (P3)
at `ξ` (Miller–Owen–Provan, Definitions 3.3–3.4, arXiv:1211.7046v2 numbering)
(not read; unverified). -/
def vistalFacet {n k : ℕ} (T : TreeSpace n) (E : Finset (Split n))
    (A B : Fin k → Finset (Split n)) : Set (Coordinates n) :=
  closure {ξ | ξ ∈ orthant E ∧ (∀ e ∈ E, 0 < ξ e) ∧ IsPositiveSupport T E A B ∧
    IsStrictP2 T ξ A B ∧ IsStrictP3 T ξ A B}

/-- The vistal cells of `T`: the exposed faces `F` (the empty face included) of the nonempty
vistal facets `vistalFacet T E A B` over maximal orthant index sets `E` and blocks `A`, `B`
(Miller–Owen–Provan, Theorems 3.25 and 3.30, arXiv:1211.7046v2 numbering) (not read; unverified). -/
def vistalCells {n : ℕ} (T : TreeSpace n) : Set (Set (Coordinates n)) :=
  {F | ∃ E : Finset (Split n), IsMaximalOrthant E ∧
    ∃ (k : ℕ) (A B : Fin k → Finset (Split n)),
      (vistalFacet T E A B).Nonempty ∧ IsExposed ℝ (vistalFacet T E A B) F}

/-- The multivistal cells of the sources `T i`: the empty set, and the sets
`orthant E ∩ ⋂ i, V i` for an orthant index set `E` and vistal cells `V i ∈ vistalCells (T i)`. -/
def multivistalCells {n r : ℕ} (T : Fin r → TreeSpace n) : Set (Set (Coordinates n)) :=
  {C | C = ∅ ∨ ∃ E : Finset (Split n), IsOrthant E ∧
    ∃ V : Fin r → Set (Coordinates n), (∀ i, V i ∈ vistalCells (T i)) ∧
      C = orthant E ∩ ⋂ i, V i}

/-- A polyhedral cone is cut out by finitely many homogeneous linear inequalities.
The empty face is allowed. -/
def IsPolyhedralCone {n : ℕ} (C : Set (Coordinates n)) : Prop :=
  C = ∅ ∨ ∃ (m : ℕ) (L : Fin m → Coordinates n →ₗ[ℝ] ℝ),
    C = {ξ | ∀ i, 0 ≤ L i ξ}

/-- A finite polyhedral subdivision of squared BHV space: finitely many cells, each a polyhedral
cone; their union is `squaredTreeSpace n`; every exposed face of a cell is a cell; the
intersection of two cells is an exposed face of each; and every cell lies in some natural
orthant `orthant E` (Miller–Owen–Provan, Definitions 3.27 and 3.29, arXiv:1211.7046v2
numbering) (not read; unverified). -/
def IsVistalSubdivision {n : ℕ} (cells : Set (Set (Coordinates n))) : Prop :=
  cells.Finite ∧
    (∀ C ∈ cells, IsPolyhedralCone C) ∧
    ⋃₀ cells = squaredTreeSpace n ∧
    (∀ C ∈ cells, ∀ F, IsExposed ℝ C F → F ∈ cells) ∧
    (∀ C ∈ cells, ∀ D ∈ cells, IsExposed ℝ C (C ∩ D) ∧ IsExposed ℝ D (C ∩ D)) ∧
    ∀ C ∈ cells, ∃ E : Finset (Split n), IsOrthant E ∧ C ⊆ orthant E

open Filter Topology

variable {n k : ℕ} {E : Finset (Split n)} {C D F : Set (Coordinates n)}

/-! ## Exposed faces of finite inequality systems -/

private abbrev Form (n : ℕ) := Coordinates n →ₗ[ℝ] ℝ

private def system (L : Finset (Form n)) : Set (Coordinates n) :=
  {x | ∀ l ∈ L, 0 ≤ l x}

private def HasSystem (C : Set (Coordinates n)) : Prop := ∃ L, C = system L

private theorem HasSystem.poly (h : HasSystem C) : IsPolyhedralCone C := by
  obtain ⟨L, rfl⟩ := h
  refine Or.inr ⟨_, fun i => (L.equivFin.symm i).val, ?_⟩
  ext x
  exact ⟨fun hx i => hx _ (L.equivFin.symm i).property, fun hx l hl => by
    simpa using hx (L.equivFin ⟨l, hl⟩)⟩

private theorem IsPolyhedralCone.rep (h : IsPolyhedralCone C) (hc : C.Nonempty) : HasSystem C := by
  classical
  obtain rfl | ⟨m, L, rfl⟩ := h
  · exact (Set.not_nonempty_empty hc).elim
  exact ⟨Finset.univ.image L, by ext; simp [system]⟩

private theorem HasSystem.closed (h : HasSystem C) : IsClosed C := by
  obtain ⟨L, rfl⟩ := h
  simp only [system, Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ =>
    isClosed_le continuous_const l.continuous_of_finiteDimensional

private theorem HasSystem.add (h : HasSystem C) {x y} (hx : x ∈ C) (hy : y ∈ C) : x + y ∈ C := by
  obtain ⟨L, rfl⟩ := h
  intro l hl
  rw [map_add]
  exact add_nonneg (hx l hl) (hy l hl)

private theorem HasSystem.inter (h : HasSystem C) (g : HasSystem D) : HasSystem (C ∩ D) := by
  classical
  obtain ⟨L, rfl⟩ := h
  obtain ⟨M, rfl⟩ := g
  exact ⟨L ∪ M, by ext; simp [system, or_imp, forall_and]⟩

private theorem system_all {ι : Type} [Finite ι] {P : ι → Coordinates n → Prop}
    (h : ∀ i, HasSystem {x | P i x}) : HasSystem {x | ∀ i, P i x} := by
  classical
  let _ := Fintype.ofFinite ι
  choose L hL using h
  refine ⟨Finset.univ.biUnion L, ?_⟩
  simp only [Set.ofPred_forall, hL]
  ext x
  simp only [Set.mem_iInter, system, Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  exact ⟨fun h l ⟨i, hi⟩ => h i l hi, fun h i l hi => h l ⟨i, hi⟩⟩

private theorem system_le (f g : Form n) : HasSystem {x | f x ≤ g x} := by
  exact ⟨{g - f}, by ext; simp [system, sub_nonneg]⟩

private def Cuts (C : Set (Coordinates n)) (S : Finset (Form n)) : Set (Coordinates n) :=
  {x ∈ C | ∀ l ∈ S, l x = 0}

private theorem cuts_exposed {S : Finset (Form n)}
    (h : ∀ x ∈ C, ∀ l ∈ S, 0 ≤ l x) : IsExposed ℝ C (Cuts C S) := by
  rintro ⟨z, hz, hz'⟩
  let f := (∑ l ∈ S, l : Form n).toContinuousLinearMap
  have he (x) : f x = ∑ l ∈ S, l x := by simp [f]
  have hn (x) (hx : x ∈ C) : 0 ≤ f x := he x ▸ Finset.sum_nonneg (h x hx)
  have heq (x) (hx : x ∈ C) : f x = 0 ↔ ∀ l ∈ S, l x = 0 := by
    rw [he, Finset.sum_eq_zero_iff_of_nonneg (h x hx)]
  refine ⟨-f, Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨hx, hx'⟩
    exact ⟨hx, fun y hy => neg_le_neg (((heq x hx).mpr hx').le.trans (hn y hy))⟩
  · rintro ⟨hx, hm⟩
    exact ⟨hx, (heq x hx).mp (le_antisymm ((neg_le_neg_iff.mp (hm z hz)).trans
      ((heq z hz).mpr hz').le) (hn x hx))⟩

-- For a nonempty face, collect exactly the inequalities that vanish everywhere on it.
-- A single point witnesses strict positivity of all the remaining inequalities.
private theorem face_cuts {L : Finset (Form n)} (hf : HasSystem F)
    (hs : F ⊆ system L)
    (he : ∀ x ∈ system L, ∀ y ∈ system L, x + y ∈ F → x ∈ F) :
    ∃ S ⊆ L, F = Cuts (system L) S := by
  classical
  let S := L.filter fun l => ∀ x ∈ F, l x = 0
  have sub : S ⊆ L := Finset.filter_subset ..
  refine ⟨S, sub, Set.Subset.antisymm (fun x hx => ⟨hs hx, fun l hl =>
    (Finset.mem_filter.mp hl).2 x hx⟩) ?_⟩
  have exists_pos (l : Form n) (hl : l ∈ L \ S) : ∃ z ∈ F, 0 < l z := by
    obtain ⟨hl, hn⟩ := Finset.mem_sdiff.mp hl
    simp only [S, Finset.mem_filter, hl, true_and] at hn
    push Not at hn
    obtain ⟨z, hz, hne⟩ := hn
    exact ⟨z, hz, lt_of_le_of_ne (hs hz l hl) (Ne.symm hne)⟩
  choose! z hz hp using exists_pos
  let w := ∑ l ∈ L \ S, z l
  obtain ⟨M, hM⟩ := hf
  have hw : w ∈ F := by
    rw [hM]
    intro m hm
    unfold w
    rw [map_sum]
    exact Finset.sum_nonneg fun l hl => (show z l ∈ system M from hM ▸ hz l hl) m hm
  have hwpos (l) (hl : l ∈ L \ S) : 0 < l w := by
    unfold w
    rw [map_sum]
    exact (hp l hl).trans_le (Finset.single_le_sum
      (fun j hj => hs (hz j hj) l (Finset.mem_sdiff.mp hl).1) hl)
  rintro x ⟨hx, hx'⟩
  have ht : ∀ᶠ t : ℝ in atTop, ∀ l ∈ L, l x ≤ t * l w := by
    refine (eventually_all_finset L).mpr fun l hl => ?_
    by_cases hl' : l ∈ S
    · exact Eventually.of_forall fun t => by rw [hx' l hl', (Finset.mem_filter.mp hl').2 w hw,
        mul_zero]
    · have h := hwpos l (Finset.mem_sdiff.mpr ⟨hl, hl'⟩)
      exact (eventually_ge_atTop (l x / l w)).mono fun _ h' => (div_le_iff₀ h).mp h'
  obtain ⟨t, ht0, ht⟩ := ((eventually_ge_atTop (0 : ℝ)).and ht).exists
  apply he x hx (t • w - x)
  · intro l hl
    rw [map_sub, map_smul, smul_eq_mul]
    exact sub_nonneg.mpr (ht l hl)
  · rw [add_sub_cancel, hM]
    rw [hM] at hw
    intro m hm
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg ht0 (hw m hm)

private theorem exposed_desc (hc : HasSystem C) (hf : IsExposed ℝ C F) (hn : F.Nonempty) :
    ∃ l : Form n, (∀ x ∈ C, l x ≤ 0) ∧ F = {x ∈ C | 0 ≤ l x} := by
  obtain ⟨l, rfl⟩ := hf hn
  obtain ⟨z, hz, hm⟩ := hn
  have hle x (hx : x ∈ C) : l x ≤ 0 := by
    have h := hm _ (hc.add hx hz)
    rwa [map_add, add_le_iff_nonpos_left] at h
  have h0 : 0 ∈ C := by
    obtain ⟨L, rfl⟩ := hc
    intro l _
    simp
  exact ⟨l.toLinearMap, hle, Set.ext fun x => ⟨fun hx => ⟨hx.1, by
    simpa using hx.2 0 h0⟩, fun hx => ⟨hx.1, fun y hy => (hle y hy).trans hx.2⟩⟩⟩

private theorem IsPolyhedralCone.of_exposed (hc : IsPolyhedralCone C) (hf : IsExposed ℝ C F) :
    IsPolyhedralCone F := by
  obtain rfl | hn := F.eq_empty_or_nonempty
  · exact Or.inl rfl
  have h := hc.rep (hn.mono hf.subset)
  obtain ⟨l, _, rfl⟩ := exposed_desc h hf hn
  exact (h.inter (system_le 0 l)).poly

private theorem face_add (hc : IsPolyhedralCone C) (hf : IsExposed ℝ C F)
    {x y} (hx : x ∈ C) (hy : y ∈ C) (hxy : x + y ∈ F) : x ∈ F := by
  obtain ⟨l, hl, rfl⟩ := exposed_desc (hc.rep ⟨x, hx⟩) hf ⟨_, hxy⟩
  have h := hxy.2
  rw [map_add] at h
  exact ⟨hx, h.trans (add_le_of_nonpos_right (hl y hy))⟩

private theorem exposed_of_add (hc : IsPolyhedralCone C) (hf : IsPolyhedralCone F) (hs : F ⊆ C)
    (he : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ F → x ∈ F) : IsExposed ℝ C F := by
  obtain rfl | hn := F.eq_empty_or_nonempty
  · exact isExposed_empty
  obtain ⟨L, rfl⟩ := hc.rep (hn.mono hs)
  obtain ⟨S, hS, rfl⟩ := face_cuts (hf.rep hn) hs he
  exact cuts_exposed fun _ hx l hl => hx l (hS hl)

private theorem finite_faces (hc : IsPolyhedralCone C) : {F | IsExposed ℝ C F}.Finite := by
  classical
  obtain rfl | hn := C.eq_empty_or_nonempty
  · exact (Set.finite_singleton ∅).subset fun _ h => Set.eq_empty_of_subset_empty h.subset
  obtain ⟨L, rfl⟩ := hc.rep hn
  refine (((L.powerset.finite_toSet).image (Cuts (system L))).insert ∅).subset ?_
  intro F h
  obtain rfl | hn := F.eq_empty_or_nonempty
  · exact Set.mem_insert _ _
  obtain ⟨S, hS, hF⟩ := face_cuts ((hc.of_exposed h).rep hn) h.subset
    (fun _ hx _ hy => face_add hc h hx hy)
  exact Or.inr ⟨S, Finset.mem_powerset.mpr hS, hF.symm⟩

private theorem IsPolyhedralCone.meet (hc : IsPolyhedralCone C) (hd : IsPolyhedralCone D) :
    IsPolyhedralCone (C ∩ D) := by
  obtain h | h := (C ∩ D).eq_empty_or_nonempty
  · exact Or.inl h
  exact ((hc.rep (h.mono Set.inter_subset_left)).inter
    (hd.rep (h.mono Set.inter_subset_right))).poly

private theorem faces_of_inter (hc : IsPolyhedralCone C) (hd : IsPolyhedralCone D)
    (hf : IsExposed ℝ (C ∩ D) F) :
    ∃ A B, IsExposed ℝ C A ∧ IsExposed ℝ D B ∧ F = A ∩ B := by
  classical
  obtain rfl | hn := F.eq_empty_or_nonempty
  · exact ⟨∅, ∅, isExposed_empty, isExposed_empty, by simp⟩
  obtain ⟨L, rfl⟩ := hc.rep ((hn.mono hf.subset).mono Set.inter_subset_left)
  obtain ⟨M, rfl⟩ := hd.rep ((hn.mono hf.subset).mono Set.inter_subset_right)
  have h := hc.meet hd
  have hLM : system L ∩ system M = system (L ∪ M) := by ext; simp [system, or_imp, forall_and]
  rw [hLM] at hf h
  obtain ⟨S, hS, rfl⟩ := face_cuts ((h.of_exposed hf).rep hn) hf.subset
    (fun _ hx _ hy => face_add h hf hx hy)
  refine ⟨Cuts (system L) (S ∩ L), Cuts (system M) (S ∩ M),
    cuts_exposed (fun _ hx l hl => hx l (Finset.mem_inter.mp hl).2),
    cuts_exposed (fun _ hx l hl => hx l (Finset.mem_inter.mp hl).2), ?_⟩
  rw [← hLM]
  ext x
  constructor
  · rintro ⟨⟨hx, hy⟩, hs⟩
    exact ⟨⟨hx, fun l hl => hs l (Finset.mem_inter.mp hl).1⟩,
      hy, fun l hl => hs l (Finset.mem_inter.mp hl).1⟩
  · rintro ⟨⟨hx, hL⟩, hy, hM⟩
    refine ⟨⟨hx, hy⟩, fun l hl => ?_⟩
    exact (Finset.mem_union.mp (hS hl)).elim (fun h => hL l (Finset.mem_inter.mpr ⟨hl, h⟩))
      fun h => hM l (Finset.mem_inter.mpr ⟨hl, h⟩)

/-! ## Orthants and weak inequalities -/

private theorem system_orthant (E : Finset (Split n)) : HasSystem (orthant E) := by
  have h : orthant E = {x | ∀ e, 0 ≤ x e} ∩ {x | ∀ e : {e // e ∉ E}, x e ≤ 0} := by
    ext x
    exact ⟨fun hx => ⟨hx.1, fun e => (hx.2 _ e.property).le⟩, fun hx =>
      ⟨hx.1, fun e he => (hx.2 ⟨e, he⟩).antisymm (hx.1 e)⟩⟩
  rw [h]
  exact (system_all fun e => system_le 0 (LinearMap.proj e)).inter
    (system_all fun e => system_le (LinearMap.proj e.val) 0)

private theorem orthant_add {x y : Coordinates n} (hx : ∀ e, 0 ≤ x e) (hy : ∀ e, 0 ≤ y e)
    (h : x + y ∈ orthant E) : x ∈ orthant E := by
  refine ⟨hx, fun e he => le_antisymm ?_ (hx e)⟩
  exact (le_add_of_nonneg_right (hy e)).trans (h.2 e he).le

private noncomputable def total (A : Finset (Split n)) : Form n where
  toFun x := mass x A
  map_add' := by simp [mass, Finset.sum_add_distrib]
  map_smul' := by simp [mass, Finset.mul_sum]

private noncomputable def ratio (T : TreeSpace n) (A B : Finset (Split n)) : Form n :=
  (mass (square T) B)⁻¹ • total A

private theorem ratio_eq (T : TreeSpace n) (A B : Finset (Split n)) (x : Coordinates n) :
    ratio T A B x = mass x A / mass (square T) B := by
  rw [div_eq_inv_mul]
  rfl

variable {T : TreeSpace n} {A B : Fin k → Finset (Split n)} {x y : Coordinates n}

private theorem mass_pos {U : Finset (Split n)} (h : ∀ e ∈ U, 0 < x e) (hn : U.Nonempty) :
    0 < mass x U := Finset.sum_pos h hn

private theorem mass_nn (h : ∀ e, 0 ≤ x e) (U : Finset (Split n)) : 0 ≤ mass x U :=
  Finset.sum_nonneg fun e _ => h e

private theorem sq_nn (T : TreeSpace n) (e) : 0 ≤ square T e := sq_nonneg _

private theorem IsPositiveSupport.pos (h : IsPositiveSupport T E A B) (i) :
    0 < mass (square T) (B i) :=
  mass_pos (fun f hf => sq_pos_of_pos (((h.2.2.1 f).mp ⟨i, hf⟩).1)) (h.1 i).2

private def Weak (T : TreeSpace n) (E : Finset (Split n)) (A B : Fin k → Finset (Split n))
    (x : Coordinates n) : Prop :=
  x ∈ orthant E ∧ Monotone (fun i => ratio T (A i) (B i) x) ∧
    ∀ i, ∀ I ⊆ A i, ∀ J ⊆ B i, (∀ e ∈ I, ∀ f ∈ J, Compatible e f) →
      mass (square T) J * mass x I ≤ mass (square T) (B i \ J) * mass x (A i \ I)

private theorem system_imp {p : Prop} {P : Coordinates n → Prop}
    (h : HasSystem {x | P x}) : HasSystem {x | p → P x} := by
  by_cases hp : p
  · simpa only [hp, true_implies] using h
  · exact ⟨∅, by ext; simp [system, hp]⟩

private theorem weak_system (T : TreeSpace n) (E : Finset (Split n))
    (A B : Fin k → Finset (Split n)) : HasSystem {x | Weak T E A B x} := by
  unfold Weak Monotone
  rw [Set.ofPred_and, Set.ofPred_and]
  refine (system_orthant E).inter (HasSystem.inter ?_ ?_)
  · apply system_all
    intro i
    apply system_all
    intro j
    exact system_imp (system_le (ratio T (A i) (B i)) (ratio T (A j) (B j)))
  · apply system_all
    intro i
    apply system_all
    intro I
    apply system_imp
    apply system_all
    intro J
    exact system_imp (system_imp (system_le (mass (square T) J • total I)
      (mass (square T) (B i \ J) • total (A i \ I))))

private theorem strict_order (h : IsPositiveSupport T E A B) : IsStrictP2 T x A B ↔
    StrictMono (fun i => ratio T (A i) (B i) x) := by
  simp only [StrictMono, IsStrictP2, ratio_eq, div_lt_div_iff₀ (h.pos _) (h.pos _)]
  simp only [mul_comm (mass x _)]

private theorem ortho_perturb (hx : x ∈ orthant E) (hy : y ∈ orthant E)
    {t : ℝ} (ht : 0 < t) : x + t • y ∈ orthant E := by
  exact ⟨fun e => add_nonneg (hx.1 e) (mul_nonneg ht.le (hy.1 e)), fun e he => by
    simp [hx.2 e he, hy.2 e he]⟩

private theorem closed_perturb (h : IsClosed C) (x y : Coordinates n)
    (he : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • y ∈ C) : x ∈ C := by
  have hc : Continuous (fun t : ℝ => x + t • y) := by fun_prop
  simpa using h.mem_of_tendsto (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)) he

private def Strict (T : TreeSpace n) (E : Finset (Split n)) (A B : Fin k → Finset (Split n))
    (x : Coordinates n) : Prop :=
  x ∈ orthant E ∧ (∀ e ∈ E, 0 < x e) ∧ IsPositiveSupport T E A B ∧
    IsStrictP2 T x A B ∧ IsStrictP3 T x A B

private theorem Strict.weak (h : Strict T E A B x) : Weak T E A B x :=
  ⟨h.1, ((strict_order h.2.2.1).mp h.2.2.2.1).monotone,
    fun i I hi J hj hc => (h.2.2.2.2 i I hi J hj hc).1⟩

private theorem Strict.perturb (hy : Strict T E A B y) (hx : Weak T E A B x)
    {t : ℝ} (ht : 0 < t) : Strict T E A B (x + t • y) := by
  have hs := hy.2.2.1
  have hw : Weak T E A B (x + t • y) := by
    obtain ⟨L, hl⟩ := weak_system T E A B
    have hm (z) : Weak T E A B z ↔ z ∈ system L := Set.ext_iff.mp hl z
    apply (hm _).mpr
    intro l hl
    rw [map_add, map_smul, smul_eq_mul]
    exact add_nonneg ((hm x).mp hx l hl) (mul_nonneg ht.le ((hm y).mp hy.weak l hl))
  refine ⟨hw.1, fun e he => add_pos_of_nonneg_of_pos (hx.1.1 e) (mul_pos ht (hy.2.1 e he)),
    hs, (strict_order hs).mpr ?_, ?_⟩
  · intro i j hij
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_lt_add_of_le_of_lt (hx.2.1 hij.le)
      (mul_lt_mul_of_pos_left ((strict_order hs).mp hy.2.2.2.1 hij) ht)
  · intro i I hi J hj hc
    refine ⟨hw.2.2 i I hi J hj hc, fun h₁ h₂ h₃ h₄ => ?_⟩
    have h := (hy.2.2.2.2 i I hi J hj hc).2 h₁ h₂ h₃ h₄
    have hm (U) : mass (x + t • y) U = mass x U + t * mass y U := by
      change total U _ = _
      rw [map_add, map_smul]
      rfl
    rw [hm, hm]
    linarith only [hx.2.2 i I hi J hj hc, mul_lt_mul_of_pos_left h ht]

private theorem facet_desc (h : (vistalFacet T E A B).Nonempty) :
    IsPositiveSupport T E A B ∧ vistalFacet T E A B = {x | Weak T E A B x} := by
  change (closure {x | Strict T E A B x}).Nonempty at h
  obtain ⟨y, hy⟩ := closure_nonempty_iff.mp h
  change Strict T E A B y at hy
  refine ⟨hy.2.2.1, Set.Subset.antisymm (closure_minimal
    (fun _ hz => Strict.weak hz) (weak_system T E A B).closed) ?_⟩
  intro x hx
  apply closed_perturb isClosed_closure x y
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact subset_closure (hy.perturb hx ht)

/-! ## A greedy support for generic coordinates -/

-- A closed set containing the points avoiding finitely many proper hyperplanes of the
-- orthant contains the whole orthant. Move along a ray transverse to one more hyperplane.
private theorem avoid (h : IsClosed C) (L : Finset (Form n))
    (cover : ∀ x ∈ orthant E, (∀ l ∈ L, (∃ y ∈ orthant E, l y ≠ 0) → l x ≠ 0) → x ∈ C) :
    orthant E ⊆ C := by
  classical
  induction L using Finset.induction_on with
  | empty => exact fun _ hx => cover _ hx (by simp)
  | @insert f L _ ih =>
    apply ih
    intro x hx hg
    by_cases hf : (∃ y ∈ orthant E, f y ≠ 0) → f x ≠ 0
    · exact cover x hx (by simp only [Finset.forall_mem_insert]; exact ⟨hf, hg⟩)
    push Not at hf
    obtain ⟨⟨y, hy, hfy⟩, hfx⟩ := hf
    apply closed_perturb h x y
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l ∈ L, (∃ z ∈ orthant E, l z ≠ 0) →
        l (x + t • y) ≠ 0 := by
      refine (eventually_all_finset L).mpr fun l hl => ?_
      by_cases hz : ∃ z ∈ orthant E, l z ≠ 0
      · have hc : Continuous (fun t : ℝ => l (x + t • y)) :=
          l.continuous_of_finiteDimensional.comp (by fun_prop : Continuous fun t : ℝ => x + t • y)
        have hne : l (x + (0 : ℝ) • y) ≠ 0 := by simpa using hg l hl hz
        exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_ne hne).mono
          fun _ ht _ => ht
      · exact Eventually.of_forall fun _ h => (hz h).elim
    filter_upwards [self_mem_nhdsWithin, hev] with t ht hl
    apply cover _ (ortho_perturb hx hy ht)
    rw [Finset.forall_mem_insert]
    refine ⟨fun _ => ?_, hl⟩
    rw [map_add, hfx, zero_add, map_smul, smul_eq_mul]
    exact mul_ne_zero (ne_of_gt ht) hfy

private def Generic (T : TreeSpace n) (E : Finset (Split n)) (x : Coordinates n) : Prop :=
  ∀ U V I J : Finset (Split n), U ⊆ E → U.Nonempty → Disjoint U V →
    0 < mass (square T) I → mass (square T) I * mass x U ≠ mass (square T) J * mass x V

private theorem generic_cover (T : TreeSpace n) (h : IsClosed C)
    (cover : ∀ x ∈ orthant E, (∀ e ∈ E, 0 < x e) → Generic T E x → x ∈ C) : orthant E ⊆ C := by
  classical
  let P := Finset (Split n)
  let f (p : P × P × P × P) : Form n :=
    mass (square T) p.2.2.1 • total p.1 - mass (square T) p.2.2.2 • total p.2.1
  apply avoid h ((Finset.univ.image f) ∪ (Finset.univ.image LinearMap.proj))
  intro x hx hg
  have hray (e) (he : e ∈ E) : Pi.single e (1 : ℝ) ∈ orthant E := by
    refine ⟨fun a => ?_, fun a ha => Pi.single_eq_of_ne (show a ≠ e from
      fun heq => ha (heq ▸ he)) _⟩
    by_cases h : a = e <;> simp [h, Pi.single_eq_of_ne]
  apply cover x hx
  · intro e he
    exact lt_of_le_of_ne (hx.1 e) (Ne.symm (hg (LinearMap.proj e)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
      ⟨_, hray e he, by simp⟩))
  · rintro U V I J hU ⟨e, he⟩ hd hi
    apply sub_ne_zero.mp
    apply hg (f (U, V, I, J)) (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    refine ⟨_, hray e (hU he), ?_⟩
    change mass (square T) I * mass (Pi.single e 1) U -
      mass (square T) J * mass (Pi.single e 1) V ≠ 0
    simpa [mass, Pi.single_apply, he, Finset.disjoint_left.mp hd he] using hi.ne'

private def Removal (X Y U V : Finset (Split n)) : Prop :=
  U ⊆ X ∧ V ⊆ Y ∧ V.Nonempty ∧ ∀ e ∈ X, e ∉ U → ∀ f ∈ V, Compatible e f

private def Linked (X Y : Finset (Split n)) : Prop :=
  (∀ e ∈ X, ∃ f ∈ Y, ¬ Compatible e f) ∧ (∀ f ∈ Y, ∃ e ∈ X, ¬ Compatible e f)

private def Block (T : TreeSpace n) (x : Coordinates n) (U V : Finset (Split n)) : Prop :=
  ∀ I ⊆ U, ∀ J ⊆ V, (∀ e ∈ I, ∀ f ∈ J, Compatible e f) →
    mass (square T) J * mass x I ≤ mass (square T) (V \ J) * mass x (U \ I) ∧
      (I.Nonempty → (U \ I).Nonempty → J.Nonempty → (V \ J).Nonempty →
        mass (square T) J * mass x I < mass (square T) (V \ J) * mass x (U \ I))

variable {X Y U V : Finset (Split n)}

private theorem mass_sdiff (x : Coordinates n) (h : U ⊆ X) :
    mass x (X \ U) = mass x X - mass x U := Finset.sum_sdiff_eq_sub h

private theorem min_block (hg : Generic T E x) (hx : ∀ e, 0 ≤ x e) (hs : X ⊆ E)
    (hy : ∀ f ∈ Y, 0 < square T f) (hr : Removal X Y U V)
    (hm : ∀ I J, Removal X Y I J → ratio T U V x ≤ ratio T I J x) : Block T x U V := by
  intro I hi J hj hc
  have hv := mass_pos (fun f hf => hy f (hr.2.1 hf)) hr.2.2.1
  by_cases hJ : J.Nonempty
  · have hpos := mass_pos (fun f hf => hy f (hr.2.1 (hj hf))) hJ
    have hrem : Removal X Y (U \ I) J := by
      refine ⟨Finset.sdiff_subset.trans hr.1, hj.trans hr.2.1, hJ, fun e he hn f hf => ?_⟩
      by_cases hu : e ∈ U
      · exact hc e (by_contra fun ha => hn (Finset.mem_sdiff.mpr ⟨hu, ha⟩)) f hf
      · exact hr.2.2.2 e he hu f (hj hf)
    have hle := hm _ _ hrem
    rw [ratio_eq, ratio_eq, div_le_div_iff₀ hv hpos] at hle
    have h : mass (square T) J * mass x I ≤ mass (square T) (V \ J) * mass x (U \ I) := by
      rw [mass_sdiff _ hi] at hle
      rw [mass_sdiff _ hj, mass_sdiff _ hi]
      linarith only [hle]
    exact ⟨h, fun hn _ _ _ => lt_of_le_of_ne h
      (hg _ _ _ _ (hi.trans (hr.1.trans hs)) hn Finset.disjoint_sdiff hpos)⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hJ
    exact ⟨by rw [he, show mass (square T) ∅ = 0 by simp [mass], zero_mul]
              exact mul_nonneg (mass_nn (sq_nn _) _) (mass_nn hx _),
      fun _ _ h _ => (hJ h).elim⟩

-- A removal in the residual graph can be joined to the minimum cut. Comparing this
-- union with the minimum cut bounds the residual ratio; genericity makes the bound strict.
private theorem ratio_after (hg : Generic T E x) (hs : X ⊆ E) (hn : U.Nonempty)
    (hy : ∀ f ∈ Y, 0 < square T f) (hr : Removal X Y U V)
    (hm : ∀ I J, Removal X Y I J → ratio T U V x ≤ ratio T I J x)
    (I J) (ha : Removal (X \ U) (Y \ V) I J) : ratio T U V x < ratio T I J x := by
  have huv : Disjoint U I := Finset.disjoint_sdiff.mono_right ha.1
  have hvj : Disjoint V J := Finset.disjoint_sdiff.mono_right ha.2.1
  have hv := mass_pos (fun f hf => hy f (hr.2.1 hf)) hr.2.2.1
  have hj := mass_pos (fun f hf => hy f (Finset.mem_sdiff.mp (ha.2.1 hf)).1) ha.2.2.1
  have h : Removal X Y (U ∪ I) (V ∪ J) := by
    refine ⟨Finset.union_subset hr.1 (ha.1.trans Finset.sdiff_subset),
      Finset.union_subset hr.2.1 (ha.2.1.trans Finset.sdiff_subset),
      hr.2.2.1.mono Finset.subset_union_left, fun e he hni f hf => ?_⟩
    obtain ⟨hu, hi⟩ := not_or.mp (mt Finset.mem_union.mpr hni)
    exact (Finset.mem_union.mp hf).elim (hr.2.2.2 e he hu f)
      (ha.2.2.2 e (Finset.mem_sdiff.mpr ⟨he, hu⟩) hi f)
  have hle := hm _ _ h
  have he₁ : mass x (U ∪ I) = mass x U + mass x I := Finset.sum_union huv
  have he₂ : mass (square T) (V ∪ J) = mass (square T) V + mass (square T) J :=
    Finset.sum_union hvj
  rw [ratio_eq, ratio_eq, he₁, he₂, div_le_div_iff₀ hv (add_pos hv hj)] at hle
  rw [ratio_eq, ratio_eq, div_lt_div_iff₀ hv hj, mul_comm (mass x U), mul_comm (mass x I)]
  exact lt_of_le_of_ne (by linarith only [hle]) (hg _ _ _ _ (hr.1.trans hs) hn huv hj)

private theorem linked_after (h : Linked X Y) (hr : Removal X Y U V)
    (hp : 0 < ratio T U V x)
    (hgt : ∀ I J, Removal (X \ U) (Y \ V) I J → ratio T U V x < ratio T I J x) :
    Linked (X \ U) (Y \ V) := by
  constructor
  · intro e he
    obtain ⟨he, hu⟩ := Finset.mem_sdiff.mp he
    obtain ⟨f, hf, hc⟩ := h.1 e he
    exact ⟨f, Finset.mem_sdiff.mpr ⟨hf, fun hv => hc (hr.2.2.2 e he hu f hv)⟩, hc⟩
  · intro f hf
    by_contra! hn
    have hz := hgt ∅ {f} ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr hf,
      Finset.singleton_nonempty _, fun e he _ g hg => (Finset.mem_singleton.mp hg).symm ▸ hn e he⟩
    simpa [ratio_eq, mass] using hp.trans hz

private structure Sequence (T : TreeSpace n) (x : Coordinates n) (X Y : Finset (Split n))
    (A B : Fin k → Finset (Split n)) : Prop where
  ne : ∀ i, (A i).Nonempty ∧ (B i).Nonempty
  left : ∀ e, (∃ i, e ∈ A i) ↔ e ∈ X
  right : ∀ f, (∃ i, f ∈ B i) ↔ f ∈ Y
  disj : ∀ i j, i ≠ j → Disjoint (A i) (A j) ∧ Disjoint (B i) (B j)
  compat : ∀ i j, j < i → ∀ e ∈ A i, ∀ f ∈ B j, Compatible e f
  mono : StrictMono fun i => ratio T (A i) (B i) x
  blocks : ∀ i, Block T x (A i) (B i)

private theorem prepend_union (hu : U ⊆ X) (ha : ∀ e, (∃ i, e ∈ A i) ↔ e ∈ X \ U)
    (e) : (∃ i, e ∈ (Fin.cons U A : Fin (k + 1) → Finset (Split n)) i) ↔ e ∈ X := by
  rw [Fin.exists_fin_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, ha, Finset.mem_sdiff]
  exact ⟨fun h => h.elim (@hu _) And.left, fun h => or_iff_not_imp_left.mpr fun hn => ⟨h, hn⟩⟩

private theorem Sequence.prepend (s : Sequence T x (X \ U) (Y \ V) A B)
    (hr : Removal X Y U V) (hu : U.Nonempty) (hb : Block T x U V)
    (hl : ∀ i, ratio T U V x < ratio T (A i) (B i) x) :
    Sequence T x X Y (Fin.cons U A) (Fin.cons V B) := by
  have hd (i) : Disjoint U (A i) ∧ Disjoint V (B i) := by
    exact ⟨Finset.disjoint_sdiff.mono_right fun e he => (s.left e).mp ⟨i, he⟩,
      Finset.disjoint_sdiff.mono_right fun f hf => (s.right f).mp ⟨i, hf⟩⟩
  constructor
  · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    exact ⟨⟨hu, hr.2.2.1⟩, s.ne⟩
  · exact prepend_union hr.1 s.left
  · exact prepend_union hr.2.1 s.right
  · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ne_eq, Fin.succ_ne_zero,
      Fin.succ_inj, not_true_eq_false, not_false_eq_true, false_implies, true_implies, true_and]
    exact ⟨fun i _ => hd i, fun i => ⟨⟨(hd i).1.symm, (hd i).2.symm⟩, s.disj i⟩⟩
  · intro i j hij
    cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero j hij).elim
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cons_succ, Fin.cons_zero]
        intro e he
        obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp ((s.left e).mp ⟨i, he⟩)
        exact hr.2.2.2 e hx hn
      | succ j => simpa using s.compat i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i j hij
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => simpa using hl j
      | succ i => simpa using s.mono (Fin.succ_lt_succ_iff.mp hij)
  · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    exact ⟨hb, s.blocks⟩

private theorem greedy (hg : Generic T E x) (hx : ∀ e, 0 ≤ x e)
    (hp : ∀ e ∈ E, 0 < x e) (hs : X ⊆ E) (hy : ∀ f ∈ Y, 0 < square T f) (h : Linked X Y)
    (c : ℝ) (hl : ∀ I J, Removal X Y I J → c < ratio T I J x) :
    ∃ (k : ℕ) (A B : Fin k → Finset (Split n)), Sequence T x X Y A B ∧
      ∀ i, c < ratio T (A i) (B i) x := by
  classical
  induction Y using Finset.strongInductionOn generalizing X c with
  | _ Y ih =>
    obtain rfl | hn := Y.eq_empty_or_nonempty
    · have hz : X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
        simpa using h.1 e he
      subst X
      refine ⟨0, Fin.elim0, Fin.elim0, ?_, by simp⟩
      constructor <;> simp [StrictMono]
    let choices := Finset.univ.filter fun p : Finset (Split n) × Finset (Split n) =>
      Removal X Y p.1 p.2
    have hn' : choices.Nonempty := ⟨(X, Y), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.Subset.refl _, Finset.Subset.refl _, hn, fun _ he hn => (hn he).elim⟩⟩
    obtain ⟨⟨U, V⟩, hr, hm⟩ := choices.exists_min_image (fun p => ratio T p.1 p.2 x) hn'
    have hr : Removal X Y U V := (Finset.mem_filter.mp hr).2
    have hm (I J) (hij : Removal X Y I J) : ratio T U V x ≤ ratio T I J x :=
      hm (I, J) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    have hu : U.Nonempty := by
      obtain ⟨f, hf⟩ := hr.2.2.1
      obtain ⟨e, he, hc⟩ := h.2 f (hr.2.1 hf)
      exact ⟨e, by_contra fun hh => hc (hr.2.2.2 e he hh f hf)⟩
    have hgt := ratio_after hg hs hu hy hr hm
    have hpos : 0 < ratio T U V x := by
      rw [ratio_eq]
      exact div_pos (mass_pos (fun e he => hp e (hs (hr.1 he))) hu)
        (mass_pos (fun f hf => hy f (hr.2.1 hf)) hr.2.2.1)
    obtain ⟨k, A, B, s, hlt⟩ := ih _ (Finset.sdiff_ssubset hr.2.1 hr.2.2.1)
      (Finset.sdiff_subset.trans hs) (fun f hf => hy f (Finset.mem_sdiff.mp hf).1)
      (linked_after h hr hpos hgt) _ hgt
    refine ⟨k + 1, _, _, s.prepend hr hu (min_block hg hx hs hy hr hm) hlt, ?_⟩
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    exact ⟨hl _ _ hr, fun i => (hl _ _ hr).trans (hlt i)⟩

private theorem strict_exists (hx : x ∈ orthant E) (hp : ∀ e ∈ E, 0 < x e)
    (hg : Generic T E x) : ∃ (k : ℕ) (A B : Fin k → Finset (Split n)), Strict T E A B x := by
  classical
  let X := E.filter fun e => ∃ f, 0 < T.1 f ∧ ¬ Compatible e f
  let Y := Finset.univ.filter fun f => 0 < T.1 f ∧ ∃ e ∈ E, ¬ Compatible e f
  have hy (f) : f ∈ Y ↔ 0 < T.1 f ∧ ∃ e ∈ E, ¬ Compatible e f := by simp [Y]
  have h : Linked X Y := by
    constructor
    · intro e he
      obtain ⟨he, f, hf, hc⟩ := Finset.mem_filter.mp he
      exact ⟨f, (hy f).mpr ⟨hf, e, he, hc⟩, hc⟩
    · intro f hf
      obtain ⟨hf, e, he, hc⟩ := (hy f).mp hf
      exact ⟨e, Finset.mem_filter.mpr ⟨he, f, hf, hc⟩, hc⟩
  have hpos (f) (hf : f ∈ Y) : 0 < square T f := sq_pos_of_pos ((hy f).mp hf).1
  have hl (I J) (_ : Removal X Y I J) : -1 < ratio T I J x := by
    rw [ratio_eq]
    exact neg_one_lt_zero.trans_le (div_nonneg (mass_nn hx.1 _) (mass_nn (sq_nn _) _))
  obtain ⟨k, A, B, s, _⟩ := greedy hg hx.1 hp (Finset.filter_subset _ _) hpos h _ hl
  have hs : IsPositiveSupport T E A B := ⟨s.ne, fun e => (s.left e).trans Finset.mem_filter,
    fun f => (s.right f).trans (hy f), s.disj, s.compat⟩
  exact ⟨k, A, B, hx, hp, hs, (strict_order hs).mpr s.mono, s.blocks⟩

private def Facets (T : TreeSpace n) : Set (Set (Coordinates n)) :=
  {C | ∃ E, IsMaximalOrthant E ∧ ∃ (k : ℕ) (A B : Fin k → Finset (Split n)),
    (vistalFacet T E A B).Nonempty ∧ C = vistalFacet T E A B}

private theorem finite_facets (T : TreeSpace n) : (Facets T).Finite := by
  classical
  let P := Finset (Split n)
  let f (k : ℕ) (p : P × (Fin k → P) × (Fin k → P)) := vistalFacet T p.1 p.2.1 p.2.2
  apply ((Set.finite_Iic (Fintype.card P)).biUnion (fun k _ => Set.finite_range (f k))).subset
  rintro _ ⟨E, _, k, A, B, hn, rfl⟩
  have hs := (facet_desc hn).1
  have hinj : Function.Injective A := by
    intro i j he
    by_contra h
    obtain ⟨e, hi⟩ := (hs.1 i).1
    exact Finset.disjoint_left.mp (hs.2.2.2.1 i j h).1 hi (he ▸ hi)
  have hk : k ≤ Fintype.card P := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective A hinj
  exact Set.mem_biUnion (show k ∈ Set.Iic (Fintype.card P) from hk) ⟨(E, A, B), rfl⟩

private theorem orthant_square (h : IsOrthant E) (hx : x ∈ orthant E) : x ∈ squaredTreeSpace n := by
  have hm (e) (he : 0 < Real.sqrt (x e)) : e ∈ E := by
    by_contra hn
    simp [hx.2 e hn] at he
  refine ⟨⟨fun e => Real.sqrt (x e), fun _ => Real.sqrt_nonneg _, fun e he => h.1 e (hm e he),
    fun e f he hf => h.2 e (hm e he) f (hm f hf)⟩, ?_⟩
  exact funext fun e => Real.sq_sqrt (hx.1 e)

private theorem exists_orthant (hx : x ∈ squaredTreeSpace n) :
    ∃ E, IsMaximalOrthant E ∧ x ∈ orthant E := by
  classical
  obtain ⟨X, rfl⟩ := hx
  let S := Finset.univ.filter fun e => 0 < X.1 e
  have hs : IsOrthant S := ⟨fun e he => X.2.2.1 _ (Finset.mem_filter.mp he).2,
    fun e he f hf => X.2.2.2 e f (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2⟩
  let candidates := Finset.univ.filter fun E => IsOrthant E ∧ S ⊆ E
  have hn : candidates.Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, Finset.Subset.refl _⟩⟩
  obtain ⟨E, he, hm⟩ := candidates.exists_max_image Finset.card hn
  obtain ⟨_, he, hse⟩ := Finset.mem_filter.mp he
  refine ⟨E, ⟨he, fun D hd h => (Finset.eq_of_subset_of_card_le h
    (hm D (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hse.trans h⟩))).symm⟩, sq_nn X, ?_⟩
  intro e hn
  have hz : X.1 e = 0 := le_antisymm (le_of_not_gt (fun hp => hn
    (hse (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)))) (X.2.1 e)
  simp [square, hz]

private theorem facets_cover (T : TreeSpace n) : ⋃₀ Facets T = squaredTreeSpace n := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨_, ⟨E, he, k, A, B, hn, rfl⟩, hx⟩
    rw [(facet_desc hn).2] at hx
    exact orthant_square he.1 hx.1
  · have hc : IsClosed (⋃₀ Facets T) := by
      apply (finite_facets T).isClosed_sUnion
      rintro _ ⟨_, _, _, _, _, _, rfl⟩
      exact isClosed_closure
    intro x hx
    obtain ⟨E, he, hx⟩ := exists_orthant hx
    refine generic_cover T hc (fun y hy hp hg => ?_) hx
    obtain ⟨k, A, B, hs⟩ := strict_exists hy hp hg
    have h : y ∈ vistalFacet T E A B := subset_closure hs
    exact ⟨_, ⟨E, he, k, A, B, ⟨y, h⟩, rfl⟩, h⟩

/-! ## Optimising at a fixed price -/

-- Only splits conflicting with a positive source split have a price. A selection must
-- pay for all its source neighbours, but may pay for additional ones.
private def Selection (T : TreeSpace n) (U V : Finset (Split n)) : Prop :=
  ∀ e ∈ U, (∃ f, 0 < T.1 f ∧ ¬ Compatible e f) ∧
    ∀ f, 0 < T.1 f → ¬ Compatible e f → f ∈ V

private def gain (T : TreeSpace n) (x : Coordinates n) (t : ℝ) (U V : Finset (Split n)) : ℝ :=
  mass x U - t * mass (square T) V

private def value (T : TreeSpace n) (x : Coordinates n) (t : ℝ)
    (A B : Fin k → Finset (Split n)) : ℝ := ∑ i, max (gain T x t (A i) (B i)) 0

private theorem gain_add (T : TreeSpace n) (x y : Coordinates n) (t u : ℝ)
    (U V : Finset (Split n)) : gain T (x + y) (t + u) U V = gain T x t U V + gain T y u U V := by
  have hm : mass (x + y) U = mass x U + mass y U := map_add (total U) x y
  unfold gain
  rw [hm, add_mul, add_sub_add_comm]

private theorem gain_eq (x : Coordinates n) (t : ℝ) (U : Finset (Split n))
    (hv : 0 < mass (square T) V) :
    gain T x t U V = (ratio T U V x - t) * mass (square T) V := by
  rw [ratio_eq, sub_mul, div_mul_cancel₀ _ hv.ne']
  rfl

-- (P3) is exactly nonpositive gain for each local selection at the block's own price.
private theorem block_iff (hv : 0 < mass (square T) V) {I J} (hi : I ⊆ U) (hj : J ⊆ V) :
    mass (square T) J * mass x I ≤ mass (square T) (V \ J) * mass x (U \ I) ↔
      gain T x (ratio T U V x) I (V \ J) ≤ 0 := by
  rw [gain, sub_nonpos, ratio_eq, div_mul_eq_mul_div, le_div_iff₀ hv,
    mass_sdiff _ hj, mass_sdiff _ hi]
  constructor <;> intro h <;> linarith only [h]

private theorem local_bound (hs : IsPositiveSupport T E A B) (hw : Weak T E A B x)
    (h : Selection T U V) (i) (t : ℝ) :
    gain T x t (A i ∩ U) (B i ∩ V) ≤ max (gain T x t (A i) (B i)) 0 := by
  let r := ratio T (A i) (B i) x
  have hc (e) (he : e ∈ A i ∩ U) (f) (hf : f ∈ B i \ (B i ∩ V)) : Compatible e f := by
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hf
    have hp := ((hs.2.2.1 f).mp ⟨i, hb⟩).1
    exact by_contra fun hne => hn (Finset.mem_inter.mpr ⟨hb,
      (h e (Finset.mem_inter.mp he).2).2 f hp hne⟩)
  have hb : gain T x r (A i ∩ U) (B i ∩ V) ≤ 0 := by
    have hp := (block_iff (x := x) (hs.pos i) Finset.inter_subset_left
      Finset.sdiff_subset).mp (hw.2.2 i _ Finset.inter_subset_left _ Finset.sdiff_subset hc)
    simpa only [Finset.sdiff_sdiff_eq_self Finset.inter_subset_left] using hp
  rw [gain_eq x t _ (hs.pos i)]
  change _ ≤ max ((r - t) * _) 0
  unfold gain at hb ⊢
  rcases le_total t r with ht | ht
  · apply le_max_of_le_left
    have hle : mass (square T) (B i ∩ V) ≤ mass (square T) (B i) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun f _ _ => sq_nn T f
    linarith only [hb, mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ht)]
  · apply le_max_of_le_right
    linarith only [hb, mul_le_mul_of_nonneg_right ht (mass_nn (sq_nn T) (B i ∩ V))]

private theorem sum_inter (x : Coordinates n) (U : Finset (Split n))
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    (∑ i, mass x (A i ∩ U)) = mass x (Finset.univ.biUnion fun i => A i ∩ U) := by
  unfold mass
  exact (Finset.sum_biUnion (fun i _ j _ hij => (hd i j hij).mono
    Finset.inter_subset_left Finset.inter_subset_left)).symm

private theorem value_bound (hs : IsPositiveSupport T E A B) (hw : Weak T E A B x)
    (h : Selection T U V) {t : ℝ} (ht : 0 ≤ t) : gain T x t U V ≤ value T x t A B := by
  have ha : (∑ i, mass x (A i ∩ U)) = mass x U := by
    rw [sum_inter x U (fun i j hij => (hs.2.2.2.1 i j hij).1)]
    apply Finset.sum_subset
    · intro e he
      obtain ⟨_, _, hi⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_inter.mp hi).2
    · intro e he hn
      apply hw.1.2
      intro he'
      obtain ⟨i, hi⟩ := (hs.2.1 e).mpr ⟨he', (h e he).1⟩
      exact hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hi, he⟩⟩)
  have hb : (∑ i, mass (square T) (B i ∩ V)) ≤ mass (square T) V := by
    rw [sum_inter _ V (fun i j hij => (hs.2.2.2.1 i j hij).2)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun f _ _ => sq_nn T f)
    intro f hf
    obtain ⟨_, _, hi⟩ := Finset.mem_biUnion.mp hf
    exact (Finset.mem_inter.mp hi).2
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun i _ => local_bound hs hw h i t)
  simp only [gain, Finset.sum_sub_distrib, ← Finset.mul_sum, ha]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hb ht) _

-- Assemble selections from individual blocks. (P1) means that only a payment in the
-- same block or in a later block can be necessary.
private theorem assemble (hs : IsPositiveSupport T E A B) (L R : Fin k → Finset (Split n))
    (hl : ∀ i, L i ⊆ A i) (hr : ∀ i, R i ⊆ B i)
    (hc : ∀ i j, i ≤ j → ∀ e ∈ L i, ∀ f ∈ B j, ¬ Compatible e f → f ∈ R j) :
    ∃ U V, Selection T U V ∧ ∀ x t, gain T x t U V = ∑ i, gain T x t (L i) (R i) := by
  refine ⟨Finset.univ.biUnion L, Finset.univ.biUnion R, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    obtain ⟨he, hp⟩ := (hs.2.1 e).mp ⟨i, hl i hi⟩
    refine ⟨hp, fun f hf hn => ?_⟩
    obtain ⟨j, hj⟩ := (hs.2.2.1 f).mpr ⟨hf, e, he, hn⟩
    have hij := le_of_not_gt fun h => hn (hs.2.2.2.2 i j h e (hl i hi) f hj)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hc i j hij e hi f hj hn⟩
  · intro x t
    have dl : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) L :=
      fun i _ j _ hij => (hs.2.2.2.1 i j hij).1.mono (hl i) (hl j)
    have dr : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) R :=
      fun i _ j _ hij => (hs.2.2.2.1 i j hij).2.mono (hr i) (hr j)
    simp only [gain, mass, Finset.sum_biUnion dl, Finset.sum_biUnion dr, Finset.sum_sub_distrib,
      Finset.mul_sum]

private theorem value_attained (hs : IsPositiveSupport T E A B) (hw : Weak T E A B x)
    (t : ℝ) : ∃ U V, Selection T U V ∧ gain T x t U V = value T x t A B := by
  let r i := ratio T (A i) (B i) x
  let pick (L : Fin k → Finset (Split n)) (i) := if t ≤ r i then L i else ∅
  have sub (L : Fin k → Finset (Split n)) (i) : pick L i ⊆ L i := by
    unfold pick
    split <;> simp
  have hc (i j : Fin k) (hij : i ≤ j) (e) (he : e ∈ pick A i) (f) (hf : f ∈ B j)
      (_ : ¬ Compatible e f) : f ∈ pick B j := by
    have hi : t ≤ r i := by by_contra hn; simp [pick, hn] at he
    have hj : t ≤ r j := hi.trans (hw.2.1 hij)
    simpa only [pick, ite_eq_left hj] using hf
  obtain ⟨U, V, h, he⟩ := assemble hs _ _ (sub A) (sub B) hc
  refine ⟨U, V, h, (he x t).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  by_cases hi : t ≤ r i
  · have hn : 0 ≤ gain T x t (A i) (B i) := by
      rw [gain_eq x t _ (hs.pos i)]
      exact mul_nonneg (sub_nonneg.mpr hi) (hs.pos i).le
    simp only [pick, ite_eq_left hi, max_eq_left hn]
  · have hn : gain T x t (A i) (B i) ≤ 0 := by
      rw [gain_eq x t _ (hs.pos i)]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hi)) (hs.pos i).le
    rw [max_eq_right hn]
    simp [pick, hi, gain, mass]

/-! ## Splitting a price on a common facet -/

-- Choose the least nonnegative u above each min(aᵢ, t - bᵢ). The two sorted sequences
-- ensure it is also below each max(aᵢ, t - bᵢ). Thus the two gains have the same sign.
private theorem split_price (a b : Fin k → ℝ) (ha : Monotone a) (hb : Monotone b)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ i, 0 ≤ b i) :
    ∃ u : ℝ → ℝ, Monotone u ∧ ∀ t, 0 ≤ t → 0 ≤ u t ∧ u t ≤ t ∧
      ∀ i, (u t ≤ a i ∧ t - u t ≤ b i) ∨ (a i ≤ u t ∧ b i ≤ t - u t) := by
  have hex (t : ℝ) : ∃ v : ℝ, 0 ≤ v ∧ (∀ i, min (a i) (t - b i) ≤ v) ∧
      ∀ w : ℝ, 0 ≤ w → (∀ i, min (a i) (t - b i) ≤ w) → v ≤ w := by
    let S := insert 0 (Finset.univ.image fun i => min (a i) (t - b i))
    have hn : S.Nonempty := Finset.insert_nonempty ..
    refine ⟨S.max' hn, Finset.le_max' _ _ (Finset.mem_insert_self ..),
      fun i => Finset.le_max' S (min (a i) (t - b i)) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)), fun w hw h => ?_⟩
    apply Finset.max'_le
    simp [S, hw, h]
  choose u hu hl hm using hex
  refine ⟨u, fun s t h => hm s _ (hu t) (fun i =>
    (min_le_min_left _ (sub_le_sub_right h _)).trans (hl t i)), fun t ht =>
    ⟨hu t, hm t _ ht (fun i => (min_le_right ..).trans (sub_le_self _ (hb₀ i))), ?_⟩⟩
  intro i
  have hh : u t ≤ max (a i) (t - b i) := by
    refine hm t _ ((ha₀ i).trans (le_max_left ..)) fun j => ?_
    rcases le_total i j with h | h
    · exact (min_le_right ..).trans ((sub_le_sub_left (hb h) t).trans (le_max_right ..))
    · exact (min_le_left ..).trans ((ha h).trans (le_max_left ..))
  rcases le_total (a i) (t - b i) with h | h
  · exact Or.inr ⟨(min_eq_left h ▸ hl t i : a i ≤ u t),
      le_sub_comm.mp (max_eq_right h ▸ hh : u t ≤ t - b i)⟩
  · exact Or.inl ⟨(max_eq_left h ▸ hh : u t ≤ a i),
      sub_le_comm.mp (min_eq_right h ▸ hl t i : t - b i ≤ u t)⟩

private theorem value_split (hs : IsPositiveSupport T E A B) (hx : Weak T E A B x)
    (hy : Weak T E A B y) : ∃ u : ℝ → ℝ, Monotone u ∧ ∀ t, 0 ≤ t →
      0 ≤ u t ∧ 0 ≤ t - u t ∧ value T (x + y) t A B =
        value T x (u t) A B + value T y (t - u t) A B := by
  have nn {z} (hz : Weak T E A B z) (i) : 0 ≤ ratio T (A i) (B i) z := by
    rw [ratio_eq]
    exact div_nonneg (mass_nn hz.1.1 _) (hs.pos i).le
  obtain ⟨u, hu, h⟩ := split_price _ _ hx.2.1 hy.2.1 (nn hx) (nn hy)
  refine ⟨u, hu, fun t ht => ⟨(h t ht).1, sub_nonneg.mpr (h t ht).2.1, ?_⟩⟩
  unfold value
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he := gain_add T x y (u t) (t - u t) (A i) (B i)
  rw [add_sub_cancel] at he
  rw [he, gain_eq x _ _ (hs.pos i), gain_eq y _ _ (hs.pos i)]
  rcases (h t ht).2.2 i with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h₁ := mul_nonneg (sub_nonneg.mpr ha) (hs.pos i).le
    have h₂ := mul_nonneg (sub_nonneg.mpr hb) (hs.pos i).le
    rw [max_eq_left (add_nonneg h₁ h₂), max_eq_left h₁, max_eq_left h₂]
  · have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (hs.pos i).le
    have h₂ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (hs.pos i).le
    rw [max_eq_right (add_nonpos h₁ h₂), max_eq_right h₁, max_eq_right h₂, add_zero]

private def suffixGain (T : TreeSpace n) (x : Coordinates n) (t : ℝ)
    (A B : Fin k → Finset (Split n)) (i : Fin k) : ℝ :=
  ∑ j, if i < j then gain T x t (A j) (B j) else 0

private theorem suffix_add (T : TreeSpace n) (x y : Coordinates n) (t u : ℝ)
    (A B : Fin k → Finset (Split n)) (i) : suffixGain T (x + y) (t + u) A B i =
      suffixGain T x t A B i + suffixGain T y u A B i := by
  simp only [suffixGain, gain_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split <;> simp

private theorem suffix_value (hs : IsPositiveSupport T E A B) (hw : Weak T E A B x) (i) :
    value T x (ratio T (A i) (B i) x) A B = suffixGain T x (ratio T (A i) (B i) x) A B i := by
  apply Finset.sum_congr rfl
  intro j _
  rw [gain_eq _ _ _ (hs.pos j)]
  split
  · rename_i hij
    exact max_eq_left (mul_nonneg (sub_nonneg.mpr (hw.2.1 hij.le)) (hs.pos j).le)
  · rename_i hij
    exact max_eq_right (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hw.2.1 (le_of_not_gt hij))) (hs.pos j).le)

-- Taking every later block leaves a free choice of a local selection in block i.
private theorem suffix_selection (hs : IsPositiveSupport T E A B) (i : Fin k)
    (hu : U ⊆ A i) (hv : V ⊆ B i) (hc : ∀ e ∈ U, ∀ f ∈ B i, ¬ Compatible e f → f ∈ V) :
    ∃ L R, Selection T L R ∧ ∀ x t, gain T x t L R = suffixGain T x t A B i + gain T x t U V := by
  let pick (C : Fin k → Finset (Split n)) (W : Finset (Split n)) (j) :=
    if i < j then C j else if i = j then W else ∅
  have sub (C : Fin k → Finset (Split n)) {W} (hw : W ⊆ C i) (j) : pick C W j ⊆ C j := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [pick, h]
    · simpa [pick] using hw
    · simp [pick, h.not_gt, h.ne']
  have hcover (j l : Fin k) (hjl : j ≤ l) (e) (he : e ∈ pick A U j) (f) (hf : f ∈ B l)
      (hn : ¬ Compatible e f) : f ∈ pick B V l := by
    have hij : i ≤ j := le_of_not_gt fun h => by simp [pick, h.not_gt, h.ne'] at he
    rcases (hij.trans hjl).eq_or_lt with rfl | h
    · obtain rfl := le_antisymm hij hjl
      simpa [pick] using hc e (by simpa [pick] using he) f hf hn
    · simpa [pick, h] using hf
  obtain ⟨L, R, h, he⟩ := assemble hs _ _ (sub A hu) (sub B hv) hcover
  refine ⟨L, R, h, fun x t => ?_⟩
  have hg (j) : gain T x t (pick A U j) (pick B V j) =
      (if i < j then gain T x t (A j) (B j) else 0) +
      (if i = j then gain T x t U V else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [pick, h, h.ne]
    · simp [pick]
    · simp [pick, h.not_gt, h.ne', gain, mass]
  simp only [he, hg, Finset.sum_add_distrib, suffixGain, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

variable {m : ℕ} {G : Finset (Split n)} {P Q : Fin m → Finset (Split n)}

private theorem suffix_bound (hs : IsPositiveSupport T E A B) (hw : Weak T E A B x)
    (hd : IsPositiveSupport T G P Q) (i : Fin m) {t : ℝ} (ht : 0 ≤ t)
    (hu : U ⊆ P i) (hv : V ⊆ Q i) (hc : ∀ e ∈ U, ∀ f ∈ Q i, ¬ Compatible e f → f ∈ V) :
    suffixGain T x t P Q i + gain T x t U V ≤ value T x t A B := by
  obtain ⟨L, R, h, he⟩ := suffix_selection hd i hu hv hc
  rw [← he]
  exact value_bound hs hw h ht

private theorem suffix_le (hs : IsPositiveSupport T E A B) (hw : Weak T E A B x)
    (hd : IsPositiveSupport T G P Q) (i : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    suffixGain T x t P Q i ≤ value T x t A B := by
  simpa [gain, mass] using
    suffix_bound hs hw hd i ht (Finset.empty_subset _) (Finset.empty_subset _) (by simp)

-- Both the open and closed suffix are optimal at the breakpoint of the sum. Each
-- summand then attains its bound on each suffix, forcing the same tie there.
private theorem transfer_block (hs : IsPositiveSupport T E A B) (hx : Weak T E A B x)
    (hy : Weak T E A B y) (hd : IsPositiveSupport T G P Q) (hz : Weak T G P Q (x + y))
    (i : Fin m) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : ratio T (P i) (Q i) (x + y) = u + v)
    (hsplit : value T (x + y) (u + v) A B = value T x u A B + value T y v A B) :
    ratio T (P i) (Q i) x = u ∧ ∀ I ⊆ P i, ∀ J ⊆ Q i,
      (∀ e ∈ I, ∀ f ∈ J, Compatible e f) → gain T x u I (Q i \ J) ≤ 0 := by
  have hxy : Weak T E A B (x + y) := (weak_system T E A B).add hx hy
  obtain ⟨L, R, h, hmax⟩ := value_attained hs hxy (u + v)
  have hle := value_bound hd hz h (add_nonneg hu hv)
  have htail := suffix_value hd hz i
  rw [he] at htail
  rw [hmax, hsplit, htail, suffix_add] at hle
  have h₁ := suffix_le hs hx hd i hu
  have h₂ := suffix_le hs hy hd i hv
  have h₃ := suffix_bound hs hx hd i hu (Finset.Subset.refl _) (Finset.Subset.refl _)
    (fun _ _ _ hf _ => hf)
  have h₄ := suffix_bound hs hy hd i hv (Finset.Subset.refl _) (Finset.Subset.refl _)
    (fun _ _ _ hf _ => hf)
  have hzero : gain T x u (P i) (Q i) + gain T y v (P i) (Q i) = 0 := by
    rw [← gain_add, gain_eq _ _ _ (hd.pos i), he, sub_self, zero_mul]
  constructor
  · have hgain : gain T x u (P i) (Q i) = 0 := by linarith only [hle, h₁, h₂, h₃, h₄, hzero]
    rw [gain_eq _ _ _ (hd.pos i)] at hgain
    exact sub_eq_zero.mp ((mul_eq_zero.mp hgain).resolve_right (hd.pos i).ne')
  · intro I hi J hj hc
    have h := suffix_bound hs hx hd i hu hi (show Q i \ J ⊆ Q i from Finset.sdiff_subset)
      (fun e he f hf hn => Finset.mem_sdiff.mpr ⟨hf, fun hj => hn (hc e he f hj)⟩)
    linarith only [hle, h₂, h]

private theorem weak_transfer (hs : IsPositiveSupport T E A B) (hx : Weak T E A B x)
    (hy : Weak T E A B y) (hd : IsPositiveSupport T G P Q) (hz : Weak T G P Q (x + y)) :
    Weak T G P Q x := by
  obtain ⟨u, hu, h⟩ := value_split hs hx hy
  let r i := ratio T (P i) (Q i) (x + y)
  have ht (i) : 0 ≤ r i := by
    unfold r
    rw [ratio_eq]
    exact div_nonneg (mass_nn hz.1.1 _) (hd.pos i).le
  have step (i) := transfer_block hs hx hy hd hz i (h _ (ht i)).1 (h _ (ht i)).2.1
    (add_sub_cancel (u (r i)) (r i)).symm (by rw [add_sub_cancel]; exact (h _ (ht i)).2.2)
  refine ⟨orthant_add hx.1.1 hy.1.1 hz.1, ?_, ?_⟩
  · intro i j hij
    exact (step i).1.le.trans ((hu (hz.2.1 hij)).trans (step j).1.ge)
  · intro i I hi J hj hc
    rw [block_iff (hd.pos i) hi hj, (step i).1]
    exact (step i).2 I hi J hj hc

/-! ## The single-source subdivision -/

private theorem subdivision {S : Set (Set (Coordinates n))} (fin : S.Finite)
    (poly : ∀ C ∈ S, IsPolyhedralCone C) (cover : ⋃₀ S = squaredTreeSpace n)
    (faces : ∀ C ∈ S, ∀ F, IsExposed ℝ C F → F ∈ S)
    (transfer : ∀ C ∈ S, ∀ D ∈ S, ∀ x ∈ C, ∀ y ∈ C, x + y ∈ D → x ∈ D)
    (refines : ∀ C ∈ S, ∃ E, IsOrthant E ∧ C ⊆ orthant E) : IsVistalSubdivision S := by
  have h (C) (hc : C ∈ S) (D) (hd : D ∈ S) : IsExposed ℝ C (C ∩ D) :=
    exposed_of_add (poly C hc) ((poly C hc).meet (poly D hd)) Set.inter_subset_left
      (fun x hx y hy hz => ⟨hx, transfer C hc D hd x hx y hy hz.2⟩)
  exact ⟨fin, poly, cover, faces, fun C hc D hd => ⟨h C hc D hd,
    by rw [Set.inter_comm]; exact h D hd C hc⟩, refines⟩

private theorem facet_poly (hc : C ∈ Facets T) : IsPolyhedralCone C := by
  obtain ⟨E, _, k, A, B, hn, rfl⟩ := hc
  rw [(facet_desc hn).2]
  exact (weak_system T E A B).poly

private theorem facet_transfer (hc : C ∈ Facets T) (hd : D ∈ Facets T)
    (hx : x ∈ C) (hy : y ∈ C) (hz : x + y ∈ D) : x ∈ D := by
  obtain ⟨E, _, k, A, B, h₁, rfl⟩ := hc
  obtain ⟨G, _, m, P, Q, h₂, rfl⟩ := hd
  rw [(facet_desc h₁).2] at hx hy
  rw [(facet_desc h₂).2] at hz ⊢
  exact weak_transfer (facet_desc h₁).1 hx hy (facet_desc h₂).1 hz

private theorem cell_iff : C ∈ vistalCells T ↔ ∃ D ∈ Facets T, IsExposed ℝ D C := by
  constructor
  · rintro ⟨E, he, k, A, B, hn, hf⟩
    exact ⟨_, ⟨E, he, k, A, B, hn, rfl⟩, hf⟩
  · rintro ⟨_, ⟨E, he, k, A, B, hn, rfl⟩, hf⟩
    exact ⟨E, he, k, A, B, hn, hf⟩

private theorem single_subdivision (T : TreeSpace n) : IsVistalSubdivision (vistalCells T) := by
  have poly (C) (hc : C ∈ vistalCells T) : IsPolyhedralCone C := by
    obtain ⟨D, hd, h⟩ := cell_iff.mp hc
    exact (facet_poly hd).of_exposed h
  refine subdivision ?_ poly ?_ ?_ ?_ ?_
  · refine ((finite_facets T).biUnion fun D hd => finite_faces (facet_poly hd)).subset ?_
    intro C hc
    obtain ⟨D, hd, h⟩ := cell_iff.mp hc
    exact Set.mem_biUnion hd h
  · rw [← facets_cover T]
    refine Set.Subset.antisymm ?_ (Set.sUnion_mono fun C hc =>
      cell_iff.mpr ⟨C, hc, IsExposed.refl _⟩)
    rintro x ⟨C, hc, hx⟩
    obtain ⟨D, hd, h⟩ := cell_iff.mp hc
    exact ⟨D, hd, h.subset hx⟩
  · intro C hc F hf
    obtain ⟨D, hd, h⟩ := cell_iff.mp hc
    refine cell_iff.mpr ⟨D, hd, exposed_of_add (facet_poly hd) ((poly C hc).of_exposed hf)
      (hf.subset.trans h.subset) ?_⟩
    intro x hx y hy hz
    exact face_add (poly C hc) hf (face_add (facet_poly hd) h hx hy (hf.subset hz))
      (face_add (facet_poly hd) h hy hx (add_comm x y ▸ hf.subset hz)) hz
  · intro C hc D hd x hx y hy hz
    obtain ⟨M, hm, h⟩ := cell_iff.mp hc
    obtain ⟨N, hn, g⟩ := cell_iff.mp hd
    have hxy := g.subset hz
    exact face_add (facet_poly hn) g (facet_transfer hm hn (h.subset hx) (h.subset hy) hxy)
      (facet_transfer hm hn (h.subset hy) (h.subset hx) (add_comm x y ▸ hxy)) hz
  · rintro C ⟨E, he, k, A, B, hn, h⟩
    refine ⟨E, he.1, h.subset.trans ?_⟩
    rw [(facet_desc hn).2]
    exact fun _ hx => hx.1

/-! ## Natural orthants and common refinements -/

private def naturalCells (n : ℕ) : Set (Set (Coordinates n)) :=
  {C | C = ∅ ∨ ∃ E, IsOrthant E ∧ C = orthant E}

private theorem orthant_face (he : IsOrthant E) (hf : IsExposed ℝ (orthant E) F) :
    F ∈ naturalCells n := by
  classical
  obtain rfl | hn := F.eq_empty_or_nonempty
  · exact Or.inl rfl
  obtain ⟨l, hl, rfl⟩ := exposed_desc (system_orthant E) hf hn
  let v (e : Split n) : Coordinates n := Pi.single e 1
  let G := E.filter fun e => l (v e) = 0
  have hg : G ⊆ E := Finset.filter_subset ..
  have hv (e) (he : e ∈ E) : l (v e) ≤ 0 := by
    apply hl
    constructor
    · intro f
      by_cases h : f = e <;> simp [v, h, Pi.single_eq_of_ne]
    · intro f hf
      exact Pi.single_eq_of_ne (show f ≠ e from fun h => hf (h ▸ he)) _
  have sum (x) (hx : x ∈ orthant E) : (∑ e ∈ E, x e * l (v e)) = l x := by
    have hx' : ∑ e ∈ E, x e • v e = x := by
      ext f
      by_cases h : f ∈ E
      · simp [Finset.sum_apply, v, Pi.single_apply, h]
      · simp [Finset.sum_apply, v, Pi.single_apply, h, hx.2 f h]
    simpa using congrArg l hx'
  refine Or.inr ⟨G, ⟨fun e h => he.1 e (hg h), fun e h f h' => he.2 e (hg h) f (hg h')⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    have hz := (sum x hx).trans ((hl x hx).antisymm hn)
    have heq := (Finset.sum_eq_zero_iff_of_nonpos fun e h =>
      mul_nonpos_of_nonneg_of_nonpos (hx.1 e) (hv e h)).mp hz
    refine ⟨hx.1, fun e he => ?_⟩
    by_cases h : e ∈ E
    · exact (mul_eq_zero.mp (heq e h)).resolve_right fun hh => he (Finset.mem_filter.mpr ⟨h, hh⟩)
    · exact hx.2 e h
  · intro hx
    have h : x ∈ orthant E := ⟨hx.1, fun e he => hx.2 e (mt (@hg e) he)⟩
    refine ⟨h, ?_⟩
    rw [← sum x h]
    apply le_of_eq
    symm
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : e ∈ G
    · rw [(Finset.mem_filter.mp he).2, mul_zero]
    · rw [hx.2 e he, zero_mul]

private theorem natural_subdivision (n : ℕ) : IsVistalSubdivision (naturalCells n) := by
  classical
  refine subdivision ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((Set.finite_range (orthant (n := n))).insert ∅).subset fun C h =>
      h.imp_right fun ⟨E, _, he⟩ => ⟨E, he.symm⟩
  · rintro _ (rfl | ⟨E, _, rfl⟩)
    · exact Or.inl rfl
    · exact (system_orthant E).poly
  · ext x
    constructor
    · rintro ⟨_, rfl | ⟨E, he, rfl⟩, hx⟩
      · exact hx.elim
      · exact orthant_square he hx
    · intro hx
      obtain ⟨E, he, hx⟩ := exists_orthant hx
      exact ⟨_, Or.inr ⟨E, he.1, rfl⟩, hx⟩
  · rintro _ (rfl | ⟨E, he, rfl⟩) F hf
    · exact Or.inl (Set.eq_empty_of_subset_empty hf.subset)
    · exact orthant_face he hf
  · rintro _ (rfl | ⟨E, _, rfl⟩) D hd x hx y hy hz
    · exact hx.elim
    · obtain rfl | ⟨G, _, rfl⟩ := hd
      · exact hz.elim
      · exact orthant_add hx.1 hy.1 hz
  · rintro _ (rfl | ⟨E, he, rfl⟩)
    · exact ⟨∅, by simp [IsOrthant], Set.empty_subset _⟩
    · exact ⟨E, he, Set.Subset.rfl⟩

private theorem IsVistalSubdivision.transfer {S : Set (Set (Coordinates n))}
    (h : IsVistalSubdivision S) (hc : C ∈ S) (hd : D ∈ S) (hx : x ∈ C) (hy : y ∈ C)
    (hz : x + y ∈ D) : x ∈ D := by
  have hp := h.2.1 C hc
  have hf := (h.2.2.2.2.1 C hc D hd).1
  exact (face_add hp hf hx hy ⟨(hp.rep ⟨x, hx⟩).add hx hy, hz⟩).2

private theorem common_refinement {S R : Set (Set (Coordinates n))} (hs : IsVistalSubdivision S)
    (hr : IsVistalSubdivision R) : IsVistalSubdivision (Set.image2 (· ∩ ·) S R) := by
  refine subdivision (hs.1.image2 _ hr.1) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨C, hc, D, hd, rfl⟩
    exact (hs.2.1 _ hc).meet (hr.2.1 _ hd)
  · ext x
    constructor
    · rintro ⟨_, ⟨C, hc, D, hd, rfl⟩, hx, _⟩
      rw [← hs.2.2.1]
      exact ⟨C, hc, hx⟩
    · intro hx
      obtain ⟨C, hc, hx'⟩ := Set.mem_sUnion.mp (hs.2.2.1.symm ▸ hx : x ∈ ⋃₀ S)
      obtain ⟨D, hd, hx''⟩ := Set.mem_sUnion.mp (hr.2.2.1.symm ▸ hx : x ∈ ⋃₀ R)
      exact ⟨_, ⟨C, hc, D, hd, rfl⟩, hx', hx''⟩
  · rintro _ ⟨C, hc, D, hd, rfl⟩ F hf
    obtain ⟨A, B, ha, hb, rfl⟩ := faces_of_inter (hs.2.1 _ hc) (hr.2.1 _ hd) hf
    exact ⟨A, hs.2.2.2.1 _ hc _ ha, B, hr.2.2.2.1 _ hd _ hb, rfl⟩
  · rintro _ ⟨C, hc, D, hd, rfl⟩ _ ⟨F, hf, G, hg, rfl⟩ x hx y hy hz
    exact ⟨hs.transfer hc hf hx.1 hy.1 hz.1, hr.transfer hd hg hx.2 hy.2 hz.2⟩
  · rintro _ ⟨C, hc, D, hd, rfl⟩
    obtain ⟨E, he, hsub⟩ := hs.2.2.2.2.2 C hc
    exact ⟨E, he, Set.inter_subset_left.trans hsub⟩

private theorem multi_zero (T : Fin 0 → TreeSpace n) : multivistalCells T = naturalCells n := by
  ext C
  constructor
  · rintro (rfl | ⟨E, he, V, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨E, he, by simp⟩
  · rintro (rfl | ⟨E, he, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨E, he, Fin.elim0, by simp, by simp⟩

private theorem multi_succ {r : ℕ} (T : Fin (r + 1) → TreeSpace n) :
    multivistalCells T = Set.image2 (· ∩ ·) (vistalCells (T 0))
      (multivistalCells (fun i : Fin r => T i.succ)) := by
  ext C
  constructor
  · rintro (rfl | ⟨E, he, V, hv, rfl⟩)
    · have h : ∅ ∈ vistalCells (T 0) := by
        let star : TreeSpace n := ⟨0, by simp⟩
        have hz : square star ∈ squaredTreeSpace n := ⟨star, rfl⟩
        have hs := single_subdivision (T 0)
        rw [← hs.2.2.1] at hz
        obtain ⟨C, hc, _⟩ := hz
        exact hs.2.2.2.1 C hc ∅ isExposed_empty
      exact ⟨∅, h, ∅, Or.inl rfl, by simp⟩
    · refine ⟨V 0, hv 0, _, Or.inr ⟨E, he, fun i => V i.succ, fun i => hv _, rfl⟩, ?_⟩
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_succ]
      exact and_left_comm
  · rintro ⟨D, hd, _, rfl | ⟨E, he, V, hv, rfl⟩, rfl⟩
    · exact Or.inl (Set.inter_empty _)
    · refine Or.inr ⟨E, he, Fin.cons D V, ?_, ?_⟩
      · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
        exact ⟨hd, hv⟩
      · ext x
        simp only [Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_succ, Fin.cons_zero,
          Fin.cons_succ]
        exact and_left_comm

private theorem multi_subdivision {r : ℕ} (T : Fin r → TreeSpace n) :
    IsVistalSubdivision (multivistalCells T) := by
  induction r with
  | zero => rw [multi_zero]; exact natural_subdivision n
  | succ r ih => rw [multi_succ]; exact common_refinement (single_subdivision _) (ih _)

/-- **Vistal and multivistal polyhedral subdivisions of BHV tree space.** For each fixed
source tree, vistal cells form a finite polyhedral subdivision in squared coordinates,
refining the natural orthants. For every finite source family, intersections in common
orthants, together with the empty face, form a subdivision with the same properties.

The model uses interior splits on `Fin (n + 1)`, including distinguished leaf `0`. The empty
face and the empty source family are allowed.

Source: Ezra Miller, Megan Owen and J. Scott Provan, "Polyhedral computational geometry for
averaging metric phylogenetic trees", Advances in Applied Mathematics 68 (2015), 51–91,
doi:10.1016/j.aam.2015.04.002; preprint arXiv:1211.7046v2, Theorem 1.2, Remark 1.5, Definitions
3.3–3.4, Theorems 3.25 and 3.30, and Corollary 3.34, in the preprint's numbering
(not read; unverified). -/
public theorem vistal_polyhedral_subdivision (n : ℕ) :
    (∀ T : TreeSpace n, IsVistalSubdivision (vistalCells T)) ∧
      ∀ (r : ℕ) (T : Fin r → TreeSpace n), IsVistalSubdivision (multivistalCells T) :=
  ⟨single_subdivision, fun _ => multi_subdivision⟩

end WantedExt.Biology.VistalSubdivisionWanted
