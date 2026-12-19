/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination

/-!
# Proper 3-coloring for homothets of a planar convex set

We give a counterexample using a lens bounded by two parabolic arcs, rather than a disk.
In a branching construction, follow a path in one designated color. Either it reaches
length `m`, or a whole set of siblings lacks this color. The construction is used twice:

* With two colors, realize paths and sibling sets by subgraphs of quadratic polynomials.
  Reflecting the abscissas of the siblings gives each path a private place to grow.
* With three colors, put a copy of the first construction at each branching. The top
  arcs of lenses pick out paths, and the bottom arcs of smaller lenses recover the
  quadratic tests on siblings. Thus even in the second case there is a monochromatic range.
-/

@[expose] public section

namespace MathlibExt.Geometry.ConvexHomothetThreeColoringWanted

/-- Points of the real Euclidean plane. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- A homothet of `D` with displacement `a` and ratio `r`: the image of `D`
under `x ↦ a + r • x`. Rotations are not allowed. -/
def homothet (D : Set Point) (a : Point) (r : ℝ) : Set Point :=
  (fun x ↦ a + r • x) '' D

/-- Keszegh–Pálvölgyi conjecture for homothets of an arbitrary planar convex
set: for every convex set `D` in the plane — with no boundedness, compactness,
openness, nonempty-interior, or general-position hypotheses — there is a
threshold `m`, depending only on `D`,
such that every finite point set admits a (not necessarily surjective)
3-coloring with no monochromatic homothet copy of `D` containing at least `m`
of its points. The intersection is finite as a subset of `S`, so `ncard`
counts its points. The source proves the polygon case and leaves the arbitrary-convex-set case,
including disks, open; see the entry metadata for its later resolution. -/
def conjecture : Prop :=
  ∀ D : Set Point, Convex ℝ D →
    ∃ m : ℕ, 0 < m ∧
      ∀ S : Finset Point, ∃ color : S → Fin 3, ∀ a r, 0 < r →
        m ≤ ((S : Set Point) ∩ homothet D a r).ncard →
          ∃ x : S, ∃ y : S,
            (x : Point) ∈ homothet D a r ∧ (y : Point) ∈ homothet D a r ∧
              color x ≠ color y

end MathlibExt.Geometry.ConvexHomothetThreeColoringWanted

end

namespace MathlibExt.Geometry.ConvexHomothetThreeColoringWanted

open Filter Set Topology
noncomputable section

abbrev Site := ℝ × ℝ
abbrev Color := Fin 3

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ

def Quad.eval (f : Quad) (x : ℝ) := f.a * x ^ 2 + f.b * x + f.c

def Quad.graph (f : Quad) (x : ℝ) : Site := (x, f.eval x)

-- The compact set K accounts for points in other branches, even those not yet placed.
def Wins (R : Set Site → Prop) (m : ℕ) (s : Finset Site) (c : Site → Color) (K : Set Site) :=
  ∃ E, R E ∧ Disjoint E K ∧ (∃ w : Finset Site, w.card = m ∧ ↑w ⊆ (s : Set Site) ∩ E) ∧
    ∃ d, ∀ q ∈ s, q ∈ E → c q = d

lemma Wins.enlarge {R m s c K} (h : Wins R m s c K) {s' : Finset Site} {K' : Set Site}
    (hs : s ⊆ s') (he : ∀ q ∈ s', q ∈ s ∨ q ∈ K) (hk : K' ⊆ K) : Wins R m s' c K' := by
  obtain ⟨E, hE, hd, ⟨w, hw, hw'⟩, d, hc⟩ := h
  refine ⟨E, hE, hd.mono_right hk, ⟨w, hw, fun q hq ↦ ⟨hs (hw' hq).1, (hw' hq).2⟩⟩,
    d, fun q hq hq' ↦ hc q ((he q hq).resolve_right ?_) hq'⟩
  exact fun hqK ↦ Set.disjoint_left.mp hd hq' hqK

structure Rules where
  range : Set Site → Prop
  valid : Quad → ℝ → Finset Site → Prop
  finish : ∀ {f t p}, valid f t p → ∃ E, range E ∧ ↑p ⊆ E ∧ ∀ q ∈ E, q.2 ≤ f.eval q.1

-- A path p under a quadratic, with room in U to extend it at abscissa t.
structure Position (r : Rules) where
  p : Finset Site
  f : Quad
  t : ℝ
  K : Set Site
  U : Set Site
  valid : r.valid f t p
  compact : IsCompact K
  outside : ∀ q ∈ K, f.eval q.1 < q.2
  room : IsOpen U
  pivot : f.graph t ∈ U
  fresh : ∀ q ∈ U, ∀ z ∈ K ∪ (p : Set Site), q.1 ≠ z.1

-- A fan of extensions: v i is the new vertex, g i the new quadratic, u i the next
-- abscissa. The open set V protects the side ranges witnessing a win on siblings.
structure Fan {r : Rules} (s : Position r) (m : ℕ) (L : Set Color) (b : Color)
    (ι : Type) [Fintype ι] where
  v : ι → Site
  g : ι → Quad
  u : ι → ℝ
  V : Set Site
  room : IsOpen V
  mem : ∀ i, v i ∈ s.U
  inj : Function.Injective fun i ↦ (v i).1
  next : ∀ i, r.valid (g i) (u i) (insert (v i) s.p)
  outside : ∀ i, ∀ q ∈ s.K, (g i).eval q.1 < q.2
  single : ∀ i j, i ≠ j → (g i).eval (v j).1 < (v j).2
  pivot : ∀ i, (g i).graph (u i) ∈ s.U ∩ V
  gap : ∀ i j, u i ≠ (v j).1
  lead : ∀ i j, i ≠ j → (g j).eval (u i) < (g i).eval (u i)
  side : ∀ c : Site → Color, (∀ i, c (v i) ∈ L) → (∀ i, c (v i) ≠ b) →
    Wins r.range m (Finset.univ.image v) c (s.K ∪ (s.p : Set Site) ∪ V)

variable {r : Rules} {s : Position r} {m : ℕ} {L : Set Color} {b : Color}
  {ι : Type} [Fintype ι]

-- Keep the horizontal projections of distinct patches disjoint as well. This lets us
-- use the resulting two-color configuration as a set of siblings in the second game.
lemma Fan.patches (a : Fan s m L b ι) :
    ∃ W : ι → Set Site, (∀ i, IsCompact (W i)) ∧
      (∀ i, (a.g i).graph (a.u i) ∈ interior (W i)) ∧
      (∀ i, ∀ q ∈ W i, q ∈ s.U ∩ a.V ∧ (∀ j, q.1 ≠ (a.v j).1) ∧
        ∀ j, i ≠ j → (a.g j).eval q.1 < q.2) ∧
      (∀ i j, i ≠ j → ∀ q ∈ W i, ∀ z ∈ W j, q.1 ≠ z.1) := by
  let D (i : ι) : Set Site := {q | q ∈ s.U ∩ a.V ∧ (∀ j, q.1 ≠ (a.v j).1) ∧
    ∀ j, i ≠ j → (a.g j).eval q.1 < q.2 ∧ dist q.1 (a.u i) < dist q.1 (a.u j)}
  have hD (i) : IsOpen (D i) := by
    simp only [D, Set.ofPred_and, Set.ofPred_mem_eq, Set.ofPred_forall]
    refine (s.room.inter a.room).inter (IsOpen.inter (isOpen_iInter_of_finite fun j ↦
      isOpen_ne_fun continuous_fst continuous_const) ?_)
    refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦ ?_
    exact (isOpen_lt (by unfold Quad.eval; fun_prop) continuous_snd).inter
      (isOpen_lt (by fun_prop) (by fun_prop))
  have hmem (i) : (a.g i).graph (a.u i) ∈ D i := by
    refine ⟨a.pivot i, a.gap i, fun j hij ↦ ⟨a.lead i j hij, ?_⟩⟩
    have hne : a.u i ≠ a.u j := by
      intro h
      have h₁ := a.lead i j hij
      rw [h] at h₁
      exact (a.lead j i hij.symm).not_ge h₁.le
    simpa only [Quad.graph, dist_self] using dist_pos.mpr hne
  choose W hW hw hw' using fun i ↦ exists_compact_subset (hD i) (hmem i)
  refine ⟨W, hW, hw, fun i q hq ↦ ⟨(hw' i hq).1, (hw' i hq).2.1,
    fun j hj ↦ ((hw' i hq).2.2 j hj).1⟩, fun i j hij q hq z hz h ↦ ?_⟩
  have ht := ((hw' i hq).2.2 j hij).2
  rw [h] at ht
  exact ht.not_ge ((hw' j hz).2.2 i hij.symm).2.le

def Forces (s : Position r) (m : ℕ) (L : Set Color) (b : Color) : Prop :=
  ∃ T : Finset Site, ↑T ⊆ s.U ∧ InjOn Prod.fst (T : Set Site) ∧
    ∀ c : Site → Color, (∀ q ∈ s.p, c q = b) → (∀ q ∈ T, c q ∈ L) →
      Wins r.range m (s.p ∪ T) c s.K

lemma Fan.force (a : Fan s m L b ι)
    (ih : ∀ s' : Position r, s'.p.card = s.p.card + 1 → Forces s' m L b) :
    Forces s m L b := by
  obtain ⟨W, hW, hw, hsub, hsep⟩ := a.patches
  let K (i : ι) := s.K ∪ ⋃ j : {j // i ≠ j}, insert (a.v j) (W j)
  have next (i) : ∃ T : Finset Site, ↑T ⊆ W i ∧ InjOn Prod.fst (T : Set Site) ∧
      ∀ c : Site → Color, (∀ q ∈ insert (a.v i) s.p, c q = b) → (∀ q ∈ T, c q ∈ L) →
        Wins r.range m (insert (a.v i) s.p ∪ T) c (K i) := by
    have hnew : a.v i ∉ s.p := fun h ↦ s.fresh _ (a.mem i) _ (Or.inr h) rfl
    let child : Position r := {
      p := insert (a.v i) s.p
      f := a.g i
      t := a.u i
      K := K i
      U := interior (W i)
      valid := a.next i
      compact := s.compact.union (isCompact_iUnion fun j ↦ (hW j).insert _)
      outside := by
        rintro q (hq | hq)
        · exact a.outside i q hq
        obtain ⟨j, hj⟩ := mem_iUnion.mp hq
        rcases hj with rfl | hj
        · exact a.single i j j.property
        · exact (hsub j q hj).2.2 i j.property.symm
      room := isOpen_interior
      pivot := hw i
      fresh := by
        intro q hq z hz
        have hq' := interior_subset hq
        have h := s.fresh _ (hsub i q hq').1.1 z
        rcases hz with (hz | hz) | hz
        · exact h (Or.inl hz)
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hz
          rcases hj with rfl | hj
          · exact (hsub i q hq').2.1 j
          · exact hsep i j j.property q hq' z hj
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact (hsub i q hq').2.1 i
          · exact h (Or.inr hz) }
    obtain ⟨T, hT, hinj, hc⟩ := ih child (Finset.card_insert_of_notMem hnew)
    exact ⟨T, hT.trans interior_subset, hinj, hc⟩
  choose T ht hinj hwin using next
  let S := (Finset.univ.image a.v) ∪ Finset.univ.biUnion T
  have mem (q) : q ∈ S ↔ (∃ i, a.v i = q) ∨ ∃ i, q ∈ T i := by simp [S]
  have hv (i) := (mem _).mpr (Or.inl ⟨i, rfl⟩)
  have hT (i) : T i ⊆ S := fun _ h ↦ (mem _).mpr (Or.inr ⟨i, h⟩)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro q hq
    rcases (mem q).mp hq with ⟨i, rfl⟩ | ⟨i, hi⟩
    · exact a.mem i
    · exact (hsub i q (ht i hi)).1.1
  · intro q hq z hz he
    rcases (mem q).mp hq with ⟨i, rfl⟩ | ⟨i, hi⟩ <;>
      rcases (mem z).mp hz with ⟨j, rfl⟩ | ⟨j, hj⟩
    · exact congrArg a.v (a.inj he)
    · exact ((hsub j z (ht j hj)).2.1 i he.symm).elim
    · exact ((hsub i q (ht i hi)).2.1 j he).elim
    · by_cases h : i = j
      · subst j; exact hinj i hi hj he
      exact (hsep i j h q (ht i hi) z (ht j hj) he).elim
  intro c hp hL
  by_cases hb : ∃ i, c (a.v i) = b
  · obtain ⟨i, hi⟩ := hb
    have hw' := hwin i c (by simpa [hi] using hp) (fun q hq ↦ hL q (hT i hq))
    refine hw'.enlarge ?_ ?_ subset_union_left
    · simp only [Finset.union_subset_iff, Finset.insert_subset_iff]
      exact ⟨⟨Finset.mem_union_right _ (hv i), Finset.subset_union_left⟩,
        (hT i).trans Finset.subset_union_right⟩
    · intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_insert_of_mem hq))
      rcases (mem q).mp hq with ⟨j, rfl⟩ | ⟨j, hj⟩
      · by_cases hij : i = j
        · subst j; exact Or.inl (Finset.mem_union_left _ (Finset.mem_insert_self ..))
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j, hij⟩, Or.inl rfl⟩))
      · by_cases hij : i = j
        · subst j; exact Or.inl (Finset.mem_union_right _ hj)
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j, hij⟩, Or.inr (ht j hj)⟩))
  · refine (a.side c (fun i ↦ hL _ (hv i)) (not_exists.mp hb)).enlarge
      (Finset.subset_union_left.trans Finset.subset_union_right) ?_
      (subset_union_left.trans subset_union_left)
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact Or.inr (Or.inl (Or.inr hq))
    rcases Finset.mem_union.mp hq with hq | hq
    · exact Or.inl hq
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq
    exact Or.inr (Or.inr (hsub i q (ht i hi)).1.2)

lemma force_of_fans (step : ∀ s : Position r, Nonempty (Fan s m L b ι))
    (n : ℕ) (s : Position r) (hn : s.p.card + n = m) : Forces s m L b := by
  induction n generalizing s with
  | zero =>
    obtain ⟨E, he, hp, ht⟩ := r.finish s.valid
    refine ⟨∅, by simp, by simp, fun c hc _ ↦ ?_⟩
    rw [Finset.union_empty]
    exact ⟨E, he, disjoint_left.mpr (fun q hq hk ↦ (s.outside q hk).not_ge (ht q hq)),
      ⟨s.p, hn, fun q hq ↦ ⟨hq, hp hq⟩⟩, b, fun q hq _ ↦ hc q hq⟩
  | succ n ih => exact (step s).some.force fun s' hs' ↦ ih s' (by omega)

/-
Resolved false: Damasdi and Palvolgyi (Combinatorica 42 (2022), arXiv:2011.12187) proved that
for every m there is a finite planar point set such that every 3-coloring leaves a disk
containing exactly m points, all of one color; taking D a disk refutes the statement. The
polygon case (Keszegh-Palvolgyi) remains true. Source: G. Damasdi, D. Palvolgyi, Realizing an
m-uniform four-chromatic hypergraph with disks, Combinatorica 42 (2022) 1027-1048,
arXiv:2011.12187, https://arxiv.org/abs/2011.12187. Moved from
`OpenConjectures/Geometry/ConvexHomothetThreeColoring`.
-/
end

end MathlibExt.Geometry.ConvexHomothetThreeColoringWanted
