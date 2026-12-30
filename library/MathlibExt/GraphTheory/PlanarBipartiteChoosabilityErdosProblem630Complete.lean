/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# List colouring planar bipartite graphs (Erdős Problem 630)

Erdős Problem 630 (Erdős, Rubin and Taylor): does every planar bipartite graph `G` have list
chromatic number `χ_L(G) ≤ 3`?
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import MathlibExt.Combinatorics.SimpleGraph.ListColoring
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.Combinatorics.SimpleGraph.KernelListColoring
import MathlibExt.Combinatorics.SimpleGraph.Lattice.CycleRank
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.GraphTheory.PlanarBipartiteChoosabilityErdosProblem630Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #630, https://www.erdosproblems.com/630 (status PROVED
(LEAN)). UnsolvedMath record UM-30006958 (`EP-630`), dataset ulamai/UnsolvedMath v1.8.0.

Graphs are finite. Planarity is MathlibExt's `SimpleGraph.IsPlanar` (a crossing-free straight-line
drawing), equivalent to planarity for finite simple graphs by Fáry's theorem; `χ_L(G) ≤ q` is
MathlibExt's `SimpleGraph.IsListColorable q` (every assignment of lists of at least `q` colours
admits a proper colouring from the lists).
-/

/-- Erdős Problem 630 (Erdős, Rubin and Taylor): every finite planar bipartite graph has list
chromatic number at most `3`. Planarity is `SimpleGraph.IsPlanar` (a crossing-free straight-line
drawing, equivalent to planarity for finite graphs by Fáry's theorem). -/
def planarBipartiteThreeChoosable : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsPlanar → G.IsBipartite →
    G.IsListColorable 3

section PermOrbits

open Equiv Equiv.Perm MetaMathlibExt

variable {α β : Type*} [Fintype α] [Fintype β]

/-- For a permutation `φ` of a finite type and a point `x`, the permutation
`swap x (φ x) * φ` fixes `x`, and it has as many cycles as `φ` if `φ x = x` and one more
otherwise (fixed points count as cycles). -/
private lemma cycleQuotientCount_swap_apply_mul [DecidableEq α] (φ : Perm α) (x : α) :
    cycleQuotientCount (swap x (φ x) * φ) = cycleQuotientCount φ + if φ x = x then 0 else 1 := by
  split_ifs with h
  · rw [h, swap_self, ← Perm.one_def, one_mul, add_zero]
  · exact cycleQuotientCount_swap_mul_of_sameCycle (Ne.symm h) ⟨1, by simp⟩

/-- For finite types `α` and `β`, a decidable predicate `p` on `β`, an equivalence `f` from `α` to
the subtype of `p`, and a permutation `g` of `α`, extending `g` along `f` by the identity adds one
cycle for each point outside the subtype. -/
private lemma cycleQuotientCount_extendDomain {p : β → Prop} [DecidablePred p]
    (f : α ≃ Subtype p) (g : Perm α) :
    cycleQuotientCount (g.extendDomain f) + Fintype.card α =
      cycleQuotientCount g + Fintype.card β := by
  classical
  have hsum : g.cycleType.sum ≤ Fintype.card α := sum_cycleType g ▸ Finset.card_le_univ _
  have hle : Fintype.card α ≤ Fintype.card β := Fintype.card_congr f ▸ Fintype.card_subtype_le p
  rw [cycleQuotientCount_eq, cycleQuotientCount_eq, card_fixedPoints, card_fixedPoints,
    cycleType_extendDomain]
  omega

end PermOrbits

open MetaMathlibExt.FiveColor
open MetaMathlibExt (cycleQuotientCount)

section PlanarEuler

/-! Throughout this section `V` is a finite type, `G` is a simple graph on `V`, and `D` is a drawing
of `G` whose vertices have distinct horizontal coordinates. -/

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma slope_ne_of_left {G : SimpleGraph V} (D : Drawing G) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hba : D.x b < D.x a) (hca : D.x c < D.x a)
    (hbc : b ≠ c) : D.slope a b ≠ D.slope a c := by
  wlog hle : D.x b ≤ D.x c generalizing b c
  · exact (this hac hab hca hba hbc.symm (le_of_not_ge hle)).symm
  intro hs
  have hne : ({a, b} : Set V) ≠ {a, c} := by
    intro he
    have hb : b ∈ ({a, c} : Set V) := by rw [← he]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    exact hb.elim hab.ne.symm hbc
  have ht1 : Span D a b (D.x c) := by
    simp only [Span, min_eq_right hba.le, max_eq_left hba.le]
    exact ⟨hle, hca.le⟩
  have ht2 : Span D a c (D.x c) := by
    simp only [Span, min_eq_right hca.le, max_eq_left hca.le]
    exact ⟨le_rfl, hca.le⟩
  have heq : D.height a b (D.x c) = D.height a c (D.x c) := by
    simp only [Drawing.height, hs]
  obtain ⟨w, hw1, hw2, hwx⟩ := shared_of_equal D hab hac hne ht1 ht2 heq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 hw2
  rcases hw1 with hw1 | hw1
  · exact hca.ne (hw1 ▸ hwx.symm)
  · rcases hw2 with hw2 | hw2
    · exact hab.ne.symm (hw1.symm.trans hw2)
    · exact hbc (hw1.symm.trans hw2)

/-- Counterclockwise cyclic key of neighbor `w` around `v`: left neighbors (`false`) sorted by
increasing slope, followed by right neighbors (`true`) sorted by increasing slope. -/
private noncomputable def cyclicKey {G : SimpleGraph V} (D : Drawing G) (v w : V) :
    Bool ×ₗ ℝ :=
  toLex (decide (D.x v < D.x w), D.slope v w)

omit [Fintype V] [DecidableEq V] in
private lemma cyclicKey_inj {G : SimpleGraph V} (D : Drawing G) {v w₁ w₂ : V}
    (h1 : G.Adj v w₁) (h2 : G.Adj v w₂) (heq : cyclicKey D v w₁ = cyclicKey D v w₂) :
    w₁ = w₂ := by
  by_contra hne
  have hpair := congrArg ofLex heq
  have hbool : decide (D.x v < D.x w₁) = decide (D.x v < D.x w₂) := congrArg Prod.fst hpair
  have hslope : D.slope v w₁ = D.slope v w₂ := congrArg Prod.snd hpair
  by_cases hlt1 : D.x v < D.x w₁
  · have hlt2 : D.x v < D.x w₂ := by simpa [hlt1] using hbool.symm
    exact D.slope_ne h1 h2 hlt1 hlt2 hne hslope
  · have hgt1 : D.x w₁ < D.x v := lt_of_le_of_ne (le_of_not_gt hlt1) (D.xinj.ne h1.ne.symm)
    have hlt2 : ¬ D.x v < D.x w₂ := by simpa [hlt1] using hbool.symm
    have hgt2 : D.x w₂ < D.x v := lt_of_le_of_ne (le_of_not_gt hlt2) (D.xinj.ne h2.ne.symm)
    exact slope_ne_of_left D h1 h2 hgt1 hgt2 hne hslope

/-- `IsCwNext D v w z` says that `z` is the clockwise neighbor of `w` around `v`: either the
neighbors of `v` with key below that of `w` are exactly those with key at most that of `z`, or no
neighbor of `v` has key below that of `w` and `z` has the largest key among the neighbors. -/
private def IsCwNext {G : SimpleGraph V} (D : Drawing G) (v w z : V) : Prop :=
  (∀ u, G.Adj v u → (cyclicKey D v u < cyclicKey D v w ↔ cyclicKey D v u ≤ cyclicKey D v z)) ∨
    ((∀ u, G.Adj v u → ¬ cyclicKey D v u < cyclicKey D v w) ∧
      ∀ u, G.Adj v u → cyclicKey D v u ≤ cyclicKey D v z)

omit [Fintype V] [DecidableEq V] in
/-- In a drawing of a graph on a finite type, if `v` and `w` are adjacent, then some neighbor of `v`
is the clockwise neighbor of `w` around `v`. -/
private lemma exists_isCwNext [Finite V] {G : SimpleGraph V} (D : Drawing G) {v w : V}
    (hvw : G.Adj v w) : ∃ z, G.Adj v z ∧ IsCwNext D v w z := by
  classical
  have := Fintype.ofFinite V
  let below := (G.neighborFinset v).filter fun u => cyclicKey D v u < cyclicKey D v w
  have hmem : ∀ u, u ∈ below ↔ G.Adj v u ∧ cyclicKey D v u < cyclicKey D v w := by simp [below]
  rcases below.eq_empty_or_nonempty with hb | hb
  · obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (G.neighborFinset v) (cyclicKey D v)
      ⟨w, by simpa using hvw⟩
    refine ⟨z, by simpa using hz, .inr ⟨fun u hu hlt => ?_, fun u hu => hmax u (by simpa using hu)⟩⟩
    simpa [hb] using (hmem u).mpr ⟨hu, hlt⟩
  · obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image below (cyclicKey D v) hb
    exact ⟨z, ((hmem z).mp hz).1, .inl fun u hu =>
      ⟨fun hlt => hmax u ((hmem u).mpr ⟨hu, hlt⟩), fun hle => hle.trans_lt ((hmem z).mp hz).2⟩⟩

/-- Immediate clockwise neighbor of `w` around `v` in `G` (cyclic predecessor in `cyclicKey`);
it is `w` itself when `v` and `w` are not adjacent. -/
private noncomputable def cwNext {G : SimpleGraph V} (D : Drawing G) (v w : V) : V := by
  classical
  exact if h : G.Adj v w then Classical.choose (exists_isCwNext D h) else w

omit [DecidableEq V] in
private lemma cwNext_mem {G : SimpleGraph V} (D : Drawing G) {v w : V} (hvw : G.Adj v w) :
    G.Adj v (cwNext D v w) := by
  simpa only [cwNext, hvw, ↓reduceDIte] using (Classical.choose_spec (exists_isCwNext D hvw)).1

omit [DecidableEq V] in
private lemma cwNext_spec {G : SimpleGraph V} (D : Drawing G) {v w : V} (hvw : G.Adj v w) :
    IsCwNext D v w (cwNext D v w) := by
  simpa only [cwNext, hvw, ↓reduceDIte] using (Classical.choose_spec (exists_isCwNext D hvw)).2

omit [DecidableEq V] in
/-- If `w` and `z` are neighbors of `v` and `z` satisfies `IsCwNext D v w z`, then `z` is
`cwNext D v w`. -/
private lemma cwNext_eq {G : SimpleGraph V} (D : Drawing G) {v w z : V} (hvw : G.Adj v w)
    (hvz : G.Adj v z) (hz : IsCwNext D v w z) : cwNext D v w = z := by
  have hc := cwNext_mem D hvw
  refine cyclicKey_inj D hc hvz ?_
  rcases cwNext_spec D hvw with h1 | ⟨hmin1, hmax1⟩ <;> rcases hz with h2 | ⟨hmin2, hmax2⟩
  · exact le_antisymm ((h2 _ hc).mp ((h1 _ hc).mpr le_rfl)) ((h1 z hvz).mp ((h2 z hvz).mpr le_rfl))
  · exact absurd ((h1 _ hc).mpr le_rfl) (hmin2 _ hc)
  · exact absurd ((h2 z hvz).mpr le_rfl) (hmin1 z hvz)
  · exact le_antisymm (hmax2 _ hc) (hmax1 z hvz)

omit [DecidableEq V] in
private lemma cwNext_eq_self_iff {G : SimpleGraph V} (D : Drawing G)
    {v w : V} (hvw : G.Adj v w) :
    cwNext D v w = w ↔ ∀ u, G.Adj v u → u = w := by
  constructor
  · intro heq u hvu
    rcases cwNext_spec D hvw with h1 | ⟨hmin, hmax⟩
    · have := (h1 w hvw).mpr (by rw [heq])
      exact absurd this (lt_irrefl _)
    · have hle : cyclicKey D v u ≤ cyclicKey D v w := heq ▸ hmax u hvu
      have hge : cyclicKey D v w ≤ cyclicKey D v u := le_of_not_gt (hmin u hvu)
      exact cyclicKey_inj D hvu hvw (le_antisymm hle hge)
  · intro hall
    exact hall _ (cwNext_mem D hvw)

omit [DecidableEq V] in
private lemma cwNext_inj {G : SimpleGraph V} (D : Drawing G)
    {v w₁ w₂ : V} (h1 : G.Adj v w₁) (h2 : G.Adj v w₂)
    (heq : cwNext D v w₁ = cwNext D v w₂) : w₁ = w₂ := by
  by_contra hne
  have hkey_ne : cyclicKey D v w₁ ≠ cyclicKey D v w₂ := fun h => hne (cyclicKey_inj D h1 h2 h)
  wlog hlt : cyclicKey D v w₁ < cyclicKey D v w₂ generalizing w₁ w₂
  · exact this h2 h1 heq.symm (Ne.symm hne) hkey_ne.symm
      (lt_of_le_of_ne (le_of_not_gt hlt) hkey_ne.symm)
  rcases cwNext_spec D h2 with hspec2 | ⟨hmin2, _⟩
  · have hle2 : cyclicKey D v w₁ ≤ cyclicKey D v (cwNext D v w₂) := (hspec2 w₁ h1).mp hlt
    rw [← heq] at hle2
    rcases cwNext_spec D h1 with hspec1 | ⟨_, hmax1⟩
    · have := (hspec1 w₁ h1).mpr hle2
      exact lt_irrefl _ this
    · have h2le : cyclicKey D v w₂ ≤ cyclicKey D v (cwNext D v w₁) := hmax1 w₂ h2
      rw [heq] at h2le
      exact lt_irrefl _ ((hspec2 w₂ h2).mpr h2le)
  · exact hmin2 w₁ h1 hlt

/-- Face permutation `φ D : Equiv.Perm G.Dart` sending `(u, v)` to `(v, cwNext D v u)`. -/
private noncomputable def facePerm {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G) :
    Equiv.Perm G.Dart :=
  Equiv.ofBijective (fun d : G.Dart => ⟨(d.snd, cwNext D d.snd d.fst), cwNext_mem D d.adj.symm⟩)
    ((Finite.injective_iff_bijective).mp fun d₁ d₂ h => by
      have hsnd : d₁.snd = d₂.snd := congrArg (fun d : G.Dart => d.fst) h
      have hcw : cwNext D d₁.snd d₁.fst = cwNext D d₂.snd d₂.fst :=
        congrArg (fun d : G.Dart => d.snd) h
      rw [← hsnd] at hcw
      have hfst : d₁.fst = d₂.fst := cwNext_inj D d₁.adj.symm (hsnd ▸ d₂.adj.symm) hcw
      exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst hsnd))

/-- Mod-2 vertical ray crossing count for the unordered pair `f` strictly above `(t, y)`. -/
private noncomputable def raySym2 {G : SimpleGraph V} (D : Drawing G) (f : Sym2 V) (t y : ℝ) :
    ZMod 2 :=
  Sym2.lift ⟨fun p q => (rayEdge D p q t y : ZMod 2), fun p q => by
    rcases eq_or_ne p q with rfl | h
    · rfl
    · change (rayEdge D p q t y : ZMod 2) = rayEdge D q p t y
      rw [rayEdge_rev D h, Int.cast_neg, CharTwo.neg_eq]⟩ f

private noncomputable def cycleRay2 {G : SimpleGraph V} (D : Drawing G)
    (CE : Finset (Sym2 V)) (t y : ℝ) : ZMod 2 :=
  ∑ f ∈ CE, raySym2 D f t y

private noncomputable def leftSide {G : SimpleGraph V} (D : Drawing G)
    (CE : Finset (Sym2 V)) (d : G.Dart) : ZMod 2 :=
  let t := (D.x d.fst + D.x d.snd) / 2
  cycleRay2 D CE t (D.height d.fst d.snd t) +
    if D.x d.snd < D.x d.fst ∧ s(d.fst, d.snd) ∈ CE then 1 else 0

omit [Fintype V] in
/-- For a dart `d` and a finite set `CE` of unordered pairs of vertices, reversing `d` adds `1` to
`leftSide D CE` if the edge of `d` lies in `CE` and `0` otherwise. -/
private lemma leftSide_symm {G : SimpleGraph V} (D : Drawing G) (CE : Finset (Sym2 V))
    (d : G.Dart) : leftSide D CE d.symm =
      leftSide D CE d + if s(d.fst, d.snd) ∈ CE then 1 else 0 := by
  change cycleRay2 D CE ((D.x d.snd + D.x d.fst) / 2)
      (D.height d.snd d.fst ((D.x d.snd + D.x d.fst) / 2)) +
    (if D.x d.fst < D.x d.snd ∧ s(d.snd, d.fst) ∈ CE then 1 else 0) = _
  rw [leftSide, add_comm (D.x d.snd), D.height_symm d.adj.ne.symm, Sym2.eq_swap (a := d.snd)]
  rcases lt_or_gt_of_ne (D.xinj.ne d.adj.ne) with h | h
  · simp only [h, h.not_gt, true_and, false_and, ↓reduceIte, add_zero]
  · simp only [h, h.not_gt, true_and, false_and, ↓reduceIte, add_assoc, CharTwo.add_self_eq_zero]

omit [Fintype V] in
/-- Let `CE` be a finite set of edges of a graph `G` on a finite type in which every vertex has even
degree. Then the endpoint terms `cut D a b s t` sum to zero modulo two over the endpoints of the
edges in `CE`. -/
private lemma cut_sum_even_eq_zero [Finite V] {G : SimpleGraph V} (D : Drawing G)
    (CE : Finset (Sym2 V)) (hCE_sub : ∀ f ∈ CE, f ∈ G.edgeSet)
    (hCE_even : ∀ z : V, Even (CE.filter (z ∈ ·)).card) (a b : V) (s t : ℝ) :
    ∑ f ∈ CE, Sym2.lift ⟨fun p q => (cut D a b s t p : ZMod 2) + (cut D a b s t q : ZMod 2),
      fun _ _ => add_comm _ _⟩ f = 0 := by
  have := Fintype.ofFinite V
  have hdouble : ∀ f ∈ CE,
      Sym2.lift ⟨fun p q => (cut D a b s t p : ZMod 2) + (cut D a b s t q : ZMod 2),
        fun _ _ => add_comm _ _⟩ f =
      ∑ z : V, if z ∈ f then (cut D a b s t z : ZMod 2) else 0 := by
    intro f hf
    rcases f with ⟨p, q⟩
    have hpq : p ≠ q := G.ne_of_adj (hCE_sub _ hf)
    simp only [Sym2.lift_mk, Sym2.mem_iff]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun z : V => z = p ∨ z = q) = {p, q} := by
      ext z; simp
    rw [hfilt, Finset.sum_pair hpq]
  rw [Finset.sum_congr rfl hdouble, Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    (ZMod.natCast_eq_zero_iff_even).mpr (hCE_even z), zero_mul]

omit [Fintype V] in
/-- Let `CE` be a finite set of edges of a graph `G` on a finite type in which every vertex has even
degree, let `ab` be an edge of `G`, and let `s ≤ t` both lie strictly between `D.x a` and `D.x b`.
Then `cycleRay2 D CE` takes the same value at the points of `ab` with abscissas `s` and `t`. -/
private lemma cycleRay2_const_open_edge [Finite V] {G : SimpleGraph V} (D : Drawing G)
    (CE : Finset (Sym2 V)) (hCE_sub : ∀ f ∈ CE, f ∈ G.edgeSet)
    (hCE_even : ∀ z : V, Even (CE.filter (z ∈ ·)).card)
    {a b : V} (hab : G.Adj a b) {s t : ℝ} (hst : s ≤ t)
    (hs : min (D.x a) (D.x b) < s) (ht : t < max (D.x a) (D.x b)) :
    cycleRay2 D CE t (D.height a b t) = cycleRay2 D CE s (D.height a b s) := by
  classical
  have hout : ∀ w ∈ ({a, b} : Set V), ¬(s ≤ D.x w ∧ D.x w ≤ t) := by
    rintro w (rfl | rfl) ⟨h1, h2⟩ <;>
      rcases min_lt_iff.mp (hs.trans_le h1) with h3 | h3 <;>
      rcases lt_max_iff.mp (h2.trans_lt ht) with h4 | h4 <;> linarith
  have hdiff : cycleRay2 D CE t (D.height a b t) - cycleRay2 D CE s (D.height a b s) =
      ∑ f ∈ CE, Sym2.lift ⟨fun p q => (cut D a b s t p : ZMod 2) + (cut D a b s t q : ZMod 2),
        fun _ _ => add_comm _ _⟩ f := by
    unfold cycleRay2
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f hf => ?_
    rcases f with ⟨p, q⟩
    have hpqG : G.Adj p q := hCE_sub _ hf
    have hpq : p ≠ q := hpqG.ne
    by_cases hsame : s(p, q) = s(a, b)
    · have hcut0 : ∀ w ∈ ({a, b} : Set V), cut D a b s t w = 0 := fun w hw =>
        ite_eq_right fun h => hout w hw ⟨h.1.le, h.2.1⟩
      change raySym2 D s(p, q) _ _ - raySym2 D s(p, q) _ _ = Sym2.lift _ s(p, q)
      simp [hsame, raySym2, rayEdge, tick, hcut0]
    · have hset : ({p, q} : Set V) ≠ {a, b} := fun h =>
        hsame (Sym2.eq_iff.mpr (Set.pair_eq_pair_iff.mp h))
      have hsep : ∀ z, s ≤ z → z ≤ t → Span D p q z → D.height a b z ≠ D.height p q z := by
        intro z hsz hzt hz heq
        have hzab : Span D a b z := ⟨(hs.le).trans hsz, hzt.trans ht.le⟩
        obtain ⟨w, -, hw2, rfl⟩ := shared_of_equal D hpqG hab hset hz hzab heq.symm
        exact hout w hw2 ⟨hsz, hzt⟩
      have hed := congrArg (fun x : ℤ => (x : ZMod 2)) (edge_diff D hpq hst hsep)
      push_cast at hed
      simp only [raySym2, Sym2.lift_mk]
      rw [hed, sub_eq_add_neg, CharTwo.neg_eq]
  rw [cut_sum_even_eq_zero D CE hCE_sub hCE_even a b s t] at hdiff
  exact sub_eq_zero.mp hdiff

/-- The members of a finite set `CE` of unordered pairs of vertices that contain `b` are the pairs
`s(b, c)` in `CE`. -/
private lemma filter_mem_eq_image (CE : Finset (Sym2 V)) (b : V) :
    CE.filter (b ∈ ·) = (Finset.univ.filter fun c => s(b, c) ∈ CE).image fun c => s(b, c) := by
  ext f
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hf, hb⟩
    obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.mp hb
    exact ⟨c, hf, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨hc, Sym2.mem_mk_left b c⟩

/-- If the number of members of `CE` that contain `b` is even, then so is the number of `c` with
`s(b, c)` in `CE`; this is stated as a sum of ones modulo two. -/
private lemma sum_one_incident (CE : Finset (Sym2 V)) {b : V}
    (h : Even (CE.filter (b ∈ ·)).card) :
    ∑ _c ∈ Finset.univ.filter (fun c => s(b, c) ∈ CE), (1 : ZMod 2) = 0 := by
  rw [filter_mem_eq_image, Finset.card_image_of_injective _ fun _ _ h => Sym2.congr_right.mp h] at h
  simpa using ZMod.natCast_eq_zero_iff_even.mpr h

/-- Let `CE` be a finite set of edges of `G` in which every vertex has even degree, let `bu` be an
edge of `G`, and let `t` lie strictly between `D.x b` and `D.x u` and closer to `D.x b` than the
abscissa of any vertex other than `b`. Then `cycleRay2 D CE` at the midpoint of `bu` is the ray
count at `b` of the members of `CE` that avoid `b`, plus the ray count at abscissa `t` on `bu` of
the members `s(b, c)` of `CE`. -/
private lemma leftSide_eq_near {G : SimpleGraph V} (D : Drawing G)
    (CE : Finset (Sym2 V)) (hCE_sub : ∀ f ∈ CE, f ∈ G.edgeSet)
    (hCE_even : ∀ z : V, Even (CE.filter (z ∈ ·)).card) {b u : V} (hbu : G.Adj b u)
    {t : ℝ} (ht_lo : min (D.x b) (D.x u) < t) (ht_hi : t < max (D.x b) (D.x u))
    (hnear : ∀ z : V, z ≠ b → |t - D.x b| < |D.x z - D.x b|) :
    cycleRay2 D CE ((D.x b + D.x u) / 2) (D.height b u ((D.x b + D.x u) / 2)) =
      (∑ f ∈ CE.filter (fun f => b ∉ f), raySym2 D f (D.x b) (D.y b)) +
      ∑ c ∈ Finset.univ.filter (fun c => s(b, c) ∈ CE),
        (rayEdge D b c t (D.height b u t) : ZMod 2) := by
  have hne := lt_or_gt_of_ne (D.xinj.ne hbu.ne)
  have hmid_lo : min (D.x b) (D.x u) < (D.x b + D.x u) / 2 :=
    min_lt_iff.mpr (hne.imp (fun h => by linarith) fun h => by linarith)
  have hmid_hi : (D.x b + D.x u) / 2 < max (D.x b) (D.x u) :=
    lt_max_iff.mpr (hne.symm.imp (fun h => by linarith) fun h => by linarith)
  have hmove : cycleRay2 D CE ((D.x b + D.x u) / 2) (D.height b u ((D.x b + D.x u) / 2)) =
      cycleRay2 D CE t (D.height b u t) := by
    rcases le_total t ((D.x b + D.x u) / 2) with h | h
    · exact cycleRay2_const_open_edge D CE hCE_sub hCE_even hbu h ht_lo hmid_hi
    · exact (cycleRay2_const_open_edge D CE hCE_sub hCE_even hbu h hmid_lo ht_hi).symm
  rw [hmove]
  unfold cycleRay2
  rw [← Finset.sum_filter_add_sum_filter_not CE (fun f => b ∉ f)]
  congr 1
  · refine Finset.sum_congr rfl fun f hf => ?_
    have hbf := (Finset.mem_filter.mp hf).2
    rcases f with ⟨p, q⟩
    have hpqG : G.Adj p q := hCE_sub _ (Finset.mem_filter.mp hf).1
    have hpb : p ≠ b := fun h => hbf (h ▸ Sym2.mem_mk_left p q)
    have hqb : q ≠ b := fun h => hbf (h ▸ Sym2.mem_mk_right p q)
    have hne_set : ({p, q} : Set V) ≠ {b, u} := fun h => by
      have hb : b ∈ ({p, q} : Set V) := by rw [h]; simp
      exact hb.elim hpb.symm hqb.symm
    have hout : ∀ w, w ≠ b → ¬(min (D.x b) t ≤ D.x w ∧ D.x w ≤ max (D.x b) t) := fun w hw h =>
      (hnear w hw).not_ge (Set.abs_sub_left_of_mem_uIcc h)
    have hsep : ∀ z, min (D.x b) t ≤ z → z ≤ max (D.x b) t → Span D p q z →
        D.height b u z ≠ D.height p q z := by
      intro z hlo hhi hz heq
      have hzbu : Span D b u z :=
        ⟨(le_min (min_le_left _ _) ht_lo.le).trans hlo,
          hhi.trans (max_le (le_max_left _ _) ht_hi.le)⟩
      obtain ⟨w, hw1, -, rfl⟩ := shared_of_equal D hpqG hbu hne_set hz hzbu heq.symm
      exact hout w (hw1.elim (fun h => h ▸ hpb) fun h => h ▸ hqb) ⟨hlo, hhi⟩
    have hcut_zero : ∀ w, w ≠ b → cut D b u (min (D.x b) t) (max (D.x b) t) w = 0 :=
      fun w hw => ite_eq_right fun h => hout w hw ⟨h.1.le, h.2.1⟩
    have hed := edge_diff D hpqG.ne min_le_max hsep
    rw [hcut_zero p hpb, hcut_zero q hqb, sub_self, sub_eq_zero] at hed
    refine congrArg (Int.cast : ℤ → ZMod 2) ?_
    rcases le_total (D.x b) t with h | h
    · simpa [max_eq_right h, min_eq_left h, D.height_left] using hed
    · simpa [max_eq_left h, min_eq_right h, D.height_left] using hed.symm
  · simp only [not_not]
    rw [filter_mem_eq_image, Finset.sum_image fun _ _ _ _ h => Sym2.congr_right.mp h]
    rfl

omit [Fintype V] [DecidableEq V] in
/-- Let `D.x b < D.x u` and `D.x b < t`, with `t` below the abscissa of every vertex to the right
of `b`. Then, modulo two, the pair `b, c` counts at abscissa `t` on `bu` exactly when the key of `u`
around `b` is below that of `c`. -/
private lemma rayEdge_incident_right {G : SimpleGraph V} (D : Drawing G)
    {b u c : V} (hxu : D.x b < D.x u)
    {t : ℝ} (hbt : D.x b < t) (hnear : ∀ z : V, D.x b < D.x z → t < D.x z) :
    (rayEdge D b c t (D.height b u t) : ZMod 2) =
      if cyclicKey D b u < cyclicKey D b c then 1 else 0 := by
  unfold rayEdge tick cyclicKey
  by_cases hxc : D.x b < D.x c
  · have hht : D.height b u t < D.height b c t ↔ D.slope b u < D.slope b c :=
      D.height_lt_iff_slope hbt
    simp [hbt.le, (hnear c hxc).not_ge, hht, hxu, hxc, Prod.Lex.lt_iff]
  · have hcb : D.x c ≤ t := (le_of_not_gt hxc).trans hbt.le
    simp [hbt.le, hcb, hxu, hxc, Prod.Lex.lt_iff]

omit [Fintype V] [DecidableEq V] in
/-- Let `c` be adjacent to `b`, `D.x u < D.x b` and `t < D.x b`, with `t` above the abscissa of
every vertex to the left of `b`. Then, modulo two, the pair `b, c` counts at abscissa `t` on `bu`
exactly when the key of `c` around `b` is below that of `u`. -/
private lemma rayEdge_incident_left {G : SimpleGraph V} (D : Drawing G)
    {b u c : V} (hbc : G.Adj b c) (hxu : D.x u < D.x b)
    {t : ℝ} (htb : t < D.x b) (hnear : ∀ z : V, D.x z < D.x b → D.x z < t) :
    (rayEdge D b c t (D.height b u t) : ZMod 2) =
      if cyclicKey D b c < cyclicKey D b u then 1 else 0 := by
  unfold rayEdge tick cyclicKey
  by_cases hxc : D.x c < D.x b
  · have hht : D.height b u t < D.height b c t ↔ D.slope b c < D.slope b u := by
      simp only [Drawing.height]
      have hneg : t - D.x b < 0 := sub_neg.mpr htb
      constructor <;> intro h <;> nlinarith
    simp [htb.not_ge, (hnear c hxc).le, hht, hxu.not_gt, hxc.not_gt, Prod.Lex.lt_iff,
      CharTwo.neg_eq]
  · have hbc' : D.x b < D.x c := lt_of_le_of_ne (le_of_not_gt hxc) (D.xinj.ne hbc.ne)
    simp [htb.not_ge, (htb.trans hbc').not_ge, hxu.not_gt, hbc', Prod.Lex.lt_iff]

omit [Fintype V] in
/-- Let `u` be a neighbor of `b` and `I` a finite set of neighbors of `b`. Modulo two, the number
of `c ∈ I` with key at most that of `u` exceeds the number with smaller key by one if `u ∈ I` and
by zero otherwise. -/
private lemma sum_cyclicKey_le {G : SimpleGraph V} (D : Drawing G) {b u : V} (hbu : G.Adj b u)
    {I : Finset V} (hI : ∀ c ∈ I, G.Adj b c) :
    (∑ c ∈ I, if cyclicKey D b c ≤ cyclicKey D b u then (1 : ZMod 2) else 0) =
      (∑ c ∈ I, if cyclicKey D b c < cyclicKey D b u then 1 else 0) + if u ∈ I then 1 else 0 := by
  rw [← Finset.sum_ite_eq' I u fun _ => (1 : ZMod 2), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rcases eq_or_ne c u with rfl | hcu
  · simp
  · have hne : cyclicKey D b c ≠ cyclicKey D b u := fun h => hcu (cyclicKey_inj D (hI c hc) hbu h)
    simp [hcu, hne.le_iff_lt]

/-- Let `CE` be a finite set of edges of `G` in which every vertex has even degree, and let `d` be
a dart from `b` to `u`. Then `leftSide D CE d` is the ray count at `b` of the edges in `CE` that
avoid `b`, plus the number modulo two of edges of `CE` at `b` whose other end has key at most
that of `u`. -/
private lemma leftSide_eq_sum {G : SimpleGraph V} (D : Drawing G)
    (CE : Finset (Sym2 V)) (hCE_sub : ∀ f ∈ CE, f ∈ G.edgeSet)
    (hCE_even : ∀ z : V, Even (CE.filter (z ∈ ·)).card) (d : G.Dart) :
    leftSide D CE d =
      (∑ f ∈ CE.filter (fun f => d.fst ∉ f), raySym2 D f (D.x d.fst) (D.y d.fst)) +
      ∑ c ∈ Finset.univ.filter (fun c => s(d.fst, c) ∈ CE),
        if cyclicKey D d.fst c ≤ cyclicKey D d.fst d.snd then (1 : ZMod 2) else 0 := by
  set b := d.fst
  set u := d.snd
  have hbu : G.Adj b u := d.adj
  have hI : ∀ c ∈ Finset.univ.filter (fun c => s(b, c) ∈ CE), G.Adj b c := fun c hc =>
    hCE_sub _ (Finset.mem_filter.mp hc).2
  obtain ⟨z₀, hz₀, hmin⟩ := Finset.exists_min_image (Finset.univ.erase b)
    (fun z => |D.x z - D.x b|) ⟨u, by simp [hbu.ne.symm]⟩
  set ε := |D.x z₀ - D.x b| / 2 with hε
  have hpos : 0 < ε :=
    half_pos (abs_pos.mpr (sub_ne_zero.mpr (D.xinj.ne (Finset.ne_of_mem_erase hz₀))))
  have hlt : ∀ z, z ≠ b → ε < |D.x z - D.x b| := fun z hz => by
    linarith [hmin z (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩)]
  change cycleRay2 D CE ((D.x b + D.x u) / 2) (D.height b u ((D.x b + D.x u) / 2)) +
    (if D.x u < D.x b ∧ s(b, u) ∈ CE then 1 else 0) = _
  rcases lt_or_gt_of_ne (D.xinj.ne hbu.ne) with hxu | hxu
  · -- `u` lies to the right of `b`: no correction term, and the parity of the degree of `b`.
    have hz : ∀ z, D.x b < D.x z → D.x b + ε < D.x z := fun z h => by
      have := hlt z (fun he => h.ne (he ▸ rfl)); rw [abs_of_pos (sub_pos.mpr h)] at this; linarith
    rw [leftSide_eq_near D CE hCE_sub hCE_even hbu (t := D.x b + ε)
      (by rw [min_eq_left hxu.le]; linarith) (by rw [max_eq_right hxu.le]; exact hz u hxu)
      (by simpa [abs_of_pos hpos] using hlt), Finset.sum_congr rfl fun c _ =>
      rayEdge_incident_right D hxu (by linarith) hz]
    have hflip : ∀ c, (if cyclicKey D b u < cyclicKey D b c then (1 : ZMod 2) else 0) =
        1 + if cyclicKey D b c ≤ cyclicKey D b u then 1 else 0 := fun c => by
      by_cases h : cyclicKey D b c ≤ cyclicKey D b u
      · simp only [h, h.not_gt, ↓reduceIte]; decide
      · simp [h, lt_of_not_ge h]
    simp only [hflip, Finset.sum_add_distrib, sum_one_incident CE (hCE_even b), zero_add,
      hxu.not_gt, false_and, ↓reduceIte, add_zero]
  · -- `u` lies to the left of `b`: the correction term accounts for the edge `s(b, u)`.
    have hz : ∀ z, D.x z < D.x b → D.x z < D.x b - ε := fun z h => by
      have := hlt z (fun he => h.ne (he ▸ rfl)); rw [abs_of_neg (sub_neg.mpr h)] at this; linarith
    rw [leftSide_eq_near D CE hCE_sub hCE_even hbu (t := D.x b - ε)
      (by rw [min_eq_right hxu.le]; exact hz u hxu) (by rw [max_eq_left hxu.le]; linarith)
      (by simpa [abs_of_pos hpos] using hlt), Finset.sum_congr rfl fun c hc =>
      rayEdge_incident_left D (hI c hc) hxu (by linarith) hz, sum_cyclicKey_le D hbu hI, add_assoc]
    simp [hxu]

/-- `leftSide D CE` is invariant under the face permutation `facePerm D` for any even-degree
edge set `CE`! -/
private lemma leftSide_facePerm {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G)
    (CE : Finset (Sym2 V)) (hCE_sub : ∀ f ∈ CE, f ∈ G.edgeSet)
    (hCE_even : ∀ z : V, Even (CE.filter (z ∈ ·)).card) (d : G.Dart) :
    leftSide D CE (facePerm D d) = leftSide D CE d := by
  have hba : G.Adj d.snd d.fst := d.adj.symm
  have hI : ∀ c ∈ Finset.univ.filter (fun c => s(d.snd, c) ∈ CE), G.Adj d.snd c := fun c hc =>
    hCE_sub _ (Finset.mem_filter.mp hc).2
  have hsymm := leftSide_symm D CE d.symm
  rw [SimpleGraph.Dart.symm_symm] at hsymm
  rw [hsymm, leftSide_eq_sum D CE hCE_sub hCE_even, leftSide_eq_sum D CE hCE_sub hCE_even d.symm]
  change _ + ∑ c ∈ Finset.univ.filter (fun c => s(d.snd, c) ∈ CE),
      (if cyclicKey D d.snd c ≤ cyclicKey D d.snd (cwNext D d.snd d.fst) then (1 : ZMod 2) else 0) =
    _ + ∑ c ∈ Finset.univ.filter (fun c => s(d.snd, c) ∈ CE),
      (if cyclicKey D d.snd c ≤ cyclicKey D d.snd d.fst then (1 : ZMod 2) else 0) +
      if s(d.snd, d.fst) ∈ CE then 1 else 0
  rw [sum_cyclicKey_le D hba hI]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_assoc, CharTwo.add_self_eq_zero,
    add_zero]
  refine congrArg _ ?_
  rcases cwNext_spec D hba with hspec | ⟨hmin, hmax⟩
  · exact Finset.sum_congr rfl fun c hc => by simp only [hspec c (hI c hc)]
  · rw [Finset.sum_congr rfl fun c hc => ite_eq_left (hmax c (hI c hc)),
      Finset.sum_congr rfl fun c hc => ite_eq_right (hmin c (hI c hc)), Finset.sum_const_zero,
      sum_one_incident CE (hCE_even _)]

omit [DecidableEq V] in
/-- Jordan separation for a single non-bridge edge `d = (u, v)` in a straight-line planar drawing:
`d` and `d.symm` lie in DIFFERENT orbits of `facePerm D`. -/
private lemma diffOrbit_of_not_isBridge {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G)
    (d : G.Dart) (hreach : (G.deleteEdges {s(d.fst, d.snd)}).Reachable d.snd d.fst) :
    ¬ (facePerm D).SameCycle d d.symm := by
  classical
  obtain ⟨p0⟩ := hreach
  let p := p0.toPath
  -- Close the path by `d` to a closed trail; every vertex has even degree in its edge set.
  let c : G.Walk d.fst d.fst := .cons d.adj (p.1.mapLe (SimpleGraph.deleteEdges_le _))
  have hc : c.IsTrail := by
    refine (SimpleGraph.Walk.isTrail_cons _ _).mpr ⟨?_, fun hmem => ?_⟩
    · exact p.2.isTrail.mapLe _
    · rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hmem
      simpa using p.1.edges_subset_edgeSet hmem
  let CE : Finset (Sym2 V) := c.edges.toFinset
  have hCE_sub : ∀ f ∈ CE, f ∈ G.edgeSet := fun f hf =>
    c.edges_subset_edgeSet (List.mem_toFinset.mp hf)
  have hCE_even : ∀ z : V, Even (CE.filter (z ∈ ·)).card := fun z => by
    rw [show CE.filter (z ∈ ·) = (c.edges.filter (z ∈ ·)).toFinset by ext; simp [CE],
      List.toFinset_card_of_nodup (hc.edges_nodup.filter _),
      ← List.countP_eq_length_filter]
    exact (hc.even_countP_edges_iff z).mpr fun h => absurd rfl h
  -- Now leftSide is invariant along orbits of facePerm D, yet differs on d and d.symm!
  intro hrel
  obtain ⟨n, hn⟩ := hrel.exists_nat_pow_eq
  have hinv : ∀ m : ℕ, leftSide D CE ((facePerm D ^ m) d) = leftSide D CE d := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, leftSide_facePerm D CE hCE_sub hCE_even, ih]
  have heq := hinv n
  rw [hn, leftSide_symm, ite_eq_left (by simp [CE, c])] at heq
  simp at heq

omit [DecidableEq V] in
/-- A bridge edge `d` ALWAYS has `d` and `d.symm` in the SAME orbit of `facePerm D`. -/
private lemma sameOrbit_of_isBridge {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G)
    (d : G.Dart) (hbr : ¬ (G.deleteEdges {s(d.fst, d.snd)}).Reachable d.snd d.fst) :
    (facePerm D).SameCycle d d.symm := by
  classical
  by_contra hnot
  let G' := G.deleteEdges {s(d.fst, d.snd)}
  have hcol : ∀ n : ℕ, G'.Reachable d.snd ((facePerm D ^ n) d).snd := by
    intro n
    induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      set e := (facePerm D ^ n) d
      by_cases h1 : facePerm D e = d
      · rw [h1]
      · have h2 : facePerm D e ≠ d.symm := fun h => hnot ⟨((n + 1 : ℕ) : ℤ), by
          rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply]; exact h⟩
        have hadj' : G'.Adj e.snd (facePerm D e).snd := SimpleGraph.deleteEdges_adj.mpr
          ⟨(facePerm D e).adj, fun h =>
            ((SimpleGraph.dart_edge_eq_iff (facePerm D e) d).mp h).elim h1 h2⟩
        exact ih.trans hadj'.reachable
  obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq
    (show (facePerm D).SameCycle d ((facePerm D)⁻¹ d) from ⟨-1, by simp⟩)
  have hfst : ((facePerm D)⁻¹ d).snd = d.fst :=
    congrArg (fun x : G.Dart => x.fst) (Equiv.apply_symm_apply (facePerm D) d)
  have hprev := hcol n
  rw [hn, hfst] at hprev
  exact hbr hprev

/-- Deleting one edge `{u, v}` from `G` gives a drawing `D'` of `G' = G.deleteEdges {s(u, v)}`. -/
private def drawingDeleteEdge {G : SimpleGraph V} (D : Drawing G) (u v : V) :
    Drawing (G.deleteEdges {s(u, v)}) where
  point := D.point
  xinj := D.xinj
  meet := fun _ _ _ _ hab hcd hne => D.meet hab.1 hcd.1 hne

omit [DecidableEq V] in
/-- For adjacent `a` and `b` and `e = s(a, b)`, the vertex `a` is isolated after deleting `e` from
`G` exactly when `b` is its own clockwise neighbor around `a`. -/
private lemma degree_deleteEdge_eq_zero_iff {G : SimpleGraph V} (D : Drawing G) {a b : V}
    (hab : G.Adj a b) {e : Sym2 V} (he : e = s(a, b))
    [Fintype ((G.deleteEdges {e}).neighborSet a)] :
    (G.deleteEdges {e}).degree a = 0 ↔ cwNext D a b = b := by
  subst he
  rw [cwNext_eq_self_iff D hab, SimpleGraph.degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun u => ?_
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, not_and, not_not,
    Set.mem_singleton_iff, Sym2.congr_right]

/-- Let `a` be adjacent to `b` after deleting the edge `uv`, and let `c` be the clockwise neighbor
of `a` around `b` in `G`. After the deletion the clockwise neighbor of `a` around `b` is that of `c`
in `G` if `bc` is the deleted edge, and `c` otherwise. -/
private lemma cwNext_deleteEdge {G : SimpleGraph V} (D : Drawing G) {u v b a : V}
    (hba : (G.deleteEdges {s(u, v)}).Adj b a) :
    cwNext (drawingDeleteEdge D u v) b a =
      if s(b, cwNext D b a) = s(u, v) then cwNext D b (cwNext D b a) else cwNext D b a := by
  have hbaG : G.Adj b a := hba.1
  have hc := cwNext_mem D hbaG
  have hspec := cwNext_spec D hbaG
  set c := cwNext D b a
  split_ifs with hhit
  · -- `c` is the one neighbor of `b` that the deletion removes.
    have hiff : ∀ {x}, (G.deleteEdges {s(u, v)}).Adj b x ↔ G.Adj b x ∧ x ≠ c := fun {x} => by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, ← hhit, Sym2.congr_right]
    have hac : a ≠ c := (hiff.mp hba).2
    have hw := cwNext_mem D hc
    have hwc : cwNext D b c ≠ c := fun h => hac ((cwNext_eq_self_iff D hc).mp h a hbaG)
    have hlt : ∀ x, (G.deleteEdges {s(u, v)}).Adj b x →
        (cyclicKey D b x < cyclicKey D b c ↔ cyclicKey D b x ≤ cyclicKey D b c) := fun x hx =>
      ((show cyclicKey D b x ≠ cyclicKey D b c from fun h =>
        (hiff.mp hx).2 (cyclicKey_inj D hx.1 hc h)).le_iff_lt).symm
    refine cwNext_eq _ hba (hiff.mpr ⟨hw, hwc⟩) ?_
    rcases hspec with h1 | ⟨hmin1, hmax1⟩ <;> rcases cwNext_spec D hc with h2 | ⟨hmin2, hmax2⟩
    · exact .inl fun x hx => (h1 x hx.1).trans ((hlt x hx).symm.trans (h2 x hx.1))
    · exact .inr ⟨fun x hx h => hmin2 x hx.1 ((hlt x hx).mpr ((h1 x hx.1).mp h)),
        fun x hx => hmax2 x hx.1⟩
    · exact .inr ⟨fun x hx => hmin1 x hx.1,
        fun x hx => (h2 x hx.1).mp ((hlt x hx).mpr (hmax1 x hx.1))⟩
    · exact absurd ((hlt a hba).mpr (hmax1 a hbaG)) (hmin2 a hbaG)
  · exact cwNext_eq _ hba (SimpleGraph.deleteEdges_adj.mpr ⟨hc, hhit⟩)
      (hspec.imp (fun h x hx => h x hx.1) fun h => ⟨fun x hx => h.1 x hx.1, fun x hx => h.2 x hx.1⟩)

/-- Deleting an edge `uv` of a graph `G` on a finite type lowers the number of edges by one. -/
private lemma card_edgeFinset_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    G.edgeFinset.card = (G.deleteEdges {s(u, v)}).edgeFinset.card + 1 := by
  have h := StatMech.Lattice.card_edgeSet_deleteEdges_add_one G u v huv
  simpa only [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] using h.symm

/-- Relating `cycleQuotientCount (facePerm D') + I(G')` to
`cycleQuotientCount (facePerm D * swap d d.symm) + I(G)` when deleting edge `d = (u, v)`, where `I`
is the number of isolated vertices. -/
private lemma cycleQuotientCount_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : Drawing G) (d : G.Dart) :
    let G' := G.deleteEdges {s(d.fst, d.snd)}
    let D' := drawingDeleteEdge D d.fst d.snd
    cycleQuotientCount (facePerm D') +
        (Finset.univ.filter fun v : V => G'.degree v = 0).card =
      cycleQuotientCount (facePerm D * Equiv.swap d d.symm) +
        (Finset.univ.filter fun v : V => G.degree v = 0).card := by
  classical
  intro G' D'
  let φ := facePerm D
  have hd : d ≠ d.symm := d.symm_ne.symm
  have hφd : φ d ≠ d := fun h => d.adj.ne.symm (congrArg (fun z : G.Dart => z.fst) h)
  have hφd' : φ d.symm ≠ d.symm := fun h => d.adj.ne (congrArg (fun z : G.Dart => z.fst) h)
  have hφ : φ d ≠ φ d.symm := φ.injective.ne hd
  -- Make `d`, then `d.symm`, a fixed point of `φ * swap d d.symm`.
  let τ := φ * Equiv.swap d d.symm
  have hτd : τ d = φ d.symm := by simp [τ]
  have hτd' : τ d.symm = φ d := by simp [τ]
  let τ₁ := Equiv.swap d (τ d) * τ
  have hτ₁d : τ₁ d.symm = φ d := by
    simp only [τ₁, Equiv.Perm.mul_apply, hτd, hτd', Equiv.swap_apply_of_ne_of_ne hφd hφ]
  have h1 := cycleQuotientCount_swap_apply_mul τ d
  have h2 := cycleQuotientCount_swap_apply_mul τ₁ d.symm
  -- The result is the face permutation of `D'`, extended by the identity to `d` and `d.symm`.
  let eDart : G'.Dart ≃ {x : G.Dart // s(x.fst, x.snd) ≠ s(d.fst, d.snd)} :=
    { toFun := fun x => ⟨⟨x.toProd, x.adj.1⟩, (SimpleGraph.deleteEdges_adj.mp x.adj).2⟩
      invFun := fun y => ⟨y.1.toProd, SimpleGraph.deleteEdges_adj.mpr ⟨y.1.adj, y.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hext : Equiv.swap d.symm (τ₁ d.symm) * τ₁ = (facePerm D').extendDomain eDart := by
    ext1 z
    by_cases hz : s(z.fst, z.snd) = s(d.fst, d.snd)
    · rw [Equiv.Perm.extendDomain_apply_not_subtype _ eDart fun h => h hz]
      rcases (SimpleGraph.dart_edge_eq_iff z d).mp hz with rfl | rfl
      · simp only [τ₁, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        exact Equiv.swap_apply_of_ne_of_ne hd (hτ₁d ▸ hφd.symm)
      · simp
    · have hne : z ≠ d ∧ z ≠ d.symm :=
        not_or.mp fun h => hz ((SimpleGraph.dart_edge_eq_iff z d).mpr h)
      have hz1 : φ z ≠ φ d := φ.injective.ne hne.1
      have hz2 : φ z ≠ φ d.symm := φ.injective.ne hne.2
      have hτz : τ z = φ z := by simp [τ, Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
      have hcw := cwNext_deleteEdge D (u := d.fst) (v := d.snd) (b := z.snd) (a := z.fst)
        (SimpleGraph.deleteEdges_adj.mpr ⟨z.adj.symm, by rwa [Sym2.eq_swap (a := z.snd)]⟩)
      rw [show z = (eDart ⟨z.toProd, SimpleGraph.deleteEdges_adj.mpr ⟨z.adj, hz⟩⟩).1 from rfl,
        Equiv.Perm.extendDomain_apply_image]
      change Equiv.swap d.symm (τ₁ d.symm) (Equiv.swap d (τ d) (τ z)) = _
      rw [hτ₁d, hτd, hτz]
      refine SimpleGraph.Dart.ext _ _ ?_
      change _ = (z.snd, cwNext D' z.snd z.fst)
      rw [hcw]
      by_cases hc1 : φ z = d
      · have hb : z.snd = d.fst := congrArg (fun z : G.Dart => z.fst) hc1
        have hc : cwNext D z.snd z.fst = d.snd := congrArg (fun z : G.Dart => z.snd) hc1
        rw [hc1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hφd' hφ.symm, hc, hb,
          ite_eq_left rfl]
        rfl
      · rw [Equiv.swap_apply_of_ne_of_ne hc1 hz2]
        by_cases hc2 : φ z = d.symm
        · have hb : z.snd = d.snd := congrArg (fun z : G.Dart => z.fst) hc2
          have hc : cwNext D z.snd z.fst = d.fst := congrArg (fun z : G.Dart => z.snd) hc2
          rw [hc2, Equiv.swap_apply_left, hc, hb, ite_eq_left Sym2.eq_swap]
          rfl
        · have hc : s(z.snd, cwNext D z.snd z.fst) ≠ s(d.fst, d.snd) := fun h =>
            ((SimpleGraph.dart_edge_eq_iff (φ z) d).mp h).elim hc1 hc2
          rw [Equiv.swap_apply_of_ne_of_ne hc2 hz1, ite_eq_right hc]
          rfl
  have h3 := cycleQuotientCount_extendDomain eDart (facePerm D')
  have hfix1 : τ d = d ↔ G'.degree d.fst = 0 := by
    rw [degree_deleteEdge_eq_zero_iff D d.adj rfl, hτd]
    exact ⟨fun h => congrArg (fun z : G.Dart => z.snd) h,
      fun h => SimpleGraph.Dart.ext _ _ (Prod.ext rfl h)⟩
  have hfix2 : τ₁ d.symm = d.symm ↔ G'.degree d.snd = 0 := by
    rw [degree_deleteEdge_eq_zero_iff D d.adj.symm Sym2.eq_swap, hτ₁d]
    exact ⟨fun h => congrArg (fun z : G.Dart => z.snd) h,
      fun h => SimpleGraph.Dart.ext _ _ (Prod.ext rfl h)⟩
  have hiso : (Finset.univ.filter fun v : V => G'.degree v = 0).card =
      (Finset.univ.filter fun v : V => G.degree v = 0).card +
      (if G'.degree d.fst = 0 then 1 else 0) + (if G'.degree d.snd = 0 then 1 else 0) := by
    have hterm : ∀ v, (if G'.degree v = 0 then 1 else 0) = (if G.degree v = 0 then 1 else 0) +
        (if v = d.fst then if G'.degree d.fst = 0 then 1 else 0 else 0) +
        if v = d.snd then if G'.degree d.snd = 0 then 1 else 0 else 0 := by
      intro v
      have hpos : ∀ {a b}, G.Adj a b → G.degree a ≠ 0 := fun h =>
        ((G.degree_pos_iff_exists_adj _).mpr ⟨_, h⟩).ne'
      by_cases hv1 : v = d.fst
      · subst hv1; simp [d.adj.ne, hpos d.adj]
      by_cases hv2 : v = d.snd
      · subst hv2; simp [d.adj.ne.symm, hpos d.adj.symm]
      have hdeg : G'.degree v = G.degree v := by
        simp only [SimpleGraph.degree]
        congr 1; ext u
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
          SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨And.left, fun h => ⟨h, fun he => (Sym2.eq_iff.mp he).elim (hv1 ·.1) (hv2 ·.1)⟩⟩
      simp [hv1, hv2, hdeg]
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_congr rfl fun v _ => hterm v]
    simp [Finset.sum_add_distrib]
  have hcard : Fintype.card G.Dart = Fintype.card G'.Dart + 2 := by
    have hE : G.edgeFinset.card = G'.edgeFinset.card + 1 := card_edgeFinset_deleteEdge d.adj
    rw [SimpleGraph.dart_card_eq_twice_card_edges, SimpleGraph.dart_card_eq_twice_card_edges, hE]
    ring
  rw [hext] at h2
  simp only [hfix1, hfix2] at h1 h2
  change cycleQuotientCount τ₁ = _ at h1
  change _ = cycleQuotientCount τ + _
  split_ifs at h1 h2 hiso <;> omega

omit [DecidableEq V] in
/-- **Euler's formula for straight-line planar graphs** (in combinatorial-map form):
`V + F_dart + I = E + 2 * C` for every finite straight-line planar graph `G` with drawing `D`. -/
private lemma euler_formula_straightLine {G : SimpleGraph V} [DecidableRel G.Adj] (D : Drawing G) :
    Fintype.card V + cycleQuotientCount (facePerm D) +
        (Finset.univ.filter fun v : V => G.degree v = 0).card =
      G.edgeFinset.card + 2 * Nat.card G.ConnectedComponent := by
  classical
  -- Induct on the number of edges G.edgeFinset.card.
  induction hm : G.edgeFinset.card generalizing G with
  | zero =>
    have horb0 := MetaMathlibExt.cycleQuotientCount_le_card (facePerm D)
    rw [SimpleGraph.dart_card_eq_twice_card_edges, hm] at horb0
    obtain rfl : G = ⊥ := SimpleGraph.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hm)
    have hcomp : Fintype.card V = Nat.card (⊥ : SimpleGraph V).ConnectedComponent := by
      rw [← Nat.card_eq_fintype_card]
      refine Nat.card_eq_of_bijective (SimpleGraph.connectedComponentMk ⊥)
        ⟨fun u v h => by simpa using h, fun c => c.exists_rep⟩
    have hiso : (Finset.univ.filter fun v : V => (⊥ : SimpleGraph V).degree v = 0).card =
        Fintype.card V := by simp
    omega
  | succ m ih =>
    obtain ⟨⟨u, v⟩, he⟩ : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    let d : G.Dart := ⟨(u, v), huv⟩
    have hd : d ≠ d.symm := d.symm_ne.symm
    have hIH := ih (drawingDeleteEdge D u v) (by have := card_edgeFinset_deleteEdge huv; omega)
    have hdel := cycleQuotientCount_deleteEdge D d
    have hG := StatMech.Lattice.deleteEdges_sup_edge_eq G u v huv
    by_cases hr : (G.deleteEdges {s(u, v)}).Reachable u v
    · have hswap := MetaMathlibExt.cycleQuotientCount_mul_swap_of_sameCycle hd
        ((MetaMathlibExt.sameCycle_mul_swap_iff hd).mpr (diffOrbit_of_not_isBridge D d hr.symm))
      rw [mul_assoc, Equiv.swap_mul_self, mul_one] at hswap
      have hcc := StatMech.Lattice.card_components_sup_edge_of_reachable _ u v hr
      rw [← hG] at hcc
      dsimp only [d] at hdel hswap
      omega
    · have hswap := MetaMathlibExt.cycleQuotientCount_mul_swap_of_sameCycle hd
        (sameOrbit_of_isBridge D d fun h => hr h.symm)
      have hcc := StatMech.Lattice.card_components_sup_edge_of_not_reachable _ u v hr
      rw [← hG] at hcc
      dsimp only [d] at hdel hswap
      omega

/-- Every induced subgraph of a planar bipartite graph is planar and bipartite. -/
private lemma planar_bipartite_induce {V : Type*} {G : SimpleGraph V} (hP : G.IsPlanar)
    (hB : G.IsBipartite) (S : Set V) : (G.induce S).IsPlanar ∧ (G.induce S).IsBipartite :=
  ⟨planar_of_injective_hom hP (SimpleGraph.Embedding.induce S).toHom Subtype.val_injective,
    hB.of_hom (SimpleGraph.Embedding.induce S).toHom⟩

/-- Every finite straight-line planar bipartite graph satisfies `|E(G)| ≤ 2 |V(G)|`. -/
private lemma planar_bipartite_edge_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hP : G.IsPlanar) (hB : G.IsBipartite) :
    G.edgeFinset.card ≤ 2 * Fintype.card V := by
  classical
  -- Strong induction on Fintype.card V: peel off any vertex of degree ≤ 1; when min degree ≥ 2,
  -- every orbit of facePerm D has length ≥ 4 (no triangles since G is bipartite!), so Euler's
  -- formula gives 2 * E = ∑ orbit lengths ≥ 4 * F_dart = 4 * (E - V + 2C) ≥ 4 * (E - V) ⇒ E ≤ 2V!
  suffices ∀ n (W : Type _) [Fintype W] [DecidableEq W], Fintype.card W = n →
      ∀ (H : SimpleGraph W) [DecidableRel H.Adj], H.IsPlanar → H.IsBipartite →
        H.edgeFinset.card ≤ 2 * Fintype.card W by
    exact this (Fintype.card V) V rfl G hP hB
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ hn H _ hH hHB
    cases isEmpty_or_nonempty W with
    | inl hemp => simp [Subsingleton.elim H ⊥]
    | inr hne =>
      by_cases hlow : ∃ v : W, H.degree v ≤ 1
      · obtain ⟨v, hv⟩ := hlow
        have hcardW : Fintype.card ({v}ᶜ : Set W) + 1 = Fintype.card W := by
          have := Fintype.card_pos (α := W)
          rw [Fintype.card_compl_set, Set.card_singleton]
          omega
        obtain ⟨hP', hB'⟩ := planar_bipartite_induce hH hHB {v}ᶜ
        have hIH := ih _ (by omega) ({v}ᶜ : Set W) rfl (H.induce {v}ᶜ) hP' hB'
        rw [H.card_edgeFinset_induce_compl_singleton, H.card_edgeFinset_deleteIncidenceSet] at hIH
        omega
      · push Not at hlow
        obtain ⟨D⟩ := drawing_of_planar hH
        have heuler := euler_formula_straightLine D
        have hiso0 : (Finset.univ.filter fun v : W => H.degree v = 0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _; have := hlow v; omega
        -- Every orbit of facePerm D has cardinality ≥ 4!
        have horb_ge4 : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid (facePerm D)),
            4 ≤ (Finset.univ.filter fun d : H.Dart => Quotient.mk _ d = q).card := by
          intro q
          obtain ⟨d, rfl⟩ := Quotient.exists_rep q
          let d1 := facePerm D d
          let d2 := facePerm D d1
          let d3 := facePerm D d2
          have hstep : ∀ x : H.Dart, (facePerm D).SameCycle (facePerm D x) x := fun x =>
            ⟨-1, by simp⟩
          have hsub : ({d, d1, d2, d3} : Finset H.Dart) ⊆ Finset.univ.filter fun x : H.Dart =>
              (Quotient.mk (Equiv.Perm.SameCycle.setoid (facePerm D)) x) = Quotient.mk _ d := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound ?_⟩
            rcases hx with rfl | rfl | rfl | rfl
            · exact .refl _ _
            · exact hstep d
            · exact (hstep d1).trans (hstep d)
            · exact ((hstep d2).trans (hstep d1)).trans (hstep d)
          -- d, d1, d2, d3 are pairwise distinct:
          -- d ≠ d1 (since d1.fst = d.snd ≠ d.fst)
          -- d ≠ d2 (since d2 = d ⇒ cwNext D d.snd d.fst = d.fst ⇒ deg d.snd = 1, absurd)
          -- d ≠ d3 (since d3 = d ⇒ d.fst - d.snd - d1.snd - d.fst is a triangle, absurd)
          have hne_step : ∀ x : H.Dart, x ≠ facePerm D x := fun x h =>
            x.adj.ne (congrArg (fun z : H.Dart => z.fst) h)
          have hne_2 : ∀ x : H.Dart, x ≠ facePerm D (facePerm D x) := by
            intro x h
            have hfst : x.fst = (facePerm D x).snd := congrArg (fun z : H.Dart => z.fst) h
            have hall := (cwNext_eq_self_iff D x.adj.symm).mp hfst.symm
            have hdeg1 : H.degree x.snd ≤ 1 := by
              rw [SimpleGraph.degree]
              have hsub1 : H.neighborFinset x.snd ⊆ {x.fst} := fun u hu =>
                Finset.mem_singleton.mpr (hall u ((SimpleGraph.mem_neighborFinset H _ _).mp hu))
              exact (Finset.card_le_card hsub1).trans (by simp)
            have := hlow x.snd; omega
          have hne_3 : ∀ x : H.Dart, x ≠ facePerm D (facePerm D (facePerm D x)) := by
            intro x h
            obtain ⟨col⟩ := hHB
            have hfst : x.fst = (facePerm D (facePerm D x)).snd :=
              congrArg (fun z : H.Dart => z.fst) h
            have h1 : col x.fst ≠ col x.snd := col.valid x.adj
            have h2 : col x.snd ≠ col (facePerm D x).snd := col.valid (facePerm D x).adj
            have h3 : col (facePerm D x).snd ≠ col x.fst := by
              rw [hfst]; exact col.valid (facePerm D (facePerm D x)).adj
            have : ∀ a b c : Fin 2, a ≠ b → b ≠ c → c ≠ a → False := by decide
            exact this (col x.fst) (col x.snd) (col (facePerm D x).snd) h1 h2 h3
          have hcard4 : ({d, d1, d2, d3} : Finset H.Dart).card = 4 := by
            have h01 : d ≠ d1 := hne_step d
            have h02 : d ≠ d2 := hne_2 d
            have h03 : d ≠ d3 := hne_3 d
            have h12 : d1 ≠ d2 := hne_step d1
            have h13 : d1 ≠ d3 := hne_2 d1
            have h23 : d2 ≠ d3 := hne_step d2
            simp [Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
          exact hcard4 ▸ Finset.card_le_card hsub
        have hsum_darts : 4 * cycleQuotientCount (facePerm D) ≤ Fintype.card H.Dart := by
          rw [cycleQuotientCount, Nat.card_eq_fintype_card]
          exact Finset.mul_card_image_le_card_of_maps_to (fun _ _ => Finset.mem_univ _) 4
            fun q _ => horb_ge4 q
        have hdart_eq := H.dart_card_eq_twice_card_edges
        omega

end PlanarEuler

section HallOrientation

/-- Every finite straight-line planar bipartite graph admits an orientation with every out-degree
at most 2 (by `planar_bipartite_edge_bound` + Hall's Marriage Theorem). -/
private lemma exists_orientation_outdeg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hP : G.IsPlanar) (hB : G.IsBipartite) :
    ∃ dir : Sym2 V → V,
      (∀ e ∈ G.edgeFinset, dir e ∈ e) ∧
      (∀ v : V, (G.edgeFinset.filter fun e => dir e = v).card ≤ 2) := by
  classical
  let t : G.edgeFinset → Finset (V × Fin 2) := fun e => e.1.toFinset ×ˢ Finset.univ
  have hhall : ∀ s : Finset G.edgeFinset, s.card ≤ (s.biUnion t).card := by
    intro s
    let S : Finset V := s.biUnion fun e => e.1.toFinset
    have hbiU : s.biUnion t = S ×ˢ (Finset.univ : Finset (Fin 2)) := by
      ext ⟨v, i⟩
      simp [t, S]
    have hs_le : s.card ≤ (G.induce (S : Set V)).edgeFinset.card := by
      rw [← G.card_filter_edgeFinset_toFinset_subset]
      exact Finset.card_le_card_of_injOn Subtype.val (fun e he => Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨e.2, fun v hv => Finset.mem_biUnion.mpr ⟨e, he, hv⟩⟩))
        Subtype.val_injective.injOn
    obtain ⟨hP', hB'⟩ := planar_bipartite_induce hP hB S
    have hbound := planar_bipartite_edge_bound (G.induce (S : Set V)) hP' hB'
    rw [hbiU, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact hs_le.trans (by simpa using hbound)
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  refine ⟨fun e => if h : e ∈ G.edgeFinset then (f ⟨e, h⟩).1 else e.out.1, ?_, ?_⟩
  · intro e he
    simpa only [he, ↓reduceDIte, t, Finset.mem_product, Finset.mem_univ, and_true,
      Sym2.mem_toFinset] using hf_mem ⟨e, he⟩
  · intro v
    refine (Finset.card_le_card_of_injOn
      (fun e => if h : e ∈ G.edgeFinset then (f ⟨e, h⟩).2 else 0)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _) ?_).trans_eq (Finset.card_fin 2)
    intro e1 he1 e2 he2 heq
    obtain ⟨h1G, h1v⟩ := Finset.mem_filter.mp he1
    obtain ⟨h2G, h2v⟩ := Finset.mem_filter.mp he2
    simp only [h1G, h2G, ↓reduceDIte] at h1v h2v heq
    exact congrArg Subtype.val (hf_inj (Prod.ext (h1v.trans h2v.symm) heq))

end HallOrientation

section AlonTarsiBipartite

/-- If the vertices of a digraph `D` have a coloring `c` by two colors in which the ends of every
arc have different colors, then `D` is kernel-perfect. -/
private lemma isKernelPerfect_of_two_coloring {V : Type*} (D : Digraph V) (c : V → Fin 2)
    (hc : ∀ {u v}, D.Adj u v → c u ≠ c v) : D.IsKernelPerfect := by
  intro S
  have h01 : ∀ {u v}, D.Adj u v → (c u = 0 ↔ c v ≠ 0) := fun h => by have := hc h; omega
  -- Let `X` be the least set of vertices of color `0` whose out-neighbors in `S` all send an arc
  -- to `X`; the kernel is `X` with the vertices of color `1` that send no arc to `X`.
  let F : Set V →o Set V :=
    { toFun := fun X => {a | a ∈ S ∧ c a = 0 ∧ ∀ b ∈ S, D.Adj a b → ∃ a' ∈ X, D.Adj b a'}
      monotone' := fun X Y hXY a ⟨ha, h0, h⟩ =>
        ⟨ha, h0, fun b hb hab => (h b hb hab).imp fun _ h' => ⟨hXY h'.1, h'.2⟩⟩ }
  have hF : ∀ a, a ∈ F.lfp ↔
      a ∈ S ∧ c a = 0 ∧ ∀ b ∈ S, D.Adj a b → ∃ a' ∈ F.lfp, D.Adj b a' := fun a =>
    (Set.ext_iff.mp F.map_lfp a).symm
  refine ⟨{v | v ∈ F.lfp ∨ v ∈ S ∧ c v ≠ 0 ∧ ∀ a ∈ F.lfp, ¬ D.Adj v a}, ?_, ?_, ?_⟩
  · exact fun v hv => hv.elim (fun h => ((hF v).mp h).1) And.left
  · rintro u (hu | ⟨-, hu, huX⟩) v (hv | ⟨hvS, hv, hvX⟩) huv
    · exact (h01 huv).mp ((hF u).mp hu).2.1 ((hF v).mp hv).2.1
    · obtain ⟨a, ha, hva⟩ := ((hF u).mp hu).2.2 v hvS huv
      exact hvX a ha hva
    · exact huX v hv huv
    · exact hu ((h01 huv).mpr hv)
  · intro u huS hu
    simp only [Set.mem_ofPred_eq, not_or, not_and] at hu
    by_cases h0 : c u = 0
    · have := (hF u).not.mp hu.1
      push Not at this
      obtain ⟨b, hbS, hub, hb⟩ := this huS h0
      exact ⟨b, .inr ⟨hbS, (h01 hub).mp h0, hb⟩, hub⟩
    · have := hu.2 huS h0
      push Not at this
      obtain ⟨a, ha, hua⟩ := this
      exact ⟨a, .inl ha, hua⟩

/-- **Alon–Tarsi Theorem for bipartite graphs**: if a finite bipartite graph `G` admits an
orientation `dir` with every out-degree ≤ 2, then `G` is 3-list-colorable! The proof here colors
from kernels (`SimpleGraph.IsOrientation.isListColorable_of_kernelPerfect`), since every
orientation of a bipartite graph is kernel-perfect. -/
private lemma alon_tarsi_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hB : G.IsBipartite)
    (dir : Sym2 V → V) (hdir_mem : ∀ e ∈ G.edgeFinset, dir e ∈ e)
    (hdir_deg : ∀ v : V, (G.edgeFinset.filter fun e => dir e = v).card ≤ 2) :
    G.IsListColorable 3 := by
  obtain ⟨c⟩ := hB
  let D : Digraph V := ⟨fun u v => G.Adj u v ∧ dir s(u, v) = u⟩
  have hD : G.IsOrientation D.Adj := by
    refine ⟨fun _ _ h => h.1, fun u v huv => ?_⟩
    have hmem := Sym2.mem_iff.mp (hdir_mem s(u, v) (SimpleGraph.mem_edgeFinset.mpr huv))
    have hne := huv.ne
    simp only [D, Sym2.eq_swap (a := v), huv, huv.symm, true_and]
    grind
  refine hD.isListColorable_of_kernelPerfect
    (isKernelPerfect_of_two_coloring D c fun h => c.valid h.1) fun v => ?_
  refine Nat.lt_succ_of_le (le_trans ?_ (hdir_deg v))
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun w => s(v, w)) (fun w hw => ?_)
    (fun _ _ _ _ h => Sym2.congr_right.mp h) (Finset.finite_toSet _)
  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hw.1, hw.2⟩)

end AlonTarsiBipartite

/-- **Planar bipartite graphs are 3-choosable.** Every bipartite simple graph on a finite vertex
type that is planar (`SimpleGraph.IsPlanar`: it has an injective straight-line drawing in the
plane in which two different edges meet only in common endpoints) is $3$-list-colourable
(`SimpleGraph.IsListColorable 3`): for every type of colours and every assignment of a finite list
of at least $3$ colours to each vertex, there is a proper colouring with each vertex coloured
from its list. This is `planarBipartiteThreeChoosable`, Erdős Problem 630.

Source: T. F. Bloom, Erdős Problems, Problem 630, https://www.erdosproblems.com/630 (status
PROVED (LEAN)); proved by N. Alon and M. Tarsi, Colorings and orientations of graphs,
Combinatorica (1992), 125–134. -/
public theorem planarBipartiteThreeChoosable_holds : planarBipartiteThreeChoosable := by
  intro V _ G hP hB
  classical
  obtain ⟨dir, hdir_mem, hdir_deg⟩ := exists_orientation_outdeg_le_two G hP hB
  exact alon_tarsi_bipartite G hB dir hdir_mem hdir_deg

end MathlibExt.GraphTheory.PlanarBipartiteChoosabilityErdosProblem630Wanted



