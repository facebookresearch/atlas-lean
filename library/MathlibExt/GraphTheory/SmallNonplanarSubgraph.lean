/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import MathlibExt.Combinatorics.Graph.FiveColorTheorem
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Small non-planar subgraphs of dense graphs

We extract three disjoint connected sets of bounded radius. Each time, we keep a dense
collection of ordered edges outside the set, all adjacent to it at the same end. Two of the
three sets serve the same end. Hence some vertex has five neighbours each linked to both sets.
Keep just the ten short walks witnessing these links. In a planar drawing, two alternating
pairs of spokes at the vertex could then be joined disjointly, which is impossible.

We use straight-line planarity directly, without invoking Fáry's theorem (not read; unverified).
Passing to the induced subgraph on the chosen vertices is justified by
`MetaMathlibExt.FiveColor.planar_of_injective_hom`.
-/

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.SmallNonplanarSubgraphErdosProblem1018Wanted

variable {V : Type*} {G : SimpleGraph V}

private def Supported (G : SimpleGraph V) (E : Finset (V × V)) (W : Finset V) : Prop :=
  ∀ p ∈ E, p.1 ∈ W ∧ p.2 ∈ W ∧ G.Adj p.1 p.2

private def Near (G : SimpleGraph V) (A : Finset V) (x : V) : Prop :=
  ∃ a ∈ A, G.Adj x a

private def Hub (G : SimpleGraph V) (A : Finset V) (k : ℕ) : Prop :=
  ∃ r ∈ A, ∀ x ∈ A, ∃ p : G.Walk x r, p.length ≤ k ∧ ∀ z ∈ p.support, z ∈ A

open Classical in
private noncomputable def grow (G : SimpleGraph V) (U A : Finset V) : Finset V :=
  U.filter fun x ↦ x ∈ A ∨ Near G A x

open Classical in
private noncomputable def touches (E : Finset (V × V)) (A : Finset V) :=
  E.filter fun p ↦ p.1 ∈ A ∨ p.2 ∈ A

-- Maximise the excess of the edge count over a linear cost. Removing any subset
-- from the maximiser must cost at least that much in incident edges.
private lemma dense_core {E : Finset (V × V)} {W : Finset V} (he : Supported G E W)
    {c : ℝ} (hd : c * W.card < E.card) :
    ∃ U ⊆ W, U.Nonempty ∧ ∃ F ⊆ E, Supported G F U ∧
      ∀ A ⊆ U, c * A.card ≤ (touches F A).card := by
  classical
  let edges (U : Finset V) := E.filter fun p ↦ p.1 ∈ U ∧ p.2 ∈ U
  let excess (U : Finset V) := ((edges U).card : ℝ) - c * U.card
  obtain ⟨U, hU, hm⟩ := exists_max_image W.powerset excess (powerset_nonempty W)
  have hu := mem_powerset.mp hU
  have hW : edges W = E := filter_true_of_mem fun p hp ↦ ⟨(he p hp).1, (he p hp).2.1⟩
  have hpos : 0 < excess U := lt_of_lt_of_le
    (show 0 < excess W by simpa [excess, hW] using sub_pos.mpr hd)
    (hm W (mem_powerset.mpr (Subset.refl _)))
  refine ⟨U, hu, ?_, edges U, filter_subset _ _, ?_, ?_⟩
  · by_contra h
    simp [excess, edges, not_nonempty_iff_eq_empty.mp h] at hpos
  · intro p hp
    obtain ⟨hp, hx, hy⟩ := mem_filter.mp hp
    exact ⟨hx, hy, (he p hp).2.2⟩
  · intro A hA
    have h := hm (U \ A) (mem_powerset.mpr (sdiff_subset.trans hu))
    have heq : edges (U \ A) = edges U \ touches (edges U) A := by
      ext p
      simp only [edges, touches, mem_filter, mem_sdiff]
      tauto
    unfold excess at h
    rw [heq, card_sdiff_of_subset (show touches (edges U) A ⊆ edges U from filter_subset _ _),
      card_sdiff_of_subset hA, Nat.cast_sub (card_le_card (show touches (edges U) A ⊆ edges U
        from filter_subset _ _)), Nat.cast_sub (card_le_card hA)] at h
    linarith

private lemma grow_hub {A U : Finset V} {i : ℕ} (ha : A ⊆ U) (h : Hub G A i) :
    Hub G (grow G U A) (i + 1) := by
  classical
  have hsub : A ⊆ grow G U A := fun _ hx ↦ mem_filter.mpr ⟨ha hx, Or.inl hx⟩
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hsub hr, fun x hx ↦ ?_⟩
  rcases (mem_filter.mp hx).2 with hx' | ⟨y, hy, hxy⟩
  · obtain ⟨p, hp, hs⟩ := h x hx'
    exact ⟨p, by omega, fun z hz ↦ hsub (hs z hz)⟩
  · obtain ⟨p, hp, hs⟩ := h y hy
    refine ⟨.cons hxy p, by simpa using hp, fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact hsub (hs z hz)

private lemma initial_bound {F : Finset (V × V)} {U : Finset V} (hf : Supported G F U)
    (r : V) : (touches F {r}).card ≤ 2 * (grow G U {r}).card := by
  classical
  let B := grow G U {r}
  have hsub : touches F {r} ⊆ ({r} ×ˢ B) ∪ (B ×ˢ {r}) := by
    rintro ⟨x, y⟩ h
    obtain ⟨he, hxy⟩ := mem_filter.mp h
    obtain ⟨hx, hy, ha⟩ := hf _ he
    rcases hxy with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨h, mem_filter.mpr ⟨hy, Or.inr ⟨x, h, ha.symm⟩⟩⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx, Or.inr ⟨y, h, ha⟩⟩, h⟩)
  simpa [B, two_mul] using (card_le_card hsub).trans (card_union_le _ _)

-- A new edge in the next ball is outside the old ball, but an endpoint touches it.
-- Keep the more frequent of the two possible ends.
private lemma layer_step {F : Finset (V × V)} {U A : Finset V} (hf : Supported G F U)
    (ha : A ⊆ U) {d : ℝ} (hd : 0 ≤ d)
    (hs : let B := grow G U A
          ((touches F A).card : ℝ) + 2 * d * (grow G U B).card < (touches F B).card) :
    ∃ W ⊆ U, Disjoint A W ∧ ∃ E ⊆ F, Supported G E W ∧ d * W.card < E.card ∧
      ((∀ p ∈ E, Near G A p.1) ∨ (∀ p ∈ E, Near G A p.2)) := by
  classical
  let B := grow G U A
  let C := grow G U B
  let D := touches F B \ touches F A
  let W := C \ A
  have hD (p) (hp : p ∈ D) : p ∈ F ∧ p.1 ∈ W ∧ p.2 ∈ W ∧ (Near G A p.1 ∨ Near G A p.2) := by
    obtain ⟨hb, hna⟩ := mem_sdiff.mp hp
    obtain ⟨he, hor⟩ := mem_filter.mp hb
    obtain ⟨hx, hy, hadj⟩ := hf _ he
    have hn : ¬(p.1 ∈ A ∨ p.2 ∈ A) := fun h ↦ hna (mem_filter.mpr ⟨he, h⟩)
    have h1 : p.1 ∉ A := fun h ↦ hn (.inl h)
    have h2 : p.2 ∉ A := fun h ↦ hn (.inr h)
    refine ⟨he, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx, ?_⟩, h1⟩,
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hy, ?_⟩, h2⟩, ?_⟩
    · exact hor.imp_right fun h ↦ ⟨_, h, hadj⟩
    · exact hor.symm.imp_right fun h ↦ ⟨_, h, hadj.symm⟩
    · exact hor.imp (fun h ↦ (mem_filter.mp h).2.resolve_left h1)
        (fun h ↦ (mem_filter.mp h).2.resolve_left h2)
  have hsub : touches F A ⊆ touches F B := by
    have hab : A ⊆ B := fun _ hx ↦ mem_filter.mpr ⟨ha hx, Or.inl hx⟩
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.imp (@hab _) (@hab _)⟩
  have hsize : 2 * (d * W.card) < (D.card : ℝ) := by
    have hle : (W.card : ℝ) ≤ C.card := by
      exact_mod_cast card_le_card (show W ⊆ C from sdiff_subset)
    change ((touches F A).card : ℝ) + 2 * d * C.card < (touches F B).card at hs
    unfold D
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    linarith [mul_le_mul_of_nonneg_left hle hd]
  have hhalf := card_filter_add_card_filter_not (s := D) (fun p ↦ Near G A p.1)
  have hchoice : ∃ E ⊆ D, d * W.card < E.card ∧
      ((∀ p ∈ E, Near G A p.1) ∨ (∀ p ∈ E, Near G A p.2)) := by
    by_cases h : d * W.card < (D.filter fun p ↦ Near G A p.1).card
    · exact ⟨_, filter_subset _ _, h, .inl fun _ hp ↦ (mem_filter.mp hp).2⟩
    · refine ⟨D.filter fun p ↦ ¬ Near G A p.1, filter_subset _ _, ?_, .inr fun p hp ↦ ?_⟩
      · rw [← hhalf, Nat.cast_add] at hsize
        linarith
      · obtain ⟨hp, hn⟩ := mem_filter.mp hp
        exact (hD p hp).2.2.2.resolve_left hn
  obtain ⟨E, hE, hlarge, hor⟩ := hchoice
  refine ⟨W, sdiff_subset.trans (filter_subset _ _), disjoint_sdiff_self_right, E,
    fun p hp ↦ (hD p (hE hp)).1, ?_, hlarge, hor⟩
  intro p hp
  obtain ⟨he, hx, hy, _⟩ := hD p (hE hp)
  exact ⟨hx, hy, (hf p he).2.2⟩

-- Without a useful layer, the incident edges of each ball are bounded by the sum of
-- the layer budgets so far. The core inequality then forces growth by a factor of t.
private lemma extract_hub [Fintype V] {E : Finset (V × V)} {W : Finset V}
    (he : Supported G E W) {k : ℕ} {t d : ℝ} (ht : 1 ≤ t) (hn : Fintype.card V < t ^ k)
    (hd : 1 ≤ d) (hsize : 2 * (k + 1 : ℝ) * t * d * W.card < E.card) :
    ∃ A ⊆ W, Hub G A k ∧ ∃ W' ⊆ W, Disjoint A W' ∧ ∃ E' ⊆ E, Supported G E' W' ∧
      d * W'.card < E'.card ∧ ((∀ p ∈ E', Near G A p.1) ∨ (∀ p ∈ E', Near G A p.2)) := by
  classical
  obtain ⟨U, hu, ⟨r, hr⟩, F, hf, hs, hcore⟩ := dense_core he hsize
  have ht' : 0 < t := by linarith
  have hd' : 0 < d := by linarith
  by_contra hno
  have growth (i : ℕ) (hi : i ≤ k) : ∃ A ⊆ U, Hub G A i ∧ t ^ i ≤ A.card ∧
      ((touches F A).card : ℝ) ≤ 2 * (i + 1 : ℝ) * d * (grow G U A).card := by
    induction i with
    | zero =>
      refine ⟨{r}, singleton_subset_iff.mpr hr, ⟨r, mem_singleton_self _, ?_⟩, by simp, ?_⟩
      · intro x hx
        obtain rfl := mem_singleton.mp hx
        exact ⟨.nil, le_rfl, by simp⟩
      · have h : ((touches F {r}).card : ℝ) ≤ 2 * (grow G U {r}).card := by
          exact_mod_cast initial_bound hs r
        refine h.trans ?_
        simp only [Nat.cast_zero, zero_add, mul_one]
        gcongr
        exact le_mul_of_one_le_right (by norm_num) hd
    | succ i ih =>
      obtain ⟨A, ha, ⟨a, hma, hpaths⟩, hlarge, hcost⟩ := ih (by omega)
      let B := grow G U A
      have hb : B ⊆ U := filter_subset _ _
      have hhub : Hub G A i := ⟨a, hma, hpaths⟩
      refine ⟨B, hb, grow_hub ha hhub, ?_, ?_⟩
      · rw [pow_succ']
        refine (mul_le_mul_of_nonneg_left hlarge ht'.le).trans ?_
        apply le_of_mul_le_mul_left _ (show 0 < 2 * (k + 1 : ℝ) * d by positivity)
        calc
          _ = 2 * (k + 1 : ℝ) * t * d * A.card := by ring
          _ ≤ ((touches F A).card : ℝ) := hcore A ha
          _ ≤ 2 * (i + 1 : ℝ) * d * B.card := hcost
          _ ≤ _ := by gcongr; omega
      · have hstep : ((touches F B).card : ℝ) ≤
            (touches F A).card + 2 * d * (grow G U B).card := by
          by_contra! h
          obtain ⟨W', hw, hdis, E', he', hs', hdens, hor⟩ := layer_step hs ha hd'.le h
          apply hno
          refine ⟨A, ha.trans hu, ⟨a, hma, fun x hx ↦ ?_⟩, W', hw.trans hu, hdis, E',
            he'.trans hf, hs', hdens, hor⟩
          obtain ⟨p, hp, hp'⟩ := hpaths x hx
          exact ⟨p, by omega, hp'⟩
        have hbc : B ⊆ grow G U B := fun _ hx ↦ mem_filter.mpr ⟨hb hx, Or.inl hx⟩
        refine hstep.trans ?_
        rw [Nat.cast_succ, show 2 * ((i : ℝ) + 1 + 1) * d * (grow G U B).card =
          2 * (i + 1 : ℝ) * d * (grow G U B).card + 2 * d * (grow G U B).card by ring]
        exact add_le_add_left (hcost.trans (by gcongr)) _
  obtain ⟨A, _, _, hA, _⟩ := growth k le_rfl
  exact hn.not_ge (hA.trans (by exact_mod_cast card_le_univ A))

-- A large fibre in either projection gives five distinct neighbours at the other end.
private lemma five_neighbours {E : Finset (V × V)} {W : Finset V} (h : W.card * 4 < E.card)
    (f g : V × V → V) (hinj : ∀ p q, f p = f q → g p = g q → p = q)
    (hf : ∀ p ∈ E, f p ∈ W) {P : V → V → Prop} (hp : ∀ p ∈ E, P (f p) (g p)) :
    ∃ v ∈ W, ∃ T : Finset V, T.card = 5 ∧ ∀ w ∈ T, P v w := by
  classical
  obtain ⟨v, hv, hm⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf h
  let S := E.filter fun p ↦ f p = v
  have hg : Set.InjOn g ↑S := fun p h₁ q h₂ he ↦
    hinj p q ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) he
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (show 5 ≤ (S.image g).card by
    rw [card_image_of_injOn hg]; exact hm)
  refine ⟨v, hv, T, ht, fun w hw ↦ ?_⟩
  obtain ⟨p, hs, rfl⟩ := mem_image.mp (hT hw)
  rw [← (mem_filter.mp hs).2]
  exact hp p (mem_filter.mp hs).1

open Classical in
private lemma two_hubs [Fintype V] {E : Finset (V × V)} {W : Finset V}
    (he : Supported G E W) {k : ℕ} {t : ℝ} (ht : 1 ≤ t) (hn : Fintype.card V < t ^ k)
    (hsize : (2 * (k + 1 : ℝ) * t) ^ 3 * 4 * W.card < E.card) :
    ∃ A B : Finset V, Hub G A k ∧ Hub G B k ∧ Disjoint A B ∧
      ∃ v ∉ A ∪ B, ∃ T : Finset V, T.card = 5 ∧ ∀ w ∈ T, G.Adj v w ∧ w ∉ A ∪ B ∧
        Near G A w ∧ Near G B w := by
  let L := 2 * (k + 1 : ℝ) * t
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp)) ht
  have h₁ : 1 ≤ L * 4 := one_le_mul_of_one_le_of_one_le hl (by norm_num)
  have h₂ : 1 ≤ L * (L * 4) := one_le_mul_of_one_le_of_one_le hl h₁
  obtain ⟨A, _, ha, W₁, _, da, E₁, _, s₁, hd₁, a⟩ :=
    extract_hub he ht hn h₂ (by convert hsize using 1; dsimp [L]; ring)
  obtain ⟨B, hb, hb', W₂, hw₂, db, E₂, he₂, s₂, hd₂, b⟩ := extract_hub s₁ ht hn h₁ hd₁
  obtain ⟨C, hc, hc', W₃, hw₃, dc, E₃, he₃, s₃, hd₃, c⟩ :=
    extract_hub s₂ ht hn (show (1 : ℝ) ≤ 4 by norm_num) hd₂
  have hcard : W₃.card * 4 < E₃.card := by rw [mul_comm]; exact_mod_cast hd₃
  have pair (X Y : Finset V) (dx : Disjoint X W₃) (dy : Disjoint Y W₃) (i : Bool)
      (hX : ∀ p ∈ E₃, Near G X (if i then p.1 else p.2))
      (hY : ∀ p ∈ E₃, Near G Y (if i then p.1 else p.2)) :
      ∃ v ∉ X ∪ Y, ∃ T : Finset V, T.card = 5 ∧ ∀ w ∈ T, G.Adj v w ∧ w ∉ X ∪ Y ∧
        Near G X w ∧ Near G Y w := by
    let f (p : V × V) := if i then p.2 else p.1
    let g (p : V × V) := if i then p.1 else p.2
    have hi : ∀ p q, f p = f q → g p = g q → p = q := by
      intro p q
      cases i <;> simp [f, g, Prod.ext_iff] <;> tauto
    have hs : ∀ p ∈ E₃, f p ∈ W₃ ∧ g p ∈ W₃ ∧ G.Adj (f p) (g p) := by
      intro p hp
      obtain ⟨hx, hy, h⟩ := s₃ p hp
      cases i
      · exact ⟨hx, hy, h⟩
      · exact ⟨hy, hx, h.symm⟩
    have avoid {z} (hz : z ∈ W₃) : z ∉ X ∪ Y := fun h ↦
      disjoint_left.mp (disjoint_union_left.mpr ⟨dx, dy⟩) h hz
    obtain ⟨v, hv, h⟩ := five_neighbours hcard f g hi (fun p hp ↦ (hs p hp).1)
      (P := fun v w ↦ G.Adj v w ∧ w ∉ X ∪ Y ∧ Near G X w ∧ Near G Y w)
      (fun p hp ↦ ⟨(hs p hp).2.2, avoid (hs p hp).2.1, hX p hp, hY p hp⟩)
    exact ⟨v, avoid hv, h⟩
  have da' := da.mono_right (hw₃.trans hw₂)
  have db' := db.mono_right hw₃
  have orient (X : Finset V) {J : Finset (V × V)} (hj : E₃ ⊆ J)
      (ho : (∀ p ∈ J, Near G X p.1) ∨ (∀ p ∈ J, Near G X p.2)) :
      ∃ i : Bool, ∀ p ∈ E₃, Near G X (if i then p.1 else p.2) := by
    exact ho.elim (fun h ↦ ⟨true, fun p hp ↦ h p (hj hp)⟩)
      (fun h ↦ ⟨false, fun p hp ↦ h p (hj hp)⟩)
  obtain ⟨i, hi⟩ := orient A (he₃.trans he₂) a
  obtain ⟨j, hj⟩ := orient B he₃ b
  obtain ⟨l, hl⟩ := orient C (Subset.refl _) c
  have eq : i = j ∨ i = l ∨ j = l := by cases i <;> cases j <;> cases l <;> decide
  rcases eq with rfl | rfl | rfl
  · exact ⟨A, B, ha, hb', da.mono_right hb, pair A B da' db' _ hi hj⟩
  · exact ⟨A, C, ha, hc', da.mono_right (hc.trans hw₂), pair A C da' dc _ hi hl⟩
  · exact ⟨B, C, hb', hc', db.mono_right hc, pair B C db' dc _ hj hl⟩

-- Retain just one walk from each of the five neighbours to the centre of a hub.
private def Links (G : SimpleGraph V) (T A : Finset V) : Prop :=
  ∃ r ∈ A, ∀ x ∈ T, ∃ p : G.Walk x r, ∀ z ∈ p.support, z = x ∨ z ∈ A

private lemma short_links {A T : Finset V} {k : ℕ} (h : Hub G A k)
    (hn : ∀ x ∈ T, Near G A x) :
    ∃ D ⊆ A, D.card ≤ 1 + T.card * (k + 1) ∧ Links G T D := by
  classical
  obtain ⟨r, hr, hpath⟩ := h
  have hex (w : T) : ∃ y ∈ A, G.Adj w.val y ∧ ∃ p : G.Walk y r, p.length ≤ k ∧
      ∀ z ∈ p.support, z ∈ A := by
    obtain ⟨y, hy, hwy⟩ := hn _ w.prop
    exact ⟨y, hy, hwy, hpath _ hy⟩
  choose y hy he p hp hs using hex
  let f (w : T) := (p w).support.toFinset
  refine ⟨insert r (T.attach.biUnion f), insert_subset hr ?_, ?_, r, mem_insert_self _ _, ?_⟩
  · intro z hz
    obtain ⟨w, _, hw⟩ := mem_biUnion.mp hz
    exact hs w z (List.mem_toFinset.mp hw)
  · have hle := card_biUnion_le_card_mul T.attach f (k + 1) (fun w _ ↦
      (List.toFinset_card_le _).trans (by rw [Walk.length_support]; exact Nat.succ_le_succ (hp w)))
    rw [card_attach] at hle
    exact (card_insert_le _ _).trans (by omega)
  · intro x hx
    let w : T := ⟨x, hx⟩
    refine ⟨.cons (he w) (p w), fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with h | h
    · exact .inl h
    · exact .inr (mem_insert_of_mem (mem_biUnion.mpr
        ⟨w, mem_attach _ _, List.mem_toFinset.mpr h⟩))

open MetaMathlibExt.FiveColor

-- Keep exactly the five designated spokes at v; no edge away from v changes.
private def trim (G : SimpleGraph V) (v : V) (T : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x = v → y ∈ T) ∧ (y = v → x ∈ T)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

private lemma link_pair {S T A : Finset V} {v : V} (h : Links G T A)
    (hs : A ⊆ S) (hv : v ∉ A) (ht : v ∉ T) (x y : S) (hx : x.val ∈ T) (hy : y.val ∈ T) :
    ((⊤ : ((trim G v T).induce (S : Set V)).Subgraph).induce
      {z | z = x ∨ z = y ∨ z.val ∈ A}).spanningCoe.Reachable x y := by
  classical
  obtain ⟨r, hr, hp⟩ := h
  let B := insert x.val (insert y.val A)
  have hb : B ⊆ S := insert_subset x.prop (insert_subset y.prop hs)
  have hnv : v ∉ B := by
    simp only [B, mem_insert, not_or]
    exact ⟨fun he ↦ ht (he.symm ▸ hx), fun he ↦ ht (he.symm ▸ hy), hv⟩
  let f (z : B) : S := ⟨z.val, hb z.prop⟩
  have hf (z : B) : f z = x ∨ f z = y ∨ (f z).val ∈ A := by
    simp only [Subtype.ext_iff, f]
    simpa only [B, mem_insert] using z.prop
  let H := ((⊤ : ((trim G v T).induce (S : Set V)).Subgraph).induce
    {z | z = x ∨ z = y ∨ z.val ∈ A}).spanningCoe
  let φ : G.induce (B : Set V) →g H := ⟨f, by
    intro a b hab
    exact ⟨hf a, hf b, hab, fun he ↦ (hnv (he ▸ a.prop)).elim,
      fun he ↦ (hnv (he ▸ b.prop)).elim⟩⟩
  have link (z : S) (hz : z.val ∈ T) (hz' : z.val ∈ B) : H.Reachable z ⟨r, hs hr⟩ := by
    obtain ⟨p, hpath⟩ := hp _ hz
    have hall : ∀ w ∈ p.support, w ∈ (B : Set V) := fun w hw ↦
      (hpath w hw).elim (fun he ↦ he.symm ▸ hz')
        (fun ha ↦ mem_insert_of_mem (mem_insert_of_mem ha))
    exact ⟨(p.induce (B : Set V) hall).map φ⟩
  exact (link x hx (mem_insert_self _ _)).trans
    (link y hy (mem_insert_of_mem (mem_insert_self _ _))).symm

private lemma obstruction {S T A B : Finset V} {v : V} (hv : v ∈ S) (ht : T ⊆ S)
    (ha : A ⊆ S) (hb : B ⊆ S) (hcard : T.card = 5) (hadj : ∀ w ∈ T, G.Adj v w)
    (hva : v ∉ A) (hvb : v ∉ B) (hab : Disjoint A B) (hta : ∀ w ∈ T, w ∉ A)
    (htb : ∀ w ∈ T, w ∉ B) (la : Links G T A) (lb : Links G T B) :
    ¬ (G.induce (S : Set V)).IsPlanar := by
  intro hplanar
  let H := (trim G v T).induce (S : Set V)
  let u : S := ⟨v, hv⟩
  have hp : H.IsPlanar := planar_of_injective_hom hplanar ⟨id, fun h ↦ h.1⟩ Function.injective_id
  have hvt : v ∉ T := fun h ↦ (hadj v h).ne rfl
  let : Nonempty S := ⟨u⟩
  let : Fintype (H.neighborSet u) := Fintype.ofFinite _
  have mem (a : H.neighborSet u) : a.val.val ∈ T := a.prop.2.1 rfl
  let e : H.neighborSet u ≃ T :=
    { toFun := fun a ↦ ⟨_, mem a⟩
      invFun := fun w ↦ ⟨⟨w.val, ht w.prop⟩, hadj _ w.prop, fun _ ↦ w.prop,
        fun he ↦ (hvt (he ▸ w.prop)).elim⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hc : Fintype.card (H.neighborSet u) = 5 := by
    rw [Fintype.card_congr e, Fintype.card_coe, hcard]
  obtain ⟨D₀⟩ := drawing_of_planar hp
  obtain ⟨D, hr⟩ := many_right_or_reflect D₀ hc
  obtain ⟨a, b, c, d, hxa, hxb, hxc, h₁, h₂, hd⟩ := pick_spokes D hc hr
  obtain ⟨P⟩ := link_pair la ha hva hvt a.val c.val (mem a) (mem c)
  obtain ⟨Q⟩ := link_pair lb hb hvb hvt b.val d.val (mem b) (mem d)
  have hba : b.val ≠ a.val := fun h ↦ h₁.ne (congrArg (D.slope u) h.symm)
  have hbc : b.val ≠ c.val := fun h ↦ h₂.ne (congrArg (D.slope u) h)
  have hda : d.val ≠ a.val := by
    intro h
    rw [h] at hd
    exact hd.elim (lt_asymm hxa) (fun h' ↦ (h₁.trans h₂).not_ge h'.2.le)
  have hdc : d.val ≠ c.val := by
    intro h
    rw [h] at hd
    exact hd.elim (lt_asymm hxc) (fun h' ↦ lt_irrefl _ h'.2)
  refine alternating_paths_impossible D (v := u) P Q (.inl rfl) (.inr (.inl rfl))
    (.inl rfl) (.inr (.inl rfl)) ?_ ?_ ?_ a.prop b.prop c.prop d.prop hxa hxb hxc h₁ h₂ hd
  · exact fun h ↦ h.elim (Adj.ne (G := H) a.prop) fun h' ↦
      h'.elim (Adj.ne (G := H) c.prop) hva
  · exact fun h ↦ h.elim (Adj.ne (G := H) b.prop) fun h' ↦
      h'.elim (Adj.ne (G := H) d.prop) hvb
  · rintro z (rfl | rfl | hz) h
    · exact h.elim hba fun h' ↦ h'.elim hbc (hta _ (mem b))
    · exact h.elim hda fun h' ↦ h'.elim hdc (hta _ (mem d))
    · rcases h with rfl | rfl | hz'
      · exact htb _ (mem a) hz
      · exact htb _ (mem c) hz
      · exact disjoint_left.mp hab hz' hz

private lemma small_obstruction [Fintype V] {k : ℕ} {t : ℝ} (ht : 1 ≤ t)
    (hn : Fintype.card V < t ^ k)
    (hsize : (2 * (k + 1 : ℝ) * t) ^ 3 * 4 * Fintype.card V < G.edgeSet.ncard) :
    ∃ S : Finset V, S.card ≤ 10 * k + 18 ∧ ¬ (G.induce (S : Set V)).IsPlanar := by
  classical
  let E := (univ : Finset G.Dart).image Dart.toProd
  have hs : Supported G E univ := by
    intro p hp
    obtain ⟨d, _, rfl⟩ := mem_image.mp hp
    exact ⟨mem_univ _, mem_univ _, d.adj⟩
  have he : G.edgeSet.ncard ≤ E.card := by
    unfold E
    rw [card_image_of_injective _ Dart.toProd_injective, card_univ,
      G.dart_card_eq_twice_card_edges, G.edgeFinset_card, Set.fintypeCard_eq_ncard]
    omega
  obtain ⟨A, B, ha, hb, hd, v, hv, T, ht', h⟩ := two_hubs hs ht hn (by
    rw [card_univ]; exact hsize.trans_le (by exact_mod_cast he))
  obtain ⟨X, hx, hx', lx⟩ := short_links ha (T := T) (fun w hw ↦ (h w hw).2.2.1)
  obtain ⟨Y, hy, hy', ly⟩ := short_links hb (T := T) (fun w hw ↦ (h w hw).2.2.2)
  let S := insert v (T ∪ (X ∪ Y))
  refine ⟨S, ?_, obstruction (mem_insert_self v _) ?_ ?_ ?_ ht' (fun w hw ↦ (h w hw).1)
    (fun hm ↦ hv (mem_union_left _ (hx hm))) (fun hm ↦ hv (mem_union_right _ (hy hm)))
    (hd.mono hx hy) (fun w hw hm ↦ (h w hw).2.1 (mem_union_left _ (hx hm)))
    (fun w hw hm ↦ (h w hw).2.1 (mem_union_right _ (hy hm))) lx ly⟩
  · have h₁ := card_insert_le v (T ∪ (X ∪ Y))
    have h₂ := card_union_le T (X ∪ Y)
    have h₃ := card_union_le X Y
    rw [ht'] at hx' hy'
    dsimp only [S]
    omega
  · exact fun _ hm ↦ mem_insert_of_mem (mem_union_left _ hm)
  · exact fun _ hm ↦ mem_insert_of_mem (mem_union_right _ (mem_union_left _ hm))
  · exact fun _ hm ↦ mem_insert_of_mem (mem_union_right _ (mem_union_right _ hm))

public section

/-- **Erdős Problem 1018 (small non-planar subgraphs).** The assertion that for every real
$\varepsilon > 0$ there is a natural number $C$ such that for all sufficiently large $n$,
every simple graph on $\{0,\dots,n-1\}$ with at least $n^{1+\varepsilon}$ edges has a set
of at most $C$ vertices inducing a non-planar subgraph. Planarity means a straight-line drawing
in the plane with distinct points for distinct vertices and edges meeting only at shared endpoints.
See the [resolution](small-nonplanar-subgraph-holds.md).

Source: T. F. Bloom, *Erdős Problems*, [Problem 1018](https://www.erdosproblems.com/1018)
(not read; unverified). UnsolvedMath, `ulamai/UnsolvedMath` v1.8.0, record `UM-30007127`
(`EP-1018`), CC BY 4.0 (not read; unverified). -/
@[expose]
def smallNonplanarSubgraph : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (n : ℝ) ^ (1 + ε) ≤ G.edgeSet.ncard →
    ∃ S : Finset (Fin n), S.card ≤ C ∧ ¬ (G.induce (S : Set (Fin n))).IsPlanar

/-- **Resolution of Erdős Problem 1018.** For every real $\varepsilon > 0$ there is a natural
number $C$ such that for all sufficiently large $n$, every simple graph on $\{0,\dots,n-1\}$
with at least $n^{1+\varepsilon}$ edges has a set of at most $C$ vertices inducing a non-planar
subgraph. Planarity means a straight-line drawing in the plane with distinct points for distinct
vertices and edges meeting only at shared endpoints. Thus the
[small non-planar subgraph assertion](small-nonplanar-subgraph.md) holds.

Source: T. F. Bloom, *Erdős Problems*, [Problem 1018](https://www.erdosproblems.com/1018)
(not read; unverified). Resolution via a bounded subdivision of $K_5$: [A. Kostochka and
L. Pyber, *Small topological complete subgraphs of “dense” graphs*
(pp. 83–86)][kostochkaPyber1988small] (not read; unverified). -/
public theorem smallNonplanarSubgraph_holds : smallNonplanarSubgraph := by
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk' : 1 < δ * k := by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hk
  refine ⟨10 * k + 18, ?_⟩
  have ht := (tendsto_rpow_atTop hδ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (Filter.eventually_gt_atTop ((2 * (k + 1 : ℝ)) ^ 3 * 4)),
    Filter.eventually_gt_atTop (1 : ℕ)] with n hlarge hn
  intro G hg
  change (2 * (k + 1 : ℝ)) ^ 3 * 4 < (n : ℝ) ^ δ at hlarge
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hpow : 1 ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn'.le hδ.le
  apply small_obstruction (k := k) hpow
  · rw [Fintype.card_fin, ← Real.rpow_mul_natCast hn₀.le]
    simpa using Real.rpow_lt_rpow_of_exponent_lt hn' hk'
  · rw [Fintype.card_fin]
    calc
      _ = (2 * (k + 1 : ℝ)) ^ 3 * 4 * ((n : ℝ) ^ δ) ^ 3 * n := by ring
      _ < (n : ℝ) ^ δ * ((n : ℝ) ^ δ) ^ 3 * n := by gcongr
      _ = (n : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hn₀, Real.rpow_one, show ε = δ * (4 : ℕ) by unfold δ; push_cast; ring,
          Real.rpow_mul_natCast hn₀.le]
        ring
      _ ≤ _ := hg

end

end MathlibExt.GraphTheory.SmallNonplanarSubgraphErdosProblem1018Wanted
