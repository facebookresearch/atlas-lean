/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.PathwidthDefs
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKMemNP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Pathwidth of planar graphs of maximum degree three belongs to NP

`pathwidthPlanarMaxDegreeThree_mem_NP` proves NP membership for the decision problem
`pathwidthPlanarMaxDegreeThreeDec`. The verifier checks the edge list and the positive
width bound in `WellFormed`. It checks the degree bound by comparing four neighbors
and certifies planarity with three rankings. For each edge, every other active vertex
must rank above both endpoints in some coordinate.

Each active vertex also receives an interval and a slot. Adjacent vertices have
overlapping intervals, and intersecting intervals of distinct vertices use different
slots. This bounds the bag sizes. Isolated vertices can be added in singleton bags,
so the certificate needs only quadratically many bits even for a binary vertex count.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthPlanarMaxDegreeThree

open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
  (PathwidthChordalGraphsInstance Graph)

open Classical in
/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n`, the
graph is planar with every vertex degree at most `3`, and `0 < K`. -/
def WellFormed (i : PathwidthChordalGraphsInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    (Graph i).IsPlanar ∧ (∀ v, (Graph i).degree v ≤ 3) ∧ 0 < i.2.2

open Classical in
/-- PATHWIDTH OF PLANAR GRAPHS OF MAXIMUM DEGREE 3 as a decision problem over bitstrings. -/
noncomputable def pathwidthPlanarMaxDegreeThreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := PathwidthChordalGraphsInstance) x with
  | some i => decide (WellFormed i ∧ PathwidthChordalGraphs.PathwidthChordalGraphsFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PathwidthPlanarMaxDegreeThree

end

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthPlanarMaxDegreeThree

open SimpleGraph MetaMathlibExt.FiveColor Finset

/-! ### Boundary order from ray counts -/

section
variable {V : Type} {G : SimpleGraph V} (D : Drawing G)

private noncomputable def ray (a b c : V) : ℤ := rayEdge D a b (D.x c) (D.y c)
private noncomputable def leftBit (a b : V) : ℤ := tick (D.x a < D.x b)

private lemma flipX {a b : V} (h : a ≠ b) : leftBit D a b + leftBit D b a = 1 := by
  rcases lt_or_gt_of_ne (D.xinj.ne h : D.x _ ≠ D.x _) with l | l <;>
    simp [leftBit, tick, l, l.not_gt]

private lemma reciprocity {a b c d : V} (e : G.Adj a b) (f : G.Adj c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    ray D a b d - ray D a b c = ray D c d b - ray D c d a +
      (leftBit D c a - leftBit D d a) - (leftBit D c b - leftBit D d b) := by
  have aux (u v : V) (g : G.Adj u v) (au : a ≠ u) (av : a ≠ v)
      (bu : b ≠ u) (bv : b ≠ v) (h : D.x u < D.x v) :
      ray D a b v - ray D a b u = ray D u v b - ray D u v a +
        (leftBit D u a - leftBit D v a) - (leftBit D u b - leftBit D v b) := by
    have sep (z : ℝ) (hu : D.x u ≤ z) (hv : z ≤ D.x v) (hz : Span D a b z) :
        D.height u v z ≠ D.height a b z := by
      intro he
      have neq : ({a, b} : Set V) ≠ {u, v} := by
        intro eq
        have : a ∈ ({u, v} : Set V) := eq ▸ Set.mem_insert _ _
        simp [au, av] at this
      obtain ⟨w, hw, hw', -⟩ := shared_of_equal D e g neq hz
        (by simpa [Span, h.le] using And.intro hu hv) he.symm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
      grind
    have key (x : V) (xu : x ≠ u) (xv : x ≠ v) (hx : x = a ∨ x = b) :
        cut D u v (D.x u) (D.x v) x = leftBit D u x - leftBit D v x - ray D u v x := by
      have ne := D.xinj.ne xv
      have nu := D.xinj.ne xu
      unfold ray rayEdge cut leftBit
      rcases lt_or_gt_of_ne nu with l | l
      · have k := l.trans h
        simp [tick, l.not_ge, k.not_ge, l.not_gt, k.not_gt]
      rcases lt_or_gt_of_ne ne with k | k
      · have hn : D.height u v (D.x x) ≠ D.y x := by
          rcases hx with hx | hy
          · subst x
            simpa using sep _ l.le k.le (by simp [Span])
          · subst x
            simpa [D.height_right e.ne] using sep _ l.le k.le (by simp [Span])
        rcases lt_or_gt_of_ne hn with m | m <;>
          simp [tick, l, l.le, k.not_ge, k.le, k.not_gt, m, m.not_gt]
      · simp [tick, k.not_ge, k, k.le, l, l.le]
    have r := edge_diff D e.ne h.le sep
    rw [D.height_right g.ne, D.height_left, key a au av (.inl rfl), key b bu bv (.inr rfl)] at r
    unfold ray at *
    omega
  rcases lt_or_gt_of_ne (D.xinj.ne f.ne) with l | l
  · exact aux c d f ac ad bc bd l
  have r := aux d c f.symm ad ac bd bc l
  unfold ray at *
  rw [rayEdge_rev D f.ne, rayEdge_rev D f.ne] at r
  omega

private def prior (P : V → V → ℤ) (a b : V) : Prop :=
  (P a b - P b a - leftBit D a b) % 2 = 1

variable {D} {P : V → V → ℤ} {S B : Finset V}

private lemma opposite {a b : V} (h : a ≠ b) :
    prior D P a b ↔ ¬ prior D P b a := by
  have := flipX D h
  unfold prior
  omega

private lemma irref (a : V) : ¬ prior D P a a := by simp [prior, leftBit, tick]

-- Each exposed vertex has a potential on the remaining vertices. Its differences give the
-- ray counts on edges avoiding that vertex.
private structure Rim (D : Drawing G) (S B : Finset V) (P : V → V → ℤ) : Prop where
  sub : B ⊆ S
  outside : ∀ v ∈ B, (∃ p ∉ S, G.Adj v p) ∨
    ((∀ a ∈ S, D.x v ≤ D.x a) ∧ ∀ a, P v a = 0)
  pot : ∀ v ∈ B, ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → v ≠ a → v ≠ b →
    ray D a b v = P v b - P v a
  chain : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, prior D P a b → prior D P b c → prior D P a c

private lemma noCross (H : Rim D S B P) {a b c d : V}
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (ab : prior D P a b) (bc : prior D P b c) (cd : prior D P c d)
    (e : G.Adj a c) (f : G.Adj b d) : False := by
  have ad := H.chain a ha b hb d hd ab (H.chain b hb c hc d hd bc cd)
  have n₁ : a ≠ b := by rintro rfl; exact irref _ ab
  have n₂ : a ≠ d := by rintro rfl; exact irref _ ad
  have n₃ : b ≠ c := by rintro rfl; exact irref _ bc
  have n₄ : c ≠ d := by rintro rfl; exact irref _ cd
  have h := reciprocity D e f n₁ n₂ n₃.symm n₄
  rw [H.pot d hd a (H.sub ha) c (H.sub hc) e n₂.symm n₄.symm,
    H.pot b hb a (H.sub ha) c (H.sub hc) e n₁.symm n₃,
    H.pot c hc b (H.sub hb) d (H.sub hd) f n₃.symm n₄,
    H.pot a ha b (H.sub hb) d (H.sub hd) f n₁ n₂] at h
  have := flipX D n₁
  have := flipX D n₂
  have := flipX D n₄
  unfold prior at ab bc cd ad
  omega

private lemma trich (a b : V) : a = b ∨ prior D P a b ∨ prior D P b a := by
  by_cases h : a = b
  · exact .inl h
  rw [opposite h]
  tauto


-- Inside a chord, a vertex can only see boundary vertices in the closed interval of
-- that chord. Descend into a shortest chord that skips a boundary vertex.
private lemma ear (H : Rim D S B P) (hB : B.Nonempty) :
    ∃ u ∈ B, ∀ v ∈ B, G.Adj u v → ∀ w ∈ B,
      ¬ (prior D P u w ∧ prior D P w v) ∧ ¬ (prior D P v w ∧ prior D P w u) := by
  classical
  let r := prior D P
  let gap (a b : V) := B.filter fun x => r a x ∧ r x b
  let chords := (B ×ˢ B).filter fun p => G.Adj p.1 p.2 ∧ (gap p.1 p.2).Nonempty
  have aux (a b : V) (ha : a ∈ B) (hb : b ∈ B) (e : G.Adj a b)
      (w : V) (hw : w ∈ B) (aw : r a w) (wb : r w b) : (a, b) ∈ chords :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, e, w, mem_filter.mpr ⟨hw, aw, wb⟩⟩
  by_cases hc : chords.Nonempty
  · obtain ⟨⟨a,b⟩, h, least⟩ := exists_min_image chords (fun p => (gap p.1 p.2).card) hc
    obtain ⟨hab, e, u, hu⟩ := mem_filter.mp h
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨hub, au, ub⟩ := mem_filter.mp hu
    refine ⟨u, hub, fun v hv f w hw => ?_⟩
    have av : v = a ∨ r a v := by
      rcases trich (D := D) (P := P) v a with l | l | l
      · exact .inl l
      · exact (noCross H hv ha hub hb l au ub f.symm e).elim
      · exact .inr l
    have vb : v = b ∨ r v b := by
      rcases trich (D := D) (P := P) v b with l | l | l
      · exact .inl l
      · exact .inr l
      · exact (noCross H ha hub hb hv au ub l e f).elim
    have tr := H.chain
    constructor
    · rintro ⟨l, k⟩
      apply (least (u, v) (aux _ _ hub hv f _ hw l k)).not_gt
      apply card_lt_card
      refine ⟨fun z hz => ?_, fun hs => irref u (mem_filter.mp (hs hu)).2.1⟩
      obtain ⟨hz', uz, zv⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨hz', tr _ ha _ hub _ hz' au uz, ?_⟩
      rcases vb with rfl | vb
      · exact zv
      exact tr _ hz' _ hv _ hb zv vb
    · rintro ⟨l, k⟩
      apply (least (v, u) (aux _ _ hv hub f.symm _ hw l k)).not_gt
      apply card_lt_card
      refine ⟨fun z hz => ?_, fun hs => irref u (mem_filter.mp (hs hu)).2.2⟩
      obtain ⟨hz', vz, zu⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨hz', ?_, tr _ hz' _ hub _ hb zu ub⟩
      rcases av with rfl | av
      · exact vz
      exact tr _ ha _ hv _ hz' av vz
  obtain ⟨u, hu⟩ := hB
  exact ⟨u, hu, fun v hv e w hw =>
    ⟨fun h => hc ⟨_, aux _ _ hu hv e w hw h.1 h.2⟩,
     fun h => hc ⟨_, aux _ _ hv hu e.symm w hw h.1 h.2⟩⟩⟩

-- At the beginning of a component the leftmost vertex has zero potential.
private lemma firstOrder {u a b : V} (ha : G.Adj u a) (hb : G.Adj u b)
    (xa : D.x u < D.x a) (xb : D.x u < D.x b)
    {Q : V → V → ℤ}
    (qa : Q a b = ray D u a b - leftBit D u b + leftBit D a b)
    (qb : Q b a = ray D u b a - leftBit D u a + leftBit D b a) :
    prior D Q a b ↔ D.slope u a < D.slope u b := by
  have go (v w : V) (e : G.Adj u v) (xv : D.x u < D.x v) (xw : D.x u < D.x w)
      (h : D.x v < D.x w)
      (qv : Q v w = ray D u v w - leftBit D u w + leftBit D v w)
      (qw : Q w v = ray D u w v - leftBit D u v + leftBit D w v) :
      prior D Q v w ↔ D.slope u v < D.slope u w := by
    have he := D.height_lt_iff_slope (b := v) (c := w) xv
    rw [D.height_right e.ne] at he
    rw [prior, qv, qw]
    by_cases l : D.slope u v < D.slope u w <;>
      simp [ray, rayEdge, leftBit, tick, xv, xw, xv.le, xw.le, h, h.le, h.not_ge, h.not_gt, he, l]
  by_cases h : a = b
  · subst a
    simp [irref]
  rcases lt_or_gt_of_ne (D.xinj.ne h) with l | l
  · exact go a b ha xa xb l qa qb
  rw [opposite h, go b a hb xb xa l qb qa, not_lt, le_iff_lt_or_eq,
    or_iff_left (D.slope_ne ha hb xa xb h)]

-- The old vertices retain their order. Every newly exposed vertex occupies the old slot of u.
private def Three (G : SimpleGraph V) : Prop :=
  ∀ u a b c d, G.Adj u a → G.Adj u b → G.Adj u c → G.Adj u d →
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d

private lemma step [DecidableEq V] (H : Rim D S B P) (deg : Three G) {u : V} (hu : u ∈ B) :
    ∃ C Q, Rim D (S.erase u) C Q ∧
      (∀ a ∈ S.erase u, G.Adj u a → a ∈ C) ∧
      (∀ a ∈ B, a ≠ u → a ∈ C) ∧
      (∀ a ∈ C, ∀ b ∈ B, b ≠ u → a ≠ b →
        (prior D Q a b ↔ if a ∈ B then prior D P a b else prior D P u b)) := by
  classical
  let C := (S.erase u).filter fun a => a ∈ B ∨ G.Adj u a
  let Q (a b : V) := if a ∈ B then P a b else
    P u b + ray D u a b - leftBit D u b + leftBit D a b
  have old (a : V) (ha : a ∈ B) (n : a ≠ u) : a ∈ C :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨n, H.sub ha⟩, .inl ha⟩
  have sub : C ⊆ S.erase u := filter_subset _ _
  have adj (a : V) (ha : a ∈ C) (na : a ∉ B) := (mem_filter.mp ha).2.resolve_left na
  have info (a : V) (ha : a ∈ C) := mem_erase.mp (sub ha)
  have cmp (a : V) (ha : a ∈ C) (b : V) (hb : b ∈ B) (nb : b ≠ u) (ab : a ≠ b) :
      prior D Q a b ↔ if a ∈ B then prior D P a b else prior D P u b := by
    by_cases h : a ∈ B
    · simp only [prior, Q, ite_eq_left h, ite_eq_left hb]
    have k := H.pot b hb u (H.sub hu) a (info a ha).2 (adj a ha h) nb ab.symm
    simp only [prior, Q, ite_eq_right h, ite_eq_left hb]
    omega
  refine ⟨C, Q, ⟨sub, ?_, ?_, ?_⟩, fun a h e => mem_filter.mpr ⟨h, .inr e⟩, old, cmp⟩
  · intro a ha
    by_cases h : a ∈ B
    · rcases H.outside a h with ⟨p, hp, e⟩ | ⟨m, z⟩
      · exact .inl ⟨p, fun l => hp (mem_of_mem_erase l), e⟩
      exact .inr ⟨fun v hv => m v (mem_of_mem_erase hv), by simp [Q, h, z]⟩
    exact .inl ⟨u, notMem_erase _ _, (adj _ ha h).symm⟩
  · intro v hv a ha b hb e va vb
    obtain ⟨au, as'⟩ := mem_erase.mp ha
    obtain ⟨bu, bs⟩ := mem_erase.mp hb
    by_cases h : v ∈ B
    · simpa only [Q, ite_eq_left h] using H.pot v h a as' b bs e va vb
    have := reciprocity D e (adj _ hv h) au va.symm bu vb.symm
    have := H.pot u hu a as' b bs e au.symm bu.symm
    simp only [Q, ite_eq_right h]
    omega
  · intro a ha b hb c hc ab bc
    have nab : a ≠ b := by rintro rfl; exact irref _ ab
    have nbc : b ≠ c := by rintro rfl; exact irref _ bc
    have nac : a ≠ c := by rintro rfl; exact (opposite nab).mp ab bc
    let key (v : V) := if v ∈ B then v else u
    have kb (v : V) : key v ∈ B := by unfold key; split <;> assumption
    have lift (v w : V) (hv : v ∈ C) (hw : w ∈ C) (l : prior D Q v w) :
        (v ∉ B ∧ w ∉ B) ∨ prior D P (key v) (key w) := by
      have n : v ≠ w := by rintro rfl; exact irref _ l
      by_cases t : w ∈ B
      · right
        rw [cmp v hv w t (info w hw).1 n] at l
        by_cases s : v ∈ B <;> simpa only [key, s, t, ite_true, ite_false] using l
      by_cases s : v ∈ B
      · right
        have k := (opposite n).mp l
        rw [cmp w hw v s (info v hv).1 n.symm, ite_eq_right t] at k
        simpa only [key, ite_eq_left s, ite_eq_right t] using
          (opposite (P := P) (D := D) (info v hv).1).mpr k
      exact .inl ⟨s, t⟩
    by_contra bad
    have ca := (opposite nac.symm).mpr bad
    have tr (v w x : V) := H.chain _ (kb v) _ (kb w) _ (kb x)
    rcases lift a b ha hb ab with ⟨na, nb⟩ | i <;>
      rcases lift b c hb hc bc with ⟨nb', nc⟩ | j <;>
      rcases lift c a hc ha ca with ⟨nc', na'⟩ | k
    · have ea := adj a ha na
      have eb := adj b hb nb
      have ec := adj c hc nc
      rcases H.outside u hu with ⟨p, hp, ep⟩ | ⟨m, z⟩
      · have n (v : V) (hv : v ∈ C) : v ≠ p := fun h => hp (h ▸ (info v hv).2)
        exact (deg u a b c p ea eb ec ep).elim nab fun h =>
          h.elim nac fun h => h.elim (n a ha) fun h =>
            h.elim nbc fun h => h.elim (n b hb) (n c hc)
      have order (v w : V) (hv : v ∈ C) (hw : w ∈ C) (nv : v ∉ B) (nw : w ∉ B) :
          prior D Q v w ↔ D.slope u v < D.slope u w := by
        have lt (x : V) (hx : x ∈ C) :=
          (m x (info x hx).2).lt_of_ne (D.xinj.ne (info x hx).1.symm)
        apply firstOrder (adj _ hv nv) (adj _ hw nw) (lt v hv) (lt w hw) <;> simp [Q, nv, nw, z]
      exact ((order c a hc ha nc na).mp ca).not_ge
        (((order a b ha hb na nb).mp ab).trans ((order b c hb hc nb nc).mp bc)).le
    all_goals
      have x := tr a b c
      have y := tr b c a
      have z := tr c a b
      have w := tr a c a
      have p := tr b a b
      have q := tr c b c
      have eq (v : V) (h : v ∉ B) : key v = u := ite_eq_right h
      have i₀ := @irref _ _ D P u
      have i₁ := @irref _ _ D P (key a)
      have i₂ := @irref _ _ D P (key b)
      have i₃ := @irref _ _ D P (key c)
      grind only

private abbrev Triple := ℕ × ℕ × ℕ

private def beats (a b c : Triple) : Prop :=
  (a.1 < c.1 ∧ b.1 < c.1) ∨ (a.2.1 < c.2.1 ∧ b.2.1 < c.2.1) ∨
    (a.2.2 < c.2.2 ∧ b.2.2 < c.2.2)

private def Separated (G : SimpleGraph V) (S : Finset V) (r : V → Triple) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a = b ∨ G.Adj a b → ∀ c ∈ S, c ≠ a → c ≠ b → beats (r a) (r b) (r c)

private structure Ranked (D : Drawing G) (S B : Finset V) (P : V → V → ℤ)
    (r : V → Triple) : Prop where
  sep : Separated G S r
  low : ∀ a ∈ B, ∀ w ∈ S, w ≠ a → (r a).1 < (r w).1 ∨ (r a).2.1 < (r w).2.1
  mono : ∀ a ∈ B, ∀ b ∈ B, prior D P a b →
    (r a).1 < (r b).1 ∧ (r b).2.1 < (r a).2.1

-- Make room for a new coordinate just after a finite set of old coordinates.
private lemma slot (L : Finset V) (x : V → ℕ) :
    ∃ k : ℕ, (∀ a ∈ L, 2 * x a + 2 < k) ∧
      ∀ w, (∀ a ∈ L, x a < x w) → k < 2 * x w + 2 := by
  refine ⟨L.sup (fun a => 2 * x a + 2) + 1, fun a ha => ?_, fun w hw => ?_⟩
  · exact Nat.lt_succ_of_le (le_sup (f := fun a => 2 * x a + 2) ha)
  have h : L.sup (fun a => 2 * x a + 2) ≤ 2 * x w :=
    Finset.sup_le fun a ha => by have := hw a ha; omega
  omega

private lemma reinsert [DecidableEq V] (H : Rim D S B P) {u : V} (hu : u ∈ B)
    (skip : ∀ v ∈ B, G.Adj u v → ∀ w ∈ B,
      ¬ (prior D P u w ∧ prior D P w v) ∧ ¬ (prior D P v w ∧ prior D P w u))
    {C : Finset V} {Q : V → V → ℤ} (J : Rim D (S.erase u) C Q)
    (adj : ∀ a ∈ S.erase u, G.Adj u a → a ∈ C)
    (old : ∀ a ∈ B, a ≠ u → a ∈ C)
    (cmp : ∀ a ∈ C, ∀ b ∈ B, b ≠ u → a ≠ b →
      (prior D Q a b ↔ if a ∈ B then prior D P a b else prior D P u b))
    {r : V → Triple} (T : Ranked D (S.erase u) C Q r) : ∃ s, Ranked D S B P s := by
  classical
  let L := B.filter fun a => prior D P a u
  let R := B.filter fun a => prior D P u a
  let x (a : V) := (r a).1
  let y (a : V) := (r a).2.1
  have left (a : V) (ha : a ∈ L) : a ∈ C ∧ a ≠ u := by
    obtain ⟨h, l⟩ := mem_filter.mp ha
    have n : a ≠ u := by rintro rfl; exact irref _ l
    exact ⟨old _ h n, n⟩
  have right (a : V) (ha : a ∈ R) : a ∈ C ∧ a ≠ u := by
    obtain ⟨h, l⟩ := mem_filter.mp ha
    have n : a ≠ u := by rintro rfl; exact irref _ l
    exact ⟨old _ h n, n⟩
  have cross (a : V) (ha : a ∈ L) (b : V) (hb : b ∈ R) : x a < x b ∧ y b < y a := by
    obtain ⟨aa, au⟩ := mem_filter.mp ha
    obtain ⟨bb, ub⟩ := mem_filter.mp hb
    have ab := H.chain _ aa _ hu _ bb au ub
    apply T.mono a (left _ ha).1 b (right _ hb).1
    rw [cmp _ (left _ ha).1 _ bb (right _ hb).2 (by rintro rfl; exact irref _ ab),
      ite_eq_left aa]
    exact ab
  obtain ⟨i, il, ig⟩ := slot L x
  obtain ⟨j, jl, jg⟩ := slot R y
  let z := S.sup (fun a => (r a).2.2) + 1
  let s (a : V) : Triple :=
    if a = u then (i, j, z) else (2 * x a + 2, 2 * y a + 2, (r a).2.2)
  have su : s u = (i, j, z) := by simp [s]
  have sn (a : V) (h : a ≠ u) :
      s a = (2 * x a + 2, 2 * y a + 2, (r a).2.2) := ite_eq_right h
  have top (a : V) (ha : a ∈ S) : (r a).2.2 < z :=
    Nat.lt_succ_of_le (le_sup (f := fun a => (r a).2.2) ha)
  have low (w : V) (hw : w ∈ S.erase u) : i < 2 * x w + 2 ∨ j < 2 * y w + 2 := by
    by_cases h : ∀ a ∈ L, x a < x w
    · exact .inl (ig w h)
    push Not at h
    obtain ⟨a, ha, wa⟩ := h
    have yw : y a ≤ y w := by
      by_cases n : w = a
      · rw [n]
      exact ((T.low a (left _ ha).1 w hw n).resolve_left (not_lt.mpr wa)).le
    exact .inr (jg w fun b hb => (cross a ha b hb).2.trans_le yw)
  have link (a : V) (ha : a ∈ S.erase u) (e : G.Adj u a)
      (w : V) (hw : w ∈ S.erase u) (wa : w ≠ a) : beats (s u) (s a) (s w) := by
    have ca := adj a ha e
    simp only [beats, su, sn _ (mem_erase.mp ha).1, sn _ (mem_erase.mp hw).1]
    rcases T.low _ ca w hw wa with l | l
    · change x a < x w at l
      refine .inl ⟨ig w fun b hb => ?_, by omega⟩
      obtain ⟨bb, bu⟩ := mem_filter.mp hb
      by_cases n : a = b
      · exact n ▸ l
      have p : ¬ prior D Q a b := by
        rw [cmp a ca b bb (left _ hb).2 n]
        split
        · rename_i h
          exact fun t => (skip a h e b bb).2 ⟨t, bu⟩
        exact (opposite (left _ hb).2).mp bu
      exact (T.mono _ (left _ hb).1 _ ca ((opposite (Ne.symm n)).mpr p)).1.trans l
    · change y a < y w at l
      refine .inr (.inl ⟨jg w fun b hb => ?_, by omega⟩)
      obtain ⟨bb, ub⟩ := mem_filter.mp hb
      by_cases n : a = b
      · exact n ▸ l
      have p : prior D Q a b := by
        rw [cmp a ca b bb (right _ hb).2 n]
        split
        · rename_i h
          exact (opposite n).mpr fun t => (skip a h e b bb).1 ⟨ub, t⟩
        exact ub
      exact (T.mono _ ca _ (right _ hb).1 p).2.trans l
  have mono (a : V) (ha : a ∈ B) (b : V) (hb : b ∈ B) (p : prior D P a b) :
      (s a).1 < (s b).1 ∧ (s b).2.1 < (s a).2.1 := by
    by_cases na : a = u
    · subst a
      have br : b ∈ R := mem_filter.mpr ⟨hb, p⟩
      rw [su, sn b (right _ br).2]
      exact ⟨ig _ fun c hc => (cross c hc b br).1, jl b br⟩
    by_cases nb : b = u
    · subst b
      have al : a ∈ L := mem_filter.mpr ⟨ha, p⟩
      rw [su, sn a na]
      exact ⟨il a al, jg _ fun c hc => (cross a al c hc).2⟩
    have t := T.mono _ (old _ ha na) _ (old _ hb nb)
      ((cmp _ (old _ ha na) _ hb nb (by rintro rfl; exact irref _ p)).mpr (by simpa [ha] using p))
    simp only [sn a na, sn b nb, x, y]
    omega
  refine ⟨s, ?_, ?_, mono⟩
  · intro a ha b hb e w hw wa wb
    by_cases na : a = u
    · subst a
      by_cases nb : b = u
      · subst b
        simp only [beats, su, sn w wa, and_self]
        exact (low w (mem_erase.mpr ⟨wa, hw⟩)).imp_right Or.inl
      exact link b (mem_erase.mpr ⟨nb, hb⟩) (e.resolve_left (Ne.symm nb))
        w (mem_erase.mpr ⟨wa, hw⟩) wb
    by_cases nb : b = u
    · subst b
      have h := link a (mem_erase.mpr ⟨na, ha⟩) (e.resolve_left na).symm
        w (mem_erase.mpr ⟨wb, hw⟩) wa
      simpa only [beats, and_comm] using h
    by_cases nw : w = u
    · subst w
      rw [sn _ na, sn _ nb, su]
      exact .inr (.inr ⟨top _ ha, top _ hb⟩)
    have t := T.sep _ (mem_erase.mpr ⟨na, ha⟩) _ (mem_erase.mpr ⟨nb, hb⟩) e
      _ (mem_erase.mpr ⟨nw, hw⟩) wa wb
    simp only [beats, sn _ na, sn _ nb, sn _ nw, x, y] at t ⊢
    omega
  · intro a ha w hw wa
    by_cases na : a = u
    · subst a
      rw [su, sn _ wa]
      exact low _ (mem_erase.mpr ⟨wa, hw⟩)
    by_cases nw : w = u
    · subst w
      rcases trich (D := D) (P := P) a u with e | l | l
      · contradiction
      · exact .inl (mono a ha u hu l).1
      exact .inr (mono u hu a ha l).2
    have l := T.low _ (old _ ha na) _ (mem_erase.mpr ⟨nw, hw⟩) wa
    simp only [sn _ na, sn _ nw, x, y]
    omega

private lemma rankings (D : Drawing G) (deg : Three G) (S : Finset V) :
    ∀ B P, Rim D S B P → ∃ r, Ranked D S B P r := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have go (C Q) (J : Rim D S C Q) (ne : C.Nonempty) : ∃ r, Ranked D S C Q r := by
      obtain ⟨u, hu, skip⟩ := ear J ne
      obtain ⟨A, W, H, adj, old, cmp⟩ := step J deg hu
      obtain ⟨r, hr⟩ := ih _ (erase_ssubset (J.sub hu)) A W H
      exact reinsert J hu skip H adj old cmp hr
    intro B P H
    by_cases ne : B.Nonempty
    · exact go _ _ H ne
    suffices ∃ r, Separated G S r by
      obtain ⟨r, h⟩ := this
      exact ⟨r, h, fun a ha => (ne ⟨a, ha⟩).elim, fun a ha => (ne ⟨a, ha⟩).elim⟩
    by_cases ns : S.Nonempty
    · obtain ⟨u, hu, m⟩ := exists_min_image S D.x ns
      have j : Rim D S {u} (fun _ _ => 0) := by
        refine ⟨singleton_subset_iff.mpr hu, ?_, ?_, ?_⟩
        · intro a ha
          rw [mem_singleton.mp ha]
          exact .inr ⟨m, fun _ => rfl⟩
        · intro v hv a ha b hb _ va vb
          obtain rfl := mem_singleton.mp hv
          have l := (m a ha).lt_of_ne (D.xinj.ne va)
          have k := (m b hb).lt_of_ne (D.xinj.ne vb)
          simp [ray, rayEdge, tick, l.not_ge, k.not_ge]
        · simp [irref]
      obtain ⟨r, hr⟩ := go _ _ j (singleton_nonempty _)
      exact ⟨r, hr.sep⟩
    exact ⟨fun _ => (0, 0, 0), fun a ha => (ns ⟨a, ha⟩).elim⟩

end

/-! ### Projecting three ranks to the plane

Use powers of four as homogeneous coordinates. In a dependence between two disjoint
edges, the vertex with largest coefficient beats both opposite endpoints in one
coordinate. Even their sum cannot balance its contribution.
-/

section
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {r : V → Triple}

private noncomputable def weight (r : V → Triple) (v : V) (k : ℕ) : ℝ :=
  4 ^ (if k = 0 then (r v).1 else if k = 1 then (r v).2.1 else (r v).2.2)

private lemma posW (r : V → Triple) (v : V) (k : ℕ) : 0 < weight r v k := by
  unfold weight
  positivity

private lemma gapW {a b c : V} (h : beats (r a) (r b) (r c)) :
    ∃ k, weight r a k + weight r b k < weight r c k := by
  have big (i j k : ℕ) (l : i < k) (m : j < k) : (4 : ℝ) ^ i + 4 ^ j < 4 ^ k := by
    have p : (4 : ℝ) ^ (i+1) ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) l
    have q : (4 : ℝ) ^ (j+1) ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) m
    rw [pow_succ] at p q
    linarith [show (0 : ℝ) < 4 ^ k by positivity]
  rcases h with h | h | h
  · exact ⟨0, big _ _ _ h.1 h.2⟩
  · exact ⟨1, big _ _ _ h.1 h.2⟩
  exact ⟨2, big _ _ _ h.1 h.2⟩

private noncomputable def total (r : V → Triple) (v : V) :=
  weight r v 0 + weight r v 1 + weight r v 2

private lemma posT (r : V → Triple) (v : V) : 0 < total r v :=
  add_pos (add_pos (posW ..) (posW ..)) (posW ..)

private noncomputable def proj (r : V → Triple) (v : V) :=
  (weight r v 0 / total r v, weight r v 1 / total r v)

private def blend (r : V → Triple) (a b : V) (p : ℝ × ℝ) (i j : ℝ) : Prop :=
  0 ≤ i ∧ 0 ≤ j ∧ 0 < i + j ∧
    ∀ k, i * weight r a k + j * weight r b k =
      if k = 0 then p.1 else if k = 1 then p.2 else 1 - p.1 - p.2

private lemma blend.swap {a b : V} {p : ℝ × ℝ} {i j : ℝ} (h : blend r a b p i j) :
    blend r b a p j i := by
  exact ⟨h.2.1, h.1, add_comm i j ▸ h.2.2.1, fun k => (add_comm ..).trans (h.2.2.2 k)⟩

private lemma liftSeg {a b : V} {p : ℝ × ℝ} (h : p ∈ Segment (proj r a) (proj r b)) :
    ∃ i j, blend r a b p i j := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  have ha := posT r a
  have hb := posT r b
  have hi := div_nonneg (sub_nonneg.mpr ht') ha.le
  have hj := div_nonneg ht hb.le
  refine ⟨(1 - t) / total r a, t / total r b, hi, hj, ?_, ?_⟩
  · rcases ht.eq_or_lt with l | l
    · subst t
      simp [ha]
    exact add_pos_of_nonneg_of_pos hi (div_pos l hb)
  simp only [proj] at hx hy
  have eq (k : ℕ) :
      (1 - t) / total r a * weight r a k + t / total r b * weight r b k =
      weight r a k / total r a + t * (weight r b k / total r b - weight r a k / total r a) := by
    ring
  rintro (_ | _ | k)
  · exact (eq 0).trans hx.symm
  · exact (eq 1).trans hy.symm
  have sum (v : V) :
      weight r v 0 / total r v + weight r v 1 / total r v + weight r v 2 / total r v = 1 := by
    rw [← add_div, ← add_div]
    exact div_self (posT r v).ne'
  change (1 - t) / total r a * weight r a 2 + t / total r b * weight r b 2 = 1 - p.1 - p.2
  rw [eq, hx, hy]
  linear_combination (1 - t) * sum a + t * sum b

private def Side (G : SimpleGraph V) (S : Finset V) (a b : V) :=
  a ∈ S ∧ b ∈ S ∧ (a = b ∨ G.Adj a b)

private lemma shared (h : Separated G S r) {a b c d : V}
    (ab : Side G S a b) (cd : Side G S c d)
    {i j m n : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (pos : 0 < i + j + m + n)
    (e : ∀ k, i * weight r a k + j * weight r b k = m * weight r c k + n * weight r d k) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra! bad
  obtain ⟨ac, ad, bc, bd⟩ := bad
  let M := max (max i j) (max m n)
  have im : i ≤ M := (le_max_left ..).trans (le_max_left ..)
  have jm : j ≤ M := (le_max_right ..).trans (le_max_left ..)
  have mm : m ≤ M := (le_max_left ..).trans (le_max_right ..)
  have nm : n ≤ M := (le_max_right ..).trans (le_max_right ..)
  have hp : 0 < M := by linarith
  have small (u v w : V) (s : Side G S u v) (hw : w ∈ S) (wu : w ≠ u) (wv : w ≠ v)
      (x y : ℝ) (hx : x ≤ M) (hy : y ≤ M) :
      ∃ k, x * weight r u k + y * weight r v k < M * weight r w k := by
    obtain ⟨k, l⟩ := gapW (h u s.1 v s.2.1 s.2.2 w hw wu wv)
    refine ⟨k, lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right hx (posW r u k).le)
      (mul_le_mul_of_nonneg_right hy (posW r v k).le)) ?_⟩
    rw [← mul_add]
    exact mul_lt_mul_of_pos_left l hp
  rcases max_choice (max i j) (max m n) with l | l
  · rcases max_choice i j with t | t
    · obtain ⟨k, hk⟩ := small c d a cd ab.1 ac ad m n mm nm
      rw [← e, show M = i from l.trans t] at hk
      exact (not_lt.mpr (le_add_of_nonneg_right (mul_nonneg hj (posW r b k).le))) hk
    obtain ⟨k, hk⟩ := small c d b cd ab.2.1 bc bd m n mm nm
    rw [← e, show M = j from l.trans t] at hk
    exact (not_lt.mpr (le_add_of_nonneg_left (mul_nonneg hi (posW r a k).le))) hk
  rcases max_choice m n with t | t
  · obtain ⟨k, hk⟩ := small a b c ab cd.1 ac.symm bc.symm i j im jm
    rw [e, show M = m from l.trans t] at hk
    exact (not_lt.mpr (le_add_of_nonneg_right (mul_nonneg hn (posW r d k).le))) hk
  obtain ⟨k, hk⟩ := small a b d ab cd.2.1 ad.symm bd.symm i j im jm
  rw [e, show M = n from l.trans t] at hk
  exact (not_lt.mpr (le_add_of_nonneg_left (mul_nonneg hm (posW r c k).le))) hk

private lemma onlyTip (h : Separated G S r) {a b d : V}
    (ab : Side G S a b) (hd : d ∈ S) (ad : a ≠ d) (bd : b ≠ d)
    {i j m n : ℝ} {p : ℝ × ℝ} (e : blend r a b p i j) (f : blend r a d p m n)
    (le : m ≤ i) : p = proj r a := by
  have z : n = 0 := by
    by_contra nz
    have eq (k) : (i - m) * weight r a k + j * weight r b k =
        n * weight r d k + 0 * weight r d k := by
      linear_combination e.2.2.2 k - f.2.2.2 k
    have bad := shared h ab ⟨hd, hd, .inl rfl⟩ (sub_nonneg.mpr le) e.2.1 f.2.1
      le_rfl (by linarith [e.2.1, f.2.1.lt_of_ne (Ne.symm nz)]) eq
    simp [ad, bd] at bad
  have hx := f.2.2.2 0
  have hy := f.2.2.2 1
  have hz := f.2.2.2 2
  norm_num [z] at hx hy hz
  have key : m = 1 / total r a := by
    apply (eq_div_iff (posT r a).ne').mpr
    unfold total
    linear_combination hx + hy + hz
  rw [key, one_div, inv_mul_eq_div] at hx hy
  exact Prod.ext hx.symm hy.symm

private lemma meetTip (h : Separated G S r) {a b c d : V}
    (ab : Side G S a b) (cd : Side G S c d) (e : G.Adj a b) (f : G.Adj c d)
    (ne : ({a, b} : Set V) ≠ {c, d})
    {p : ℝ × ℝ} (hp : p ∈ Segment (proj r a) (proj r b))
    (hq : p ∈ Segment (proj r c) (proj r d)) :
    ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ p = proj r v := by
  obtain ⟨i, j, l⟩ := liftSeg hp
  obtain ⟨m, n, k⟩ := liftSeg hq
  have common := shared h ab cd l.1 l.2.1 k.1 k.2.1
    (by linarith [l.2.2.1, k.2.2.1]) (fun t => (l.2.2.2 t).trans (k.2.2.2 t).symm)
  have same {u v w : V} (uv : Side G S u v) (uw : Side G S u w)
      (nu : u ≠ v) (nv : u ≠ w) (nw : v ≠ w)
      {x y z t : ℝ} (l : blend r u v p x y) (k : blend r u w p z t) : p = proj r u := by
    rcases le_total z x with q | q
    · exact onlyTip h uv uw.2.1 nv nw l k q
    exact onlyTip h uw uv.2.1 nu nw.symm k l q
  have ba : Side G S b a := ⟨ab.2.1, ab.1, .inr e.symm⟩
  have dc : Side G S d c := ⟨cd.2.1, cd.1, .inr f.symm⟩
  rcases common with rfl | rfl | rfl | rfl
  · exact ⟨_, .inl rfl, .inl rfl, same ab cd e.ne f.ne (by rintro rfl; contradiction) l k⟩
  · exact ⟨_, .inl rfl, .inr rfl, same ab dc e.ne f.symm.ne
      (by rintro rfl; exact ne (Set.pair_comm ..)) l k.swap⟩
  · exact ⟨_, .inr rfl, .inl rfl, same ba cd e.symm.ne f.ne
      (by rintro rfl; exact ne (Set.pair_comm ..)) l.swap k⟩
  exact ⟨_, .inr rfl, .inr rfl, same ba dc e.symm.ne f.symm.ne
    (by rintro rfl; contradiction) l.swap k.swap⟩

private lemma planar {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {r : Fin n → Triple} (h : Separated G S r)
    (active : ∀ a b, G.Adj a b → a ∈ S) : G.IsPlanar := by
  classical
  let f (a : Fin n) : ℝ × ℝ := if a ∈ S then proj r a else (-(a.val : ℝ), 0)
  have eq (a) (ha : a ∈ S) : f a = proj r a := ite_eq_left ha
  have pos (a) : 0 < (f a).2 ↔ a ∈ S := by
    by_cases ha : a ∈ S
    · exact iff_of_true (by rw [eq _ ha]; exact div_pos (posW ..) (posT ..)) ha
    simp [f, ha]
  have inj : Function.Injective f := by
    intro a b e
    have t := (pos a).symm.trans ((by rw [e] : 0 < (f a).2 ↔ 0 < (f b).2).trans (pos b))
    by_cases ha : a ∈ S
    · have hb := t.mp ha
      rw [eq _ ha, eq _ hb] at e
      have mem (v : Fin n) : proj r v ∈ Segment (proj r v) (proj r v) :=
        ⟨0, le_rfl, zero_le_one, by simp, by simp⟩
      obtain ⟨i, j, l⟩ := liftSeg (mem a)
      obtain ⟨m, q, k⟩ := liftSeg (mem b)
      rw [e] at l
      have c := shared h ⟨ha, ha, .inl rfl⟩ ⟨hb, hb, .inl rfl⟩ l.1 l.2.1 k.1 k.2.1
        (by linarith [l.2.2.1, k.2.2.1]) (fun s => (l.2.2.2 s).trans (k.2.2.2 s).symm)
      simpa using c
    have hb := mt t.mpr ha
    simpa [f, ha, hb, Fin.val_inj] using e
  refine .inr ⟨f, inj, fun _ _ e => inj.ne e.ne, ?_⟩
  intro a b c d e g ne p hp
  have ha := active _ _ e
  have hb := active _ _ e.symm
  have hc := active _ _ g
  have hd := active _ _ g.symm
  rw [eq _ ha, eq _ hb, eq _ hc, eq _ hd] at hp ⊢
  obtain ⟨v, u, w, rfl⟩ := meetTip h ⟨ha, hb, .inr e⟩ ⟨hc, hd, .inr g⟩ e g ne hp.1 hp.2
  exact ⟨u.imp (congrArg _) (congrArg _), w.imp (congrArg _) (congrArg _)⟩

end

/-! ### Compressing the drawing and the intervals -/

open PathwidthChordalGraphs (Graph PathwidthChordalGraphsInstance PathwidthChordalGraphsFeasible)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MinimumKConnectedSubgraphFixedK (Bits fieldId fieldConst rawPair)
open MinimumKConnectedSubgraphFixedK renaming Field → Reads, Test → Checks

private abbrev Input := PathwidthChordalGraphsInstance

open Classical in
private lemma degreeTest {n : ℕ} (G : SimpleGraph (Fin n)) :
    Three G ↔ ∀ v, G.degree v ≤ 3 := by
  simp only [← card_neighborFinset_eq_degree, ← not_lt, three_lt_card, mem_neighborFinset]
  unfold Three
  push Not
  grind

private def number {V : Type} (s : Finset V) (f : V → ℕ) (x : ℕ) :=
  (s.filter fun v => f v ≤ x).card

private lemma number_le {V : Type} (s : Finset V) (f : V → ℕ) (x : ℕ) :
    number s f x ≤ s.card := card_filter_le ..

private lemma number_mono {V : Type} (s : Finset V) (f : V → ℕ) :
    Monotone (number s f) :=
  fun _ _ h => card_le_card (fun _ ha => mem_filter.mpr
    ⟨(mem_filter.mp ha).1, le_trans (mem_filter.mp ha).2 h⟩)

private lemma number_lt {V : Type} {s : Finset V} (f : V → ℕ) {x : ℕ} {v : V}
    (hv : v ∈ s) (h : x < f v) : number s f x < number s f (f v) := by
  refine card_lt_card ⟨fun _ ha => mem_filter.mpr
    ⟨(mem_filter.mp ha).1, le_trans (mem_filter.mp ha).2 h.le⟩, fun sub => ?_⟩
  exact h.not_ge (mem_filter.mp (sub (mem_filter.mpr ⟨hv, le_rfl⟩))).2

private def small (m : ℕ) (a : Triple) := a.1 ≤ m ∧ a.2.1 ≤ m ∧ a.2.2 ≤ m

private lemma shortDrawing {n : ℕ} {G : SimpleGraph (Fin n)} (hp : G.IsPlanar)
    (hd : Three G) (s : Finset (Fin n)) :
    ∃ r, Separated G s r ∧ ∀ v, small s.card (r v) := by
  by_cases hs : s.Nonempty
  · have : Nonempty (Fin n) := ⟨hs.choose⟩
    obtain ⟨D⟩ := drawing_of_planar hp
    obtain ⟨r, hr⟩ := rankings D hd s ∅ (fun _ _ => 0) (by
      refine ⟨empty_subset _, ?_, ?_, ?_⟩ <;> simp)
    let col (f : Triple → ℕ) (v : Fin n) := number s (fun w => f (r w)) (f (r v))
    refine ⟨fun v => (col Prod.fst v, col (fun t => t.2.1) v, col (fun t => t.2.2) v),
      ?_, fun _ => ⟨number_le .., number_le .., number_le ..⟩⟩
    intro a ha b hb e c hc ca cb
    have inc (f : Triple → ℕ) (u) (h : f (r u) < f (r c)) : col f u < col f c :=
      number_lt (fun w => f (r w)) hc h
    rcases hr.sep a ha b hb e c hc ca cb with h | h | h
    · exact .inl ⟨inc Prod.fst a h.1, inc Prod.fst b h.2⟩
    · exact .inr (.inl ⟨inc (·.2.1) a h.1, inc (·.2.1) b h.2⟩)
    exact .inr (.inr ⟨inc (·.2.2) a h.1, inc (·.2.2) b h.2⟩)
  exact ⟨fun _ => (0, 0, 0), fun a ha => (hs ⟨a, ha⟩).elim, by simp [small]⟩

-- At the latest start, every earlier interval that overlaps it uses a slot in this bag.
private lemma assign {n m K : ℕ} (X : Fin m → Finset (Fin n)) (l : Fin n → Fin m)
    (starts : ∀ v, v ∈ X (l v)) (bound : ∀ t, (X t).card ≤ K + 1)
    (s : Finset (Fin n)) :
    ∃ f : Fin n → ℕ, (∀ v, f v ≤ K ∧ f v ≤ n) ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → l a ≤ l b → a ∈ X (l b) → f a ≠ f b := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨v, hv, last⟩ := exists_max_image s l h
      obtain ⟨f, hf, diff⟩ := ih _ (erase_ssubset hv)
      let used := ((X (l v)).erase v).image f
      have len : used.card < (X (l v)).card :=
        lt_of_le_of_lt card_image_le (card_lt_card (erase_ssubset (starts v)))
      have free : ∃ k ∈ range (X (l v)).card, k ∉ used := by
        by_contra! H
        exact len.not_ge (by simpa using card_le_card (show range _ ⊆ used from H))
      obtain ⟨k, hk, fresh⟩ := free
      have size := mem_range.mp hk
      have N : (X (l v)).card ≤ n := by simpa using card_le_univ (X (l v))
      have B := bound (l v)
      have other (a) (ha : a ≠ v) (mem : a ∈ X (l v)) : f a ≠ k :=
        fun e => fresh (mem_image.mpr ⟨a, mem_erase.mpr ⟨ha, mem⟩, e⟩)
      refine ⟨fun a => if a = v then k else f a, fun a => ?_, ?_⟩
      · by_cases ha : a = v
        · simp only [ha, ite_true]
          omega
        simpa [ha] using hf a
      intro a ha b hb ab le mem
      by_cases av : a = v
      · subst a
        have eq := le_antisymm le (last b hb)
        simp only [ite_true, ite_eq_right ab.symm]
        exact (other b ab.symm (eq.symm ▸ starts b)).symm
      by_cases bv : b = v
      · subst b
        simpa [av] using other a av mem
      simpa [av, bv] using diff a (mem_erase.mpr ⟨av, ha⟩) b (mem_erase.mpr ⟨bv, hb⟩) ab le mem
    exact ⟨fun _ => 0, by simp, fun a ha => (h ⟨a, ha⟩).elim⟩

private def overlap (a b : Triple) := a.1 ≤ b.2.1 ∧ b.1 ≤ a.2.1

private def Intervals {n : ℕ} (G : SimpleGraph (Fin n)) (K : ℕ) (s : Finset (Fin n))
    (p : Fin n → Triple) : Prop :=
  (∀ a ∈ s, (p a).1 ≤ (p a).2.1 ∧ (p a).2.2 ≤ K) ∧
  (∀ a ∈ s, ∀ b ∈ s, G.Adj a b → overlap (p a) (p b)) ∧
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → overlap (p a) (p b) → (p a).2.2 ≠ (p b).2.2

private lemma shortIntervals {i : Input} (hf : PathwidthChordalGraphsFeasible i)
    (s : Finset (Fin i.1)) :
    ∃ p, Intervals (Graph i) i.2.2 s p ∧ ∀ v, small i.1 (p v) := by
  classical
  obtain ⟨m, X, ⟨cover, edge, run⟩, bound⟩ := hf
  let T (v) := univ.filter fun t => v ∈ X t
  have ne (v) : (T v).Nonempty := by simpa [T, Finset.Nonempty] using cover v
  let l (v) := (T v).min' (ne v)
  let r (v) := (T v).max' (ne v)
  have start (v) : v ∈ X (l v) := (mem_filter.mp (min'_mem (T v) (ne v))).2
  have finish (v) : v ∈ X (r v) := (mem_filter.mp (max'_mem (T v) (ne v))).2
  have span (v t) (h : v ∈ X t) : l v ≤ t ∧ t ≤ r v := by
    have ht : t ∈ T v := mem_filter.mpr ⟨mem_univ _, h⟩
    exact ⟨min'_le _ _ ht, le_max' _ _ ht⟩
  obtain ⟨f, size, diff⟩ := assign X l start bound s
  let g (v) := (l v).val
  let time (t : Fin m) := number s g t.val
  have mono : Monotone time := fun _ _ h => number_mono s g h
  have len (t) : time t ≤ i.1 := (number_le ..).trans (by simpa using card_le_univ s)
  let p (v) : Triple := (time (l v), time (r v), f v)
  refine ⟨p, ⟨fun v _ => ⟨mono (span v _ (start v)).2, (size v).1⟩, ?_, ?_⟩,
    fun v => ⟨len _, len _, (size v).2⟩⟩
  · intro a _ b _ h
    obtain ⟨t, ha, hb⟩ := edge _ _ h
    exact ⟨mono ((span a t ha).1.trans (span b t hb).2),
      mono ((span b t hb).1.trans (span a t ha).2)⟩
  have aux (a) (ha : a ∈ s) (b) (hb : b ∈ s) (ab : a ≠ b) (le : l a ≤ l b)
      (h : time (l b) ≤ time (r a)) : f a ≠ f b := by
    have right : l b ≤ r a := le_of_not_gt fun e => h.not_gt (number_lt g hb e)
    exact diff a ha b hb ab le (run a _ _ _ le right (start a) (finish a))
  intro a ha b hb ab ov
  rcases le_total (l a) (l b) with le | le
  · exact aux a ha b hb ab le ov.2
  exact (aux b hb a ha ab.symm le ov.1).symm


private lemma recover {i : Input} {s : Finset (Fin i.1)} {p : Fin i.1 → Triple}
    (ok : Intervals (Graph i) i.2.2 s p) (act : ∀ a b, (Graph i).Adj a b → a ∈ s) :
    PathwidthChordalGraphsFeasible i := by
  classical
  let l (a : Fin i.1) := if a ∈ s then i.1 + (p a).1 else a.val
  let r (a : Fin i.1) := if a ∈ s then i.1 + (p a).2.1 else a.val
  have span (a) : l a ≤ r a := by
    by_cases ha : a ∈ s
    · simpa [l, r, ha] using (ok.1 a ha).1
    simp [l, r, ha]
  let m := univ.sup l + 1
  let pos (a) : Fin m := ⟨l a, Nat.lt_succ_of_le (le_sup (f := l) (mem_univ a))⟩
  let X (t : Fin m) := univ.filter fun a => l a ≤ t.val ∧ t.val ≤ r a
  have mem (a t) : a ∈ X t ↔ l a ≤ t.val ∧ t.val ≤ r a := by simp [X]
  have here (a) : a ∈ X (pos a) := (mem ..).mpr ⟨le_rfl, span a⟩
  refine ⟨m, X, ⟨fun a => ⟨_, here a⟩, ?_, ?_⟩, ?_⟩
  · intro a b e
    have ha := act _ _ e
    have hb := act _ _ e.symm
    obtain ⟨h, k⟩ := ok.2.1 a ha b hb e
    rcases le_total (l a) (l b) with le | le
    · exact ⟨_, (mem a (pos b)).mpr ⟨le, by simp [pos, l, r, ha, hb, k]⟩, here b⟩
    exact ⟨_, here a, (mem b (pos a)).mpr ⟨le, by simp [pos, l, r, ha, hb, h]⟩⟩
  · intro v a b c ab bc ha hc
    exact (mem ..).mpr ⟨((mem ..).mp ha).1.trans ab, le_trans bc ((mem ..).mp hc).2⟩
  intro t
  have info (a) (ha : a ∈ X t) := (mem a t).mp ha
  by_cases ht : t.val < i.1
  · have eq (a) (ha : a ∈ X t) : a.val = t.val := by
      have h := info a ha
      unfold l r at h
      split at h <;> omega
    exact le_trans (card_le_one.mpr fun a ha b hb => Fin.ext ((eq a ha).trans (eq b hb).symm))
      (Nat.le_add_left ..)
  have active (a) (ha : a ∈ X t) : a ∈ s := by
    by_contra no
    have h := (info a ha).2
    simp only [r, ite_eq_right no] at h
    omega
  rw [← card_range (i.2.2 + 1)]
  refine card_le_card_of_injOn (fun a => (p a).2.2) (fun a ha =>
    mem_range.mpr (Nat.lt_succ_of_le (ok.1 a (active a ha)).2)) ?_
  intro a ha b hb eq
  by_contra ne
  refine ok.2.2 a (active a ha) b (active b hb) ne ?_ eq
  have h := info a ha
  have k := info b hb
  simp only [l, r, active a ha, active b hb, ite_true] at h k
  exact ⟨Nat.le_of_add_le_add_left (h.1.trans k.2), Nat.le_of_add_le_add_left (k.1.trans h.2)⟩


/-! ### A table indexed by edge endpoints -/

private abbrev Row := ℕ × Triple × Triple
private abbrev Cert := List (ℕ × ℕ) × List Row

private def linked (E : List (ℕ × ℕ)) (a b : ℕ) :=
  a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)

private def star (E : List (ℕ × ℕ)) (u a b c d : Row) :=
  linked E u.1 a.1 → linked E u.1 b.1 → linked E u.1 c.1 → linked E u.1 d.1 →
    a.1 = b.1 ∨ a.1 = c.1 ∨ a.1 = d.1 ∨ b.1 = c.1 ∨ b.1 = d.1 ∨ c.1 = d.1

private def checkRows (E : List (ℕ × ℕ)) (K : ℕ) (R : List Row) :=
  (∀ e ∈ E, (∃ a ∈ R, a.1 = e.1) ∧ ∃ b ∈ R, b.1 = e.2) ∧
  (∀ a ∈ R, a.2.2.1 ≤ a.2.2.2.1 ∧ a.2.2.2.2 ≤ K) ∧
  (∀ a ∈ R, ∀ b ∈ R, (linked E a.1 b.1 → overlap a.2.2 b.2.2) ∧
    (a.1 ≠ b.1 → overlap a.2.2 b.2.2 → a.2.2.2.2 ≠ b.2.2.2.2)) ∧
  (∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a.1 = b.1 ∨ linked E a.1 b.1 →
    c.1 ≠ a.1 → c.1 ≠ b.1 → beats a.2.1 b.2.1 c.2.1) ∧
  ∀ u ∈ R, ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R, star E u a b c d

private def Accept (i : Input) (w : Cert) :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 w.1 = true ∧
    0 < i.2.2 ∧ checkRows i.2.1 i.2.2 w.2

private lemma link {i : Input} {a b : Fin i.1} :
    linked i.2.1 a.val b.val ↔ (Graph i).Adj a b :=
  and_congr (not_congr Fin.val_inj) Iff.rfl

private lemma accepted {i : Input} {w : Cert} (h : Accept i w) :
    WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  classical
  obtain ⟨hg, hk, edge, single, pair, tri, five⟩ := h
  let s := univ.filter fun v : Fin i.1 => ∃ r ∈ w.2, r.1 = v.val
  have act (a b) (e : (Graph i).Adj a b) : a ∈ s := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases (link.mpr e).2 with h | h
    · exact (edge _ h).1
    exact (edge _ h).2
  have rows (a : Fin i.1) : ∃ r : Row, a ∈ s → r ∈ w.2 ∧ r.1 = a.val := by
    by_cases ha : a ∈ s
    · obtain ⟨r, hr⟩ := (mem_filter.mp ha).2
      exact ⟨r, fun _ => hr⟩
    exact ⟨default, fun h => (ha h).elim⟩
  choose r hr using rows
  have mem (a) (ha : a ∈ s) := (hr a ha).1
  have key (a) (ha : a ∈ s) := (hr a ha).2
  have deg : Three (Graph i) := by
    intro u a b c d ea eb ec ed
    have hu := act _ _ ea
    have ha := act _ _ ea.symm
    have hb := act _ _ eb.symm
    have hc := act _ _ ec.symm
    have hd := act _ _ ed.symm
    have H := five _ (mem u hu) _ (mem a ha) _ (mem b hb) _ (mem c hc) _ (mem d hd)
    simp only [star, key u hu, key a ha, key b hb, key c hc, key d hd, Fin.val_inj] at H
    exact H (link.mpr ea) (link.mpr eb) (link.mpr ec) (link.mpr ed)
  refine ⟨⟨(GraphColoring.Verification.sound hg).1, planar (r := fun v => (r v).2.1) ?_ act,
    (degreeTest _).mp deg, hk⟩, recover (p := fun v => (r v).2.2) ?_ act⟩
  · intro a ha b hb e c hc ca cb
    have H := tri _ (mem a ha) _ (mem b hb) _ (mem c hc)
    simp only [key a ha, key b hb, key c hc, ne_eq, Fin.val_inj] at H
    exact H (e.imp_right link.mpr) ca cb
  have pairs (a) (ha : a ∈ s) (b) (hb : b ∈ s) := pair _ (mem a ha) _ (mem b hb)
  refine ⟨fun a ha => single _ (mem a ha), ?_, ?_⟩
  · intro a ha b hb e
    apply (pairs a ha b hb).1
    rw [key a ha, key b hb]
    exact link.mpr e
  intro a ha b hb ne
  apply (pairs a ha b hb).2
  rwa [key a ha, key b hb, Ne, Fin.val_inj]

private lemma makeTable {i : Input} (hw : WellFormed i) (hf : PathwidthChordalGraphsFeasible i) :
    ∃ R, checkRows i.2.1 i.2.2 R ∧ R.length ≤ 2 * i.2.1.length ∧
      ∀ a ∈ R, a.1 < i.1 ∧ small i.1 a.2.1 ∧ small i.1 a.2.2 := by
  classical
  let L := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  let s := univ.filter fun v : Fin i.1 => v.val ∈ L
  have size : s.card ≤ i.1 := by simpa using card_le_univ s
  have deg := (degreeTest _).mpr hw.2.2.1
  obtain ⟨r, sep, sr⟩ := shortDrawing hw.2.1 deg s
  obtain ⟨p, ⟨one, meet, diff⟩, sp⟩ := shortIntervals hf s
  let row (v : Fin i.1) : Row := (v.val, r v, p v)
  refine ⟨s.toList.map row, ?_, ?_, ?_⟩
  · simp only [checkRows, List.forall_mem_map, mem_toList, row, star, ne_eq, Fin.val_inj,
      link (i := i)]
    refine ⟨?_, one, fun a ha b hb => ⟨meet a ha b hb, diff a ha b hb⟩,
      fun a ha b hb c hc e => sep a ha b hb e c hc, fun u _ a _ b _ c _ d _ => deg u a b c d⟩
    intro e he
    have hit (x : ℕ) (hx : x < i.1) (mem : x ∈ L) :
        ∃ a ∈ s.toList.map row, a.1 = x := by
      have hs : (⟨x, hx⟩ : Fin i.1) ∈ s := mem_filter.mpr ⟨mem_univ _, mem⟩
      exact ⟨_, List.mem_map_of_mem (mem_toList.mpr hs), rfl⟩
    obtain ⟨a, b, -⟩ := hw.1.2 e he
    exact ⟨hit _ a (List.mem_append_left _ (List.mem_map_of_mem he)),
      hit _ b (List.mem_append_right _ (List.mem_map_of_mem he))⟩
  · rw [List.length_map, length_toList]
    have sub : s.image Fin.val ⊆ L.toFinset := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      exact List.mem_toFinset.mpr (mem_filter.mp hu).2
    rw [← card_image_of_injective s Fin.val_injective]
    exact (card_le_card sub).trans ((List.toFinset_card_le _).trans (by simp [L, two_mul]))
  rw [List.forall_mem_map]
  intro v _
  obtain ⟨a, b, c⟩ := sr v
  exact ⟨v.isLt, ⟨a.trans size, b.trans size, c.trans size⟩, sp v⟩


/-! ### Quadratic bit bound -/

private lemma rowBits {n : ℕ} {a : Row} (h : a.1 < n ∧ small n a.2.1 ∧ small n a.2.2) :
    (bitEncode a).length ≤ 17 * n.size + 8 := by
  have triple (b : Triple) (hb : small n b) :
      (bitEncode b).length ≤ 5 * n.size + 2 := by
    change (delimit (bitEncode b.1) ++ (delimit (bitEncode b.2.1) ++ bitEncode b.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size hb.1
    have := Nat.size_le_size hb.2.1
    have := Nat.size_le_size hb.2.2
    omega
  change (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2.1) ++ bitEncode a.2.2)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := Nat.size_le_size h.1.le
  have := triple _ h.2.1
  have := triple _ h.2.2
  omega

private lemma witness {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : PathwidthChordalGraphsFeasible i) :
    ∃ w, Accept i w ∧ (bitEncode w).length ≤ 256 * (x.length + 1) ^ 2 := by
  obtain ⟨R, hr, count, rows⟩ := makeTable hw hf
  have hc : GraphColoring.GraphColoringFeasible (i.1, i.2.1, i.1) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph, Graph] using
      (Graph i).colorable_of_fintype
  obtain ⟨C, check, num, colors⟩ := GraphColoring.Verification.complete
    (K := i.1) hw.1 hc
  refine ⟨(C, R), ⟨check, hw.2.2.2, hr⟩, ?_⟩
  have edges : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have width : i.1.size ≤ x.length + 1 := by
    obtain ⟨u, v, eq, hu, -⟩ := decoded_pair_parts hx
    rw [← Option.some.inj hu, eq, List.length_append, length_delimit]
    exact (MinimumEquivalentDigraph.size_decodeNat_le u).trans (by omega)
  have table := MinimumEquivalentDigraph.length_encode_list_le R (17 * i.1.size + 8)
    (fun _ h => rowBits (rows _ h))
  have tr := table.trans (Nat.mul_le_mul (count.trans (Nat.mul_le_mul_left 2 edges))
    (show 2 * (17 * i.1.size + 8) + 1 ≤ 34 * x.length + 51 by omega))
  have col := GraphColoring.Verification.witness_length_le C _ colors
  have tc := col.trans (Nat.mul_le_mul (num.le.trans edges)
    (show 6 * (2 * i.2.1.length) + 3 ≤ 12 * x.length + 3 by omega))
  change (delimit (bitEncode C) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (x.length ^ 2)]


/-! ### Polynomial verification by bounded quantification over the rows -/

section

variable {A : Type} [BitstringEncoding A]

private lemma implies {P Q : A → Prop} (p : Checks P) (q : Checks Q) :
    Checks fun a => P a → Q a := by
  simpa only [imp_iff_not_or] using p.not.or q

private lemma adjacent {E : A → List (ℕ × ℕ)} {a b : A → ℕ} (e : Reads E)
    (u : Reads a) (v : Reads b) : Checks fun x => linked (E x) (a x) (b x) :=
  (u.eq v).not.and ((u.edge v e).or (v.edge u e))

private lemma testPair {E : A → List (ℕ × ℕ)} {a b : A → Row} (e : Reads E)
    (u : Reads a) (v : Reads b) :
    Checks fun x => (linked (E x) (a x).1 (b x).1 → overlap (a x).2.2 (b x).2.2) ∧
      ((a x).1 ≠ (b x).1 → overlap (a x).2.2 (b x).2.2 → (a x).2.2.2.2 ≠ (b x).2.2.2.2) := by
  have i := u.snd.snd
  have j := v.snd.snd
  have ov := (i.fst.le j.snd.fst).and (j.fst.le i.snd.fst)
  exact (implies (adjacent e u.fst v.fst) ov).and
    (implies (u.fst.eq v.fst).not (implies ov (i.snd.snd.eq j.snd.snd).not))

private lemma testRanks {E : A → List (ℕ × ℕ)} {a b c : A → Row} (e : Reads E)
    (u : Reads a) (v : Reads b) (w : Reads c) :
    Checks fun x => (a x).1 = (b x).1 ∨ linked (E x) (a x).1 (b x).1 →
      (c x).1 ≠ (a x).1 → (c x).1 ≠ (b x).1 → beats (a x).2.1 (b x).2.1 (c x).2.1 := by
  have i := u.snd.fst
  have j := v.snd.fst
  have k := w.snd.fst
  have first := (i.fst.lt k.fst).and (j.fst.lt k.fst)
  have second := (i.snd.fst.lt k.snd.fst).and (j.snd.fst.lt k.snd.fst)
  have third := (i.snd.snd.lt k.snd.snd).and (j.snd.snd.lt k.snd.snd)
  exact implies ((u.fst.eq v.fst).or (adjacent e u.fst v.fst))
    (implies (w.fst.eq u.fst).not (implies (w.fst.eq v.fst).not (first.or (second.or third))))

private lemma testStar {E : A → List (ℕ × ℕ)} {u a b c d : A → Row} (e : Reads E)
    (o : Reads u) (i : Reads a) (j : Reads b) (k : Reads c) (l : Reads d) :
    Checks fun x => star (E x) (u x) (a x) (b x) (c x) (d x) := by
  have eq := (i.fst.eq j.fst).or ((i.fst.eq k.fst).or ((i.fst.eq l.fst).or
    ((j.fst.eq k.fst).or ((j.fst.eq l.fst).or (k.fst.eq l.fst)))))
  exact implies (adjacent e o.fst i.fst) (implies (adjacent e o.fst j.fst)
    (implies (adjacent e o.fst k.fst) (implies (adjacent e o.fst l.fst) eq)))

end

private abbrev Data := Input × Cert
private abbrev One := Data × Row
private abbrev Two := One × Row
private abbrev ThreeRows := Two × Row
private abbrev Four := ThreeRows × Row

private lemma testRows : Checks fun x : Data => checkRows x.1.2.1 x.1.2.2 x.2.2 := by
  have x := fieldId (A := Data)
  have e := fieldId (A := Data × (ℕ × ℕ))
  have q := fieldId (A := (Data × (ℕ × ℕ)) × Row)
  have cover := x.fst.snd.fst.all ((e.fst.snd.snd.any (q.snd.fst.eq q.fst.snd.fst)).and
    (e.fst.snd.snd.any (q.snd.fst.eq q.fst.snd.snd)))
  have a := fieldId (A := One)
  have b := fieldId (A := Two)
  have c := fieldId (A := ThreeRows)
  have d := fieldId (A := Four)
  have f := fieldId (A := Four × Row)
  have r := x.snd.snd
  have s := a.fst.snd.snd
  have t := b.fst.fst.snd.snd
  have u := c.fst.fst.fst.snd.snd
  have v := d.fst.fst.fst.fst.snd.snd
  have p := a.snd.snd.snd
  have one := r.all ((p.fst.le p.snd.fst).and (p.snd.snd.le a.fst.fst.snd.snd))
  have two := r.all (s.all (testPair b.fst.fst.fst.snd.fst b.fst.snd b.snd))
  have three := r.all (s.all (t.all (testRanks c.fst.fst.fst.fst.snd.fst
    c.fst.fst.snd c.fst.snd c.snd)))
  have five := r.all (s.all (t.all (u.all (v.all (testStar f.fst.fst.fst.fst.fst.fst.snd.fst
    f.fst.fst.fst.fst.snd f.fst.fst.fst.snd f.fst.fst.snd f.fst.snd f.snd)))))
  exact cover.and (one.and (two.and (three.and five)))

private lemma testAccept : Checks fun x : Data => Accept x.1 x.2 := by
  have x := fieldId (A := Data)
  refine MinimumKConnectedSubgraphFixedK.Test.and
    (p := fun y : Data => GraphColoring.Verification.ok y.1.1 y.1.1 y.1.2.1 y.2.1 = true)
    ?_ (((fieldConst 0).lt x.fst.snd.snd).and testRows)
  obtain ⟨N, hn, n⟩ := x.fst.fst
  obtain ⟨E, he, e⟩ := x.fst.snd.fst
  obtain ⟨C, hc, c⟩ := x.snd.fst
  have input := StreamScan.polyPair (polyPack hn (polyPack he hn)) hc
  refine ⟨_, input.comp GraphColoring.Verification.isPolyTime_gcCheck, fun s y h => ?_⟩
  have eq := MaximumLeafSpanningTree.gcCheck_eq (n s y h) (e s y h) (c s y h)
  simpa only [MaximumLeafSpanningTree.gcInst, List.append_assoc, Function.comp_apply] using
    iff_of_eq (congrArg (· = true) eq)

/-- **PATHWIDTH OF PLANAR GRAPHS OF MAXIMUM DEGREE 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem pathwidthPlanarMaxDegreeThree_mem_NP :
    pathwidthPlanarMaxDegreeThreeDec ∈ Cslib.Complexity.NP
    := by
  classical
  obtain ⟨P, poly, correct⟩ := testAccept
  have n := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod n n)
  have triple := polyDecodable_prod n (polyDecodable_prod n n)
  have input : PolyDecodable Input := polyDecodable_prod n (polyDecodable_prod pairs n)
  have cert : PolyDecodable Cert := polyDecodable_prod pairs
    (polyDecodable_list (polyDecodable_prod n (polyDecodable_prod triple triple)))
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ PathwidthChordalGraphsFeasible i)
    (check := fun i w => decide (Accept i w)) (R := fun x w => P (delimit x ++ w))
    ?_ ?_ input cert (fun hx hw => (polyPack hx hw).comp poly)
    (Polynomial.C 256 * (Polynomial.X + 1) ^ 2) ?_ ?_
  · intro x
    cases h : bitDecode (α := Input) x <;> simp [pathwidthPlanarMaxDegreeThreeDec, h]
  · intro x w i c hx hw
    exact Bool.eq_iff_iff.mpr ((correct _ _ (rawPair hx hw)).trans (by simp))
  · exact fun _ _ h => accepted (of_decide_eq_true h)
  · rintro x i hx ⟨hw, hf⟩
    obtain ⟨w, check, len⟩ := witness hx hw hf
    exact ⟨w, decide_eq_true check, by simpa using len⟩

end MetaMathlibExt.Complexity.NPComplete.PathwidthPlanarMaxDegreeThree
