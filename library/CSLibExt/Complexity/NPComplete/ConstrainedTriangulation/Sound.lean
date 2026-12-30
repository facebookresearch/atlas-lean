/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConstrainedTriangulation.Grid
import Mathlib.Tactic.Ring

/-!
# A triangulation of the grid gives an assignment

`exists_assignment`: if the allowed edges of the grid contain a triangulation, some assignment of
the rows satisfies every column.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

/-! ### Following the probes of a cell -/

-- Following the probes finds edges of the set that settle the ports.
private theorem exists_settled {J : Link → Prop}
    (hJ : ∀ e o, J e → J o → crosses (pos e.1) (pos e.2) (pos o.1) (pos o.2) = false) :
    ∀ (ss l : List Link), explore ss l = true →
      (∀ s ∈ ss, ∃ o ∈ nearby, hits s o = true ∧ J o) → (∀ e ∈ l, J e) →
      ∃ l', settled l' = true ∧ ∀ e ∈ l', J e
  | [], l, h, _, hl => ⟨l, h, hl⟩
  | s :: ss, l, h, hs, hl => by
    rw [explore, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
    have hs' := fun t ht => hs t (List.mem_cons_of_mem _ ht)
    rcases h with (h | ⟨-, h⟩) | h
    · exact ⟨l, h, hl⟩
    · exact exists_settled hJ ss l h hs' hl
    · obtain ⟨o, ho, hso, hoJ⟩ := hs s List.mem_cons_self
      have h1 := List.all_eq_true.mp h o ho
      have h2 : blocked o l = false := by
        rw [blocked, List.any_eq_false]
        intro e he
        rw [hJ o e hoJ (hl e he)]
        exact Bool.false_ne_true
      rw [hso, h2, Bool.not_true, Bool.false_or, Bool.false_or] at h1
      exact exists_settled hJ ss (o :: l) h1 hs' fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · exact hoJ
        · exact hl e he

-- The parts whose edges can coincide with the edge `o` placed at a lattice point in the zones
-- `r` and `r'`.
private def onlyPart (p : Part) (o : Link) (r r' : Zone) : Bool :=
  parts.all fun e => (List.range 3).all fun a => (List.range 3).all fun b =>
    Zone.clash a r e.1.column || Zone.clash b r' e.1.row ||
      !sameLink (shiftLink 1 1 o) (shiftLink a b e.2) ||
      (decide (e.1 = p) && decide (a = 1) && decide (b = 1))

private theorem onlyPart_eq : ([false, true].all fun b =>
    onlyPart (.along b) (alongEdge b) .below .every &&
      [false, true].all fun s => onlyPart (.literal b s) (literalEdge b s) .below .below) =
        true := by
  decide +kernel

private theorem probes_bound : ∀ s ∈ probes, (s.1.1 ≤ 1 ∧ s.1.2.1 ≤ 1 ∧ s.1.2.2 < 8) ∧
    (s.2.1 ≤ 1 ∧ s.2.2.1 ≤ 1 ∧ s.2.2.2 < 8) ∧ s.1 ≠ s.2 := by decide +kernel

variable {K R : ℕ} {lit : ℕ → ℕ → Bool → Prop} {i : ConstrainedTriangulationInstance}

-- The vertices with nodes `u` and `v` are joined.
private def Join (K : ℕ) {n : ℕ} (T : SimpleGraph (Fin n)) (u v : Node) : Prop :=
  ∃ a b, T.Adj a b ∧ nodeOf K a = u ∧ nodeOf K b = v

private theorem Join.symm {n : ℕ} {T : SimpleGraph (Fin n)} {u v : Node} (h : Join K T u v) :
    Join K T v u := by
  obtain ⟨a, b, h, ha, hb⟩ := h
  exact ⟨b, a, h.symm, hb, ha⟩

-- The vertex number of a node of the grid.
private theorem exists_vertex (h : Realizes K R lit i) {u : Node} (hu : InGrid K R u) :
    ∃ a : Fin i.1, nodeOf K a = u :=
  ⟨⟨codeOf K u, by rw [h.size]; exact codeOf_lt hu⟩, nodeOf_codeOf hu.1 hu.2.2⟩

-- In a maximal set of segments, two vertices are joined or some edge meets the segment between
-- them outside common endpoints.
private theorem join_or_meets (h : Realizes K R lit i) {T : SimpleGraph (Fin i.1)}
    (hT : Maximal (SegmentsMeetAtEndpoints i) T) {u v : Node} (hu : InGrid K R u)
    (hv : InGrid K R v) (huv : u ≠ v) :
    Join K T u v ∨ ∃ u' v', Join K T u' v' ∧ ¬ MeetsAtEnds (pos u) (pos v) (pos u') (pos v') := by
  obtain ⟨a, rfl⟩ := exists_vertex h hu
  obtain ⟨b, rfl⟩ := exists_vertex h hv
  have hab : a ≠ b := fun e => huv (by rw [e])
  by_contra hcon
  rw [not_or] at hcon
  have good (c d : Fin i.1) (hcd : T.Adj c d) : MeetsAtEnds (pos (nodeOf K a)) (pos (nodeOf K b))
      (pos (nodeOf K c)) (pos (nodeOf K d)) := by
    by_contra hm
    exact hcon.2 ⟨_, _, ⟨c, d, hcd, rfl, rfl⟩, hm⟩
  have hU : SegmentsMeetAtEndpoints i (T ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) := by
    rw [h.meets_iff]
    have new {v w x y : Fin i.1} (hvw : s(v, w) = s(a, b)) (hxy : T.Adj x y) :
        MeetsAtEnds (pos (nodeOf K v)) (pos (nodeOf K w)) (pos (nodeOf K x))
          (pos (nodeOf K y)) := by
      rcases Sym2.eq_iff.mp hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact good x y hxy
      · exact (good x y hxy).swap
    intro v w x y hvw hxy hne
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hvw hxy
    rcases hvw with hvw | hvw <;> rcases hxy with hxy | hxy
    · exact (h.meets_iff T).mp hT.1 hvw hxy hne
    · exact (new hxy.1 hvw).symm
    · exact new hvw.1 hxy
    · exact absurd (hvw.1.trans hxy.1.symm) hne
  exact hcon.1 ⟨a, b, hT.2 hU le_sup_left (Or.inr ⟨rfl, hab⟩), rfl, rfl⟩

-- Joined vertices are the ends of an allowed edge.
private theorem Join.allowed (h : Realizes K R lit i) {T : SimpleGraph (Fin i.1)}
    (hT : T ≤ Graph i) {u v : Node} (hj : Join K T u v) :
    Allowed K R lit u v ∨ Allowed K R lit v u := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := hj
  exact ((h.adj_iff a b).mp (hT hab)).2

-- Edges of a set of segments that meet only in common endpoints do not cross.
private theorem Join.not_crosses (h : Realizes K R lit i) {T : SimpleGraph (Fin i.1)}
    (hT : SegmentsMeetAtEndpoints i T) {u v u' v' : Node} (h1 : Join K T u v)
    (h2 : Join K T u' v') : crosses (pos u) (pos v) (pos u') (pos v') = false := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := h1
  obtain ⟨c, d, hcd, rfl, rfl⟩ := h2
  by_cases he : s(a, b) = s(c, d)
  · have flat {a b c : Pt} (h0 : area a b c = 0) : left a b c = false := by
      rw [Bool.eq_false_iff, Ne, left_iff, h0]
      exact lt_irrefl 0
    have self (p q : Pt) : crosses p q p q = false ∧ crosses p q q p = false := by
      have h1 : left p q p = false := flat (by simp [area])
      have h2 : left q p p = false := flat (by unfold area; ring)
      have h3 : left p q q = false := flat (by unfold area; ring)
      have h4 : left q p q = false := flat (by simp [area])
      simp [crosses, h1, h2, h3, h4]
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (self _ _).1
    · exact (self _ _).2
  · exact Bool.eq_false_iff.mpr fun hc =>
      not_meetsAtEnds_of_crosses hc ((h.meets_iff T).mp hT hab hcd he)

-- Every probe of a cell is hit by a joined pair of nearby vertices.
private theorem exists_hit (h : Realizes K R lit i) {T : SimpleGraph (Fin i.1)}
    (hle : T ≤ Graph i) (hT : Maximal (SegmentsMeetAtEndpoints i) T) {k j : ℕ} (hk : k < K)
    (hj : j < R) : ∀ s ∈ probes, ∃ o ∈ nearby, hits s o = true ∧
      Join K T (shift k j o.1) (shift k j o.2) := by
  intro s hs
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩ := probes_bound s hs
  have self : linksApart s s = false ∧ linksApart s (s.2, s.1) = false := by
    simpa using List.all_eq_true.mp probes_self s hs
  have norm (e : Link) : linksApart (shiftLink k j s) (shiftLink k j e) = linksApart s e := by
    rw [linksApart_shift (a := 1) (b := 1) rfl rfl]
    exact (linksApart_shift (i := 0) (j := 0) (i' := 0) (j' := 0) (a := 1) (b := 1) rfl rfl
      s e).symm
  have hu : InGrid K R (shift k j s.1) := ⟨by simp only [shift]; omega, by simp only [shift]; omega,
    h3⟩
  have hv : InGrid K R (shift k j s.2) := ⟨by simp only [shift]; omega, by simp only [shift]; omega,
    h6⟩
  have huv : shift k j s.1 ≠ shift k j s.2 := fun e => h7 (by
    simp only [shift, Prod.ext_iff] at e ⊢; omega)
  have key : ∃ u' v', Join K T u' v' ∧ Allowed K R lit u' v' ∧
      linksApart (shiftLink k j s) (u', v') = false := by
    rcases join_or_meets h hT hu hv huv with hJ | ⟨u', v', hJ, hm⟩
    · rcases hJ.allowed h hle with ha | ha
      · exact ⟨_, _, hJ, ha, (norm s).trans self.1⟩
      · exact ⟨_, _, hJ.symm, ha, (norm (s.2, s.1)).trans self.2⟩
    · rcases hJ.allowed h hle with ha | ha
      · exact ⟨_, _, hJ, ha, Bool.eq_false_iff.mpr fun hc => hm (meetsAtEnds_of_apart hc)⟩
      · exact ⟨_, _, hJ.symm, ha, Bool.eq_false_iff.mpr fun hc =>
          hm (meetsAtEnds_of_apart hc).symm.swap.symm⟩
  obtain ⟨u', v', hJ, ⟨e, he, i', j', ⟨hc, hr, -⟩, heq⟩, hap⟩ := key
  rw [heq] at hap
  obtain ⟨⟨b1, b2, -⟩, b3, b4, -⟩ := parts_bound e he
  have near : i' < k + 2 ∧ k < i' + 2 ∧ j' < j + 2 ∧ j < j' + 2 := by
    by_contra hn
    rw [linksApart_of_far ⟨⟨h1, h2⟩, h4, h5⟩ ⟨⟨b1, b2⟩, b3, b4⟩ (by omega)] at hap
    exact Bool.noConfusion hap
  have hi : i' + 1 = k + (i' + 1 - k) := by omega
  have hj' : j' + 1 = j + (j' + 1 - j) := by omega
  have check := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hitsNearby_eq s hs) e he) (i' + 1 - k) (List.mem_range.mpr (by omega)))
      (j' + 1 - j) (List.mem_range.mpr (by omega))
  rw [linksApart_shift hi hj'] at hap
  have c1 : Zone.clash (i' + 1 - k) .below e.1.column = false := Bool.eq_false_iff.mpr fun hc' =>
    Zone.false_of_clash hc' (show Zone.below.Holds K k from hk) hc hi (by omega)
  have c2 : Zone.clash (j' + 1 - j) .below e.1.row = false := Bool.eq_false_iff.mpr fun hc' =>
    Zone.false_of_clash hc' (show Zone.below.Holds R j from hj) hr hj' (by omega)
  rw [c1, c2, hap, Bool.false_or, Bool.false_or, Bool.false_or, List.any_eq_true] at check
  obtain ⟨o, ho, ho'⟩ := check
  rw [Bool.and_eq_true, decide_eq_true_eq] at ho'
  refine ⟨o, ho, ho'.1, ?_⟩
  have e1 : (u', v') = shiftLink k j o := by
    rw [heq]
    have := ho'.2
    simp only [shiftLink, shift, Prod.ext_iff] at this ⊢
    omega
  rw [Prod.ext_iff] at e1
  rw [← show u' = shift k j o.1 from e1.1, ← show v' = shift k j o.2 from e1.2]
  exact hJ

-- An allowed edge in a place that only one part can occupy is available there.
private theorem available_of_only {p : Part} {o : Link} {r r' : Zone}
    (ho : onlyPart p o r r' = true) (hb : (o.1.1 ≤ 1 ∧ o.1.2.1 ≤ 1) ∧ o.2.1 ≤ 1 ∧ o.2.2.1 ≤ 1)
    {k j : ℕ} (hK : 0 < K) (hR : 0 < R) (hk : r.Holds K k) (hj : r'.Holds R j)
    (h : Allowed K R lit (shift k j o.1) (shift k j o.2) ∨
      Allowed K R lit (shift k j o.2) (shift k j o.1)) : Available K R lit p k j := by
  have key {e : Part × Link} (he : e ∈ parts) {i' j' : ℕ} (hav : Available K R lit e.1 i' j')
      (heq : (shift k j o.1, shift k j o.2) = shiftLink i' j' e.2 ∨
        (shift k j o.2, shift k j o.1) = shiftLink i' j' e.2) : Available K R lit p k j := by
    obtain ⟨⟨b1, b2, -⟩, b3, b4, -⟩ := parts_bound e he
    have near : i' < k + 2 ∧ k < i' + 2 ∧ j' < j + 2 ∧ j < j' + 2 := by
      simp only [shiftLink, shift, Prod.ext_iff] at heq
      omega
    have hi : i' + 1 = k + (i' + 1 - k) := by omega
    have hj' : j' + 1 = j + (j' + 1 - j) := by omega
    have check := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ho e he)
      (i' + 1 - k) (List.mem_range.mpr (by omega))) (j' + 1 - j) (List.mem_range.mpr (by omega))
    have c1 : Zone.clash (i' + 1 - k) r e.1.column = false := Bool.eq_false_iff.mpr fun hc' =>
      Zone.false_of_clash hc' hk hav.1 hi hK
    have c2 : Zone.clash (j' + 1 - j) r' e.1.row = false := Bool.eq_false_iff.mpr fun hc' =>
      Zone.false_of_clash hc' hj hav.2.1 hj' hR
    have c3 : sameLink (shiftLink 1 1 o) (shiftLink (i' + 1 - k) (j' + 1 - j) e.2) = true := by
      rw [sameLink, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      rcases heq with heq | heq
      · left
        simp only [shiftLink, shift, Prod.ext_iff] at heq ⊢
        omega
      · right
        simp only [shiftLink, shift, Prod.ext_iff] at heq ⊢
        omega
    rw [c1, c2, c3, Bool.not_true, Bool.false_or, Bool.false_or, Bool.false_or, Bool.and_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at check
    obtain ⟨⟨h1, h2⟩, h3⟩ := check
    rwa [h1, show i' = k by omega, show j' = j by omega] at hav
  rcases h with ⟨e, he, i', j', hav, heq⟩ | ⟨e, he, i', j', hav, heq⟩
  · exact key he hav (Or.inl heq)
  · exact key he hav (Or.inr heq)

/-- If a feasible instance realizes a grid with a positive even number `R` of rows of cells, some
Boolean assignment to the rows satisfies every column. -/
theorem exists_assignment {K R : ℕ} {lit : ℕ → ℕ → Bool → Prop}
    {i : ConstrainedTriangulationInstance} (h : Realizes K R lit i) (hR : 0 < R)
    (hE : R % 2 = 0) (hf : ConstrainedTriangulationFeasible i) :
    ∃ x : ℕ → Bool, ∀ k < K, ∃ j < R, lit k j (x j) := by
  classical
  obtain ⟨T, hle, hT⟩ := hf
  let A (k j : ℕ) (b : Bool) : Prop :=
    Join K T (shift k j (acrossEdge b).1) (shift k j (acrossEdge b).2)
  let B (k j : ℕ) (b : Bool) : Prop :=
    Join K T (shift k j (alongEdge b).1) (shift k j (alongEdge b).2)
  have cross {k j : ℕ} {e o : Link} (he : Join K T (shift k j e.1) (shift k j e.2))
      (ho : Join K T (shift k j o.1) (shift k j o.2)) :
      crosses (pos e.1) (pos e.2) (pos o.1) (pos o.2) = false := by
    rw [← crosses_shift k j]
    exact he.not_crosses h hT.1 ho
  have hA {k j : ℕ} {b c : Bool} (hb : A k j b) (hc : A k j c) : b = c := by
    have := cross hb hc
    revert this
    cases b <;> cases c <;> decide +kernel
  have hB {k j : ℕ} {b c : Bool} (hb : B k j b) (hc : B k j c) : b = c := by
    have := cross hb hc
    revert this
    cases b <;> cases c <;> decide +kernel
  have only (b s : Bool) : onlyPart (.along b) (alongEdge b) .below .every = true ∧
      onlyPart (.literal b s) (literalEdge b s) .below .below = true := by
    have := onlyPart_eq
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true] at this
    cases b <;> cases s <;> simp_all
  have hBav {k j : ℕ} (hk : k < K) (hj : j ≤ R) {b : Bool} (hb : B k j b) :
      (j = 0 → b = false) ∧ (j = R → b = true) :=
    (available_of_only (only b b).1 (by cases b <;> decide) (by omega) hR hk hj
      (hb.allowed h hle)).2.2
  -- the relation between the ports of a cell
  have cell {k j : ℕ} (hk : k < K) (hj : j < R) : ∃ h s n, A k j h ∧ A (k + 1) j h ∧ B k j s ∧
      B k (j + 1) n ∧ (s ≠ n ∨ lit k j h ∧ s = decide (j % 2 = 1)) := by
    obtain ⟨l, hl, hJ⟩ := exists_settled
      (J := fun o => Join K T (shift k j o.1) (shift k j o.2)) (fun e o he ho => cross he ho)
      probes [] explore_eq (exists_hit h hle hT hk hj) (by simp)
    simp only [settled, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      bne_iff_ne] at hl
    obtain ⟨a, -, s, -, n, -, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hl
    refine ⟨a, s, n, hJ _ h1, ?_, hJ _ h3, ?_, h5.imp id fun h5 => ?_⟩
    · have := hJ _ h2
      simpa only [A, shiftLink, shift, Nat.add_assoc, Nat.add_comm, Nat.add_zero, Nat.zero_add]
        using this
    · have := hJ _ h4
      simpa only [B, shiftLink, shift, Nat.add_assoc, Nat.add_comm, Nat.add_zero, Nat.zero_add]
        using this
    · exact (available_of_only (only a s).2 (by cases a <;> cases s <;> decide) (by omega) hR hk hj
        ((hJ _ h5).allowed h hle)).2.2
  refine ⟨fun j => decide (A 0 j true), fun k hk => ?_⟩
  have row {j : ℕ} (hj : j < R) : ∀ k < K, A k j (decide (A 0 j true)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨a, _, _, ha, -⟩ := cell hk hj
      cases a with
      | true => rwa [decide_eq_true ha]
      | false => rwa [decide_eq_false fun hc => Bool.noConfusion (hA hc ha)]
    | succ k ih =>
      intro hk
      obtain ⟨a, _, _, ha, ha', -⟩ := cell (Nat.lt_of_succ_lt hk) hj
      rw [hA (ih (Nat.lt_of_succ_lt hk)) ha]
      exact ha'
  by_contra hcon
  have column : ∀ j ≤ R, B k j (decide (j % 2 = 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨_, s, _, -, -, hs, -⟩ := cell hk hR
      rwa [(hBav hk (Nat.zero_le R) hs).1 rfl] at hs
    | succ j ih =>
      intro hj
      obtain ⟨a, s, n, ha, -, hs, hn, hsn⟩ := cell hk (Nat.lt_of_succ_le hj)
      rw [← hB (ih (by omega)) hs] at hsn
      rcases hsn with hsn | hsn
      · have : n = decide ((j + 1) % 2 = 1) := by
          rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2
          · rw [show (j + 1) % 2 = 1 by omega]
            cases n <;> simp_all
          · rw [show (j + 1) % 2 = 0 by omega]
            cases n <;> simp_all
        rwa [this] at hn
      · rw [← hA (row (Nat.lt_of_succ_le hj) k hk) ha] at hsn
        exact absurd ⟨j, Nat.lt_of_succ_le hj, hsn.1⟩ hcon
  have := (hBav hk le_rfl (column R le_rfl)).2 rfl
  simp [hE] at this

end MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation
