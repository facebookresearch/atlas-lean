/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwo.Spine
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap

/-!
# Hardness of caterpillar arboricity at most two

We use the graphs produced by the SAT to 3-COLOR reduction. For each vertex three Boolean
signals indicate available colours. They must not all agree. For each edge and each colour,
the signals at its ends must not both agree with a distinguished signal. Thus each vertex
can choose a colour, and neighbouring vertices cannot make the same choice.

The construction here realizes these not-all-equal tests by subdivided claws. In one forest a
vertex can have at most two neighbours of positive spine rank. Two copies of the complete graph
on four vertices saturate this bound at their shared root in both forests. A signal attached
to the root must therefore be a leaf in one forest. Two private arms saturate the signal in
the other forest. This forces the colours of the three arms of each test, even at signals of
unbounded fan-out. In the converse construction all spine ranks are at most six.

The gadget proof is derived here. The inherited attributions for the problem are
T. C. Shermer, *On rectangle visibility graphs III. External visibility and complexity*,
CCCG 1996, pp. 234–239, §1 and Theorem 3.2 (not read; unverified), and ISGCI, class gc_732,
Recognition (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo

open SimpleGraph

private abbrev Edges := List (ℕ × ℕ)

/-! ### Local certificates

Store the rank, the higher neighbour and the positive lower neighbour, using arbitrary
entries for unused slots. This makes the certificate condition local to each listed edge.
For a cover rather than a partition we can give a doubly covered edge to the first forest.
-/

private abbrev Port := ℕ × ℕ × ℕ
private abbrev Table := ℕ → Bool → Port

private def Arc (x y : ℕ) (p q : Port) : Prop :=
  p.1 < q.1 ∧ p.2.1 = y ∧ (p.1 = 0 ∨ q.2.2 = x)

private def Link (f : ℕ → Port) (x y : ℕ) : Prop :=
  Arc x y (f x) (f y) ∨ Arc y x (f y) (f x)

private def OK (p : Table) (x y : ℕ) : Prop :=
  Link (p · false) x y ∨ Link (p · true) x y

private def Covers (p : Table) (es : Edges) : Prop := ∀ e ∈ es, OK p e.1 e.2

private theorem forest_of_links {n : ℕ} {G : SimpleGraph (Fin n)} (f : ℕ → Port)
    (h : ∀ ⦃x y⦄, G.Adj x y → Link f x y) : IsCaterpillarForest G := by
  suffices SpineRanks G (fun v => (f v).1) from this.isCaterpillarForest
  constructor
  · intro x y e
    have := h e
    unfold Link Arc at this
    omega
  · intro x y z e d hy hz
    have a := h e
    have b := h d
    unfold Link Arc at a b
    apply Fin.ext
    omega
  · intro x y z e d py pz hy hz
    have a := h e
    have b := h d
    unfold Link Arc at a b
    apply Fin.ext
    omega

private theorem feasible_of_covers {n : ℕ} {es : Edges} {p : Table} (h : Covers p es) :
    CaterpillarArboricityTwoFeasible (n, es) := by
  let G := Graph (n, es)
  let A := G ⊓ SimpleGraph.fromRel (fun x y : Fin n => Arc x y (p x false) (p y false))
  refine ⟨A, G \ A, ?_, SimpleGraph.disjoint_left.mpr (fun _ _ a b => b.2 a),
    forest_of_links (p · false) (fun _ _ e => e.2.2), forest_of_links (p · true) ?_⟩
  · change A ⊔ G \ A = G
    exact sup_sdiff_cancel_right (show A ≤ G from inf_le_left)
  · intro x y e
    have hx : OK p x y := by
      rcases e.1.2 with hxy | hyx
      · exact h _ hxy
      · simpa only [OK, Link, or_comm] using h (y, x) hyx
    exact hx.resolve_left (fun a => e.2 ⟨e.1, e.1.ne, a⟩)

private theorem links_of_forest {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsCaterpillarForest G) :
    ∃ f : ℕ → Port, ∀ ⦃x y⦄, G.Adj x y → Link f x y := by
  classical
  obtain ⟨r, hr, -⟩ := h.exists_spineRanks
  have slot (P : Fin n → Prop) (hu : ∀ a b, P a → P b → a = b) :
      ∃ i : ℕ, ∀ a, P a → i = a.val := by
    by_cases he : ∃ a, P a
    · obtain ⟨a, ha⟩ := he
      exact ⟨a, fun b hb => congrArg Fin.val (hu a b ha hb)⟩
    · exact ⟨0, fun b hb => (he ⟨b, hb⟩).elim⟩
  choose u hu using fun x => slot (fun y => G.Adj x y ∧ r x < r y)
    (fun _ _ a b => hr.up a.1 b.1 a.2 b.2)
  choose d hd using fun x => slot (fun y => G.Adj x y ∧ 0 < r y ∧ r y < r x)
    (fun _ _ a b => hr.down a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2)
  let f (i : ℕ) : Port := if hi : i < n then (r ⟨i, hi⟩, u ⟨i, hi⟩, d ⟨i, hi⟩) else (0, 0, 0)
  have step (x y : Fin n) (e : G.Adj x y) (lt : r x < r y) : Arc x y (f x) (f y) := by
    simp only [f, x.isLt, y.isLt, dite_true, Fin.eta, Arc]
    exact ⟨lt, hu x y ⟨e, lt⟩, or_iff_not_imp_left.mpr fun hn =>
      hd y x ⟨e.symm, Nat.pos_of_ne_zero hn, lt⟩⟩
  refine ⟨f, fun x y e => ?_⟩
  exact (hr.ne e).lt_or_gt.imp (step x y e) (step y x e.symm)

private theorem covers_of_feasible {n : ℕ} {es : Edges} (hw : WellFormed (n, es))
    (hf : CaterpillarArboricityTwoFeasible (n, es)) : ∃ p, Covers p es := by
  obtain ⟨A, B, he, -, ha, hb⟩ := hf
  obtain ⟨a, ha⟩ := links_of_forest ha
  obtain ⟨b, hb⟩ := links_of_forest hb
  refine ⟨fun v c => if c then b v else a v, ?_⟩
  rintro ⟨x, y⟩ h
  obtain ⟨hx, hy, hn, -⟩ := hw.2 _ h
  have e : (Graph (n, es)).Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
    ⟨fun eq => hn (congrArg Fin.val eq), .inl h⟩
  rw [← he, sup_adj] at e
  rcases e with e | e
  · exact Or.inl (ha e)
  · exact Or.inr (hb e)

/-! ### The root and its two complete subgraphs -/

private def clique (a b c : ℕ) : Edges := [(0, a), (0, b), (0, c), (a, b), (a, c), (b, c)]
private def root : Edges := clique 1 2 3 ++ clique 4 5 6

private def base : Table
  | 0, false => (4, 4, 1)
  | 0, true => (4, 6, 3)
  | 1, false => (3, 0, 2)
  | 1, true => (0, 3, 0)
  | 2, false => (2, 1, 0)
  | 2, true => (0, 0, 0)
  | 3, false => (0, 2, 0)
  | 3, true => (3, 0, 0)
  | 4, false => (5, 5, 0)
  | 4, true => (0, 6, 0)
  | 5, false => (6, 0, 4)
  | 5, true => (0, 0, 0)
  | 6, false => (0, 5, 0)
  | 6, true => (5, 0, 0)
  | _, _ => (0, 0, 0)

private theorem covers_root {p : Table} (hp : ∀ i < 7, p i = base i) : Covers p root := by
  simp only [Covers, root, clique, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, OK, Link, hp 0 (by decide),
    hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide), hp 5 (by decide),
    hp 6 (by decide), Arc]
  simp [base]

private theorem no_three {f : ℕ → Port} {x a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ea : Link f x a) (eb : Link f x b) (ec : Link f x c)
    (pa : 0 < (f a).1) (pb : 0 < (f b).1) : (f c).1 = 0 := by
  unfold Link Arc at *
  omega

private theorem next_of_zero {f : ℕ → Port} {x y : ℕ} (e : Link f x y) (h : (f x).1 = 0) :
    (f x).2.1 = y := by
  unfold Link Arc at e
  omega

private theorem positive {f : ℕ → Port} {x y z : ℕ} (h : y ≠ z)
    (e : Link f x y) (d : Link f x z) : 0 < (f x).1 :=
  Nat.pos_of_ne_zero fun hz => h ((next_of_zero e hz).symm.trans (next_of_zero d hz))

private theorem Link.symm {f : ℕ → Port} {x y : ℕ} (h : Link f x y) : Link f y x := Or.symm h

private theorem triangle {f : ℕ → Port} {a b c : ℕ} (ha : Link f a b) (hb : Link f b c)
    (hc : Link f a c) : False := by
  grind only [Link, Arc]

private theorem square {f : ℕ → Port} {a b c d : ℕ} (hac : a ≠ c) (hbd : b ≠ d)
    (ha : Link f a b) (hb : Link f b c) (hc : Link f c d) (hd : Link f a d) : False := by
  unfold Link Arc at *
  omega

private theorem sides {p : Table} {x y : ℕ} (b : Bool) (h : OK p x y) :
    Link (p · b) x y ∨ Link (p · !b) x y := by
  cases b
  · exact h
  · exact Or.symm h

-- In each colour, at least one of the three neighbours must have positive rank.
private theorem busy {p : Table} {a b c : ℕ} (ha : 0 < a) (hb : a < b) (hc : b < c)
    (h : Covers p (clique a b c)) (k : Bool) :
    ∃ x, a ≤ x ∧ x ≤ c ∧ Link (p · k) 0 x ∧ 0 < (p x k).1 := by
  simp only [Covers, clique, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at h
  obtain ⟨ua, ub, uc, ab, ac, bc⟩ := h
  by_contra! bad
  have aux {x y z : ℕ} (hx : a ≤ x) (hx' : x ≤ c) (hy : a ≤ y) (hy' : y ≤ c)
      (hz : a ≤ z) (hz' : z ≤ c) (hne : y ≠ z) (ex : Link (p · k) 0 x)
      (ey : OK p 0 y) (ez : OK p 0 z) (xy : OK p x y) (xz : OK p x z) (yz : OK p y z) : False := by
    have leaf {u v : ℕ} (hu : a ≤ u) (hu' : u ≤ c) (hv : a ≤ v)
        (e : Link (p · k) 0 u) (d : OK p u v) : Link (p · !k) u v :=
      (sides k d).resolve_left fun t => (bad u hu hu' e).not_gt
        (positive (by omega : 0 ≠ v) e.symm t)
    have f := leaf hx hx' hy ex xy
    have g := leaf hx hx' hz ex xz
    have i := (sides k ey).resolve_left fun e => triangle f (leaf hy hy' hz e yz) g
    have j := (sides k ez).resolve_left fun e => triangle f (leaf hz hz' hy e
      (show OK p z y from Or.imp Link.symm Link.symm yz)).symm g
    exact square (by omega : 0 ≠ x) hne i f.symm g j
  have u := (sides k ua).resolve_left (aux le_rfl (by omega) hb.le hc.le
    (by omega) le_rfl hc.ne · ub uc ab ac bc)
  have v := (sides k ub).resolve_left (aux hb.le hc.le le_rfl (by omega) (by omega) le_rfl
    (by omega) · ua uc (Or.imp Link.symm Link.symm ab) bc ac)
  have w := (sides k uc).resolve_left (aux (by omega) le_rfl le_rfl (by omega) hb.le hc.le
    hb.ne · ua ub (Or.imp Link.symm Link.symm ac) (Or.imp Link.symm Link.symm bc) ab)
  exact triangle ((sides k ab).resolve_right fun e => triangle u e v)
    ((sides k bc).resolve_right fun e => triangle v e w)
    ((sides k ac).resolve_right fun e => triangle u e w)

private theorem root_leaf {p : Table} (h : Covers p root) {x : ℕ} (hx : 7 ≤ x) {k : Bool}
    (e : Link (p · k) 0 x) : (p x k).1 = 0 := by
  obtain ⟨a, _, ha, ea, pa⟩ := busy (a := 1) (b := 2) (c := 3) (by decide) (by decide)
    (by decide) (p := p) (fun _ he => h _ (List.mem_append_left _ he)) k
  obtain ⟨b, hb, hb', eb, pb⟩ := busy (a := 4) (b := 5) (c := 6) (by decide) (by decide)
    (by decide) (p := p) (fun _ he => h _ (List.mem_append_right _ he)) k
  exact no_three (by omega) (by omega) (by omega) ea eb e pa pb

/-! ### Broadcasting a signal and reading a triple -/

private def wire (s : ℕ) : Edges :=
  [(0, s), (0, s + 1), (0, s + 2), (s, s + 1), (s, s + 2), (s + 1, s + 3), (s + 2, s + 4)]

private def Forced (p : Table) (s : ℕ) (b : Bool) : Prop :=
  ∀ x, s + 5 ≤ x → OK p s x → ∀ y, y ≠ s → OK p x y → Link (p · b) x y

private theorem force_wire {p : Table} (h : Covers p root) {s : ℕ} (hs : 7 ≤ s)
    (w : Covers p (wire s)) : ∃ b, Forced p s b := by
  simp only [Covers, wire, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at w
  obtain ⟨e, e₁, e₂, h₁, h₂, t₁, t₂⟩ := w
  obtain ⟨b, eb⟩ : ∃ b, Link (p · b) 0 s := e.elim (fun a => ⟨false, a⟩) (fun a => ⟨true, a⟩)
  have other {i : ℕ} (hi : 0 < i) (d : OK p s i) : Link (p · !b) s i :=
    (sides b d).resolve_left fun a => (positive (by omega : 0 ≠ i) eb.symm a).ne'
      (root_leaf h hs eb)
  have arm {i j : ℕ} (hi : 7 ≤ i) (hj : 0 < j) (ei : OK p 0 i) (di : Link (p · !b) s i)
      (ti : OK p i j) (hne : s ≠ j) : 0 < (p i (!b)).1 := by
    have a := (sides b ei).resolve_right fun t => (positive (by omega : 0 ≠ s) t.symm di.symm).ne'
      (root_leaf h hi t)
    exact positive hne di.symm ((sides b ti).resolve_left fun t =>
      (positive (by omega : 0 ≠ j) a.symm t).ne' (root_leaf h hi a))
  have d₁ := other (by omega) h₁
  have d₂ := other (by omega) h₂
  have p₁ := arm (by omega) (by omega) e₁ d₁ t₁ (by omega)
  have p₂ := arm (by omega) (by omega) e₂ d₂ t₂ (by omega)
  refine ⟨b, fun x hx ex y hy ey => ?_⟩
  have d := other (by omega) ex
  have z := no_three (by omega) (by omega) (by omega) d₁ d₂ d p₁ p₂
  exact (sides b ey).resolve_right fun t => (positive hy.symm d.symm t).ne' z

private abbrev Triple := ℕ × ℕ × ℕ
private def signal (i : ℕ) := 7 + 5 * i
private def test (j : ℕ) (t : Triple) : Edges :=
  [(signal t.1, j + 1), (signal t.2.1, j + 2), (signal t.2.2, j + 3),
    (j, j + 1), (j, j + 2), (j, j + 3), (j + 1, j + 4), (j + 2, j + 5), (j + 3, j + 6)]

private def Below (k : ℕ) (t : Triple) := t.1 < k ∧ t.2.1 < k ∧ t.2.2 < k
private def Mixed (a : ℕ → Bool) (t : Triple) := ¬(a t.1 = a t.2.1 ∧ a t.1 = a t.2.2)

private theorem OK.symm {p : Table} {x y : ℕ} (h : OK p x y) : OK p y x :=
  Or.imp Link.symm Link.symm h

private theorem mixed_of_test {p : Table} {a : ℕ → Bool} {k j : ℕ} {t : Triple}
    (hs : ∀ i < k, Forced p (signal i) (a i)) (hj : signal k ≤ j) (ht : Below k t)
    (h : Covers p (test j t)) : Mixed a t := by
  simp only [Covers, test, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at h
  obtain ⟨e₁, e₂, e₃, c₁, c₂, c₃, d₁, d₂, d₃⟩ := h
  have arm {i x y : ℕ} (hi : i < k) (hx : j < x) (hy : j < y) (e : OK p (signal i) x)
      (c : OK p j x) (d : OK p x y) : Link (p · (a i)) j x ∧ 0 < (p x (a i)).1 := by
    have lt : signal i + 5 ≤ j := by unfold signal at *; omega
    have f := hs i hi x (by omega) e
    have g := f j (by omega) c.symm
    exact ⟨g.symm, positive hy.ne g (f y (by omega) d)⟩
  obtain ⟨h₁, p₁⟩ := arm ht.1 (by omega) (by omega) e₁ c₁ d₁
  obtain ⟨h₂, p₂⟩ := arm ht.2.1 (by omega) (by omega) e₂ c₂ d₂
  obtain ⟨h₃, p₃⟩ := arm ht.2.2 (by omega) (by omega) e₃ c₃ d₃
  rintro ⟨ha, hb⟩
  rw [← ha] at h₂ p₂
  rw [← hb] at h₃ p₃
  exact p₃.ne' (no_three (by omega) (by omega) (by omega) h₁ h₂ h₃ p₁ p₂)

/-! ### Assigning the slots -/

private def wirePorts (s : ℕ) (b : Bool) (d : ℕ) (c : Bool) : Port :=
  if c = b then (0, 0, 0) else match d with
  | 0 => (2, s + 2, s + 1)
  | 1 => (1, s, 0)
  | 2 => (3, 0, s)
  | 3 => (0, s + 1, 0)
  | _ => (0, s + 2, 0)

private theorem covers_wire {p : Table} {s : ℕ} {b : Bool} (hr : p 0 = base 0)
    (hp : ∀ d < 5, p (s + d) = wirePorts s b d) : Covers p (wire s) := by
  have h0 : p s = wirePorts s b 0 := hp 0 (by decide)
  cases b <;> simp [Covers, wire, OK, Link, Arc, hr, h0, hp 1 (by decide), hp 2 (by decide),
    hp 3 (by decide), hp 4 (by decide), wirePorts, base]

-- The first arm uses the lower slot and the third the upper. Give the second arm the upper
-- slot when it agrees with the first, and the lower one otherwise.
private def testPorts (j : ℕ) (a : ℕ → Bool) (t : Triple) (d : ℕ) (c : Bool) : Port :=
  match d with
  | 0 => (2, if c = a t.1 && c = a t.2.1 then j + 2 else j + 3,
      if c = a t.1 then j + 1 else j + 2)
  | 1 => if c = a t.1 then (1, j, 0) else (0, signal t.1, 0)
  | 2 => if c = a t.2.1 then
      (if c = a t.1 then (3, 0, j) else (1, j, 0)) else (0, signal t.2.1, 0)
  | 3 => if c = a t.2.2 then (3, 0, j) else (0, signal t.2.2, 0)
  | 4 => (0, j + 1, 0)
  | 5 => (0, j + 2, 0)
  | _ => (0, j + 3, 0)

private theorem covers_test {p : Table} {j k : ℕ} {a : ℕ → Bool} {t : Triple}
    (hs : ∀ i < k, p (signal i) = wirePorts (signal i) (a i) 0) (ht : Below k t)
    (hp : ∀ d < 7, p (j + d) = testPorts j a t d) (hm : Mixed a t) : Covers p (test j t) := by
  have h0 : p j = testPorts j a t 0 := hp 0 (by decide)
  simp only [Covers, test, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, OK, Link, h0, hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide),
    hp 5 (by decide), hp 6 (by decide), hs _ ht.1, hs _ ht.2.1, hs _ ht.2.2]
  unfold Mixed at hm
  simp only [testPorts, wirePorts, Arc]
  generalize a t.1 = b, a t.2.1 = c, a t.2.2 = d at *
  cases b <;> cases c <;> cases d <;> simp_all

/-! ### Putting the blocks together

The larger endpoint of every edge belongs to the block that generated it. In particular,
repeated tests and even repeated inputs to a single test cannot give duplicate edges.
-/

private def Good (l u : ℕ) (es : Edges) :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < e.2 ∧ l ≤ e.2 ∧ e.2 < u

private theorem Good.append {l m u : ℕ} {es ds : Edges} (he : Good l m es) (hd : Good m u ds)
    (hl : l ≤ m) (hu : m ≤ u) : Good l u (es ++ ds) := by
  rw [Good, List.nodup_append]
  refine ⟨⟨he.1, hd.1, ?_⟩, ?_⟩
  · rintro x hx _ hy rfl
    exact (he.2 _ hx).2.2.not_ge (hd.2 _ hy).2.1
  · intro e h
    rcases List.mem_append.mp h with a | a
    · have := he.2 e a
      omega
    · have := hd.2 e a
      omega

private theorem good_blocks {f : ℕ → Edges} {l w m : ℕ}
    (h : ∀ i < m, Good (l + w * i) (l + w * i + w) (f i)) :
    Good l (l + w * m) ((List.range m).flatMap f) := by
  induction m with
  | zero => simp [Good]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Nat.mul_succ,
      ← Nat.add_assoc]
    exact (ih fun i hi => h i (by omega)).append (h m (by omega)) (by omega) (by omega)

private theorem good_wire (s : ℕ) (hs : 7 ≤ s) : Good s (s + 5) (wire s) := by
  simp [Good, wire, List.nodup_cons]
  omega

private theorem good_test {k j : ℕ} {t : Triple} (hj : signal k ≤ j) (ht : Below k t) :
    Good j (j + 7) (test j t) := by
  unfold Below at ht
  unfold signal at hj
  simp [Good, test, signal, List.nodup_cons]
  omega

private def network (k m : ℕ) (t : ℕ → Triple) : CaterpillarArboricityTwoInstance :=
  (signal k + 7 * m, (root ++ (List.range k).flatMap (fun i => wire (signal i))) ++
    (List.range m).flatMap (fun i => test (signal k + 7 * i) (t i)))

private theorem wellFormed_network {k m : ℕ} {t : ℕ → Triple} (ht : ∀ i < m, Below k (t i)) :
    WellFormed (network k m t) := by
  have hr : Good 0 7 root := by simp [Good, root, clique]
  have hw := good_blocks (l := 7) (w := 5) (m := k) (f := fun i => wire (signal i))
    (fun i _ => good_wire (signal i) (by unfold signal; omega))
  have hd := good_blocks (l := signal k) (w := 7) (m := m)
    (f := fun i => test (signal k + 7 * i) (t i)) (fun i hi => good_test (by omega) (ht i hi))
  have h : Good 0 (signal k + 7 * m) (network k m t).2 :=
    (hr.append hw (by decide) (by omega)).append hd (Nat.zero_le _) (Nat.le_add_right _ _)
  refine ⟨h.1, fun e he => ?_⟩
  obtain ⟨hlt, -, hu⟩ := h.2 e he
  exact ⟨hlt.trans hu, hu, hlt.ne, fun h' => hlt.asymm (h.2 _ h').1⟩

private def ports (a : ℕ → Bool) (k : ℕ) (t : ℕ → Triple) (x : ℕ) : Bool → Port :=
  if x < 7 then base x else if x < signal k then
    let i := (x - 7) / 5
    wirePorts (signal i) (a i) ((x - 7) % 5)
  else
    let i := (x - signal k) / 7
    testPorts (signal k + 7 * i) a (t i) ((x - signal k) % 7)

private theorem covers_network (p : Table) (k m : ℕ) (t : ℕ → Triple) :
    Covers p (network k m t).2 ↔ (Covers p root ∧ ∀ i < k, Covers p (wire (signal i))) ∧
      ∀ i < m, Covers p (test (signal k + 7 * i) (t i)) := by
  simp only [network, Covers, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range]

private theorem network_iff {k m : ℕ} {t : ℕ → Triple} (ht : ∀ i < m, Below k (t i)) :
    CaterpillarArboricityTwoFeasible (network k m t) ↔ ∃ a, ∀ i < m, Mixed a (t i) := by
  constructor
  · intro hf
    obtain ⟨p, h⟩ := covers_of_feasible (wellFormed_network ht) hf
    obtain ⟨⟨hr, hw⟩, hd⟩ := (covers_network p k m t).mp h
    have aux (i : ℕ) : ∃ b, i < k → Forced p (signal i) b := by
      by_cases hi : i < k
      · obtain ⟨b, hb⟩ := force_wire hr (by unfold signal; omega) (hw i hi)
        exact ⟨b, fun _ => hb⟩
      · exact ⟨false, fun h => (hi h).elim⟩
    choose a ha using aux
    exact ⟨a, fun i hi => mixed_of_test ha (by omega) (ht i hi) (hd i hi)⟩
  · rintro ⟨a, ha⟩
    let p := ports a k t
    have hr (x : ℕ) (hx : x < 7) : p x = base x := ite_eq_left hx
    have hw (i : ℕ) (hi : i < k) (d : ℕ) (hd : d < 5) :
        p (signal i + d) = wirePorts (signal i) (a i) d := by
      simp only [p, ports, signal, ite_eq_right (show ¬7 + 5 * i + d < 7 by omega),
        ite_eq_left (show 7 + 5 * i + d < 7 + 5 * k by omega),
        show (7 + 5 * i + d - 7) / 5 = i by omega, show (7 + 5 * i + d - 7) % 5 = d by omega]
    apply feasible_of_covers
    apply (covers_network p k m t).mpr
    refine ⟨⟨covers_root hr, fun i hi => covers_wire (hr 0 (by decide)) (hw i hi)⟩, ?_⟩
    intro i hi
    refine covers_test (fun x hx => hw x hx 0 (by decide)) (ht i hi) ?_ (ha i hi)
    intro d hd
    have hb : 7 ≤ signal k := by unfold signal; omega
    simp only [p, ports, ite_eq_right (show ¬signal k + 7 * i + d < 7 by omega),
      ite_eq_right (show ¬signal k + 7 * i + d < signal k by omega),
      show (signal k + 7 * i + d - signal k) / 7 = i by omega,
      show (signal k + 7 * i + d - signal k) % 7 = d by omega]

/-! ### Encoding 3-COLOR by the tests -/

open Cslib.Complexity.Karp

private def flag (v c : ℕ) := 3 * v + c + 1
private def vertexTest (v : ℕ) : Triple := (flag v 0, flag v 1, flag v 2)
private def edgeTests (e : ℕ × ℕ) : List Triple :=
  (List.finRange 3).map fun c : Fin 3 => (0, flag e.1 c, flag e.2 c)

private def tests (n m : ℕ) (e : ℕ → ℕ × ℕ) : List Triple :=
  (List.range n).map vertexTest ++ (List.range m).flatMap fun i => edgeTests (e i)

private theorem tests_iff (P : Triple → Prop) (n m : ℕ) (e : ℕ → ℕ × ℕ) :
    (∀ t ∈ tests n m e, P t) ↔ (∀ v < n, P (vertexTest v)) ∧
      ∀ i < m, ∀ c : Fin 3, P (0, flag (e i).1 c, flag (e i).2 c) := by
  simp only [tests, edgeTests, List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_map, List.mem_finRange, List.mem_range, forall_const]

private theorem test_bounds {n m : ℕ} {e : ℕ → ℕ × ℕ}
    (hb : ∀ i < m, (e i).1 < n ∧ (e i).2 < n) :
    ∀ t ∈ tests n m e, Below (3 * n + 1) t := by
  rw [tests_iff]
  constructor
  · intro v hv
    simp only [Below, vertexTest, flag]
    omega
  · intro i hi c
    obtain ⟨h₁, h₂⟩ := hb i hi
    simp only [Below, flag]
    omega

private theorem tests_correct {n m : ℕ} {e : ℕ → ℕ × ℕ}
    (hb : ∀ i < m, (e i).1 < n ∧ (e i).2 < n) :
    (∃ a, ∀ t ∈ tests n m e, Mixed a t) ↔
      ∃ f : ℕ → Fin 3, ∀ i < m, f (e i).1 ≠ f (e i).2 := by
  simp only [tests_iff]
  constructor
  · rintro ⟨a, hv, he⟩
    let f (v : ℕ) : Fin 3 := if a 0 = a (flag v 0) then 0 else
      if a 0 = a (flag v 1) then 1 else 2
    have pick (v : ℕ) (h : v < n) : a 0 = a (flag v (f v)) := by
      have h' := hv v h
      simp only [Mixed, vertexTest] at h'
      unfold f
      split_ifs
      · assumption
      · assumption
      · change a 0 = a (flag v 2)
        cases h0 : a 0 <;> simp_all
    refine ⟨f, fun i hi eq => ?_⟩
    exact he i hi (f (e i).1) ⟨pick _ (hb i hi).1, by rw [eq]; exact pick _ (hb i hi).2⟩
  · rintro ⟨f, hf⟩
    let a (i : ℕ) := decide (i = 0 ∨ (f ((i - 1) / 3)).val = (i - 1) % 3)
    have atFlag (v c : ℕ) (hc : c < 3) : a (flag v c) = decide ((f v).val = c) := by
      have hz : flag v c ≠ 0 := by unfold flag; omega
      simp only [a, hz, false_or, show (flag v c - 1) / 3 = v by unfold flag; omega,
        show (flag v c - 1) % 3 = c by unfold flag; omega]
    refine ⟨a, fun v _ => ?_, fun i hi c => ?_⟩
    · simp only [Mixed, vertexTest, atFlag _ 0 (by decide), atFlag _ 1 (by decide),
        atFlag _ 2 (by decide)]
      have := (f v).isLt
      grind
    · simp only [Mixed, show a 0 = true by simp [a], atFlag _ _ c.isLt, eq_comm (a := true),
        decide_eq_true_eq]
      exact fun h => hf i hi (Fin.ext (h.1.trans h.2.symm))

/-! ### Reading and writing the two tables

Use the public binary CSP transducer to frame the unary graph. Its domain list gives the
vertex count, its constraint list gives the edge count and the first two fields of each
constraint are the endpoints. No iteration uses a binary field as an unbounded loop count.
-/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private abbrev Bits := List Bool
private def count (s : Bits) := (frameMarks s).length
private def row (s : Bits) (i : ℕ) := frameAt (encodeNat i) s
private def ends (s : Bits) (i : ℕ) : ℕ × ℕ :=
  let r := row s i
  (decodeNat (firstFrame r), decodeNat (firstFrame (afterFrame r)))

private def tripleAt (s : Bits) (i : ℕ) : Triple :=
  ((ends s i).1, (ends s i).2, decodeNat (afterFrame (afterFrame (row s i))))

private def tableBits (x : Bits) :=
  bitEncode (tests (count (firstFrame x)) (count (afterFrame x)) (ends (afterFrame x)))

private def output (x : Bits) :=
  bitEncode (network (3 * count (firstFrame x) + 1) (count (tableBits x)) (tripleAt (tableBits x)))

private theorem count_encode {α : Type} [BitstringEncoding α] (l : List α) :
    count (bitEncode l) = l.length := by
  have h : bitEncode l = ((l.map bitEncode).map delimit).flatten := by
    rw [bitEncode_eq_flatMap, List.map_map, List.flatMap_def]
    rfl
  simp only [count, h, frameMarks_frames, List.length_replicate, List.length_map]

private theorem row_decode {α : Type} [BitstringEncoding α] (l : List α) (i : ℕ)
    (hi : i < l.length) : bitDecode (row (bitEncode l) i) = some l[i] := by
  have h := frameAt_decode (bitDecode_bitEncode l) (j := encodeNat i) (by simpa using hi)
  simpa [row] using h

private theorem ends_decode {α : Type} [BitstringEncoding α] {s : Bits} {i u v : ℕ} {a : α}
    (h : bitDecode (row s i) = some (u, v, a)) : ends s i = (u, v) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj (decode_pair_fields h₂).1)

private theorem table_correct (k : ℕ) (ts : List Triple) (ht : ∀ t ∈ ts, Below k t) :
    caterpillarArboricityTwoDec
      (bitEncode (network k (count (bitEncode ts)) (tripleAt (bitEncode ts)))) = true ↔
        ∃ a, ∀ t ∈ ts, Mixed a t := by
  have atRow (i : ℕ) (hi : i < ts.length) : tripleAt (bitEncode ts) i = ts[i] := by
    have h := row_decode ts i hi
    have he := ends_decode h
    have hu := (decode_pair_fields (decode_pair_fields h).2).2
    change some (decodeNat (afterFrame (afterFrame (row (bitEncode ts) i)))) = some ts[i].2.2 at hu
    rw [tripleAt, he, Option.some.inj hu]
    rfl
  have h : ∀ i < ts.length, Below k (tripleAt (bitEncode ts) i) := by
    intro i hi
    rw [atRow i hi]
    exact ht _ (List.getElem_mem hi)
  simp only [count_encode, caterpillarArboricityTwoDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_network h, true_and, network_iff h, List.forall_mem_iff_getElem]
  exact exists_congr fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [atRow i hi]

private theorem output_correct {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = caterpillarArboricityTwoDec (output (reduceCsp (encodeE n es))) := by
  let rs := es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)
  let e := ends (bitEncode rs)
  have readEdge (i : ℕ) (hi : i < es.length) : e i = es[i] := by
    have h := row_decode rs i (by simpa [rs] using hi)
    simp only [rs, List.getElem_map] at h
    exact ends_decode h
  have bounds : ∀ i < es.length, (e i).1 < n ∧ (e i).2 < n := by
    intro i hi
    rw [readEdge i hi]
    exact ⟨(hb _ (List.getElem_mem hi)).1, (hb _ (List.getElem_mem hi)).2.1⟩
  have fields : reduceCsp (encodeE n es) =
      delimit (bitEncode (List.replicate n cspColors)) ++ bitEncode rs := by
    rw [reduceCsp, decodeE_encodeE]
    rfl
  have len : rs.length = es.length := by simp [rs]
  have valid : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right valid,
    colorable_iff_exists_colProper hb, fields]
  simp only [output, tableBits, firstFrame_delimit, afterFrame_delimit,
    count_encode (List.replicate n cspColors), count_encode rs, List.length_replicate, len]
  rw [table_correct _ _ (test_bounds bounds), tests_correct bounds]
  simp only [ColProper, List.forall_mem_iff_getElem]
  exact exists_congr fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [readEdge i hi]

/-! ### Polynomial-time construction -/

private def Binary (n : Bits → ℕ) := IsPolyTime (fun x => encodeNat (n x))

private theorem fixed (k : ℕ) : Binary (fun _ => k) := polyConst (encodeNat k)

private theorem Binary.add {n m : Bits → ℕ} (hn : Binary n) (hm : Binary m) :
    Binary (fun x => n x + m x) := by
  unfold Binary at *
  simpa only [decode_encodeNat] using polyEncodeAdd hn hm

private theorem Binary.scale {n : Bits → ℕ} (hn : Binary n) (k : ℕ) :
    Binary (fun x => k * n x) := by
  unfold Binary at *
  simpa only [decode_encodeNat] using polyEncodeMul (polyConst (encodeNat k)) hn

private theorem binary_length {x : Bits → Bits} (h : IsPolyTime x) :
    Binary (fun s => (x s).length) := by
  have un (b : Bits) : firstFrame (delimit b) = b := by simpa using firstFrame_delimit b []
  simpa only [Binary, Function.comp_def, un] using
    (h.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame

private theorem binary_read {x : Bits → Bits} (h : IsPolyTime x) :
    Binary (fun s => decodeNat (x s)) := by
  simpa [Binary, decode_encodeNat] using polyEncodeAdd h (polyConst (encodeNat 0))

private theorem marks_poly {x : Bits → Bits} (h : IsPolyTime x) :
    IsPolyTime (fun s => frameMarks (x s)) := h.comp (polyScan _ _ _)

private theorem unary_count {x : Bits → Bits} (h : IsPolyTime x) :
    IsPolyTime (fun s => List.replicate (count (x s)) false) := by
  simpa [Function.comp_def, count] using (marks_poly h).comp (polySize Polynomial.X)

private theorem binary_row {x : Bits → Bits} {i : Bits → ℕ} (h : IsPolyTime x) (hi : Binary i) :
    IsPolyTime (fun s => row (x s) (i s)) := polyFrameAt hi h

private theorem binary_ends {x : Bits → Bits} {i : Bits → ℕ} (h : IsPolyTime x) (hi : Binary i) :
    Binary (fun s => (ends (x s) (i s)).1) ∧ Binary (fun s => (ends (x s) (i s)).2) := by
  have r := binary_row h hi
  exact ⟨binary_read (r.comp polyFirstFrame), binary_read ((r.comp polyAfterFrame).comp
    polyFirstFrame)⟩

private theorem Binary.flagCode {n : Bits → ℕ} (hn : Binary n) (c : ℕ) :
    Binary (fun s => flag (n s) c) := ((hn.scale 3).add (fixed c)).add (fixed 1)

private theorem polyTriple {u v w : Bits → ℕ} (hu : Binary u) (hv : Binary v) (hw : Binary w) :
    IsPolyTime fun s => delimit (bitEncode (u s, v s, w s)) :=
  (polyPack hu (polyPack hv hw)).comp polyDelimit

private theorem polyTable : IsPolyTime tableBits := by
  unfold tableBits
  simp only [tests, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
  have i := binary_length polyFirstFrame
  apply polyAppend
  · apply polyFlatMapRange (unary_count polyFirstFrame)
    exact polyTriple (i.flagCode 0) (i.flagCode 1) (i.flagCode 2)
  · apply polyFlatMapRange (unary_count polyAfterFrame)
    obtain ⟨a, b⟩ := binary_ends (polyAfterFrame.comp polyAfterFrame) i
    have each (c : ℕ) := polyTriple (fixed 0) (a.flagCode c) (b.flagCode c)
    exact polyAppend (each 0) (polyAppend (each 1) (polyAppend (each 2) (polyConst [])))

private def emit (e : ℕ × ℕ) := delimit (bitEncode e)

private theorem writeEdge {u v : Bits → ℕ} (hu : Binary u) (hv : Binary v) :
    IsPolyTime fun s => emit (u s, v s) := (polyPack hu hv).comp polyDelimit

private theorem polyWire {x : Bits → ℕ} (h : Binary x) :
    IsPolyTime fun s => (wire (x s)).flatMap emit := by
  have off (d : ℕ) := h.add (fixed d)
  exact polyAppend (writeEdge (fixed 0) h) <|
    polyAppend (writeEdge (fixed 0) (off 1)) <|
    polyAppend (writeEdge (fixed 0) (off 2)) <|
    polyAppend (writeEdge h (off 1)) <|
    polyAppend (writeEdge h (off 2)) <|
    polyAppend (writeEdge (off 1) (off 3)) <|
    polyAppend (writeEdge (off 2) (off 4)) (polyConst [])

private theorem Binary.signalCode {i : Bits → ℕ} (hi : Binary i) : Binary (fun s => signal (i s)) :=
  (fixed 7).add (hi.scale 5)

private theorem polyTest {x : Bits → Bits} {j i : Bits → ℕ} (h : IsPolyTime x) (hj : Binary j)
    (hi : Binary i) : IsPolyTime fun s => (test (j s) (tripleAt (x s) (i s))).flatMap emit := by
  obtain ⟨a, b⟩ := binary_ends h hi
  have c := binary_read (((binary_row h hi).comp polyAfterFrame).comp polyAfterFrame)
  have off (d : ℕ) := hj.add (fixed d)
  exact polyAppend (writeEdge a.signalCode (off 1)) <|
    polyAppend (writeEdge b.signalCode (off 2)) <|
    polyAppend (writeEdge c.signalCode (off 3)) <|
    polyAppend (writeEdge hj (off 1)) <|
    polyAppend (writeEdge hj (off 2)) <|
    polyAppend (writeEdge hj (off 3)) <|
    polyAppend (writeEdge (off 1) (off 4)) <|
    polyAppend (writeEdge (off 2) (off 5)) <|
    polyAppend (writeEdge (off 3) (off 6)) (polyConst [])

private theorem polyOutput : IsPolyTime output := by
  let k (x : Bits) := 3 * count (firstFrame x) + 1
  have hk : Binary k := ((binary_length (marks_poly polyFirstFrame)).scale 3).add (fixed 1)
  have hm := binary_length (marks_poly polyTable)
  have hn : Binary (fun s => signal (k s) + 7 * count (tableBits s)) :=
    hk.signalCode.add (hm.scale 7)
  have unary : IsPolyTime fun s => List.replicate (k s) false := by
    have h := unary_count polyFirstFrame
    simp only [k, show ∀ n : ℕ, 3 * n = n + n + n by intro n; omega, List.replicate_add]
    exact polyAppend (polyAppend (polyAppend h h) h) (polyConst [false])
  have hem : IsPolyTime fun x => bitEncode (network (k x) (count (tableBits x))
      (tripleAt (tableBits x))).2 := by
    simp only [network, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_assoc]
    have i := binary_length polyFirstFrame
    refine polyAppend (polyAppend (polyConst (root.flatMap emit)) ?_) ?_
    · apply polyFlatMapRange unary
      exact polyWire i.signalCode
    · apply polyFlatMapRange (unary_count polyTable)
      have ka : Binary (fun s => k (afterFrame s)) := by
        unfold Binary at hk ⊢
        exact polyAfterFrame.comp hk
      exact polyTest (polyAfterFrame.comp polyTable) (ka.signalCode.add (i.scale 7)) i
  exact polyPack hn hem

/-- **SAT reduces to CATERPILLAR ARBORICITY AT MOST 2.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Shermer (1996), Theorem 3.2; ISGCI gc_732. -/
public theorem satDec_polyManyOneRed_caterpillarArboricityTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec caterpillarArboricityTwoDec := by
  refine ⟨output ∘ reduceCsp ∘ reduceCol,
    (isPolyTime_reduceCol.comp isPolyTime_reduceCsp).comp polyOutput, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx]
  exact output_correct hb

end MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo
