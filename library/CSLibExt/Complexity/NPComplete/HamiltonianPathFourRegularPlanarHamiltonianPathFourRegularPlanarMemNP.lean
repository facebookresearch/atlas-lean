/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeMemNP
import Mathlib.Data.Finset.Sort
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck

/-!
# Hamiltonian path in 4-regular planar graphs belongs to NP

The proof of `hamiltonianPathFourRegularPlanar_mem_NP` uses one row per vertex. It gives
the vertex number, its position on the path, its horizontal rank and its insertion time.
A vertex may attach to earlier neighbors only if they are visible from above. The verifier
checks this by comparing ranks. Exponentially spaced heights realize any such layout.

Conversely, signed crossings of vertical rays in a planar drawing give an order on the
exposed vertices. Removing one vertex at a time and reversing the removals gives a layout.
Since every vertex occurs in the edge list, the table has quadratic encoded size.
-/

@[expose] public section Frozen

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance Graph)

open Classical in
/-- Well-formedness of an instance: a well-formed HAMILTONIAN PATH instance (`0 < n`, a simple
graph given by an edge list) that is planar and 4-regular. -/
def WellFormed (i : HamiltonianPathUndirectedInstance) : Prop :=
  HamiltonianPathUndirected.WellFormed i ∧ (Graph i).IsPlanar ∧ (Graph i).IsRegularOfDegree 4

open Classical in
/-- HAMILTONIAN PATH on 4-regular planar graphs as a decision problem over bitstrings. -/
noncomputable def hamiltonianPathFourRegularPlanarDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianPathUndirectedInstance) x with
  | some i => decide (WellFormed i ∧
      HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar

end Frozen

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar

open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance Graph)
open FiveColor

section Drawings

variable {V : Type} {G : SimpleGraph V}

/-! ### Signed crossings of vertical rays -/

private structure Chart (V : Type) where
  m : V → V → ℤ
  r : V → V → V → ℤ

private def Chart.turn (C : Chart V) (v a b : V) : ℤ :=
  C.m a v + C.r v b a + C.m b a - C.m b v - C.r v a b

private def Law (o : V → V → ℤ) (A : V → Prop) : Prop :=
  (∀ a b, A a → A b → a ≠ b → 0 ≤ o a b ∧ o a b + o b a = 1) ∧
  ∀ a b c, A a → A b → A c → a ≠ b → b ≠ c → a ≠ c →
    o a b + o b c ≤ o a c + 1

private def Balance (C : Chart V) (a b c d : V) : Prop :=
  C.r a b c - C.r a b d - C.r c d a + C.r c d b =
    C.m a c - C.m b c - C.m a d + C.m b d

private noncomputable def chart (D : Drawing G) : Chart V where
  m a b := tick (D.x a < D.x b)
  r a b c := rayEdge D a b (D.x c) (D.y c)

private theorem cut_value (D : Drawing G) {p q a b : V}
    (hpq : G.Adj p q) (hab : G.Adj a b) (hx : D.x p < D.x q)
    (ha : a ≠ p) (ha' : a ≠ q) :
    cut D p q (D.x p) (D.x q) a =
      (chart D).m p a - (chart D).m q a - (chart D).r p q a := by
  have h₁ := D.xinj.ne ha
  have h₂ := D.xinj.ne ha'
  have hs : D.x p < D.x a → D.x a < D.x q → D.height p q (D.x a) ≠ D.y a := by
    intro l r e
    have hd : ({p, q} : Set V) ≠ {a, b} := by
      intro h
      have : a ∈ ({p, q} : Set V) := h.symm ▸ Set.mem_insert a _
      simp [ha, ha'] at this
    obtain ⟨w, hw, _, he⟩ := shared_of_equal D hpq hab hd
      (show Span D p q (D.x a) from ⟨min_le_of_left_le l.le, le_max_of_le_right r.le⟩)
      (by simp [Span]) (e.trans (D.height_left a b).symm)
    rw [D.xinj he] at hw
    simp [ha, ha'] at hw
  simp only [chart, cut, rayEdge, tick]
  split_ifs <;> grind

private theorem balanced (D : Drawing G) {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : Balance (chart D) a b c d := by
  have aux (p q : V) (hpq : G.Adj p q) (hx : D.x p < D.x q)
      (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q) :
      Balance (chart D) a b p q := by
    have h := edge_diff D (p := p) (q := q) hab.ne hx.le (by
      intro z lo hi hz he
      have hd : ({p, q} : Set V) ≠ {a, b} := by
        intro e
        have hm : a ∈ ({p, q} : Set V) := e.symm ▸ Set.mem_insert a _
        simp [ap, aq] at hm
      obtain ⟨w, h, k, _⟩ := shared_of_equal D hpq hab hd
        ⟨min_le_of_left_le lo, le_max_of_le_right hi⟩ hz he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h k
      grind)
    rw [D.height_left, D.height_right hpq.ne, cut_value D hpq hab hx ap aq,
      cut_value D hpq hab.symm hx bp bq] at h
    have flip (i j : V) (hne : i ≠ j) : (chart D).m i j + (chart D).m j i = 1 := by
      have := D.xinj.ne hne
      simp only [chart, tick]
      split_ifs <;> grind
    have := flip a p ap
    have := flip a q aq
    have := flip b p bp
    have := flip b q bq
    unfold Balance
    change (chart D).r a b q - (chart D).r a b p = _ at h
    omega
  rcases lt_or_gt_of_ne (D.xinj.ne hcd.ne) with hl | hr
  · exact aux c d hcd hl hac had hbc hbd
  have h := aux d c hcd.symm hr had hac hbd hbc
  simp only [Balance, chart, rayEdge_rev D hcd.ne] at h ⊢
  omega

private noncomputable def radial (D : Drawing G) (v a b : V) : Prop :=
  (D.x a < D.x v ∧ D.x v < D.x b) ∨
    ((D.x a < D.x v ↔ D.x b < D.x v) ∧ D.slope v a < D.slope v b)

private theorem radial_pair (D : Drawing G) {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b)
    (hne : a ≠ b) :
    (chart D).turn v a b = tick (radial D v a b) ∧
      (radial D v a b ↔ ¬radial D v b a) := by
  have xv := D.xinj.ne ha.ne
  have xw := D.xinj.ne hb.ne
  have xab := D.xinj.ne hne
  have dif : (D.x a < D.x v ↔ D.x b < D.x v) → D.slope v a ≠ D.slope v b := by
    intro same e
    have hd : ({v, a} : Set V) ≠ {v, b} := by
      intro h
      have hm : a ∈ ({v, b} : Set V) := h ▸ Set.mem_insert_of_mem _ rfl
      simp [ha.ne.symm, hne] at hm
    have aux (t : ℝ) (ht : Span D v a t) (hu : Span D v b t) : t = D.x v := by
      obtain ⟨w, hw, hw', h⟩ := shared_of_equal D ha hb hd ht hu (by simp [Drawing.height, e])
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
      grind
    by_cases h : Span D v b (D.x a)
    · exact xv (aux _ (by simp [Span]) h).symm
    · exact xw (aux _ (by
        simp only [Span, min_le_iff, le_max_iff] at h ⊢
        grind) (by simp [Span])).symm
  have ht (a b : V) (h : v ≠ a) :
      D.y a < D.height v b (D.x a) ↔
        (D.x v < D.x a ∧ D.slope v a < D.slope v b) ∨
        (D.x a < D.x v ∧ D.slope v b < D.slope v a) := by
    rw [← D.height_right h, Drawing.height, Drawing.height, add_lt_add_iff_left]
    rcases lt_or_gt_of_ne (D.xinj.ne h) with l | l
    · simp [mul_lt_mul_iff_right₀ (sub_pos.mpr l), l, l.not_gt]
    · simp only [l, l.not_gt, false_and, true_and, false_or]
      constructor
      · exact fun h => lt_of_not_ge fun e =>
          h.not_ge (mul_le_mul_of_nonpos_left e (sub_nonpos.mpr l.le))
      · exact fun h => mul_lt_mul_of_neg_left h (sub_neg.mpr l)
  simp only [Chart.turn, chart, rayEdge, ht a b ha.ne, ht b a hb.ne, radial, tick]
  rcases lt_or_gt_of_ne xv with h | h <;> rcases lt_or_gt_of_ne xw with k | k <;>
    rcases lt_or_gt_of_ne xab with l | l <;>
    simp [h, h.not_gt, h.not_ge, k, k.not_gt, k.not_ge, l, l.not_gt, l.not_ge] <;> grind

private theorem radial_law (D : Drawing G) (v : V) :
    Law ((chart D).turn v) (G.Adj v) := by
  constructor
  · intro a b ha hb hne
    obtain ⟨h, e⟩ := radial_pair D ha hb hne
    rw [h, (radial_pair D hb ha hne.symm).1, e]
    simp only [tick]
    split_ifs <;> omega
  intro a b c ha hb hc hab hbc hac
  rw [(radial_pair D ha hb hab).1, (radial_pair D hb hc hbc).1,
    (radial_pair D ha hc hac).1]
  have := D.xinj.ne ha.ne
  have := D.xinj.ne hb.ne
  have := D.xinj.ne hc.ne
  simp only [tick, radial]
  split_ifs <;> grind

/-! ### Moving the exposed boundary past a vertex -/

private def shift (C : Chart V) (u : V → V → ℤ) : Chart V where
  m a b := C.m a b - u a b + u b a
  r a b c := C.r a b c - u a c + u b c

private theorem turn_shift (C : Chart V) (u : V → V → ℤ) (v a b : V) :
    (shift C u).turn v a b = C.turn v a b - u a v + u b v := by
  simp only [Chart.turn, shift]
  ring

-- On the exposed set F, the matrix m orders vertices from left to right.
-- The entry r a b c counts signed crossings of edge ab by the upward ray from c.
-- Moving rays changes these numbers but preserves the balance equation for disjoint edges.
private structure State (G : SimpleGraph V) (S : Finset V) (F : V → Prop)
    (C : Chart V) : Prop where
  sub : ∀ a, F a → a ∈ S
  sym : ∀ a b, a ≠ b → C.m a b + C.m b a = 1
  rev : ∀ a b c, G.Adj a b → C.r a b c = -C.r b a c
  bal : ∀ a b c d, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    Balance C a b c d
  free : ∀ a b c, a ∈ S → b ∈ S → F c → G.Adj a b → a ≠ c → b ≠ c → C.r a b c = 0
  rot : ∀ v ∈ S, Law (C.turn v) (fun a => a ∈ S ∧ G.Adj v a)
  line : Law C.m F

variable {S : Finset V} {F : V → Prop} {C : Chart V} {v : V}

open Classical in
private noncomputable def move {G : SimpleGraph V} (C : Chart V) (F : V → Prop) (v : V)
    (a c : V) : ℤ :=
  if F c ∨ ¬G.Adj v c then 0 else C.m a c - C.m a v - C.r v c a

private def rim (G : SimpleGraph V) (S : Finset V) (F : V → Prop) (v a : V) : Prop :=
  a ∈ S ∧ a ≠ v ∧ (F a ∨ G.Adj v a)

private theorem newLine (h : State G S F C) (hv : F v) :
    Law (shift C (move (G := G) C F v)).m (rim G S F v) := by
  classical
  let B := shift C (move (G := G) C F v)
  have old (a b : V) (ha : F a) (hb : F b) : B.m a b = C.m a b := by
    simp [B, shift, move, ha, hb]
  have fresh (a b : V) (ha : F a) (hb : rim G S F v b) (hn : ¬F b) (he : a ≠ v) :
      B.m a b = C.m a v := by
    have e := hb.2.2.resolve_left hn
    have z := h.free v b a (h.sub _ hv) hb.1 ha e (Ne.symm he)
      (fun eq => hn (eq.symm ▸ ha))
    simp [B, shift, move, ha, hn, e, z]
  have both (a b : V) (ha : rim G S F v a) (hb : rim G S F v b) (na : ¬F a) (nb : ¬F b) :
      B.m a b = C.turn v a b := by
    simp only [B, shift, move, na, nb, ha.2.2.resolve_left na, hb.2.2.resolve_left nb,
      not_true_eq_false, or_self, ↓reduceIte, Chart.turn]
    ring
  have sy (a b : V) (hn : a ≠ b) : B.m a b + B.m b a = 1 := by
    simp only [B, shift]
    have := h.sym a b hn
    omega
  have pair (a b : V) (ha : rim G S F v a) (hb : rim G S F v b) (hn : a ≠ b) :
      0 ≤ B.m a b ∧ B.m a b + B.m b a = 1 := by
    refine ⟨?_, sy a b hn⟩
    by_cases aa : F a <;> by_cases bb : F b
    · rw [old a b aa bb]
      exact (h.line.1 _ _ aa bb hn).1
    · rw [fresh a b aa hb bb ha.2.1]
      exact (h.line.1 _ _ aa hv ha.2.1).1
    · have := sy a b hn
      have := fresh b a bb ha aa hb.2.1
      have := h.line.1 _ _ hv bb hb.2.1.symm
      omega
    · rw [both a b ha hb aa bb]
      exact ((h.rot v (h.sub _ hv)).1 _ _ ⟨ha.1, ha.2.2.resolve_left aa⟩
        ⟨hb.1, hb.2.2.resolve_left bb⟩ hn).1
  refine ⟨pair, ?_⟩
  intro a b c ha hb hc ab bc ac
  change B.m a b + B.m b c ≤ B.m a c + 1
  have cycle (i j k : V) (hi : rim G S F v i) (hj : rim G S F v j)
      (hk : rim G S F v k) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
      (fi : F i) (nk : ¬F k) : B.m i j + B.m j k ≤ B.m i k + 1 := by
    rw [fresh i k fi hk nk hi.2.1]
    by_cases fj : F j
    · rw [old i j fi fj, fresh j k fj hk nk hj.2.1]
      exact h.line.2 i j v fi fj hv ij hj.2.1 hi.2.1
    rw [fresh i j fi hj fj hi.2.1]
    have := pair k j hk hj jk.symm
    omega
  have s₁ := sy a b ab
  have s₂ := sy b c bc
  have s₃ := sy a c ac
  by_cases aa : F a <;> by_cases bb : F b <;> by_cases cc : F c
  · rw [old a b aa bb, old b c bb cc, old a c aa cc]
    exact h.line.2 _ _ _ aa bb cc ab bc ac
  · exact cycle a b c ha hb hc ab bc ac aa cc
  · have := cycle c a b hc ha hb ac.symm ab bc.symm cc bb
    omega
  · exact cycle a b c ha hb hc ab bc ac aa cc
  · have := cycle b c a hb hc ha bc ac.symm ab.symm bb aa
    omega
  · have := cycle b c a hb hc ha bc ac.symm ab.symm bb aa
    omega
  · have := cycle c a b hc ha hb ac.symm ab bc.symm cc bb
    omega
  · rw [both a b ha hb aa bb, both b c hb hc bb cc, both a c ha hc aa cc]
    exact (h.rot v (h.sub _ hv)).2 _ _ _ ⟨ha.1, ha.2.2.resolve_left aa⟩
      ⟨hb.1, hb.2.2.resolve_left bb⟩ ⟨hc.1, hc.2.2.resolve_left cc⟩ ab bc ac

private theorem advance [DecidableEq V] (h : State G S F C) (hv : F v) :
    State G (S.erase v) (rim G S F v) (shift C (move (G := G) C F v)) := by
  classical
  refine ⟨fun a ha => Finset.mem_erase.mpr ⟨ha.2.1, ha.1⟩, ?_, ?_, ?_, ?_, ?_, newLine h hv⟩
  · intro a b ne
    simp only [shift]
    have := h.sym a b ne
    omega
  · intro a b c e
    simp only [shift]
    have := h.rev a b c e
    omega
  · intro a b c d ab cd ac ad bc bd
    have := h.bal a b c d ab cd ac ad bc bd
    simp only [Balance, shift] at *
    omega
  · intro a b c ha hb hc ab ac bc
    obtain ⟨av, sa⟩ := Finset.mem_erase.mp ha
    obtain ⟨bv, sb⟩ := Finset.mem_erase.mp hb
    by_cases fc : F c
    · simp [shift, move, fc, h.free a b c sa sb fc ab ac bc]
    have vc := hc.2.2.resolve_left fc
    have eqn := h.bal a b v c ab vc av ac bv bc
    have z := h.free a b v sa sb hv ab av bv
    simp only [shift, move, fc, vc, not_true_eq_false, or_self, ↓reduceIte, Balance] at eqn ⊢
    omega
  · intro w hw
    obtain ⟨wv, sw⟩ := Finset.mem_erase.mp hw
    have law := h.rot w sw
    constructor
    · intro a b ha hb ne
      obtain ⟨av, sa⟩ := Finset.mem_erase.mp ha.1
      obtain ⟨bv, sb⟩ := Finset.mem_erase.mp hb.1
      have p := law.1 a b ⟨sa, ha.2⟩ ⟨sb, hb.2⟩ ne
      rw [turn_shift, turn_shift]
      by_cases fw : F w
      · simpa [move, fw] using p
      by_cases vw : G.Adj v w
      · have t := law.2 v a b ⟨h.sub v hv, vw.symm⟩ ⟨sa, ha.2⟩ ⟨sb, hb.2⟩
          av.symm ne bv.symm
        have t' := law.2 v b a ⟨h.sub v hv, vw.symm⟩ ⟨sb, hb.2⟩ ⟨sa, ha.2⟩
          bv.symm ne.symm av.symm
        have za := h.free w a v sw sa hv ha.2 wv av
        have zb := h.free w b v sw sb hv hb.2 wv bv
        have ra := h.rev w v a vw.symm
        have rb := h.rev w v b vw.symm
        simp only [Chart.turn, move, fw, vw, not_true_eq_false, or_self, ↓reduceIte] at t t' p ⊢
        omega
      · simpa [move, vw] using p
    · intro a b c ha hb hc ab bc ac
      have q := law.2 a b c ⟨(Finset.mem_erase.mp ha.1).2, ha.2⟩
        ⟨(Finset.mem_erase.mp hb.1).2, hb.2⟩ ⟨(Finset.mem_erase.mp hc.1).2, hc.2⟩ ab bc ac
      simp only [turn_shift]
      omega

open Classical in
private noncomputable def pos (S : Finset V) (F : V → Prop) (C : Chart V) (a : V) : ℕ :=
  (S.filter fun b => F b ∧ b ≠ a ∧ C.m b a = 1).card

private theorem before (h : State G S F C) {a b : V} (fa : F a) (fb : F b) (ne : a ≠ b) :
    pos S F C a < pos S F C b ↔ C.m a b = 1 := by
  classical
  have aux (i j : V) (fi : F i) (fj : F j) (ij : i ≠ j) (e : C.m i j = 1) :
      pos S F C i < pos S F C j := by
    apply Finset.card_lt_card
    constructor
    · intro k hk
      obtain ⟨sk, fk, ki, m⟩ := Finset.mem_filter.mp hk
      have kj : k ≠ j := by
        intro eq
        subst k
        have := h.sym i j ij
        omega
      have := h.line.2 k i j fk fi fj ki ij kj
      have := h.line.1 j k fj fk kj.symm
      exact Finset.mem_filter.mpr ⟨sk, fk, kj, by omega⟩
    · intro sub
      have hm := sub (Finset.mem_filter.mpr ⟨h.sub i fi, fi, ij, e⟩)
      exact (Finset.mem_filter.mp hm).2.2.1 rfl
  refine ⟨fun l => ?_, aux a b fa fb ne⟩
  by_contra n
  have := h.line.1 a b fa fb ne
  have := h.line.1 b a fb fa ne.symm
  exact l.asymm (aux b a fb fa ne.symm (by omega))

private theorem apart (h : State G S F C) {a b : V} (fa : F a) (fb : F b) (ne : a ≠ b) :
    pos S F C a ≠ pos S F C b := by
  have := h.line.1 a b fa fb ne
  have := h.line.1 b a fb fa ne.symm
  have := before h fa fb ne
  have := before h fb fa ne.symm
  omega

private def Inside (x : V → ℕ) (a b c : V) : Prop :=
  x a < x b ∧ x b < x c ∨ x c < x b ∧ x b < x a

-- A shortest chord skipping an exposed vertex traps all its exposed neighbors.
-- Hence the skipped vertex has no incident chord that skips another exposed vertex.
private theorem peel (h : State G S F C) (hn : ∃ v, F v) :
    ∃ v, F v ∧ ∀ a b, F a → F b → G.Adj v a → ¬Inside (pos S F C) v b a := by
  classical
  let x := pos S F C
  let chord (n : ℕ) := ∃ i j k, F i ∧ F j ∧ F k ∧ G.Adj i k ∧
    x i < x j ∧ x j < x k ∧ x k - x i = n
  by_cases ex : ∃ n, chord n
  · obtain ⟨i, j, k, fi, fj, fk, ik, ij, jk, len⟩ := Nat.find_spec ex
    refine ⟨j, fj, ?_⟩
    intro a b fa fb ja inside
    change Inside x j b a at inside
    unfold Inside at inside
    have ne : i ≠ j := ne_of_apply_ne x ij.ne
    have nk : k ≠ j := ne_of_apply_ne x jk.ne.symm
    by_cases l : x i ≤ x a ∧ x a ≤ x k
    · rcases inside with p | p
      · exact Nat.find_min ex (show x a - x j < Nat.find ex by omega)
          ⟨j, b, a, fj, fb, fa, ja, p.1, p.2, rfl⟩
      · exact Nat.find_min ex (show x j - x a < Nat.find ex by omega)
          ⟨a, b, j, fa, fb, fj, ja.symm, p.1, p.2, rfl⟩
    have ia : i ≠ a := ne_of_apply_ne x (by omega)
    have ka : k ≠ a := ne_of_apply_ne x (by omega)
    have q := h.bal i k j a ik ja ne ia nk ka
    rw [Balance, h.free i k j (h.sub _ fi) (h.sub _ fk) fj ik ne nk,
      h.free i k a (h.sub _ fi) (h.sub _ fk) fa ik ia ka,
      h.free j a i (h.sub _ fj) (h.sub _ fa) fi ja ne.symm ia.symm,
      h.free j a k (h.sub _ fj) (h.sub _ fa) fk ja nk.symm ka.symm] at q
    have mij := (before h fi fj ne).mp ij
    have mjk := (before h fj fk nk.symm).mp jk
    have := h.sym k j nk
    change pos S F C i < pos S F C j at ij
    change pos S F C j < pos S F C k at jk
    unfold x at l
    have := before h fi fa ia
    have := before h fk fa ka
    have := before h fa fi ia.symm
    have := before h fa fk ka.symm
    have := h.sym i a ia
    have := h.sym k a ka
    omega
  obtain ⟨v, fv⟩ := hn
  refine ⟨v, fv, fun a b fa fb e p => ex ?_⟩
  rcases p with p | p
  · exact ⟨_, v, b, a, fv, fb, fa, e, p.1, p.2, rfl⟩
  · exact ⟨_, a, b, v, fa, fb, fv, e.symm, p.1, p.2, rfl⟩

private def Exposed (G : SimpleGraph V) (S : Finset V) (x t : V → ℕ) (a : V) : Prop :=
  ∀ c ∈ S, ∀ d ∈ S, G.Adj c d → Inside x c a d → t c < t a ∧ t d < t a

private structure Layout (G : SimpleGraph V) (S : Finset V) (x t : V → ℕ) : Prop where
  inj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → x a ≠ x b ∧ t a ≠ t b
  clear : ∀ v ∈ S, ∀ a ∈ S, ∀ c ∈ S, ∀ d ∈ S, G.Adj v a → G.Adj c d →
    t a < t v → t c < t v → t d < t v → Inside x c a d → t c < t a ∧ t d < t a

private def Placed (G : SimpleGraph V) (S : Finset V) (F : V → Prop) (C : Chart V) : Prop :=
  ∃ x t, Layout G S x t ∧ (∀ a, F a → Exposed G S x t a) ∧
    ∀ a b, F a → F b → a ≠ b → (x a < x b ↔ C.m a b = 1)

private theorem extend [DecidableEq V] {x t y u : V → ℕ} (_sv : v ∈ S)
    (l : Layout G (S.erase v) x t)
    (old : ∀ a, a ≠ v → y a = 2 * x a + 1 ∧ u a = t a)
    (top : ∀ a, a ≠ v → u a < u v ∧ y a ≠ y v)
    (vis : ∀ a ∈ S, G.Adj v a → Exposed G (S.erase v) x t a) :
    Layout G S y u := by
  have le (a : V) : u a ≤ u v := by
    by_cases ha : a = v
    · exact ha ▸ le_rfl
    exact (top a ha).1.le
  have sub (a : V) (ha : a ∈ S) (ne : a ≠ v) := Finset.mem_erase.mpr ⟨ne, ha⟩
  constructor
  · intro a ha b hb ne
    by_cases av : a = v
    · subst a
      exact ⟨(top b ne.symm).2.symm, (top b ne.symm).1.ne.symm⟩
    by_cases bv : b = v
    · subst b
      exact ⟨(top a ne).2, (top a ne).1.ne⟩
    have := l.inj a (sub a ha av) b (sub b hb bv) ne
    have := old a av
    have := old b bv
    omega
  intro w hw a ha c hc d hd wa cd ta tc td p
  have av := ne_of_apply_ne u (ta.trans_le (le w)).ne
  have cv := ne_of_apply_ne u (tc.trans_le (le w)).ne
  have dv := ne_of_apply_ne u (td.trans_le (le w)).ne
  have := old a av
  have := old c cv
  have := old d dv
  unfold Inside at p
  have q : Inside x c a d := by unfold Inside; omega
  by_cases wv : w = v
  · subst w
    have := vis a ha wa c (sub c hc cv) d (sub d hd dv) cd q
    omega
  have := old w wv
  have := l.clear w (sub w hw wv) a (sub a ha av) c (sub c hc cv) d (sub d hd dv) wa cd
    (by omega) (by omega) (by omega) q
  omega

private theorem replaceVertex [Finite V] [DecidableEq V] (h : State G S F C) (hv : F v)
    (ear : ∀ a b, F a → F b → G.Adj v a → ¬Inside (pos S F C) v b a)
    (ih : Placed G (S.erase v) (rim G S F v) (shift C (move (G := G) C F v))) :
    Placed G S F C := by
  classical
  let instLocalAuto1 := Fintype.ofFinite V
  obtain ⟨x, t, l, vis, order⟩ := ih
  let p := pos S F C
  have rimOld (a : V) (ha : F a) (ne : a ≠ v) : rim G S F v a :=
    ⟨h.sub a ha, ne, .inl ha⟩
  have compare (a b : V) (fa : F a) (fb : F b) (av : a ≠ v) (bv : b ≠ v)
      (ab : a ≠ b) : x a < x b ↔ p a < p b := by
    rw [order _ _ (rimOld a fa av) (rimOld b fb bv) ab, before h fa fb ab]
    simp [shift, move, fa, fb]
  let left := S.filter fun a => F a ∧ p a < p v
  let mid := left.sup fun a => 2 * x a + 2
  let y (a : V) := if a = v then mid else 2 * x a + 1
  let u (a : V) := if a = v then Finset.univ.sup t + 1 else t a
  have old (a : V) (ne : a ≠ v) : y a = 2 * x a + 1 ∧ u a = t a := by simp [y, u, ne]
  have top (a : V) (ne : a ≠ v) : u a < u v ∧ y a ≠ y v := by
    simp only [u, y, ne, ↓reduceIte]
    have := Finset.le_sup (f := t) (Finset.mem_univ a)
    refine ⟨by omega, ?_⟩
    by_cases hn : left.Nonempty
    · obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup left hn (fun a => 2 * x a + 2)
      unfold mid
      omega
    · simp [mid, Finset.not_nonempty_iff_eq_empty.mp hn]
  have side (a : V) (fa : F a) (av : a ≠ v) :
      (y a < y v ↔ p a < p v) ∧ (y v < y a ↔ p v < p a) := by
    have ne : p a ≠ p v := apart h fa hv av
    simp only [y, av, ↓reduceIte]
    rcases lt_or_gt_of_ne ne with e | e
    · have : 2 * x a + 2 ≤ mid :=
        Finset.le_sup (f := fun b => 2 * x b + 2) (Finset.mem_filter.mpr ⟨h.sub a fa, fa, e⟩)
      omega
    have : mid ≤ 2 * x a := by
      apply Finset.sup_le
      intro b hb
      obtain ⟨_, fb, lt⟩ := Finset.mem_filter.mp hb
      have bx := (compare b a fb fa (ne_of_apply_ne p lt.ne) av
        (ne_of_apply_ne p (lt.trans e).ne)).mpr (lt.trans e)
      omega
    omega
  have ord (a b : V) (fa : F a) (fb : F b) : y a < y b ↔ p a < p b := by
    by_cases eq : a = b
    · simp [eq]
    by_cases av : a = v
    · subst a
      exact (side b fb (Ne.symm eq)).2
    by_cases bv : b = v
    · subst b
      exact (side a fa eq).1
    have := compare a b fa fb av bv eq
    have := old a av
    have := old b bv
    omega
  have see (a : V) (sa : a ∈ S) (e : G.Adj v a) : Exposed G (S.erase v) x t a :=
    vis a ⟨sa, e.ne.symm, .inr e⟩
  refine ⟨y, u, extend (h.sub _ hv) l old top see, ?_,
    fun a b fa fb ab => (ord a b fa fb).trans (before h fa fb ab)⟩
  intro a fa c sc d sd cd bet
  have avoid (b : V) (sb : b ∈ S) (vb : G.Adj v b) : ¬Inside y v a b := by
    intro q
    by_cases fb : F b
    · apply ear b a fb fa vb
      unfold Inside at q ⊢
      rwa [ord v a hv fa, ord a b fa fb, ord b a fb fa, ord a v fa hv] at q
    have av : a ≠ v := by rintro rfl; simp [Inside] at q
    have ba : b ≠ a := by rintro rfl; contradiction
    have rb : rim G S F v b := ⟨sb, vb.ne.symm, .inr vb⟩
    have eq := order a b (rimOld a fa av) rb ba.symm
    have z := h.free v b a (h.sub _ hv) sb fa vb av.symm ba
    simp [shift, move, fa, fb, vb, z] at eq
    have e : x a < x b ↔ p a < p v := eq.trans (before h fa hv av).symm
    have := side a fa av
    have := old a av
    have := old b vb.ne.symm
    unfold Inside at q
    omega
  by_cases cv : c = v
  · subst c
    exact (avoid d sd cd bet).elim
  by_cases dv : d = v
  · subst d
    exact (avoid c sc cd.symm (Or.symm bet)).elim
  by_cases av : a = v
  · subst a
    exact ⟨(top c cv).1, (top d dv).1⟩
  have := old a av
  have := old c cv
  have := old d dv
  unfold Inside at bet
  have := vis a (rimOld a fa av) c (Finset.mem_erase.mpr ⟨cv, sc⟩) d
    (Finset.mem_erase.mpr ⟨dv, sd⟩) cd (by unfold Inside; omega)
  omega

private theorem restart (D : Drawing G) (hs : S.Nonempty) :
    ∃ F C, State G S F C ∧ ∃ v, F v := by
  obtain ⟨v, hv, least⟩ := Finset.exists_min_image S D.x hs
  refine ⟨fun a => a = v, chart D, ?_, v, rfl⟩
  constructor
  · rintro a rfl
    exact hv
  · intro a b ne
    have := D.xinj.ne ne
    simp only [chart, tick]
    split_ifs <;> grind
  · intro a b c e
    exact rayEdge_rev D e.ne.symm _ _
  · exact fun _ _ _ _ => balanced D
  · rintro a b c sa sb rfl _ ac bc
    have la := lt_of_le_of_ne (least a sa) (D.xinj.ne ac.symm)
    have lb := lt_of_le_of_ne (least b sb) (D.xinj.ne bc.symm)
    simp [chart, rayEdge, tick, la.not_ge, lb.not_ge]
  · intro w _
    exact ⟨fun a b ha hb => (radial_law D w).1 a b ha.2 hb.2,
      fun a b c ha hb hc => (radial_law D w).2 a b c ha.2 hb.2 hc.2⟩
  · simp [Law]; grind

private theorem place [Finite V] (D : Drawing G) (h : State G S F C) :
    Placed G S F C := by
  classical
  induction S using Finset.strongInductionOn generalizing F C with
  | _ S ih =>
    have step {A B} (g : State G S A B) (ha : ∃ v, A v) : Placed G S A B := by
      obtain ⟨v, hv, ear⟩ := peel g ha
      exact replaceVertex g hv ear
        (ih _ (Finset.erase_ssubset (g.sub _ hv)) (advance g hv))
    by_cases hf : ∃ a, F a
    · exact step h hf
    push Not at hf
    suffices ∃ x t, Layout G S x t by
      obtain ⟨x, t, l⟩ := this
      exact ⟨x, t, l, fun a ha => (hf a ha).elim, fun a _ ha => (hf a ha).elim⟩
    by_cases hs : S.Nonempty
    · obtain ⟨_, _, g, ha⟩ := restart D hs
      obtain ⟨x, t, l, _⟩ := step g ha
      exact ⟨x, t, l⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    exact ⟨fun _ => 0, fun _ => 0, by constructor <;> simp⟩

private theorem layout_of_planar [Fintype V] [Nonempty V] (hp : G.IsPlanar) :
    ∃ x t, Layout G Finset.univ x t := by
  obtain ⟨D⟩ := drawing_of_planar hp
  obtain ⟨_, _, g, _⟩ := restart D Finset.univ_nonempty
  obtain ⟨x, t, l, _⟩ := place D g
  exact ⟨x, t, l⟩

/-! ### Realizing a layout with exponentially spaced heights -/

private def Straight (X Y : V → ℝ) (a b c : V) : Prop :=
  (Y b - Y a) * (X c - X a) = (Y c - Y a) * (X b - X a)

variable {X Y : V → ℝ} {B : ℝ} {x t : V → ℕ}

private theorem generalPosition
    (dx : ∀ a b, a ≠ b → 1 ≤ |X b - X a|) (diam : ∀ a b, |X b - X a| < B)
    (ht : Function.Injective t) (posY : ∀ a, 0 < Y a)
    (gap : ∀ a b, t a < t b → (B + 1) * Y a < Y b)
    (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ¬Straight X Y a b c := by
  have bp : 0 < B := (abs_nonneg _).trans_lt (diam a b)
  have high (i j k : V) (ne : i ≠ j) (hi : t i < t k) (hj : t j < t k) :
      ¬Straight X Y i j k := by
    intro eq
    let M := max (Y i) (Y j)
    have hm : (B + 1) * M < Y k := by
      unfold M
      rcases le_total (Y i) (Y j) with h | h
      · rw [max_eq_right h]; exact gap _ _ hj
      · rw [max_eq_left h]; exact gap _ _ hi
    have mi : Y i ≤ M := le_max_left _ _
    have mj : Y j ≤ M := le_max_right _ _
    have mp := (posY i).trans_le mi
    have dif : |Y j - Y i| ≤ M := abs_le.mpr (by constructor <;> linarith [posY i, posY j])
    have small := (mul_le_mul_of_nonneg_right dif (abs_nonneg (X k - X i))).trans_lt
      (mul_lt_mul_of_pos_left (diam i k) mp)
    have big : B * M < Y k - Y i := by linarith
    unfold Straight at eq
    rw [← abs_mul, eq, abs_mul, abs_of_pos ((mul_pos bp mp).trans big)] at small
    have gt := mul_le_mul_of_nonneg_left (dx i j ne)
      (le_trans (mul_nonneg bp.le mp.le) big.le)
    linarith
  intro eq
  have := ht.ne ab
  have := ht.ne ac
  have := ht.ne bc
  unfold Straight at eq
  rcases lt_or_gt_of_ne (ht.ne ab) with h | h
  · by_cases l : t b < t c
    · exact high a b c ab (h.trans l) l eq
    · exact high a c b ac h (by omega) eq.symm
  · by_cases l : t a < t c
    · exact high a b c ab l (h.trans l) eq
    · apply high b c a bc h (by omega)
      unfold Straight
      linarith

open SimpleGraph (Segment)

private theorem flipSeg {p q z : ℝ × ℝ} (h : z ∈ Segment p q) : z ∈ Segment q p := by
  obtain ⟨s, hs, h₁, h₂, h₃⟩ := h
  exact ⟨1 - s, by linarith, by linarith, by linarith, by linarith⟩

private theorem shared {f : V → ℝ × ℝ}
    (gen : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      ¬Straight (fun i => (f i).1) (fun i => (f i).2) a b c)
    {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {z : ℝ × ℝ} (u : z ∈ Segment (f a) (f b)) (w : z ∈ Segment (f a) (f c)) :
    z = f a := by
  obtain ⟨s, _, _, sx, sy⟩ := u
  obtain ⟨r, _, _, rx, ry⟩ := w
  by_cases e : s = 0
  · subst s
    exact Prod.ext (by simpa using sx) (by simpa using sy)
  apply False.elim
  apply gen a b c ab ac bc
  apply mul_left_cancel₀ e
  dsimp
  linear_combination ((f c).1 - (f a).1) * (ry - sy) - ((f c).2 - (f a).2) * (rx - sx)

-- If an edge to b meets an older edge, the intersection must be within one horizontal
-- unit of the lower endpoint a. Thus the older edge straddles a. Visibility puts both
-- of its endpoints below a, contradicting intersection.
private theorem offEdge {f : V → ℝ × ℝ} (hx : ∀ i, (f i).1 = (x i : ℝ))
    (diam : ∀ a b, |(f b).1 - (f a).1| < B)
    (posY : ∀ a, 0 < (f a).2)
    (gap : ∀ a b, t a < t b → (B + 1) * (f a).2 < (f b).2)
    {a b c d : V} (ha : t a < t b) (hc : t c < t b) (hd : t d < t b)
    (ac : x a ≠ x c) (ad : x a ≠ x d)
    (vis : Inside x c a d → t c < t a ∧ t d < t a)
    {z : ℝ × ℝ} (u : z ∈ Segment (f a) (f b)) (w : z ∈ Segment (f c) (f d)) :
    False := by
  obtain ⟨s, hs, h₁, sx, sy⟩ := u
  obtain ⟨r, hr, h₂, rx, ry⟩ := w
  have bp : 0 < B := (abs_nonneg _).trans_lt (diam a b)
  have inc (i j : V) (lt : t i < t j) : (f i).2 < (f j).2 := by
    nlinarith [gap i j lt, mul_pos bp (posY i)]
  have convex (k : ℝ) (l : (f c).2 < k) (m : (f d).2 < k) : z.2 < k := by
    rcases le_total (f c).2 (f d).2 with g | g
    · nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr g)]
    · nlinarith [mul_nonneg hr (sub_nonneg.mpr g)]
  have small : s * B < 1 := by
    have low : s * (f b).2 ≤ z.2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (posY a).le]
    have up : B * z.2 < (f b).2 := by
      have p : B * (f c).2 < (f b).2 := by linarith [gap _ _ hc, posY c]
      have q : B * (f d).2 < (f b).2 := by linarith [gap _ _ hd, posY d]
      have l := mul_lt_mul_of_pos_left (convex ((f b).2 / B)
        ((lt_div_iff₀ bp).mpr (by linarith)) ((lt_div_iff₀ bp).mpr (by linarith))) bp
      rwa [mul_div_cancel₀ _ bp.ne'] at l
    apply lt_of_mul_lt_mul_right _ (posY b).le
    linarith [mul_le_mul_of_nonneg_left low bp.le]
  have close : |z.1 - (f a).1| < 1 := by
    rw [sx, add_sub_cancel_left, abs_mul, abs_of_nonneg hs]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (diam a b).le hs) small
  have lo (i j : V) (l : x i < x j) : (f i).1 + 1 ≤ (f j).1 := by
    rw [hx, hx]
    exact_mod_cast (Nat.succ_le_of_lt l)
  have inside : Inside x c a d := by
    obtain ⟨cl, cr⟩ := abs_lt.mp close
    rcases lt_or_gt_of_ne ac with l | l <;> rcases lt_or_gt_of_ne ad with m | m
    · have := lo _ _ l
      have := lo _ _ m
      nlinarith [mul_nonneg (sub_nonneg.mpr h₂)
        (sub_nonneg.mpr (lo _ _ l)), mul_nonneg hr (sub_nonneg.mpr (lo _ _ m))]
    · exact .inr ⟨m, l⟩
    · exact .inl ⟨l, m⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr h₂)
        (sub_nonneg.mpr (lo _ _ l)), mul_nonneg hr (sub_nonneg.mpr (lo _ _ m))]
  obtain ⟨l, m⟩ := vis inside
  nlinarith [convex _ (inc _ _ l) (inc _ _ m), inc _ _ ha]

private theorem planar_of_layout [Fintype V] (l : Layout G Finset.univ x t) :
    G.IsPlanar := by
  have pair (a b : V) (ne : a ≠ b) :=
    l.inj a (Finset.mem_univ _) b (Finset.mem_univ _) ne
  have ti : Function.Injective t := fun a b e => by
    by_contra ne
    exact (pair a b ne).2 e
  let B : ℝ := (Finset.univ.sup x : ℕ) + 1
  have bp : 0 < B := by unfold B; positivity
  let f : V → ℝ × ℝ := fun a => (x a, (B + 2) ^ t a)
  have fi : Function.Injective f := by
    intro a b e
    by_contra ne
    have eq : (x a : ℝ) = x b := congrArg Prod.fst e
    exact (pair a b ne).1 (by exact_mod_cast eq)
  have diam (a b : V) : |(f b).1 - (f a).1| < B := by
    have bound (i : V) : (x i : ℝ) ≤ (Finset.univ.sup x : ℕ) :=
      by exact_mod_cast Finset.le_sup (f := x) (Finset.mem_univ i)
    dsimp [f, B]
    apply abs_lt.mpr
    constructor <;> linarith [bound a, bound b, Nat.cast_nonneg (α := ℝ) (x a),
      Nat.cast_nonneg (α := ℝ) (x b)]
  have dx (a b : V) (ne : a ≠ b) : 1 ≤ |(f b).1 - (f a).1| := by
    dsimp [f]
    rcases lt_or_gt_of_ne (pair a b ne).1 with h | h
    · apply le_trans _ (le_abs_self _)
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast Nat.succ_le_of_lt h
    · rw [abs_sub_comm]
      apply le_trans _ (le_abs_self _)
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast Nat.succ_le_of_lt h
  have py (a : V) : 0 < (f a).2 := by dsimp [f]; positivity
  have gap (a b : V) (lt : t a < t b) : (B + 1) * (f a).2 < (f b).2 := by
    dsimp [f]
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ (show 1 ≤ B + 2 by linarith) lt)
    rw [pow_succ, mul_comm]
    exact mul_lt_mul_of_pos_left (by linarith) (py a)
  have gen := generalPosition dx diam ti py gap
  refine .inr ⟨f, fi, fun _ _ e => fi.ne e.ne, ?_⟩
  intro a b c d ab cd diff z hz
  obtain ⟨u, w⟩ := hz
  by_cases ac : a = c
  · subst c
    have bd : b ≠ d := by rintro rfl; contradiction
    simp [shared gen ab.ne cd.ne bd u w]
  by_cases ad : a = d
  · subst d
    have bc : b ≠ c := by rintro rfl; exact diff (Set.pair_comm _ _)
    simp [shared gen ab.ne cd.ne.symm bc u (flipSeg w)]
  by_cases bc : b = c
  · subst c
    simp [shared gen ab.ne.symm cd.ne ad (flipSeg u) w]
  by_cases bd : b = d
  · subst d
    simp [shared gen ab.ne.symm cd.ne.symm ac (flipSeg u) (flipSeg w)]
  have disj {i j k m : V} (e : G.Adj i j) (g : G.Adj k m)
      (ik : i ≠ k) (im : i ≠ m) (h : z ∈ Segment (f i) (f j))
      (q : z ∈ Segment (f k) (f m)) (ij : t i < t j) (kj : t k < t j) (mj : t m < t j) :
      False :=
    offEdge (x := x) (fun _ => rfl) diam py gap ij kj mj (pair i k ik).1 (pair i m im).1
      (l.clear j (Finset.mem_univ _) i (Finset.mem_univ _) k (Finset.mem_univ _)
        m (Finset.mem_univ _) e.symm g ij kj mj) h q
  exfalso
  have := ti.ne ab.ne
  have := ti.ne cd.ne
  have := ti.ne ac
  have := ti.ne ad
  have := ti.ne bc
  have := ti.ne bd
  by_cases hb : t a < t b ∧ t c < t b ∧ t d < t b
  · exact disj ab cd ac ad u w hb.1 hb.2.1 hb.2.2
  by_cases ha : t b < t a ∧ t c < t a ∧ t d < t a
  · exact disj ab.symm cd bc bd (flipSeg u) w ha.1 ha.2.1 ha.2.2
  by_cases hd : t c < t d ∧ t a < t d ∧ t b < t d
  · exact disj cd ab (Ne.symm ac) (Ne.symm bc) w u hd.1 hd.2.1 hd.2.2
  exact disj cd.symm ab (Ne.symm ad) (Ne.symm bd) (flipSeg w) u (by omega) (by omega) (by omega)

end Drawings

open DominatingSetGirthNineHX85K14Free
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open Complexity.KeyTheorems.PHCollapse (polyFromRaw)

private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Input := HamiltonianPathUndirectedInstance × List Row

private theorem successor {Z : Type} [BitstringEncoding Z] {f : Z → ℕ} (r : Reads f) :
    Reads (fun z => f z + 1) := by
  obtain ⟨g, p, q⟩ := r
  refine ⟨_, (p.comp NormalizeMachine.isPolyTime_normalizeNat).comp polySuccBits, ?_⟩
  intro s z h
  have e : Computability.decodeNat (g s) = f z := Option.some.inj (q s z h)
  change bitDecode (succBits (normalizeNat (g s))) = _
  rw [normalizeNat_eq_encode_decode, e, succBits_encodeNat]
  exact bitDecode_bitEncode _

private theorem testImp {Z : Type} [BitstringEncoding Z] {P Q : Z → Prop}
    (p : Test P) (q : Test Q) : Test (fun z => P z → Q z) := by
  simpa only [imp_iff_not_or] using p.neg.either q

private def Cover (n : ℕ) (s : List Row) : Prop :=
  (∃ a ∈ s, a.1 = 0) ∧ ∀ a ∈ s, a.1 < n ∧ a.2.1 < n ∧
    (a.1 + 1 < n → ∃ b ∈ s, b.1 = a.1 + 1)

private theorem testCover : Test (fun z : Input => Cover z.1.1 z.2) := by
  have n := (readsId (X := Input)).fst.fst
  have s := (readsId (X := Input)).snd
  have a := (readsId (X := Input × Row)).snd
  have b := (readsId (X := (Input × Row) × Row)).snd
  refine Test.both (s.someEntry (a.fst.eq (readsConst 0))) (s.allEntries ?_)
  exact (a.fst.lt n.weaken).both ((a.snd.fst.lt n.weaken).both
    (testImp ((successor a.fst).lt n.weaken)
      (s.weaken.someEntry (b.fst.eq (successor a.fst).weaken))))

private def Paths (es : Edges) (s : List Row) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, (a.1 ≠ b.1 → a.2.1 ≠ b.2.1 ∧ a.2.2.1 ≠ b.2.2.1 ∧
    a.2.2.2 ≠ b.2.2.2) ∧ (a.2.1 + 1 = b.2.1 → Link es a.1 b.1)

private theorem testPaths : Test (fun z : Input => Paths z.1.2 z.2) := by
  have es := (readsId (X := Input)).fst.snd
  have s := (readsId (X := Input)).snd
  have a := (readsId (X := Input × Row)).snd
  have b := (readsId (X := (Input × Row) × Row)).snd
  refine s.allEntries (s.weaken.allEntries (Test.both ?_ ?_))
  · exact testImp (a.fst.weaken.eq b.fst).neg ((a.snd.fst.weaken.eq b.snd.fst).neg.both
      ((a.snd.snd.fst.weaken.eq b.snd.snd.fst).neg.both
        (a.snd.snd.snd.weaken.eq b.snd.snd.snd).neg))
  · exact testImp ((successor a.snd.fst).weaken.eq b.snd.fst)
      (es.weaken.weaken.link a.fst.weaken b.fst)

private def Visible (es : Edges) (s : List Row) : Prop :=
  ∀ v ∈ s, ∀ a ∈ s, ∀ c ∈ s, ∀ d ∈ s, Link es v.1 a.1 → Link es c.1 d.1 →
    a.2.2.2 < v.2.2.2 → c.2.2.2 < v.2.2.2 → d.2.2.2 < v.2.2.2 →
    Inside (fun r : Row => r.2.2.1) c a d → c.2.2.2 < a.2.2.2 ∧ d.2.2.2 < a.2.2.2

private abbrev Rows1 := Input × Row
private abbrev Rows2 := Rows1 × Row
private abbrev Rows3 := Rows2 × Row
private abbrev Rows4 := Rows3 × Row

private theorem testVisible : Test (fun z : Input => Visible z.1.2 z.2) := by
  have r := readsId (X := Rows4)
  have v := r.fst.fst.fst.snd
  have a := r.fst.fst.snd
  have c := r.fst.snd
  have d := r.snd
  have es := r.fst.fst.fst.fst.fst.snd
  have s := (readsId (X := Input)).snd
  have inside := ((c.snd.snd.fst.lt a.snd.snd.fst).both
    (a.snd.snd.fst.lt d.snd.snd.fst)).either
    ((d.snd.snd.fst.lt a.snd.snd.fst).both (a.snd.snd.fst.lt c.snd.snd.fst))
  refine s.allEntries (s.weaken.allEntries (s.weaken.weaken.allEntries
    (s.weaken.weaken.weaken.allEntries ?_)))
  exact testImp (es.link v.fst a.fst) (testImp (es.link c.fst d.fst)
    (testImp (a.snd.snd.snd.lt v.snd.snd.snd) (testImp (c.snd.snd.snd.lt v.snd.snd.snd)
      (testImp (d.snd.snd.snd.lt v.snd.snd.snd) (testImp inside
        ((c.snd.snd.snd.lt a.snd.snd.snd).both (d.snd.snd.snd.lt a.snd.snd.snd)))))))

private def Four (es : Edges) (s : List Row) : Prop :=
  ∀ v ∈ s, ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s,
    (a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ a.1 ≠ d.1 ∧ b.1 ≠ c.1 ∧ b.1 ≠ d.1 ∧ c.1 ≠ d.1) ∧
    ∀ w ∈ s, (Link es v.1 w.1 ↔ w.1 = a.1 ∨ w.1 = b.1 ∨ w.1 = c.1 ∨ w.1 = d.1)

private theorem testIff {Z : Type} [BitstringEncoding Z] {P Q : Z → Prop}
    (p : Test P) (q : Test Q) : Test (fun z => P z ↔ Q z) := by
  simpa only [iff_iff_implies_and_implies] using (testImp p q).both (testImp q p)

private theorem testFour : Test (fun z : Input => Four z.1.2 z.2) := by
  have r := readsId (X := Rows4 × Row)
  have v := r.fst.fst.fst.fst.snd.fst
  have a := r.fst.fst.fst.snd.fst
  have b := r.fst.fst.snd.fst
  have c := r.fst.snd.fst
  have d := r.snd.fst
  have es := r.fst.fst.fst.fst.fst.fst.snd
  have s := (readsId (X := Input)).snd
  have w := (readsId (X := (Rows4 × Row) × Row)).snd.fst
  have distinct := (a.eq b).neg.both ((a.eq c).neg.both ((a.eq d).neg.both
    ((b.eq c).neg.both ((b.eq d).neg.both (c.eq d).neg))))
  have choices := (w.eq a.weaken).either ((w.eq b.weaken).either
    ((w.eq c.weaken).either (w.eq d.weaken)))
  refine s.allEntries (s.weaken.someEntry (s.weaken.weaken.someEntry
    (s.weaken.weaken.weaken.someEntry (s.weaken.weaken.weaken.weaken.someEntry ?_))))
  exact distinct.both (r.fst.fst.fst.fst.fst.snd.allEntries
    (testIff (es.weaken.link v.weaken w) choices))

private def Check (i : HamiltonianPathUndirectedInstance) (s : List Row) : Prop :=
  HamiltonianPathUndirected.WellFormed i ∧ Cover i.1 s ∧ Paths i.2 s ∧ Visible i.2 s ∧ Four i.2 s

private theorem testCheck : Test (fun z : Input => Check z.1 z.2) := by
  have i := (readsId (X := Input)).fst
  exact (((readsConst 0).lt i.fst).both (testSimple i.fst i.snd)).both
    (testCover.both (testPaths.both (testVisible.both testFour)))

private theorem represented {n : ℕ} {s : List Row} (h : Cover n s) (a : Fin n) :
    ∃ r ∈ s, r.1 = a.val := by
  suffices ∀ j, j < n → ∃ r ∈ s, r.1 = j from this a a.isLt
  intro j
  induction j with
  | zero => exact fun _ => h.1
  | succ j ih =>
    intro hj
    obtain ⟨r, hr, he⟩ := ih (by omega)
    rw [← he]
    exact (h.2 r hr).2.2 (by omega)

private theorem link_iff {i : HamiltonianPathUndirectedInstance} {a b : Fin i.1} :
    Link i.2 a.val b.val ↔ (Graph i).Adj a b := by
  change (a.val ≠ b.val ∧ _) ↔ (a ≠ b ∧ _)
  simp only [ne_eq, Fin.val_inj]

private theorem path_equiv {i : HamiltonianPathUndirectedInstance}
    (p : Fin i.1 ≃ Fin i.1) (e : ∀ a b, (p a).val + 1 = (p b).val → (Graph i).Adj a b) :
    HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible i := by
  refine ⟨List.ofFn p.symm, List.nodup_ofFn.mpr p.symm.injective,
    List.length_ofFn, ?_, ?_⟩
  · intro a
    exact List.mem_ofFn.mpr ⟨p a, p.symm_apply_apply a⟩
  · intro j hj
    simp only [List.getElem_ofFn]
    apply e
    simp

private theorem sound {i : HamiltonianPathUndirectedInstance} {s : List Row} (h : Check i s) :
    WellFormed i ∧ HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible i := by
  classical
  obtain ⟨wf, cov, paths, vis, four⟩ := h
  choose r mem val using represented cov
  let p (a : Fin i.1) : Fin i.1 := ⟨(r a).2.1, (cov.2 _ (mem a)).2.1⟩
  have distinct (a b : Fin i.1) (ne : a ≠ b) :=
    (paths _ (mem a) _ (mem b)).1 (by rw [val, val]; exact Fin.val_ne_of_ne ne)
  have inj : Function.Injective p := by
    intro a b eq
    by_contra ne
    exact (distinct a b ne).1 (congrArg Fin.val eq)
  have adj (a b : Fin i.1) : Link i.2 (r a).1 (r b).1 ↔ (Graph i).Adj a b := by
    rw [val, val]
    exact link_iff
  refine ⟨⟨wf, ?_, ?_⟩, path_equiv (Equiv.ofBijective p
    (Finite.injective_iff_bijective.mp inj)) ?_⟩
  · apply planar_of_layout (x := fun a => (r a).2.2.1) (t := fun a => (r a).2.2.2)
    constructor
    · exact fun a _ b _ ne => (distinct a b ne).2
    · intro v _ a _ c _ d _ va cd
      exact vis _ (mem v) _ (mem a) _ (mem c) _ (mem d) ((adj v a).mpr va) ((adj c d).mpr cd)
  · intro v
    obtain ⟨a, ha, b, hb, c, hc, d, hd, ⟨ab, ac, ad, bc, bd, cd⟩, all⟩ := four _ (mem v)
    let key (a : Row) (ha : a ∈ s) : Fin i.1 := ⟨a.1, (cov.2 a ha).1⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_eq_four.mpr ⟨key a ha, key b hb, key c hc, key d hd,
      fun e => ab (congrArg Fin.val e), fun e => ac (congrArg Fin.val e),
      fun e => ad (congrArg Fin.val e), fun e => bc (congrArg Fin.val e),
      fun e => bd (congrArg Fin.val e), fun e => cd (congrArg Fin.val e), ?_⟩
    ext w
    rw [SimpleGraph.mem_neighborFinset, ← adj, all _ (mem w), val]
    simp only [Finset.mem_insert, Finset.mem_singleton, ← Fin.val_inj]
    rfl
  · exact fun a b e => (adj a b).mp ((paths _ (mem a) _ (mem b)).2 e)

private theorem numbering {i : HamiltonianPathUndirectedInstance}
    (h : HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible i) :
    ∃ p : Fin i.1 ≃ Fin i.1, ∀ a b, (p a).val + 1 = (p b).val → (Graph i).Adj a b := by
  classical
  obtain ⟨l, nd, len, _, steps⟩ := h
  let f (j : Fin i.1) := l.get (j.cast len.symm)
  have inj : Function.Injective f := by
    intro j k eq
    exact Fin.ext (congrArg (@Fin.val l.length) (nd.injective_get eq))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨e.symm, ?_⟩
  intro a b
  obtain ⟨j, rfl⟩ := e.surjective a
  obtain ⟨k, rfl⟩ := e.surjective b
  simp only [Equiv.symm_apply_apply]
  intro eq
  have lt : j.val + 1 < l.length := by omega
  have ek : k = ⟨j.val + 1, eq.symm ▸ k.isLt⟩ := Fin.ext eq.symm
  rw [ek]
  exact steps j.val lt

private theorem compress {n : ℕ} (q : Fin n → ℕ) :
    ∃ r : Fin n → ℕ, (∀ a, r a < n) ∧ ∀ a b, r a < r b ↔ q a < q b := by
  let s := Finset.univ.image q
  let r (a : Fin n) := (s.orderIsoOfFin rfl).symm
    ⟨q a, Finset.mem_image_of_mem q (Finset.mem_univ a)⟩
  have le : s.card ≤ n := Finset.card_image_le.trans (by simp)
  exact ⟨fun a => (r a).val, fun a => (r a).isLt.trans_le le,
    fun _ _ => (s.orderIsoOfFin rfl).symm.lt_iff_lt⟩

private theorem smallLayout {n : ℕ} [Nonempty (Fin n)] {G : SimpleGraph (Fin n)}
    (h : G.IsPlanar) : ∃ x t, Layout G Finset.univ x t ∧ ∀ a, x a < n ∧ t a < n := by
  obtain ⟨x, t, l⟩ := layout_of_planar h
  obtain ⟨y, yb, yr⟩ := compress x
  obtain ⟨u, ub, ur⟩ := compress t
  refine ⟨y, u, ⟨?_, ?_⟩, fun a => ⟨yb a, ub a⟩⟩
  · intro a ha b hb ne
    have := l.inj a ha b hb ne
    have := yr a b
    have := yr b a
    have := ur a b
    have := ur b a
    omega
  · simp only [Inside, yr, ur]
    exact l.clear

private theorem certificate {i : HamiltonianPathUndirectedInstance}
    (wf : WellFormed i) (feas : HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible i) :
    ∃ s, Check i s ∧ s.length = i.1 ∧ ∀ r ∈ s,
      r.1 < i.1 ∧ r.2.1 < i.1 ∧ r.2.2.1 < i.1 ∧ r.2.2.2 < i.1 := by
  classical
  let z : Fin i.1 := ⟨0, wf.1.1⟩
  have instLocalAuto2 : Nonempty (Fin i.1) := ⟨z⟩
  obtain ⟨x, t, l, bound⟩ := smallLayout wf.2.1
  obtain ⟨p, step⟩ := numbering feas
  let r (a : Fin i.1) : Row := (a.val, (p a).val, x a, t a)
  let s := List.ofFn r
  have mem (a : Fin i.1) : r a ∈ s := List.mem_ofFn.mpr ⟨a, rfl⟩
  have rows (u : Row) (hu : u ∈ s) : ∃ a, r a = u := List.mem_ofFn.mp hu
  have adj (a b : Fin i.1) : Link i.2 (r a).1 (r b).1 ↔ (Graph i).Adj a b := link_iff
  refine ⟨s, ⟨wf.1, ⟨⟨_, mem z, rfl⟩, ?_⟩, ?_, ?_, ?_⟩, List.length_ofFn, ?_⟩
  · intro u hu
    obtain ⟨a, rfl⟩ := rows u hu
    exact ⟨a.isLt, (p a).isLt, fun h => ⟨_, mem ⟨a.val + 1, h⟩, rfl⟩⟩
  · intro u hu v hv
    obtain ⟨a, rfl⟩ := rows u hu
    obtain ⟨b, rfl⟩ := rows v hv
    refine ⟨fun ne => ?_, fun h => (adj a b).mpr (step a b h)⟩
    have ab : a ≠ b := fun e => ne (congrArg Fin.val e)
    exact ⟨Fin.val_ne_of_ne (p.injective.ne ab),
      l.inj a (Finset.mem_univ _) b (Finset.mem_univ _) ab⟩
  · intro u hu w hw y hy q hq
    obtain ⟨v, rfl⟩ := rows u hu
    obtain ⟨a, rfl⟩ := rows w hw
    obtain ⟨c, rfl⟩ := rows y hy
    obtain ⟨d, rfl⟩ := rows q hq
    rw [adj, adj]
    exact l.clear v (Finset.mem_univ _) a (Finset.mem_univ _) c (Finset.mem_univ _)
      d (Finset.mem_univ _)
  · intro u hu
    obtain ⟨v, rfl⟩ := rows u hu
    have card := wf.2.2 v
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at card
    obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, eq⟩ := Finset.card_eq_four.mp card
    refine ⟨_, mem a, _, mem b, _, mem c, _, mem d, ⟨Fin.val_ne_of_ne ab,
      Fin.val_ne_of_ne ac, Fin.val_ne_of_ne ad, Fin.val_ne_of_ne bc, Fin.val_ne_of_ne bd,
      Fin.val_ne_of_ne cd⟩, ?_⟩
    intro y hy
    obtain ⟨w, rfl⟩ := rows y hy
    rw [adj, ← SimpleGraph.mem_neighborFinset, eq]
    simp [r, Fin.val_inj]
  · intro u hu
    obtain ⟨a, rfl⟩ := rows u hu
    exact ⟨a.isLt, (p a).isLt, bound a⟩

private theorem rowBound {s : List Row} {n : ℕ}
    (h : ∀ r ∈ s, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n) :
    (bitEncode s).length ≤ s.length * (14 * n + 7) := by
  have small (a : ℕ) (ha : a < n) : a.size ≤ n :=
    Nat.size_le.mpr (ha.trans (Nat.lt_two_pow_self))
  induction s with
  | nil => simp only [List.length_nil, Nat.zero_mul]; exact le_rfl
  | cons a s ih =>
    obtain ⟨u, v, w, z⟩ := a
    obtain ⟨hu, hv, hw, hz⟩ := h _ List.mem_cons_self
    have := small u hu
    have := small v hv
    have := small w hw
    have := small z hz
    have rest := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    change (delimit (bitEncode (u, v, w, z)) ++ bitEncode s).length ≤ _
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, List.length_cons]
    rw [Nat.add_mul s.length 1, one_mul]
    omega

private theorem sizeBound {i : HamiltonianPathUndirectedInstance} {x : Bits}
    (hx : bitDecode x = some i) (wf : WellFormed i) : i.1 ≤ 2 * x.length := by
  classical
  let ends := i.2.map Prod.fst ++ i.2.map Prod.snd
  have sub : List.range i.1 ⊆ ends := by
    intro j hj
    let v : Fin i.1 := ⟨j, List.mem_range.mp hj⟩
    have card := wf.2.2 v
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at card
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < ((Graph i).neighborFinset v).card by omega)
    rw [SimpleGraph.mem_neighborFinset] at hw
    have e := (link_iff (i := i)).mpr hw
    apply List.mem_append.mpr
    rcases e.2 with he | he
    · exact .inl (List.mem_map.mpr ⟨_, he, rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨_, he, rfl⟩)
  have hn := List.nodup_range.length_le_of_subset sub
  have he : i.2.length ≤ x.length := decoded_snd_list_length_le hx
  simp only [ends, List.length_range, List.length_append, List.length_map] at hn
  omega

private def run (f : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := HamiltonianPathUndirectedInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome && f (delimit q.1 ++ q.2)

private theorem polyRun {f : Bits → Bool} (hf : IsPolyTime f) : IsPolyTime (run f) := by
  have unpack : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have left := polyFirstFrame.comp unpack
  have right := polyAfterFrame.comp unpack
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have graph := polyDecodable_prod nat (polyDecodable_list pair)
  have table := polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat pair))
  have guards := IsPolyTime.combine Bool.and (graph _ left) (table _ right)
  apply polyFromRaw (IsPolyTime.combine Bool.and guards ((polyPack left right).comp hf))
  rintro ⟨x, w⟩
  simp only [run, PolyRaw.encode_pair, Function.comp_apply, firstFrame_delimit,
    afterFrame_delimit, unframeBits_encode]

open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq) in
private theorem packed {x w : Bits} {i : HamiltonianPathUndirectedInstance} {s : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some s) :
    bitDecode (delimit x ++ w) = some (i, s) := by
  rw [bitDecode_prod_eq, undelimit_delimit]
  simp [hx, hw]

/-- **HAMILTONIAN PATH on 4-regular planar graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianPathFourRegularPlanar_mem_NP :
    hamiltonianPathFourRegularPlanarDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨f, hf, correct⟩ := testCheck
  refine ⟨Polynomial.C 56 * (Polynomial.X + 1) ^ 2, run f, polyRun hf, ?_⟩
  intro x
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [hamiltonianPathFourRegularPlanarDec, run, hx]
  | some i =>
    simp only [hamiltonianPathFourRegularPlanarDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨wf, feas⟩
      obtain ⟨s, hs, len, bounds⟩ := certificate wf feas
      refine ⟨bitEncode s, ?_, ?_⟩
      · have sz := sizeBound hx wf
        apply (rowBound bounds).trans
        rw [len]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith [Nat.mul_self_le_mul_self sz]
      · have ok := (correct _ _ (packed hx (bitDecode_bitEncode s))).mpr hs
        simp only [run, hx, bitDecode_bitEncode, ok, Option.isSome_some, Bool.and_self]
    · rintro ⟨w, _, accept⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [run, hw] at accept
      | some s =>
        apply sound (s := s)
        apply (correct _ _ (packed hx hw)).mp
        simp only [run, Bool.and_eq_true] at accept
        exact accept.2

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar
