/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThreeDefs
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGridMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# DOMINATING SET on planar graphs of maximum degree three belongs to NP

The proof of `dominatingSetPlanarMaxDegreeThree_mem_NP` combines a sparse domination
certificate with three ranks for each endpoint of an input edge. For any edge, each
other vertex must outrank both endpoints in at least one coordinate. We derive these
ranks from a planar drawing by removing boundary vertices, and recover a drawing by
projecting triples of powers of three. The verifier checks the rank inequalities and
rules out four distinct neighbors. Isolated vertices require no certificate entries,
so the combined length is quadratic in the input length even for binary vertex counts.

Source: membership in NP is derived here for the problem defined in
`CSLibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThreeDefs`
([M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness* (problem [GT2], p. 190)][garey1979computers] (not read; unverified); see also
I. E. Zverovich and V. E. Zverovich, "An induced subgraph characterization of domination
perfect graphs", Journal of Graph Theory 20 (1995), 375-395, doi:10.1002/jgt.3190200313
(not read; unverified), credited in `DominatingSetPlanarMaxDegreeThreeDefs`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThree

open DominatingSet FiveColor

noncomputable section

variable {V : Type} {G : SimpleGraph V}

/-! ## Ordering the boundary of a drawing -/

private def ray (D : Drawing G) (a b c : V) : ℤ :=
  2 * rayEdge D a b (D.x c) (D.y c) - (tick (D.x a ≤ D.x c) - tick (D.x b ≤ D.x c))

private theorem ray_rev (D : Drawing G) {a b : V} (h : a ≠ b) (c : V) :
    ray D b a c = -ray D a b c := by
  unfold ray
  rw [rayEdge_rev D h]
  ring

private theorem ray_exchange (D : Drawing G) {a b c d : V}
    (e : G.Adj a b) (f : G.Adj c d) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (h : D.x c < D.x d) :
    ray D a b d - ray D a b c = ray D c d b - ray D c d a := by
  have sep : ∀ z, D.x c ≤ z → z ≤ D.x d → Span D a b z →
      D.height c d z ≠ D.height a b z := by
    intro z hz hz' hs he
    have ne : ({a, b} : Set V) ≠ {c, d} := fun hh => by
      have : a ∈ ({c, d} : Set V) := hh ▸ Set.mem_insert a _
      simp [ac, ad] at this
    obtain ⟨w, hw, hw', -⟩ := shared_of_equal D e f ne hs
      ⟨(min_le_left ..).trans hz, hz'.trans (le_max_right ..)⟩ he.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
    grind
  have aux (v : V) (hv : v ≠ c) (hv' : v ≠ d) (hs : Span D a b (D.x v)) (he : v = a ∨ v = b) :
      2 * cut D c d (D.x c) (D.x d) v =
        tick (D.x c ≤ D.x v) - tick (D.x d ≤ D.x v) - ray D c d v := by
    unfold ray rayEdge cut
    rcases lt_or_gt_of_ne (D.xinj.ne hv) with l | l
    · simp [tick, l.not_ge, (l.trans h).not_ge, l.not_gt]
    rcases lt_or_gt_of_ne (D.xinj.ne hv') with r | r
    · have hn := sep _ l.le r.le hs
      have hy : D.height a b (D.x v) = D.y v := by
        by_cases ha : v = a
        · simp [ha]
        by_cases hb : v = b
        · simp [hb, D.height_right e.ne]
        exact False.elim (by grind)
      rw [hy] at hn
      rcases lt_or_gt_of_ne hn with t | t <;>
        simp [tick, l, l.le, r.le, r.not_ge, t, t.not_gt]
    · simp [tick, r.not_ge, r.le, l.le]
  have k := edge_diff D e.ne h.le sep
  rw [D.height_left, D.height_right f.ne] at k
  have ka := aux a ac ad ⟨min_le_left .., le_max_left ..⟩ (.inl rfl)
  have kb := aux b bc bd ⟨min_le_right .., le_max_right ..⟩ (.inr rfl)
  unfold ray at *
  have flip (u v : V) (hne : u ≠ v) :
      tick (D.x u ≤ D.x v) + tick (D.x v ≤ D.x u) = 1 := by
    rcases lt_or_gt_of_ne (D.xinj.ne hne) with l | l <;> simp [tick, l.le, l.not_ge]
  have := flip a c ac
  have := flip a d ad
  have := flip b c bc
  have := flip b d bd
  omega

private theorem exchange (D : Drawing G) {a b c d : V}
    (e : G.Adj a b) (f : G.Adj c d) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    ray D a b d - ray D a b c = ray D c d b - ray D c d a := by
  rcases lt_or_gt_of_ne (D.xinj.ne f.ne) with l | l
  · exact ray_exchange D e f ac ad bc bd l
  · have h := ray_exchange D e f.symm ad ac bd bc l
    rw [ray_rev D f.ne, ray_rev D f.ne] at h
    omega

private def before (p : V → V → ℤ) (a b : V) : Prop := (p a b - p b a) % 4 = 1

private theorem asym {p : V → V → ℤ} {a b : V} (h : before p a b) :
    ¬ before p b a := by unfold before at *; omega

private theorem diff {p : V → V → ℤ} {a b : V} (h : before p a b) : a ≠ b := by
  rintro rfl
  exact asym h h

-- The boundary is ordered by the differences of the ray potentials modulo four.
private structure Front (D : Drawing G) (s : Finset V) (B : V → Prop) (p : V → V → ℤ) :
    Prop where
  sub : ∀ {v}, B v → v ∈ s
  init : ∀ {v}, B v → (∃ w ∉ s, G.Adj v w) ∨
    ((∀ w ∈ s, D.x v ≤ D.x w) ∧ ∀ w, p v w = 0)
  parity : ∀ {v}, B v → ∀ w ∈ s, v ≠ w →
    (p v w - tick (D.x v ≤ D.x w)) % 2 = 1
  edge : ∀ {v a b}, B v → a ∈ s → b ∈ s → v ≠ a → v ≠ b → G.Adj a b →
    ray D a b v = p v b - p v a
  trans : ∀ {a b c}, B a → B b → B c → before p a b → before p b c → before p a c

variable {D : Drawing G} {s : Finset V} {B : V → Prop} {p : V → V → ℤ}

private theorem compareOf {a b : V} (ne : a ≠ b)
    (ha : (p a b - tick (D.x a ≤ D.x b)) % 2 = 1)
    (hb : (p b a - tick (D.x b ≤ D.x a)) % 2 = 1) :
    before p a b ∨ before p b a := by
  unfold before
  rcases lt_or_gt_of_ne (D.xinj.ne ne) with l | l <;>
    simp only [tick, l.le, l.not_ge, ↓reduceIte] at ha hb <;> omega

private theorem Front.cmp (H : Front D s B p) {a b : V} (ha : B a) (hb : B b)
    (hne : a ≠ b) : before p a b ∨ before p b a :=
  compareOf (D := D) hne (H.parity ha b (H.sub hb) hne) (H.parity hb a (H.sub ha) hne.symm)

private theorem Front.noCross (H : Front D s B p) {a b c d : V}
    (ha : B a) (hb : B b) (hc : B c) (hd : B d)
    (ab : before p a b) (bc : before p b c) (cd : before p c d)
    (e : G.Adj a c) (f : G.Adj b d) : False := by
  have ad := H.trans ha hb hd ab (H.trans hb hc hd bc cd)
  have eq := exchange D e f (diff ab) (diff ad) (diff bc).symm (diff cd)
  rw [H.edge hd (H.sub ha) (H.sub hc) (diff ad).symm (diff cd).symm e,
    H.edge hb (H.sub ha) (H.sub hc) (diff ab).symm (diff bc) e,
    H.edge hc (H.sub hb) (H.sub hd) (diff bc).symm (diff cd) f,
    H.edge ha (H.sub hb) (H.sub hd) (diff ab) (diff ad) f] at eq
  unfold before at *
  omega

private def Ear (G : SimpleGraph V) (B : V → Prop) (p : V → V → ℤ) (v : V) : Prop :=
  ∀ u, B u → G.Adj v u → ∀ w, B w →
    ¬ (before p u w ∧ before p w v ∨ before p v w ∧ before p w u)

private theorem Front.ear (H : Front D s B p) (ex : ∃ a, B a) :
    ∃ v, B v ∧ Ear G B p v := by
  classical
  let I := fun a b => s.filter fun w => B w ∧ before p a w ∧ before p w b
  let T := fun m => ∃ a b, B a ∧ B b ∧ before p a b ∧ G.Adj a b ∧
    (I a b).Nonempty ∧ (I a b).card = m
  by_cases h : ∃ m, T m
  · obtain ⟨a, b, ha, hb, ab, e, ⟨v, hv⟩, hm⟩ := Nat.find_spec h
    obtain ⟨-, hv, av, vb⟩ := Finset.mem_filter.mp hv
    refine ⟨v, hv, fun u hu f w hw bad => ?_⟩
    have au : u = a ∨ before p a u := by
      by_cases eq : a = u
      · exact .inl eq.symm
      exact .inr ((H.cmp ha hu eq).resolve_right fun l => H.noCross hu ha hv hb l av vb f.symm e)
    have ub : u = b ∨ before p u b := by
      by_cases eq : u = b
      · exact .inl eq
      exact .inr ((H.cmp hu hb eq).resolve_right fun l => H.noCross ha hv hb hu av vb l e f)
    rcases bad with ⟨uw, wv⟩ | ⟨vw, wu⟩
    · have uv := H.trans hu hw hv uw wv
      have ss : I u v ⊂ I a b := by
        refine ⟨fun z hz => ?_, fun l => ?_⟩
        · obtain ⟨hz, hB, uz, zv⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_filter.mpr ⟨hz, hB, ?_, H.trans hB hv hb zv vb⟩
          exact au.elim (fun eq => eq ▸ uz) (fun l => H.trans ha hu hB l uz)
        · exact diff (Finset.mem_filter.mp (l (Finset.mem_filter.mpr
            ⟨H.sub hv, hv, av, vb⟩))).2.2.2 rfl
      exact (Nat.find_min h (hm ▸ Finset.card_lt_card ss))
        ⟨u, v, hu, hv, uv, f.symm, ⟨w, Finset.mem_filter.mpr ⟨H.sub hw, hw, uw, wv⟩⟩, rfl⟩
    · have vu := H.trans hv hw hu vw wu
      have ss : I v u ⊂ I a b := by
        refine ⟨fun z hz => ?_, fun l => ?_⟩
        · obtain ⟨hz, hB, vz, zu⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_filter.mpr ⟨hz, hB, H.trans ha hv hB av vz, ?_⟩
          exact ub.elim (fun eq => eq ▸ zu) (fun l => H.trans hB hu hb zu l)
        · exact diff (Finset.mem_filter.mp (l (Finset.mem_filter.mpr
            ⟨H.sub hv, hv, av, vb⟩))).2.2.1 rfl
      exact (Nat.find_min h (hm ▸ Finset.card_lt_card ss))
        ⟨v, u, hv, hu, vu, f, ⟨w, Finset.mem_filter.mpr ⟨H.sub hw, hw, vw, wu⟩⟩, rfl⟩
  · obtain ⟨v, hv⟩ := ex
    refine ⟨v, hv, fun u hu f w hw bad => h ?_⟩
    rcases bad with ⟨l, r⟩ | ⟨l, r⟩
    · exact ⟨_, u, v, hu, hv, H.trans hu hw hv l r, f.symm,
        ⟨w, Finset.mem_filter.mpr ⟨H.sub hw, hw, l, r⟩⟩, rfl⟩
    · exact ⟨_, v, u, hv, hu, H.trans hv hw hu l r, f,
        ⟨w, Finset.mem_filter.mpr ⟨H.sub hw, hw, l, r⟩⟩, rfl⟩

private def Few (G : SimpleGraph V) : Prop :=
  ∀ v a b c d, G.Adj v a → G.Adj v b → G.Adj v c → G.Adj v d →
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d

private def nextB (G : SimpleGraph V) (s : Finset V) (B : V → Prop) (v u : V) : Prop :=
  u ≠ v ∧ u ∈ s ∧ (B u ∨ G.Adj v u)

private def updated (D : Drawing G) (B : V → Prop) [DecidablePred B]
    (p : V → V → ℤ) (v a b : V) : ℤ :=
  if B a then p a b else p v b + ray D v a b

private theorem angle {v a b : V} (va : D.x v < D.x a) (vb : D.x v < D.x b)
    (ab : D.slope v b < D.slope v a) : ray D v a b - ray D v b a = 1 := by
  have l := (D.height_lt_iff_slope (b := b) (c := a) vb).mpr ab
  have r := (D.height_lt_iff_slope (b := b) (c := a) va).mpr ab
  rw [D.height_right (fun he => va.ne (congrArg D.x he))] at r
  rw [D.height_right (fun he => vb.ne (congrArg D.x he))] at l
  have ne : a ≠ b := by rintro rfl; exact lt_irrefl _ ab
  rcases lt_or_gt_of_ne (D.xinj.ne ne) with h | h <;>
    simp [ray, rayEdge, tick, l, r.not_gt, va.le, vb.le, h.le, h.not_ge]

section

variable [DecidablePred B] {v : V}

private theorem inheritOrder (H : Front D s B p) (hv : B v)
    {a b : V} (ha : nextB G s B v a) (hb : nextB G s B v b) (old : B a ∨ B b) :
    before (updated D B p v) a b ↔ before p (if B a then a else v) (if B b then b else v) := by
  by_cases ba : B a <;> by_cases bb : B b
  · simp [before, updated, ba, bb]
  · have e := H.edge ba (H.sub hv) hb.2.1 ha.1 (fun h => bb (h ▸ ba))
      (hb.2.2.resolve_left bb)
    simp only [before, updated, ba, bb, ↓reduceIte]
    omega
  · have e := H.edge bb (H.sub hv) ha.2.1 hb.1 (fun h => ba (h ▸ bb))
      (ha.2.2.resolve_left ba)
    simp only [before, updated, ba, bb, ↓reduceIte]
    omega
  · tauto

private theorem Front.step [DecidableEq V] (H : Front D s B p) (hv : B v) (few : Few G) :
    Front D (s.erase v) (nextB G s B v) (updated D B p v) := by
  let q := updated D B p v
  have par (a) (ha : nextB G s B v a) (w) (hw : w ∈ s.erase v) (ne : a ≠ w) :
      (q a w - tick (D.x a ≤ D.x w)) % 2 = 1 := by
    obtain ⟨hn, hw⟩ := Finset.mem_erase.mp hw
    by_cases h : B a
    · simpa [q, updated, h] using H.parity h w hw ne
    · have l := H.parity hv w hw hn.symm
      simp only [q, updated, h, ↓reduceIte, ray]
      omega
  have sub : ∀ a, nextB G s B v a → a ∈ s.erase v :=
    fun _ ha => Finset.mem_erase.mpr ⟨ha.1, ha.2.1⟩
  refine ⟨fun {_} => sub _, ?_, fun {_} => par _, ?_, ?_⟩
  · intro a ha
    rcases ha.2.2 with ba | e
    · rcases H.init ba with ⟨w, hw, e⟩ | ⟨l, z⟩
      · exact .inl ⟨w, fun h => hw (Finset.mem_of_mem_erase h), e⟩
      · exact .inr ⟨fun w hw => l w (Finset.mem_of_mem_erase hw), by simp [updated, ba, z]⟩
    · exact .inl ⟨v, Finset.notMem_erase _ _, e.symm⟩
  · intro a b c ha hb hc ab ac e
    obtain ⟨bv, hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨cv, hc⟩ := Finset.mem_erase.mp hc
    by_cases ba : B a
    · simpa [updated, ba] using H.edge ba hb hc ab ac e
    · have eq := exchange D e (ha.2.2.resolve_left ba) bv ab.symm cv ac.symm
      rw [H.edge hv hb hc bv.symm cv.symm e] at eq
      simp only [updated, ba, ↓reduceIte]
      omega
  · intro a b c ha hb hc ab bc
    have ac : a ≠ c := by rintro rfl; exact asym ab bc
    refine (compareOf (D := D) ac (par a ha c (sub c hc) ac)
      (par c hc a (sub a ha) ac.symm)).resolve_right fun ca => ?_
    have noOld {i j k} (hi : nextB G s B v i) (hj : nextB G s B v j)
        (hk : nextB G s B v k) (ij : before q i j) (jk : before q j k)
        (ki : before q k i) (bi : B i) : False := by
      have l := (inheritOrder H hv hi hj (.inl bi)).mp ij
      have r := (inheritOrder H hv hk hi (.inr bi)).mp ki
      simp only [bi, ↓reduceIte] at l r
      have mid := H.trans (a := if B k then k else v) (c := if B j then j else v)
        (by split <;> assumption) bi (by split <;> assumption) r l
      by_cases o : B j ∨ B k
      · exact asym mid ((inheritOrder H hv hj hk o).mp jk)
      · simp only [(not_or.mp o).1, (not_or.mp o).2, ↓reduceIte] at mid
        exact diff mid rfl
    have na := noOld ha hb hc ab bc ca
    have nb := noOld hb hc ha bc ca ab
    have nc := noOld hc ha hb ca ab bc
    have ea := ha.2.2.resolve_left na
    have eb := hb.2.2.resolve_left nb
    have ec := hc.2.2.resolve_left nc
    rcases H.init hv with ⟨w, hw, e⟩ | ⟨lo, zero⟩
    · have h := few v a b c w ea eb ec e
      have := diff ab
      have := diff bc
      have := ha.2.1
      have := hb.2.1
      have := hc.2.1
      grind
    · have down {i j} (hi : nextB G s B v i) (hj : nextB G s B v j)
          (ni : ¬ B i) (nj : ¬ B j) (ij : before q i j) :
          D.slope v j < D.slope v i := by
        have li := (lo i hi.2.1).lt_of_ne (D.xinj.ne hi.1.symm)
        have lj := (lo j hj.2.1).lt_of_ne (D.xinj.ne hj.1.symm)
        refine lt_of_not_ge fun ge => ?_
        have ang := angle (D := D) lj li (ge.lt_of_ne (D.slope_ne (hi.2.2.resolve_left ni)
          (hj.2.2.resolve_left nj) li lj (diff ij)))
        simp only [before, q, updated, ni, nj, ↓reduceIte, zero] at ij
        omega
      exact lt_asymm (down ha hb na nb ab)
        ((down hc ha nc na ca).trans (down hb hc nb nc bc))

end

/-! ## Assigning three ranks by induction on the remaining vertices -/

private abbrev Rank := ℕ × ℕ × ℕ

private def Beats (z a b : Rank) : Prop :=
  (a.1 < z.1 ∧ b.1 < z.1) ∨ (a.2.1 < z.2.1 ∧ b.2.1 < z.2.1) ∨
    (a.2.2 < z.2.2 ∧ b.2.2 < z.2.2)

private theorem Beats.swap {a b z : Rank} (h : Beats z a b) : Beats z b a :=
  h.imp And.symm (Or.imp And.symm And.symm)

private def Good (G : SimpleGraph V) (s : Finset V) (r : V → Rank) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a = b ∨ G.Adj a b → ∀ z ∈ s, z ≠ a → z ≠ b → Beats (r z) (r a) (r b)

private structure Ranking (G : SimpleGraph V) (s : Finset V) (B : V → Prop)
    (p : V → V → ℤ) (r : V → Rank) : Prop where
  good : Good G s r
  ordered : ∀ {a b}, B a → B b → before p a b →
    (r a).1 < (r b).1 ∧ (r b).2.1 < (r a).2.1
  exposed : ∀ {a z}, B a → z ∈ s → z ≠ a → (r a).1 < (r z).1 ∨ (r a).2.1 < (r z).2.1

-- Insert the peeled vertex between the two parts of the previous boundary.
private theorem extend [DecidableEq V] [DecidablePred B] {v : V}
    (H : Front D s B p) (hv : B v) (ear : Ear G B p v) {r : V → Rank}
    (R : Ranking G (s.erase v) (nextB G s B v) (updated D B p v) r) :
    ∃ t, Ranking G s B p t := by
  classical
  let L := s.filter fun a => B a ∧ before p a v
  let U := s.filter fun a => B a ∧ before p v a
  let x := L.sup fun a => (r a).1 + 1
  let y := U.sup fun a => (r a).2.1 + 1
  let h := s.sup fun a => (r a).2.2
  let t (a : V) : Rank := if a = v then (2*x, 2*y, h+1)
    else (2*(r a).1+1, 2*(r a).2.1+1, (r a).2.2)
  have old {a} (ha : B a) (ne : a ≠ v) : nextB G s B v a :=
    ⟨ne, H.sub ha, .inl ha⟩
  have ord {a b} (ha : B a) (hb : B b) (av : a ≠ v) (bv : b ≠ v) (l : before p a b) :=
    R.ordered (old ha av) (old hb bv) (by simpa [before, updated, ha, hb] using l)
  have left {a} (ha : B a) (l : before p a v) : (r a).1 + 1 ≤ x :=
    Finset.le_sup (f := fun a => (r a).1 + 1) (Finset.mem_filter.mpr ⟨H.sub ha, ha, l⟩)
  have right {a} (ha : B a) (l : before p v a) : (r a).2.1 + 1 ≤ y :=
    Finset.le_sup (f := fun a => (r a).2.1 + 1) (Finset.mem_filter.mpr ⟨H.sub ha, ha, l⟩)
  have across {a b} (la : a ∈ L) (ub : b ∈ U) :
      (r a).1 < (r b).1 ∧ (r b).2.1 < (r a).2.1 := by
    obtain ⟨-, ha, l⟩ := Finset.mem_filter.mp la
    obtain ⟨-, hb, u⟩ := Finset.mem_filter.mp ub
    exact ord ha hb (diff l) (diff u).symm (H.trans ha hv hb l u)
  have boundary {a b} (ha : B a) (hb : B b) (ab : before p a b) :
      (t a).1 < (t b).1 ∧ (t b).2.1 < (t a).2.1 := by
    by_cases av : a = v
    · subst a
      have l : x ≤ (r b).1 := Finset.sup_le fun _ hl =>
        (across hl (Finset.mem_filter.mpr ⟨H.sub hb, hb, ab⟩)).1
      have := right hb ab
      simp only [t, (diff ab).symm, ↓reduceIte]
      omega
    by_cases bv : b = v
    · subst b
      have l : y ≤ (r a).2.1 := Finset.sup_le fun _ hu =>
        (across (Finset.mem_filter.mpr ⟨H.sub ha, ha, ab⟩) hu).2
      have := left ha ab
      simp only [t, av, ↓reduceIte]
      omega
    have := ord ha hb av bv ab
    simp only [t, av, bv, ↓reduceIte]
    omega
  have visible {z} (hz : z ∈ s.erase v) :
      (t v).1 < (t z).1 ∨ (t v).2.1 < (t z).2.1 := by
    simp only [t, (Finset.mem_erase.mp hz).1, ↓reduceIte]
    by_cases hx : x ≤ (r z).1
    · omega
    right
    suffices y ≤ (r z).2.1 by omega
    apply Finset.sup_le
    intro b hb
    have lt : (r z).1 < (r b).1 :=
      lt_of_lt_of_le (lt_of_not_ge hx) (Finset.sup_le fun _ hl => (across hl hb).1 : x ≤ _)
    obtain ⟨-, hb, vb⟩ := Finset.mem_filter.mp hb
    exact (R.exposed (old hb (diff vb).symm) hz
      (fun eq => lt.ne (congrArg (fun u => (r u).1) eq))).resolve_left lt.not_gt
  have fresh {a z} (ha : a ∈ s) (e : G.Adj v a) (hz : z ∈ s.erase v) (za : z ≠ a) :
      Beats (t z) (t v) (t a) := by
    have na : nextB G s B v a := ⟨e.ne.symm, ha, .inr e⟩
    simp only [Beats, t, e.ne.symm, (Finset.mem_erase.mp hz).1, ↓reduceIte]
    rcases R.exposed na hz za with l | l
    · have hx : x ≤ (r z).1 := by
        apply Finset.sup_le
        intro b hb
        obtain ⟨-, hb, bv⟩ := Finset.mem_filter.mp hb
        by_cases ba : b = a
        · exact ba.symm ▸ l
        have q := (inheritOrder H hv (old hb (diff bv)) na (.inl hb)).mpr (by
          simp only [hb, ↓reduceIte]
          split
          · rename_i ha'
            exact (H.cmp hb ha' ba).resolve_right fun ab => ear _ ha' e _ hb (.inl ⟨ab, bv⟩)
          · exact bv)
        exact (R.ordered (old hb (diff bv)) na q).1.trans l
      omega
    · have hy : y ≤ (r z).2.1 := by
        apply Finset.sup_le
        intro b hb
        obtain ⟨-, hb, vb⟩ := Finset.mem_filter.mp hb
        by_cases ba : b = a
        · exact ba.symm ▸ l
        have q := (inheritOrder H hv na (old hb (diff vb).symm) (.inr hb)).mpr (by
          simp only [hb, ↓reduceIte]
          split
          · rename_i ha'
            exact (H.cmp ha' hb (Ne.symm ba)).resolve_right fun ab =>
              ear _ ha' e _ hb (.inr ⟨vb, ab⟩)
          · exact vb)
        exact (R.ordered na (old hb (diff vb).symm) q).2.trans l
      omega
  have mem {a} (ha : a ∈ s) (av : a ≠ v) := Finset.mem_erase.mpr ⟨av, ha⟩
  refine ⟨t, ?_, fun ha hb ab => boundary ha hb ab, ?_⟩
  · intro a ha b hb e z hz za zb
    by_cases av : a = v
    · subst a
      rcases e with rfl | e
      · exact (visible (mem hz za)).imp (fun h => ⟨h, h⟩) (fun h => .inl ⟨h, h⟩)
      exact fresh hb e (mem hz za) zb
    by_cases bv : b = v
    · subst b
      exact (fresh ha (e.resolve_left av).symm (mem hz zb) za).swap
    by_cases zv : z = v
    · subst z
      have : (r a).2.2 ≤ h := Finset.le_sup (f := fun u => (r u).2.2) ha
      have : (r b).2.2 ≤ h := Finset.le_sup (f := fun u => (r u).2.2) hb
      simp only [Beats, t, av, bv, ↓reduceIte]
      omega
    have hg := R.good _ (mem ha av) _ (mem hb bv) e _ (mem hz zv) za zb
    simp only [Beats, t, av, bv, zv, ↓reduceIte] at *
    omega
  · intro a z ha hz za
    by_cases av : a = v
    · subst a
      exact visible (mem hz za)
    by_cases zv : z = v
    · subst z
      exact (H.cmp ha hv av).imp (fun l => (boundary ha hv l).1) (fun l => (boundary hv ha l).2)
    have := R.exposed (old ha av) (mem hz zv) za
    simp only [t, av, zv, ↓reduceIte]
    omega

private theorem realize (D : Drawing G) (few : Few G) (s : Finset V) :
    ∀ {B p}, Front D s B p → ∃ r, Ranking G s B p r := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have go {C q} (H : Front D s C q) (ex : ∃ v, C v) : ∃ r, Ranking G s C q r := by
      obtain ⟨v, hv, he⟩ := H.ear ex
      obtain ⟨r, hr⟩ := ih _ (Finset.erase_ssubset (H.sub hv)) (H.step hv few)
      exact extend H hv he hr
    intro B p H
    by_cases ex : ∃ v, B v
    · exact go H ex
    suffices ∃ r, Good G s r by
      obtain ⟨r, hr⟩ := this
      exact ⟨r, hr, fun ha => (ex ⟨_, ha⟩).elim, fun ha => (ex ⟨_, ha⟩).elim⟩
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => (0, 0, 0), by simp [Good]⟩
    obtain ⟨v, hv, lo⟩ := Finset.exists_min_image s D.x hs
    have start : Front D s (· = v) (fun _ _ => 0) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro _ rfl
        exact hv
      · rintro _ rfl
        exact .inr ⟨lo, fun _ => rfl⟩
      · rintro _ rfl w hw _
        simp [tick, lo w hw]
      · rintro _ a b rfl ha hb _ _ _
        have l := (lo a ha).lt_of_ne (D.xinj.ne (by assumption))
        have r := (lo b hb).lt_of_ne (D.xinj.ne (by assumption))
        simp [ray, rayEdge, tick, l.not_ge, r.not_ge]
      · intro a b c _ _ _ ab
        simp [before] at ab
    obtain ⟨r, hr⟩ := go start ⟨v, rfl⟩
    exact ⟨r, hr.good⟩

/-! ## Projecting the ranks to a crossing-free drawing -/

private def coord (r : Rank) (j : Fin 3) : ℝ :=
  (3 : ℝ) ^ (if j = 0 then r.1 else if j = 1 then r.2.1 else r.2.2)

private theorem coord_pos (r : Rank) (j : Fin 3) : 0 < coord r j := by
  unfold coord
  positivity

private theorem Beats.large {z a b : Rank} (h : Beats z a b) :
    ∃ j, 2 * coord a j < coord z j ∧ 2 * coord b j < coord z j := by
  have pow {m n : ℕ} (l : m < n) : 2 * (3 : ℝ) ^ m < 3 ^ n := by
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) l)
    rw [pow_succ]
    linarith [show (0 : ℝ) < 3 ^ m by positivity]
  rcases h with h | h | h
  · exact ⟨0, pow h.1, pow h.2⟩
  · exact ⟨1, pow h.1, pow h.2⟩
  · exact ⟨2, pow h.1, pow h.2⟩

private def point (r : Rank) : ℝ × ℝ := (coord r 0 - coord r 2, coord r 1 - coord r 2)

private def mix (a b : Rank) (t : ℝ) (j : Fin 3) := (1-t) * coord a j + t * coord b j

private theorem lift_segment {a b : Rank} {P : ℝ × ℝ}
    (hp : P ∈ SimpleGraph.Segment (point a) (point b)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ j, mix a b t j - mix a b t 2 =
      if j = 0 then P.1 else if j = 1 then P.2 else 0 := by
  obtain ⟨t, ht, ht', hx, hy⟩ := hp
  refine ⟨t, ht, ht', fun j => ?_⟩
  rw [hx, hy]
  fin_cases j <;> norm_num [mix, point] <;> ring

private theorem heavier {a b c d : Rank} {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (ha : Beats a c d) (hb : Beats b c d) :
    ∃ j, mix c d u j < mix a b t j := by
  have upper {z : Rank} (hz : Beats z c d) : ∃ j, 2 * mix c d u j < coord z j := by
    obtain ⟨j, l, r⟩ := hz.large
    refine ⟨j, ?_⟩
    unfold mix
    by_cases h : u = 0
    · simpa [h] using l
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr l.le),
      mul_pos (hu.lt_of_ne (Ne.symm h)) (sub_pos.mpr r)]
  rcases le_total (2*t) 1 with h | h
  · obtain ⟨j, l⟩ := upper ha
    refine ⟨j, ?_⟩
    unfold mix at *
    nlinarith [mul_nonneg ht (coord_pos b j).le,
      mul_nonneg (sub_nonneg.mpr h) (coord_pos a j).le]
  · obtain ⟨j, l⟩ := upper hb
    refine ⟨j, ?_⟩
    unfold mix at *
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (coord_pos a j).le,
      mul_nonneg (sub_nonneg.mpr h) (coord_pos b j).le]

private theorem apart {a b c d : Rank} (ha : Beats a c d) (hb : Beats b c d)
    (hc : Beats c a b) (hd : Beats d a b) {P : ℝ × ℝ}
    (h : P ∈ SimpleGraph.Segment (point a) (point b))
    (k : P ∈ SimpleGraph.Segment (point c) (point d)) : False := by
  obtain ⟨t, ht, ht', lt⟩ := lift_segment h
  obtain ⟨u, hu, hu', lu⟩ := lift_segment k
  obtain ⟨i, hi⟩ := heavier ht ht' hu hu' ha hb
  obtain ⟨j, hj⟩ := heavier hu hu' ht ht' hc hd
  linarith [(lt i).trans (lu i).symm, (lt j).trans (lu j).symm]

private theorem endpoint (a : ℝ × ℝ) : a ∈ SimpleGraph.Segment a a :=
  ⟨0, le_rfl, zero_le_one, by simp, by simp⟩

private theorem turn {a b P : ℝ × ℝ} (h : P ∈ SimpleGraph.Segment a b) :
    P ∈ SimpleGraph.Segment b a := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  exact ⟨1-t, sub_nonneg.mpr ht', sub_le_self _ ht, by rw [hx]; ring, by rw [hy]; ring⟩

private theorem incident {a b c P : ℝ × ℝ} (h : P ∈ SimpleGraph.Segment a b)
    (k : P ∈ SimpleGraph.Segment a c) (bc : b ∉ SimpleGraph.Segment a c)
    (cb : c ∉ SimpleGraph.Segment a b) : P = a := by
  obtain ⟨t, ht, -, hx, hy⟩ := h
  obtain ⟨u, hu, -, kx, ky⟩ := k
  by_cases tz : t = 0
  · exact Prod.ext (by simpa [tz] using hx) (by simpa [tz] using hy)
  by_cases uz : u = 0
  · exact Prod.ext (by simpa [uz] using kx) (by simpa [uz] using ky)
  exfalso
  rcases le_total t u with l | l
  · apply cb
    refine ⟨t/u, div_nonneg ht hu, (div_le_one (hu.lt_of_ne (Ne.symm uz))).mpr l, ?_, ?_⟩
    · field_simp
      linarith
    · field_simp
      linarith
  · apply bc
    refine ⟨u/t, div_nonneg hu ht, (div_le_one (ht.lt_of_ne (Ne.symm tz))).mpr l, ?_, ?_⟩
    · field_simp
      linarith
    · field_simp
      linarith

private theorem planar [Fintype V] {r : V → Rank} (h : Good G Finset.univ r) :
    G.IsPlanar := by
  have good {a b z : V} (e : a = b ∨ G.Adj a b) (l : z ≠ a) (k : z ≠ b) :=
    h a (Finset.mem_univ _) b (Finset.mem_univ _) e z (Finset.mem_univ _) l k
  have avoid {a b z : V} (e : a = b ∨ G.Adj a b) (l : z ≠ a) (k : z ≠ b) :
      point (r z) ∉ SimpleGraph.Segment (point (r a)) (point (r b)) :=
    apart (good e l k) (good e l k) (good (.inl rfl) l.symm l.symm)
      (good (.inl rfl) k.symm k.symm) (endpoint _)
  have inj : Function.Injective (point ∘ r) := by
    intro a b eq
    by_contra ne
    apply avoid (.inl rfl) ne ne
    change point (r a) = point (r b) at eq
    rw [eq]
    exact endpoint _
  refine .inr ⟨_, inj, fun _ _ e => inj.ne e.ne, ?_⟩
  intro a b c d e f ne P hp
  simp only [Function.comp_apply, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hp ⊢
  have meet {i j k : V} (ij : G.Adj i j) (ik : G.Adj i k) (jk : j ≠ k)
      (u : P ∈ SimpleGraph.Segment (point (r i)) (point (r j)))
      (w : P ∈ SimpleGraph.Segment (point (r i)) (point (r k))) : P = point (r i) :=
    incident u w (avoid (.inr ik) ij.ne.symm jk) (avoid (.inr ij) ik.ne.symm jk.symm)
  by_cases ac : a = c
  · subst c
    have l := meet e f (by rintro rfl; exact ne rfl) hp.1 hp.2
    exact ⟨.inl l, .inl l⟩
  by_cases ad : a = d
  · subst d
    have l := meet e f.symm (by rintro rfl; exact ne (Set.pair_comm ..)) hp.1 (turn hp.2)
    exact ⟨.inl l, .inr l⟩
  by_cases bc : b = c
  · subst c
    have l := meet e.symm f ad (turn hp.1) hp.2
    exact ⟨.inr l, .inl l⟩
  by_cases bd : b = d
  · subst d
    have l := meet e.symm f.symm ac (turn hp.1) (turn hp.2)
    exact ⟨.inr l, .inr l⟩
  exact (apart (good (.inr f) ac ad) (good (.inr f) bc bd)
    (good (.inr e) (Ne.symm ac) (Ne.symm bc)) (good (.inr e) (Ne.symm ad) (Ne.symm bd))
    hp.1 hp.2).elim

/-! ## Restricting the certificate to edge endpoints -/

open Classical in
private theorem few_iff [Fintype V] :
    Few G ↔ ∀ v, G.degree v ≤ 3 := by
  constructor
  · intro h v
    by_contra! lt
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 4) (β := G.neighborSet v)
      (by rw [Fintype.card_fin, G.card_neighborSet_eq_degree]; exact lt)
    have inj := Subtype.val_injective.comp f.injective
    have ne : ∀ i j, (f i).val = (f j).val → i = j := fun _ _ => @inj _ _
    have q := h v _ _ _ _ (f 0).property (f 1).property (f 2).property (f 3).property
    simp only [show ∀ a b, (f a).val = (f b).val ↔ a = b from
      fun a b => ⟨ne a b, fun e => e ▸ rfl⟩] at q
    revert q
    decide
  · intro h v a b c d ha hb hc hd
    by_contra! n
    obtain ⟨ab, ac, ad, bc, bd, cd⟩ := n
    have sub : ({a, b, c, d} : Finset V) ⊆ G.neighborFinset v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have l := (Finset.card_le_card sub).trans (h v)
    simp [ab, ac, ad, bc, bd, cd] at l

private def compress [Fintype V] (f : V → ℕ) (a : V) :=
  (Finset.univ.filter fun v => f v < f a).card

private theorem compactRanks [Fintype V] [Nonempty V] (hp : G.IsPlanar) (hf : Few G) :
    ∃ r, Good G Finset.univ r ∧ ∀ v, (r v).1 ≤ Fintype.card V ∧
      (r v).2.1 ≤ Fintype.card V ∧ (r v).2.2 ≤ Fintype.card V := by
  obtain ⟨D⟩ := drawing_of_planar hp
  have init : Front D Finset.univ (fun _ => False) (fun _ _ => 0) :=
    ⟨by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨r, h⟩ := realize D hf _ init
  let f := fun v => (r v).1
  let g := fun v => (r v).2.1
  let k := fun v => (r v).2.2
  have mono (F : V → ℕ) {a b : V} (l : F a < F b) : compress F a < compress F b := by
    apply Finset.card_lt_card
    exact ⟨Finset.monotone_filter_right _ (fun _ _ m => m.trans l),
      fun back => (lt_irrefl (F a)) (Finset.mem_filter.mp
        (back (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l⟩))).2⟩
  refine ⟨fun v => (compress f v, compress g v, compress k v), ?_, fun v =>
    ⟨Finset.card_le_univ _, Finset.card_le_univ _, Finset.card_le_univ _⟩⟩
  intro a ha b hb e z hz za zb
  rcases h.good a ha b hb e z hz za zb with w | w | w
  · exact .inl ⟨mono f w.1, mono f w.2⟩
  · exact .inr (.inl ⟨mono g w.1, mono g w.2⟩)
  · exact .inr (.inr ⟨mono k w.1, mono k w.2⟩)

open DominatingSetGirthNineHX85K14Free
  (Bits Edges Link Test Reads readsId readsConst testSimple Covers testCovers covers_sound
    covers_complete covers_length)
open DominatingSetPartialGrid (active active_card ends)
open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

private abbrev Row := ℕ × Rank

private def Chart (es : Edges) (l : List Row) : Prop :=
  (∀ e ∈ es, (∃ a ∈ l, a.1 = e.1) ∧ ∃ b ∈ l, b.1 = e.2) ∧
  (∀ a ∈ l, ∀ b ∈ l, ∀ z ∈ l, (a.1 = b.1 ∨ Link es a.1 b.1) →
    z.1 ≠ a.1 → z.1 ≠ b.1 → Beats z.2 a.2 b.2) ∧
  ∀ v ∈ l, ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ d ∈ l,
    Link es v.1 a.1 → Link es v.1 b.1 → Link es v.1 c.1 → Link es v.1 d.1 →
      a.1 = b.1 ∨ a.1 = c.1 ∨ a.1 = d.1 ∨ b.1 = c.1 ∨ b.1 = d.1 ∨ c.1 = d.1

private abbrev Inst := DominatingSetInstance

private theorem adj {i : Inst} {a b : Fin i.1} :
    (Graph i).Adj a b ↔ Link i.2.1 a.val b.val := by
  change (a ≠ b ∧ _) ↔ _
  simp only [DominatingSetGirthNineHX85K14Free.Link, Ne, Fin.val_inj]

private theorem chart_sound {i : Inst} {l : List Row} (h : Chart i.2.1 l) :
    (Graph i).IsPlanar ∧ Few (Graph i) := by
  classical
  let S (a : Fin i.1) := ∃ r, (a.val, r) ∈ l
  have endsIn {a b : Fin i.1} (e : (Graph i).Adj a b) : S a ∧ S b := by
    have aux {u v : Fin i.1} (uv : (u.val, v.val) ∈ i.2.1) : S u ∧ S v := by
      obtain ⟨⟨⟨x, y⟩, hx, rfl⟩, ⟨⟨w, z⟩, hw, rfl⟩⟩ := h.1 _ uv
      exact ⟨⟨y, hx⟩, ⟨z, hw⟩⟩
    exact (adj.mp e).2.elim aux fun m => (aux m).symm
  have sel (a : Fin i.1) : ∃ r, S a → (a.val, r) ∈ l := by
    by_cases ha : S a
    · exact ⟨ha.choose, fun _ => ha.choose_spec⟩
    · exact ⟨(0, 0, 0), fun e => (ha e).elim⟩
  choose r hr using sel
  refine ⟨?_, ?_⟩
  · let m := Finset.univ.sup fun a => (r a).1
    let t (a : Fin i.1) : Rank := if S a then ((r a).1, (r a).2.1 + 1, (r a).2.2)
      else (m + a.val + 1, 0, i.1 - a.val)
    apply planar (r := t)
    intro a _ b _ e z _ za zb
    by_cases sa : S a
    · have sb : S b := e.elim (fun eq => eq ▸ sa) fun f => (endsIn f).2
      by_cases sz : S z
      · have w := h.2.1 _ (hr a sa) _ (hr b sb) _ (hr z sz)
          (e.imp (congrArg Fin.val) adj.mp) (Fin.val_ne_of_ne za) (Fin.val_ne_of_ne zb)
        simpa [Beats, t, sa, sb, sz] using w
      · have la : (r a).1 ≤ m := Finset.le_sup (f := fun u => (r u).1) (Finset.mem_univ _)
        have lb : (r b).1 ≤ m := Finset.le_sup (f := fun u => (r u).1) (Finset.mem_univ _)
        simp only [Beats, t, sa, sb, sz, ↓reduceIte]
        omega
    · obtain rfl := e.resolve_right fun f => sa (endsIn f).1
      have := Fin.val_ne_of_ne za
      simp only [Beats, t, sa, ↓reduceIte]
      split_ifs <;> simp only <;> omega
  · intro v a b c d ha hb hc hd
    have dup := h.2.2 _ (hr v (endsIn ha).1) _ (hr a (endsIn ha).2) _ (hr b (endsIn hb).2)
      _ (hr c (endsIn hc).2) _ (hr d (endsIn hd).2) (adj.mp ha) (adj.mp hb) (adj.mp hc) (adj.mp hd)
    simpa only [Fin.val_inj] using dup

open Cslib.Complexity.FramedCNF in
private theorem chart_complete {i : Inst} {x : Bits} (hx : bitDecode x = some i)
    (hw : WellFormed i) :
    ∃ l, Chart i.2.1 l ∧ (bitEncode l).length ≤ 28 * (x.length + 1)^2 := by
  classical
  have hn : 0 < i.1 := hw.2.1.trans_le hw.2.2.1
  let instVertices : Nonempty (Fin i.1) := ⟨⟨0, hn⟩⟩
  have few := few_iff.mpr hw.2.2.2.2
  obtain ⟨r, good, bounds⟩ := compactRanks hw.2.2.2.1 few
  simp only [Fintype.card_fin] at bounds
  let row (a : Fin i.1) : Row := (a.val, r a)
  let l := (active i).toList.map row
  have mem {a : Row} (ha : a ∈ l) : ∃ v, a = row v := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨v, rfl⟩
  have listed {a : Fin i.1} (ha : a ∈ active i) : row a ∈ l :=
    List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
  refine ⟨l, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, -⟩ := hw.1.2 _ he
    obtain ⟨a, b⟩ := ends (i := i) (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) he
    exact ⟨⟨_, listed a, rfl⟩, ⟨_, listed b, rfl⟩⟩
  · intro a ha b hb z hz
    obtain ⟨u, rfl⟩ := mem ha
    obtain ⟨v, rfl⟩ := mem hb
    obtain ⟨w, rfl⟩ := mem hz
    intro e wu wv
    exact good u (Finset.mem_univ _) v (Finset.mem_univ _) (e.imp Fin.ext adj.mpr)
      w (Finset.mem_univ _) (mt (congrArg Fin.val) wu) (mt (congrArg Fin.val) wv)
  · intro v hv a ha b hb c hc d hd
    obtain ⟨v, rfl⟩ := mem hv
    obtain ⟨a, rfl⟩ := mem ha
    obtain ⟨b, rfl⟩ := mem hb
    obtain ⟨c, rfl⟩ := mem hc
    obtain ⟨d, rfl⟩ := mem hd
    intro va vb vc vd
    simpa only [row, Fin.val_inj] using few v a b c d (adj.mpr va) (adj.mpr vb)
      (adj.mpr vc) (adj.mpr vd)
  · have size : i.1.size ≤ x.length := by
      obtain ⟨p, q, eq, hp, -⟩ := decoded_pair_parts hx
      have norm := length_normalizeNat_le p
      rw [normalizeNat_eq_encode_decode, Option.some.inj hp,
        BinaryNatEncoding.length_encodeNat] at norm
      rw [eq, List.length_append, length_delimit]
      omega
    have len : l.length ≤ 2 * x.length := by
      simp only [l, List.length_map, Finset.length_toList]
      exact (active_card i).trans (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx))
    have total : (bitEncode l).length ≤ l.length * (14 * x.length + 7) := by
      change ((l.map bitEncode |>.map delimit).flatten).length ≤ _
      rw [List.length_flatten]
      apply le_trans (List.sum_le_length_nsmul _ (14 * x.length + 7) ?_)
      · simp [smul_eq_mul]
      · intro m hm
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
        obtain ⟨a, rfl⟩ := mem hz
        have ua := (Nat.size_le_size a.isLt.le).trans size
        have ra := (Nat.size_le_size (bounds a).1).trans size
        have rb := (Nat.size_le_size (bounds a).2.1).trans size
        have rc := (Nat.size_le_size (bounds a).2.2).trans size
        change (delimit (bitEncode (a.val, (r a).1, (r a).2.1, (r a).2.2))).length ≤ _
        simp only [length_delimit, PolyTime.len_pair, BinaryNatEncoding.length_bitEncode]
        omega
    exact total.trans ((Nat.mul_le_mul_right _ len).trans (by nlinarith))

/-! ## Checking the certificate on decoded data -/

variable {X : Type} [BitstringEncoding X]

private theorem testGuard {P Q : X → Prop} (hp : Test P) (hq : Test Q) :
    Test (fun x => P x → Q x) := by
  simpa only [imp_iff_not_or] using hp.neg.either hq

private theorem testRanks {es : X → Edges} {a b z : X → Row}
    (he : Reads es) (ha : Reads a) (hb : Reads b) (hz : Reads z) :
    Test (fun x => ((a x).1 = (b x).1 ∨ Link (es x) (a x).1 (b x).1) →
      (z x).1 ≠ (a x).1 → (z x).1 ≠ (b x).1 → Beats (z x).2 (a x).2 (b x).2) := by
  refine testGuard ((ha.fst.eq hb.fst).either (he.link ha.fst hb.fst)) ?_
  refine testGuard (hz.fst.eq ha.fst).neg (testGuard (hz.fst.eq hb.fst).neg ?_)
  exact ((ha.snd.fst.lt hz.snd.fst).both (hb.snd.fst.lt hz.snd.fst)).either
    (((ha.snd.snd.fst.lt hz.snd.snd.fst).both (hb.snd.snd.fst.lt hz.snd.snd.fst)).either
      ((ha.snd.snd.snd.lt hz.snd.snd.snd).both (hb.snd.snd.snd.lt hz.snd.snd.snd)))

private theorem testNeighbors {es : X → Edges} {v a b c d : X → ℕ}
    (he : Reads es) (hv : Reads v) (ha : Reads a) (hb : Reads b) (hc : Reads c) (hd : Reads d) :
    Test (fun x => Link (es x) (v x) (a x) → Link (es x) (v x) (b x) →
      Link (es x) (v x) (c x) → Link (es x) (v x) (d x) →
      a x = b x ∨ a x = c x ∨ a x = d x ∨ b x = c x ∨ b x = d x ∨ c x = d x) := by
  refine testGuard (he.link hv ha) (testGuard (he.link hv hb) ?_)
  refine testGuard (he.link hv hc) (testGuard (he.link hv hd) ?_)
  exact (ha.eq hb).either ((ha.eq hc).either ((ha.eq hd).either
    ((hb.eq hc).either ((hb.eq hd).either (hc.eq hd)))))

private theorem testChart {es : X → Edges} {l : X → List Row} (he : Reads es) (hl : Reads l) :
    Test (fun x => Chart (es x) (l x)) := by
  unfold Chart
  refine Test.both (he.allEntries (Test.both ?_ ?_)) (Test.both ?_ ?_)
  · have r := readsId (X := (X × (ℕ × ℕ)) × Row)
    exact hl.weaken.someEntry (r.snd.fst.eq r.fst.snd.fst)
  · have r := readsId (X := (X × (ℕ × ℕ)) × Row)
    exact hl.weaken.someEntry (r.snd.fst.eq r.fst.snd.snd)
  · refine hl.allEntries (hl.weaken.allEntries (hl.weaken.weaken.allEntries ?_))
    have r := readsId (X := ((X × Row) × Row) × Row)
    exact testRanks he.weaken.weaken.weaken r.fst.fst.snd r.fst.snd r.snd
  · refine hl.allEntries (hl.weaken.allEntries (hl.weaken.weaken.allEntries ?_))
    refine hl.weaken.weaken.weaken.allEntries (hl.weaken.weaken.weaken.weaken.allEntries ?_)
    have r := readsId (X := ((((X × Row) × Row) × Row) × Row) × Row)
    exact testNeighbors he.weaken.weaken.weaken.weaken.weaken
      r.fst.fst.fst.fst.snd.fst r.fst.fst.fst.snd.fst r.fst.fst.snd.fst r.fst.snd.fst r.snd.fst

private abbrev Cert := Edges × List Row

private def Accept (i : Inst) (c : Cert) : Prop :=
  DominatingSet.WellFormed i ∧ 0 < i.2.2 ∧ ¬ i.1 < i.2.2 ∧ Chart i.2.1 c.2 ∧ Covers i c.1

private theorem testAccept : Test (fun p : Inst × Cert => Accept p.1 p.2) := by
  have input := readsId (X := Inst × Cert)
  have i := input.fst
  have k := i.snd.snd
  refine (testSimple i.fst i.snd.fst).both (Test.both ((readsConst 0).lt k) ?_)
  refine (i.fst.lt k).neg.both ((testChart i.snd.fst input.snd.snd).both ?_)
  obtain ⟨project, hp, hproj⟩ := i.pair input.snd.fst
  obtain ⟨check, ht, hcheck⟩ := testCovers
  exact ⟨_, hp.comp ht, fun s p h => hcheck _ _ (hproj s p h)⟩

open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

/-- **DOMINATING SET on planar graphs of maximum degree 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem dominatingSetPlanarMaxDegreeThree_mem_NP :
    dominatingSetPlanarMaxDegreeThreeDec ∈ Cslib.Complexity.NP
    := by
  classical
  obtain ⟨run, hrun, spec⟩ := testAccept
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have edges := polyDecodable_list pair
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat pair))
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i : Inst => WellFormed i ∧ DominatingSetFeasible i)
    (check := fun i c => decide (Accept i c)) (R := fun x w => run (delimit x ++ w))
    ?_ ?_ (polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges polyDecodable_nat))
    (polyDecodable_prod edges rows) ?_ (Polynomial.C 59 * (Polynomial.X + 1) ^ 2) ?_ ?_
  · intro x
    unfold dominatingSetPlanarMaxDegreeThreeDec
    cases bitDecode (α := DominatingSetInstance) x <;> simp
  · intro x w i c hx hw
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    apply spec (delimit x ++ w) (i, c)
    rw [bitDecode_prod_eq, undelimit_delimit]
    simp [hx, hw]
  · intro X W hX hW
    exact (polyPack hX hW).comp hrun
  · intro i c h
    obtain ⟨simple, pos, bound, chart, cover⟩ := of_decide_eq_true h
    obtain ⟨hp, hf⟩ := chart_sound (i := i) chart
    exact ⟨⟨simple, pos, le_of_not_gt bound, hp, few_iff.mp hf⟩, covers_sound cover⟩
  · rintro x i hx ⟨hw, hs⟩
    obtain ⟨l, hl, sl⟩ := chart_complete hx hw
    obtain ⟨c, hc⟩ := covers_complete hs
    refine ⟨(c, l), decide_eq_true ⟨hw.1, hw.2.1, hw.2.2.1.not_gt, hl, hc⟩, ?_⟩
    rw [PolyTime.len_pair]
    have sc := covers_length hx hc
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have positive : 0 < (x.length + 1) ^ 2 := by positivity
    omega

end

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThree
