/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnectedDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Tactic.Linarith

/-!
# DOMINATING CYCLE on planar 2-connected graphs belongs to NP

INSTANCE: a planar 2-connected graph `G = (V, E)` and a positive integer `K`.
QUESTION: does `G` have a cycle `C` with at most `K` vertices whose vertex set dominates `G`,
i.e., every vertex of `G` lies on `C` or is adjacent to a vertex of `C`?

An instance is encoded in binary as a number of vertices `n`, a list of edges and the bound `K`.
Undecodable bitstrings, and bitstrings decoding to malformed instances, are no-instances, so a
certificate has to prove planarity and 2-connectivity besides giving the cycle.

## Main results

* `dominatingCyclePlanarBiconnected_mem_NP`, in the namespace
  `MetaMathlibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnected`: the decision problem
  `dominatingCyclePlanarBiconnectedDec` belongs to `Cslib.Complexity.NP`.

## Proof

A certificate consists of three parts.

* *Planarity.* Every vertex gets a position and a rank, both injective. The top of an edge is its
  end of larger rank, and the edge covers the vertices of smaller rank than its top whose positions
  lie strictly between those of its ends. The condition is that no covered vertex has a neighbour of
  larger rank than the top. It suffices: placing each vertex at its position, at a height that grows
  exponentially with its rank, gives a straight-line drawing without crossings. A connected planar
  graph has such positions and ranks: a straight-line drawing gives signed counts of the edges
  above and below every vertex, and these determine an order in which the vertices are removed one
  at a time from the outside; the ranks are the reverse of this order.
* *2-connectivity.* For every deleted vertex, the remaining vertices get depths, and each of them
  except one fixed root has a remaining neighbour of smaller depth. Distances to the root give such
  depths.
* *The cycle.* Its vertices are listed in order.

The certificate consists of numbers below `n`, and its size is polynomial in `n`. The number `n` is
at most twice the number of edges, because every vertex of a 2-connected graph is an end of an edge;
hence the certificate is polynomially bounded although `n` is written in binary. The conditions are
quantified over the entries and positions of lists only, so they are checked in polynomial time.

Source: membership in NP is derived here for the problem defined in
`CSLibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnectedDefs` (see D. S. Johnson,
"The NP-completeness column: an ongoing guide", J. Algorithms 5 (1984), 147-160,
doi:10.1016/0196-6774(84)90045-2, Section 3 (not read; unverified); A. Proskurowski and
M. M. Sysło, "Minimum dominating cycles in outerplanar graphs", Internat. J. Comput. Inform. Sci.
10 (1981), 127-139, doi:10.1007/BF00977745 (not read; unverified); H. Eto, H. Kawahara, E. Miyano
and N. Nonoue, "Complexity of the minimum single dominating cycle problem for graph classes",
IEICE Trans. Inf. & Syst. E101-D (2018), 574-581, doi:10.1587/transinf.2017FCP0007, Section 1
(not read; unverified), credited in `DominatingCyclePlanarBiconnectedDefs`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnected

open MetaMathlibExt.Complexity.NPComplete.DominatingSet (DominatingSetInstance Graph)

/-! ### Signed ray counts and peeling -/

section Peel

variable {V : Type*} {G : SimpleGraph V}

/-- How much the count of the edge `va` at `b` exceeds that of the edge `vb` at `a`. -/
private def turn (R : V → V → V → ℤ) (v a b : V) : ℤ := R v a b - R v b a

/-- Signed ray counts `ray a b x` of the edges `ab` at the vertices `x`: they change sign with the
orientation of `ab`, disjoint edges satisfy a reciprocity law, and any three neighbours of a vertex
are cyclically ordered around it. -/
private structure RayCount (G : SimpleGraph V) where
  ray : V → V → V → ℤ
  swap : ∀ ⦃a b⦄, G.Adj a b → ∀ x, ray b a x = -ray a b x
  recip : ∀ ⦃a b x y⦄, G.Adj a b → G.Adj x y → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
    ray a b y - ray a b x = ray x y b - ray x y a
  turns : ∀ ⦃v a b d⦄, G.Adj v a → G.Adj v b → G.Adj v d → a ≠ b → a ≠ d → b ≠ d →
    turn ray v a b + turn ray v b d + turn ray v d a = 1 ∨
      turn ray v a b + turn ray v b d + turn ray v d a = -1

/-- The turn at an exposed vertex `v` from `a` over `b` to the outside, where `c` counts the edges
at the outside and `u v` is the potential of `v`. -/
private def fan (R : V → V → V → ℤ) (c u : V → V → ℤ) (v a b : V) : ℤ :=
  turn R v a b + (c v b + u v b) - (c v a + u v a)

/-- A stage of the peeling: the vertices `S` are left, those in `T` are exposed, `u t` counts a
path from the outside to `t`, and `lt` is the order of the exposed vertices along the outside. -/
private structure Stage (C : RayCount G) (c : V → V → ℤ) (S T : Finset V) (u : V → V → ℤ)
    (lt : V → V → Prop) : Prop where
  sub : T ⊆ S
  pot : ∀ t ∈ T, ∀ a ∈ S, ∀ b ∈ S, a ≠ t → b ≠ t → G.Adj a b →
    u t b - u t a = C.ray a b t - c a b
  asymm : ∀ a ∈ T, ∀ b ∈ T, lt a b → ¬ lt b a
  total : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → lt a b ∨ lt b a
  trans : ∀ a ∈ T, ∀ b ∈ T, ∀ d ∈ T, lt a b → lt b d → lt a d
  cyc : ∀ a ∈ T, ∀ b ∈ T, ∀ d ∈ T, lt a b → lt b d →
    (u a b - u b a) + (u b d - u d b) + (u d a - u a d) = 1
  fans : ∀ v ∈ T, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a ≠ b →
    fan C.ray c u v a b = 1 ∨ fan C.ray c u v a b = -1
  reach : ∀ A ⊆ S, A.Nonempty → (∀ a ∈ A, ∀ b ∈ S, G.Adj a b → b ∈ A) → ∃ t ∈ A, t ∈ T

variable {C : RayCount G} {c : V → V → ℤ} {S T : Finset V} {u : V → V → ℤ} {lt : V → V → Prop}

/-- Edges between exposed vertices do not cross. -/
private lemma Stage.chord (h : Stage C c S T u lt) {v t x y : V} (hv : v ∈ T) (ht : t ∈ T)
    (hx : x ∈ T) (hy : y ∈ T) (hvt : G.Adj v t) (hxy : G.Adj x y) (h₁ : lt v x) (h₂ : lt x t)
    (hyv : y ≠ v) (hyt : y ≠ t) : lt v y ∧ lt y t := by
  have hvx : v ≠ x := by rintro rfl; exact h.asymm _ hv _ hv h₁ h₁
  have hxt : x ≠ t := by rintro rfl; exact h.asymm _ hx _ hx h₂ h₂
  have h₀ := h.trans v hv x hx t ht h₁ h₂
  have e₁ := h.pot t ht x (h.sub hx) y (h.sub hy) hxt hyt hxy
  have e₂ := h.pot v hv x (h.sub hx) y (h.sub hy) hvx.symm hyv hxy
  have e₃ := C.recip hvt hxy hvx hyv.symm hxt.symm hyt.symm
  have e₄ := h.pot x hx v (h.sub hv) t (h.sub ht) hvx hxt.symm hvt
  have e₅ := h.pot y hy v (h.sub hv) t (h.sub ht) hyv.symm hyt.symm hvt
  have e₆ := h.cyc v hv x hx t ht h₁ h₂
  refine ⟨(h.total v hv y hy hyv.symm).resolve_right fun n => ?_,
    (h.total y hy t ht hyt).resolve_right fun n => ?_⟩
  · have := h.cyc y hy v hv t ht n h₀
    omega
  · have := h.cyc v hv t ht y hy h₀ n
    omega

/-- Some exposed vertex is joined to no exposed vertex beyond its neighbours in the order. -/
private lemma Stage.exists_top (h : Stage C c S T u lt) (hT : T.Nonempty) :
    ∃ v ∈ T, ∀ t ∈ T, G.Adj v t → ∀ x ∈ T, ¬ (lt v x ∧ lt x t ∨ lt t x ∧ lt x v) := by
  classical
  by_contra hno
  have blocked : ∀ v ∈ T, ∃ t ∈ T, G.Adj v t ∧ ∃ x ∈ T, lt v x ∧ lt x t ∨ lt t x ∧ lt x v := by
    intro v hv
    by_contra hn
    exact hno ⟨v, hv, fun t ht a x hx hb => hn ⟨t, ht, a, x, hx, hb⟩⟩
  have key : ∀ k, ∀ v ∈ T, ∀ t ∈ T, G.Adj v t → ∀ x ∈ T, lt v x → lt x t →
      (T.filter fun y => lt v y ∧ lt y t).card ≤ k → False := by
    intro k
    induction k with
    | zero =>
      intro v _ t _ _ x hx h₁ h₂ hk
      have := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      exact Finset.notMem_empty x (this ▸ Finset.mem_filter.mpr ⟨hx, h₁, h₂⟩)
    | succ k ih =>
      intro v hv t ht hvt x hx h₁ h₂ hk
      obtain ⟨y, hy, hxy, w, hw, hb⟩ := blocked x hx
      have inside : ∀ z ∈ T, lt x z ∧ lt z y ∨ lt y z ∧ lt z x → lt v z ∧ lt z t ∧ z ≠ x := by
        intro z hz hb
        have hzx : z ≠ x := by
          rintro rfl
          rcases hb with hb | hb
          · exact h.asymm _ hx _ hx hb.1 hb.1
          · exact h.asymm _ hx _ hx hb.2 hb.2
        have hvy : y = v ∨ lt v y := or_iff_not_imp_left.mpr fun n => by
          by_cases e : y = t
          · exact e ▸ h.trans v hv x hx t ht h₁ h₂
          · exact (h.chord hv ht hx hy hvt hxy h₁ h₂ n e).1
        have hyt : y = t ∨ lt y t := or_iff_not_imp_left.mpr fun n => by
          by_cases e : y = v
          · exact e ▸ h.trans v hv x hx t ht h₁ h₂
          · exact (h.chord hv ht hx hy hvt hxy h₁ h₂ e n).2
        rcases hb with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
        · refine ⟨h.trans v hv x hx z hz h₁ b₁, ?_, hzx⟩
          rcases hyt with rfl | n
          · exact b₂
          · exact h.trans z hz y hy t ht b₂ n
        · refine ⟨?_, h.trans z hz x hx t ht b₂ h₂, hzx⟩
          rcases hvy with rfl | n
          · exact b₁
          · exact h.trans v hv y hy z hz n b₁
      have small (P : V → Prop) [DecidablePred P]
          (hP : ∀ z ∈ T, P z → lt x z ∧ lt z y ∨ lt y z ∧ lt z x) :
          (T.filter P).card ≤ k := by
        have hlt : (T.filter P).card < (T.filter fun y => lt v y ∧ lt y t).card := by
          refine Finset.card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩
          · obtain ⟨hz, hPz⟩ := Finset.mem_filter.mp hz
            have := inside z hz (hP z hz hPz)
            exact Finset.mem_filter.mpr ⟨hz, this.1, this.2.1⟩
          · obtain ⟨_, hPx⟩ := Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hx, h₁, h₂⟩))
            exact (inside x hx (hP x hx hPx)).2.2 rfl
        omega
      rcases hb with hb | hb
      · exact ih x hx y hy hxy w hw hb.1 hb.2 (small _ fun z _ hz => Or.inl hz)
      · exact ih y hy x hx hxy.symm w hw hb.1 hb.2 (small _ fun z _ hz => Or.inr hz)
  obtain ⟨v, hv⟩ := hT
  obtain ⟨t, ht, hvt, x, hx, hb⟩ := blocked v hv
  rcases hb with hb | hb
  · exact key _ v hv t ht hvt x hx hb.1 hb.2 le_rfl
  · exact key _ t ht v hv hvt.symm x hx hb.1 hb.2 le_rfl

open Classical in
/-- The potentials after peeling `v`: a neighbour that becomes exposed is reached through `v`. -/
private noncomputable def nextPot (C : RayCount G) (T : Finset V) (v : V) (u : V → V → ℤ)
    (t x : V) : ℤ :=
  if t ∈ T then u t x else u v x + C.ray v t x

open Classical in
/-- The order after peeling `v`: the newly exposed neighbours replace `v`, in their order
around `v`. -/
private def nextLt (C : RayCount G) (c : V → V → ℤ) (T : Finset V) (v : V) (u : V → V → ℤ)
    (lt : V → V → Prop) (a b : V) : Prop :=
  if a ∈ T then if b ∈ T then lt a b else lt a v
  else if b ∈ T then lt v b else fan C.ray c u v a b = 1

private lemma fan_swap (R : V → V → V → ℤ) (c u : V → V → ℤ) (v a b : V) :
    fan R c u v b a = -fan R c u v a b := by
  unfold fan turn
  omega

open Classical in
/-- Peeling an exposed vertex gives a stage. -/
private lemma Stage.step (h : Stage C c S T u lt) {v : V} (hv : v ∈ T) :
    Stage C c (S.erase v) (T.erase v ∪ (S.erase v).filter (G.Adj v))
      (nextPot C T v u) (nextLt C c T v u lt) := by
  have mem : ∀ x ∈ T.erase v ∪ (S.erase v).filter (G.Adj v),
      x ≠ v ∧ x ∈ S ∧ (x ∈ T ∨ x ∉ T ∧ G.Adj v x) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter] at hx
    rcases hx with ⟨hx, hT⟩ | ⟨⟨hx, hS⟩, ha⟩
    · exact ⟨hx, h.sub hT, Or.inl hT⟩
    · exact ⟨hx, hS, (Classical.em (x ∈ T)).imp_right fun n => ⟨n, ha⟩⟩
  have hvS := h.sub hv
  -- The differences of the new potentials, by the kinds of the two vertices.
  have oldOld {a b : V} (ha : a ∈ T) (hb : b ∈ T) :
      nextPot C T v u a b - nextPot C T v u b a = u a b - u b a := by
    simp only [nextPot, ha, hb, ite_true]
  have newOld {a b : V} (ha : a ∉ T) (va : G.Adj v a) (aS : a ∈ S) (hb : b ∈ T) (bv : b ≠ v) :
      nextPot C T v u a b - nextPot C T v u b a = (u v b - u b v) + c v a := by
    have hab : a ≠ b := fun e => ha (e ▸ hb)
    have := h.pot b hb v hvS a aS bv.symm hab va
    simp only [nextPot, ha, hb, ite_true, ite_false]
    omega
  have newNew {a b : V} (ha : a ∉ T) (hb : b ∉ T) :
      nextPot C T v u a b - nextPot C T v u b a =
        fan C.ray c u v a b - c v b + c v a := by
    simp only [nextPot, ha, hb, ite_false, fan, turn]
    omega
  have fanTrans {a b d : V} (va : G.Adj v a) (vb : G.Adj v b) (vd : G.Adj v d) (aS : a ∈ S)
      (dS : d ∈ S) (h₁ : fan C.ray c u v a b = 1) (h₂ : fan C.ray c u v b d = 1) :
      fan C.ray c u v a d = 1 := by
    have hab : a ≠ b := by rintro rfl; simp [fan, turn] at h₁
    have hbd : b ≠ d := by rintro rfl; simp [fan, turn] at h₂
    have had : a ≠ d := by
      rintro rfl
      rw [fan_swap] at h₂
      omega
    have h₃ := C.turns va vb vd hab had hbd
    have h₄ := h.fans v hv a aS d dS va vd had
    unfold fan turn at *
    omega
  constructor
  · intro x hx
    obtain ⟨h₁, h₂, -⟩ := mem x hx
    exact Finset.mem_erase.mpr ⟨h₁, h₂⟩
  · intro t ht a ha b hb hat hbt hab
    obtain ⟨htv, htS, hk⟩ := mem t ht
    obtain ⟨hav, haS⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbv, hbS⟩ := Finset.mem_erase.mp hb
    rcases hk with hk | ⟨hk, hvt⟩
    · simpa only [nextPot, hk, ite_true] using h.pot t hk a haS b hbS hat hbt hab
    · have e₁ := h.pot v hv a haS b hbS hav hbv hab
      have e₂ := C.recip hvt hab hav.symm hbv.symm hat.symm hbt.symm
      simp only [nextPot, hk, ite_false]
      omega
  · intro a ha b hb
    obtain ⟨-, -, ka⟩ := mem a ha
    obtain ⟨-, -, kb⟩ := mem b hb
    rcases ka with ka | ⟨ka, va⟩ <;> rcases kb with kb | ⟨kb, vb⟩ <;>
      simp only [nextLt, ka, kb, ite_true, ite_false]
    · exact h.asymm a ka b kb
    · exact h.asymm a ka v hv
    · exact h.asymm v hv b kb
    · rw [fan_swap C.ray c u v a b]
      omega
  · intro a ha b hb hab
    obtain ⟨av, aS, ka⟩ := mem a ha
    obtain ⟨bv, bS, kb⟩ := mem b hb
    rcases ka with ka | ⟨ka, va⟩ <;> rcases kb with kb | ⟨kb, vb⟩ <;>
      simp only [nextLt, ka, kb, ite_true, ite_false]
    · exact h.total a ka b kb hab
    · exact h.total a ka v hv av
    · exact h.total v hv b kb bv.symm
    · have := h.fans v hv a aS b bS va vb hab
      rw [fan_swap C.ray c u v a b]
      omega
  · intro a ha b hb d hd
    obtain ⟨-, aS, ka⟩ := mem a ha
    obtain ⟨-, -, kb⟩ := mem b hb
    obtain ⟨-, dS, kd⟩ := mem d hd
    rcases ka with ka | ⟨ka, va⟩ <;> rcases kb with kb | ⟨kb, vb⟩ <;>
      rcases kd with kd | ⟨kd, vd⟩ <;>
      simp only [nextLt, ka, kb, kd, ite_true, ite_false] <;> intro h₁ h₂
    · exact h.trans a ka b kb d kd h₁ h₂
    · exact h.trans a ka b kb v hv h₁ h₂
    · exact h.trans a ka v hv d kd h₁ h₂
    · exact h₁
    · exact h.trans v hv b kb d kd h₁ h₂
    · exact (h.asymm _ hv _ kb h₁ h₂).elim
    · exact h₂
    · exact fanTrans va vb vd aS dS h₁ h₂
  · intro a ha b hb d hd
    obtain ⟨av, aS, ka⟩ := mem a ha
    obtain ⟨bv, bS, kb⟩ := mem b hb
    obtain ⟨dv, dS, kd⟩ := mem d hd
    rcases ka with ka | ⟨ka, va⟩ <;> rcases kb with kb | ⟨kb, vb⟩ <;>
      rcases kd with kd | ⟨kd, vd⟩ <;>
      simp only [nextLt, ka, kb, kd, ite_true, ite_false] <;> intro h₁ h₂
    · have := h.cyc a ka b kb d kd h₁ h₂
      have := oldOld ka kb
      have := oldOld kb kd
      have := oldOld kd ka
      omega
    · have := h.cyc a ka b kb v hv h₁ h₂
      have := oldOld ka kb
      have := newOld kd vd dS kb bv
      have := newOld kd vd dS ka av
      omega
    · have := h.cyc a ka v hv d kd h₁ h₂
      have := newOld kb vb bS ka av
      have := newOld kb vb bS kd dv
      have := oldOld kd ka
      omega
    · have := newOld kb vb bS ka av
      have := newNew kb kd
      have := newOld kd vd dS ka av
      omega
    · have := h.cyc v hv b kb d kd h₁ h₂
      have := newOld ka va aS kb bv
      have := oldOld kb kd
      have := newOld ka va aS kd dv
      omega
    · exact (h.asymm _ hv _ kb h₁ h₂).elim
    · have := newNew ka kb
      have := newOld kb vb bS kd dv
      have := newOld ka va aS kd dv
      omega
    · have := fanTrans va vb vd aS dS h₁ h₂
      have := fan_swap C.ray c u v a d
      have := newNew ka kb
      have := newNew kb kd
      have := newNew kd ka
      omega
  · intro w hw a ha b hb wa wb hab
    obtain ⟨wv, wS, kw⟩ := mem w hw
    obtain ⟨av, aS⟩ := Finset.mem_erase.mp ha
    obtain ⟨bv, bS⟩ := Finset.mem_erase.mp hb
    rcases kw with kw | ⟨kw, vw⟩
    · simpa only [fan, nextPot, kw, ite_true] using h.fans w kw a aS b bS wa wb hab
    · have e₁ := h.pot v hv w wS a aS wv av wa
      have e₂ := h.pot v hv w wS b bS wv bv wb
      have e₃ := C.swap vw a
      have e₄ := C.swap vw b
      have e₅ := C.turns wa wb vw.symm hab av bv
      simp only [fan, turn, nextPot, kw, ite_false] at e₅ ⊢
      omega
  · intro A hA hne hc
    by_cases hN : ∃ a ∈ A, G.Adj v a
    · obtain ⟨a, ha, va⟩ := hN
      exact ⟨a, ha, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA ha, va⟩)⟩
    · obtain ⟨t, ht, htT⟩ := h.reach A (hA.trans (Finset.erase_subset _ _)) hne
        fun a ha b hb hab => by
          refine hc a ha b (Finset.mem_erase.mpr ⟨?_, hb⟩) hab
          rintro rfl
          exact hN ⟨a, ha, hab.symm⟩
      exact ⟨t, ht, Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hA ht)).1, htT⟩)⟩

/-! ### Layouts -/

/-- The number `y` lies strictly between `x` and `z`. -/
private def Btw {α : Type*} [LT α] (x y z : α) : Prop := x < y ∧ y < z ∨ z < y ∧ y < x

/-- Horizontal positions `p` and ranks `r` of the vertices in `S`. An edge covers the vertices of
smaller rank than its top strictly between its ends; a covered vertex has no neighbour above that
top, no exposed vertex is covered, and the positions of the exposed vertices are in order. -/
private structure Layout (G : SimpleGraph V) (S T : Finset V) (lt : V → V → Prop) (p : V → ℚ)
    (r : V → ℕ) : Prop where
  pinj : ∀ a ∈ S, ∀ b ∈ S, p a = p b → a = b
  rinj : ∀ a ∈ S, ∀ b ∈ S, r a = r b → a = b
  clear : ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj x y → G.Adj a b → r y < r x → r b < r x →
    r x < r a → ¬ Btw (p x) (p b) (p y)
  free : ∀ t ∈ T, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → Btw (p x) (p t) (p y) → r x < r t
  mono : ∀ a ∈ T, ∀ b ∈ T, lt a b → p a < p b

private lemma Btw.symm {α : Type*} [LT α] {x y z : α} (h : Btw x y z) : Btw z y x := Or.symm h

/-- Every stage has a layout: put the peeled vertices back, each above all others. -/
private lemma Stage.exists_layout (C : RayCount G) (c : V → V → ℤ) :
    ∀ (k : ℕ) (S T : Finset V) (u : V → V → ℤ) (lt : V → V → Prop), S.card = k →
      Stage C c S T u lt → ∃ p r, Layout G S T lt p r := by
  classical
  intro k
  induction k with
  | zero =>
    intro S T u lt hk h
    obtain rfl := Finset.card_eq_zero.mp hk
    obtain rfl := Finset.subset_empty.mp h.sub
    exact ⟨fun _ => 0, fun _ => 0, by constructor <;> simp⟩
  | succ k ih =>
    intro S T u lt hk h
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t₀, -, ht₀⟩ := h.reach S subset_rfl hS fun _ _ _ hb _ => hb
    obtain ⟨v, hv, top⟩ := h.exists_top ⟨t₀, ht₀⟩
    have hvS := h.sub hv
    obtain ⟨p, r, L⟩ := ih _ _ _ _ (by rw [Finset.card_erase_of_mem hvS]; omega) (h.step hv)
    have old {x : V} (hx : x ∈ T) (hxv : x ≠ v) :
        x ∈ T.erase v ∪ (S.erase v).filter (G.Adj v) :=
      Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxv, hx⟩)
    have new {x : V} (hx : x ∈ S) (hvx : G.Adj v x) :
        x ∈ T.erase v ∪ (S.erase v).filter (G.Adj v) :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvx.ne', hx⟩, hvx⟩)
    have irr {x : V} (hx : x ∈ T) : ¬ lt x x := fun n => h.asymm x hx x hx n n
    -- A position for `v` on the correct side of every other exposed vertex.
    obtain ⟨q, hlo, hhi⟩ := Order.exists_between_finsets
      (((S.erase v).filter fun s => ∀ b ∈ T, lt v b → p s < p b).image p)
      (((S.erase v).filter fun s => ¬ ∀ b ∈ T, lt v b → p s < p b).image p) (by
        simp only [Finset.mem_image, Finset.mem_filter, forall_exists_index, and_imp]
        rintro _ s - hs rfl _ s' - hs' rfl
        push Not at hs'
        obtain ⟨b, hb, hvb, hle⟩ := hs'
        exact (hs b hb hvb).trans_le hle)
    have hq : ∀ s ∈ S.erase v, p s ≠ q := by
      intro s hs
      by_cases n : ∀ b ∈ T, lt v b → p s < p b
      · exact (hlo _ (Finset.mem_image_of_mem p (Finset.mem_filter.mpr ⟨hs, n⟩))).ne
      · exact (hhi _ (Finset.mem_image_of_mem p (Finset.mem_filter.mpr ⟨hs, n⟩))).ne'
    have left : ∀ a ∈ T, lt a v → p a < q := by
      intro a ha hav
      have hne : a ≠ v := by rintro rfl; exact irr ha hav
      refine hlo _ (Finset.mem_image_of_mem p (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hne, h.sub ha⟩, fun b hb hvb => ?_⟩))
      have hbv : b ≠ v := by rintro rfl; exact irr hb hvb
      refine L.mono a (old ha hne) b (old hb hbv) ?_
      simpa only [nextLt, ha, hb, ite_true] using h.trans a ha v hv b hb hav hvb
    have right : ∀ b ∈ T, lt v b → q < p b := by
      intro b hb hvb
      have hne : b ≠ v := by rintro rfl; exact irr hb hvb
      exact hhi _ (Finset.mem_image_of_mem p (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hne, h.sub hb⟩, fun n => (n b hb hvb).false⟩))
    -- No exposed vertex lies strictly between `v` and a neighbour of `v`.
    have hull : ∀ t ∈ T, t ≠ v → ∀ d ∈ S, G.Adj v d → ¬ Btw q (p t) (p d) := by
      intro t ht htv d hd hvd hb
      have hdv := hvd.ne'
      have hdt : d ≠ t := by rintro rfl; rcases hb with hb | hb <;> exact lt_irrefl _ (by aesop)
      have hm := L.mono
      rcases h.total t ht v hv htv with n | n
      · have hlt := left t ht n
        have hdt' : p d < p t := by
          rcases hb with hb | hb
          · exact absurd hb.1 hlt.not_gt
          · exact hb.1
        refine lt_asymm hdt' (hm t (old ht htv) d (new hd hvd) ?_)
        by_cases hdT : d ∈ T
        · simp only [nextLt, ht, hdT, ite_true]
          exact (h.total t ht d hdT hdt.symm).resolve_right fun m =>
            top d hdT hvd t ht (Or.inr ⟨m, n⟩)
        · simpa only [nextLt, ht, hdT, ite_true, ite_false] using n
      · have hlt := right t ht n
        have hdt' : p t < p d := by
          rcases hb with hb | hb
          · exact hb.2
          · exact absurd hb.2 hlt.not_gt
        refine lt_asymm hdt' (hm d (new hd hvd) t (old ht htv) ?_)
        by_cases hdT : d ∈ T
        · simp only [nextLt, ht, hdT, ite_true]
          exact (h.total t ht d hdT hdt.symm).resolve_left fun m =>
            top d hdT hvd t ht (Or.inl ⟨n, m⟩)
        · simpa only [nextLt, ht, hdT, ite_true, ite_false] using n
    let R := (S.erase v).sup r + 1
    have hR : ∀ s ∈ S, s ≠ v → r s < R := fun s hs hsv =>
      Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_erase.mpr ⟨hsv, hs⟩))
    have pv : Function.update p v q v = q := Function.update_self ..
    have pn {x : V} (hx : x ≠ v) : Function.update p v q x = p x := Function.update_of_ne hx ..
    have rv : Function.update r v R v = R := Function.update_self ..
    have rn {x : V} (hx : x ≠ v) : Function.update r v R x = r x := Function.update_of_ne hx ..
    have er {x : V} (hx : x ∈ S) (hxv : x ≠ v) : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
    refine ⟨Function.update p v q, Function.update r v R, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro a ha b hb hab
      by_cases av : a = v <;> by_cases bv : b = v
      · rw [av, bv]
      · subst av
        rw [pv, pn bv] at hab
        exact (hq b (er hb bv) hab.symm).elim
      · subst bv
        rw [pv, pn av] at hab
        exact (hq a (er ha av) hab).elim
      · rw [pn av, pn bv] at hab
        exact L.pinj a (er ha av) b (er hb bv) hab
    · intro a ha b hb hab
      by_cases av : a = v <;> by_cases bv : b = v
      · rw [av, bv]
      · subst av
        rw [rv, rn bv] at hab
        exact ((hR b hb bv).ne hab.symm).elim
      · subst bv
        rw [rv, rn av] at hab
        exact ((hR a ha av).ne hab).elim
      · rw [rn av, rn bv] at hab
        exact L.rinj a (er ha av) b (er hb bv) hab
    · intro x hx y hy a ha b hb hxy hab h₁ h₂ h₃
      have xv : x ≠ v := by
        rintro rfl
        by_cases av : a = x
        · subst av
          exact lt_irrefl _ h₃
        · rw [rv, rn av] at h₃
          exact lt_asymm h₃ (hR a ha av)
      have low {z : V} (hz : Function.update r v R z < Function.update r v R x) : z ≠ v := by
        rintro rfl
        rw [rv, rn xv] at hz
        exact lt_asymm hz (hR x hx xv)
      have yv := low h₁
      have bv := low h₂
      rw [pn xv, pn yv, pn bv]
      rw [rn xv, rn yv] at h₁
      rw [rn xv, rn bv] at h₂
      by_cases av : a = v
      · subst av
        intro n
        exact lt_asymm h₂ (L.free b (new hb hab) x (er hx xv) y (er hy yv) hxy n)
      · rw [rn xv, rn av] at h₃
        exact L.clear x (er hx xv) y (er hy yv) a (er ha av) b (er hb bv) hxy hab h₁ h₂ h₃
    · intro t ht x hx y hy hxy hb
      by_cases tv : t = v
      · subst tv
        by_cases xv : x = t
        · subst xv
          rcases hb with hb | hb
          · exact (lt_irrefl _ hb.1).elim
          · exact (lt_irrefl _ hb.2).elim
        · rw [rv, rn xv]
          exact hR x hx xv
      · by_cases xv : x = v
        · subst xv
          rw [pv, pn tv, pn hxy.ne'] at hb
          exact (hull t ht tv y hy hxy hb).elim
        · by_cases yv : y = v
          · subst yv
            rw [pv, pn tv, pn xv] at hb
            exact (hull t ht tv x hx hxy.symm hb.symm).elim
          · rw [pn tv, pn xv, pn yv] at hb
            rw [rn tv, rn xv]
            exact L.free t (old ht tv) x (er hx xv) y (er hy yv) hxy hb
    · intro a ha b hb hab
      by_cases av : a = v
      · subst av
        have bv : b ≠ a := by rintro rfl; exact irr hb hab
        rw [pv, pn bv]
        exact right b hb hab
      · by_cases bv : b = v
        · subst bv
          rw [pv, pn av]
          exact left a ha hab
        · rw [pn av, pn bv]
          refine L.mono a (old ha av) b (old hb bv) ?_
          simpa only [nextLt, ha, hb, ite_true] using hab

end Peel

/-! ### Ray counts of a drawing -/

section Geometry

open MetaMathlibExt.FiveColor (Drawing Span shared_of_equal drawing_of_planar)

variable {V : Type*} {G : SimpleGraph V} (D : Drawing G)

/-- The signed count of the edge `ab` on the vertical line through `x`: positive when the edge
passes above `x` from left to right. -/
private noncomputable def drawRay (a b x : V) : ℤ :=
  ((if D.x a < D.x x then 1 else 0) - (if D.x b < D.x x then 1 else 0)) *
    (if D.y x < D.height a b (D.x x) then 1 else -1)

private lemma drawRay_swap {a b : V} (hab : a ≠ b) (x : V) :
    drawRay D b a x = -drawRay D a b x := by
  unfold drawRay
  rw [D.height_symm hab]
  ring

private lemma drawRay_of_lt {a b x : V} (hab : D.x a < D.x b) (hb : b ≠ x) :
    drawRay D a b x = if D.x a < D.x x ∧ D.x x < D.x b then
      (if D.y x < D.height a b (D.x x) then 1 else -1) else 0 := by
  unfold drawRay
  rcases lt_or_gt_of_ne (D.xinj.ne hb) with h | h
  · have h' : D.x b < D.x x := h
    simp [h', hab.trans h', h'.not_gt]
  · have h' : D.x x < D.x b := h
    by_cases ha : D.x a < D.x x <;> simp [h', h'.not_gt, ha]

/-- Two disjoint edges keep their vertical order where their horizontal ranges overlap. -/
private lemma sides {a b u w : V} (hab : G.Adj a b) (huw : G.Adj u w) (au : a ≠ u) (aw : a ≠ w)
    (bu : b ≠ u) (bw : b ≠ w) (h₁ : D.x a < D.x b) (h₂ : D.x u < D.x w) :
    ∃ P : Prop, (D.x a < D.x u ∧ D.x u < D.x b → (D.y u < D.height a b (D.x u) ↔ P)) ∧
      (D.x a < D.x w ∧ D.x w < D.x b → (D.y w < D.height a b (D.x w) ↔ P)) ∧
      (D.x u < D.x a ∧ D.x a < D.x w → (D.y a < D.height u w (D.x a) ↔ ¬ P)) ∧
      (D.x u < D.x b ∧ D.x b < D.x w → (D.y b < D.height u w (D.x b) ↔ ¬ P)) := by
  have ne : ∀ z, D.x a ≤ z → z ≤ D.x b → D.x u ≤ z → z ≤ D.x w →
      D.height u w z ≠ D.height a b z := by
    intro z z₁ z₂ z₃ z₄ he
    obtain ⟨v, hv, hv', -⟩ := D.height_eq_imp_shared hab huw h₁ h₂ (Or.inl au) z₁ z₂ z₃ z₄ he.symm
    rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl <;> contradiction
  have key : ∀ z, D.x a ≤ z → z ≤ D.x b → D.x u ≤ z → z ≤ D.x w →
      (D.height u w z < D.height a b z ↔
        D.height u w (min (D.x b) (D.x w)) < D.height a b (min (D.x b) (D.x w))) :=
    fun z z₁ z₂ z₃ z₄ => D.height_lt_iff (le_min z₂ z₄) fun t t₁ t₂ =>
      ne t (z₁.trans t₁) (t₂.trans (min_le_left _ _)) (z₃.trans t₁) (t₂.trans (min_le_right _ _))
  refine ⟨D.height u w (min (D.x b) (D.x w)) < D.height a b (min (D.x b) (D.x w)),
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := key (D.x u) h.1.le h.2.le le_rfl h₂.le
    rwa [D.height_left] at this
  · have := key (D.x w) h.1.le h.2.le h₂.le le_rfl
    rwa [D.height_right huw.ne] at this
  · have n := ne (D.x a) le_rfl h₁.le h.1.le h.2.le
    rw [D.height_left] at n
    rw [← key (D.x a) le_rfl h₁.le h.1.le h.2.le, D.height_left, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h n.symm⟩
  · have n := ne (D.x b) h₁.le le_rfl h.1.le h.2.le
    rw [D.height_right hab.ne] at n
    rw [← key (D.x b) h₁.le le_rfl h.1.le h.2.le, D.height_right hab.ne, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h n.symm⟩

private lemma drawRay_recip_of_lt {a b u w : V} (hab : G.Adj a b) (huw : G.Adj u w) (au : a ≠ u)
    (aw : a ≠ w) (bu : b ≠ u) (bw : b ≠ w) (h₁ : D.x a < D.x b) (h₂ : D.x u < D.x w) :
    drawRay D a b w - drawRay D a b u = drawRay D u w b - drawRay D u w a := by
  obtain ⟨P, p₁, p₂, p₃, p₄⟩ := sides D hab huw au aw bu bw h₁ h₂
  rw [drawRay_of_lt D h₁ bw, drawRay_of_lt D h₁ bu, drawRay_of_lt D h₂ bw.symm,
    drawRay_of_lt D h₂ aw.symm]
  have e₁ : D.x a < D.x u ∨ D.x u < D.x a := lt_or_gt_of_ne (D.xinj.ne au)
  have e₂ : D.x a < D.x w ∨ D.x w < D.x a := lt_or_gt_of_ne (D.xinj.ne aw)
  have e₃ : D.x b < D.x u ∨ D.x u < D.x b := lt_or_gt_of_ne (D.xinj.ne bu)
  have e₄ : D.x b < D.x w ∨ D.x w < D.x b := lt_or_gt_of_ne (D.xinj.ne bw)
  by_cases hP : P <;> grind

private lemma drawRay_recip {a b u w : V} (hab : G.Adj a b) (huw : G.Adj u w) (au : a ≠ u)
    (aw : a ≠ w) (bu : b ≠ u) (bw : b ≠ w) :
    drawRay D a b w - drawRay D a b u = drawRay D u w b - drawRay D u w a := by
  have e₁ := drawRay_swap D hab.ne
  have e₂ := drawRay_swap D huw.ne
  rcases lt_or_gt_of_ne (D.xinj.ne hab.ne) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (D.xinj.ne huw.ne) with h₂ | h₂
  · exact drawRay_recip_of_lt D hab huw au aw bu bw h₁ h₂
  · have := drawRay_recip_of_lt D hab huw.symm aw au bw bu h₁ h₂
    rw [e₂, e₂] at this
    omega
  · have := drawRay_recip_of_lt D hab.symm huw bu bw au aw h₁ h₂
    rw [e₁, e₁] at this
    omega
  · have := drawRay_recip_of_lt D hab.symm huw.symm bw bu aw au h₁ h₂
    rw [e₁, e₁, e₂, e₂] at this
    omega

/-- Two edges leaving a vertex on the same side have different slopes. -/
private lemma slope_ne {v a b : V} (va : G.Adj v a) (vb : G.Adj v b) (hab : a ≠ b)
    (hs : D.x v < D.x a ∧ D.x v < D.x b ∨ D.x a < D.x v ∧ D.x b < D.x v) :
    D.slope v a ≠ D.slope v b := by
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact D.slope_ne va vb ha hb hab
  · intro he
    obtain ⟨t, ht, htv⟩ := exists_between (max_lt ha hb)
    obtain ⟨hta, htb⟩ := max_lt_iff.mp ht
    obtain ⟨w, hw, hw', hx⟩ := shared_of_equal D (t := t) va vb
      (fun e => by
        have : a ∈ ({v, b} : Set V) := e ▸ (by simp)
        rcases this with rfl | rfl
        · exact va.ne rfl
        · exact hab rfl)
      ⟨(min_le_right _ _).trans hta.le, htv.le.trans (le_max_left _ _)⟩
      ⟨(min_le_right _ _).trans htb.le, htv.le.trans (le_max_left _ _)⟩
      (by simp only [Drawing.height, he])
    rcases hw with rfl | rfl
    · exact htv.ne hx.symm
    · exact hta.ne hx

/-- On one side of `v` the turn compares the slopes. -/
private lemma turn_same {v a b : V} (va : G.Adj v a) (vb : G.Adj v b) (hab : a ≠ b)
    (hs : D.x v < D.x a ∧ D.x v < D.x b ∨ D.x a < D.x v ∧ D.x b < D.x v) :
    turn (drawRay D) v a b = if D.slope v b < D.slope v a then 1 else -1 := by
  have hn := slope_ne D va vb hab hs
  have hx : D.x a < D.x b ∨ D.x b < D.x a := lt_or_gt_of_ne (D.xinj.ne hab)
  have hya := D.height_right va.ne
  have hyb := D.height_right vb.ne
  unfold turn drawRay
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have e₁ : D.y b < D.height v a (D.x b) ↔ D.slope v b < D.slope v a := by
      rw [← hyb]; exact D.height_lt_iff_slope hb
    have e₂ : D.y a < D.height v b (D.x a) ↔ D.slope v a < D.slope v b := by
      rw [← hya]; exact D.height_lt_iff_slope ha
    simp only [e₁, e₂, ha, hb, ite_true]
    rcases lt_or_gt_of_ne hn with hn | hn <;> rcases hx with hx | hx <;>
      simp [hn, hn.not_gt, hx, hx.not_gt]
  · have neg {t : ℝ} (ht : t < D.x v) (s s' : ℝ) :
        D.y v + (t - D.x v) * s < D.y v + (t - D.x v) * s' ↔ s' < s := by
      rw [add_lt_add_iff_left]
      exact mul_lt_mul_left_of_neg (sub_neg.mpr ht)
    have e₁ : D.y b < D.height v a (D.x b) ↔ D.slope v a < D.slope v b := by
      rw [← hyb]; exact neg hb _ _
    have e₂ : D.y a < D.height v b (D.x a) ↔ D.slope v b < D.slope v a := by
      rw [← hya]; exact neg ha _ _
    simp only [e₁, e₂, ha.not_gt, hb.not_gt, ite_false]
    rcases lt_or_gt_of_ne hn with hn | hn <;> rcases hx with hx | hx <;>
      simp [hn, hn.not_gt, hx, hx.not_gt]

/-- On opposite sides of `v` the turn vanishes. -/
private lemma turn_opposite {v a b : V} (hs : D.x v < D.x a ∧ D.x b < D.x v ∨
    D.x a < D.x v ∧ D.x v < D.x b) : turn (drawRay D) v a b = 0 := by
  unfold turn drawRay
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h := hb.trans ha
    simp [ha, hb.not_gt, h, h.not_gt]
  · have h := ha.trans hb
    simp [hb, ha.not_gt, h, h.not_gt]

/-- The ray counts of a drawing. -/
private noncomputable def drawCount : RayCount G where
  ray := drawRay D
  swap _ _ hab := drawRay_swap D hab.ne
  recip _ _ _ _ := drawRay_recip D
  turns := by
    intro v a b d va vb vd ab ad bd
    have ha : D.x v < D.x a ∨ D.x a < D.x v := lt_or_gt_of_ne (D.xinj.ne va.ne)
    have hb : D.x v < D.x b ∨ D.x b < D.x v := lt_or_gt_of_ne (D.xinj.ne vb.ne)
    have hd : D.x v < D.x d ∨ D.x d < D.x v := lt_or_gt_of_ne (D.xinj.ne vd.ne)
    have pm (p : Prop) [Decidable p] : (if p then (1 : ℤ) else -1) = 1 ∨
        (if p then (1 : ℤ) else -1) = -1 := by split_ifs <;> simp
    have all (h₁ : D.x v < D.x a ∧ D.x v < D.x b ∨ D.x a < D.x v ∧ D.x b < D.x v)
        (h₂ : D.x v < D.x b ∧ D.x v < D.x d ∨ D.x b < D.x v ∧ D.x d < D.x v)
        (h₃ : D.x v < D.x d ∧ D.x v < D.x a ∨ D.x d < D.x v ∧ D.x a < D.x v) :
        turn (drawRay D) v a b + turn (drawRay D) v b d + turn (drawRay D) v d a = 1 ∨
          turn (drawRay D) v a b + turn (drawRay D) v b d + turn (drawRay D) v d a = -1 := by
      have hn := slope_ne D va vb ab h₁
      rw [turn_same D va vb ab h₁, turn_same D vb vd bd h₂, turn_same D vd va ad.symm h₃]
      split_ifs with s₁ s₂ s₃ s₃ s₂ s₃ s₃ <;> try decide
      · linarith
      · exact (hn (le_antisymm (by linarith) (by linarith))).elim
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hd with hd | hd
    · exact all (.inl ⟨ha, hb⟩) (.inl ⟨hb, hd⟩) (.inl ⟨hd, ha⟩)
    · rw [turn_same D va vb ab (.inl ⟨ha, hb⟩), turn_opposite D (.inl ⟨hb, hd⟩),
        turn_opposite D (.inr ⟨hd, ha⟩), add_zero, add_zero]
      exact pm _
    · rw [turn_opposite D (.inl ⟨ha, hb⟩), turn_opposite D (.inr ⟨hb, hd⟩),
        turn_same D vd va ad.symm (.inl ⟨hd, ha⟩), add_zero, zero_add]
      exact pm _
    · rw [turn_opposite D (.inl ⟨ha, hb⟩), turn_same D vb vd bd (.inr ⟨hb, hd⟩),
        turn_opposite D (.inr ⟨hd, ha⟩), add_zero, zero_add]
      exact pm _
    · rw [turn_opposite D (.inr ⟨ha, hb⟩), turn_same D vb vd bd (.inl ⟨hb, hd⟩),
        turn_opposite D (.inl ⟨hd, ha⟩), add_zero, zero_add]
      exact pm _
    · rw [turn_opposite D (.inr ⟨ha, hb⟩), turn_opposite D (.inl ⟨hb, hd⟩),
        turn_same D vd va ad.symm (.inr ⟨hd, ha⟩), add_zero, zero_add]
      exact pm _
    · rw [turn_same D va vb ab (.inr ⟨ha, hb⟩), turn_opposite D (.inr ⟨hb, hd⟩),
        turn_opposite D (.inl ⟨hd, ha⟩), add_zero, add_zero]
      exact pm _
    · exact all (.inr ⟨ha, hb⟩) (.inr ⟨hb, hd⟩) (.inr ⟨hd, ha⟩)

/-- A connected drawn graph is a stage whose only exposed vertex is the leftmost one. -/
private lemma first_stage [Fintype V] (hc : G.Connected) {o : V} (ho : ∀ a, D.x o ≤ D.x a) :
    Stage (drawCount D) (fun _ _ => 0) Finset.univ {o} (fun _ _ => 0) fun _ _ => False := by
  have right {a : V} (oa : G.Adj o a) : D.x o < D.x a := lt_of_le_of_ne (ho a) (D.xinj.ne oa.ne)
  refine ⟨Finset.subset_univ _, ?_, by simp, ?_, by simp, by simp, ?_, ?_⟩
  · intro t ht a _ b _ _ _ _
    obtain rfl := Finset.mem_singleton.mp ht
    simp [drawCount, drawRay, (ho a).not_gt, (ho b).not_gt]
  · intro a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  · intro v hv a _ b _ va vb hab
    obtain rfl := Finset.mem_singleton.mp hv
    have := turn_same D va vb hab (.inl ⟨right va, right vb⟩)
    simp only [fan, drawCount, this]
    split_ifs <;> simp
  · rintro A - ⟨a, ha⟩ hA
    refine ⟨o, ?_, Finset.mem_singleton_self o⟩
    obtain ⟨w⟩ := hc.preconnected a o
    induction w with
    | nil => exact ha
    | cons e _ ih => exact ih ho (fun {a} => right) (hA _ ha _ (Finset.mem_univ _) e)

/-- Every map to a linear order has natural ranks below the number of points. -/
private lemma exists_rank {α : Type*} [Fintype V] [LinearOrder α] (f : V → α) :
    ∃ g : V → ℕ, (∀ v, g v < Fintype.card V) ∧ ∀ v w, g v < g w ↔ f v < f w := by
  classical
  let g (v : V) : ℕ := (Finset.univ.filter fun w => f w < f v).card
  have up {v w : V} (h : f v ≤ f w) : g v ≤ g w := Finset.card_le_card fun z hz => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans_le h
  refine ⟨g, fun v => Finset.card_lt_univ_of_notMem (x := v) (by simp), fun v w => ⟨fun h => ?_,
    fun h => Finset.card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩⟩⟩
  · by_contra n
    exact absurd (up (not_lt.mp n)) (not_le.mpr h)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans h
  · exact lt_irrefl _ (Finset.mem_filter.mp
      (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩))).2

/-- A connected planar graph has injective positions and ranks, below its number of vertices, for
which no covered vertex has a neighbour above the top of the covering edge. -/
private theorem exists_ranks [Fintype V] (hc : G.Connected) (hG : G.IsPlanar) :
    ∃ p r : V → ℕ, Function.Injective p ∧ Function.Injective r ∧
      (∀ v, p v < Fintype.card V ∧ r v < Fintype.card V) ∧
      ∀ x y a b, G.Adj x y → G.Adj a b → r y < r x → r b < r x → r x < r a →
        ¬ Btw (p x) (p b) (p y) := by
  classical
  have := hc.nonempty
  obtain ⟨D⟩ := drawing_of_planar hG
  obtain ⟨o, ho⟩ := Finite.exists_min D.x
  obtain ⟨p, r, L⟩ := Stage.exists_layout _ _ _ _ _ _ _ rfl (first_stage D hc ho)
  obtain ⟨p', hp, ep⟩ := exists_rank p
  obtain ⟨r', hr, er⟩ := exists_rank r
  have inj {α : Type} [LinearOrder α] {f : V → α} {g : V → ℕ} (e : ∀ v w, g v < g w ↔ f v < f w)
      (hf : ∀ a b, f a = f b → a = b) : Function.Injective g := fun a b h => hf a b <| le_antisymm
    (not_lt.mp fun n => ((e b a).mpr n).ne h.symm) (not_lt.mp fun n => ((e a b).mpr n).ne h)
  refine ⟨p', r', inj ep fun a b => L.pinj a (Finset.mem_univ a) b (Finset.mem_univ b),
    inj er fun a b => L.rinj a (Finset.mem_univ a) b (Finset.mem_univ b),
    fun v => ⟨hp v, hr v⟩, ?_⟩
  intro x y a b xy ab
  simp only [Btw, ep, er]
  exact L.clear x (Finset.mem_univ x) y (Finset.mem_univ y) a (Finset.mem_univ a)
    b (Finset.mem_univ b) xy ab

/-! ### A drawing from positions and ranks -/

/-- The point of a vertex at position `p v` and height `y v`. -/
private def spot (p : V → ℕ) (y : V → ℝ) (v : V) : ℝ × ℝ := (p v, y v)

private lemma segment_symm {a b P : ℝ × ℝ} (h : P ∈ SimpleGraph.Segment a b) :
    P ∈ SimpleGraph.Segment b a := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := h
  refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩
  · rw [hx]
    ring
  · rw [hy]
    ring

/-- Two segments from a common top whose other ends lie on one line through it. -/
private lemma not_cramped {A B W N β ω : ℝ} (hA : 0 < A) (hB : 0 < B) (hW : 0 < W)
    (h₁ : N * B < A) (h₂ : N * W < A) (hβ : 0 < β) (hω : 0 < ω) (nβ : β ≤ N) (nω : ω ≤ N)
    (h : (A - B) * ω = (A - W) * β) (hs : β + 1 ≤ ω ∨ ω + 1 ≤ β) : False := by
  rcases hs with hs | hs
  · have e₁ : B * ω ≤ B * N := mul_le_mul_of_nonneg_left nω hB.le
    have e₂ : 0 < W * β := mul_pos hW hβ
    have e₃ : A * (β + 1) ≤ A * ω := mul_le_mul_of_nonneg_left hs hA.le
    linarith
  · have e₁ : W * β ≤ W * N := mul_le_mul_of_nonneg_left nβ hW.le
    have e₂ : 0 < B * ω := mul_pos hB hω
    have e₃ : A * (ω + 1) ≤ A * β := mul_le_mul_of_nonneg_left hs hA.le
    linarith

/-- The steeper of two segments leaves the other at their common lower end. -/
private lemma not_steep {A B U N β ω : ℝ} (hN : 1 ≤ N) (hB : 0 < B) (hBU : B < U)
    (h₁ : N * U < A) (hω : 1 ≤ ω) (nβ : β ≤ N) (h : (A - B) * ω = (U - B) * β) : False := by
  have e₀ : U ≤ N * U := le_mul_of_one_le_left (hB.trans hBU).le hN
  have e₁ : (A - B) * 1 ≤ (A - B) * ω := mul_le_mul_of_nonneg_left hω (by linarith)
  have e₂ : (U - B) * β ≤ (U - B) * N := mul_le_mul_of_nonneg_left nβ (by linarith)
  have e₃ : B * 1 ≤ B * N := mul_le_mul_of_nonneg_left hN hB.le
  linarith

/-- A common point of two segments from one point makes their directions proportional. -/
private lemma proportional {t s x y X Y : ℝ} (ht : 0 < t) (hX : 0 < X) (hs : 0 ≤ s)
    (e₁ : t * x = s * y) (e₂ : t * X = s * Y) : X * y = Y * x := by
  have sp : 0 < s := by
    refine lt_of_le_of_ne hs fun e => (mul_pos ht hX).ne' ?_
    rw [e₂, ← e, zero_mul]
  refine mul_left_cancel₀ (mul_pos ht sp).ne' ?_
  calc t * s * (X * y) = t * X * (s * y) := by ring
    _ = s * Y * (t * x) := by rw [e₂, e₁]
    _ = t * s * (Y * x) := by ring

/-- Two segments from a common top to different lower ends share only that top. -/
private lemma common_top {A B W N a b w t s : ℝ} (hB : 0 < B) (hW : 0 < W) (h₁ : N * B < A)
    (h₂ : N * W < A) (hBA : B < A) (hWA : W < A) (a₀ : 0 ≤ a) (aN : a ≤ N) (b₀ : 0 ≤ b)
    (bN : b ≤ N) (w₀ : 0 ≤ w) (wN : w ≤ N) (hab : a + 1 ≤ b ∨ b + 1 ≤ a)
    (hbw : b + 1 ≤ w ∨ w + 1 ≤ b) (ht : 0 < t) (hs : 0 ≤ s) (e₁ : t * (b - a) = s * (w - a))
    (e₂ : t * (A - B) = s * (A - W)) : False := by
  have dB := sub_pos.mpr hBA
  have dW := sub_pos.mpr hWA
  have E := proportional ht dB hs e₁ e₂
  rcases hab with h | h
  · have hw : 0 < w - a :=
      (mul_pos_iff_of_pos_left dB).mp (E ▸ mul_pos dW (show 0 < b - a by linarith))
    exact not_cramped (hB.trans hBA) hB hW h₁ h₂ (by linarith) hw (by linarith) (by linarith) E
      (hbw.imp (fun h => by linarith) fun h => by linarith)
  · have E' : (A - B) * (a - w) = (A - W) * (a - b) := by linarith
    have hw : 0 < a - w :=
      (mul_pos_iff_of_pos_left dB).mp (E' ▸ mul_pos dW (show 0 < a - b by linarith))
    exact not_cramped (hB.trans hBA) hB hW h₁ h₂ (by linarith) hw (by linarith) (by linarith) E'
      (hbw.symm.imp (fun h => by linarith) fun h => by linarith)

/-- Two segments from a common lower end to tops of different rank share only that end. -/
private lemma common_bottom {A B U N a b u t s : ℝ} (hN : 1 ≤ N) (hB : 0 < B) (hBU : B < U)
    (h₁ : N * U < A) (hBA : B < A) (a₀ : 0 ≤ a) (aN : a ≤ N) (b₀ : 0 ≤ b) (bN : b ≤ N)
    (hub : u + 1 ≤ b ∨ b + 1 ≤ u) (ht : 0 < t) (hs : 0 ≤ s) (e₁ : t * (a - b) = s * (u - b))
    (e₂ : t * (A - B) = s * (U - B)) : False := by
  have E := proportional ht (sub_pos.mpr hBA) hs e₁ e₂
  rcases hub with h | h
  · exact not_steep (ω := b - u) (β := b - a) hN hB hBU h₁ (by linarith) (by linarith)
      (by linarith)
  · exact not_steep hN hB hBU h₁ (by linarith) (by linarith) E

/-- Below the height `U` a segment from the much larger height `A` is close to its lower end. -/
private lemma near_end {A B U N Y a b t : ℝ} (hA : 0 < A) (hB : 0 < B) (hN : 0 ≤ N)
    (h : N * U < A) (hY : Y = (1 - t) * A + t * B) (hYU : Y ≤ U) (t₀ : 0 ≤ t) (t₁ : t ≤ 1)
    (d : |a - b| ≤ N) : |(1 - t) * (a - b)| < 1 := by
  have t₂ := sub_nonneg.mpr t₁
  by_contra n
  rw [abs_mul, abs_of_nonneg t₂, not_lt] at n
  have e₁ := n.trans (mul_le_mul_of_nonneg_left d t₂)
  have e₂ : A * 1 ≤ A * ((1 - t) * N) := mul_le_mul_of_nonneg_left e₁ hA.le
  have e₃ : N * Y ≤ N * U := mul_le_mul_of_nonneg_left hYU hN
  have e₄ : 0 ≤ N * (t * B) := mul_nonneg hN (mul_nonneg t₀ hB.le)
  rw [hY] at e₃
  linarith

/-- An integer close to a point between two other integers lies strictly between them. -/
private lemma btw_of_near {x y z : ℕ} {X s : ℝ} (s₀ : 0 ≤ s) (s₁ : s ≤ 1)
    (hX : X = (1 - s) * x + s * z) (near : |X - y| < 1) (h₁ : y ≠ x) (h₂ : y ≠ z) :
    Btw x y z := by
  obtain ⟨n₁, n₂⟩ := abs_lt.mp near
  have s₂ := sub_nonneg.mpr s₁
  rcases le_total x z with h | h
  · have d : (0 : ℝ) ≤ z - x := sub_nonneg.mpr (by exact_mod_cast h)
    have l₁ : (x : ℝ) < y + 1 := by linarith [mul_nonneg s₀ d]
    have l₂ : (y : ℝ) < z + 1 := by linarith [mul_nonneg s₂ d]
    have l₁' : x < y + 1 := by exact_mod_cast l₁
    have l₂' : y < z + 1 := by exact_mod_cast l₂
    exact Or.inl ⟨by omega, by omega⟩
  · have d : (0 : ℝ) ≤ x - z := sub_nonneg.mpr (by exact_mod_cast h)
    have l₁ : (z : ℝ) < y + 1 := by linarith [mul_nonneg s₂ d]
    have l₂ : (y : ℝ) < x + 1 := by linarith [mul_nonneg s₀ d]
    have l₁' : z < y + 1 := by exact_mod_cast l₁
    have l₂' : y < x + 1 := by exact_mod_cast l₂
    exact Or.inr ⟨by omega, by omega⟩

/-- Two edges, each given with its end of larger rank first, meet only in a common end, when the
heights grow by a factor larger than `N` with the rank and all positions are at most `N`. -/
private lemma meet_of_tops {p r : V → ℕ} {y : V → ℝ} {N : ℝ} (hp : Function.Injective p)
    (hr : Function.Injective r) (hN : 1 ≤ N) (hpN : ∀ v, (p v : ℝ) ≤ N) (pos : ∀ v, 0 < y v)
    (gap : ∀ v w, r v < r w → N * y v < y w)
    (hclear : ∀ x y a b, G.Adj x y → G.Adj a b → r y < r x → r b < r x → r x < r a →
      ¬ Btw (p x) (p b) (p y))
    {a b u w : V} (hab : G.Adj a b) (huw : G.Adj u w) (h₁ : r b < r a) (h₂ : r w < r u)
    (h₃ : r u ≤ r a) (hne : ¬ (a = u ∧ b = w)) {P : ℝ × ℝ}
    (hP : P ∈ SimpleGraph.Segment (spot p y a) (spot p y b))
    (hP' : P ∈ SimpleGraph.Segment (spot p y u) (spot p y w)) :
    ∃ g, (g = a ∨ g = b) ∧ (g = u ∨ g = w) ∧ P = spot p y g := by
  have big {v v' : V} (h : r v < r v') : y v < y v' :=
    (le_mul_of_one_le_left (pos v).le hN).trans_lt (gap v v' h)
  have np (v : V) : (0 : ℝ) ≤ p v := Nat.cast_nonneg _
  have apart {v v' : V} (h : v ≠ v') : (p v : ℝ) + 1 ≤ p v' ∨ (p v' : ℝ) + 1 ≤ p v :=
    (lt_or_gt_of_ne (hp.ne h)).imp (fun h => by exact_mod_cast h) fun h => by exact_mod_cast h
  obtain ⟨t, t₀, t₁, hx, hy⟩ := hP
  obtain ⟨s, s₀, s₁, hx', hy'⟩ := hP'
  simp only [spot] at hx hy hx' hy'
  have ba := big h₁
  have wu := big h₂
  rcases h₃.eq_or_lt with he | hlt
  · obtain rfl := hr he
    have hbw : b ≠ w := fun e => hne ⟨rfl, e⟩
    rcases t₀.eq_or_lt with rfl | tp
    · exact ⟨u, .inl rfl, .inl rfl, Prod.ext (by simpa [spot] using hx) (by simpa [spot] using hy)⟩
    · exact (common_top (pos b) (pos w) (gap b u h₁) (gap w u h₂) ba wu (np u) (hpN u) (np b)
        (hpN b) (np w) (hpN w) (apart hab.ne) (apart hbw) tp s₀ (by linarith) (by linarith)).elim
  have low (ht : t = 1) : P = spot p y b := by
    subst ht
    exact Prod.ext (by simpa [spot] using hx) (by simpa [spot] using hy)
  have hYU : P.2 ≤ y u := by linarith [mul_nonneg s₀ (sub_nonneg.mpr wu.le)]
  have hYB : y b ≤ P.2 := by linarith [mul_nonneg (sub_nonneg.mpr t₁) (sub_nonneg.mpr ba.le)]
  by_cases hbu : b = u
  · refine ⟨b, .inr rfl, .inl hbu, low (by_contra fun n => ?_)⟩
    rw [← hbu] at hYU
    linarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne t₁ n)) (sub_pos.mpr ba)]
  by_cases hbw : b = w
  · subst hbw
    refine ⟨b, .inr rfl, .inr rfl, low (by_contra fun n => ?_)⟩
    exact common_bottom hN (pos b) wu (gap u a hlt) ba (np a) (hpN a) (np b) (hpN b)
      (apart huw.ne) (sub_pos.mpr (lt_of_le_of_ne t₁ n)) (sub_nonneg.mpr s₁)
      (by linarith) (by linarith)
  exfalso
  have near : |P.1 - p b| < 1 := by
    have e : P.1 - p b = (1 - t) * (p a - p b) := by linarith
    rw [e]
    exact near_end (pos a) (pos b) (by linarith) (gap u a hlt) (by linarith) hYU t₀ t₁
      (abs_le.mpr ⟨by linarith [np a, hpN b], by linarith [np b, hpN a]⟩)
  have btw := btw_of_near s₀ s₁ (X := P.1) (by linarith) near (hp.ne hbu) (hp.ne hbw)
  rcases lt_or_gt_of_ne (hr.ne hbu) with h | h
  · exact hclear u w a b huw hab h₂ h hlt btw
  · linarith [big h]

/-- Injective positions and ranks for which no covered vertex has a neighbour above the top of the
covering edge give a straight-line drawing. -/
private theorem planar_of_ranks [Finite V] {p r : V → ℕ} (hp : Function.Injective p)
    (hr : Function.Injective r)
    (hclear : ∀ x y a b, G.Adj x y → G.Adj a b → r y < r x → r b < r x → r x < r a →
      ¬ Btw (p x) (p b) (p y)) : G.IsPlanar := by
  obtain ⟨M, hM⟩ := (Set.finite_range p).bddAbove
  have M₀ : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hN : (1 : ℝ) ≤ M + 1 := by linarith
  have hpN (v : V) : (p v : ℝ) ≤ M + 1 := by
    have : p v ≤ M := hM ⟨v, rfl⟩
    exact_mod_cast this.trans (Nat.le_succ M)
  let y (v : V) : ℝ := ((M : ℝ) + 2) ^ r v
  have pos (v : V) : 0 < y v := by positivity
  have gap (v w : V) (h : r v < r w) : (M + 1) * y v < y w := by
    have h₁ : ((M : ℝ) + 2) ^ (r v + 1) ≤ y w := pow_le_pow_right₀ (by linarith) h
    have h₂ := pos v
    rw [pow_succ] at h₁
    change (M + 1) * ((M : ℝ) + 2) ^ r v < y w
    change 0 < ((M : ℝ) + 2) ^ r v at h₂
    linarith
  have inj : Function.Injective (spot p y) := fun v w h =>
    hp (Nat.cast_injective (R := ℝ) (congrArg Prod.fst h))
  have core {a b u w : V} {P : ℝ × ℝ} (hab : G.Adj a b) (huw : G.Adj u w) (h₁ : r b < r a)
      (h₂ : r w < r u) (hne : ({a, b} : Set V) ≠ {u, w})
      (hP : P ∈ SimpleGraph.Segment (spot p y a) (spot p y b))
      (hP' : P ∈ SimpleGraph.Segment (spot p y u) (spot p y w)) :
      ∃ g, (g = a ∨ g = b) ∧ (g = u ∨ g = w) ∧ P = spot p y g := by
    rcases le_total (r u) (r a) with h₃ | h₃
    · exact meet_of_tops hp hr hN hpN pos gap hclear hab huw h₁ h₂ h₃
        (fun e => hne (by rw [e.1, e.2])) hP hP'
    · obtain ⟨g, h, h', e⟩ := meet_of_tops hp hr hN hpN pos gap hclear huw hab h₂ h₁ h₃
        (fun e => hne (by rw [e.1, e.2])) hP' hP
      exact ⟨g, h', h, e⟩
  refine Or.inr ⟨spot p y, inj, fun v w h => inj.ne h.ne, ?_⟩
  rintro v w x z vw xz hne P ⟨hP, hP'⟩
  obtain ⟨g, hg, hg', rfl⟩ : ∃ g, (g = v ∨ g = w) ∧ (g = x ∨ g = z) ∧ P = spot p y g := by
    rcases lt_or_gt_of_ne (hr.ne vw.ne) with h₁ | h₁ <;>
      rcases lt_or_gt_of_ne (hr.ne xz.ne) with h₂ | h₂
    · obtain ⟨g, h, h', e⟩ := core vw.symm xz.symm h₁ h₂
        (by rwa [Set.pair_comm w v, Set.pair_comm z x]) (segment_symm hP) (segment_symm hP')
      exact ⟨g, h.symm, h'.symm, e⟩
    · obtain ⟨g, h, h', e⟩ := core vw.symm xz h₁ h₂ (by rwa [Set.pair_comm w v])
        (segment_symm hP) hP'
      exact ⟨g, h.symm, h', e⟩
    · obtain ⟨g, h, h', e⟩ := core vw xz.symm h₁ h₂ (by rwa [Set.pair_comm z x])
        hP (segment_symm hP')
      exact ⟨g, h, h'.symm, e⟩
    · exact core vw xz h₁ h₂ hne hP hP'
  exact ⟨hg.imp (congrArg _) (congrArg _), hg'.imp (congrArg _) (congrArg _)⟩

end Geometry

/-! ### Connectivity after deleting a vertex -/

section Graphs

variable {V : Type*} {G : SimpleGraph V}

/-- Depths that decrease to one fixed root of `G - w`, for every `w`, make `G` 2-connected. -/
private lemma biconnected_of_depth [Fintype V] (hV : 2 < Fintype.card V) (root : V → V)
    (hroot : ∀ w, root w ≠ w) (d : V → V → ℕ)
    (h : ∀ w a, a ≠ w → a = root w ∨ ∃ b, G.Adj a b ∧ b ≠ w ∧ d w b < d w a) :
    G.IsVertexConnected 2 := by
  classical
  have mem {w a : V} (ha : a ≠ w) : a ∈ (↑({w} : Finset V) : Set V)ᶜ := by simpa using ha
  have reach (w : V) : ∀ k a (ha : a ≠ w), d w a ≤ k →
      (G.induce (↑({w} : Finset V) : Set V)ᶜ).Reachable ⟨a, mem ha⟩ ⟨root w, mem (hroot w)⟩ := by
    intro k
    induction k with
    | zero =>
      intro a ha hk
      rcases h w a ha with rfl | ⟨b, -, -, hb⟩
      · rfl
      · omega
    | succ k ih =>
      intro a ha hk
      rcases h w a ha with rfl | ⟨b, hab, hbw, hb⟩
      · rfl
      · have e : (G.induce (↑({w} : Finset V) : Set V)ᶜ).Adj ⟨a, mem ha⟩ ⟨b, mem hbw⟩ := hab
        exact e.reachable.trans (ih b hbw (by omega))
  have conn (w : V) : (G.induce (↑({w} : Finset V) : Set V)ᶜ).Connected := by
    have instLocalAuto1 : Nonempty ↑(↑({w} : Finset V) : Set V)ᶜ := ⟨⟨root w, mem (hroot w)⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : a.1 ≠ w := by simpa using a.2
    have hb : b.1 ≠ w := by simpa using b.2
    exact (reach w _ a.1 ha le_rfl).trans (reach w _ b.1 hb le_rfl).symm
  refine SimpleGraph.isVertexConnected_two_iff.mpr ⟨hV, ?_, conn⟩
  have instLocalAuto2 : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun a b => ?_⟩
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b})
    (t := Finset.univ) (Finset.card_le_two.trans_lt hV)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact ((conn w).preconnected ⟨a, mem (Ne.symm hw.1)⟩ ⟨b, mem (Ne.symm hw.2)⟩).map
    (SimpleGraph.Embedding.induce _).toHom

/-- A 2-connected graph has such depths for every choice of roots. -/
private lemma depth_of_biconnected [Fintype V] (hG : G.IsVertexConnected 2) (root : V → V)
    (hroot : ∀ w, root w ≠ w) : ∃ d : V → V → ℕ, (∀ w a, d w a < Fintype.card V) ∧
      ∀ w a, a ≠ w → a = root w ∨ ∃ b, G.Adj a b ∧ b ≠ w ∧ d w b < d w a := by
  classical
  have mem {w a : V} (ha : a ≠ w) : a ∈ (↑({w} : Finset V) : Set V)ᶜ := by simpa using ha
  let dist (w a : V) : ℕ := if ha : a ≠ w then
    (G.induce (↑({w} : Finset V) : Set V)ᶜ).dist ⟨root w, mem (hroot w)⟩ ⟨a, mem ha⟩ else 0
  choose d hd hlt using fun w => exists_rank (dist w)
  refine ⟨d, hd, fun w a ha => or_iff_not_imp_left.mpr fun hr => ?_⟩
  obtain ⟨⟨b, hb⟩, hab, hdist⟩ := SimpleGraph.exists_parent
    (hG.connected_compl_singleton (by omega) w) (s := ⟨root w, mem (hroot w)⟩) (v := ⟨a, mem ha⟩)
    (fun e => hr (congrArg Subtype.val e))
  have hbw : b ≠ w := by simpa using hb
  refine ⟨b, hab, hbw, (hlt w b a).mpr ?_⟩
  simp only [dist, dite_eq_left ha, dite_eq_left hbw]
  omega

/-! ### Cycles -/

/-- An injective cyclic sequence of adjacent vertices is a cycle. -/
private lemma exists_cycle {m : ℕ} (hm : 2 < m) (z : ℕ → V)
    (inj : ∀ i < m, ∀ j < m, z i = z j → i = j)
    (adj : ∀ i < m, ∀ j < m, i + 1 = j ∨ j + 1 = m ∧ i = 0 → G.Adj (z i) (z j)) :
    ∃ c : G.Cycle, c.length = m ∧ ∀ i < m, z i ∈ c.walk.support := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  let f : SimpleGraph.cycleGraph (k + 3) →g G := ⟨fun i => z i.val, fun {a b} h => by
    have hs := Fin.coe_int_sub_eq_ite a b
    have hs' := Fin.coe_int_sub_eq_ite b a
    have ha := a.isLt
    have hb := b.isLt
    rcases SimpleGraph.cycleGraph_adj'.mp h with h | h
    · rcases lt_or_ge a.val b.val with n | n
      · exact adj _ ha _ hb (by split_ifs at hs hs' <;> omega)
      · exact (adj _ hb _ ha (by split_ifs at hs hs' <;> omega)).symm
    · rcases lt_or_ge a.val b.val with n | n
      · exact adj _ ha _ hb (by split_ifs at hs hs' <;> omega)
      · exact (adj _ hb _ ha (by split_ifs at hs hs' <;> omega)).symm⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (inj _ a.isLt _ b.isLt h)
  refine ⟨⟨_, _, SimpleGraph.cycleGraph.isCycle_cycle.map hf⟩, ?_, fun i hi => ?_⟩
  · simp [SimpleGraph.Cycle.length]
  · have key : (⟨i, hi⟩ : Fin (k + 3)) ∈ (SimpleGraph.cycleGraph.cycle k).support := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact SimpleGraph.Walk.start_mem_support _
      · have e := SimpleGraph.cycleGraph.getVert_cycle (n := k) (m := k + 3 - i) (by omega)
        have e' : (⟨i, hi⟩ : Fin (k + 3)) =
            (SimpleGraph.cycleGraph.cycle k).getVert (k + 3 - i) := by
          rw [e]
          exact Fin.ext (by
            change i = (k + 3 - (k + 3 - i)) % (k + 3)
            rw [show k + 3 - (k + 3 - i) = i by omega, Nat.mod_eq_of_lt hi])
        exact e' ▸ SimpleGraph.Walk.getVert_mem_support _ _
    simp only [SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨_, key, rfl⟩

/-- The vertices of a cycle form an injective cyclic sequence of adjacent vertices. -/
private lemma sequence_of_cycle [Fintype V] (c : G.Cycle) :
    2 < c.length ∧ c.length ≤ Fintype.card V ∧
      (∀ i < c.length, ∀ j < c.length, c.walk.getVert i = c.walk.getVert j → i = j) ∧
      (∀ i < c.length, ∀ j < c.length, i + 1 = j ∨ j + 1 = c.length ∧ i = 0 →
        G.Adj (c.walk.getVert i) (c.walk.getVert j)) ∧
      ∀ v ∈ c.walk.support, ∃ i < c.length, c.walk.getVert i = v := by
  have h₃ : 3 ≤ c.length := c.isCycle.three_le_length
  have inj : ∀ i < c.length, ∀ j < c.length, c.walk.getVert i = c.walk.getVert j → i = j :=
    fun i hi j hj h => c.isCycle.getVert_injOn'
      (show i ≤ c.walk.length - 1 from Nat.le_sub_one_of_lt hi)
      (show j ≤ c.walk.length - 1 from Nat.le_sub_one_of_lt hj) h
  refine ⟨h₃, ?_, inj, ?_, ?_⟩
  · simpa using Fintype.card_le_of_injective (fun i : Fin c.length => c.walk.getVert i)
      fun i j h => Fin.ext (inj i i.isLt j j.isLt h)
  · rintro i hi j hj (rfl | ⟨h, rfl⟩)
    · exact c.walk.adj_getVert_succ hi
    · have := c.walk.adj_getVert_succ (show j < c.walk.length from hj)
      rw [show j + 1 = c.walk.length from h, c.walk.getVert_length] at this
      rw [c.walk.getVert_zero]
      exact this.symm
  · intro v hv
    obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨0, show 0 < c.length by omega, by simp⟩
    · exact ⟨i, hi, rfl⟩

end Graphs

/-! ### Predicates checkable in polynomial time -/

section Checks

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- Some raw polynomial-time test decides the predicate `φ`. -/
private def Checks (φ : γ → Prop) : Prop := ∃ t : γ → Bool, PolyRaw t ∧ ∀ g, t g = true ↔ φ g

private lemma Checks.lt {f g : γ → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Checks fun x => f x < g x :=
  ⟨_, (hf.pair hg).comp PolyRaw.natLt, fun _ => decide_eq_true_iff⟩

private lemma Checks.eq {f g : γ → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Checks fun x => f x = g x :=
  ⟨_, (hf.pair hg).comp PolyRaw.natEq, fun _ => decide_eq_true_iff⟩

private lemma Checks.not {φ : γ → Prop} (h : Checks φ) : Checks fun x => ¬ φ x := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨_, ht.boolOp (fun a _ => !a) ht, fun x => by simp [← e x]⟩

private lemma Checks.and {φ ψ : γ → Prop} (h : Checks φ) (h' : Checks ψ) :
    Checks fun x => φ x ∧ ψ x := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨s, hs, e'⟩ := h'
  exact ⟨_, ht.boolOp Bool.and hs, fun x => by simp [← e x, ← e' x]⟩

private lemma Checks.or {φ ψ : γ → Prop} (h : Checks φ) (h' : Checks ψ) :
    Checks fun x => φ x ∨ ψ x := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨s, hs, e'⟩ := h'
  exact ⟨_, ht.boolOp Bool.or hs, fun x => by simp [← e x, ← e' x]⟩

private lemma Checks.imp {φ ψ : γ → Prop} (h : Checks φ) (h' : Checks ψ) :
    Checks fun x => φ x → ψ x := by
  obtain ⟨t, ht, e⟩ := h.not.or h'
  exact ⟨t, ht, fun x => (e x).trans imp_iff_not_or.symm⟩

/-- A bounded universal quantifier over the entries of a list. -/
private lemma Checks.all {l : γ → List α} {φ : γ → α → Prop} (hl : PolyRaw l)
    (h : Checks fun q : γ × α => φ q.1 q.2) : Checks fun x => ∀ a ∈ l x, φ x a := by
  obtain ⟨t, ⟨T, hT, eT⟩, e⟩ := h
  obtain ⟨L, hL, eL⟩ := hl
  refine ⟨fun x => (l x).all fun a => t (x, a), ⟨fun s =>
    [allF (fun c b => (T (delimit c ++ b)).headD false) s (L s)], polyBit (polyAllF (polyHead
      ((polyPack polyFirstFrame polyAfterFrame).comp hT)) polyId hL), fun x => ?_⟩,
    fun x => ?_⟩
  · have hP (a : α) : (T (delimit (bitEncode x) ++ bitEncode a)).headD false = t (x, a) := by
      rw [← PolyRaw.encode_pair, eT, PolyRaw.encode_bool]
      rfl
    simp only [eL, PolyRaw.encode_list, allF, undelimitBlocks_flatten_delimit, List.all_map,
      Function.comp_def, hP, PolyRaw.encode_bool]
  · simp only [List.all_eq_true, e]

/-- A bounded existential quantifier over the entries of a list. -/
private lemma Checks.ex {l : γ → List α} {φ : γ → α → Prop} (hl : PolyRaw l)
    (h : Checks fun q : γ × α => φ q.1 q.2) : Checks fun x => ∃ a ∈ l x, φ x a := by
  obtain ⟨t, ht, e⟩ := (Checks.all (φ := fun x a => ¬ φ x a) hl h.not).not
  exact ⟨t, ht, fun x => (e x).trans (by push Not; rfl)⟩

/-- Reading a list at a binary index, with a default whose encoding is empty. -/
private lemma polyRaw_getD {l : γ → List α} {i : γ → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) (d : α)
    (hd : bitEncode d = []) : PolyRaw fun x => (l x).getD (i x) d := by
  obtain ⟨L, hL, eL⟩ := hl
  obtain ⟨I, hI, eI⟩ := hi
  refine ⟨fun s => frameAt (I s) (L s), polyFrameAt hI hL, fun x => ?_⟩
  simp only [eL, eI, PolyRaw.encode_list, frameAt, undelimitBlocks_flatten_delimit,
    PolyRaw.encode_nat, decode_encodeNat]
  rw [← hd, List.getD_map]

/-- A problem with polynomially bounded certificates that satisfy a checkable predicate is in NP. -/
private lemma mem_NP_of_checks {φ : α → β → Prop} (hφ : Checks fun q : α × β => φ q.1 q.2)
    (cα : PolyCanonical α) (dα : PolyDecodable α) (cβ : PolyCanonical β) (dβ : PolyDecodable β)
    {L : DecisionProblem} (hL : ∀ x, L x = true ↔ ∃ a, bitDecode x = some a ∧ ∃ b, φ a b)
    (p : Polynomial ℕ) (hp : ∀ a, (∃ b, φ a b) →
      ∃ b, φ a b ∧ (bitEncode b).length ≤ p.eval (bitEncode a).length) :
    L ∈ Cslib.Complexity.NP := by
  obtain ⟨t, ht, e⟩ := hφ
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hv := (polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp
    (ht.decodeElim (polyCanonical_prod cα cβ) (polyDecodable_prod dα dβ) false)
  obtain ⟨C, hC, eC⟩ := id cα
  obtain ⟨c, hc⟩ := IsPolyTime.length_bound hC
  refine ⟨p.comp c, fun q => (bitDecode (α := α × β) (delimit q.1 ++ q.2)).elim false t,
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hv ?_, fun x => ?_⟩
  · rintro ⟨x, w⟩
    simp only [Function.comp_apply, PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode]
  · have dec (w : List Bool) (a : α) (b : β) : bitDecode (delimit x ++ w) = some (a, b) ↔
        bitDecode x = some a ∧ bitDecode w = some b := by
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
      simp only [Option.bind_some]
      cases bitDecode (α := α) x <;> cases bitDecode (α := β) w <;> simp
    refine (hL x).trans ⟨?_, ?_⟩
    · rintro ⟨a, ha, hb⟩
      obtain ⟨b, hb, hl⟩ := hp a hb
      have hx : (bitEncode a).length ≤ c.eval x.length := eC x a ha ▸ hc x
      refine ⟨bitEncode b, hl.trans ?_, ?_⟩
      · rw [Polynomial.eval_comp]
        exact MetaMathlibExt.TM2Composition.eval_mono p hx
      have := (dec _ a b).mpr ⟨ha, bitDecode_bitEncode b⟩
      simp only [this, Option.elim_some]
      exact (e _).mpr hb
    · rintro ⟨w, -, hw⟩
      cases hd : bitDecode (α := α × β) (delimit x ++ w) with
      | none => simp [hd] at hw
      | some q =>
        simp only [hd, Option.elim_some] at hw
        exact ⟨q.1, ((dec w q.1 q.2).mp hd).1, q.2, (e q).mp hw⟩

private lemma Checks.nodup {l : γ → List (ℕ × ℕ)} (hl : PolyRaw l) :
    Checks fun x => (l x).Nodup := by
  have h : PolyRaw fun l : List (ℕ × ℕ) => BanksWinner.nodupRaw false (bitEncode l) :=
    ⟨fun s => [BanksWinner.nodupRaw false s],
      polyBit (BanksWinner.polyNodupRaw false polyId), fun _ => rfl⟩
  exact ⟨_, hl.comp h, fun x => by
    rw [BanksWinner.nodupRaw_pair (bitDecode_bitEncode (l x)), decide_eq_true_iff]⟩

private lemma Checks.comp {φ : β → Prop} {f : γ → β} (h : Checks φ) (hf : PolyRaw f) :
    Checks fun x => φ (f x) := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨_, hf.comp ht, fun x => e (f x)⟩

private lemma polyRaw_fst {f : γ → α × β} (h : PolyRaw f) : PolyRaw fun x => (f x).1 :=
  h.comp PolyRaw.fst

private lemma polyRaw_snd {f : γ → α × β} (h : PolyRaw f) : PolyRaw fun x => (f x).2 :=
  h.comp PolyRaw.snd

private lemma polyRaw_length {l : γ → List α} (h : PolyRaw l) : PolyRaw fun x => (l x).length :=
  h.comp PolyRaw.length

private lemma polyRaw_positions {l : γ → List α} (h : PolyRaw l) :
    PolyRaw fun x => List.range (l x).length :=
  h.comp PolyRaw.rangeLength

private lemma polyRaw_succ {f : γ → ℕ} (h : PolyRaw f) : PolyRaw fun x => f x + 1 :=
  h.comp PolyRaw.succ

private lemma polyRaw_entry {l : γ → List ℕ} {i : γ → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) :
    PolyRaw fun x => (l x).getD (i x) 0 :=
  polyRaw_getD hl hi 0 rfl

private lemma polyRaw_row {l : γ → List (List ℕ)} {i : γ → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) :
    PolyRaw fun x => (l x).getD (i x) [] :=
  polyRaw_getD hl hi [] rfl

end Checks

/-! ### Certificates -/

section Certificates

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- A certificate `(p, r, z, d)` lists the positions `p` and the ranks `r` of the vertices, the
vertices `z` of a cycle in order and, for every deleted vertex, the depths of the others. -/
private abbrev Certificate := List ℕ × List ℕ × List ℕ × List (List ℕ)

/-- Some entry of the edge list `E` joins `u` and `v`. -/
private def Joins (E : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  ∃ e ∈ E, e.1 = u ∧ e.2 = v ∨ e.1 = v ∧ e.2 = u

/-- The edges in `E` are distinct pairs of distinct vertices below `n`, in one direction only. -/
private def Simple (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ ¬ e.1 = e.2 ∧ ¬ ∃ f ∈ E, f.1 = e.2 ∧ f.2 = e.1

/-- The entries of `p` and `r` at the vertices `N` are distinct positions and distinct ranks, and no
covered vertex has a neighbour above the top of the covering edge. -/
private def Draws (N : List ℕ) (E : List (ℕ × ℕ)) (p r : List ℕ) : Prop :=
  (∀ v ∈ N, ∀ w ∈ N, p.getD v 0 = p.getD w 0 ∨ r.getD v 0 = r.getD w 0 → v = w) ∧
    ∀ x ∈ N, ∀ y ∈ N, ∀ a ∈ N, ∀ b ∈ N, Joins E x y → Joins E a b →
      r.getD y 0 < r.getD x 0 → r.getD b 0 < r.getD x 0 → r.getD x 0 < r.getD a 0 →
        ¬ (p.getD x 0 < p.getD b 0 ∧ p.getD b 0 < p.getD y 0 ∨
          p.getD y 0 < p.getD b 0 ∧ p.getD b 0 < p.getD x 0)

/-- For every deleted vertex `w`, the depths `d` decrease along some edge from every other vertex
to the root, which is `1` for `w = 0` and `0` otherwise. -/
private def Survives (N : List ℕ) (E : List (ℕ × ℕ)) (d : List (List ℕ)) : Prop :=
  ∀ w ∈ N, ∀ a ∈ N, ¬ a = w → (w = 0 ∧ a = 1 ∨ ¬ w = 0 ∧ a = 0) ∨
    ∃ b ∈ N, Joins E a b ∧ ¬ b = w ∧ (d.getD w []).getD b 0 < (d.getD w []).getD a 0

/-- The list `z` runs through a dominating cycle with at most `K` vertices. -/
private def Circles (N : List ℕ) (E : List (ℕ × ℕ)) (n K : ℕ) (z : List ℕ) : Prop :=
  2 < z.length ∧ ¬ K < z.length ∧ (∀ v ∈ z, v < n) ∧
    (∀ i ∈ List.range z.length, ∀ j ∈ List.range z.length,
      (z.getD i 0 = z.getD j 0 → i = j) ∧
        (i + 1 = j ∨ j + 1 = z.length ∧ i = 0 → Joins E (z.getD i 0) (z.getD j 0))) ∧
    ∀ v ∈ N, ∃ u ∈ z, u = v ∨ Joins E u v

/-- The certificate `c` proves that `i` is a yes-instance. -/
private def Accepts (i : DominatingSetInstance) (c : Certificate) : Prop :=
  Simple i.1 i.2.1 ∧ 0 < i.2.2 ∧ 2 < i.1 ∧ c.1.length = i.1 ∧
    Draws (List.range c.1.length) i.2.1 c.1 c.2.1 ∧
    Survives (List.range c.1.length) i.2.1 c.2.2.2 ∧
    Circles (List.range c.1.length) i.2.1 i.1 i.2.2 c.2.2.1

/-- Splits a condition into raw polynomial-time maps, and those into projections. -/
local macro "split_checks" : tactic => `(tactic| repeat' with_reducible first
  | exact PolyRaw.id
  | exact PolyRaw.const _
  | refine polyRaw_fst ?_
  | refine polyRaw_snd ?_
  | refine polyRaw_entry ?_ ?_
  | refine polyRaw_row ?_ ?_
  | refine polyRaw_positions ?_
  | refine polyRaw_length ?_
  | refine polyRaw_succ ?_
  | refine PolyRaw.pair ?_ ?_
  | refine Checks.all ?_ ?_
  | refine Checks.ex ?_ ?_
  | refine Checks.and ?_ ?_
  | refine Checks.or ?_ ?_
  | refine Checks.not ?_
  | refine Checks.imp ?_ ?_
  | refine Checks.eq ?_ ?_
  | refine Checks.lt ?_ ?_
  | refine Checks.nodup ?_)

private lemma checks_joins {γ : Type} [BitstringEncoding γ] {E : γ → List (ℕ × ℕ)} {u v : γ → ℕ}
    (hE : PolyRaw E) (hu : PolyRaw u) (hv : PolyRaw v) :
    Checks fun x => Joins (E x) (u x) (v x) := by
  have h : Checks fun q : List (ℕ × ℕ) × ℕ × ℕ => Joins q.1 q.2.1 q.2.2 := by
    unfold Joins
    split_checks
  exact h.comp (hE.pair (hu.pair hv))

private lemma checks_simple : Checks fun q : ℕ × List (ℕ × ℕ) => Simple q.1 q.2 := by
  unfold Simple
  split_checks

private lemma checks_draws : Checks fun q : List ℕ × List (ℕ × ℕ) × List ℕ × List ℕ =>
    Draws q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold Draws
  repeat' first
    | with_reducible refine checks_joins ?_ ?_ ?_
    | split_checks

private lemma checks_survives : Checks fun q : List ℕ × List (ℕ × ℕ) × List (List ℕ) =>
    Survives q.1 q.2.1 q.2.2 := by
  unfold Survives
  repeat' first
    | with_reducible refine checks_joins ?_ ?_ ?_
    | split_checks

private lemma checks_circles : Checks fun q : List ℕ × List (ℕ × ℕ) × (ℕ × ℕ) × List ℕ =>
    Circles q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 q.2.2.2 := by
  unfold Circles
  repeat' first
    | with_reducible refine checks_joins ?_ ?_ ?_
    | split_checks

/-- Certificates are checked in polynomial time. -/
private lemma checks_accepts :
    Checks fun q : DominatingSetInstance × Certificate => Accepts q.1 q.2 := by
  have i : PolyRaw fun q : DominatingSetInstance × Certificate => q.1 := PolyRaw.fst
  have c : PolyRaw fun q : DominatingSetInstance × Certificate => q.2 := PolyRaw.snd
  have n := polyRaw_fst i
  have E := polyRaw_fst (polyRaw_snd i)
  have K := polyRaw_snd (polyRaw_snd i)
  have p := polyRaw_fst c
  have N := polyRaw_positions p
  have r := polyRaw_fst (polyRaw_snd c)
  have z := polyRaw_fst (polyRaw_snd (polyRaw_snd c))
  have d := polyRaw_snd (polyRaw_snd (polyRaw_snd c))
  exact (checks_simple.comp (n.pair E)).and <| (Checks.lt (PolyRaw.const 0) K).and <|
    (Checks.lt (PolyRaw.const 2) n).and <| (Checks.eq (polyRaw_length p) n).and <|
    (checks_draws.comp (N.pair (E.pair (p.pair r)))).and <|
    (checks_survives.comp (N.pair (E.pair d))).and <|
    checks_circles.comp (N.pair (E.pair ((n.pair K).pair z)))

variable {n K : ℕ} {E : List (ℕ × ℕ)}

private lemma adj_iff (h : Simple n E) (u v : Fin n) :
    (Graph (n, E, K)).Adj u v ↔ Joins E u v := by
  change (Cslib.Complexity.Karp.edgeGraph n E).Adj u v ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨⟨a, b⟩, he, hab⟩
    have hne := (h.2 _ he).2.2.1
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun e => hne (congrArg Fin.val e), .inl he⟩
    · exact ⟨fun e => hne (congrArg Fin.val e).symm, .inr he⟩

private lemma simple_iff : Simple n E ↔ DominatingSet.WellFormed (n, E, K) := by
  refine and_congr Iff.rfl (forall₂_congr fun e _ => and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (not_congr ⟨?_, fun h => ⟨_, h, rfl, rfl⟩⟩))))
  rintro ⟨⟨a, b⟩, hf, rfl, rfl⟩
  exact hf

/-- The root of the graph without `w`. -/
private def root (hn : 2 < n) (w : Fin n) : Fin n :=
  if (w : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private lemma eq_root_iff (hn : 2 < n) (w a : Fin n) :
    a = root hn w ↔ (w : ℕ) = 0 ∧ (a : ℕ) = 1 ∨ ¬ (w : ℕ) = 0 ∧ (a : ℕ) = 0 := by
  unfold root
  split_ifs with h <;> simp [h, Fin.ext_iff]

private lemma root_ne (hn : 2 < n) (w : Fin n) : root hn w ≠ w := by
  intro h
  have := (eq_root_iff hn w w).mp h.symm
  omega

/-- An accepted certificate proves a yes-instance. -/
private lemma sound {c : Certificate} (h : Accepts (n, E, K) c) :
    WellFormed (n, E, K) ∧ DominatingCycleFeasible (n, E, K) := by
  obtain ⟨p, r, z, d⟩ := c
  obtain ⟨hE, hK, hn, hp, ⟨inj, clear⟩, conn, h₃, hz, bound, cyc, dom⟩ := h
  dsimp only at hE hK hn hp inj clear conn h₃ hz bound cyc dom
  rw [hp] at inj clear conn dom
  have mem (v : Fin n) : (v : ℕ) ∈ List.range n := List.mem_range.mpr v.isLt
  have adj := adj_iff (K := K) hE
  have planar : (Graph (n, E, K)).IsPlanar := by
    refine planar_of_ranks (p := fun v => p.getD v 0) (r := fun v => r.getD v 0)
      (fun v w e => Fin.ext (inj v (mem v) w (mem w) (.inl e)))
      (fun v w e => Fin.ext (inj v (mem v) w (mem w) (.inr e))) fun x y a b xy ab => ?_
    exact clear x (mem x) y (mem y) a (mem a) b (mem b) ((adj x y).mp xy) ((adj a b).mp ab)
  have biconnected : (Graph (n, E, K)).IsVertexConnected 2 := by
    refine biconnected_of_depth (by simpa using hn) (root hn) (root_ne hn)
      (fun w a => (d.getD w []).getD a 0) fun w a ha => ?_
    refine (conn w (mem w) a (mem a) fun e => ha (Fin.ext e)).imp (eq_root_iff hn w a).mpr ?_
    rintro ⟨b, hb, hab, hbw, hlt⟩
    let b' : Fin n := ⟨b, List.mem_range.mp hb⟩
    exact ⟨b', (adj a b').mpr hab, fun e => hbw (congrArg Fin.val e), hlt⟩
  have low (i : ℕ) : z.getD i 0 < n := by
    by_cases hi : i < z.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact bound _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
      omega
  obtain ⟨c, hc, supp⟩ := exists_cycle (G := Graph (n, E, K)) h₃
    (fun i => (⟨z.getD i 0, low i⟩ : Fin n))
    (fun i hi j hj e => (cyc i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)).1
      (congrArg Fin.val e))
    (fun i hi j hj e => (adj _ _).mpr
      ((cyc i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)).2 e))
  refine ⟨⟨simple_iff.mp hE, hK, planar, biconnected⟩, c, hc.trans_le (not_lt.mp hz), fun v => ?_⟩
  obtain ⟨u, hu, huv⟩ := dom v (mem v)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hs := supp i hi
  rw [← List.getD_eq_getElem _ 0 hi] at huv
  rcases huv with e | e
  · have e' : (⟨z.getD i 0, low i⟩ : Fin n) = v := Fin.ext e
    exact .inl (e' ▸ hs)
  · exact .inr ⟨_, hs, (adj _ v).mpr e⟩

private lemma getD_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (i : Fin m) (e : α) :
    (List.ofFn f).getD i e = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- The encoding of a list of at most `n` numbers below `n`. -/
private lemma length_ofFn_le {m : ℕ} (hm : m ≤ n) (f : Fin m → ℕ) (hf : ∀ i, f i < n) :
    (bitEncode (List.ofFn f)).length ≤ n * (2 * n + 1) := by
  refine (MaximumLeafSpanningTree.length_encode_list_le (B := n) _ fun a ha => ?_).trans ?_
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
    exact (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le _).trans (hf i).le
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul_right _ hm

/-- The size of a certificate with entries below `n` and at most `n` vertices on the cycle. -/
private lemma length_certificate_le {m : ℕ} (hm : m ≤ n) (p r : Fin n → ℕ) (z : Fin m → ℕ)
    (d : Fin n → Fin n → ℕ) (hp : ∀ v, p v < n) (hr : ∀ v, r v < n) (hz : ∀ i, z i < n)
    (hd : ∀ w v, d w v < n) :
    (bitEncode ((List.ofFn p, List.ofFn r, List.ofFn z, List.ofFn fun w => List.ofFn (d w)) :
      Certificate)).length ≤ (n + 3) * (2 * (n * (2 * n + 1)) + 1) := by
  have e₁ := length_ofFn_le le_rfl p hp
  have e₂ := length_ofFn_le le_rfl r hr
  have e₃ := length_ofFn_le hm z hz
  have e₄ := MaximumLeafSpanningTree.length_encode_list_le (B := n * (2 * n + 1))
    (List.ofFn fun w => List.ofFn (d w)) fun l hl => by
      obtain ⟨w, rfl⟩ := (List.mem_ofFn' _ _).mp hl
      exact length_ofFn_le le_rfl (d w) (hd w)
  rw [List.length_ofFn] at e₄
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
  rw [Nat.add_mul]
  omega

/-- A yes-instance has an accepted certificate of size polynomial in the number of vertices. -/
private lemma complete (hw : WellFormed (n, E, K)) (hf : DominatingCycleFeasible (n, E, K)) :
    ∃ c : Certificate, Accepts (n, E, K) c ∧
      (bitEncode c).length ≤ (n + 3) * (2 * (n * (2 * n + 1)) + 1) := by
  obtain ⟨hs, hK, planar, biconnected⟩ := hw
  obtain ⟨c, hc, dom⟩ := hf
  have hE : Simple n E := simple_iff.mpr hs
  have hn : 2 < n := by simpa using biconnected.card_gt
  have adj := adj_iff (K := K) hE
  obtain ⟨p, r, hp, hr, hpr, clear⟩ := exists_ranks (biconnected.connected (by omega)) planar
  obtain ⟨d, hd, conn⟩ := depth_of_biconnected biconnected (root hn) (root_ne hn)
  obtain ⟨h₃, hcn, inj, cyc, supp⟩ := sequence_of_cycle c
  have card : Fintype.card (Fin (n, E, K).1) = n := Fintype.card_fin n
  rw [card] at hcn
  simp only [card] at hpr hd
  let z (i : Fin c.length) : ℕ := (c.walk.getVert i : Fin n)
  refine ⟨(List.ofFn p, List.ofFn r, List.ofFn z, List.ofFn fun w => List.ofFn (d w)), ?_, ?_⟩
  · refine ⟨hE, hK, hn, List.length_ofFn, ?_⟩
    dsimp only
    rw [List.length_ofFn]
    have fin {v : ℕ} (hv : v ∈ List.range n) : ∃ v' : Fin n, (v' : ℕ) = v :=
      ⟨⟨v, List.mem_range.mp hv⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro v hv w hw h
      obtain ⟨v, rfl⟩ := fin hv
      obtain ⟨w, rfl⟩ := fin hw
      simp only [getD_ofFn] at h
      exact congrArg Fin.val (h.elim (fun e => hp e) fun e => hr e)
    · intro x hx y hy a ha b hb
      obtain ⟨x, rfl⟩ := fin hx
      obtain ⟨y, rfl⟩ := fin hy
      obtain ⟨a, rfl⟩ := fin ha
      obtain ⟨b, rfl⟩ := fin hb
      simp only [getD_ofFn]
      exact fun xy ab => clear x y a b ((adj x y).mpr xy) ((adj a b).mpr ab)
    · intro w hw a ha haw
      obtain ⟨w, rfl⟩ := fin hw
      obtain ⟨a, rfl⟩ := fin ha
      refine (conn w a fun e => haw (congrArg Fin.val e)).imp (eq_root_iff hn w a).mp ?_
      rintro ⟨b, hab, hbw, hlt⟩
      refine ⟨b, List.mem_range.mpr b.isLt, (adj a b).mp hab, fun e => hbw (Fin.ext e), ?_⟩
      simpa only [getD_ofFn] using hlt
    · unfold Circles
      simp only [List.length_ofFn, List.mem_range]
      have at' {i : ℕ} (hi : i < c.length) :
          (List.ofFn z).getD i 0 = (c.walk.getVert i : Fin n) := getD_ofFn z ⟨i, hi⟩ 0
      refine ⟨h₃, not_lt.mpr hc, ?_, ?_, ?_⟩
      · intro v hv
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hv
        exact (c.walk.getVert i).isLt
      · intro i hi j hj
        rw [at' hi, at' hj]
        exact ⟨fun e => inj i hi j hj (Fin.ext e), fun e => (adj _ _).mp (cyc i hi j hj e)⟩
      · intro v hv
        have key (u : Fin n) (hu : u ∈ c.walk.support) : (u : ℕ) ∈ List.ofFn z := by
          obtain ⟨i, hi, rfl⟩ := supp u hu
          exact (List.mem_ofFn' _ _).mpr ⟨⟨i, hi⟩, rfl⟩
        rcases dom ⟨v, hv⟩ with h | ⟨u, hu, huv⟩
        · exact ⟨v, key _ h, .inl rfl⟩
        · exact ⟨u, key u hu, .inr ((adj u ⟨v, hv⟩).mp huv)⟩
  · exact length_certificate_le hcn p r z d (fun v => (hpr v).1) (fun v => (hpr v).2)
      (fun i => (c.walk.getVert i).isLt) hd

/-- Every vertex of a yes-instance is an end of an edge, so the edge list is long. -/
private lemma vertices_le (hw : WellFormed (n, E, K)) :
    n ≤ 2 * (bitEncode ((n, E, K) : DominatingSetInstance)).length := by
  obtain ⟨hs, -, -, biconnected⟩ := hw
  have hE : Simple n E := simple_iff.mpr hs
  have hn : 2 < n := by simpa using biconnected.card_gt
  have cover : Finset.range n ⊆ (E.map Prod.fst ++ E.map Prod.snd).toFinset := by
    intro v hv
    let v' : Fin n := ⟨v, Finset.mem_range.mp hv⟩
    obtain ⟨u, hu, -⟩ := SimpleGraph.exists_parent (biconnected.connected (by omega))
      (root_ne hn v').symm
    obtain ⟨e, he, h | h⟩ := (adj_iff (K := K) hE v' u).mp hu
    · simp only [List.mem_toFinset, List.mem_append, List.mem_map]
      exact .inl ⟨e, he, h.1⟩
    · simp only [List.mem_toFinset, List.mem_append, List.mem_map]
      exact .inr ⟨e, he, h.2⟩
  have h₁ := (Finset.card_le_card cover).trans (List.toFinset_card_le _)
  have h₂ := PolyRaw.length_le_encode_list E
  simp only [Finset.card_range, List.length_append, List.length_map] at h₁
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
  omega

/-- **DOMINATING CYCLE on planar 2-connected graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem dominatingCyclePlanarBiconnected_mem_NP :
    dominatingCyclePlanarBiconnectedDec ∈ Cslib.Complexity.NP
    := by
  let size : Polynomial ℕ := (Polynomial.X + 3) * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)
  have dN := polyDecodable_nat
  have cN := polyCanonical_nat
  have dL := polyDecodable_list dN
  have cL := polyCanonical_list cN
  refine mem_NP_of_checks checks_accepts
    (polyCanonical_prod cN (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cN cN)) cN))
    (polyDecodable_prod dN (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dN dN)) dN))
    (polyCanonical_prod cL (polyCanonical_prod cL (polyCanonical_prod cL (polyCanonical_list cL))))
    (polyDecodable_prod dL (polyDecodable_prod dL
      (polyDecodable_prod dL (polyDecodable_list dL))))
    (fun x => ?_)
    (size.comp (2 * Polynomial.X)) ?_
  · unfold dominatingCyclePlanarBiconnectedDec
    cases hx : MetaMathlibExt.BitstringEncoding.bitDecode (α := DominatingSetInstance) x with
    | none => simp
    | some i =>
      obtain ⟨n, E, K⟩ := i
      simp only [decide_eq_true_iff, Option.some.injEq, exists_eq_left']
      exact ⟨fun h => (complete h.1 h.2).imp fun _ => And.left, fun ⟨_, h⟩ => sound h⟩
  · rintro ⟨n, E, K⟩ ⟨c, hc⟩
    obtain ⟨hw, hf⟩ := sound hc
    obtain ⟨c, hc, hl⟩ := complete hw hf
    refine ⟨c, hc, hl.trans ?_⟩
    have h := MetaMathlibExt.TM2Composition.eval_mono size (vertices_le hw)
    simpa [size, Polynomial.eval_comp] using h

end Certificates

end MetaMathlibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnected
