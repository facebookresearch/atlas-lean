/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.ListColoring
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.GraphTheory.PlanarFiveChoosabilityErdosProblem631PlanarListChromaticFiveAttainedHolds

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Planar graphs are five-choosable

Erdős Problem 631 (Erdős, Rubin and Taylor) asks first whether every planar graph `G` has list
chromatic number `χ_L(G) ≤ 5`. `planarFiveChoosable_holds` proves this bound using signed
vertical ray counts.

UnsolvedMath
record UM-30006959 (`EP-631`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

For a vertex `v`, count an edge spanning its horizontal coordinate with opposite signs
according as the edge passes above or below `v`, reversing the sign with the orientation.
For disjoint edges the changes in these counts satisfy `reciprocity`. We call a vertex
exposed if its counts on the other edges are differences of an integer potential with
prescribed parity. Deleting an exposed vertex exposes all its neighbors.

The induction allows lists of size three at exposed vertices and singleton lists on a
properly precolored clique of exposed vertices. For an edge with exposed endpoints,
subtract the edge count from the difference of the endpoint potentials. The result is
constant along every disjoint edge, so distinct values allow us to split along the
original edge. Otherwise parity bounds the number of exposed neighbors by two.
This lets us reserve two colors for a neighbor of a precolored vertex.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.PlanarFiveChoosabilityErdosProblem631Wanted

/-- Erdős Problem 631, first question (Erdős, Rubin and Taylor): every finite planar graph has list
chromatic number at most `5`. Planarity is `SimpleGraph.IsPlanar` (a crossing-free straight-line
drawing, equivalent to planarity for finite graphs by Fáry's theorem). -/
def planarFiveChoosable : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsPlanar → G.IsListColorable 5

section Helpers

open SimpleGraph Finset

variable {V C : Type} {G : SimpleGraph V}

private noncomputable def tick (x : V → ℝ) (a b : V) : ℤ :=
  if x a < x b then 1 else 0

private lemma flipTick {x : V → ℝ} (hi : Function.Injective x) {a b : V} (h : a ≠ b) :
    tick x a b + tick x b a = 1 := by
  rcases lt_or_gt_of_ne (hi.ne h) with h | h <;> simp [tick, h, h.not_gt]

private noncomputable def ht (x y : V → ℝ) (a b : V) (t : ℝ) : ℝ :=
  y a + (t - x a) / (x b - x a) * (y b - y a)

private noncomputable def ray (x y : V → ℝ) (a b c : V) : ℤ :=
  let d := tick x a c - tick x b c
  if y c < ht x y a b (x c) then d else -d

private structure Chart (G : SimpleGraph V) where
  x : V → ℝ
  y : V → ℝ
  inj : Function.Injective x
  sep : ∀ ⦃a b c d⦄, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ∀ t ∈ Set.uIcc (x a) (x b), t ∈ Set.uIcc (x c) (x d) →
      ht x y a b t ≠ ht x y c d t

private lemma chartExists [Finite V] [Nonempty V] (hp : G.IsPlanar) :
    Nonempty (Chart G) := by
  classical
  obtain ⟨f, hf, _, hmeet⟩ := hp.resolve_left (not_not.mpr inferInstance)
  let y := fun v => (f v).2
  obtain ⟨k, hk⟩ := (Set.finite_range (fun p : V × V =>
    ((f p.1).1 - (f p.2).1) / (y p.2 - y p.1))).exists_notMem
  let x := fun v => (f v).1 + k * y v
  have hi : Function.Injective x := by
    intro a b h
    dsimp [x] at h
    by_cases he : y b = y a
    · rw [he] at h
      exact hf (Prod.ext (add_right_cancel h) he.symm)
    exact (hk ⟨(a, b), (div_eq_iff (sub_ne_zero.mpr he)).mpr (by dsimp; linarith)⟩).elim
  have mem (a b : V) (hab : a ≠ b) (t : ℝ) (h : t ∈ Set.uIcc (x a) (x b)) :
      (t - k * ht x y a b t, ht x y a b t) ∈ Segment (f a) (f b) := by
    let r := (t - x a) / (x b - x a)
    have hr : 0 ≤ r ∧ r ≤ 1 := by
      rcases lt_or_gt_of_ne (hi.ne hab) with e | e
      · rw [Set.uIcc_of_le e.le] at h
        exact ⟨div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr e.le),
          (div_le_one (sub_pos.mpr e)).mpr (sub_le_sub_right h.2 _)⟩
      · rw [Set.uIcc_of_ge e.le] at h
        exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr h.2) (sub_nonpos.mpr e.le),
          (div_le_one_of_neg (sub_neg.mpr e)).mpr (sub_le_sub_right h.1 _)⟩
    refine ⟨r, hr.1, hr.2, ?_, rfl⟩
    have he : r * (x b - x a) = t - x a := div_mul_cancel₀ _ (sub_ne_zero.mpr (hi.ne hab.symm))
    change t - k * (y a + r * (y b - y a)) = _
    dsimp only [x] at he
    linarith
  refine ⟨⟨x, y, hi, ?_⟩⟩
  intro a b c d hab hcd hac had hbc hbd t h₁ h₂ he
  have hn : ({a, b} : Set V) ≠ {c, d} := by
    intro e
    have h : a ∈ ({c, d} : Set V) := e ▸ (show a ∈ ({a, b} : Set V) by simp)
    simp [hac, had] at h
  have hm := mem c d hcd.ne t h₂
  rw [← he] at hm
  obtain ⟨h, h'⟩ := hmeet hab hcd hn ⟨mem a b hab.ne t h₁, hm⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h h'
  rcases h with h | h <;> rw [h] at h' <;> simp [hf.eq_iff, hac, had, hbc, hbd] at h'

private lemma rayFormula (x y : V → ℝ) (a b c : V) (s : ℤ)
    (hs : x c ∈ Set.uIcc (x a) (x b) →
      (if y c < ht x y a b (x c) then (1 : ℤ) else -1) = s) :
    ray x y a b c = (tick x a c - tick x b c) * s := by
  by_cases h : x c ∈ Set.uIcc (x a) (x b)
  · rw [← hs h]
    unfold ray
    split <;> simp
  · simp only [Set.mem_uIcc, not_or, not_and] at h
    unfold ray tick
    split_ifs <;> simp <;> grind

private lemma reciprocity (D : Chart G) {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ray D.x D.y a b d - ray D.x D.y a b c =
      ray D.x D.y c d b - ray D.x D.y c d a := by
  let I := Set.uIcc (D.x a) (D.x b) ∩ Set.uIcc (D.x c) (D.x d)
  let f := fun t => ht D.x D.y a b t - ht D.x D.y c d t
  have stable : (∀ t ∈ I, 0 < f t) ∨ (∀ t ∈ I, f t < 0) := by
    by_contra! h
    obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := h
    have hc : Continuous f := by unfold f ht; fun_prop
    obtain ⟨t, ht', he⟩ := intermediate_value_uIcc (a := u) (b := v) hc.continuousOn
      (show (0 : ℝ) ∈ Set.uIcc (f u) (f v) from Set.mem_uIcc.mpr (.inl ⟨hu', hv'⟩))
    have hm : t ∈ I := by
      simp only [I, Set.mem_inter_iff, Set.mem_uIcc] at hu hv ⊢
      rw [Set.mem_uIcc] at ht'
      grind
    exact D.sep hab hcd hac had hbc hbd t hm.1 hm.2 (sub_eq_zero.mp he)
  have h₁ := flipTick D.inj hac
  have h₂ := flipTick D.inj had
  have h₃ := flipTick D.inj hbc
  have h₄ := flipTick D.inj hbd
  have ends (p q : V) (h : p ≠ q) : ht D.x D.y p q (D.x q) = D.y q := by
    simp [ht, div_self (sub_ne_zero.mpr (D.inj.ne h.symm))]
  have start (p q : V) : ht D.x D.y p q (D.x p) = D.y p := by simp [ht]
  rcases stable with h | h
  · rw [rayFormula _ _ a b d 1, rayFormula _ _ a b c 1, rayFormula _ _ c d b (-1),
        rayFormula _ _ c d a (-1)]
    · omega
    all_goals
      intro hm
      first
      | have e := h _ ⟨Set.left_mem_uIcc, hm⟩
      | have e := h _ ⟨Set.right_mem_uIcc, hm⟩
      | have e := h _ ⟨hm, Set.left_mem_uIcc⟩
      | have e := h _ ⟨hm, Set.right_mem_uIcc⟩
      simp only [f, start, ends a b hab.ne, ends c d hcd.ne] at e
      split <;> first | rfl | linarith
  · rw [rayFormula _ _ a b d (-1), rayFormula _ _ a b c (-1), rayFormula _ _ c d b 1,
        rayFormula _ _ c d a 1]
    · omega
    all_goals
      intro hm
      first
      | have e := h _ ⟨Set.left_mem_uIcc, hm⟩
      | have e := h _ ⟨Set.right_mem_uIcc, hm⟩
      | have e := h _ ⟨hm, Set.left_mem_uIcc⟩
      | have e := h _ ⟨hm, Set.right_mem_uIcc⟩
      simp only [f, start, ends a b hab.ne, ends c d hcd.ne] at e
      split <;> first | rfl | linarith

-- A potential records access from the exterior. Its parity fixes the additive constant.
private def Access (D : Chart G) (S : Finset V) (v : V) (p : V → ℤ) : Prop :=
  (∀ z ∈ S, z ≠ v → ∃ k : ℤ, p z = 2 * k + tick D.x z v) ∧
  ∀ a ∈ S, ∀ b ∈ S, a ≠ v → b ≠ v → G.Adj a b →
    p b - p a = ray D.x D.y a b v

private def Outer (D : Chart G) (S : Finset V) (v : V) : Prop :=
  ∃ p, Access D S v p

variable {S T : Finset V} {v w : V}

private lemma shrink {D : Chart G} (h : Outer D S v) (ht : T ⊆ S) : Outer D T v := by
  obtain ⟨p, h, e⟩ := h
  exact ⟨p, fun z hz => h z (ht hz), fun a ha b hb => e a (ht ha) b (ht hb)⟩

private lemma expose {D : Chart G} [DecidableEq V] (hv : Outer D S v) (hvw : G.Adj v w) :
    Outer D (S.erase v) w := by
  obtain ⟨p, h, e⟩ := hv
  refine ⟨fun z => p z + ray D.x D.y v w z, ?_, ?_⟩
  · intro z hz hzw
    obtain ⟨hzv, hz⟩ := mem_erase.mp hz
    obtain ⟨k, hk⟩ := h z hz hzv
    have h₁ := flipTick D.inj hzv
    have h₂ := flipTick D.inj hzw
    dsimp [ray]
    split
    · exact ⟨k, by omega⟩
    · exact ⟨k + tick D.x z v - tick D.x z w, by omega⟩
  · intro a ha b hb haw hbw hab
    obtain ⟨hav, ha⟩ := mem_erase.mp ha
    obtain ⟨hbv, hb⟩ := mem_erase.mp hb
    have he := e a ha b hb hav hbv hab
    have hr := reciprocity D hvw hab hav.symm hbv.symm haw.symm hbw.symm
    dsimp
    omega

private def Flat (D : Chart G) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∀ p q, Access D S x p → Access D S y q →
    ∀ z ∈ S, z ≠ x → z ≠ y → ∀ w ∈ S, w ≠ x → w ≠ y →
      q z - p z - ray D.x D.y x y z = q w - p w - ray D.x D.y x y w

-- Three exposed spokes would give an odd sum around a triangle equal to zero.
private lemma twoSpokes {D : Chart G} (hf : Flat D S) {x a b c : V} (hx : x ∈ S) (ho : Outer D S x)
    (ha : a ∈ S) (oa : Outer D S a) (ea : G.Adj x a)
    (hb : b ∈ S) (ob : Outer D S b) (eb : G.Adj x b)
    (hc : c ∈ S) (oc : Outer D S c) (ec : G.Adj x c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨p, hp⟩ := ho
  obtain ⟨q, hq⟩ := oa
  obtain ⟨r, hr⟩ := ob
  obtain ⟨s, hs⟩ := oc
  have A := hf x hx a ha ea p q hp hq b hb eb.ne' hab.symm c hc ec.ne' hac.symm
  have B := hf x hx b hb eb p r hp hr c hc ec.ne' hbc.symm a ha ea.ne' hab
  have E := hf x hx c hc ec p s hp hs a ha ea.ne' hac b hb eb.ne' hbc
  rw [← hr.2 x hx a ha eb.ne hab ea, ← hs.2 x hx a ha ec.ne hac ea] at A
  rw [← hs.2 x hx b hb ec.ne hbc eb, ← hq.2 x hx b hb ea.ne hab.symm eb] at B
  rw [← hq.2 x hx c hc ea.ne hac.symm ec, ← hr.2 x hx c hc eb.ne hbc.symm ec] at E
  obtain ⟨i, hi⟩ := hq.1 b hb hab.symm
  obtain ⟨j, hj⟩ := hq.1 c hc hac.symm
  obtain ⟨k, hk⟩ := hr.1 a ha hab
  obtain ⟨l, hl⟩ := hr.1 c hc hbc.symm
  obtain ⟨m, hm⟩ := hs.1 a ha hac
  obtain ⟨n, hn⟩ := hs.1 b hb hbc
  have u := flipTick D.inj hab
  have t := flipTick D.inj hac
  have z := flipTick D.inj hbc
  have zero : q b - r a + r c - s b + s a - q c = 0 := by linarith
  omega

variable {L : V → Finset C}

private structure Good (D : Chart G) (S : Finset V) (L : V → Finset C) : Prop where
  size : ∀ a ∈ S, (L a).card = 1 ∨ 3 ≤ (L a).card
  outer : ∀ a ∈ S, (L a).card < 5 → Outer D S a
  fixed : ∀ a ∈ S, (L a).card = 1 → ∀ b ∈ S, (L b).card = 1 → a ≠ b →
    G.Adj a b ∧ ∀ i ∈ L a, i ∉ L b

private def Sol (G : SimpleGraph V) (S : Finset V) (L : V → Finset C) : Prop :=
  ∃ f : V → C, (∀ a ∈ S, f a ∈ L a) ∧ ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → f a ≠ f b

private def Smaller (D : Chart G) (S : Finset V) (C : Type) : Prop :=
  ∀ T : Finset V, T.card < S.card → ∀ L : V → Finset C, Good D T L → Sol G T L

private lemma restrictGood {D : Chart G} (h : Good D S L) (ht : T ⊆ S) : Good D T L where
  size a ha := h.size a (ht ha)
  outer a ha e := shrink (h.outer a (ht ha) e) ht
  fixed a ha e b hb := h.fixed a (ht ha) e b (ht hb)

private lemma glue {D : Chart G} (h : Good D S L) (ih : Smaller D S C)
    {x y : V} (ox : Outer D S x) (oy : Outer D S y) (e : G.Adj x y)
    (P : V → Prop) (u : ∃ a ∈ S, a ≠ x ∧ a ≠ y ∧ P a)
    (v : ∃ b ∈ S, b ≠ x ∧ b ≠ y ∧ ¬ P b)
    (fixed : ∀ a ∈ S, a ≠ x → a ≠ y → (L a).card = 1 → P a)
    (sep : ∀ a ∈ S, a ≠ x → a ≠ y → ∀ b ∈ S, b ≠ x → b ≠ y →
      G.Adj a b → (P a ↔ P b)) : Sol G S L := by
  classical
  let K := fun a => a = x ∨ a = y
  let A := S.filter fun a => K a ∨ P a
  let B := S.filter fun a => K a ∨ ¬ P a
  have sa : A ⊆ S := filter_subset _ _
  have sb : B ⊆ S := filter_subset _ _
  obtain ⟨a, ha, ax, ay, pa⟩ := u
  obtain ⟨b, hb, bx, by', pb⟩ := v
  have la : A.card < S.card := card_lt_card ⟨sa, fun sub => by
    have := sub hb
    simp [A, K, bx, by', pb] at this⟩
  have lb : B.card < S.card := card_lt_card ⟨sb, fun sub => by
    have := sub ha
    simp [B, K, ax, ay, pa] at this⟩
  obtain ⟨f, mf, pf⟩ := ih A la L (restrictGood h sa)
  let M := fun z => if K z then {f z} else L z
  have small (z) (hz : z ∈ B) (m : (M z).card = 1) : K z := by
    by_contra k
    simp only [M, ite_eq_right k] at m
    exact ((mem_filter.mp hz).2.resolve_left k)
      (fixed z (sb hz) (fun h => k (.inl h)) (fun h => k (.inr h)) m)
  have ga (z) (hz : z ∈ S) (k : K z) : z ∈ A := mem_filter.mpr ⟨hz, .inl k⟩
  have good : Good D B M := by
    constructor
    · intro z hz
      by_cases k : K z
      · simp [M, k]
      · simpa [M, k] using h.size z (sb hz)
    · intro z hz m
      apply shrink _ sb
      by_cases k : K z
      · rcases k with rfl | rfl
        · exact ox
        · exact oy
      · exact h.outer z (sb hz) (by simpa [M, k] using m)
    · intro z hz m w hw n zw
      have k := small z hz m
      have j := small w hw n
      have adj : G.Adj z w := by
        rcases k with rfl | rfl <;> rcases j with rfl | rfl <;> first
          | exact e
          | exact e.symm
          | exact (zw rfl).elim
      exact ⟨adj, by simpa [M, k, j] using pf z (ga z (sb hz) k) w (ga w (sb hw) j) adj⟩
  obtain ⟨g, mg, pg⟩ := ih B lb M good
  let F := fun z => if z ∈ A then f z else g z
  have agree (z) (hz : z ∈ B) : F z = g z := by
    unfold F
    split
    · next hza =>
        have k : K z := by
          have := (mem_filter.mp hz).2
          have := (mem_filter.mp hza).2
          tauto
        exact (show g z = f z by simpa [M, k] using mg z hz).symm
    · rfl
  have other (z) (hz : z ∈ S) (n : z ∉ A) : ¬ K z ∧ ¬ P z := by
    simpa [A, hz] using n
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    by_cases m : z ∈ A
    · simpa [F, m] using mf z m
    obtain ⟨k, p⟩ := other z hz m
    simpa [F, m, M, k] using mg z (mem_filter.mpr ⟨hz, .inr p⟩)
  · have edge (z) (hz : z ∈ S) (n : z ∉ A) (w) (hw : w ∈ S) (adj : G.Adj z w) :
        F z ≠ F w := by
      obtain ⟨k, p⟩ := other z hz n
      have mz : z ∈ B := mem_filter.mpr ⟨hz, .inr p⟩
      have mw : w ∈ B := by
        refine mem_filter.mpr ⟨hw, or_iff_not_imp_left.mpr fun j => ?_⟩
        exact mt (sep z hz (fun h => k (.inl h)) (fun h => k (.inr h))
          w hw (fun h => j (.inl h)) (fun h => j (.inr h)) adj).mpr p
      rw [agree z mz, agree w mw]
      exact pg z mz w mw adj
    intro z hz w hw adj
    by_cases m : z ∈ A
    · by_cases l : w ∈ A
      · simpa [F, m, l] using pf z m w l adj
      · exact (edge w hw l z hz adj.symm).symm
    · exact edge z hz m w hw adj

private lemma splitEdge {D : Chart G} (h : Good D S L) (ih : Smaller D S C)
    (hn : ¬ Flat D S) : Sol G S L := by
  unfold Flat at hn
  push Not at hn
  obtain ⟨x, hx, y, hy, e, p, q, hp, hq, z, hz, zx, zy, w, hw, wx, wy, ne⟩ := hn
  let r := fun a => q a - p a - ray D.x D.y x y a
  have stable (a) (ha : a ∈ S) (ax : a ≠ x) (ay : a ≠ y)
      (b) (hb : b ∈ S) (bx : b ≠ x) (by' : b ≠ y) (ab : G.Adj a b) : r a = r b := by
    have u := hp.2 a ha b hb ax bx ab
    have v := hq.2 a ha b hb ay by' ab
    have t := reciprocity D e ab ax.symm bx.symm ay.symm by'.symm
    unfold r
    omega
  have ox : Outer D S x := ⟨p, hp⟩
  have oy : Outer D S y := ⟨q, hq⟩
  by_cases m : ∀ a ∈ S, a ≠ x → a ≠ y → (L a).card = 1 → r a = r z
  · refine glue h ih ox oy e (fun a => r a = r z) ⟨z, hz, zx, zy, rfl⟩
      ⟨w, hw, wx, wy, Ne.symm ne⟩ m ?_
    intro a ha ax ay b hb bx by' ab
    rw [stable a ha ax ay b hb bx by' ab]
  · push Not at m
    obtain ⟨a, ha, ax, ay, ma, na⟩ := m
    refine glue h ih ox oy e (fun b => r b ≠ r z) ⟨a, ha, ax, ay, na⟩
      ⟨z, hz, zx, zy, fun n => n rfl⟩ ?_ ?_
    · intro b hb bx by' mb
      by_cases eq : a = b
      · subst b
        exact na
      rw [← stable a ha ax ay b hb bx by' (h.fixed a ha ma b hb mb eq).1]
      exact na
    · intro b hb bx by' c hc cx cy bc
      rw [stable b hb bx by' c hc cx cy bc]

-- Reserve at most two colors at the deleted vertex. Only neighbors with at least
-- five colors pay for this reservation, and they become exposed after deletion.
private lemma removeVertex {D : Chart G} (h : Good D S L) (ih : Smaller D S C)
    (hv : v ∈ S) (ov : Outer D S v) (R : Finset C) (hr : R.card ≤ 2) (sub : R ⊆ L v)
    (pick : ∀ f : V → C, (∀ z ∈ S, G.Adj v z → f z ∈ L z) →
      ∃ i ∈ R, ∀ z ∈ S, G.Adj v z → (L z).card < 5 → i ≠ f z) : Sol G S L := by
  classical
  let T := S.erase v
  let M := fun z => if G.Adj v z ∧ 5 ≤ (L z).card then L z \ R else L z
  have st : T ⊆ S := erase_subset _ _
  have bound (z) (m : 5 ≤ (L z).card) : 3 ≤ (L z \ R).card := by
    have := card_le_card_sdiff_add_card (s := L z) (t := R)
    omega
  have eq (z) (m : (M z).card = 1) : M z = L z := by
    unfold M at *
    split at m
    · next a => have := bound z a.2; omega
    · next a => simp [a]
  have good : Good D T M := by
    constructor
    · intro z hz
      unfold M
      split
      · next a => exact .inr (bound z a.2)
      · exact h.size z (st hz)
    · intro z hz m
      by_cases adj : G.Adj v z
      · exact expose ov adj
      · exact shrink (h.outer z (st hz) (by simpa [M, adj] using m)) st
    · intro z hz m w hw n zw
      rw [eq z m, eq w n]
      exact h.fixed z (st hz) ((congrArg card (eq z m)).symm.trans m)
        w (st hw) ((congrArg card (eq w n)).symm.trans n) zw
  obtain ⟨f, mf, pf⟩ := ih T (card_erase_lt_of_mem hv) M good
  have mem (z) (hz : z ∈ T) : f z ∈ L z := by
    have m := mf z hz
    unfold M at m
    split at m
    · exact (mem_sdiff.mp m).1
    · exact m
  obtain ⟨i, hi, ok⟩ := pick f fun z hz e => mem z (mem_erase.mpr ⟨e.ne', hz⟩)
  have diff (z) (hz : z ∈ S) (e : G.Adj v z) : i ≠ f z := by
    rcases lt_or_ge (L z).card 5 with m | m
    · exact ok z hz e m
    · have a := mf z (mem_erase.mpr ⟨e.ne', hz⟩)
      have b : f z ∈ L z \ R := by simpa [M, e, m] using a
      exact fun eq => (mem_sdiff.mp b).2 (eq ▸ hi)
  refine ⟨fun z => if z = v then i else f z, ?_, ?_⟩
  · intro z hz
    dsimp only
    split
    · next e => exact e.symm ▸ sub hi
    · next e => exact mem z (mem_erase.mpr ⟨e, hz⟩)
  · intro z hz w hw e
    by_cases zv : z = v
    · subst z
      simpa [e.ne'] using diff w hw e
    by_cases wv : w = v
    · subst w
      simpa [zv] using (diff z hz e.symm).symm
    simpa [zv, wv] using pf z (mem_erase.mpr ⟨zv, hz⟩) w (mem_erase.mpr ⟨wv, hw⟩) e

private lemma withFixed {D : Chart G} (h : Good D S L) (ih : Smaller D S C)
    (hf : Flat D S) {a : V} (ha : a ∈ S) (ma : (L a).card = 1) : Sol G S L := by
  classical
  have oa := h.outer a ha (by omega)
  by_cases ex : ∃ v ∈ S, G.Adj a v ∧ 3 ≤ (L v).card ∧ (L v).card < 5
  · obtain ⟨v, hv, av, mv, nv⟩ := ex
    have ov := h.outer v hv nv
    have enough : 2 ≤ (L v \ L a).card := by
      have := card_le_card_sdiff_add_card (s := L v) (t := L a)
      omega
    obtain ⟨R, sub, card⟩ := exists_subset_card_eq enough
    refine removeVertex h ih hv ov R card.le (sub.trans sdiff_subset) ?_
    intro f mf
    have avoid (i) (hi : i ∈ R) : i ≠ f a :=
      fun eq => (mem_sdiff.mp (sub hi)).2 (eq.symm ▸ mf a ha av.symm)
    by_cases other : ∃ b ∈ S, G.Adj v b ∧ b ≠ a ∧ (L b).card < 5
    · obtain ⟨b, hb, vb, ba, mb⟩ := other
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (R.erase (f b)).card by
        by_cases m : f b ∈ R
        · rw [card_erase_of_mem m]
          omega
        rw [erase_eq_of_notMem m]
        omega)
      obtain ⟨ib, ir⟩ := mem_erase.mp hi
      refine ⟨i, ir, ?_⟩
      intro c hc vc mc
      by_cases ca : c = a
      · subst c
        exact avoid i ir
      by_cases cb : c = b
      · subst c
        exact ib
      exact (twoSpokes hf hv ov ha oa av.symm hb (h.outer b hb mb) vb
        hc (h.outer c hc mc) vc ba.symm (Ne.symm ca) (Ne.symm cb)).elim
    · obtain ⟨i, hi⟩ := card_pos.mp (show 0 < R.card by omega)
      refine ⟨i, hi, ?_⟩
      intro c hc vc mc
      by_cases ca : c = a
      · subst c
        exact avoid i hi
      exact (other ⟨c, hc, vc, ca, mc⟩).elim
  · refine removeVertex h ih ha oa (L a) (by omega) (by rfl) ?_
    intro f mf
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (L a).card by omega)
    refine ⟨i, hi, ?_⟩
    intro z hz az mz
    rcases h.size z hz with m | m
    · exact fun eq => (h.fixed a ha ma z hz m az.ne).2 i hi (eq.symm ▸ mf z hz az)
    · exact (ex ⟨z, hz, az, m, mz⟩).elim

private lemma solve [Nonempty C] (D : Chart G) (S : Finset V) (L : V → Finset C)
    (h : Good D S L) : Sol G S L := by
  classical
  induction n : S.card using Nat.strong_induction_on generalizing S L with
  | ind n ih =>
    have smaller : Smaller D S C := by
      intro T lt M good
      exact ih T.card (lt.trans_eq n) T M good rfl
    by_cases flat : Flat D S
    · by_cases fixed : ∃ a ∈ S, (L a).card = 1
      · obtain ⟨a, ha, ma⟩ := fixed
        exact withFixed h smaller flat ha ma
      rcases S.eq_empty_or_nonempty with rfl | ne
      · exact ⟨fun _ => Classical.arbitrary C, by simp⟩
      obtain ⟨a, ha, min⟩ := S.exists_min_image D.x ne
      have oa : Outer D S a := by
        refine ⟨fun _ => 0, ?_, ?_⟩
        · intro z hz _
          exact ⟨0, by simp [tick, (min z hz).not_gt]⟩
        · intro z hz w hw _ _ _
          simp [ray, tick, (min z hz).not_gt, (min w hw).not_gt]
      have big (z) (hz : z ∈ S) : 3 ≤ (L z).card :=
        (h.size z hz).resolve_left fun eq => fixed ⟨z, hz, eq⟩
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (L a).card by have := big a ha; omega)
      let M := fun z => if z = a then {i} else L z
      have only (z) (hz : z ∈ S) (m : (M z).card = 1) : z = a := by
        by_contra n
        simp only [M, ite_eq_right n] at m
        have := big z hz
        omega
      have good : Good D S M := by
        constructor
        · intro z hz
          by_cases e : z = a
          · simp [M, e]
          · simpa [M, e] using h.size z hz
        · intro z hz m
          by_cases e : z = a
          · exact e.symm ▸ oa
          · exact h.outer z hz (by simpa [M, e] using m)
        · intro z hz m w hw n zw
          exact (zw ((only z hz m).trans (only w hw n).symm)).elim
      obtain ⟨f, mf, pf⟩ := withFixed good smaller flat ha (by simp [M])
      refine ⟨f, ?_, pf⟩
      intro z hz
      by_cases e : z = a
      · subst z
        rwa [show f a = i by simpa [M] using mf a ha]
      · simpa [M, e] using mf z hz
    · exact splitEdge h smaller flat

end Helpers

/--
Every finite planar graph is `5`-choosable: for every finite type `V`, every simple graph `G` on `V`
that is straight-line planar (`SimpleGraph.IsPlanar`) is `5`-list-colorable
(`SimpleGraph.IsListColorable 5`). Thomassen proved that every planar graph is `5`-choosable; the
erdosproblems database lists the problem as proved (`data/problems.yaml` at commit
02368ba0fa7c1e29c219556884c88188788b342f of https://github.com/teorth/erdosproblems). Source: T. F.
Bloom, Erdős Problems, Problem #631, https://www.erdosproblems.com/631; resolution: C. Thomassen,
Every planar graph is 5-choosable, J. Combin. Theory Ser. B (1994), 180-181; M. Voigt, List
colourings of planar graphs, Discrete Math. 120 (1993), 215-219; Thomassen proved χ_L(G) ≤ 5 for
planar G and Voigt constructed a planar graph with χ_L(G) = 5 (a simpler one by Gutner, 1996).
-/
public theorem planarFiveChoosable_holds : planarFiveChoosable
    := by
  intro V _ G hp C _ L size
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨SimpleGraph.Coloring.ofIsEmpty, fun v => isEmptyElim v⟩
  | inr h =>
    obtain ⟨D⟩ := chartExists hp
    obtain ⟨v⟩ := h
    obtain ⟨i, _⟩ := Finset.card_pos.mp (show 0 < (L v).card by
      have := size v
      omega)
    let _ : Nonempty C := ⟨i⟩
    have good : Good D Finset.univ L := by
      constructor
      · exact fun z _ => .inr (le_trans (by decide) (size z))
      · exact fun z _ m => (m.not_ge (size z)).elim
      · intro z _ m
        have := size z
        omega
    obtain ⟨f, mf, pf⟩ := solve D Finset.univ L good
    exact ⟨SimpleGraph.Coloring.mk f (fun {a b} e =>
      pf a (Finset.mem_univ a) b (Finset.mem_univ b) e), fun z => mf z (Finset.mem_univ z)⟩

end MathlibExt.GraphTheory.PlanarFiveChoosabilityErdosProblem631Wanted
