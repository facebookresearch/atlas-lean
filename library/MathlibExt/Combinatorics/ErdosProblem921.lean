/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/921.lean` (google-deepmind/formal-conjectures, commit
b82b08faa9006484021c12005ab41287fb2ffb69):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Circumference
import MathlibExt.Combinatorics.SimpleGraph.LongestCycle
import MathlibExt.Combinatorics.SimpleGraph.SignedCycleBalance
import MathlibExt.Combinatorics.SimpleGraph.WeightedVertexCover
import MathlibExt.Topology.Homotopy.AntipodalCover
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd cycles in graphs of prescribed chromatic number

The upper estimate counts the vertices covered by successive independent sets. The examples
for the lower estimate join nearly antipodal points on the boundary of a subdivided cube.
-/

@[expose] public section

open SimpleGraph Finset Filter

namespace MathlibExt.Combinatorics.ErdosProblem921Wanted

/-- For `k ≥ 4`, `f_k(n) ≍ n ^ (1 / (k - 2))`: the two-sided eventually
statement with constants `c₁ c₂`. -/
def conjecture : Prop :=
  ∀ (k : ℕ), 4 ≤ k →
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      (∀ᶠ (n : ℕ) in atTop,
        (∃ (G : SimpleGraph (Fin n)),
          G.chromaticNumber = (k : ℕ∞) ∧
          ∀ l ∈ G.oddCycleLengths, c₁ * (n : ℝ) ^ (1 / ((k : ℝ) - 2)) < (l : ℝ))) ∧
      (∀ᶠ (n : ℕ) in atTop,
        ∀ (G : SimpleGraph (Fin n)),
          G.chromaticNumber = (k : ℕ∞) →
          ∃ l ∈ G.oddCycleLengths, (l : ℝ) ≤ c₂ * (n : ℝ) ^ (1 / ((k : ℝ) - 2)))

private def Covers {V : Type*} (G : SimpleGraph V) (I : Set V) (x : V) : Prop :=
  x ∈ I ∨ ∀ y, G.Adj x y → y ∈ I

private def Covered {V : Type*} (G : SimpleGraph V) (X : Finset V) (d : ℕ) : Prop :=
  ∃ I : Fin d → Set V, (∀ i, G.IsIndepSet (I i)) ∧ ∀ x ∈ X, ∃ i, Covers G (I i) x

private theorem colorOfCover {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : Covered G univ d) : G.Colorable (d + 1) := by
  classical
  obtain ⟨I, hi, hc⟩ := h
  let c (x : V) : Fin (d + 1) := if h : ∃ i, x ∈ I i then h.choose.castSucc else Fin.last d
  have mem {x : V} (hx : ∃ i, x ∈ I i) : x ∈ I hx.choose := hx.choose_spec
  refine ⟨Coloring.mk c fun {x y} hxy he => ?_⟩
  by_cases hx : ∃ i, x ∈ I i <;> by_cases hy : ∃ i, y ∈ I i
  · have e : hx.choose = hy.choose := by simpa [c, hx, hy] using he
    have hI := hi hx.choose
    rw [G.isIndepSet_iff] at hI
    exact hI (mem hx) (e ▸ mem hy) hxy.ne hxy
  · simp [c, hx, hy] at he
  · simpa [c, hx, hy] using he.symm
  · obtain ⟨i, hm | hn⟩ := hc x (mem_univ x)
    · exact hx ⟨i, hm⟩
    · exact hy ⟨i, hn y hxy⟩

private def Near {V : Type*} (G : SimpleGraph V) (x : V) (s : ℕ) (y : V) : Prop :=
  ∃ p : G.Walk x y, p.length ≤ s

private theorem near_step {V : Type*} {G : SimpleGraph V} {x y z : V} {s : ℕ}
    (h : Near G x s y) (e : G.Adj y z) : Near G x (s + 1) z := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.append (.cons e .nil), by simpa using hp⟩

private theorem near_mono {V : Type*} {G : SimpleGraph V} {x y : V} {s t : ℕ}
    (hst : s ≤ t) (h : Near G x s y) : Near G x t y :=
  ⟨h.choose, h.choose_spec.trans hst⟩

private def EvenWalks {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (x : V) (p : G.Walk x x), p.length ≤ L → Even p.length

private theorem exchange {V : Type*} {G : SimpleGraph V} {L s : ℕ} (hw : EvenWalks G L)
    (hs : 2 * s + 3 ≤ L) (x : V) {I : Set V} (hi : G.IsIndepSet I) :
    ∃ J, G.IsIndepSet J ∧ (∀ y, Near G x s y → Covers G J y) ∧
      ∀ y, ¬ Near G x (s + 3) y → Covers G I y → Covers G J y := by
  let E : Set V := {y | ∃ p : G.Walk x y, p.length ≤ s + 1 ∧ Even p.length}
  let F : Set V := {y | y ∈ I ∧ ¬ Near G x (s + 2) y}
  have hind : G.IsIndepSet E := by
    rw [G.isIndepSet_iff]
    rintro a ⟨p, hp, ⟨i, hi⟩⟩ b ⟨q, hq, ⟨j, hj⟩⟩ _ e
    let w := p.append (.cons e q.reverse)
    have he : w.length = p.length + (q.length + 1) := by simp [w]
    obtain ⟨k, hk⟩ := hw x w (by omega)
    omega
  have sep {a b} (ha : a ∈ E) (hb : b ∈ F) : ¬ G.Adj a b :=
    fun e => hb.2 (near_step ⟨ha.choose, ha.choose_spec.1⟩ e)
  refine ⟨E ∪ F, ?_, ?_, ?_⟩
  · rw [G.isIndepSet_iff] at hi hind ⊢
    rintro a (ha | ha) b (hb | hb) hne e
    · exact hind ha hb hne e
    · exact sep ha hb e
    · exact sep hb ha e.symm
    · exact hi ha.1 hb.1 hne e
  · rintro y ⟨p, hp⟩
    by_cases he : Even p.length
    · exact Or.inl (Or.inl ⟨p, by omega, he⟩)
    · refine Or.inr fun z e => Or.inl ⟨p.append (.cons e .nil), ?_, ?_⟩
      · simpa using hp
      · simpa using (Nat.even_add_one.mpr he)
  · rintro y hy (hm | hn)
    · exact Or.inl (Or.inr ⟨hm, fun h => hy (near_mono (by omega) h)⟩)
    · exact Or.inr fun z e => Or.inr ⟨hn z e, fun h => hy (near_step h e.symm)⟩

private noncomputable def ball {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V)
    (s : ℕ) : Finset V := by
  classical exact univ.filter (Near G x s)

private theorem growth {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L R : ℕ}
    (hw : EvenWalks G L) (d : ℕ) (hL : 6 * (d * R) + 3 ≤ L) (X : Finset V)
    (hn : ¬ Covered G X d) : ∃ x, R ^ d ≤ (X ∩ ball G x (3 * (d * R))).card := by
  classical
  induction d generalizing X with
  | zero =>
    have hx : X.Nonempty := by
      by_contra! he
      exact hn ⟨Fin.elim0, (fun i => i.elim0), by simp [he]⟩
    obtain ⟨x, hx⟩ := hx
    refine ⟨x, by simpa using card_pos.mpr (show (X ∩ ball G x 0).Nonempty from
      ⟨x, mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, .intro (.nil : G.Walk x x) (by simp)⟩⟩⟩)⟩
  | succ d ih =>
    -- Take one independent set covering as many vertices of X as possible.
    let A (I : Set V) := X.filter (Covers G I)
    have hP : G.indepFinsets.Nonempty := ⟨∅, by simp [IsIndepSet]⟩
    obtain ⟨I, hI, hmax⟩ := exists_max_image G.indepFinsets (fun I => (A I).card) hP
    have hi := (G.mem_indepFinsets).mp hI
    let D := X \ A I
    have hd : ¬ Covered G D d := by
      rintro ⟨J, hj, hc⟩
      refine hn ⟨Fin.cons (I : Set V) J, ?_, ?_⟩
      · exact Fin.cases hi hj
      · intro x hx
        by_cases h : Covers G (I : Set V) x
        · exact ⟨0, h⟩
        · obtain ⟨i, h'⟩ := hc x (mem_sdiff.mpr ⟨hx, fun h' => h (mem_filter.mp h').2⟩)
          exact ⟨i.succ, h'⟩
    simp only [show (d + 1) * R = d * R + R by ring] at hL ⊢
    obtain ⟨x, hx⟩ := ih (by omega) D hd
    let B (t : ℕ) := ball G x t
    have memB {a t} : a ∈ B t ↔ Near G x t a := by simp [B, ball]
    have step (s : ℕ) (hs : 3 * (d * R) ≤ s) (ht : 2 * s + 3 ≤ L) :
        (X ∩ B s).card + R ^ d ≤ (X ∩ B (s + 3)).card := by
      obtain ⟨J, hj, hnear, hfar⟩ := exchange hw ht x hi
      -- The exchange covers the inner ball without losing any previously covered
      -- vertex outside the larger ball. Maximality bounds the uncovered inner part.
      have hmax' : (A J).card ≤ (A I).card := by
        have hJ : J.toFinset ∈ G.indepFinsets := by simpa using hj
        simpa using hmax J.toFinset hJ
      have sub : (X ∩ B s) ∪ (A I \ B (s + 3)) ⊆ A J := by
        intro y hy
        rcases mem_union.mp hy with h | h
        · obtain ⟨hy, hb⟩ := mem_inter.mp h
          exact mem_filter.mpr ⟨hy, hnear _ (memB.mp hb)⟩
        · obtain ⟨ha, hb⟩ := mem_sdiff.mp h
          obtain ⟨hy, hc⟩ := mem_filter.mp ha
          exact mem_filter.mpr ⟨hy, hfar _ (fun w => hb (memB.mpr w)) hc⟩
      have dis : Disjoint (X ∩ B s) (A I \ B (s + 3)) := disjoint_left.mpr fun _ ha hb =>
        (mem_sdiff.mp hb).2 (memB.mpr (near_mono (by omega) (memB.mp (mem_inter.mp ha).2)))
      have hcard := (card_le_card sub).trans hmax'
      rw [card_union_of_disjoint dis] at hcard
      have hpart := card_sdiff_add_card_inter (A I) (B (s + 3))
      have hdis : Disjoint (A I ∩ B (s + 3)) (D ∩ ball G x (3 * (d * R))) :=
        disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (mem_inter.mp hb).1).2 (mem_inter.mp ha).1
      have hs' : (A I ∩ B (s + 3)) ∪ (D ∩ ball G x (3 * (d * R))) ⊆ X ∩ B (s + 3) := by
        intro y hy
        rcases mem_union.mp hy with h | h
        · obtain ⟨ha, hb⟩ := mem_inter.mp h
          exact mem_inter.mpr ⟨(mem_filter.mp ha).1, hb⟩
        · obtain ⟨ha, hb⟩ := mem_inter.mp h
          exact mem_inter.mpr ⟨(mem_sdiff.mp ha).1, memB.mpr (near_mono (by omega) (memB.mp hb))⟩
      have htot := card_le_card hs'
      rw [card_union_of_disjoint hdis] at htot
      omega
    -- Add R disjoint shells, each paying for the same lower bound from the previous step.
    have sumstep (a : ℕ) (ha : a ≤ R) : R ^ d * a ≤ (X ∩ B (3 * (d * R + a))).card := by
      induction a with
      | zero => simp
      | succ a ih =>
        have h := step (3 * (d * R + a)) (by omega) (by omega)
        specialize ih (by omega)
        rw [Nat.mul_succ]
        rw [show 3 * (d * R + (a + 1)) = 3 * (d * R + a) + 3 by omega]
        exact (Nat.add_le_add_right ih (R ^ d)).trans h
    exact ⟨x, by simpa [pow_succ, B] using sumstep R le_rfl⟩

private theorem evenWalks_of_no_cycle {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (h : ∀ l ∈ G.oddCycleLengths, L + 1 < l) : EvenWalks G L := by
  classical
  intro x p hp
  let S := p.support.toFinset
  have hs : ∀ y ∈ p.support, y ∈ (S : Set V) := by simp [S]
  let q := p.induce (S : Set V) hs
  have hc (y : (S : Set V)) (w : (G.induce (S : Set V)).Walk y y) (hw : w.IsCycle) :
      Even (w.edges.countP fun _ => true) := by
    suffices he : Even w.length by simpa using he
    by_contra ho
    let f := (Embedding.induce (G := G) (S : Set V)).toHom
    have hodd : w.length ∈ G.oddCycleLengths := ⟨⟨f y, w.map f, hw.map Subtype.val_injective,
      by exact Walk.length_map _ _⟩, Nat.not_even_iff_odd.mp ho⟩
    have hlen : w.length ≤ S.card := by simpa using hw.length_le_card
    have hslen : S.card ≤ p.length + 1 := by simpa [S] using p.support.toFinset_card_le
    have := h _ hodd
    omega
  have he := Walk.even_countP_of_forall_isCycle (fun _ => true) hc q
  have hh : Even q.length := by simpa using he
  have eql : q.length = p.length := Walk.length_induce hs
  rwa [eql] at hh

private theorem shortCycle {n d R : ℕ} (G : SimpleGraph (Fin n))
    (hchi : ¬ G.Colorable (d + 1)) (hn : n < R ^ d) :
    ∃ l ∈ G.oddCycleLengths, l ≤ 6 * (d * R) + 4 := by
  by_contra! h
  have hw : EvenWalks G (6 * (d * R) + 3) := evenWalks_of_no_cycle h
  obtain ⟨x, hx⟩ := growth hw d le_rfl univ (fun hc => hchi (colorOfCover hc))
  have hcard := (univ ∩ ball G x (3 * (d * R))).card_le_univ
  simp only [Fintype.card_fin] at hcard
  omega

-- A face, its sign, and its d free coordinates index all boundary grid points.
-- Repeated points on face intersections do not affect the cover or the walk bound.
private abbrev Grid (d m : ℕ) := Fin (d + 1) × Bool × (Fin d → Fin (2 * m + 1))

private def coord {d m : ℕ} (v : Grid d m) : Fin (d + 1) → ℝ :=
  v.1.insertNth (if v.2.1 then (m : ℝ) else -(m : ℝ)) (fun j => (v.2.2 j).val - (m : ℝ))

private theorem saturated {d m : ℕ} (v : Grid d m) : |coord v v.1| = (m : ℝ) := by
  simp [coord, apply_ite abs]

private noncomputable abbrev Sphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

private def coordinates {d : ℕ} (x : Sphere d) : Fin (d + 1) → ℝ := fun i => x.val i

private theorem rad_pos {d : ℕ} (x : Sphere d) : 0 < ‖coordinates x‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have hv : x.val = 0 := by
    ext i
    exact congrFun hz i
  have h := Metric.mem_sphere.mp x.property
  simp [hv] at h

private noncomputable def point {d : ℕ} (m : ℕ) (x : Sphere d) (j : Fin (d + 1)) : ℝ :=
  m * coordinates x j / ‖coordinates x‖

private theorem continuous_point {d m : ℕ} (j : Fin (d + 1)) :
    Continuous (fun x : Sphere d => point m x j) := by
  have h (i : Fin (d + 1)) : Continuous (fun x : Sphere d => coordinates x i) := by
    unfold coordinates
    fun_prop
  exact (continuous_const.mul (h j)).div (continuous_pi h).norm fun x => (rad_pos x).ne'

private theorem point_neg {d m : ℕ} (x : Sphere d) (j) : point m (-x) j = -point m x j := by
  have h : coordinates (-x) = -coordinates x := rfl
  simp [point, h, neg_div]

private theorem point_bound {d m : ℕ} (x : Sphere d) :
    (∀ i, |point m x i| ≤ m) ∧ (∃ i, |point m x i| = m) := by
  have pos := rad_pos x
  have h (i) : |coordinates x i| ≤ ‖coordinates x‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (coordinates x) i
  obtain ⟨i, _, hmax⟩ := exists_max_image univ (fun j => |coordinates x j|) univ_nonempty
  have he : ‖coordinates x‖ = |coordinates x i| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => by
      simpa [Real.norm_eq_abs] using hmax j (mem_univ j)) (h i)
  have hval (j) : |point m x j| = (m : ℝ) * |coordinates x j| / ‖coordinates x‖ := by
    simp [point, abs_div, abs_mul, abs_of_pos pos]
  refine ⟨fun j => ?_, i, ?_⟩
  · rw [hval, div_le_iff₀ pos]
    exact mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _)
  · rw [hval, ← he, mul_div_cancel_right₀ _ pos.ne']

private theorem roundCoord {m : ℕ} {x : ℝ} (h : |x| ≤ m) :
    ∃ q : Fin (2 * m + 1), |x - ((q.val : ℝ) - m)| ≤ 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  let q := ⌊x + m⌋₊
  have h₁ : (q : ℝ) ≤ x + m := Nat.floor_le (by linarith)
  have h₂ : x + m < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₃ : (q : ℝ) ≤ ↑(2 * m : ℕ) := by push_cast; linarith
  have h₄ : q ≤ 2 * m := by exact_mod_cast h₃
  exact ⟨⟨q, by omega⟩, abs_le.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩⟩

private def patch {d m : ℕ} (v : Grid d m) : Set (Sphere d) :=
  {x | ∀ i, |point m x i - coord v i| ≤ 1}

private theorem patch_closed {d m : ℕ} (v : Grid d m) : IsClosed (patch v) := by
  change IsClosed {x | ∀ i, |point m x i - coord v i| ≤ 1}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i =>
    isClosed_le ((continuous_point i).sub continuous_const).abs continuous_const

private theorem patch_cover {d m : ℕ} (x : Sphere d) : ∃ v : Grid d m, x ∈ patch v := by
  obtain ⟨h, i, hi⟩ := point_bound (m := m) x
  choose a ha using fun j : Fin d => roundCoord (h (i.succAbove j))
  let b := decide (0 ≤ point m x i)
  refine ⟨⟨i, b, a⟩, ?_⟩
  intro j
  by_cases hij : j = i
  · subst j
    by_cases hs : 0 ≤ point m x i
    · rw [abs_of_nonneg hs] at hi
      simp [coord, b, hi]
    · rw [abs_of_neg (lt_of_not_ge hs)] at hi
      have hv : point m x i = -(m : ℝ) := by linarith
      have hb : b = false := by simp [b, hs]
      simp [coord, hb, hv]
  · obtain ⟨t, rfl⟩ : ∃ t, i.succAbove t = j := by
      exact Fin.exists_succAbove_eq_iff.mpr hij
    simpa [coord] using ha t

private def cubeGraph {V : Type*} {d m : ℕ} (f : V → Grid d m) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∀ i, |coord (f x) i + coord (f y) i| ≤ 2
  symm := ⟨fun x y h => ⟨h.1.symm, fun i => by simpa [add_comm] using h.2 i⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem notColorCube {V : Type*} [Finite V] {d m : ℕ} (hm : 2 ≤ m)
    {f : V → Grid d m} (hf : Function.Surjective f) : ¬ (cubeGraph f).Colorable (d + 1) := by
  classical
  rintro ⟨c⟩
  -- Collect the closed patches of each color. An antipodal pair in their union
  -- yields two same-colored grid vertices with coordinate sums of absolute value ≤ 2.
  let A (j : Fin (d + 1)) : Set (Sphere d) := ⋃ v : {v : V // c v = j}, patch (f v.val)
  have closed (j) : IsClosed (A j) := isClosed_iUnion_of_finite fun v => patch_closed (f v.val)
  have cover : ⋃ j, A j = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨v, hv⟩ := patch_cover (m := m) x
    obtain ⟨u, rfl⟩ := hf v
    exact Set.mem_iUnion.mpr ⟨c u, Set.mem_iUnion.mpr ⟨⟨u, rfl⟩, hv⟩⟩
  obtain ⟨j, x, hx, hn⟩ :=
    MathlibExt.Topology.Homotopy.AntipodalCover.exists_antipodal_mem_of_isClosed_cover
      A closed cover
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hx
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hn
  have adj (i) : |coord (f u.val) i + coord (f v.val) i| ≤ 2 := by
    obtain ⟨hu₁, hu₂⟩ := abs_le.mp (hu i)
    have hh := hv i
    rw [point_neg] at hh
    obtain ⟨hv₁, hv₂⟩ := abs_le.mp hh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ne : u.val ≠ v.val := by
    intro e
    have hh := adj (f u.val).1
    rw [← e, ← two_mul, abs_mul, saturated] at hh
    norm_num at hh
    omega
  exact c.valid (show (cubeGraph f).Adj u.val v.val from ⟨ne, adj⟩)
    (u.property.trans v.property.symm)

private theorem colorCube {V : Type*} {d m : ℕ} (hm : 5 ≤ m) (f : V → Grid d m) :
    (cubeGraph f).Colorable (d + 2) := by
  classical
  let P (x : V) (j : Fin (d + 1)) := (m : ℝ) / 2 ≤ coord (f x) j
  let c (x : V) : Fin (d + 2) := if h : ∃ i, P x i then h.choose.castSucc else Fin.last _
  refine ⟨Coloring.mk c fun {x y} (hxy : (cubeGraph f).Adj x y) he => ?_⟩
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hx : ∃ i, P x i <;> by_cases hy : ∃ i, P y i
  · have e : hx.choose = hy.choose := by simpa [c, hx, hy] using he
    have h₁ : (m : ℝ) / 2 ≤ coord (f x) hx.choose := hx.choose_spec
    have h₂ : (m : ℝ) / 2 ≤ coord (f y) hx.choose := e ▸ hy.choose_spec
    linarith [(abs_le.mp (hxy.2 hx.choose)).2]
  · simp [c, hx, hy] at he
  · have h := he.symm
    simp [c, hx, hy] at h
  · let j := (f x).1
    have hx' : coord (f x) j < (m : ℝ) / 2 := lt_of_not_ge fun h => hx ⟨j, h⟩
    have hy' : coord (f y) j < (m : ℝ) / 2 := lt_of_not_ge fun h => hy ⟨j, h⟩
    have he := saturated (f x)
    change |coord (f x) j| = (m : ℝ) at he
    rcases le_total 0 (coord (f x) j) with hn | hn
    · rw [abs_of_nonneg hn] at he
      linarith
    · rw [abs_of_nonpos hn] at he
      linarith [(abs_le.mp (hxy.2 j)).1]

private theorem walk_drift {V : Type*} {d m : ℕ} (f : V → Grid d m) {x y : V}
    (p : (cubeGraph f).Walk x y) (i : Fin (d + 1)) :
    |coord (f x) i - (-1 : ℝ) ^ p.length * coord (f y) i| ≤ 2 * (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    rw [Walk.length_cons, pow_succ, Nat.cast_add, Nat.cast_one]
    calc
      _ = |(coord (f a) i + coord (f b) i) -
          (coord (f b) i - (-1 : ℝ) ^ p.length * coord (f c) i)| := by
        congr 1
        ring
      _ ≤ |coord (f a) i + coord (f b) i| + |coord (f b) i - (-1 : ℝ) ^ p.length * coord (f c) i| :=
        abs_sub _ _
      _ ≤ _ := by linarith [e.2 i]

private theorem cubeWitness {d m n : ℕ} (hm : 5 ≤ m) (hn : 2 * (d + 1) * (2 * m + 1) ^ d ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.chromaticNumber = ((d + 2 : ℕ) : ℕ∞) ∧
      ∀ l ∈ G.oddCycleLengths, m ≤ l := by
  classical
  have hcard : Fintype.card (Grid d m) ≤ n := by
    simpa [Grid, Fintype.card_fun, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using hn
  let e := (Fintype.equivFin (Grid d m)).toEmbedding.trans (Fin.castLEEmb hcard)
  let f : Fin n → Grid d m := Function.invFun e
  have hf : Function.Surjective f := Function.invFun_surjective e.injective
  refine ⟨cubeGraph f, ?_, ?_⟩
  · rw [show ((d + 2 : ℕ) : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) + 1 by push_cast; ring]
    exact chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨colorCube hm f, notColorCube (by omega) hf⟩
  · rintro l ⟨⟨x, w, _, rfl⟩, ho⟩
    have h := walk_drift f w (f x).1
    rw [ho.neg_one_pow, neg_one_mul, sub_neg_eq_add, ← two_mul, abs_mul, saturated] at h
    norm_num at h
    exact h

private theorem gridSize {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    2 * (d + 1) * (2 * m + 1) ^ d ≤ (6 * (d + 1) * m) ^ d := by
  have hb : 2 * (d + 1) ≤ (2 * (d + 1)) ^ d := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 * (d + 1) by omega) hd
  calc
    _ ≤ (2 * (d + 1)) ^ d * (2 * m + 1) ^ d := Nat.mul_le_mul_right _ hb
    _ = (2 * (d + 1) * (2 * m + 1)) ^ d := (mul_pow _ _ _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_left _ d
      calc
        _ ≤ 2 * (d + 1) * (3 * m) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring

/--
Resolved true: Holds. erdosproblems.com/921 records that Kierstead-Szemeredi-Trotter (1984)
proved f_k(n) is Theta(n^{1/(k-2)}) for all k>=4. The encoding gives both bounds as eventual
statements with constants: some k-chromatic n-vertex graph with all odd cycles longer than c1
n^{1/(k-2)}, and every k-chromatic n-vertex graph has an odd cycle of length <= c2 n^{1/(k-2)}.
That is equivalent to f_k(n) asymp n^{1/(k-2)} up to constants (chi=k>=4 forces an odd cycle).
Identical to upstream, which links a Lean proof. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: Erdos Problems #921,
https://www.erdosproblems.com/921; H. A. Kierstead, E. Szemeredi, W. T. Trotter, On coloring
graphs with locally small chromatic number, Combinatorica 4 (1984) 183-185,
https://www.erdosproblems.com/latex/921; formal-conjectures erdos_921,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/921.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem921`.
-/
public theorem conjecture_holds : conjecture := by
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  have hd : 1 ≤ d := by omega
  let A := 6 * (d + 1)
  have ha : (0 : ℝ) < A := by dsimp [A]; positivity
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hcast : (((d + 2 : ℕ) : ℝ) - 2) = d := by push_cast; ring
  rw [hcast]
  refine ⟨1 / (2 * A), 12 * d + 4, by positivity, by positivity, ?_⟩
  apply Filter.eventually_and.mp
  filter_upwards [Filter.eventually_ge_atTop ((10 * A) ^ d)] with n hn
  let z := (n : ℝ) ^ (1 / (d : ℝ))
  have hz : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpow : z ^ d = n := by
    unfold z
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      div_mul_cancel₀ _ hd'.ne', Real.rpow_one]
  have hzlarge : 10 * (A : ℝ) ≤ z := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h hz (show d ≠ 0 by omega)
    rw [hpow] at h'
    exact (not_lt_of_ge (show (10 * (A : ℝ)) ^ d ≤ n by exact_mod_cast hn)) h'
  have ha1 : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by dsimp [A]; omega)
  let m := ⌊z / A⌋₊
  have hm₁ : (m : ℝ) * A ≤ z :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hz ha.le))
  have hm₂ : z / A < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hquot : 10 ≤ z / A := (le_div_iff₀ ha).mpr hzlarge
  have hm : 5 ≤ m := by exact_mod_cast (show (5 : ℝ) ≤ m by linarith)
  have hsize : (A * m) ^ d ≤ n := by
    have h' := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ) * A) hm₁ d
    rw [hpow, mul_comm (m : ℝ)] at h'
    exact_mod_cast h'
  constructor
  · obtain ⟨G, hχ, hl⟩ := cubeWitness hm ((gridSize hd (by omega)).trans hsize)
    refine ⟨G, hχ, fun l h => ?_⟩
    have hml : (m : ℝ) ≤ l := by exact_mod_cast hl l h
    change 1 / (2 * (A : ℝ)) * z < l
    rw [show 1 / (2 * (A : ℝ)) * z = z / A / 2 by field_simp]
    linarith
  · intro G hχ
    let R := ⌊z⌋₊ + 1
    have hR : n < R ^ d := by
      have h' : z < (R : ℝ) := by simpa [R] using Nat.lt_floor_add_one z
      have hh := pow_lt_pow_left₀ h' hz (show d ≠ 0 by omega)
      rw [hpow] at hh
      exact_mod_cast hh
    have hh : G.chromaticNumber = ((d + 1 : ℕ) : ℕ∞) + 1 := by
      rw [hχ]
      push_cast
      ring
    obtain ⟨l, hl, hlen⟩ := shortCycle G
      (chromaticNumber_eq_iff_colorable_not_colorable.mp hh).2 hR
    refine ⟨l, hl, ?_⟩
    have hr : (R : ℝ) ≤ z + 1 := by simpa [R] using add_le_add_right (Nat.floor_le hz) 1
    have hlen' : (l : ℝ) ≤ 6 * ((d : ℝ) * R) + 4 := by exact_mod_cast hlen
    change (l : ℝ) ≤ (12 * d + 4) * z
    have hz1 : 1 ≤ z := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hr hd'.le, mul_nonneg hd'.le (sub_nonneg.mpr hz1)]

end MathlibExt.Combinatorics.ErdosProblem921Wanted
