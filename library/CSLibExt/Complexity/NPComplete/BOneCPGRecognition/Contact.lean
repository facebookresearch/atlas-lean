/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BOneCPGRecognitionDefs
import Mathlib.Tactic.FinCases

/-!
# Contact systems of paths on a grid

A `ContactSystem G` records the contacts of a family of interiorly disjoint grid paths that
represents the graph `G`: each path has two ends; at most four paths meet at a grid point, at most
one of them passes through it, and none does if four meet there.

* `ContactSystem.ofPaths`: the contact system of a family of paths with at most one bend.
* `ContactSystem.endCount`: the number of ends of a path that lie on other paths of a given set.
* `ContactSystem.one_le_endCount_add_endCount`: two touching paths spend an end on each other.
* `ContactSystem.five_le_endCount`: if four paths touch pairwise and one of them spends no end on
  the others, then the others spend at least five ends on the four paths.
* `ContactSystem.sum_endCount_le_two`: a path spends at most two ends in total on sets of paths that
  do not touch each other.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction

open CliqueBOneVPG (BendPath legPoints pathPoints)
open PartitionIntoCliquesBZeroCPG (double)

/- The combinatorial data of a contact representation of `G`: the grid points of each path, its two
ends, and how many paths can meet at a point. -/
structure ContactSystem {V : Type*} (G : SimpleGraph V) where
  /- The path of the vertex contains the point. -/
  On : V → ℕ × ℕ → Prop
  /- The first end of a path. -/
  fst : V → ℕ × ℕ
  /- The second end of a path. -/
  snd : V → ℕ × ℕ
  /- Distinct vertices are adjacent exactly when their paths have a common point. -/
  adj_iff : ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ ∃ p, On u p ∧ On v p)
  /- At most one path passes through a point. -/
  two : ∀ ⦃u v p⦄, u ≠ v → On u p → On v p → (p = fst u ∨ p = snd u) ∨ (p = fst v ∨ p = snd v)
  /- Four paths that meet at a point all end there. -/
  four : ∀ ⦃a b c d p⦄, [a, b, c, d].Nodup → On a p → On b p → On c p → On d p →
    p = fst a ∨ p = snd a
  /- Five paths never meet at a point. -/
  five : ∀ ⦃a b c d e p⦄, [a, b, c, d, e].Nodup → On a p → On b p → On c p → On d p → ¬On e p

/-! ### Contact systems of paths with at most one bend -/

/- The grid edge at `p` in direction `d` (right, left, up, down) belongs to the path `P`: the
midpoint of that edge, on the refined grid, is an interior point of `P`. -/
private def Leaves (P : BendPath) (p : ℕ × ℕ) (d : Fin 4) : Prop :=
  match d with
  | 0 => (2 * p.1 + 1, 2 * p.2) ∈ interiorPoints P
  | 1 => 1 ≤ p.1 ∧ (2 * p.1 - 1, 2 * p.2) ∈ interiorPoints P
  | 2 => (2 * p.1, 2 * p.2 + 1) ∈ interiorPoints P
  | 3 => 1 ≤ p.2 ∧ (2 * p.1, 2 * p.2 - 1) ∈ interiorPoints P

/- As `Leaves`, for a single leg from `q` to `r`. -/
private def LegLeaves (q r p : ℕ × ℕ) (d : Fin 4) : Prop :=
  match d with
  | 0 => (2 * p.1 + 1, 2 * p.2) ∈ legPoints (double q) (double r)
  | 1 => 1 ≤ p.1 ∧ (2 * p.1 - 1, 2 * p.2) ∈ legPoints (double q) (double r)
  | 2 => (2 * p.1, 2 * p.2 + 1) ∈ legPoints (double q) (double r)
  | 3 => 1 ≤ p.2 ∧ (2 * p.1, 2 * p.2 - 1) ∈ legPoints (double q) (double r)

/- The direction `d` at `p` points towards `r`. -/
private def Towards (p r : ℕ × ℕ) (d : Fin 4) : Prop :=
  match d with
  | 0 => p.1 < r.1
  | 1 => r.1 < p.1
  | 2 => p.2 < r.2
  | 3 => r.2 < p.2

private theorem leaves_of_legLeaves {P : BendPath} {p : ℕ × ℕ} {d : Fin 4}
    (h : LegLeaves P.1 P.2.1 p d ∨ LegLeaves P.2.1 P.2.2 p d) : Leaves P p d := by
  have hodd : ∀ m : ℕ, 2 * p.1 + 1 ≠ 2 * m ∧ 2 * p.2 + 1 ≠ 2 * m ∧ (1 ≤ p.1 → 2 * p.1 - 1 ≠ 2 * m) ∧
      (1 ≤ p.2 → 2 * p.2 - 1 ≠ 2 * m) := by
    omega
  fin_cases d
  · exact ⟨h, by simp [double, hodd]⟩
  · refine ⟨h.elim And.left And.left, h.imp And.right And.right, ?_⟩
    have := h.elim And.left And.left
    simp [double, hodd, this]
  · exact ⟨h, by simp [double, hodd]⟩
  · refine ⟨h.elim And.left And.left, h.imp And.right And.right, ?_⟩
    have := h.elim And.left And.left
    simp [double, hodd, this]

private theorem legLeaves_symm {q r p : ℕ × ℕ} {d : Fin 4} (h : LegLeaves q r p d) :
    LegLeaves r q p d := by
  have key : ∀ z, z ∈ legPoints (double q) (double r) → z ∈ legPoints (double r) (double q) := by
    intro z hz
    simpa only [legPoints, Set.mem_ofPred_eq, min_comm, max_comm] using hz
  fin_cases d
  · exact key _ h
  · exact ⟨h.1, key _ h.2⟩
  · exact key _ h
  · exact ⟨h.1, key _ h.2⟩

private theorem exists_legLeaves {q r p : ℕ × ℕ} (hqr : q.1 = r.1 ∨ q.2 = r.2)
    (hp : p ∈ legPoints q r) (h : p ≠ r) : ∃ d, LegLeaves q r p d ∧ Towards p r d := by
  obtain ⟨qx, qy⟩ := q
  obtain ⟨rx, ry⟩ := r
  obtain ⟨x, y⟩ := p
  simp only [legPoints, Set.mem_ofPred_eq] at hp hqr
  have hne : x ≠ rx ∨ y ≠ ry := by
    by_contra! h'
    exact h (Prod.ext h'.1 h'.2)
  have hcase : (x < rx ∧ y = ry ∧ qy = ry) ∨ (rx < x ∧ y = ry ∧ qy = ry) ∨
      (y < ry ∧ x = rx ∧ qx = rx) ∨ (ry < y ∧ x = rx ∧ qx = rx) := by
    omega
  rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨0, ?_, h1⟩
    simp only [LegLeaves, legPoints, double, Set.mem_ofPred_eq]
    omega
  · refine ⟨1, ?_, h1⟩
    simp only [LegLeaves, legPoints, double, Set.mem_ofPred_eq]
    omega
  · refine ⟨2, ?_, h1⟩
    simp only [LegLeaves, legPoints, double, Set.mem_ofPred_eq]
    omega
  · refine ⟨3, ?_, h1⟩
    simp only [LegLeaves, legPoints, double, Set.mem_ofPred_eq]
    omega

private theorem legPoints_comm (q r : ℕ × ℕ) : legPoints q r = legPoints r q := by
  ext z
  simp only [legPoints, Set.mem_ofPred_eq, min_comm, max_comm]

private theorem ne_of_towards {q r p : ℕ × ℕ} (hp : p ∈ legPoints q r) {d e : Fin 4}
    (hd : Towards p q d) (he : Towards p r e) : d ≠ e := by
  rintro rfl
  simp only [legPoints, Set.mem_ofPred_eq] at hp
  fin_cases d <;> simp only [Towards] at hd he <;> omega

/- Both legs of a path with at most one bend are parallel to an axis. -/
private theorem aligned {P : BendPath} (hP : IsOneBendPath P) :
    (P.1.1 = P.2.1.1 ∨ P.1.2 = P.2.1.2) ∧ (P.2.1.1 = P.2.2.1 ∨ P.2.1.2 = P.2.2.2) := by
  rcases hP.2 with h | h
  · exact ⟨Or.inr h.1, Or.inl h.2⟩
  · exact ⟨Or.inl h.1, Or.inr h.2⟩

private theorem exists_two_leaves {P : BendPath} (hP : IsOneBendPath P) {p : ℕ × ℕ}
    (hp : p ∈ pathPoints P) (ha : p ≠ P.1) (hb : p ≠ P.2.2) :
    ∃ d e, d ≠ e ∧ Leaves P p d ∧ Leaves P p e := by
  obtain ⟨h1, h2⟩ := aligned hP
  by_cases hc : p = P.2.1
  · subst hc
    obtain ⟨d, hd, hd'⟩ := exists_legLeaves (q := P.2.1) (r := P.1)
      (h1.imp Eq.symm Eq.symm) (by simp [legPoints]) ha
    obtain ⟨e, he, he'⟩ := exists_legLeaves h2 (p := P.2.1) (by simp [legPoints]) hb
    refine ⟨d, e, ?_, leaves_of_legLeaves (Or.inl (legLeaves_symm hd)),
      leaves_of_legLeaves (Or.inr he)⟩
    rintro rfl
    rcases hP.2 with h | h <;> fin_cases d <;> simp only [Towards] at hd' he' <;> omega
  · rcases hp with hp | hp
    · obtain ⟨d, hd, hd'⟩ := exists_legLeaves (q := P.2.1) (r := P.1)
        (h1.imp Eq.symm Eq.symm) (legPoints_comm P.1 P.2.1 ▸ hp) ha
      obtain ⟨e, he, he'⟩ := exists_legLeaves h1 hp hc
      exact ⟨d, e, ne_of_towards hp hd' he', leaves_of_legLeaves (Or.inl (legLeaves_symm hd)),
        leaves_of_legLeaves (Or.inl he)⟩
    · obtain ⟨d, hd, hd'⟩ := exists_legLeaves (q := P.2.2) (r := P.2.1)
        (h2.imp Eq.symm Eq.symm) (legPoints_comm P.2.1 P.2.2 ▸ hp) hc
      obtain ⟨e, he, he'⟩ := exists_legLeaves h2 hp hb
      exact ⟨d, e, ne_of_towards hp hd' he', leaves_of_legLeaves (Or.inr (legLeaves_symm hd)),
        leaves_of_legLeaves (Or.inr he)⟩

private theorem exists_leaves {P : BendPath} (hP : IsOneBendPath P) {p : ℕ × ℕ}
    (hp : p ∈ pathPoints P) : ∃ d, Leaves P p d := by
  obtain ⟨h1, h2⟩ := aligned hP
  by_cases ha : p = P.1
  · subst ha
    by_cases hc : P.1 = P.2.1
    · have hb : P.2.1 ≠ P.2.2 := hc ▸ hP.1
      obtain ⟨e, he, -⟩ := exists_legLeaves h2 (p := P.2.1) (by simp [legPoints]) hb
      exact ⟨e, leaves_of_legLeaves (Or.inr (hc ▸ he))⟩
    · obtain ⟨e, he, -⟩ := exists_legLeaves h1 (p := P.1) (by simp [legPoints]) hc
      exact ⟨e, leaves_of_legLeaves (Or.inl he)⟩
  · by_cases hb : p = P.2.2
    · subst hb
      by_cases hc : P.2.2 = P.2.1
      · obtain ⟨e, he, -⟩ := exists_legLeaves (q := P.2.1) (r := P.1) (p := P.2.1)
          (h1.imp Eq.symm Eq.symm) (by simp [legPoints]) (hc ▸ ha)
        exact ⟨e, leaves_of_legLeaves (Or.inl (legLeaves_symm (hc ▸ he)))⟩
      · obtain ⟨e, he, -⟩ := exists_legLeaves (q := P.2.2) (r := P.2.1) (p := P.2.2)
          (h2.imp Eq.symm Eq.symm) (by simp [legPoints]) hc
        exact ⟨e, leaves_of_legLeaves (Or.inr (legLeaves_symm he))⟩
    · obtain ⟨d, -, -, hd, -⟩ := exists_two_leaves hP hp ha hb
      exact ⟨d, hd⟩

private theorem not_leaves_of_disjoint {P Q : BendPath}
    (h : interiorPoints P ∩ interiorPoints Q = ∅) {p : ℕ × ℕ} {d e : Fin 4} (hd : Leaves P p d)
    (he : Leaves Q p e) : d ≠ e := by
  rintro rfl
  have key : ∀ z, z ∈ interiorPoints P → z ∉ interiorPoints Q := fun z hz hz' =>
    (Set.ext_iff.mp h z).mp ⟨hz, hz'⟩
  fin_cases d
  · exact key _ hd he
  · exact key _ hd.2 he.2
  · exact key _ hd he
  · exact key _ hd.2 he.2

private theorem no_five : ∀ a b c d e : Fin 4, a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d →
    b ≠ e → c ≠ d → c ≠ e → d ≠ e → False := by
  intro a b c d e
  simp only [Fin.ne_iff_vne]
  omega

/- The contact system of a family of grid paths with at most one bend that represents `G`. -/
def ContactSystem.ofPaths {n : ℕ} {G : SimpleGraph (Fin n)} (P : Fin n → BendPath)
    (hP : ∀ v, IsOneBendPath (P v))
    (hdis : ∀ u v, u ≠ v → interiorPoints (P u) ∩ interiorPoints (P v) = ∅)
    (hadj : ∀ u v, u ≠ v → (G.Adj u v ↔ (pathPoints (P u) ∩ pathPoints (P v)).Nonempty)) :
    ContactSystem G where
  On v p := p ∈ pathPoints (P v)
  fst v := (P v).1
  snd v := (P v).2.2
  adj_iff u v huv := hadj u v huv
  two u v p huv hu hv := by
    by_contra! h
    have key : ∀ w, p ∈ pathPoints (P w) → p ≠ (P w).1 → p ≠ (P w).2.2 →
        double p ∈ interiorPoints (P w) := by
      intro w hw h1 h2
      have hd : ∀ {q r : ℕ × ℕ}, p ∈ legPoints q r →
          double p ∈ legPoints (double q) (double r) := by
        intro q r h
        simp only [legPoints, double, Set.mem_ofPred_eq] at h ⊢
        omega
      have hi : ∀ {q : ℕ × ℕ}, double p = double q → p = q := by
        intro q h
        simp only [double, Prod.mk.injEq] at h
        exact Prod.ext (by omega) (by omega)
      refine ⟨hw.imp hd hd, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => h1 (hi h), fun h => h2 (hi h)⟩
    exact (Set.ext_iff.mp (hdis u v huv) _).mp
      ⟨key u hu h.1.1 h.1.2, key v hv h.2.1 h.2.2⟩
  four a b c d p hn ha hb hc hd := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    by_contra! h
    obtain ⟨i, j, hij, hi, hj⟩ := exists_two_leaves (hP a) ha h.1 h.2
    obtain ⟨k, hk⟩ := exists_leaves (hP b) hb
    obtain ⟨l, hl⟩ := exists_leaves (hP c) hc
    obtain ⟨m, hm⟩ := exists_leaves (hP d) hd
    exact no_five i j k l m hij (not_leaves_of_disjoint (hdis a b hn.1.1) hi hk)
      (not_leaves_of_disjoint (hdis a c hn.1.2.1) hi hl)
      (not_leaves_of_disjoint (hdis a d hn.1.2.2) hi hm)
      (not_leaves_of_disjoint (hdis a b hn.1.1) hj hk)
      (not_leaves_of_disjoint (hdis a c hn.1.2.1) hj hl)
      (not_leaves_of_disjoint (hdis a d hn.1.2.2) hj hm)
      (not_leaves_of_disjoint (hdis b c hn.2.1.1) hk hl)
      (not_leaves_of_disjoint (hdis b d hn.2.1.2) hk hm)
      (not_leaves_of_disjoint (hdis c d hn.2.2.1) hl hm)
  five a b c d e p hn ha hb hc hd he := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨i, hi⟩ := exists_leaves (hP a) ha
    obtain ⟨k, hk⟩ := exists_leaves (hP b) hb
    obtain ⟨l, hl⟩ := exists_leaves (hP c) hc
    obtain ⟨m, hm⟩ := exists_leaves (hP d) hd
    obtain ⟨o, ho⟩ := exists_leaves (hP e) he
    exact no_five i k l m o (not_leaves_of_disjoint (hdis a b hn.1.1) hi hk)
      (not_leaves_of_disjoint (hdis a c hn.1.2.1) hi hl)
      (not_leaves_of_disjoint (hdis a d hn.1.2.2.1) hi hm)
      (not_leaves_of_disjoint (hdis a e hn.1.2.2.2) hi ho)
      (not_leaves_of_disjoint (hdis b c hn.2.1.1) hk hl)
      (not_leaves_of_disjoint (hdis b d hn.2.1.2.1) hk hm)
      (not_leaves_of_disjoint (hdis b e hn.2.1.2.2) hk ho)
      (not_leaves_of_disjoint (hdis c d hn.2.2.1.1) hl hm)
      (not_leaves_of_disjoint (hdis c e hn.2.2.1.2) hl ho)
      (not_leaves_of_disjoint (hdis d e hn.2.2.2.1) hm ho)

namespace ContactSystem

variable {V : Type*} {G : SimpleGraph V} (S : ContactSystem G)

/- The point `z` of the path of `v` lies on the path of another vertex of `A`. -/
def Meets (A : Set V) (v : V) (z : ℕ × ℕ) : Prop :=
  ∃ u ∈ A, u ≠ v ∧ S.On u z

open Classical in
/- The number of ends of the path of `v` that lie on the path of another vertex of `A`. -/
noncomputable def endCount (A : Set V) (v : V) : ℕ :=
  (if S.Meets A v (S.fst v) then 1 else 0) + (if S.Meets A v (S.snd v) then 1 else 0)

theorem endCount_le_two (A : Set V) (v : V) : S.endCount A v ≤ 2 := by
  unfold endCount
  split_ifs <;> omega

private theorem one_le_endCount {A : Set V} {v : V} {z : ℕ × ℕ} (hz : z = S.fst v ∨ z = S.snd v)
    (hm : S.Meets A v z) : 1 ≤ S.endCount A v := by
  unfold endCount
  rcases hz with rfl | rfl <;> rw [ite_eq_left hm] <;> omega

theorem endCount_mono {A B : Set V} {v : V} (h : ∀ u ∈ A, u ≠ v → u ∈ B) :
    S.endCount A v ≤ S.endCount B v := by
  have key : ∀ z, S.Meets A v z → S.Meets B v z := fun z ⟨u, hu, hne, h'⟩ =>
    ⟨u, h u hu hne, hne, h'⟩
  unfold endCount
  have h1 := key (S.fst v)
  have h2 := key (S.snd v)
  split_ifs <;> first | omega | tauto

/- Two touching paths spend an end on each other. -/
theorem one_le_endCount_add_endCount {A B : Set V} {u v : V} (h : G.Adj u v) (hv : v ∈ A)
    (hu : u ∈ B) : 1 ≤ S.endCount A u + S.endCount B v := by
  obtain ⟨p, hp, hq⟩ := (S.adj_iff h.ne).mp h
  rcases S.two h.ne hp hq with hz | hz
  · have := S.one_le_endCount hz ⟨v, hv, h.ne', hq⟩
    omega
  · have := S.one_le_endCount hz ⟨u, hu, h.ne, hp⟩
    omega

/- If `v` spends at most one end on `A`, then two ends of `v` on other paths of `A` are equal. -/
private theorem eq_of_endCount_le_one {A : Set V} {v : V} (h : S.endCount A v ≤ 1) {z w : ℕ × ℕ}
    (hz : z = S.fst v ∨ z = S.snd v) (hw : w = S.fst v ∨ w = S.snd v) (hzm : S.Meets A v z)
    (hwm : S.Meets A v w) : z = w := by
  unfold endCount at h
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> try rfl
  all_goals rw [ite_eq_left hzm, ite_eq_left hwm] at h; omega

private theorem false_of_endCount_le_one {A : Set V} {a b c d : V} (hn : [a, b, c, d].Nodup)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d)
    (hcd : G.Adj c d) (haA : a ∈ A) (hbA : b ∈ A) (hcA : c ∈ A) (hdA : d ∈ A)
    (ha : S.endCount A a = 0) (hc : S.endCount A c ≤ 1) (hd : S.endCount A d ≤ 1) : False := by
  -- no end of `a` lies on another path of `A`
  have hza : ∀ {u z}, u ∈ A → u ≠ a → S.On a z → S.On u z → z = S.fst u ∨ z = S.snd u := by
    intro u z hu hne h1 h2
    refine (S.two hne h2 h1).resolve_right fun h3 => ?_
    have := S.one_le_endCount h3 ⟨u, hu, hne, h2⟩
    omega
  obtain ⟨pb, hb1, hb2⟩ := (S.adj_iff hab.ne).mp hab
  obtain ⟨pc, hc1, hc2⟩ := (S.adj_iff hac.ne).mp hac
  obtain ⟨pd, hd1, hd2⟩ := (S.adj_iff had.ne).mp had
  have eb := hza hbA hab.ne' hb1 hb2
  have ec := hza hcA hac.ne' hc1 hc2
  have ed := hza hdA had.ne' hd1 hd2
  have uc : ∀ {z}, (z = S.fst c ∨ z = S.snd c) → S.Meets A c z → z = pc := fun hz hm =>
    S.eq_of_endCount_le_one hc hz ec hm ⟨a, haA, hac.ne, hc1⟩
  have ud : ∀ {z}, (z = S.fst d ∨ z = S.snd d) → S.Meets A d z → z = pd := fun hz hm =>
    S.eq_of_endCount_le_one hd hz ed hm ⟨a, haA, had.ne, hd1⟩
  -- the ends of `c` and `d` on `a` coincide
  have hpcd : pc = pd ∧ S.On c pc ∧ S.On d pc := by
    obtain ⟨q, hq1, hq2⟩ := (S.adj_iff hcd.ne).mp hcd
    rcases S.two hcd.ne hq1 hq2 with h | h
    · obtain rfl := uc h ⟨d, hdA, hcd.ne', hq2⟩
      exact ⟨ud (hza hdA had.ne' hc1 hq2) ⟨a, haA, had.ne, hc1⟩, hc2, hq2⟩
    · obtain rfl := ud h ⟨c, hcA, hcd.ne, hq1⟩
      obtain rfl := uc (hza hcA hac.ne' hd1 hq1) ⟨a, haA, hac.ne, hd1⟩
      exact ⟨rfl, hq1, hq2⟩
  obtain ⟨rfl, -, hdp⟩ := hpcd
  -- so `b` misses that point
  have hbp : ¬S.On b pc := fun h => by
    have := S.one_le_endCount (S.four hn hc1 h hc2 hdp) ⟨c, hcA, hac.ne', hc2⟩
    omega
  obtain ⟨r, hr1, hr2⟩ := (S.adj_iff hbc.ne).mp hbc
  obtain ⟨s, hs1, hs2⟩ := (S.adj_iff hbd.ne).mp hbd
  have hrc : ¬(r = S.fst c ∨ r = S.snd c) := fun h => hbp (uc h ⟨b, hbA, hbc.ne, hr1⟩ ▸ hr1)
  have hsd : ¬(s = S.fst d ∨ s = S.snd d) := fun h => hbp (ud h ⟨b, hbA, hbd.ne, hs1⟩ ▸ hs1)
  have er := (S.two hbc.ne hr1 hr2).resolve_right hrc
  have es := (S.two hbd.ne hs1 hs2).resolve_right hsd
  -- two of the three ends of `b` coincide
  have hrs : r ≠ s := by
    rintro rfl
    exact (S.two hcd.ne hr2 hs2).elim hrc hsd
  have hrp : r ≠ pb := by
    rintro rfl
    exact hrc (hza hcA hac.ne' hb1 hr2)
  have hsp : s ≠ pb := by
    rintro rfl
    exact hsd (hza hdA had.ne' hb1 hs2)
  rcases eb with rfl | rfl <;> rcases er with rfl | rfl <;> rcases es with rfl | rfl <;>
    first | exact hrs rfl | exact hrp rfl | exact hsp rfl

/- If four paths touch pairwise and the first spends no end on the others, then the other three
spend at least five ends on the four paths. -/
theorem five_le_endCount {A : Set V} {a b c d : V} (hn : [a, b, c, d].Nodup)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d)
    (hcd : G.Adj c d) (haA : a ∈ A) (hbA : b ∈ A) (hcA : c ∈ A) (hdA : d ∈ A)
    (ha : S.endCount A a = 0) :
    5 ≤ S.endCount A b + S.endCount A c + S.endCount A d := by
  have h1 := S.one_le_endCount_add_endCount (A := A) (B := A) hab hbA haA
  have h2 := S.one_le_endCount_add_endCount (A := A) (B := A) hac hcA haA
  have h3 := S.one_le_endCount_add_endCount (A := A) (B := A) had hdA haA
  have b2 := S.endCount_le_two A b
  have c2 := S.endCount_le_two A c
  have d2 := S.endCount_le_two A d
  by_contra! h
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := hn'
  have hcases : (S.endCount A c ≤ 1 ∧ S.endCount A d ≤ 1) ∨
      (S.endCount A b ≤ 1 ∧ S.endCount A d ≤ 1) ∨ (S.endCount A b ≤ 1 ∧ S.endCount A c ≤ 1) := by
    omega
  rcases hcases with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
  · exact S.false_of_endCount_le_one hn hab hac had hbc hbd hcd haA hbA hcA hdA ha x y
  · exact S.false_of_endCount_le_one (b := c) (c := b) (d := d) (by simp; tauto) hac hab had
      hbc.symm hcd hbd haA hcA hbA hdA ha x y
  · exact S.false_of_endCount_le_one (b := d) (c := b) (d := c) (by simp; tauto) had hab hac
      hbd.symm hcd.symm hbc haA hdA hbA hcA ha x y

/- A path spends at most two ends in total on sets of vertices with no edges between them. -/
theorem sum_endCount_le_two {v : V} {L : List (Set V)}
    (h : L.Pairwise fun A B => ∀ x ∈ A, ∀ y ∈ B, x ≠ v → y ≠ v → x ≠ y ∧ ¬G.Adj x y) :
    (L.map fun A => S.endCount A v).sum ≤ 2 := by
  classical
  have key : ∀ z, (L.map fun A => if S.Meets A v z then 1 else 0).sum ≤ 1 := by
    intro z
    induction L with
    | nil => simp
    | cons A L ih =>
      rw [List.pairwise_cons] at h
      have h1 := ih h.2
      rw [List.map_cons, List.sum_cons]
      split_ifs with hA
      · obtain ⟨x, hx, hxv, hxz⟩ := hA
        have h2 : (L.map fun A => if S.Meets A v z then 1 else 0).sum = 0 := by
          refine List.sum_eq_zero fun k hk => ?_
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hk
          refine ite_eq_right fun ⟨y, hy, hyv, hyz⟩ => ?_
          obtain ⟨hne, hadj⟩ := h.1 B hB x hx y hy hxv hyv
          exact hadj ((S.adj_iff hne).mpr ⟨z, hxz, hyz⟩)
        omega
      · omega
  have h1 := key (S.fst v)
  have h2 := key (S.snd v)
  have h3 : (L.map fun A => S.endCount A v).sum =
      (L.map fun A => if S.Meets A v (S.fst v) then 1 else 0).sum +
        (L.map fun A => if S.Meets A v (S.snd v) then 1 else 0).sum := by
    rw [← List.sum_map_add]
    rfl
  omega

end ContactSystem

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction
