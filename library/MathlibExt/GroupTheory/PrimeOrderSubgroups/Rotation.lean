/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# A Greendlinger lemma for rotations of a projection system

`StrongProj d t` says that the real numbers `d a u v`, read as the distance between `u` and `v`
seen from the index `a`, satisfy the strong projection axioms with constant `t`. Let a group `G`
act on the indices. A family of rotations (`StrongProj.Rot`) gives each index `a` a subgroup `R a`
of its stabiliser, compatibly with conjugation, such that a nontrivial element of `R a` moves every
other index by at least `L ≥ 100 * t` as seen from `a`; the distances are natural numbers.

The main result is `StrongProj.Rot.greendlinger`. Let `x` be an index such that no index of its
orbit has a nontrivial rotation, and let `g` be a product of rotations with `g • x ≠ x`. Then some
index `c` with a nontrivial rotation sees `x` and `g • x` at distance at least `L - 2 * t`.

## Proof outline

The weight `h x z` is the sum of the distances `d c x z` that exceed `2 * t`. It is additive at
every index which sees `x` and `z` that far apart (`h_split`). When a path of rotations starting at
`x` goes up and then down, the two rotations at the peak can be exchanged, and the vertex between
them gets a smaller weight (`square`). By induction on the weight, every point of the orbit of `x`
under the group of rotations is reached by a path none of whose rotations goes down (`up_closed`),
and a large projection persists along such a path (`up_greendlinger`).
-/

@[expose] public section

namespace PrimeOrderSubgroups

/-- Strong projection axioms, with constant `t`, for real distances `d y x z` seen from `y`. -/
structure StrongProj {I : Type*} (d : I → I → I → ℝ) (t : ℝ) : Prop where
  /-- Seen from `y`, the distance between `x` and `z` is symmetric. -/
  symm : ∀ y x z, x ≠ y → z ≠ y → d y x z = d y z x
  /-- The triangle inequality, seen from `y`. -/
  tri : ∀ y x z w, x ≠ y → z ≠ y → w ≠ y → d y x w ≤ d y x z + d y z w
  /-- If `y` sees `x` and `z` far apart, then `x` and `y` look the same from `z`. -/
  strong : ∀ y x z, x ≠ y → z ≠ y → x ≠ z → t < d y x z → ∀ w, w ≠ z → d z x w = d z y w
  /-- An index has small diameter as seen from another one. -/
  diag : ∀ y x, x ≠ y → d y x x ≤ t
  /-- The distances are nonnegative. -/
  nonneg : ∀ y x z, 0 ≤ d y x z
  /-- Only finitely many indices see two given ones far apart. -/
  fin : ∀ x z, {y | y ≠ x ∧ y ≠ z ∧ t < d y x z}.Finite

namespace StrongProj

variable {I : Type*} {d : I → I → I → ℝ} {t : ℝ}

private theorem ht (S : StrongProj d t) {x y : I} (h : x ≠ y) : 0 ≤ t :=
  (S.nonneg y x x).trans (S.diag y x h)

private theorem btw_right (S : StrongProj d t) {y x z w : I} (hx : x ≠ y) (hz : z ≠ y)
    (h : t < d y x z) (hw : w ≠ z) : d z x w = d z y w := by
  refine S.strong y x z hx hz ?_ h w hw
  rintro rfl
  exact absurd (S.diag y x hx) (not_le.2 h)

private theorem btw_left (S : StrongProj d t) {y x z w : I} (hx : x ≠ y) (hz : z ≠ y)
    (h : t < d y x z) (hw : w ≠ x) : d x z w = d x y w :=
  S.btw_right hz hx (by rwa [S.symm y z x hz hx]) hw

private theorem fin2 (S : StrongProj d t) (x z : I) :
    {y | y ≠ x ∧ y ≠ z ∧ 2 * t < d y x z}.Finite := by
  refine (S.fin x z).subset ?_
  rintro y ⟨h1, h2, h3⟩
  have := S.ht (Ne.symm h1)
  exact ⟨h1, h2, by linarith⟩

/-- The indices which see `x` and `z` at distance more than `2 * t`. -/
private noncomputable def Y (S : StrongProj d t) (x z : I) : Finset I := (S.fin2 x z).toFinset

private theorem mem_Y (S : StrongProj d t) {x z c : I} :
    c ∈ S.Y x z ↔ c ≠ x ∧ c ≠ z ∧ 2 * t < d c x z := by
  simp [Y]

/-- The total weight of the large projections. -/
private noncomputable def h (S : StrongProj d t) (x z : I) : ℝ := ∑ c ∈ S.Y x z, d c x z

private theorem h_nonneg (S : StrongProj d t) (x z : I) : 0 ≤ S.h x z :=
  Finset.sum_nonneg fun _ _ => S.nonneg _ _ _

private theorem h_symm (S : StrongProj d t) (x z : I) : S.h x z = S.h z x := by
  have : S.Y x z = S.Y z x := by
    ext c
    rw [mem_Y, mem_Y]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1, by rwa [S.symm c z x h2.symm h1.symm]⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1, by rwa [S.symm c x z h2.symm h1.symm]⟩
  unfold h
  rw [← this]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [mem_Y] at hc
  exact S.symm c x z hc.1.symm hc.2.1.symm

private theorem split_aux (S : StrongProj d t) {x z a c : I} (hxa : x ≠ a) (hza : z ≠ a)
    (h : t < d a x z) (hca : c ≠ a) (hcx : c ≠ x) (hc : t < d c x a) :
    c ≠ z ∧ d c x z = d c x a ∧ d c a z ≤ t := by
  have hcz : c ≠ z := by
    rintro rfl
    have := S.btw_right hxa hza h (w := a) hza.symm
    rw [this] at hc
    exact absurd (S.diag c a hca.symm) (not_le.2 hc)
  have h1 : d a c z = d a x z := (S.btw_right hcx.symm hca.symm hc hza).symm
  have h2 : ∀ w, w ≠ c → d c z w = d c a w := fun w hw =>
    S.btw_left hca hza (by rw [h1]; exact h) hw
  refine ⟨hcz, ?_, ?_⟩
  · rw [S.symm c x z hcx.symm hcz.symm, h2 x hcx.symm, S.symm c a x hca.symm hcx.symm]
  · rw [← h2 z hcz.symm]
    exact S.diag c z hcz.symm

private theorem h_split (S : StrongProj d t) {x z a : I} (hxa : x ≠ a) (hza : z ≠ a)
    (h : 2 * t < d a x z) : S.h x z = S.h x a + d a x z + S.h a z := by
  classical
  have ht := S.ht hxa
  have h' : t < d a x z := by linarith
  have h'' : t < d a z x := by rwa [S.symm a z x hza hxa]
  have key : S.Y x z = insert a (S.Y x a ∪ S.Y a z) := by
    ext c
    rw [Finset.mem_insert, Finset.mem_union, mem_Y, mem_Y, mem_Y]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hca : c = a
      · exact Or.inl hca
      right
      have htri := S.tri c x a z h1.symm (Ne.symm hca) h2.symm
      by_cases h4 : t < d c x a
      · left
        obtain ⟨-, h5, -⟩ := S.split_aux hxa hza h' hca h1 h4
        exact ⟨h1, hca, by rwa [← h5]⟩
      · right
        have h6 : t < d c z a := by
          rw [S.symm c z a h2.symm (Ne.symm hca)]
          linarith
        obtain ⟨-, h5, -⟩ := S.split_aux hza hxa h'' hca h2 h6
        refine ⟨hca, h2, ?_⟩
        rw [S.symm c a z (Ne.symm hca) h2.symm, ← h5, S.symm c z x h2.symm h1.symm]
        exact h3
    · rintro (rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨hxa.symm, hza.symm, h⟩
      · obtain ⟨h4, h5, -⟩ := S.split_aux hxa hza h' h2 h1 (by linarith)
        exact ⟨h1, h4, by rwa [h5]⟩
      · have h6 : t < d c z a := by
          rw [S.symm c z a h2.symm h1.symm]
          linarith
        obtain ⟨h4, h5, -⟩ := S.split_aux hza hxa h'' h1 h2 h6
        refine ⟨h4, h2, ?_⟩
        rw [S.symm c x z h4.symm h2.symm, h5, S.symm c z a h2.symm h1.symm]
        exact h3
  have hdis : Disjoint (S.Y x a) (S.Y a z) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    rw [mem_Y] at hc hc'
    obtain ⟨-, -, h5⟩ := S.split_aux hxa hza h' hc.2.1 hc.1 (by linarith [hc.2.2])
    linarith [hc'.2.2]
  have ha : a ∉ S.Y x a ∪ S.Y a z := by
    rw [Finset.mem_union, mem_Y, mem_Y]
    rintro (⟨-, h2, -⟩ | ⟨h2, -⟩) <;> exact h2 rfl
  unfold StrongProj.h
  rw [key, Finset.sum_insert ha, Finset.sum_union hdis]
  have e1 : ∑ c ∈ S.Y x a, d c x z = ∑ c ∈ S.Y x a, d c x a := by
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [mem_Y] at hc
    exact (S.split_aux hxa hza h' hc.2.1 hc.1 (by linarith [hc.2.2])).2.1
  have e2 : ∑ c ∈ S.Y a z, d c x z = ∑ c ∈ S.Y a z, d c a z := by
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [mem_Y] at hc
    have h6 : t < d c z a := by
      rw [S.symm c z a hc.2.1.symm hc.1.symm]
      linarith [hc.2.2]
    obtain ⟨h4, h5, -⟩ := S.split_aux hza hxa h'' hc.1 hc.2.1 h6
    rw [S.symm c x z h4.symm hc.2.1.symm, h5, S.symm c z a hc.2.1.symm hc.1.symm]
  rw [e1, e2]
  ring

/-- Exactness for an earlier large projection. -/
private theorem exact_aux (S : StrongProj d t) {x u a c c' : I} (hc : c ∈ S.Y x u)
    (hc' : c' ∈ S.Y x u) (hcc : c ≠ c') (hca : c ≠ a) (hca' : c' ≠ a) (h1 : t < d c x a)
    (h2 : t < d c' x c) :
    d c' x a = d c' x u := by
  rw [mem_Y] at hc hc'
  have ht := S.ht hc.1.symm
  have e1 : ∀ w, w ≠ c → d c x w = d c c' w := fun w hw =>
    S.btw_right hc'.1.symm hcc h2 hw
  have e2 : ∀ w, w ≠ c' → d c' a w = d c' c w := fun w hw =>
    S.btw_left hcc.symm hca.symm (by rw [← e1 a hca.symm]; exact h1) hw
  have e3 : ∀ w, w ≠ c' → d c' u w = d c' c w := fun w hw =>
    S.btw_left hcc.symm hc.2.1.symm (by rw [← e1 u hc.2.1.symm]; linarith [hc.2.2]) hw
  rw [S.symm c' x a hc'.1.symm hca'.symm, e2 x hc'.1.symm, S.symm c' x u hc'.1.symm hc'.2.1.symm,
    e3 x hc'.1.symm]

private theorem h_tri (S : StrongProj d t) {x u a : I} (hxa : x ≠ a) (hua : u ≠ a) :
    S.h x u ≤ S.h x a + d a x u + S.h a u + 8 * t := by
  classical
  have ht := S.ht hxa
  by_cases hbig : 2 * t < d a x u
  · rw [S.h_split hxa hua hbig]
    linarith
  have haY : ∀ c ∈ S.Y x u, c ≠ a := by
    rintro c hc rfl
    exact hbig (S.mem_Y.1 hc).2.2
  let v1 : I → ℝ := fun c => if 2 * t < d c x a then d c x a else 0
  let v2 : I → ℝ := fun c => if 2 * t < d c a u then d c a u else 0
  let bad : I → Prop := fun c => v1 c + v2 c < d c x u
  have hv1 : ∀ c, 0 ≤ v1 c := fun c => by
    dsimp only [v1]; split_ifs
    · exact S.nonneg _ _ _
    · exact le_rfl
  have hv2 : ∀ c, 0 ≤ v2 c := fun c => by
    dsimp only [v2]; split_ifs
    · exact S.nonneg _ _ _
    · exact le_rfl
  have hv1' : ∀ c, d c x a ≤ v1 c + 2 * t := fun c => by
    dsimp only [v1]; split_ifs with h
    · linarith
    · linarith
  have hv2' : ∀ c, d c a u ≤ v2 c + 2 * t := fun c => by
    dsimp only [v2]; split_ifs with h
    · linarith
    · linarith
  have hterm : ∀ c ∈ S.Y x u, d c x u ≤ v1 c + v2 c + if bad c then 4 * t else 0 := by
    intro c hc
    have hca := haY c hc
    rw [mem_Y] at hc
    have := S.tri c x a u hc.1.symm hca.symm hc.2.1.symm
    split_ifs with hb
    · linarith [hv1' c, hv2' c]
    · have : ¬ (v1 c + v2 c < d c x u) := hb
      linarith
  -- no three bad indices
  have hmid : ∀ c1 ∈ S.Y x u, ∀ c2 ∈ S.Y x u, ∀ c3 ∈ S.Y x u, c1 ≠ c2 → c2 ≠ c3 →
      t < d c1 x c2 → t < d c2 x c3 → bad c1 → bad c3 → False := by
    intro c1 h1 c2 h2 c3 h3 h12 h23 hb1 hb2 hbad1 hbad3
    have m1 := S.mem_Y.1 h1
    have m2 := S.mem_Y.1 h2
    have m3 := S.mem_Y.1 h3
    have a1 := haY c1 h1
    have a2 := haY c2 h2
    have a3 := haY c3 h3
    have htri := S.tri c2 x a u m2.1.symm a2.symm m2.2.1.symm
    by_cases h4 : t < d c2 x a
    · have h5 := S.exact_aux h2 h1 h12.symm a2 a1 h4 hb1
      apply absurd hbad1
      have : v1 c1 = d c1 x u := by
        dsimp only [v1]
        rw [ite_eq_left (by rw [h5]; exact m1.2.2), h5]
      change ¬ (v1 c1 + v2 c1 < d c1 x u)
      rw [this]
      linarith [hv2 c1]
    · -- mirror image: from `u`, `c3` comes before `c2`
      have h6 : t < d c2 u a := by
        rw [S.symm c2 u a m2.2.1.symm a2.symm]
        linarith [m2.2.2]
      have sw : ∀ c, c ∈ S.Y x u → c ∈ S.Y u x := by
        intro c hc
        rw [mem_Y] at hc ⊢
        exact ⟨hc.2.1, hc.1, by rw [S.symm c u x hc.2.1.symm hc.1.symm]; exact hc.2.2⟩
      have h7 : t < d c3 u c2 := by
        have e1 : d c3 x u = d c3 c2 u := S.btw_right m2.1.symm h23.symm hb2 m3.2.1.symm
        rw [S.symm c3 u c2 m3.2.1.symm h23, ← e1]
        linarith [m3.2.2]
      have h5 := S.exact_aux (sw c2 h2) (sw c3 h3) h23 a2 a3 h6 h7
      apply absurd hbad3
      have h8 : d c3 a u = d c3 x u := by
        rw [S.symm c3 a u a3.symm m3.2.1.symm, h5, S.symm c3 u x m3.2.1.symm m3.1.symm]
      have : v2 c3 = d c3 x u := by
        dsimp only [v2]
        rw [ite_eq_left (by rw [h8]; exact m3.2.2), h8]
      change ¬ (v1 c3 + v2 c3 < d c3 x u)
      rw [this]
      linarith [hv1 c3]
  have htot : ∀ c ∈ S.Y x u, ∀ c' ∈ S.Y x u, c ≠ c' → t < d c x c' ∨ t < d c' x c := by
    intro c hc c' hc' hne
    have m := S.mem_Y.1 hc
    have m' := S.mem_Y.1 hc'
    by_cases h1 : t < d c x c'
    · exact Or.inl h1
    right
    have h2 := S.tri c x c' u m.1.symm hne.symm m.2.1.symm
    have h3 : t < d c c' u := by linarith [m.2.2]
    have h4 := S.btw_left hne.symm m.2.1.symm h3 m'.1.symm
    rw [S.symm c' x c m'.1.symm hne, ← h4, S.symm c' u x m'.2.1.symm m'.1.symm]
    linarith [m'.2.2]
  have hcard : ((S.Y x u).filter bad).card ≤ 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.1 hcon
    rw [Finset.mem_filter] at hp hq hr
    have T := htot
    rcases T p hp.1 q hq.1 hpq with h1 | h1 <;> rcases T q hq.1 r hr.1 hqr with h2 | h2 <;>
      rcases T p hp.1 r hr.1 hpr with h3 | h3
    · exact hmid p hp.1 q hq.1 r hr.1 hpq hqr h1 h2 hp.2 hr.2
    · exact hmid p hp.1 q hq.1 r hr.1 hpq hqr h1 h2 hp.2 hr.2
    · exact hmid p hp.1 r hr.1 q hq.1 hpr hqr.symm h3 h2 hp.2 hq.2
    · exact hmid r hr.1 p hp.1 q hq.1 hpr.symm hpq h3 h1 hr.2 hq.2
    · exact hmid q hq.1 p hp.1 r hr.1 hpq.symm hpr h1 h3 hq.2 hr.2
    · exact hmid q hq.1 r hr.1 p hp.1 hqr hpr.symm h2 h3 hq.2 hp.2
    · exact hmid r hr.1 q hq.1 p hp.1 hqr.symm hpq.symm h2 h1 hr.2 hp.2
    · exact hmid r hr.1 q hq.1 p hp.1 hqr.symm hpq.symm h2 h1 hr.2 hp.2
  have hs1 : ∑ c ∈ S.Y x u, v1 c ≤ S.h x a := by
    unfold StrongProj.h
    calc ∑ c ∈ S.Y x u, v1 c = ∑ c ∈ (S.Y x u).filter (fun c => 2 * t < d c x a), d c x a := by
          rw [Finset.sum_filter]
      _ ≤ ∑ c ∈ S.Y x a, d c x a := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => S.nonneg _ _ _
          intro c hc
          rw [Finset.mem_filter] at hc
          rw [mem_Y]
          exact ⟨(S.mem_Y.1 hc.1).1, haY c hc.1, hc.2⟩
  have hs2 : ∑ c ∈ S.Y x u, v2 c ≤ S.h a u := by
    unfold StrongProj.h
    calc ∑ c ∈ S.Y x u, v2 c = ∑ c ∈ (S.Y x u).filter (fun c => 2 * t < d c a u), d c a u := by
          rw [Finset.sum_filter]
      _ ≤ ∑ c ∈ S.Y a u, d c a u := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => S.nonneg _ _ _
          intro c hc
          rw [Finset.mem_filter] at hc
          rw [mem_Y]
          exact ⟨haY c hc.1, (S.mem_Y.1 hc.1).2.1, hc.2⟩
  have hs3 : ∑ c ∈ S.Y x u, (if bad c then 4 * t else 0) ≤ 8 * t := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (((S.Y x u).filter bad).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    nlinarith
  have : S.h x u ≤ ∑ c ∈ S.Y x u, (v1 c + v2 c + if bad c then 4 * t else 0) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
  linarith [S.nonneg a x u]

/-! ### Rotations -/

/-- Rotation subgroups `R a` about the indices, moving every other index by at least `L`. -/
structure Rot {G : Type*} [Group G] [MulAction G I] (S : StrongProj d t)
    (R : I → Subgroup G) (L : ℝ) : Prop where
  /-- The group preserves the distances. -/
  equi : ∀ (g : G) a u v, d (g • a) (g • u) (g • v) = d a u v
  /-- A rotation about `a` fixes `a`. -/
  fix : ∀ a, ∀ ρ ∈ R a, ρ • a = a
  /-- Conjugation by `g` maps rotations about `a` to rotations about `g • a`. -/
  conj : ∀ (g : G) a, ∀ ρ ∈ R a, g * ρ * g⁻¹ ∈ R (g • a)
  /-- A nontrivial rotation about `a` moves every other index far, as seen from `a`. -/
  spin : ∀ a u, u ≠ a → ∀ ρ ∈ R a, ρ ≠ 1 → L ≤ d a u (ρ • u)
  /-- The constant of the projection axioms is positive. -/
  pos : 0 < t
  /-- The rotations are large compared with the constant of the projection axioms. -/
  big : 100 * t ≤ L
  /-- The distances are natural numbers. -/
  int : ∀ a u v, ∃ n : ℕ, d a u v = n

namespace Rot

variable {G : Type*} [Group G] [MulAction G I] {S : StrongProj d t} {R : I → Subgroup G} {L : ℝ}

private theorem h_smul (T : Rot S R L) (g : G) (u v : I) : S.h (g • u) (g • v) = S.h u v := by
  unfold StrongProj.h
  symm
  refine Finset.sum_nbij' (fun c => g • c) (fun c => g⁻¹ • c) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [StrongProj.mem_Y] at hc ⊢
    exact ⟨fun e => hc.1 (smul_left_cancel g e), fun e => hc.2.1 (smul_left_cancel g e), by
      rw [T.equi]; exact hc.2.2⟩
  · intro c hc
    rw [StrongProj.mem_Y] at hc ⊢
    refine ⟨fun e => hc.1 (by rw [← e, smul_inv_smul]), fun e => hc.2.1 (by
      rw [← e, smul_inv_smul]), ?_⟩
    rw [← T.equi g, smul_inv_smul]
    exact hc.2.2
  · intro c _
    exact inv_smul_smul g c
  · intro c _
    exact smul_inv_smul g c
  · intro c _
    exact (T.equi g c u v).symm

private theorem h_nat (T : Rot S R L) (u v : I) : ∃ n : ℕ, S.h u v = n := by
  choose f hf using T.int
  refine ⟨∑ c ∈ S.Y u v, f c u v, ?_⟩
  unfold StrongProj.h
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun c _ => hf c u v

private theorem shift (T : Rot S R L) {a u v : I} {ρ : G} (hρ : ρ ∈ R a) :
    d a u (ρ • v) = d a (ρ⁻¹ • u) v := by
  have h := T.equi ρ⁻¹ a u (ρ • v)
  rw [inv_smul_smul, T.fix a ρ⁻¹ (inv_mem hρ)] at h
  exact h.symm

private theorem h_fix (T : Rot S R L) {a v : I} {ρ : G} (hρ : ρ ∈ R a) :
    S.h a (ρ • v) = S.h a v := by
  have h := T.h_smul ρ a v
  rwa [T.fix a ρ hρ] at h

/-- The key estimate for commuting two rotations: `a` lies between `x` and `b`. -/
private theorem square (T : Rot S R L) {x z a b : I} (hab : a ≠ b) (hxa : x ≠ a)
    (hza : z ≠ a) (hzb : z ≠ b) {α σ : G} (hα : α ∈ R a) (hσ : σ ∈ R b) (hσa : σ • z ≠ a)
    (hord : t < d a x b) (hDa : 50 * t ≤ d a x z) (hDb : 50 * t ≤ d b x z)
    (h1 : d a x (α • z) ≤ d a x z) (h2 : d b x (σ • z) ≤ d b x z)
    (h3 : d a x (α • z) < d a x z ∨ d b x (σ • z) < d b x z) :
    S.h x (α • σ • z) < S.h x z := by
  have ht := T.pos
  have hσb : σ • z ≠ b := fun e => hzb (by
    have := congrArg (fun y => σ⁻¹ • y) e
    simpa [T.fix b σ⁻¹ (inv_mem hσ)] using this)
  have hwa : α • σ • z ≠ a := fun e => hσa (by
    have := congrArg (fun y => α⁻¹ • y) e
    simpa [T.fix a α⁻¹ (inv_mem hα)] using this)
  have hαza : α • z ≠ a := fun e => hza (by
    have := congrArg (fun y => α⁻¹ • y) e
    simpa [T.fix a α⁻¹ (inv_mem hα)] using this)
  have hαx : α⁻¹ • x ≠ a := fun e => hxa (by
    have := congrArg (fun y => α • y) e
    simpa [T.fix a α hα] using this)
  -- seen from `b`, `x` and `a` agree
  have eb : ∀ v, v ≠ b → d b x v = d b a v := fun v hv => S.btw_right hxa hab.symm hord hv
  have hDb' : 50 * t ≤ d b a z := by rwa [← eb z hzb]
  -- seen from `a`, `z` and `b` agree
  have ea : ∀ v, v ≠ a → d a z v = d a b v := fun v hv =>
    S.btw_left hab hzb (by linarith) hv
  have hH : S.h x z = S.h x a + d a x z + (S.h a b + d b a z + S.h b z) := by
    rw [S.h_split hxa hza (by linarith), S.h_split hab hzb (by linarith)]
  have hCz : S.h b (σ • z) = S.h b z := T.h_fix hσ
  have haw : S.h a (α • σ • z) = S.h a (σ • z) := T.h_fix hα
  have hw := S.h_tri hxa hwa
  rw [haw] at hw
  have hz' := S.h_tri hab hσb
  rw [hCz] at hz'
  have e2 : d b x (σ • z) = d b a (σ • z) := eb _ hσb
  by_cases c1 : t < d b a (σ • z)
  · have e3 : ∀ v, v ≠ a → d a (σ • z) v = d a b v := fun v hv => S.btw_left hab hσb c1 hv
    have e4 : d a x (α • σ • z) = d a x (α • z) := by
      rw [T.shift hα, T.shift hα, S.symm a _ _ hαx hσa, S.symm a _ _ hαx hza, e3 _ hαx, ea _ hαx]
    by_cases c2 : 2 * t < d a x (α • σ • z)
    · by_cases c3 : 2 * t < d b a (σ • z)
      · have f1 := S.h_split hxa hwa c2
        have f2 := S.h_split hab hσb c3
        rw [haw, f2, hCz] at f1
        rw [f1, hH, e4]
        rw [e2, eb z hzb] at h2 h3
        rcases h3 with h3 | h3 <;> linarith
      · rw [hH]
        rw [e4] at hw
        push Not at c3
        linarith
    · rw [hH]
      push Not at c2
      rw [e2, eb z hzb] at h2
      linarith
  · push Not at c1
    have e5 : d a x (α • σ • z) ≤ d a x z + d a b (σ • z) := by
      have f1 := S.tri a (α⁻¹ • x) b (σ • z) hαx hab.symm hσa
      rw [T.shift hα]
      have f2 : d a (α⁻¹ • x) b = d a x (α • z) := by
        rw [T.shift hα, S.symm a _ _ hαx hab.symm, S.symm a _ _ hαx hza, ea _ hαx]
      linarith
    by_cases c4 : 2 * t < d a b (σ • z)
    · have f1 := S.h_split hab.symm hσa c4
      rw [hCz, S.h_symm b a] at f1
      have := S.h_nonneg a b
      rw [hH]
      linarith
    · push Not at c4
      rw [hH]
      linarith

/-- Weights do not decrease along a rotation which increases the projection distance. -/
private theorem h_up (T : Rot S R L) {x u a : I} (hxa : x ≠ a) (hua : u ≠ a) {ρ : G} (hρ : ρ ∈ R a)
    (hρ1 : ρ ≠ 1) (hup : d a x u ≤ d a x (ρ • u)) : S.h x u ≤ S.h x (ρ • u) := by
  have ht := T.pos
  have hza : ρ • u ≠ a := fun e => hua (by
    have := congrArg (fun y => ρ⁻¹ • y) e
    simpa [T.fix a ρ⁻¹ (inv_mem hρ)] using this)
  have hs := T.spin a u hua ρ hρ hρ1
  have htri := S.tri a u x (ρ • u) hua hxa hza
  rw [S.symm a u x hua hxa] at htri
  have hb := T.big
  have h1 := S.h_split hxa hza (by linarith)
  rw [T.h_fix hρ] at h1
  by_cases c : 2 * t < d a x u
  · rw [S.h_split hxa hua c, h1]
    linarith
  · push Not at c
    have h2 := S.h_tri hxa hua
    linarith

/-- Points reached from `x` by rotations none of which decreases its projection distance. -/
private inductive Up (d : I → I → I → ℝ) (R : I → Subgroup G) (x : I) : I → ℕ → Prop
  | base : Up d R x x 0
  | step {u a : I} {ρ : G} {n : ℕ} : Up d R x u n → ρ ∈ R a → ρ ≠ 1 →
      d a x u ≤ d a x (ρ • u) → Up d R x (ρ • u) (n + 1)

private theorem Up.orbit {x z : I} {n : ℕ} (h : Up d R x z n) : ∃ g : G, z = g • x := by
  induction h with
  | base => exact ⟨1, (one_smul G x).symm⟩
  | @step u a ρ n _ _ _ _ ih =>
    obtain ⟨g, rfl⟩ := ih
    exact ⟨ρ * g, (mul_smul ρ g x).symm⟩

private theorem up_closed (T : Rot S R L) {x : I} (hx : ∀ g : G, ∀ ρ ∈ R (g • x), ρ = 1) :
    ∀ m n : ℕ, ∀ z, S.h x z = m → Up d R x z n → ∀ b, ∀ σ ∈ R b, ∃ k, Up d R x (σ • z) k := by
  have ht := T.pos
  have hb := T.big
  have hne : ∀ {z : I} {n : ℕ}, Up d R x z n → ∀ {a : I} {ρ : G}, ρ ∈ R a → ρ ≠ 1 → z ≠ a := by
    intro z n hz a ρ hρ hρ1 e
    obtain ⟨g, rfl⟩ := hz.orbit
    subst e
    exact hρ1 (hx g ρ hρ)
  have hnx : ∀ {a : I} {ρ : G}, ρ ∈ R a → ρ ≠ 1 → x ≠ a := fun hρ hρ1 => hne (Up.base) hρ hρ1
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro z hm hz b σ hσ
      by_cases hσ1 : σ = 1
      · subst hσ1
        exact ⟨n, by rwa [one_smul]⟩
      by_cases hup : d b x z ≤ d b x (σ • z)
      · exact ⟨n + 1, hz.step hσ hσ1 hup⟩
      push Not at hup
      have hzb := hne hz hσ hσ1
      have hxb := hnx hσ hσ1
      have hσzb : σ • z ≠ b := fun e => hzb (by
        have := congrArg (fun y => σ⁻¹ • y) e
        simpa [T.fix b σ⁻¹ (inv_mem hσ)] using this)
      have hDb : 50 * t ≤ d b x z := by
        have h1 := T.spin b z hzb σ hσ hσ1
        have h2 := S.tri b z x (σ • z) hzb hxb hσzb
        rw [S.symm b z x hzb hxb] at h2
        linarith
      cases hz with
      | base => exact absurd (S.diag b x hxb) (by linarith)
      | @step u a ρ n' hu hρ hρ1 hupa =>
        have hua := hne hu hρ hρ1
        have hxa := hnx hρ hρ1
        have hza : ρ • u ≠ a := hne (hu.step hρ hρ1 hupa) hρ hρ1
        have hle := T.h_up hxa hua hρ hρ1 hupa
        obtain ⟨m', hm'⟩ := T.h_nat x u
        have hmle : m' ≤ m := by
          rw [hm, hm'] at hle
          exact_mod_cast hle
        have ihu : ∀ b, ∀ σ ∈ R b, ∃ k, Up d R x (σ • u) k := by
          rcases hmle.lt_or_eq with h | h
          · exact ihm m' h n' u hm' hu
          · subst h
            exact ihn n' (Nat.lt_succ_self n') u hm' hu
        by_cases hab : a = b
        · subst hab
          rw [← mul_smul]
          exact ihu a (σ * ρ) (mul_mem hσ hρ)
        have hDa : 50 * t ≤ d a x (ρ • u) := by
          have h1 := T.spin a u hua ρ hρ hρ1
          have h2 := S.tri a u x (ρ • u) hua hxa hza
          rw [S.symm a u x hua hxa] at h2
          linarith
        obtain ⟨g, hg⟩ := hu.orbit
        by_cases hord : t < d a x b
        · -- `a` is nearer
          have hσa : σ • ρ • u ≠ a := by
            intro e
            apply hρ1
            apply hx (σ * ρ * g)
            rw [mul_smul, mul_smul, ← hg, e]
            exact hρ
          have hlt := T.square (α := ρ⁻¹) hab hxa hza hzb (inv_mem hρ) hσ hσa hord hDa hDb
            (by rw [inv_smul_smul]; exact hupa) hup.le (Or.inr hup)
          have hc := T.conj ρ⁻¹ b σ hσ
          obtain ⟨k, hk⟩ := ihu _ _ hc
          have e : (ρ⁻¹ * σ * ρ⁻¹⁻¹) • u = ρ⁻¹ • σ • ρ • u := by
            simp [mul_smul]
          rw [e] at hk
          obtain ⟨m'', hm''⟩ := T.h_nat x (ρ⁻¹ • σ • ρ • u)
          have hlt' : m'' < m := by
            rw [hm, hm''] at hlt
            exact_mod_cast hlt
          have := ihm m'' hlt' k _ hm'' hk a ρ hρ
          rwa [smul_inv_smul] at this
        · -- `b` is nearer
          push Not at hord
          have h3 := S.tri a x b (ρ • u) hxa (Ne.symm hab) hza
          have h4 : t < d a b (ρ • u) := by linarith
          have h5 := S.btw_left (Ne.symm hab) hza h4 hxb
          have hord' : t < d b x a := by
            rw [S.symm b x a hxb hab, ← h5, S.symm b _ x hzb hxb]
            linarith
          have hρb : ρ⁻¹ • ρ • u ≠ b := by
            rw [inv_smul_smul]
            exact hne hu hσ hσ1
          have hlt := T.square (α := σ) (σ := ρ⁻¹) (Ne.symm hab) hxb hzb hza hσ (inv_mem hρ)
            hρb hord' hDb hDa hup.le (by rw [inv_smul_smul]; exact hupa) (Or.inl hup)
          rw [inv_smul_smul] at hlt
          obtain ⟨k, hk⟩ := ihu b σ hσ
          obtain ⟨m'', hm''⟩ := T.h_nat x (σ • u)
          have hlt' : m'' < m := by
            rw [hm, hm''] at hlt
            exact_mod_cast hlt
          have := ihm m'' hlt' k _ hm'' hk _ _ (T.conj σ a ρ hρ)
          have e : (σ * ρ * σ⁻¹) • σ • u = σ • ρ • u := by
            simp [mul_smul]
          rwa [e] at this

private theorem up_greendlinger (T : Rot S R L) {x : I} (hx : ∀ g : G, ∀ ρ ∈ R (g • x), ρ = 1)
    {z : I} {n : ℕ} (hz : Up d R x z n) :
    z = x ∨ ∃ c, c ≠ x ∧ c ≠ z ∧ L - 2 * t ≤ d c x z ∧ ∃ ρ ∈ R c, ρ ≠ 1 := by
  have ht := T.pos
  have hb := T.big
  have hne : ∀ {z : I} {n : ℕ}, Up d R x z n → ∀ {a : I} {ρ : G}, ρ ∈ R a → ρ ≠ 1 → z ≠ a := by
    intro z n hz a ρ hρ hρ1 e
    obtain ⟨g, rfl⟩ := hz.orbit
    subst e
    exact hρ1 (hx g ρ hρ)
  induction hz with
  | base => exact Or.inl rfl
  | @step u a ρ n' hu hρ hρ1 hupa ih =>
    right
    have hua := hne hu hρ hρ1
    have hxa : x ≠ a := hne Up.base hρ hρ1
    have hza : ρ • u ≠ a := hne (hu.step hρ hρ1 hupa) hρ hρ1
    have h1 := T.spin a u hua ρ hρ hρ1
    have h2 := S.tri a u x (ρ • u) hua hxa hza
    rw [S.symm a u x hua hxa] at h2
    by_cases c1 : d a x u ≤ 2 * t
    · exact ⟨a, hxa.symm, hza.symm, by linarith, ρ, hρ, hρ1⟩
    push Not at c1
    rcases ih with rfl | ⟨c, hcx, hcu, hc, τ, hτ, hτ1⟩
    · linarith [S.diag a u hua]
    by_cases hca : c = a
    · subst hca
      exact ⟨c, hcx, hza.symm, by linarith, τ, hτ, hτ1⟩
    by_cases hord : t < d c x a
    · obtain ⟨-, e1, -⟩ := S.split_aux hxa hua (by linarith) hca hcx hord
      obtain ⟨hcz, e2, -⟩ := S.split_aux hxa hza (by linarith) hca hcx hord
      exact ⟨c, hcx, hcz, by rw [e2, ← e1]; exact hc, τ, hτ, hτ1⟩
    · push Not at hord
      have h3 := S.tri c x a u hcx.symm (Ne.symm hca) hcu.symm
      have h4 : t < d c a u := by linarith
      have e1 : ∀ v, v ≠ a → d a u v = d a c v := fun v hv =>
        S.btw_left (Ne.symm hca) hcu.symm h4 hv
      have hρc : ρ • c ≠ a := fun e => hca (by
        have := congrArg (fun y => ρ⁻¹ • y) e
        simpa [T.fix a ρ⁻¹ (inv_mem hρ)] using this)
      have hρx : ρ⁻¹ • x ≠ a := fun e => hxa (by
        have := congrArg (fun y => ρ • y) e
        simpa [T.fix a ρ hρ] using this)
      have e2 : d a x (ρ • c) = d a x (ρ • u) := by
        rw [T.shift hρ, T.shift hρ, S.symm a _ _ hρx hca, S.symm a _ _ hρx hua, e1 _ hρx]
      have hord2 : t < d a x (ρ • c) := by
        rw [e2]
        linarith
      have hcz : ρ • c ≠ ρ • u := fun e => hcu (smul_left_cancel ρ e)
      have hcx' : ρ • c ≠ x := by
        intro e
        have hcon := hx 1 (ρ * τ * ρ⁻¹) (by rw [one_smul, ← e]; exact T.conj ρ c τ hτ)
        exact hτ1 (by simpa using hcon)
      have e3 : d (ρ • c) x (ρ • u) = d (ρ • c) a (ρ • u) :=
        S.btw_right hxa hρc hord2 hcz.symm
      have e4 : d (ρ • c) a (ρ • u) = d c a u := by
        have := T.equi ρ c a u
        rwa [T.fix a ρ hρ] at this
      have e5 : d c x u = d c a u := by
        have h6 : t < d a x c := by
          rw [S.symm a x c hxa hca, ← e1 x hxa, S.symm a u x hua hxa]
          linarith
        exact S.btw_right hxa hca h6 hcu.symm
      exact ⟨ρ • c, hcx', hcz, by rw [e3, e4, ← e5]; exact hc, ρ * τ * ρ⁻¹, T.conj ρ c τ hτ, by
        simpa using hτ1⟩

/-- Greendlinger lemma: a product of rotations moving `x` moves it far, as seen from some index. -/
theorem greendlinger (T : Rot S R L) {x : I} (hx : ∀ g : G, ∀ ρ ∈ R (g • x), ρ = 1) {g : G}
    (hg : g ∈ Subgroup.closure (⋃ a, (R a : Set G))) (hgx : g • x ≠ x) :
    ∃ c, c ≠ x ∧ c ≠ g • x ∧ L - 2 * t ≤ d c x (g • x) ∧ ∃ ρ ∈ R c, ρ ≠ 1 := by
  have key : ∀ z, (∃ n, Up d R x z n) → ∃ n, Up d R x (g • z) n := by
    clear hgx
    induction hg using Subgroup.closure_induction_left with
    | one =>
      intro z hz
      rwa [one_smul]
    | mul_left s hs y _ ih =>
      intro z hz
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hs
      obtain ⟨n, hn⟩ := ih z hz
      obtain ⟨m, hm⟩ := T.h_nat x (y • z)
      rw [mul_smul]
      exact T.up_closed hx m n _ hm hn a s ha
    | inv_mul_cancel s hs y _ ih =>
      intro z hz
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hs
      obtain ⟨n, hn⟩ := ih z hz
      obtain ⟨m, hm⟩ := T.h_nat x (y • z)
      rw [mul_smul]
      exact T.up_closed hx m n _ hm hn a s⁻¹ (inv_mem ha)
  obtain ⟨n, hn⟩ := key x ⟨0, Up.base⟩
  rcases T.up_greendlinger hx hn with h | h
  · exact absurd h hgx
  · exact h

end Rot

end StrongProj

end PrimeOrderSubgroups
