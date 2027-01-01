/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.TorsionFreeThreeClassesIndexTwoKourovka11Problem42

/-!
# Finitely generated groups with two conjugacy classes (Kourovka Notebook Problem 9.10)

Kourovka Notebook, Problem 9.10 (V. S. Guba): do there exist finitely generated groups different
from `ℤ/2ℤ` which have precisely two conjugacy classes?

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, Problem 9.10 (V. S. Guba). UnsolvedMath record UM-00700545 (`KOU-9.10`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

"Different from `ℤ/2ℤ`" is "not isomorphic to `ℤ/2ℤ`"; two conjugacy classes is `Nat.card
(ConjClasses G) = 2`.

## Outline of the proof

The theorem `existsFGTwoConjugacyClasses_holds` says that such groups exist. The proof below does
not use relatively hyperbolic groups. It works with projections to the cosets of cyclic subgroups.
The group that it constructs is moreover torsion-free (`exists_fg_torsionFree_isConj`).

1. *Limit* (`by_quotients`, `torsionFree_of_fillings`). Start with a finitely generated
   torsion-free group and an element `a ≠ 1` of it. Go through the elements of the group one by one.
   Each time pass to a torsion-free quotient in which `a` is still not `1` and the element at hand
   becomes `1` or a conjugate of `a`. The quotient by the union of the increasing kernels is
   finitely generated and torsion-free. In it every element other than `1` is conjugate to `a`, and
   `a ^ 2 ≠ 1`, so it is not `ℤ/2ℤ`.
2. *One step* (`fill_step`). Let `G` be the group reached so far. It is finitely generated and
   torsion-free and has an axis (step 3). Let `x` and `a` be elements of `G` other than `1`. The
   HNN extension `J` of `G` whose stable letter `t` conjugates `x` to `a` is torsion-free by
   Britton's lemma (`torsionImpliesOne_hnn`). Divide it by the normal closure `K` of `r = g * t⁻¹`,
   where `g ∈ G` is a product of many large powers of an element `s` separated by an element `b`.
   Then `t` equals `g`, so `J ⧸ K` is a quotient of `G`, and `x` and `a` are conjugate in it. The
   rest of the proof shows that `J ⧸ K` is torsion-free, that `a ∉ K`, and that the step can be
   repeated.
3. *Axes* (`Lines.Axis`). Each group reached after finitely many steps has an element `s` and a map
   `p` to `ℤ` that behaves like a projection to `⟨s⟩`: `p (s ^ n * g) = n + p g`, the other cosets
   of `⟨s⟩` have bounded projections, and if the point `x * y` does not project to `⟨s⟩` near the
   coset `x⟨s⟩`, then it projects to `x⟨s⟩` near the coset `⟨s⟩`. Such a map extends to an HNN
   extension when the cosets of the two identified subgroups have bounded projections
   (`Lines.extend`).
4. *Tracks* (`Lines.Axis.Track`). The partial products of the powers of `r` form a path with a large
   turn at every vertex, and the turns within a period are pairwise different. Hence a translate of
   the path by an element outside `⟨r⟩` has a bounded projection to the path (`across`), and `⟨r⟩`
   has a projection with the properties of step 3 (`newAxis`). This also provides, for given `x` and
   `a`, a projection for which the cosets of `⟨x⟩` and `⟨a⟩` are bounded (`choose_pair`). The
   projections to the cosets of `⟨s⟩` and of `⟨r⟩` satisfy these inequalities jointly (`frame`).
5. *Exact projections* (`Sharp.System`). A bounded change of the projections improves the last
   property of step 3 to an equality: if the projections of `j` and `l` to `i` are far apart, then
   `i` and `l` have the same projection to `j` (`strong`).
   Bestvina, Bromberg, Fujiwara and Sisto prove such a result for general projection distances
   (*Acylindrical actions on projection complexes*, arXiv:1711.08722v1, Theorem 4.1).
6. *Rotations* (`Wind.Data`). The conjugates of the powers of `r` act as rotations about the cosets
   of `⟨r⟩`. A set of centres is enlarged step by step (`Mill`, `enlarge`) to show that every
   `g ≠ 1` in `K` moves every point that is no centre far, as seen from one of the centres
   (`greendlinger`). An element other than `1` that moves such a point only a little, as seen from
   every centre, is therefore not in `K`. This gives `a ∉ K`. Applied to the powers of a
   representative of least displacement (`orbit_bound`), it shows that `J ⧸ K` is torsion-free
   (`root_closed`). It also makes the projection to the cosets of `⟨s⟩` pass to `J ⧸ K`
   (`survive`), so the step can be repeated.
7. *Start* (`startRich`). The first group is the free group of rank two, written as an HNN extension
   of `ℤ` over the trivial subgroup.
-/

namespace MathlibExt.GroupTheory.TwoConjugacyClassesFinitelyGeneratedKourovka9Problem10Wanted

@[expose] public section

/-- Kourovka 9.10 (V. S. Guba): there is a finitely generated group, not isomorphic to `ℤ/2ℤ`, with
exactly two conjugacy classes. -/
def existsFGTwoConjugacyClasses : Prop :=
  ∃ (G : Type) (_ : Group G), Group.FG G ∧ Nat.card (ConjClasses G) = 2 ∧
    IsEmpty (G ≃* Multiplicative (ZMod 2))

end

namespace Wind

/-- A family of rotations. Distances on a centre itself are put equal to zero. -/
structure Data (G X : Type) [Group G] [MulAction G X] where
  d : X → X → X → ℕ
  k : ℕ
  kp : 0 < k
  active : Set X
  rot : X → Subgroup G
  act : ∀ g : G, ∀ i, g • i ∈ active ↔ i ∈ active
  inv : ∀ g : G, ∀ i a b, d (g • i) (g • a) (g • b) = d i a b
  symm : ∀ i a b, d i a b = d i b a
  self : ∀ i a, d i a a = 0
  zero : ∀ i a, d i i a = 0
  tri : ∀ {i b}, i ≠ b → ∀ a c, d i a c ≤ d i a b + d i b c
  strong : ∀ {i a b}, k < d i a b → ∀ c, d a i c = d a b c
  fin : ∀ x y, {i | k < d i x y}.Finite
  fix : ∀ {g i}, g ∈ rot i → g • i = i
  conj : ∀ g : G, ∀ {i h}, h ∈ rot i → g * h * g⁻¹ ∈ rot (g • i)
  jump : ∀ {g i}, i ∈ active → g ∈ rot i → g ≠ 1 → ∀ x, i ≠ x → 100 * k ≤ d i x (g • x)
  reduce : ∀ {i}, i ∈ active → ∀ x y, ∃ g ∈ rot i, d i x (g • y) ≤ 50 * k

namespace Data
variable {G X : Type} [Group G] [MulAction G X] (D : Data G X)
  {a b c i j r s w x y z : X} {g h : G} {W : Set X}

lemma left {n} (h : n < D.d i a b) : i ≠ a := by rintro rfl; rw [D.zero] at h; omega
lemma right {n} (h : n < D.d i a b) : i ≠ b := D.left (by rwa [D.symm] : n < D.d i b a)
lemma ends {n} (h : n < D.d i a b) : a ≠ b := by rintro rfl; rw [D.self] at h; omega
lemma opp (h : D.k < D.d i a b) : D.d a i b = 0 := (D.strong h b).trans (D.self ..)
lemma back (h : D.k < D.d i a b) : D.d b i a = 0 := D.opp (by rwa [D.symm])
lemma rev (h : D.k < D.d i a b) (c) : D.d a c i = D.d a c b := by
  rw [D.symm, D.strong h, D.symm]
lemma wing (h : D.k < D.d i a b) (c) : D.d b i c = D.d b a c :=
  D.strong (by rwa [D.symm] : D.k < D.d i b a) c

lemma fork (h : 2 * D.k < D.d i a b) (z : X) (hz : z ≠ i) :
    (∀ c, D.d z a c = D.d z i c) ∨ (∀ c, D.d z b c = D.d z i c) := by
  by_cases he : D.k < D.d i z a
  · exact .inl fun c => (D.strong he c).symm
  have := D.tri (Ne.symm hz) a b
  rw [D.symm i a z] at this
  exact .inr fun c => (D.strong (show D.k < D.d i z b by omega) c).symm

def piv (x y : X) (n : ℕ) := {i | i ∈ D.active ∧ n < D.d i x y}

lemma piv_fin {n} (hn : D.k ≤ n) (x y : X) : (D.piv x y n).Finite :=
  (D.fin x y).subset fun _ h => lt_of_le_of_lt hn h.2

lemma split {n} (hn : D.k ≤ n) (h : 2 * D.k < D.d i a b) :
    D.piv a i n ∪ D.piv i b n ⊆ D.piv a b n := by
  rintro j (⟨hj, hj'⟩ | ⟨hj, hj'⟩)
  · have he := D.opp (lt_of_le_of_lt hn hj')
    rw [D.symm a j i] at he
    have : D.d i j a = 0 := D.back (lt_of_le_of_lt hn hj')
    have := D.tri (D.right hj').symm a b
    rw [D.symm i a j] at this
    exact ⟨hj, by rwa [← D.rev (show D.k < D.d i j b by omega)]⟩
  · have := D.opp (lt_of_le_of_lt hn hj')
    have := D.tri (D.left hj').symm a b
    rw [D.symm i a j] at this
    exact ⟨hj, by rwa [← D.strong (show D.k < D.d i j a by omega)]⟩

def corner (a b i j : X) := 4 * D.k < D.d j a b ∧ 2 * D.k < D.d j a i ∧ 0 < D.d j i b

lemma flat (h : D.corner a b i j) (h' : D.corner a b i r) (hne : j ≠ r) :
    D.d j i r ≤ D.k := by
  by_contra! hh
  have hr := D.wing hh i
  have hri := D.strong (show D.k < D.d j r i by rwa [D.symm])
  have hl : D.d j r a ≤ D.k := by
    by_contra! hd
    have he := D.strong hd i
    rw [hri, D.self] at he
    have := h'.2.1
    omega
  have hb : D.d j r b ≤ D.k := by
    by_contra! hd
    have he := D.strong hd b
    rw [hri, D.self] at he
    have := h'.2.2
    omega
  have := D.tri hne a b
  rw [D.symm j a r] at this
  have := h.1
  omega

lemma corner_unique (h : D.corner a b i j) (h' : D.corner a b i r) : j = r := by
  by_contra hn
  have := D.flat h h' hn
  have := D.flat h' h (Ne.symm hn)
  have := D.tri hn a i
  rw [D.symm j r i, D.symm j a r] at this
  have := h.2.1
  have he := D.opp (show D.k < D.d j r a by omega)
  have := D.tri (Ne.symm hn) a i
  rw [D.symm r a j, D.symm r j i] at this
  have := h'.2.1
  omega

noncomputable def weight (a b j : X) := D.d j a b - 4 * D.k
noncomputable def cost (a b : X) :=
  ∑ j ∈ (D.fin a b).toFinset, D.weight a b j

lemma cost_eq {s : Finset X} (hs : ∀ j, D.k < D.d j a b → j ∈ s) :
    D.cost a b = ∑ j ∈ s, D.weight a b j := by
  apply Finset.sum_subset
  · intro j hj; exact hs _ (by simpa using hj)
  · intro j _ hj
    have : ¬ D.k < D.d j a b := fun h => hj (by simpa using h)
    unfold weight; omega

lemma cost_move (g : G) (a b : X) : D.cost (g • a) (g • b) = D.cost a b := by
  unfold cost
  symm
  apply Finset.sum_bij (fun i _ => g • i)
  · intro j hj; simpa [D.inv] using hj
  · intros i _ j _ he; exact MulAction.injective g he
  · intro i hi
    refine ⟨g⁻¹ • i, ?_, smul_inv_smul ..⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
    rwa [← D.inv g, smul_inv_smul]
  · intro i hi; simp [weight, D.inv]

lemma cost_add (h : 4 * D.k < D.d i a b) :
    D.cost a b = D.cost a i + D.cost i b + (D.d i a b - 4 * D.k) := by
  classical
  let s := insert i ((D.fin a b).toFinset ∪ (D.fin a i).toFinset ∪ (D.fin i b).toFinset)
  rw [D.cost_eq (s := s) (by intros; simp [s, *]), D.cost_eq (s := s) (a := a) (b := i)
    (by intros; simp [s, *]), D.cost_eq (s := s) (a := i) (b := b) (by intros; simp [s, *])]
  have hsum : (∑ j ∈ s, if j = i then D.d i a b - 4 * D.k else 0) = D.d i a b - 4 * D.k := by
    simp [s]
  rw [← hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j; simp [weight, D.zero, D.symm i a i]
  rw [ite_eq_right hj]
  unfold weight
  have := D.tri (Ne.symm hj) a b
  by_cases ha : D.k < D.d i j a
  · have ha' := D.opp ha
    rw [D.strong ha b |>.symm, D.symm j a i, ha']; omega
  rw [D.symm i a j] at this
  have hb : D.k < D.d i j b := by omega
  have hb' := D.opp hb
  rw [← D.rev hb a, hb']; omega

lemma cost_le (i a b : X) : D.cost a b ≤ D.cost a i + D.cost i b + D.d i a b + 8 * D.k := by
  classical
  have pick (a b : X) : ∃ v, ∀ j, D.corner a b i j → j = v := by
    by_cases h : ∃ j, D.corner a b i j
    · obtain ⟨j, hj⟩ := h; exact ⟨j, fun _ h => D.corner_unique h hj⟩
    exact ⟨i, fun j hj => (h ⟨j, hj⟩).elim⟩
  obtain ⟨u, hu⟩ := pick a b
  obtain ⟨v, hv⟩ := pick b a
  let s := insert v (insert u (insert i
    ((D.fin a b).toFinset ∪ (D.fin a i).toFinset ∪ (D.fin i b).toFinset)))
  have sum (x : X) (hx : x ∈ s) (n : ℕ) : n = ∑ j ∈ s, if j = x then n else 0 := by simp [hx]
  rw [D.cost_eq (s := s) (by intros; simp [s, *]), D.cost_eq (s := s) (a := a) (b := i)
    (by intros; simp [s, *]), D.cost_eq (s := s) (a := i) (b := b) (by intros; simp [s, *]),
    show 8 * D.k = 4 * D.k + 4 * D.k by omega, ← add_assoc]
  rw [sum i (by simp [s]) (D.d i a b)]
  conv_rhs =>
    arg 1
    arg 2
    rw [sum u (by simp [s]) (4 * D.k)]
  conv_rhs =>
    arg 2
    rw [sum v (by simp [s]) (4 * D.k)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  unfold weight
  by_cases hj : j = i
  · subst j; rw [ite_eq_left rfl]; omega
  have ht := D.tri hj a b
  by_cases hj' : j = u
  · rw [ite_eq_left hj']; omega
  by_cases hj'' : j = v
  · rw [ite_eq_left hj'']; omega
  have h1 : ¬D.corner a b i j := fun h => hj' (hu _ h)
  have h2 : ¬D.corner b a i j := fun h => hj'' (hv _ h)
  unfold corner at h1 h2
  rw [D.symm j b a, D.symm j b i, D.symm j i a] at h2
  omega

lemma cost_symm (x y : X) : D.cost x y = D.cost y x := by
  unfold cost
  apply Finset.sum_congr
  · ext; simp [D.symm _ x y]
  · intro j _; simp [weight, D.symm _ x y]

lemma short {H : Subgroup G} (hy : ∀ g ∈ H, D.cost a b ≤ D.cost a (g • b))
    (hi : i ∈ D.active) (hh : D.rot i ≤ H) : D.d i a b ≤ 62 * D.k := by
  by_contra! hd
  obtain ⟨g, hg, hj⟩ := D.reduce hi a b
  have eq := D.cost_move g i b
  rw [D.fix hg] at eq
  have := hy g (hh hg)
  have := D.cost_le i a (g • b)
  have := D.cost_add (show 4 * D.k < D.d i a b by omega)
  omega

lemma min_rep (H : Subgroup G) (a b : X) :
    ∃ h ∈ H, ∀ g ∈ H, D.cost a (h • b) ≤ D.cost a (g • h • b) := by
  classical
  have aux : ∃ n, ∃ h ∈ H, D.cost a (h • b) = n := ⟨_, 1, H.one_mem, rfl⟩
  obtain ⟨h, hh, e⟩ := Nat.find_spec aux
  exact ⟨h, hh, fun g hg =>
    e.trans_le (Nat.find_min' aux ⟨g * h, H.mul_mem hg hh, by rw [mul_smul]⟩)⟩

def hull (W : Set X) := Subgroup.closure {g | ∃ i ∈ W, g ∈ D.rot i}

lemma sub_hull (hi : i ∈ W) : D.rot i ≤ D.hull W :=
  fun _ h => Subgroup.subset_closure ⟨i, hi, h⟩

structure Mill (W : Set X) : Prop where
  acts : W ⊆ D.active
  stable : ∀ ⦃g⦄, g ∈ D.hull W → ∀ ⦃i⦄, i ∈ W → g • i ∈ W
  flat : ∀ ⦃i⦄, i ∈ D.active → i ∉ W → ∀ ⦃a⦄, a ∈ W → ∀ ⦃b⦄, b ∈ W → D.d i a b ≤ 4 * D.k
  big : ∀ ⦃g⦄, g ∈ D.hull W → g ≠ 1 → ∀ ⦃x⦄, x ∉ W → ∃ i ∈ W, 90 * D.k < D.d i x (g • x)

lemma mem_orbit {H : Subgroup G} {v y : X} : y ∈ MulAction.orbit H v ↔ ∃ h ∈ H, h • v = y :=
  ⟨fun ⟨h, e⟩ => ⟨h.1, h.2, e⟩, fun ⟨h, hh, e⟩ => ⟨⟨h, hh⟩, e⟩⟩

variable {v : X}
lemma near_exists (M : D.Mill W) (hw : w ∈ W) (ha : a ∈ D.active) (ha' : a ∉ W) :
    ∃ v ∈ D.active, v ∉ W ∧ ∀ i ∈ D.active, i ∉ W → ∀ x ∈ W, D.d i x v ≤ 4 * D.k := by
  classical
  -- Minimise the number of separators above the convexity threshold.
  let P (v : X) := D.piv w v (2 * D.k) \ W
  have fin (v : X) : (P v).Finite := (D.piv_fin (by omega : D.k ≤ 2 * D.k) w v).sdiff
  have ex : ∃ n, ∃ v ∈ D.active, v ∉ W ∧ (P v).ncard = n := ⟨_, a, ha, ha', rfl⟩
  obtain ⟨v, hv, hv', e⟩ := Nat.find_spec ex
  by_cases hgood : ∀ i ∈ D.active, i ∉ W → ∀ x ∈ W, D.d i x v ≤ 4 * D.k
  · exact ⟨v, hv, hv', hgood⟩
  push Not at hgood
  obtain ⟨i, hi, hi', x, hx, hd⟩ := hgood
  by_cases h : 2 * D.k < D.d i w v
  · have lt : P i ⊂ P v := by
      refine ⟨fun j hj => ⟨D.split (by omega) h (.inl hj.1), hj.2⟩, fun hle => ?_⟩
      have := (hle (show i ∈ P v from ⟨⟨hi, h⟩, hi'⟩)).1.2
      rw [D.symm, D.zero] at this; omega
    exact False.elim ((Set.ncard_lt_ncard lt (fin v)).not_ge
      (e.trans_le (Nat.find_min' ex ⟨i, hi, hi', rfl⟩)))
  refine ⟨i, hi, hi', fun j hj hj' y hy => ?_⟩
  by_contra! hji
  have hwi : 0 < D.d j w i := by
    have := M.flat hj hj' hy hw
    have := D.tri (show j ≠ w from fun e => hj' (e.symm ▸ hw)) y i
    omega
  have hxi : 0 < D.d j x i := by
    have := M.flat hj hj' hy hx
    have := D.tri (show j ≠ x from fun e => hj' (e.symm ▸ hx)) y i
    omega
  have h1 : D.d i j x ≤ D.k := by
    by_contra! hh
    have := D.opp hh
    rw [D.symm j i x] at this; omega
  have h2 : D.d i j w ≤ D.k := by
    by_contra! hh
    have := D.opp hh
    rw [D.symm j i w] at this; omega
  have := D.tri (D.right hwi).symm x w
  rw [D.symm i x j] at this
  have := D.tri (show i ≠ w from fun e => hi' (e.symm ▸ hw)) x v
  omega

variable {Z : Set X} {o : Option X}

structure Patch (W Z : Set X) : Prop extends D.Mill W where
  za : Z ⊆ D.active
  out : ∀ ⦃i⦄, i ∈ Z → i ∉ W
  zs : ∀ ⦃g⦄, g ∈ D.hull W → ∀ ⦃i⦄, i ∈ Z → g • i ∈ Z
  thin : ∀ ⦃i⦄, i ∈ D.active → i ∉ W → ∀ ⦃a⦄, a ∈ W ∪ Z → ∀ ⦃b⦄, b ∈ W ∪ Z → D.d i a b ≤ 4 * D.k
  sep : ∀ ⦃i⦄, i ∈ Z → ∀ ⦃j⦄, j ∈ Z → i ≠ j → ∃ r ∈ W, 90 * D.k < D.d r i j

lemma patch (M : D.Mill W) (hv : v ∈ D.active) (hout : v ∉ W)
    (hn : ∀ i ∈ D.active, i ∉ W → ∀ x ∈ W, D.d i x v ≤ 4 * D.k) :
    D.Patch W (MulAction.orbit (D.hull W) v) := by
  let H := D.hull W
  let Z := MulAction.orbit H v
  have near (j : X) (hj : j ∈ Z) (i : X) (hi : i ∈ D.active) (hi' : i ∉ W)
      (x : X) (hx : x ∈ W) : D.d i x j ≤ 4 * D.k := by
    obtain ⟨g, hg, rfl⟩ := mem_orbit.mp hj
    rw [← D.inv g⁻¹, inv_smul_smul]
    refine hn _ ((D.act ..).mpr hi) (fun h => hi' ?_) _ (M.stable (H.inv_mem hg) hx)
    simpa using M.stable hg h
  have sep (i : X) (hi : i ∈ Z) (j : X) (hj : j ∈ Z) (ne : i ≠ j) :
      ∃ r ∈ W, 90 * D.k < D.d r i j := by
    obtain ⟨g, hg, rfl⟩ := mem_orbit.mp hi
    obtain ⟨h, hh, rfl⟩ := mem_orbit.mp hj
    have hn' : g⁻¹ * h ≠ 1 := fun e => ne (by rw [inv_mul_eq_one.mp e])
    obtain ⟨r, hr, hd⟩ := M.big (H.mul_mem (H.inv_mem hg) hh) hn' hout
    rw [mul_smul, ← D.inv g, smul_inv_smul] at hd
    exact ⟨_, M.stable hg hr, hd⟩
  refine
    { toMill := M, za := ?_, out := ?_, zs := ?_, thin := ?_,
      sep := fun {i} hi {j} => sep i hi j }
  · intro _ hz; obtain ⟨g, _, rfl⟩ := mem_orbit.mp hz; exact (D.act ..).mpr hv
  · intro _ hz h; obtain ⟨g, hg, rfl⟩ := mem_orbit.mp hz
    exact hout (by simpa using M.stable (H.inv_mem hg) h)
  · intro g hg _ hz; obtain ⟨h, hh, rfl⟩ := mem_orbit.mp hz
    exact mem_orbit.mpr ⟨_, H.mul_mem hg hh, mul_smul ..⟩
  · rintro i hi hi' a (ha | ha) b (hb | hb)
    · exact M.flat hi hi' ha hb
    · exact near b hb i hi hi' a ha
    · rw [D.symm]; exact near a ha i hi hi' b hb
    by_cases e : a = b
    · rw [e, D.self]; omega
    obtain ⟨r, hr, hd⟩ := sep a ha b hb e
    rcases D.fork (show 2 * D.k < D.d r a b by omega) i (fun e => hi' (e.symm ▸ hr)) with h | h
    · rw [h]; exact near b hb i hi hi' r hr
    · rw [D.symm, h]; exact near a ha i hi hi' r hr

inductive Word (W Z : Set X) : Option X → G → Prop
  | nil {g : G} (h : g ∈ D.hull W) : Word W Z none g
  | cons {i : X} {g : G} {o : Option X} {h : G} (hi : i ∈ Z) (hg : g ∈ D.rot i) (hn : g ≠ 1)
      (hd : o ≠ some i) (w : Word W Z o h) : Word W Z (some i) (g * h)

lemma mul_rot (hi : i ∈ Z) (hg : g ∈ D.rot i) (ww : D.Word W Z o h) :
    ∃ t, D.Word W Z t (g * h) := by
  by_cases he : g = 1
  · rw [he, one_mul]; exact ⟨_, ww⟩
  by_cases e : o = some i
  · subst o
    cases ww with
    | @cons _ l t f _ hl _ hne w =>
      rw [← mul_assoc]
      by_cases hgl : g * l = 1
      · rw [hgl, one_mul]; exact ⟨_, w⟩
      exact ⟨_, .cons hi ((D.rot i).mul_mem hg hl) hgl hne w⟩
  exact ⟨_, .cons hi hg he e ww⟩

lemma move_word (M : D.Patch W Z) (hg : g ∈ D.hull W) (ww : D.Word W Z o h) :
    D.Word W Z (o.map (g • ·)) (g * h) := by
  induction ww with
  | nil h => exact .nil ((D.hull W).mul_mem hg h)
  | @cons i f o h hi hf hn hd w ih =>
    rw [show g * (f * h) = g * f * g⁻¹ * (g * h) by simp [mul_assoc]]
    apply Word.cons (M.zs hg hi) (D.conj g hf) _ _ ih
    · intro e
      exact hn (by simpa [mul_assoc] using congrArg (fun a => g⁻¹ * a * g) e)
    · cases o with
      | none => simp
      | some j => exact fun he => hd (congrArg some (MulAction.injective g (Option.some.inj he)))

lemma spell (M : D.Patch W Z) (hg : g ∈ D.hull (W ∪ Z)) : ∃ o, D.Word W Z o g := by
  have aux {i g h} (hi : i ∈ W ∪ Z) (hg : g ∈ D.rot i) (hh : ∃ o, D.Word W Z o h) :
      ∃ o, D.Word W Z o (g * h) := by
    obtain ⟨o, ho⟩ := hh
    rcases hi with hi | hi
    · exact ⟨_, D.move_word M (D.sub_hull hi hg) ho⟩
    · exact D.mul_rot hi hg ho
  unfold hull at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨_, .nil (Subgroup.one_mem _)⟩
  | mul_left x hx y _ ih => obtain ⟨i, hi, hx⟩ := hx; exact aux hi hx ih
  | inv_mul_cancel x hx y _ ih => obtain ⟨i, hi, hx⟩ := hx; exact aux hi ((D.rot i).inv_mem hx) ih

def spread (B : Set X) := {y | ∃ g ∈ D.hull B, ∃ x ∈ B, g • x = y}

lemma inside {B : Set X} (h : x ∈ B) : x ∈ D.spread B := ⟨1, Subgroup.one_mem _, x, h, one_smul ..⟩

lemma carry {B : Set X} (hg : g ∈ D.hull B) (hx : x ∈ D.spread B) : g • x ∈ D.spread B := by
  obtain ⟨h, hh, y, hy, rfl⟩ := hx
  exact ⟨g * h, (D.hull B).mul_mem hg hh, y, hy, mul_smul ..⟩

lemma hull_spread (B : Set X) : D.hull (D.spread B) = D.hull B := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro g ⟨_, ⟨h, hh, y, hy, rfl⟩, hg⟩
    have he := D.conj h⁻¹ hg
    rw [inv_smul_smul, inv_inv] at he
    have := (D.hull B).mul_mem ((D.hull B).mul_mem hh (D.sub_hull hy he)) ((D.hull B).inv_mem hh)
    simpa [mul_assoc] using this
  · apply (Subgroup.closure_le _).mpr
    rintro g ⟨y, hy, hg⟩; exact D.sub_hull (D.inside hy) hg

/-- A rotation moves an input with small projection to the opposite sector. -/
lemma turn (M : D.Patch W Z) (hi : i ∈ Z) (hg : g ∈ D.rot i) (hg' : g ≠ 1)
    (hx : i ≠ x) (hd : ∀ y ∈ W ∪ Z, D.d i y x ≤ 66 * D.k) :
    ∀ y ∈ W ∪ Z, i ≠ y → 30 * D.k < D.d i y (g • x) := by
  intro y hy hne
  have := D.jump (M.za hi) hg hg' x hx
  have := D.tri hne x (g • x)
  rw [D.symm i x y] at this
  have := D.kp
  have := hd y hy
  omega

lemma facing (M : D.Patch W Z) (hi : i ∈ Z) (hj : j ∈ Z)
    (h : 30 * D.k < D.d j i x) : ∀ y ∈ W ∪ Z, D.d i y x ≤ 4 * D.k := by
  intro y hy
  rw [← D.rev (show D.k < D.d j i x by omega)]
  exact M.thin (M.za hi) (M.out hi) hy (.inr hj)

lemma approach (M : D.Patch W Z) {x : X} (hx : x ∈ W ∪ Z) (ww : D.Word W Z o g)
    (hi : i ∈ Z) (hne : o ≠ some i) : ∀ y ∈ W ∪ Z, D.d i y (g • x) ≤ 4 * D.k := by
  induction ww generalizing i with
  | nil hg =>
    intro y hy
    apply M.thin (M.za hi) (M.out hi) hy
    rcases hx with hx | hx
    · exact .inl (M.stable hg hx)
    · exact .inr (M.zs hg hx)
  | @cons j f o h hj hf hf' ho w ih =>
    rw [mul_smul]
    have ne : j ≠ i := fun e => hne (congrArg some e)
    by_cases e : j = h • x
    · rw [← e, D.fix hf]; exact fun y hy => M.thin (M.za hi) (M.out hi) hy (.inr hj)
    exact D.facing M hi hj (D.turn M hj hf hf' e
      (fun y hy => by have := ih hj ho y hy; omega) i (.inr hi) ne)

lemma old_mem {B : Set X} (h : W ⊆ B) : D.hull W ≤ D.hull B := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨i, hi, hg⟩; exact D.sub_hull (h hi) hg

lemma outside {B : Set X} (hg : g ∈ D.hull B) (hx : x ∉ D.spread B) : g • x ∉ D.spread B := by
  intro h; exact hx (by simpa using D.carry ((D.hull B).inv_mem hg) h)

lemma word_mem (ww : D.Word W Z o g) : g ∈ D.hull (W ∪ Z) := by
  induction ww with
  | nil h => exact D.old_mem Set.subset_union_left h
  | cons hi hg _ _ _ ih =>
    exact (D.hull (W ∪ Z)).mul_mem (D.sub_hull (W := W ∪ Z) (Or.inr hi) hg) ih

lemma flat_word (M : D.Patch W Z) (ww : D.Word W Z o g) (hx : x ∈ W ∪ Z)
    (hr : r ∈ D.active) (hr' : r ∉ D.spread (W ∪ Z)) (hy : y ∈ W ∪ Z) :
    D.d r y (g • x) ≤ 4 * D.k := by
  induction ww generalizing y r with
  | nil hg =>
    apply M.thin hr (fun he => hr' (D.inside (.inl he))) hy
    rcases hx with hx | hx
    · exact .inl (M.stable hg hx)
    · exact .inr (M.zs hg hx)
  | @cons i g o h hi hg hn ho w ih =>
    rw [mul_smul]
    have hi' : i ∈ W ∪ Z := .inr hi
    have hri : r ≠ i := by rintro rfl; exact hr' (D.inside hi')
    have hb := M.thin hr (fun he => hr' (D.inside (.inl he))) hy hi'
    by_cases he : i = h • x
    · rw [← he, D.fix hg]; exact hb
    by_cases hyi : i = y
    · rw [← hyi, ← D.inv g⁻¹, D.fix ((D.rot i).inv_mem hg), inv_smul_smul]
      exact ih ((D.act ..).mpr hr) (D.outside ((D.hull _).inv_mem (D.sub_hull hi' hg)) hr') hi'
    have hd := D.turn M hi hg hn he
      (fun z hz => by have := D.approach M hx w hi ho z hz; omega) y hy hyi
    rcases D.fork (show 2 * D.k < D.d i y (g • h • x) by omega) r hri with h₁ | h₂
    · rw [h₁, ← D.inv g⁻¹, D.fix ((D.rot i).inv_mem hg), inv_smul_smul]
      exact ih ((D.act ..).mpr hr) (D.outside ((D.hull _).inv_mem (D.sub_hull hi' hg)) hr') hi'
    · rw [D.symm, h₂, D.symm]; exact hb

lemma flat_new (M : D.Patch W Z) (hr : r ∈ D.active) (hr' : r ∉ D.spread (W ∪ Z))
    (ha : a ∈ D.spread (W ∪ Z)) (hb : b ∈ D.spread (W ∪ Z)) : D.d r a b ≤ 4 * D.k := by
  obtain ⟨g, hg, y, hy, rfl⟩ := ha
  obtain ⟨h, hh, x, hx, rfl⟩ := hb
  obtain ⟨o, ww⟩ := D.spell M ((D.hull _).mul_mem ((D.hull _).inv_mem hg) hh)
  rw [← D.inv g⁻¹, inv_smul_smul, ← mul_smul]
  exact D.flat_word M ww hx ((D.act ..).mpr hr) (D.outside ((D.hull _).inv_mem hg) hr') hy

/-- Point x has bounded projections at all the new centres. -/
def Small (W Z : Set X) (x : X) := ∀ i ∈ Z, ∀ y ∈ W ∪ Z, D.d i y x ≤ 66 * D.k

def Deep (W : Set X) (i x : X) := ∀ r ∈ W, ∀ y, D.d r x y = D.d r i y

def Hit (B : Set X) (x y : X) := ∃ i ∈ B, 90 * D.k < D.d i x y

lemma hit_shift {B : Set X} (hg : g ∈ D.hull B) (h : D.Hit (D.spread B) x y) :
    D.Hit (D.spread B) (g • x) (g • y) := by
  obtain ⟨i, hi, h⟩ := h; exact ⟨_, D.carry hg hi, by rwa [D.inv]⟩

lemma deep_hit (M : D.Patch W Z) (hi : i ∈ Z) (hj : j ∈ Z) (hne : i ≠ j)
    (hx : D.Deep W i x) (hy : D.Deep W j y) : D.Hit (D.spread (W ∪ Z)) x y := by
  obtain ⟨r, hr, hd⟩ := M.sep hi hj hne
  exact ⟨r, D.inside (.inl hr), by rw [hx r hr, D.symm, hy r hr, D.symm]; exact hd⟩

lemma go_deep (h : ∀ r ∈ W, D.k < D.d i r x) : D.Deep W i x :=
  fun r hr y => (D.strong (h r hr) y).symm

lemma small_move (M : D.Patch W Z) (hx : D.Small W Z x) (hg : g ∈ D.hull W) :
    D.Small W Z (g • x) := by
  intro i hi y hy
  rw [← D.inv g⁻¹, inv_smul_smul]
  have hm := (D.hull W).inv_mem hg
  apply hx _ (M.zs hm hi)
  exact hy.elim (fun h => .inl (M.stable hm h)) (fun h => .inr (M.zs hm h))

lemma word_small (M : D.Patch W Z) (hx : D.Small W Z x) (hx' : x ∉ D.spread (W ∪ Z))
    (ww : D.Word W Z o g) (hi : i ∈ Z) (hne : o ≠ some i) :
    ∀ y ∈ W ∪ Z, D.d i y (g • x) ≤ 66 * D.k := by
  induction ww generalizing i with
  | nil hg => exact D.small_move M hx hg _ hi
  | @cons j f o h hj hf hf' ho w ih =>
    rw [mul_smul]
    have ne : j ≠ i := fun e => hne (congrArg some e)
    have e : j ≠ h • x := fun he => D.outside (D.word_mem w) hx' (he ▸ D.inside (.inr hj))
    have hd := D.facing M hi hj (D.turn M hj hf hf' e (ih hj ho) i (.inr hi) ne)
    exact fun y hy => by have := hd y hy; omega

lemma word_deep (M : D.Patch W Z) (hx : D.Small W Z x) (hx' : x ∉ D.spread (W ∪ Z))
    (ww : D.Word W Z (some i) g) : D.Deep W i (g • x) := by
  cases ww with
  | @cons j f o h hj hf hf' ho w =>
    rw [mul_smul]
    apply D.go_deep
    intro r hr
    have e : i ≠ h • x := fun he => D.outside (D.word_mem w) hx' (he ▸ D.inside (.inr hj))
    have := D.turn M hj hf hf' e (D.word_small M hx hx' w hj ho) r (.inl hr)
      (fun he => M.out hj (he.symm ▸ hr))
    omega

lemma deep_move (M : D.Patch W Z) (hx : D.Deep W i x) (hg : g ∈ D.hull W) :
    D.Deep W (g • i) (g • x) := by
  intro r hr y
  rw [← D.inv g⁻¹, ← D.inv g⁻¹ r (g • i), inv_smul_smul, inv_smul_smul]
  exact hx _ (M.stable ((D.hull _).inv_mem hg) hr) _

lemma main_hit (M : D.Patch W Z) (hx : D.Small W Z x) (hx' : x ∉ D.spread (W ∪ Z))
    (ww : D.Word W Z o g) (hg : g ≠ 1) : D.Hit (D.spread (W ∪ Z)) x (g • x) := by
  cases ww with
  | nil h =>
    obtain ⟨i, hi, hd⟩ := M.big h hg (show x ∉ W from fun h => hx' (D.inside (.inl h)))
    exact ⟨i, D.inside (.inl hi), hd⟩
  | @cons i f t h hi hf hf' hne w =>
    have fi := (D.rot i).inv_mem hf
    have fx : i ≠ x := fun e => hx' (e ▸ D.inside (.inr hi))
    have df : D.Deep W i (f⁻¹ • x) := by
      apply D.go_deep
      intro r hr
      have := D.turn M hi fi (inv_ne_one.mpr hf') fx (hx i hi) r (.inl hr)
        (fun e => M.out hi (e.symm ▸ hr))
      omega
    have df' := D.word_deep M hx hx' (Word.cons hi hf hf' hne w)
    have pass : D.Hit (D.spread (W ∪ Z)) (f⁻¹ • x) (h • x) →
        D.Hit (D.spread (W ∪ Z)) x ((f * h) • x) := by
      intro hh
      simpa [mul_smul] using D.hit_shift (D.sub_hull (show i ∈ W ∪ Z from .inr hi) hf) hh
    cases t with
    | some j =>
      have hj : j ∈ Z := by cases w; assumption
      exact pass (D.deep_hit M hi hj (fun e => hne (congrArg some e.symm)) df
        (D.word_deep M hx hx' w))
    | none =>
      cases w with
      | nil hh =>
        by_cases e : h = 1
        · rw [e, mul_one]
          exact ⟨i, D.inside (.inr hi), by
            have := D.jump (M.za hi) hf hf' x fx; have := D.kp; omega⟩
        have hhi : i ≠ h • i := by
          obtain ⟨r, _, hd⟩ := M.big hh e (M.out hi); exact D.ends hd
        by_cases dx : D.Deep W i x
        · exact pass (D.deep_hit M hi (M.zs hh hi) hhi df (D.deep_move M dx hh))
        by_cases dy : D.Deep W i (h • x)
        · have hin := (D.hull W).inv_mem hh
          have dx' := D.deep_move M dy hin
          rw [inv_smul_smul] at dx'
          exact D.deep_hit M (M.zs hin hi) hi (fun he => hhi (inv_smul_eq_iff.mp he)) dx' df'
        have low (y : X) (hn : ¬D.Deep W i y) : ∃ r ∈ W, D.d i r y ≤ D.k := by
          by_contra! hp; exact hn (D.go_deep hp)
        obtain ⟨r, hr, hrx⟩ := low x dx
        obtain ⟨s, hs, hsy⟩ := low (h • x) dy
        have hix : i ≠ h • x := by
          intro he
          have hmem := M.zs ((D.hull W).inv_mem hh) (show h • x ∈ Z from he ▸ hi)
          rw [inv_smul_smul] at hmem
          exact hx' (D.inside (.inr hmem))
        have := M.flat (M.za hi) (M.out hi) hr hs
        have := D.tri (show i ≠ s from fun e => M.out hi (e.symm ▸ hs)) r (h • x)
        have := D.tri (show i ≠ r from fun e => M.out hi (e.symm ▸ hr)) x (h • x)
        rw [D.symm i x r] at this
        have := D.tri fx (h • x) (f • h • x)
        rw [D.symm i (h • x) x] at this
        have := D.jump (M.za hi) hf hf' _ hix
        have := D.kp
        exact ⟨i, D.inside (.inr hi), by rw [mul_smul]; omega⟩

lemma enlarge (M : D.Patch W Z) (hw : w ∈ W) : D.Mill (D.spread (W ∪ Z)) := by
  refine ⟨?_, ?_, fun {_} hr hr' {_} ha {_} hb => D.flat_new M hr hr' ha hb, ?_⟩
  · rintro _ ⟨g, _, y, hy, rfl⟩
    exact (D.act ..).mpr (hy.elim (fun h => M.acts h) (fun h => M.za h))
  · rw [D.hull_spread]; exact fun {_} hg {_} hx => D.carry hg hx
  · rw [D.hull_spread]
    intro g hg hg' x hx
    let H := D.hull (W ∪ Z)
    obtain ⟨h, hh, hmin⟩ := D.min_rep H w x
    have hs : D.Small W Z (h • x) := by
      intro i hi y hy
      have hi' := M.out hi
      have := D.short hmin (M.za hi) (D.sub_hull (show i ∈ W ∪ Z from .inr hi))
      have := M.thin (M.za hi) hi' hy (show w ∈ W ∪ Z from .inl hw)
      have := D.tri (show i ≠ w from fun e => hi' (e.symm ▸ hw)) y (h • x)
      omega
    obtain ⟨o, ww⟩ := D.spell M (H.mul_mem (H.mul_mem hh hg) (H.inv_mem hh))
    have ne : h * g * h⁻¹ ≠ 1 := fun e =>
      hg' (by simpa [mul_assoc] using congrArg (fun a => h⁻¹ * a * h) e)
    have hit := D.main_hit M hs (D.outside hh hx) ww ne
    have hit' := D.hit_shift (H.inv_mem hh) hit
    simp only [mul_smul, inv_smul_smul] at hit'
    exact hit'

lemma union {C : Set (Set X)} (hm : ∀ W ∈ C, D.Mill W) (hc : IsChain (· ⊆ ·) C)
    (hn : C.Nonempty) : D.Mill (⋃₀ C) := by
  have group_mem (g : G) (hg : g ∈ D.hull (⋃₀ C)) : ∃ W ∈ C, g ∈ D.hull W := by
    unfold hull at hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨i, ⟨W, hW, hi⟩, h⟩ := h; exact ⟨W, hW, D.sub_hull hi h⟩
    | one => obtain ⟨W, hW⟩ := hn; exact ⟨W, hW, Subgroup.one_mem _⟩
    | mul g h _ _ hg hh =>
      obtain ⟨W, hW, hw⟩ := hg; obtain ⟨Z, hZ, hz⟩ := hh
      obtain ⟨B, hB, hwb, hzb⟩ := hc.directedOn W hW Z hZ
      exact ⟨B, hB, (D.hull B).mul_mem (D.old_mem hwb hw) (D.old_mem hzb hz)⟩
    | inv g _ hg => obtain ⟨W, hW, hw⟩ := hg; exact ⟨W, hW, Subgroup.inv_mem _ hw⟩
  constructor
  · rintro a ⟨W, hW, ha⟩; exact (hm _ hW).acts ha
  · rintro g hg i ⟨W, hW, hi⟩
    obtain ⟨Z, hZ, hz⟩ := group_mem g hg
    obtain ⟨B, hB, hwb, hzb⟩ := hc.directedOn W hW Z hZ
    exact ⟨B, hB, (hm _ hB).stable (D.old_mem hzb hz) (hwb hi)⟩
  · rintro i hi hi' a ⟨W, hW, ha⟩ b ⟨Z, hZ, hb⟩
    obtain ⟨B, hB, hwb, hzb⟩ := hc.directedOn W hW Z hZ
    exact (hm _ hB).flat hi (fun h => hi' ⟨B, hB, h⟩) (hwb ha) (hzb hb)
  · intro g hg hg' x hx
    obtain ⟨W, hW, hw⟩ := group_mem g hg
    obtain ⟨i, hi, hd⟩ := (hm _ hW).big hw hg' (show x ∉ W from fun h => hx ⟨W, hW, h⟩)
    exact ⟨i, ⟨W, hW, hi⟩, hd⟩

lemma singleton (hw : w ∈ D.active) : D.Mill {w} := by
  have le : D.hull {w} ≤ D.rot w := by
    apply (Subgroup.closure_le _).mpr
    rintro g ⟨i, hi, hg⟩
    rwa [Set.mem_singleton_iff.mp hi] at hg
  refine ⟨Set.singleton_subset_iff.mpr hw, ?_, ?_, ?_⟩
  · rintro g hg i (rfl : i = w); exact Set.mem_singleton_iff.mpr (D.fix (le hg))
  · rintro i _ _ a (rfl : a = w) b (rfl : b = a); rw [D.self]; omega
  · intro g hg hg' x hx
    have := D.jump hw (le hg) hg' x (fun he => hx (Set.mem_singleton_iff.mpr he.symm))
    exact ⟨w, rfl, by have := D.kp; omega⟩

/-- Strong Greendlinger property for the subgroup generated by the rotations at active centres. -/
theorem greendlinger (hw : w ∈ D.active) : D.Mill D.active := by
  obtain ⟨W, hle, hmax⟩ := zorn_subset_nonempty {V | D.Mill V}
    (fun C hC hc hn =>
      ⟨⋃₀ C, D.union (fun _ h => hC h) hc hn, fun _ h => Set.subset_sUnion_of_mem h⟩)
    {w} (D.singleton hw)
  have M : D.Mill W := hmax.prop
  suffices D.active ⊆ W by rwa [Set.Subset.antisymm this M.acts]
  intro a ha
  by_contra h
  have hw' : w ∈ W := hle rfl
  obtain ⟨v, hv, hv', hn⟩ := D.near_exists M hw' ha h
  have hle' := hmax.le_of_ge (D.enlarge (D.patch M hv hv' hn) hw') (show W ⊆ D.spread _ from
    fun _ h => D.inside (.inl h))
  exact hv' (hle' (D.inside (.inr (mem_orbit.mpr ⟨1, Subgroup.one_mem _, one_smul ..⟩))))

/-- A point of minimum displacement cannot see one and the same long
projection in both the forwards and backwards step. -/
lemma no_spike (hmin : ∀ z, z ∈ D.active → D.cost x (g • x) ≤ D.cost z (g • z))
    (hi : i ∈ D.active) (h1 : 4 * D.k < D.d i x (g • x))
    (h2 : 4 * D.k < D.d i x (g⁻¹ • x)) : False := by
  have h3 := h2
  rw [← D.inv g, smul_inv_smul, D.symm] at h3
  have ht := D.cost_add h1
  have hl := hmin i hi
  by_cases he : i = g • i
  · rw [← he] at hl
    have := D.cost_le i i i
    have hz : D.cost i i = 0 := by simp [cost, weight, D.self]
    omega
  rcases D.fork (show 2 * D.k < D.d i x (g • x) by omega) _ (Ne.symm he) with hh | hh
  · have hd : 4 * D.k < D.d (g • i) i (g • x) := by rwa [← hh]
    have := D.cost_add hd
    omega
  · have hd : 4 * D.k < D.d (g • i) x i := by rw [D.symm, ← hh, D.symm]; exact h3
    have := D.cost_add hd
    rw [D.cost_symm (g • i) i] at this
    omega

lemma classify (hmin : ∀ z, z ∈ D.active → D.cost x (g • x) ≤ D.cost z (g • z))
    (hi : i ∈ D.active) :
    D.d i x (g • i) ≤ 4 * D.k ∨ D.d i x (g⁻¹ • i) ≤ 4 * D.k := by
  by_contra! h
  have h₁ := D.wing (show D.k < D.d i x (g • i) by have := h.1; omega) (g • x)
  rw [← D.inv g⁻¹, inv_smul_smul, inv_smul_smul, D.symm, ← D.inv g⁻¹ (g • i) x (g • x),
    inv_smul_smul, inv_smul_smul, D.symm i (g⁻¹ • x)] at h₁
  have h₂ := D.wing (show D.k < D.d i x (g⁻¹ • i) by have := h.2; omega) (g⁻¹ • x)
  rw [← D.inv g, smul_inv_smul, smul_inv_smul, D.symm, ← D.inv g (g⁻¹ • i) x (g⁻¹ • x),
    smul_inv_smul, smul_inv_smul, D.symm i (g • x)] at h₂
  exact D.no_spike hmin hi (h₂ ▸ h.1) (h₁ ▸ h.2)

def Ghosts := ∀ i ∈ D.active, ∀ a, i ≠ a → ∃ y, y ∉ D.active ∧
  (∀ b, D.d i y b = D.d i a b) ∧ ∀ j ∈ D.active, j ≠ i → ∀ b, D.d j y b = D.d j i b

def kernel := D.hull D.active

lemma normal (hg : g ∈ D.kernel) (h : G) : h * g * h⁻¹ ∈ D.kernel := by
  unfold kernel hull at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, hg⟩ := hg
    exact D.sub_hull ((D.act ..).mpr hi) (D.conj h hg)
  | one => simp
  | mul a b _ _ ha hb => simpa [mul_assoc] using (D.kernel.mul_mem ha hb)
  | inv a _ ha => simpa [mul_assoc] using (D.kernel.inv_mem ha)

lemma small_step (hx : x ∈ D.active) (hmin : ∀ f, f * g⁻¹ ∈ D.kernel → ∀ z ∈ D.active,
    D.cost x (g • x) ≤ D.cost z (f • z)) (hi : i ∈ D.active) : D.d i x (g • x) ≤ 62 * D.k := by
  apply D.short (H := D.kernel) _ hi (D.sub_hull hi)
  intro f hf
  rw [← mul_smul]
  exact hmin _ (by simpa using hf) _ hx

lemma reduce_step (hmin : ∀ f, f * g⁻¹ ∈ D.kernel → ∀ z ∈ D.active,
    D.cost x (g • x) ≤ D.cost z (f • z)) (hx : x ∈ D.active) :
    ∃ f, f * g⁻¹ ∈ D.kernel ∧ D.d x (f⁻¹ • x) (f • x) ≤ 50 * D.k ∧
      ∀ q, q * f⁻¹ ∈ D.kernel → ∀ z ∈ D.active, D.cost x (f • x) ≤ D.cost z (q • z) := by
  obtain ⟨t, ht, hd⟩ := D.reduce hx (g⁻¹ • x) (g • x)
  have hmem : t * g * g⁻¹ ∈ D.kernel := by simpa using (show t ∈ D.kernel from D.sub_hull hx ht)
  refine ⟨t * g, hmem, by rwa [mul_inv_rev, mul_smul, D.fix ((D.rot x).inv_mem ht), mul_smul], ?_⟩
  intro q hq z hz
  have hm := D.kernel.mul_mem hq hmem
  simp only [← mul_assoc] at hm
  rw [mul_smul, ← D.cost_move t⁻¹, D.fix ((D.rot x).inv_mem ht), inv_smul_smul]
  exact hmin q (by simpa [mul_assoc] using hm) z hz

lemma orbit_bound (hx : x ∈ D.active) (hmin : ∀ f, f * g⁻¹ ∈ D.kernel → ∀ z ∈ D.active,
    D.cost x (g • x) ≤ D.cost z (f • z)) (hh : D.d x (g⁻¹ • x) (g • x) ≤ 50 * D.k)
    (hfree : ∀ j ∈ D.active, j ≠ g • j) (hout : y ∉ D.active)
    (hya : ∀ b, D.d x y b = D.d x (g • x) b)
    (hy : ∀ j ∈ D.active, j ≠ x → ∀ b, D.d j y b = D.d j x b)
    (hi : i ∈ D.active) (n : ℕ) : D.d i y (g ^ n • y) ≤ 90 * D.k := by
  have point (i : X) (hi : i ∈ D.active) :
      D.d i y (g • i) ≤ 4 * D.k ∨ D.d i y (g⁻¹ • i) ≤ 4 * D.k := by
    by_cases he : i = x
    · subst i; left; rw [hya, D.self]; omega
    rw [hy i hi he, hy i hi he]
    exact D.classify (hmin g (by simp)) hi
  have step (i : X) (hi : i ∈ D.active) : D.d i y (g • y) ≤ 62 * D.k := by
    have hs : D.d (g • x) (g • y) y = D.d (g • x) (g • g • x) y := by
      rw [← D.inv g⁻¹, ← D.inv g⁻¹ (g • x) (g • g • x), inv_smul_smul, inv_smul_smul,
        inv_smul_smul, hya]
    by_cases he : i = g • x
    · subst i
      rw [D.symm, hs, D.symm]
      have he' := Ne.symm (hfree x hx)
      rw [hy _ hi he', ← D.inv g⁻¹, inv_smul_smul, inv_smul_smul]
      omega
    have he' : g⁻¹ • i ≠ x := fun e => he (inv_smul_eq_iff.mp e)
    rw [D.symm, ← D.inv g⁻¹, inv_smul_smul, hy _ ((D.act ..).mpr hi) he', ← D.inv g,
      smul_inv_smul, smul_inv_smul, D.symm]
    by_cases e : i = x
    · subst i; rw [hya, D.self]; omega
    rw [hy i hi e]; exact D.small_step hx hmin hi
  let u := g • i
  let v := g⁻¹ • i
  let p (m : ℕ) := g ^ m • y
  have pt (m : ℕ) : D.d i (p m) u ≤ 4 * D.k ∨ D.d i (p m) v ≤ 4 * D.k := by
    let j := (g ^ m)⁻¹ • i
    have h' := point j ((D.act ..).mpr hi)
    dsimp [p, u, v]
    rw [← D.inv (g ^ m)⁻¹, ← D.inv (g ^ m)⁻¹ i (g ^ m • y) (g⁻¹ • i), inv_smul_smul]
    have comm : Commute (g ^ m)⁻¹ g := ((Commute.refl g).pow_left m).inv_left
    rw [← mul_smul, comm.eq, mul_smul, ← mul_smul (g ^ m)⁻¹ g⁻¹, comm.inv_right.eq, mul_smul]
    exact h'
  have st (m : ℕ) : D.d i (p m) (p (m + 1)) ≤ 62 * D.k := by
    dsimp [p]; rw [pow_succ, mul_smul, ← D.inv (g ^ m)⁻¹, inv_smul_smul, inv_smul_smul]
    exact step _ ((D.act ..).mpr hi)
  have piv_ne : i ≠ u := hfree i hi
  have np (m : ℕ) : i ≠ p m := fun e =>
    hout ((D.act (g ^ m) y).mp (show p m ∈ D.active from e ▸ hi))
  have vp : i ≠ v := fun e => piv_ne (inv_smul_eq_iff.mp e.symm)
  have aux (a b : X) (ha : i ≠ a) (hb : i ≠ b) (pa : D.d i y a ≤ 4 * D.k)
      (cp : ∀ m, D.d i (p m) a ≤ 4 * D.k ∨ D.d i (p m) b ≤ 4 * D.k) :
      D.d i y (p n) ≤ 90 * D.k := by
    by_cases h : D.d i a b ≤ 70 * D.k
    · have := D.tri ha y (p n)
      have := D.tri hb a (p n)
      rw [D.symm i b (p n)] at this
      have := cp n
      rw [D.symm i (p n) a] at this; omega
    have hn (m : ℕ) : D.d i (p m) a ≤ 4 * D.k := by
      induction m with
      | zero => simpa [p] using pa
      | succ m ih =>
        apply (cp _).resolve_right
        intro hd
        have hm := np m
        have hm' := np (m + 1)
        have := D.tri hm a b
        have := D.tri hm' (p m) b
        have := st m
        rw [D.symm i (p m) a] at ih; omega
    have := D.tri ha y (p n)
    have := hn n
    rw [D.symm] at this; omega
  rcases point i hi with h | h
  · exact aux u v piv_ne vp h pt
  · exact aux v u vp piv_ne h (fun m => (pt m).symm)

theorem root_closed (hw : w ∈ D.active) (ghost : D.Ghosts)
    (stab : ∀ i ∈ D.active, ∀ g : G, i = g • i → g ∈ D.kernel)
    (tf : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1)
    {Q : Type} [Group Q] (f : G →* Q) (hf : f.ker = D.kernel)
    (g : G) (n : ℕ) (hn : n ≠ 0) (h : f g ^ n = 1) : f g = 1 := by
  classical
  by_contra hg
  have mem (z : G) : z ∈ D.kernel ↔ f z = 1 := by rw [← hf, MonoidHom.mem_ker]
  have ex : ∃ l, ∃ a : G, ∃ x ∈ D.active, f a = f g ∧ D.cost x (a • x) = l :=
    ⟨_, g, w, hw, rfl, rfl⟩
  obtain ⟨a, x, hx, he, hle⟩ := Nat.find_spec ex
  have hmin (q : G) (hq : q * a⁻¹ ∈ D.kernel) (z : X) (hz : z ∈ D.active) :
      D.cost x (a • x) ≤ D.cost z (q • z) := by
    rw [mem, map_mul, map_inv, he, mul_inv_eq_one] at hq
    exact hle.trans_le (Nat.find_min' ex ⟨q, z, hz, hq, rfl⟩)
  obtain ⟨b, hb, hd, hbmin⟩ := D.reduce_step hmin hx
  rw [mem, map_mul, map_inv, he, mul_inv_eq_one] at hb
  have hfree : ∀ i ∈ D.active, i ≠ b • i := fun i hi hi' =>
    hg (hb.symm.trans ((mem _).mp (stab i hi b hi')))
  obtain ⟨y, hy, hya, hyy⟩ := ghost x hx (b • x) (hfree x hx)
  have hm : b ^ n ∈ D.kernel := by rw [mem, map_pow, hb, h]
  have hne : b ^ n ≠ 1 := fun e => hg (by rw [← hb, tf b n hn e, map_one])
  obtain ⟨r, hr, hrd⟩ := (D.greendlinger hw).big hm hne hy
  exact hrd.not_ge (D.orbit_bound hx hbmin hd hfree hy hya hyy hr n)

end Data
end Wind

namespace Sharp
open Relation

/-- Integer projection data. Each object has its own choice of scale. -/
structure System (X : Type) where
  p : X → X → ℤ
  k : X → ℕ
  weak : ∀ {i j l}, i ≠ j → i ≠ l → j ≠ l →
    k i < (p i j - p i l).natAbs → (p j i - p j l).natAbs ≤ k j

namespace System
variable {X : Type} (D : System X) {i j l x y z a b c : X}

def far (x i j : X) (n : ℕ) : Prop :=
  i ≠ x ∧ i ≠ j ∧ n * D.k i < (D.p i x - D.p i j).natAbs

lemma near (h : D.far x i j 1) (hx : x ≠ j) :
    (D.p x i - D.p x j).natAbs ≤ D.k x :=
  D.weak h.1 h.2.1 hx (by simpa using h.2.2)

lemma opp (h : D.far x i j 1) : (D.p j x - D.p j i).natAbs ≤ D.k j := by
  obtain ⟨hi, hj, hd⟩ := h
  by_cases e : x = j
  · subst j; omega
  have := D.weak hj hi (Ne.symm e) (by omega)
  omega

lemma down {m n : ℕ} (h : D.far x i j n) (le : m ≤ n) : D.far x i j m :=
  ⟨h.1, h.2.1, lt_of_le_of_lt (Nat.mul_le_mul_right _ le) h.2.2⟩

lemma step (h : D.far x i j 3) (h' : D.far x j l 2) : D.far x i l 2 := by
  have a := D.opp (D.down h (by decide))
  have b := h'.2.2
  have c : i ≠ l := by rintro rfl; omega
  have d := D.weak h.2.1.symm h'.2.1 c (by omega)
  exact ⟨h.1, c, by have := h.2.2; omega⟩

lemma prior (h : TransGen (fun a b => D.far x a b 3) i j) : D.far x i j 2 := by
  induction h using TransGen.head_induction_on with
  | single h => exact D.down h (by decide)
  | head h _ ih => exact D.step h ih

lemma first (x : X) (s : Finset X) (hs : s.Nonempty) :
    ∃ u ∈ s, ∀ v ∈ s, ¬ D.far x v u 3 := by
  classical
  let r := TransGen (fun a b => D.far x a b 3)
  let A (y : X) := s.filter fun z => r z y
  obtain ⟨u, hu, hm⟩ := s.exists_min_image (fun y => (A y).card) hs
  refine ⟨u, hu, fun v hv h => ?_⟩
  have hlt : A v ⊂ A u := by
    constructor
    · intro w hw
      obtain ⟨hw, he⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw, TransGen.tail he h⟩
    · intro he
      have hh := he (show v ∈ A u from Finset.mem_filter.mpr ⟨hv, TransGen.single h⟩)
      exact (D.prior (Finset.mem_filter.mp hh).2).2.1 rfl
  exact (Nat.not_lt.mpr (hm v hv)) (Finset.card_lt_card hlt)

/-- Neighbours to be identified when looking out from x. -/
def edge (x y z : X) : Prop := x ≠ y ∧ x ≠ z ∧ (D.far x y z 8 ∨ D.far x z y 8)

lemma flip (h : D.edge x y z) : D.edge x z y := ⟨h.2.1, h.1, h.2.2.symm⟩

def walk (x : X) (s : Finset X) := ReflTransGen (fun y z => y ∈ s ∧ z ∈ s ∧ D.edge x y z)

lemma reverse {s : Finset X} (h : D.walk x s y z) : D.walk x s z y := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ReflTransGen.head ⟨he.2.1, he.1, D.flip he.2.2⟩ ih

/-- A connected collection has a member separating the root from all the rest. -/
lemma dominant (x : X) (s : Finset X) (a : X) (ha : a ∈ s) :
    ∃ u ∈ s, ∀ b ∈ s, D.walk x s a b → b = u ∨ D.far x u b 6 := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    obtain ⟨u, hu, hm⟩ := D.first x s ⟨a, ha⟩
    let t := s.erase u
    have ht := Finset.erase_ssubset hu
    have via (b : X) (hb : b ∈ s) (h : D.walk x s u b) :
        b = u ∨ ∃ c ∈ t, D.edge x u c ∧ D.walk x t c b := by
      induction h with
      | refl => exact .inl rfl
      | @tail d e _ hed ind =>
        by_cases he : e = u
        · exact .inl he
        have he' := Finset.mem_erase.mpr ⟨he, hb⟩
        right
        rcases ind hed.1 with rfl | ⟨c, hc, hec, hcd⟩
        · exact ⟨e, he', hed.2.2, .refl⟩
        by_cases hd : d = u
        · exact ⟨e, he', hd ▸ hed.2.2, .refl⟩
        exact ⟨c, hc, hec, ReflTransGen.tail hcd ⟨Finset.mem_erase.mpr ⟨hd, hed.1⟩, he', hed.2.2⟩⟩
    by_cases hau : D.walk x s a u
    · refine ⟨u, hu, fun b hb hab => ?_⟩
      rcases via b hb ((D.reverse hau).trans hab) with h | ⟨c, hc, he, hcb⟩
      · exact .inl h
      right
      have hc' : D.far x u c 8 := he.2.2.resolve_right fun h =>
        hm c (Finset.mem_of_mem_erase hc) (D.down h (by decide))
      obtain ⟨v, hv, hv'⟩ := ih t ht c hc
      have vu := (Finset.mem_erase.mp hv).1
      have close (w : X) (hw : w ∈ t) (hw' : D.walk x t c w) :
          (D.p u w - D.p u v).natAbs ≤ D.k u := by
        rcases hv' w hw hw' with rfl | hd
        · omega
        have hne := (Finset.mem_erase.mp hw).1
        have hsmall : (D.p v x - D.p v u).natAbs ≤ 3 * D.k v := by
          by_contra! h
          exact hm v (Finset.mem_of_mem_erase hv) ⟨hd.1, vu, h⟩
        have hbig := hd.2.2
        have := D.weak vu hd.2.1 hne.symm (by omega)
        omega
      by_cases heb : b = u
      · subst b
        have : u ∈ t := by
          cases hcb with
          | refl => exact hc
          | tail _ h => exact h.2.1
        exact ((Finset.mem_erase.mp this).1 rfl).elim
      have := close c hc .refl
      have := close b (Finset.mem_erase.mpr ⟨heb, hb⟩) hcb
      exact ⟨hc'.1, Ne.symm heb, by have := hc'.2.2; omega⟩
    have sub (b : X) (h : D.walk x s a b) : b ∈ t ∧ D.walk x t a b := by
      induction h with
      | refl => exact ⟨Finset.mem_erase.mpr ⟨by rintro rfl; exact hau .refl, ha⟩, .refl⟩
      | @tail d e h he ind =>
        have hen : e ≠ u := by rintro rfl; exact hau (.tail h he)
        have mem := Finset.mem_erase.mpr ⟨hen, he.2.1⟩
        exact ⟨mem, .tail ind.2 ⟨ind.1, mem, he.2.2⟩⟩
    obtain ⟨v, hv, hv'⟩ := ih t ht a (sub a .refl).1
    exact ⟨v, Finset.mem_of_mem_erase hv, fun b _ h => hv' b (sub b h).1 (sub b h).2⟩

def connected (x : X) := ReflTransGen (D.edge x)

lemma span (h : D.connected x a b) : (D.p x a - D.p x b).natAbs ≤ 2 * D.k x := by
  classical
  have : ∃ s : Finset X, a ∈ s ∧ b ∈ s ∧ D.walk x s a b := by
    induction h with
    | refl => exact ⟨{a}, by simp, by simp, .refl⟩
    | @tail b c _ e ih =>
      obtain ⟨s, ha, hb, hs⟩ := ih
      refine ⟨insert c s, Finset.mem_insert_of_mem ha, Finset.mem_insert_self ..,
        .tail ?_ ⟨Finset.mem_insert_of_mem hb, Finset.mem_insert_self .., e⟩⟩
      apply ReflTransGen.mono _ a b hs
      exact fun _ _ h => ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2.1, h.2.2⟩
  obtain ⟨s, ha, hb, hs⟩ := this
  obtain ⟨v, hv, h⟩ := D.dominant x s a ha
  by_cases ea : x = a
  · cases hs with
    | refl => omega
    | tail h' he =>
      have hne : x ≠ a := by
        cases h' using ReflTransGen.head_induction_on with
        | refl => exact he.2.2.1
        | head e _ _ => exact e.2.2.1
      contradiction
  by_cases eb : x = b
  · cases hs with
    | refl => omega
    | tail _ he => exact (he.2.2.2.1 eb).elim
  have aux (w : X) (ne : x ≠ w) (hw : w ∈ s) (hc : D.walk x s a w) :
      (D.p x v - D.p x w).natAbs ≤ D.k x := by
    rcases h w hw hc with rfl | h'
    · omega
    exact D.near (D.down h' (by decide)) ne
  have := aux a ea ha .refl
  have := aux b eb hb hs
  omega

lemma has_min (x a : X) : ∃ b, D.connected x a b ∧ ∀ c, D.connected x a c → D.p x b ≤ D.p x c := by
  classical
  let P (n : ℕ) := ∃ b, D.connected x a b ∧ (D.p x b - D.p x a + 2 * (D.k x : ℤ)).toNat = n
  have hh : ∃ n, P n := ⟨_, a, .refl, rfl⟩
  obtain ⟨b, hb, h⟩ := Nat.find_spec hh
  refine ⟨b, hb, fun c hc => ?_⟩
  have := Nat.find_min' hh (show P _ from ⟨c, hc, rfl⟩)
  have := D.span hb
  have := D.span hc
  omega

noncomputable def q (x a : X) := D.p x (D.has_min x a).choose

lemma close (x a : X) : (D.p x a - D.q x a).natAbs ≤ 2 * D.k x :=
  D.span (D.has_min x a).choose_spec.1

lemma eq_of_edge (h : D.edge x y z) : D.q x y = D.q x z := by
  exact le_antisymm ((D.has_min x y).choose_spec.2 _
    (.head h (D.has_min x z).choose_spec.1)) ((D.has_min x z).choose_spec.2 _
    (.head (D.flip h) (D.has_min x y).choose_spec.1))

lemma strong (hi : i ≠ j) (hl : i ≠ l) (hj : j ≠ l)
    (h : 12 * D.k i < (D.q i j - D.q i l).natAbs) : D.q j i = D.q j l := by
  have := D.close i j
  have := D.close i l
  exact D.eq_of_edge ⟨hi.symm, hj, .inl ⟨hi, hl, by omega⟩⟩

lemma equivariant (e : X ≃ X) (hk : ∀ i, D.k (e i) = D.k i)
    (t : X → ℤ) (he : ∀ i j, i ≠ j → D.p (e i) (e j) = D.p i j + t i)
    (hxa : x ≠ a) : D.q (e x) (e a) = D.q x a + t x := by
  have hf (x i j : X) : D.far (e x) (e i) (e j) 8 ↔ D.far x i j 8 := by
    by_cases h : i = x
    · simp [h, far]
    by_cases g : i = j
    · simp [g, far]
    simp [far, hk, he i x h, he i j g]
  have hd (x i j : X) : D.edge (e x) (e i) (e j) ↔ D.edge x i j := by simp [edge, hf]
  have forward {b : X} (h : D.connected x a b) : D.connected (e x) (e a) (e b) ∧ x ≠ b := by
    induction h with
    | refl => exact ⟨.refl, hxa⟩
    | tail _ h' ih => exact ⟨.tail ih.1 ((hd ..).mpr h'), h'.2.1⟩
  have back {b : X} (h : D.connected (e x) (e a) b) : D.connected x a (e.symm b) := by
    induction h with
    | refl => rw [e.symm_apply_apply]; exact .refl
    | tail _ h' ih => exact .tail ih ((hd ..).mp (by simpa using h'))
  obtain ⟨h₁, h₂⟩ := (D.has_min x a).choose_spec
  obtain ⟨h₃, h₄⟩ := (D.has_min (e x) (e a)).choose_spec
  unfold q
  apply le_antisymm
  · exact (h₄ _ (forward h₁).1).trans_eq (he _ _ (forward h₁).2)
  · have eq := he _ _ (forward (back h₃)).2
    rw [e.apply_symm_apply] at eq
    rw [eq]
    exact add_le_add_left (h₂ _ (back h₃)) _

end System

/-- Projection coordinates on two cyclic subgroups, before passing to cosets. -/
structure Frame (G : Type) [Group G] where
  s : Bool → G
  p : Bool → G → ℤ
  k : ℕ
  kp : 0 < k
  zero : ∀ a, p a 1 = 0
  shift : ∀ a (n : ℤ) x, p a (s a ^ n * x) = n * (if a then (24000 : ℤ) * k else 1) + p a x
  right : ∀ a b g, (a ≠ b ∨ g ∉ Subgroup.zpowers (s a)) → ∀ n : ℤ,
    (p a (g * s b ^ n) - p a g).natAbs ≤ k
  weak : ∀ a b g, (a ≠ b ∨ g ∉ Subgroup.zpowers (s a)) → ∀ x,
    k < (p a g - p a (g * x)).natAbs → (p b g⁻¹ - p b x).natAbs ≤ k
  walk : ∀ g, Relation.ReflTransGen (fun x y => ∀ a z, (p a (z * x) - p a (z * y)).natAbs ≤ k) 1 g

namespace Frame
variable {G : Type} [Group G] (F : Frame G)

structure Site where
  tag : Bool
  val : G ⧸ Subgroup.zpowers (F.s tag)

instance instMulActionSite : MulAction G F.Site where
  smul g x := ⟨x.tag, g • x.val⟩
  one_smul x := by change Site.mk _ (1 • x.val) = x; rw [one_smul]
  mul_smul g h x := by change Site.mk _ ((g * h) • x.val) = Site.mk _ (g • h • x.val); rw [mul_smul]

def atG (a : Bool) (g : G) : F.Site := ⟨a, g⟩
lemma move (a : Bool) (g x : G) : g • F.atG a x = F.atG a (g * x) := rfl
lemma tag_move (g : G) (i : F.Site) : (g • i).tag = i.tag := rfl
noncomputable def rep (i : F.Site) := i.val.out
lemma rep_eq (i : F.Site) : F.atG i.tag (F.rep i) = i := by
  cases i with | mk a v => exact congrArg (Site.mk a) (Quotient.out_eq v)
lemma eq {a : Bool} {x y : G} : F.atG a x = F.atG a y ↔ x⁻¹ * y ∈ Subgroup.zpowers (F.s a) := by
  simp [atG, QuotientGroup.eq]
lemma pow_of_eq {a : Bool} {x y : G} (h : F.atG a x = F.atG a y) :
    ∃ n : ℤ, y = x * F.s a ^ n := by
  obtain ⟨n, hn⟩ := F.eq.mp h
  change F.s a ^ n = x⁻¹ * y at hn
  exact ⟨n, by rw [hn, mul_inv_cancel_left]⟩
lemma diff {a b : Bool} {x y : G} (h : F.atG a x ≠ F.atG b y) :
    a ≠ b ∨ x⁻¹ * y ∉ Subgroup.zpowers (F.s a) := by
  by_cases he : a = b
  · subst b; exact Or.inr (fun h' => h (F.eq.mpr h'))
  exact .inl he

noncomputable def eval (i : F.Site) (y : G) := F.p i.tag ((F.rep i)⁻¹ * y)
lemma spread {i j : F.Site} (h : i ≠ j) {x y : G} (hx : F.atG j.tag x = j)
    (hy : F.atG j.tag y = j) :
    (F.eval i y - F.eval i x).natAbs ≤ F.k := by
  obtain ⟨n, rfl⟩ := F.pow_of_eq (hx.trans hy.symm)
  have ne : F.atG i.tag (F.rep i) ≠ F.atG j.tag x := by rw [F.rep_eq, hx]; exact h
  unfold eval
  rw [← mul_assoc]
  exact F.right _ _ _ (F.diff ne) n

lemma minim (i j : F.Site) : ∃ x, F.atG j.tag x = j ∧
    (i ≠ j → ∀ y, F.atG j.tag y = j → F.eval i x ≤ F.eval i y) := by
  classical
  by_cases he : i = j
  · exact ⟨F.rep j, F.rep_eq j, fun h => (h he).elim⟩
  let P (n : ℕ) := ∃ x, F.atG j.tag x = j ∧ (F.eval i x - F.eval i (F.rep j) + F.k).toNat = n
  have ex : ∃ n, P n := ⟨_, _, F.rep_eq j, rfl⟩
  obtain ⟨x, hx, h⟩ := Nat.find_spec ex
  refine ⟨x, hx, fun _ y hy => ?_⟩
  have := Nat.find_min' ex (show P _ from ⟨y, hy, rfl⟩)
  have := F.spread he (F.rep_eq j) hx
  have := F.spread he (F.rep_eq j) hy
  omega

noncomputable def raw (i j : F.Site) := F.eval i (F.minim i j).choose

lemma compare {i j : F.Site} (h : i ≠ j) {y : G} (hy : F.atG j.tag y = j) :
    (F.raw i j - F.eval i y).natAbs ≤ F.k := F.spread h hy (F.minim i j).choose_spec.1

noncomputable def base : System F.Site where
  p := F.raw
  k _ := 3 * F.k
  weak := by
    intro i j l ij il jl h
    have a := F.compare ij (F.rep_eq j)
    have b := F.compare il (F.rep_eq l)
    have c := F.compare ij.symm (F.rep_eq i)
    have d := F.compare jl (F.rep_eq l)
    have hne : F.atG i.tag (F.rep i) ≠ F.atG j.tag (F.rep j) := by rw [F.rep_eq, F.rep_eq]; exact ij
    have hw := F.weak _ _ _ (F.diff hne) ((F.rep j)⁻¹ * F.rep l)
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at hw
    unfold eval at a b c d
    have := hw (by omega); omega

open scoped Classical in
noncomputable def dist (i a b : F.Site) : ℕ :=
  if i = a ∨ i = b then 0 else (F.base.q i a - F.base.q i b).natAbs

noncomputable def offset (g : G) (i : F.Site) := F.eval (g • i) (g * F.rep i)
lemma move_eval (g : G) (i : F.Site) (x : G) :
    F.eval (g • i) (g * x) = F.eval i x + F.offset g i := by
  have eq : F.atG i.tag (g * F.rep i) = F.atG i.tag (F.rep (g • i)) := by
    rw [← F.move, F.rep_eq]; exact (F.rep_eq (g • i)).symm
  obtain ⟨n, hn⟩ := F.pow_of_eq eq.symm
  have e : (F.rep (g • i))⁻¹ * (g * x) = F.s i.tag ^ n * ((F.rep i)⁻¹ * x) := by
    rw [← mul_assoc,
      show F.s i.tag ^ n = (F.rep (g • i))⁻¹ * (g * F.rep i) by rw [hn]; group]; group
  unfold offset eval
  rw [e, hn, F.tag_move, inv_mul_cancel_left, F.shift]
  have hp := F.shift i.tag n 1
  rw [mul_one, F.zero, add_zero] at hp; rw [hp, add_comm]

lemma raw_move_le (g : G) {i j : F.Site} (h : i ≠ j) :
    F.raw (g • i) (g • j) ≤ F.raw i j + F.offset g i := by
  unfold raw
  rw [← F.move_eval]
  apply (F.minim _ _).choose_spec.2 ((MulAction.injective g).ne h)
  rw [F.tag_move, ← F.move, (F.minim i j).choose_spec.1]

lemma raw_move (g : G) (i j : F.Site) (h : i ≠ j) :
    F.raw (g • i) (g • j) = F.raw i j + F.offset g i := by
  have hh := F.raw_move_le g h
  have he := F.raw_move_le g⁻¹ ((MulAction.injective g).ne h)
  rw [inv_smul_smul, inv_smul_smul] at he
  have hx := F.move_eval g⁻¹ (g • i) (g * 1)
  rw [inv_smul_smul, inv_mul_cancel_left, F.move_eval] at hx
  omega

lemma moved (g : G) {i j : F.Site} (h : i ≠ j) :
    F.base.q (g • i) (g • j) = F.base.q i j + F.offset g i :=
  F.base.equivariant (MulAction.toPerm g) (fun _ => rfl) (F.offset g) (F.raw_move g) h

lemma estimate {i j : F.Site} (h : i ≠ j) {y : G} (hy : F.atG j.tag y = j) :
    (F.base.q i j - F.eval i y).natAbs ≤ 7 * F.k := by
  have := F.base.close i j
  change (F.raw i j - F.base.q i j).natAbs ≤ 2 * (3 * F.k) at this
  have := F.compare h hy
  omega

lemma d_move (g : G) (i x y : F.Site) : F.dist (g • i) (g • x) (g • y) = F.dist i x y := by
  by_cases hi : i = x ∨ i = y
  · rcases hi with rfl | rfl <;> simp [dist]
  obtain ⟨hx, hy⟩ := not_or.mp hi
  simp [dist, hx, hy, (MulAction.injective g).ne hx, (MulAction.injective g).ne hy, F.moved g hx,
    F.moved g hy]

lemma d_symm (i x y : F.Site) : F.dist i x y = F.dist i y x := by
  unfold dist; split_ifs <;> first | omega | tauto
lemma d_self (i x : F.Site) : F.dist i x x = 0 := by simp [dist]
lemma d_zero (i x : F.Site) : F.dist i i x = 0 := by simp [dist]
lemma d_tri {i b : F.Site} (h : i ≠ b) (a c : F.Site) :
    F.dist i a c ≤ F.dist i a b + F.dist i b c := by
  unfold dist; split_ifs <;> first | omega | tauto
lemma d_strong {i a b : F.Site} (h : 36 * F.k < F.dist i a b) (c : F.Site) :
    F.dist a i c = F.dist a b c := by
  classical
  have hn : a ≠ b := by rintro rfl; rw [F.d_self] at h; omega
  unfold dist at h ⊢
  split at h
  · omega
  next he =>
    obtain ⟨ha, hb⟩ := not_or.mp he
    have hs := F.base.strong ha hb hn (by change 12 * (3 * F.k) < _; omega)
    simp [Ne.symm ha, hn, hs]

lemma d_bound (i : F.Site) (a b : Bool) (x y : G)
    (h : (F.eval i x - F.eval i y).natAbs ≤ F.k) :
    F.dist i (F.atG a x) (F.atG b y) ≤ 15 * F.k := by
  unfold dist
  split
  · omega
  next he =>
    obtain ⟨hx, hy⟩ := not_or.mp he
    have := F.estimate hx (y := x) rfl
    have := F.estimate hy (y := y) rfl
    omega

lemma exceptional (a b i : F.Site) :
    {j | 200 * F.k < F.dist j a b ∧ 72 * F.k < F.dist j a i ∧ 0 < F.dist j i b}.Subsingleton := by
  let P (j : F.Site) := 200 * F.k < F.dist j a b ∧ 72 * F.k < F.dist j a i ∧ 0 < F.dist j i b
  have aux (j r : F.Site) (hj : P j) (hr : P r) (hne : j ≠ r) : F.dist j i r ≤ 36 * F.k := by
    by_contra! hh
    have hri := F.d_strong (show 36 * F.k < F.dist j r i by rwa [F.d_symm])
    have hl : F.dist j r a ≤ 36 * F.k := by
      by_contra! hd
      have he := F.d_strong hd i
      rw [hri, F.d_self] at he
      have := hr.2.1; omega
    have hb : F.dist j r b ≤ 36 * F.k := by
      by_contra! hd
      have he := F.d_strong hd b
      rw [hri, F.d_self] at he
      have := hr.2.2; omega
    have := F.d_tri hne a b
    rw [F.d_symm j a r] at this
    have := hj.1; omega
  intro j hj r hr
  change P j at hj
  change P r at hr
  by_contra hn
  have := aux j r hj hr hn
  have := aux r j hr hj (Ne.symm hn)
  have := F.d_tri hn a i
  rw [F.d_symm j r i, F.d_symm j a r] at this
  have := hj.2.1
  have he := F.d_strong (show 36 * F.k < F.dist j r a by omega) a
  rw [F.d_self] at he
  have := F.d_tri (Ne.symm hn) a i
  rw [F.d_symm r a j, F.d_symm r j i] at this
  have := hr.2.1; omega

def Limited (a b : F.Site) := {i | 200 * F.k < F.dist i a b}.Finite
lemma limited_step {x y z : F.Site} (hx : F.Limited x z) (hy : ∀ i, F.dist i z y ≤ 15 * F.k) :
    F.Limited x y := by
  unfold Limited at hx ⊢
  apply (Set.Finite.insert z (hx.union (F.exceptional x y z).finite)).subset
  intro i hi
  change 200 * F.k < F.dist i x y at hi
  by_cases e : i = z
  · exact .inl e
  have := hy i
  have := F.d_tri e x y
  by_cases h : 200 * F.k < F.dist i x z
  · exact .inr (.inl h)
  exact .inr (.inr ⟨hi, by omega, by omega⟩)

lemma d_fin (x y : F.Site) : F.Limited x y := by
  have aux (g : G) : F.Limited x (F.atG x.tag (F.rep x * g)) := by
    induction F.walk g with
    | refl => rw [mul_one, F.rep_eq]; unfold Limited; simp [F.d_self]
    | @tail u v _ hu ih =>
      apply F.limited_step ih
      intro i
      exact F.d_bound i _ _ _ _ (by simpa [eval, mul_assoc] using hu i.tag ((F.rep i)⁻¹ * F.rep x))
  have := aux ((F.rep x)⁻¹ * F.rep y)
  rw [mul_inv_cancel_left] at this
  apply F.limited_step this
  intro i
  have hb := F.d_bound i x.tag y.tag (F.rep y) (F.rep y) (by omega)
  rwa [F.rep_eq] at hb

abbrev Vertex := F.Site × F.Site

open scoped Classical in
noncomputable def aim (i : F.Site) (x : F.Vertex) := if i = x.1 then x.2 else x.1

open scoped Classical in
noncomputable def gap (i x y : F.Vertex) :=
  if i.1 = i.2 then F.dist i.1 (F.aim i.1 x) (F.aim i.1 y) else 0
lemma aim_diag (i j : F.Site) : F.aim i (j, j) = j := by simp [aim]
lemma gap_diag (i a b : F.Site) : F.gap (i, i) (a, a) (b, b) = F.dist i a b := by
  simp [gap, aim_diag]
lemma gap_fin (x y : F.Vertex) : {i | 200 * F.k < F.gap i x y}.Finite := by
  apply (((F.d_fin x.1 y.1).insert x.1 |>.insert y.1).image (fun i => (i, i))).subset
  rintro ⟨i, j⟩ h
  simp only [Set.mem_ofPred_eq, gap] at h
  split at h
  next e =>
    subst j
    refine ⟨i, ?_, rfl⟩
    by_cases hy : i = y.1
    · exact .inl hy
    by_cases hx : i = x.1
    · exact .inr (.inl hx)
    exact .inr (.inr (by simpa [aim, hx, hy] using h))
  · omega

lemma gap_move (g : G) (i x y : F.Vertex) : F.gap (g • i) (g • x) (g • y) = F.gap i x y := by
  classical
  have he (j : F.Site) (a : F.Vertex) : F.aim (g • j) (g • a) = g • F.aim j a := by
    change (if g • j = g • a.1 then g • a.2 else g • a.1) = _
    rw [(MulAction.injective g).eq_iff]; unfold aim; split <;> rfl
  change (if g • i.1 = g • i.2 then
    F.dist (g • i.1) (F.aim (g • i.1) (g • x)) (F.aim (g • i.1) (g • y)) else 0) = _
  rw [(MulAction.injective g).eq_iff, he, he, F.d_move]; rfl
lemma gap_symm (i a b : F.Vertex) : F.gap i a b = F.gap i b a := by unfold gap; rw [F.d_symm]
lemma gap_self (i a : F.Vertex) : F.gap i a a = 0 := by simp [gap, F.d_self]
lemma gap_zero (i a : F.Vertex) : F.gap i i a = 0 := by
  obtain ⟨i, j⟩ := i; by_cases h : i = j
  · subst j; simp [gap, aim_diag, F.d_zero]
  · simp [gap, h]
lemma gap_tri {i b : F.Vertex} (h : i ≠ b) (a c : F.Vertex) :
    F.gap i a c ≤ F.gap i a b + F.gap i b c := by
  obtain ⟨i, j⟩ := i; by_cases e : i = j
  · subst j
    simp only [gap, ite_true]
    apply F.d_tri
    unfold aim; split
    · intro he; exact h (Prod.ext (by assumption) he)
    · assumption
  · simp [gap, e]
lemma gap_strong {i a b : F.Vertex} (h : 200 * F.k < F.gap i a b) (c : F.Vertex) :
    F.gap a i c = F.gap a b c := by
  obtain ⟨i, j⟩ := i; obtain ⟨a, z⟩ := a
  by_cases e : a = z
  · subst z
    simp only [gap, aim_diag, ite_true] at h ⊢
    split at h
    next e =>
      subst j
      by_cases he : a = i
      · subst i; rw [F.d_zero] at h; omega
      by_cases hb : i = b.1
      · simp [aim, he, ← hb]
      rw [show F.aim i b = b.1 from ite_eq_right hb] at h
      have ha : a ≠ b.1 := by intro ee; rw [← ee, F.d_self] at h; omega
      rw [F.aim_diag, show F.aim a b = b.1 from ite_eq_right ha,
        F.d_strong (show 36 * F.k < F.dist i a b.1 by omega)]
    · omega
  · simp [gap, e]

def actives : Set F.Vertex := {v | v.1 = v.2 ∧ v.1.tag = true}

lemma active_move (g : G) (v : F.Vertex) : g • v ∈ F.actives ↔ v ∈ F.actives := by
  change (g • v.1 = g • v.2 ∧ v.1.tag = true) ↔ _
  rw [(MulAction.injective g).eq_iff]; rfl

lemma gap_q {i : F.Site} {x y : F.Vertex} (hx : (i, i) ≠ x) (hy : (i, i) ≠ y) :
    F.gap (i, i) x y = (F.base.q i (F.aim i x) - F.base.q i (F.aim i y)).natAbs := by
  have aux (a : F.Vertex) (h : (i, i) ≠ a) : i ≠ F.aim i a := by
    unfold aim; split
    · exact fun e => h (Prod.ext (by assumption) e)
    · assumption
  simp [gap, dist, aux x hx, aux y hy]

lemma moved_aim {i : F.Site} (g : G) (hg : g • i = i) {x : F.Vertex} (hx : (i, i) ≠ x) :
    F.base.q i (F.aim i (g • x)) = F.base.q i (F.aim i x) + F.offset g i := by
  classical
  have aux : i ≠ F.aim i x := by
    unfold aim; split
    · exact fun e => hx (Prod.ext (by assumption) e)
    · assumption
  have he := F.moved g aux
  rw [hg] at he
  have eq : F.aim i (g • x) = g • F.aim i x := by
    change (if i = g • x.1 then g • x.2 else g • x.1) = _
    have hh : i = g • x.1 ↔ i = x.1 := by
      conv_lhs => lhs; rw [← hg]
      exact (MulAction.injective g).eq_iff
    unfold aim; split_ifs <;> first | rfl | tauto
  rwa [eq]

lemma stab_coord {g : G} {i : F.Site} (h : g • i = i) :
    ∃ n : ℤ, g = F.rep i * (F.s i.tag) ^ n * (F.rep i)⁻¹ ∧
      F.offset g i = n * (if i.tag then (24000 : ℤ) * F.k else 1) := by
  have eq : F.atG i.tag (F.rep i) = F.atG i.tag (g * F.rep i) := by
    rw [← F.move, F.rep_eq, h]
  obtain ⟨n, hn⟩ := F.pow_of_eq eq
  refine ⟨n, by rw [← hn, mul_inv_cancel_right], ?_⟩
  unfold offset eval
  rw [h, hn, inv_mul_cancel_left]
  simpa [F.zero] using F.shift i.tag n 1

lemma stab_at (i : F.Site) (n : ℤ) :
    ∃ g : G, g • i = i ∧ F.offset g i = n * (if i.tag then (24000 : ℤ) * F.k else 1) := by
  let g := F.rep i * (F.s i.tag) ^ n * (F.rep i)⁻¹
  have he : g • i = i := by
    have hh : g • F.atG i.tag (F.rep i) = F.atG i.tag (F.rep i) := by
      symm; rw [F.move, F.eq]; simp [g, mul_assoc, Subgroup.zpow_mem]
    rwa [F.rep_eq] at hh
  refine ⟨g, he, ?_⟩
  unfold offset eval
  rw [he, show g * F.rep i = F.rep i * (F.s i.tag) ^ n by dsimp [g]; group, inv_mul_cancel_left]
  simpa [F.zero] using F.shift i.tag n 1

lemma jump {g : G} {i : F.Vertex} (hi : i ∈ F.actives) (h : g • i = i) (hne : g ≠ 1)
    (x : F.Vertex) (hx : i ≠ x) : 100 * (240 * F.k) ≤ F.gap i x (g • x) := by
  obtain ⟨i, j⟩ := i
  change i = j ∧ i.tag = true at hi; obtain ⟨rfl, hi⟩ := hi
  have hg : g • i = i := congrArg Prod.fst h
  obtain ⟨n, hn, he⟩ := F.stab_coord hg
  have hn' : n ≠ 0 := by intro e; apply hne; simpa [e] using hn
  rw [hi, ite_eq_left rfl] at he
  have hx' : (i, i) ≠ g • x := fun e => hx (MulAction.injective g (h.trans e))
  rw [F.gap_q hx hx', F.moved_aim g hg hx, he, sub_add_cancel_left, Int.natAbs_neg, Int.natAbs_mul]
  have := Nat.le_mul_of_pos_left ((24000 : ℤ) * F.k).natAbs (Int.natAbs_pos.mpr hn')
  omega

lemma round (u : ℤ) : ∃ n : ℤ, (u - n * (24000 * (F.k : ℤ))).natAbs ≤ 50 * (240 * F.k) := by
  let P := 24000 * (F.k : ℤ)
  let b := 12000 * (F.k : ℤ)
  refine ⟨(u + b) / P, ?_⟩
  have hp : 0 < P := by dsimp [P]; have := F.kp; omega
  have := Int.emod_nonneg (u + b) hp.ne'
  have := Int.emod_lt_of_pos (u + b) hp
  have h := Int.emod_add_ediv_mul (u + b) P
  change (u - (u + b) / P * P).natAbs ≤ _
  dsimp [P, b] at *; omega

lemma reduce {i : F.Vertex} (hi : i ∈ F.actives) (x y : F.Vertex) :
    ∃ g : G, g • i = i ∧ F.gap i x (g • y) ≤ 50 * (240 * F.k) := by
  obtain ⟨i, j⟩ := i
  change i = j ∧ i.tag = true at hi; obtain ⟨rfl, hi⟩ := hi
  by_cases hx : (i, i) = x
  · subst x; exact ⟨1, one_smul .., by rw [F.gap_zero]; omega⟩
  by_cases hy : (i, i) = y
  · subst y; exact ⟨1, one_smul .., by rw [one_smul, F.gap_symm, F.gap_zero]; omega⟩
  obtain ⟨n, hn⟩ := F.round (F.base.q i (F.aim i x) - F.base.q i (F.aim i y))
  obtain ⟨g, hg, h⟩ := F.stab_at i n
  rw [hi, ite_eq_left rfl] at h
  have hg' : g • (i, i) = (i, i) := Prod.ext hg hg
  have hy' : (i, i) ≠ g • y := fun e => hy (MulAction.injective g (hg'.trans e))
  refine ⟨g, hg', ?_⟩
  rw [F.gap_q hx hy', F.moved_aim g hg hy, h, ← sub_sub]; exact hn

lemma ghosts {i : F.Vertex} (hi : i ∈ F.actives) (a : F.Vertex) (ha : i ≠ a) :
    ∃ y, y ∉ F.actives ∧ (∀ b, F.gap i y b = F.gap i a b) ∧
    ∀ j ∈ F.actives, j ≠ i → ∀ b, F.gap j y b = F.gap j i b := by
  obtain ⟨i, j⟩ := i
  change i = j ∧ i.tag = true at hi; obtain ⟨rfl, hi⟩ := hi
  have ne : i ≠ F.aim i a := by
    unfold aim; split
    · exact fun e => ha (Prod.ext (by assumption) e)
    · assumption
  refine ⟨(i, F.aim i a), fun h => ne h.1, ?_, ?_⟩
  · intro b; simp [gap, aim]
  · rintro ⟨j, z⟩ hj hne b
    change j = z ∧ j.tag = true at hj
    obtain ⟨rfl, _⟩ := hj
    have hn : j ≠ i := by intro he; exact hne (by rw [he])
    simp [gap, aim, hn]

end Frame
end Sharp

namespace Lines
open HNNExtension HNNExtension.NormalWord
open TorsionFreeThreeClassesIndexTwoKourovka11Problem42Wanted (follows)

/-- Coarse integer projections onto the translates of one cyclic subgroup. -/
structure Axis (G : Type) [Group G] where
  s : G
  b : G
  outside : b ∉ Subgroup.zpowers s
  p : G → ℤ
  k : ℕ
  zero : p 1 = 0
  shift : ∀ n : ℤ, ∀ g, p (s ^ n * g) = n + p g
  right : ∀ x, x ∉ Subgroup.zpowers s → ∀ n : ℤ, (p (x * s ^ n) - p x).natAbs ≤ k
  weak : ∀ x, x ∉ Subgroup.zpowers s → ∀ y, k < (p x - p (x * y)).natAbs →
    (p x⁻¹ - p y).natAbs ≤ k
  bounded : ∀ g, ∃ l : ℕ, ∀ x, (p (x * g) - p x).natAbs ≤ l

variable {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B)
  (d : TransversalPair G A B)

local notation "J" => HNNExtension G A B φ
local notation "W" => ReducedWord G A B

noncomputable def wd (x : J) : W := (NormalWord.equiv φ d x).toReducedWord
noncomputable def hd (x : J) := (wd φ d x).head

lemma prod_wd (x : J) : (wd φ d x).prod φ = x := (NormalWord.equiv φ d).symm_apply_apply x

lemma hd_mul (g : G) (x : J) : hd φ d (of g * x) = g * hd φ d x := by
  change ((of g * x) • (empty : NormalWord d)).head = g * (x • (empty : NormalWord d)).head
  rw [mul_smul, of_smul_eq_smul, group_smul_head]

lemma hd_one : hd φ d 1 = 1 := by
  have h := prod_wd φ d 1
  have ht := ReducedWord.toList_eq_nil_of_mem_of_range φ (wd φ d 1)
    (by rw [h]; exact of.range.one_mem)
  apply of_injective φ
  simpa [ReducedWord.prod, ht, hd] using h

lemma hd_of (g : G) : hd φ d (of g) = g := by simpa [hd_one] using hd_mul φ d g 1

section
variable (L : G → ℤ) (C : ℕ)
def Controls (A B : Subgroup G) : Prop := ∀ u : ℤˣ, ∀ x y : G,
  x⁻¹ * y ∈ toSubgroup A B u → (L x - L y).natAbs ≤ C

lemma projection (ctrl : Controls L C A B) (w : W) :
    (L w.head - L (hd φ d (w.prod φ))).natAbs ≤ C := by
  have eq := ReducedWord.map_fst_eq_and_of_prod_eq φ (w₁ := w)
    (w₂ := wd φ d (w.prod φ)) (prod_wd φ d (w.prod φ)).symm
  cases hh : w.toList with
  | nil => simp [ReducedWord.prod, hh, hd_of]
  | cons a l => exact ctrl (-a.1) _ _ (eq.2 a.1 (by simp [hh]))

private lemma join {l : List (ℤˣ × G)} {a : ℤˣ × G} (h : (l ++ [a]).IsChain (follows A B))
    (y : W) (hy : a.2 * y.head ∉ toSubgroup A B a.1 ∨ y.toList = []) :
    (l ++ (a.1, a.2 * y.head) :: y.toList).IsChain (follows A B) := by
  have h' : (l ++ [(a.1, a.2 * y.head)]).IsChain (follows A B) := by
    rw [List.isChain_append] at h ⊢
    simpa [follows] using h
  apply List.isChain_split.mpr
  refine ⟨h', ?_⟩
  rcases hy with e | e
  · rw [List.isChain_cons]; exact ⟨fun _ _ hm => (e hm).elim, y.chain⟩
  · rw [e]; exact .singleton _

private lemma concat {l : List (ℤˣ × G)} {a : ℤˣ × G} (u y : W) (hu : u.toList = l ++ [a])
    (hy : a.2 * y.head ∉ toSubgroup A B a.1 ∨ y.toList = []) :
    ∃ z : W, z.head = u.head ∧ z.toList ≠ [] ∧ z.prod φ = u.prod φ * y.prod φ := by
  have h : (l ++ [a]).IsChain (follows A B) := hu ▸ u.chain
  refine ⟨⟨u.head, _, join h y hy⟩, rfl, by simp, ?_⟩
  simp [ReducedWord.prod, hu, mul_assoc]

/-- On crossing the first edge one of two projections stays in an attaching coset. -/
lemma hnn_triangle (ctrl : Controls L C A B) (x : J) (hx : x ∉ of.range) (y : J) :
    (L (hd φ d x) - L (hd φ d (x * y))).natAbs ≤ C ∨
      (L (hd φ d x⁻¹) - L (hd φ d y)).natAbs ≤ C := by
  let u := wd φ d x
  have hu : u.prod φ = x := prod_wd ..
  rcases u.toList.eq_nil_or_concat' with e | ⟨l, a, he⟩
  · exact (hx ⟨u.head, by simpa [ReducedWord.prod, e] using hu⟩).elim
  by_cases h : a.2 * hd φ d y ∈ toSubgroup A B a.1
  · right
    have h' : a.2 * hd φ d x⁻¹ ∈ toSubgroup A B a.1 := by
      by_contra hn
      obtain ⟨z, _, hz, hp⟩ := concat φ u (wd φ d x⁻¹) he (.inl hn)
      exact hz (ReducedWord.toList_eq_nil_of_mem_of_range φ z (by
        rw [hp, hu, prod_wd, mul_inv_cancel]; exact of.range.one_mem))
    apply ctrl a.1
    simpa [mul_assoc] using (toSubgroup A B a.1).mul_mem ((toSubgroup A B a.1).inv_mem h') h
  · left
    obtain ⟨z, hz, _, hp⟩ := concat φ u (wd φ d y) he (.inl h)
    have := projection φ d L C ctrl z
    rwa [hp, hu, prod_wd, hz] at this

lemma hnn_right (ctrl : Controls L C A B) (x : J) (hx : x ∉ of.range) (b : G) :
    (L (hd φ d x) - L (hd φ d (x * of b))).natAbs ≤ C := by
  let u := wd φ d x
  have hu : u.prod φ = x := prod_wd ..
  rcases u.toList.eq_nil_or_concat' with e | ⟨l, a, he⟩
  · exact (hx ⟨u.head, by simpa [ReducedWord.prod, e] using hu⟩).elim
  let v : W := ⟨b, [], List.isChain_nil⟩
  obtain ⟨z, hz, _, hp⟩ := concat φ u v he (.inr rfl)
  have hv : v.prod φ = of b := by simp [v, ReducedWord.prod]
  have := projection φ d L C ctrl z
  rwa [hp, hu, hv, hz] at this

lemma attach (ctrl : Controls L C A B) (x : J) (g : G) (u : ℤˣ)
    (hg : g ∈ toSubgroup A B u) :
    (L (hd φ d x) - L (hd φ d (x * of g))).natAbs ≤ C := by
  by_cases hx : x ∈ of.range
  · obtain ⟨z, rfl⟩ := hx
    rw [← map_mul, hd_of, hd_of]
    exact ctrl u _ _ (by simpa using hg)
  exact hnn_right φ d L C ctrl x hx g

lemma hnn_t (ctrl : Controls L C A B) (x : J) :
    (L (hd φ d x) - L (hd φ d (x * t))).natAbs ≤ 2 * C := by
  let u := wd φ d x
  have hu : u.prod φ = x := prod_wd ..
  let v : W := ⟨1, [(1, 1)], .singleton _⟩
  have hv : v.prod φ = t := by simp [v, ReducedWord.prod]
  rcases u.toList.eq_nil_or_concat' with e | ⟨l, ⟨s, g⟩, he⟩
  · have eq : of u.head = x := by simpa [ReducedWord.prod, e] using hu
    have hp := projection φ d L C ctrl v
    rw [hv] at hp
    change (L 1 - L (hd φ d t)).natAbs ≤ C at hp
    let w : W := ⟨u.head, [(1, 1)], .singleton _⟩
    have hp' := projection φ d L C ctrl w
    have eq' : w.prod φ = x * t := by simp [ReducedWord.prod, w, eq]
    rw [eq'] at hp'
    exact hp'.trans (by omega)
  by_cases hg : g ∈ toSubgroup A B s
  · rcases Int.units_eq_one_or s with rfl | rfl
    · let w : W := ⟨u.head, l ++ [(1, g), (1, 1)], by
        have h : (l ++ [(1, g)]).IsChain (follows A B) := he ▸ u.chain
        exact List.isChain_split.mpr ⟨h, by simp⟩⟩
      have eq : w.prod φ = u.prod φ * t := by simp [w, ReducedWord.prod, he, mul_assoc]
      have hp := projection φ d L C ctrl w
      rw [eq, hu] at hp; exact hp.trans (by omega)
    · let w : W := ⟨u.head, l, (List.isChain_append.mp (he ▸ u.chain :
          (l ++ [(-1, g)]).IsChain (follows A B))).1⟩
      let c : A := φ.symm ⟨g, hg⟩
      have hrel : (of (c : G) : J) = t⁻¹ * of g * t := equiv_symm_eq_conj (φ := φ) ⟨g, hg⟩
      have eq : x * t = w.prod φ * of (c : G) := by
        rw [← hu, hrel]; simp [w, ReducedWord.prod, he, mul_assoc]
      have hp := projection φ d L C ctrl w
      change (L (hd φ d x) - L (hd φ d (w.prod φ))).natAbs ≤ C at hp
      have hp' := attach φ d L C ctrl (w.prod φ) _ 1 c.property
      rw [eq]; omega
  · obtain ⟨z, hz, _, hp⟩ := concat φ u v he (.inl (by simpa [v] using hg))
    have hh := projection φ d L C ctrl z
    rw [hp, hu, hv, hz] at hh
    exact hh.trans (by omega)

lemma hnn_bounded (bound : ∀ g, ∃ l : ℕ, ∀ x, (L (x * g) - L x).natAbs ≤ l)
    (ctrl : Controls L C A B) (y : J) :
    ∃ n : ℕ, ∀ x : J, (L (hd φ d (x * y)) - L (hd φ d x)).natAbs ≤ n := by
  induction y using HNNExtension.induction_on with
  | of g =>
    obtain ⟨n, hn⟩ := bound g
    refine ⟨n + C, fun x => ?_⟩
    by_cases hx : x ∈ of.range
    · obtain ⟨b, rfl⟩ := hx
      rw [← map_mul, hd_of, hd_of]; exact (hn b).trans (by omega)
    have := hnn_right φ d L C ctrl x hx g
    omega
  | t => exact ⟨2 * C, fun x => by have := hnn_t φ d L C ctrl x; omega⟩
  | mul a b ha hb =>
    obtain ⟨m, hm⟩ := ha; obtain ⟨n, hn⟩ := hb
    exact ⟨m + n, fun x => by rw [← mul_assoc]; have := hm x; have := hn (x * a); omega⟩
  | inv a h =>
    obtain ⟨m, hm⟩ := h
    exact ⟨m, fun x => by have := hm (x * a⁻¹); rw [inv_mul_cancel_right] at this; omega⟩

end

variable (L : Axis G) (C : ℕ)
lemma outside_of (g : G) (h : g ∉ Subgroup.zpowers L.s) :
    (of g : J) ∉ Subgroup.zpowers (of L.s) := by
  rintro ⟨n, hn⟩; apply h; exact ⟨n, of_injective φ (by rwa [map_zpow])⟩

noncomputable def extend (ctrl : Controls L.p C A B) : Axis J where
  s := of L.s
  b := of L.b
  outside := outside_of φ L L.b L.outside
  p x := L.p (hd φ d x)
  k := max C L.k
  zero := by rw [hd_one, L.zero]
  shift n x := by rw [← map_zpow, hd_mul, L.shift]
  right x hx n := by
    rw [← map_zpow]
    by_cases hb : x ∈ of.range
    · obtain ⟨g, rfl⟩ := hb
      rw [← map_mul, hd_of, hd_of]
      apply (L.right g _ n).trans (le_max_right ..)
      rintro ⟨z, rfl⟩
      exact hx ⟨z, (map_zpow ..).symm⟩
    have := hnn_right φ d L.p C ctrl x hb (L.s ^ n)
    omega
  weak x hx y h := by
    by_cases hb : x ∈ of.range
    · obtain ⟨g, rfl⟩ := hb
      rw [hd_of, hd_mul] at h
      rw [← map_inv, hd_of]
      apply (L.weak g _ _ (lt_of_le_of_lt (le_max_right ..) h)).trans (le_max_right ..)
      rintro ⟨z, rfl⟩
      exact hx ⟨z, (map_zpow ..).symm⟩
    exact ((hnn_triangle φ d L.p C ctrl x hb y).resolve_left
      (fun he => h.not_ge (he.trans (le_max_left ..)))).trans (le_max_left ..)
  bounded := hnn_bounded φ d L.p C L.bounded ctrl

namespace Axis

variable {L : Axis G}

def Avoids (L : Axis G) (z : G) : Prop := ∀ x : G, x * z * x⁻¹ ∉ Subgroup.zpowers L.s

lemma uniform (z : G) (h : L.Avoids z) :
    ∃ R : ℕ, ∀ (x : G) (m : ℤ), (L.p (x * z ^ m) - L.p x).natAbs ≤ R := by
  obtain ⟨N, hN⟩ := L.bounded z
  refine ⟨5 * (N + L.k), fun x m => ?_⟩
  let u := x * z * x⁻¹
  let p (n : ℤ) := L.p (x * z ^ n)
  have step (n : ℤ) : (p (n + 1) - p n).natAbs ≤ N := by
    dsimp [p]; rw [zpow_add, zpow_one, ← mul_assoc]; exact hN _
  have side (n : ℤ) : (p n - L.p u).natAbs ≤ N + L.k ∨ (p n - L.p u⁻¹).natAbs ≤ N + L.k := by
    by_cases e : L.k < (L.p u - p (n + 1)).natAbs
    · have eq : u * (x * z ^ n) = x * z ^ (n + 1) := by
        dsimp [u]; rw [add_comm n 1, zpow_add, zpow_one]; group
      have he : (L.p u⁻¹ - p n).natAbs ≤ L.k := L.weak u (h x) (x * z ^ n) (by rw [eq]; exact e)
      omega
    have := step n; omega
  have aux (a b : ℤ) (ha : (p 0 - a).natAbs ≤ N + L.k)
      (hs : ∀ n, (p n - a).natAbs ≤ N + L.k ∨ (p n - b).natAbs ≤ N + L.k) :
      (p m - p 0).natAbs ≤ 5 * (N + L.k) := by
    by_cases h : (a - b).natAbs ≤ 3 * (N + L.k)
    · have := hs m; omega
    have near (n : ℤ) : (p n - a).natAbs ≤ N + L.k := by
      induction n using Int.induction_on with
      | zero => exact ha
      | succ n ih => have := step n; have := hs (n + 1); omega
      | pred n ih =>
        have he := step (-(n : ℤ) - 1)
        rw [sub_add_cancel] at he
        have := hs (-(n : ℤ) - 1); omega
    have := near m; omega
  have hbound : (p m - p 0).natAbs ≤ 5 * (N + L.k) := by
    rcases side 0 with he | he
    · exact aux _ _ he side
    · exact aux _ _ he (fun n => (side n).symm)
  simpa [p] using hbound

lemma controls_of_avoids {x y : G} (hx : L.Avoids x) (hy : L.Avoids y) :
    ∃ R : ℕ, Controls L.p R (Subgroup.zpowers x) (Subgroup.zpowers y) := by
  obtain ⟨m, hm⟩ := uniform _ hx
  obtain ⟨n, hn⟩ := uniform _ hy
  refine ⟨m + n, fun u a b hab => ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · change a⁻¹ * b ∈ Subgroup.zpowers x at hab
    obtain ⟨k, hk⟩ := hab
    have := hm a k
    dsimp only at hk
    rw [hk, mul_inv_cancel_left] at this; omega
  · change a⁻¹ * b ∈ Subgroup.zpowers y at hab
    obtain ⟨k, hk⟩ := hab
    have := hn a k
    dsimp only at hk
    rw [hk, mul_inv_cancel_left] at this; omega

lemma cyclic (n : ℤ) : L.p (L.s ^ n) = n := by simpa [L.zero] using L.shift n 1

lemma malnormal {g : G} (hg : g ∉ Subgroup.zpowers L.s) (m : ℤ)
    (hm : g * L.s ^ m * g⁻¹ ∈ Subgroup.zpowers L.s) : m = 0 := by
  obtain ⟨n, hn⟩ := hm
  change L.s ^ n = g * L.s ^ m * g⁻¹ at hn
  have e (j : ℤ) : L.s ^ (n * j) * g = g * L.s ^ (m * j) := by
    rw [zpow_mul, zpow_mul, hn, conj_zpow]; group
  let j : ℤ := (L.k : ℤ) + 1
  have h := L.right g hg (m * j)
  rw [← e, L.shift] at h
  have hn' : n = 0 := by
    by_contra ne
    have hnj : (n * j).natAbs ≥ L.k + 1 := by
      rw [Int.natAbs_mul]
      have : j.natAbs = L.k + 1 := by dsimp [j]; omega
      rw [this]; exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr ne)
    omega
  have hms : L.s ^ m = 1 := by
    rw [hn', zpow_zero] at hn
    have := (mul_inv_eq_one.mp hn.symm)
    exact mul_left_cancel (this.trans (mul_one g).symm)
  exact (cyclic (L := L) m).symm.trans ((congrArg L.p hms).trans L.zero)

end Axis

namespace Axis
variable {L : Axis G}

def atPt (L : Axis G) (x y : G) := L.p (x⁻¹ * y)
def par (L : Axis G) (x y : G) := x⁻¹ * y ∈ Subgroup.zpowers L.s

lemma invPt (L : Axis G) (g x y : G) : L.atPt (g * x) (g * y) = L.atPt x y := by
  simp [atPt, mul_assoc]
lemma rev_par {x y : G} (h : L.par x y) : L.par y x := by
  simpa [par] using (Subgroup.zpowers L.s).inv_mem h
lemma trans_par {x y z : G} (h : L.par x y) (h' : L.par y z) : L.par x z := by
  simpa [par, mul_assoc] using (Subgroup.zpowers L.s).mul_mem h h'
lemma view {x y z : G} (h : ¬L.par x y)
    (hd : L.k < (L.atPt x y - L.atPt x z).natAbs) :
    (L.atPt y x - L.atPt y z).natAbs ≤ L.k := by
  have he := L.weak _ h (y⁻¹ * z) (by simpa [atPt, mul_assoc] using hd)
  simpa [atPt] using he
lemma differ {x y u v : G} (h : L.par x y) :
    L.atPt x u - L.atPt x v = L.atPt y u - L.atPt y v := by
  obtain ⟨n, hn⟩ := h
  change L.s ^ n = x⁻¹ * y at hn
  have he (z) : L.atPt x z = n + L.atPt y z := by
    unfold atPt; rw [← L.shift, hn]; simp [mul_assoc]
  rw [he u, he v]; omega
lemma right_view {x y z : G} (h : ¬ L.par x y) (h' : L.par y z) :
    (L.atPt x z - L.atPt x y).natAbs ≤ L.k := by
  obtain ⟨n, hn⟩ := h'
  change L.s ^ n = y⁻¹ * z at hn
  simpa [atPt, hn, mul_assoc] using L.right (x⁻¹ * y) h n

/-- A track with a large, periodically labelled turn at every vertex. -/
structure Track (L : Axis G) where
  E : ℤ
  Epos : 0 < E
  Ek : (L.k : ℤ) ≤ E
  period : ℤ
  long : 50 < period
  r : G
  c : ℤ → G
  init : c 0 = 1
  periodic : ∀ n i : ℤ, c (n * period + i) = r ^ n * c i
  T : ℤ → ℤ
  large : ∀ i, 100 * E ≤ T i
  tags : ∀ i j, -(20 * E) ≤ T i - T j → T i - T j ≤ 20 * E → ∃ n, i = n * period + j
  distinct : ∀ i, ¬ L.par (c i) (c (i + 1))
  forward : ∀ i, (L.atPt (c i) (c (i + 1)) - T i).natAbs ≤ E
  back : ∀ i, (L.atPt (c (i + 1)) (c i)).natAbs ≤ 2 * E
  step : ∀ i x, ¬ L.par x (c i) → (L.atPt x (c i) - L.atPt x (c (i + 1))).natAbs ≤ 2 * E
  walk : ∀ g, Relation.ReflTransGen (fun x y => ∀ z, (L.atPt z x - L.atPt z y).natAbs ≤ E) 1 g

namespace Track
variable (S : Track L)

lemma ordered (i j : ℤ) (h : i < j) : ¬L.par (S.c i) (S.c j) ∧
    (L.atPt (S.c i) (S.c j) - S.T i).natAbs ≤ 2 * S.E ∧
    (L.atPt (S.c j) (S.c i)).natAbs ≤ 3 * S.E := by
  suffices ∀ (n : ℕ) (i j : ℤ), j - i = n + 1 → ¬L.par (S.c i) (S.c j) ∧
      (L.atPt (S.c i) (S.c j) - S.T i).natAbs ≤ 2 * S.E ∧
      (L.atPt (S.c j) (S.c i)).natAbs ≤ 3 * S.E from this (j - i - 1).toNat i j (by omega)
  intro n
  induction n with
  | zero =>
    intro i j he
    rw [show j = i + 1 by omega]
    exact ⟨S.distinct _, by have := S.forward i; omega, by have := S.back i; omega⟩
  | succ n ih =>
    intro i j he
    obtain ⟨hne, hf, hb⟩ := ih (i + 1) j (by omega)
    obtain ⟨hne', hf', hb'⟩ := ih i (j - 1) (by omega)
    have := S.large (i + 1); have := S.large (j - 1); have := S.Epos; have := S.Ek
    have hf0 := S.forward i; have hb0 := S.back i
    have he₁ : L.k < (L.atPt (S.c (i + 1)) (S.c i) - L.atPt (S.c (i + 1)) (S.c j)).natAbs := by
      omega
    have fb := view (fun h => S.distinct i (rev_par h)) he₁
    have hf1 := S.forward (j - 1); have hb1 := S.back (j - 1); have ne := S.distinct (j - 1)
    rw [sub_add_cancel] at hf1 hb1 ne
    have he₂ : L.k < (L.atPt (S.c (j - 1)) (S.c j) - L.atPt (S.c (j - 1)) (S.c i)).natAbs := by
      omega
    have bf := view ne he₂
    refine ⟨?_, by omega, by omega⟩
    intro hp
    have := right_view (fun h => S.distinct i (rev_par h)) hp
    omega

def left (i : ℤ) (x : G) := L.atPt (S.c i) x ≤ 10 * S.E

lemma after {i j : ℤ} {x : G} (h : i < j) (hl : S.left i x) :
    (L.atPt (S.c j) x).natAbs ≤ 4 * S.E := by
  obtain ⟨ne, hf, hb⟩ := S.ordered i j h
  unfold left at hl
  have := S.Epos; have := S.Ek; have := S.large i
  have := view ne (z := x) (by omega)
  omega

lemma before {i j : ℤ} {x : G} (h : i < j) (hr : ¬S.left j x) :
    (L.atPt (S.c i) x - S.T i).natAbs ≤ 3 * S.E := by
  obtain ⟨ne, hf, hb⟩ := S.ordered i j h
  unfold left at hr
  have := S.Epos; have := S.Ek
  have := view (fun e => ne (rev_par e)) (z := x) (by omega)
  omega

lemma mono {i j : ℤ} {x : G} (h : i ≤ j) (hl : S.left i x) : S.left j x := by
  rcases h.eq_or_lt with rfl | h
  · exact hl
  have := S.after h hl; unfold left; omega

lemma extremes (x : G) : ∃ i j, ¬ S.left i x ∧ S.left j x := by
  induction S.walk x with
  | refl =>
    obtain ⟨_, ha, _⟩ := S.ordered (-1) 0 (by decide)
    obtain ⟨_, _, hb⟩ := S.ordered 0 1 (by decide)
    rw [S.init] at ha hb
    have := S.large (-1); have := S.Epos
    exact ⟨-1, 1, by unfold left; omega, by unfold left; omega⟩
  | @tail a b _ hab ih =>
    obtain ⟨i, j, hi, hj⟩ := ih
    have := S.before (show i - 1 < i by omega) hi
    have := S.after (show j < j + 1 by omega) hj
    have := S.large (i - 1); have := S.Epos
    have := hab (S.c (i - 1)); have := hab (S.c (j + 1))
    exact ⟨i - 1, j + 1, by unfold left; omega, by unfold left; omega⟩

lemma cut (x : G) : ∃ j, ∀ i, S.left i x ↔ j ≤ i := by
  classical
  obtain ⟨a, b, ha, hb⟩ := S.extremes x
  have hab : a < b := by by_contra! h; exact ha (S.mono h hb)
  have ex : ∃ n : ℕ, S.left (a + n) x :=
    ⟨(b - a).toNat, by rwa [show a + ((b - a).toNat : ℤ) = b by omega]⟩
  refine ⟨a + Nat.find ex, fun i => ⟨fun hi => ?_, fun h => S.mono h (Nat.find_spec ex)⟩⟩
  have hai : a < i := by by_contra! h; exact ha (S.mono h hi)
  have := Nat.find_min' ex (show S.left (a + ((i - a).toNat : ℤ)) x from by
    rwa [show a + ((i - a).toNat : ℤ) = i by omega])
  omega

noncomputable def pos (x : G) := (S.cut x).choose
lemma cut_iff (i : ℤ) (x : G) : S.left i x ↔ S.pos x ≤ i := (S.cut x).choose_spec i

lemma late {i : ℤ} {x : G} (h : S.pos x < i) : (L.atPt (S.c i) x).natAbs ≤ 4 * S.E :=
  S.after h ((S.cut_iff _ _).mpr le_rfl)
lemma early {i : ℤ} {x : G} (h : i + 1 < S.pos x) :
    (L.atPt (S.c i) x - S.T i).natAbs ≤ 3 * S.E :=
  S.before (show i < i + 1 by omega) (by rw [S.cut_iff]; omega)

lemma coord (i : ℤ) : S.pos (S.c i) = i := by
  apply le_antisymm
  · rw [← S.cut_iff]; simp [left, atPt, L.zero]; have := S.Epos; omega
  · by_contra! h
    have := (S.cut_iff _ _).mpr (show S.pos (S.c i) ≤ i - 1 by omega)
    unfold left at this
    have := S.forward (i - 1)
    rw [sub_add_cancel] at this
    have := S.large (i - 1); have := S.Epos; omega

lemma add (n : ℤ) (x : G) : S.pos (S.r ^ n * x) = n * S.period + S.pos x := by
  have eq (i : ℤ) : S.pos (S.r ^ n * x) ≤ n * S.period + i ↔ S.pos x ≤ i := by
    rw [← S.cut_iff, ← S.cut_iff]; unfold left; rw [S.periodic, invPt]
  have := eq (S.pos x)
  have := eq (S.pos (S.r ^ n * x) - n * S.period)
  omega

lemma par_index {i j : ℤ} (h : L.par (S.c i) (S.c j)) : i = j := by
  rcases lt_trichotomy i j with ht | ht | ht
  · exact ((S.ordered i j ht).1 h).elim
  · exact ht
  · exact ((S.ordered j i ht).1 (rev_par h)).elim

lemma apart (x : G) (h : ∀ i, ¬ L.par x (S.c i)) (j : ℤ) :
    (L.atPt x (S.c j) - L.atPt x (S.c (S.pos x))).natAbs ≤ 6 * S.E := by
  let i := S.pos x
  change (L.atPt x (S.c j) - L.atPt x (S.c i)).natAbs ≤ 6 * S.E
  have := S.Epos; have := S.Ek
  have ha := S.step i x (h i)
  have hb := S.step (i - 1) x (h _)
  have hc := S.step (i - 2) x (h _)
  rw [sub_add_cancel] at hb
  rw [show i - 2 + 1 = i - 1 by omega] at hc
  by_cases hj : i + 1 < j
  · have := (S.ordered _ _ hj).2.1
    have := S.late (x := x) (show S.pos x < i + 1 by dsimp [i]; omega)
    have := S.large (i + 1)
    have := view (fun e => h (i + 1) (rev_par e)) (z := S.c j) (by omega)
    omega
  by_cases hj' : j < i - 2
  · have := (S.ordered _ _ hj').2.2
    have := S.early (x := x) (show i - 2 + 1 < S.pos x by dsimp [i]; omega)
    have := S.large (i - 2)
    have := view (fun e => h (i - 2) (rev_par e)) (z := S.c j) (by omega)
    omega
  have : j = i - 2 ∨ j = i - 1 ∨ j = i ∨ j = i + 1 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> omega

lemma value (i j : ℤ) :
    (L.atPt (S.c i) (S.c j) - (if i < j then S.T i else 0)).natAbs ≤ 3 * S.E := by
  rcases lt_trichotomy i j with ht | ht | ht
  · rw [ite_eq_left ht]; have := (S.ordered _ _ ht).2.1; omega
  · subst j; simp [atPt, L.zero]; have := S.Epos; omega
  · rw [ite_eq_right (not_lt.mpr ht.le), sub_zero]; exact (S.ordered _ _ ht).2.2

lemma catch_turn (g x : G) (m n : ℤ) (hm : m ≤ n) :
    (L.atPt x (g * S.c n) - L.atPt x (g * S.c m)).natAbs ≤ 12 * S.E ∨
    ∃ j, L.par x (g * S.c j) ∧
        (L.atPt x (g * S.c n) - L.atPt x (g * S.c m) - S.T j).natAbs ≤ 6 * S.E := by
  by_cases ex : ∃ j, L.par x (g * S.c j)
  · obtain ⟨j, hj⟩ := ex
    have eq := differ (u := g * S.c n) (v := g * S.c m) hj
    rw [invPt, invPt] at eq
    have := S.value j m; have := S.value j n; have := S.Epos
    by_cases he : m ≤ j ∧ j < n
    · right; refine ⟨j, hj, ?_⟩; split_ifs at * <;> omega
    left; split_ifs at * <;> omega
  left
  have h (j : ℤ) : ¬L.par (g⁻¹ * x) (S.c j) := by
    intro h; exact ex ⟨j, by simpa [par, mul_assoc] using h⟩
  have := S.apart _ h m; have := S.apart _ h n
  rw [← invPt L g⁻¹ x (g * S.c n), ← invPt L g⁻¹ x (g * S.c m), inv_mul_cancel_left,
    inv_mul_cancel_left]
  omega

lemma next_tag {g : G} {m n : ℤ} (hm : m ≤ n) (i : ℤ) (hi : S.pos (g * S.c m) < i)
    (hi' : i + 1 < S.pos (g * S.c n)) : ∃ z : ℤ, L.par (S.c i) (g * S.c (z * S.period + i)) := by
  have := S.late hi; have := S.early hi'; have := S.Epos; have := S.large i
  rcases S.catch_turn g (S.c i) m n hm with h | ⟨j, hj, h⟩
  · omega
  obtain ⟨z, hz⟩ := S.tags j i (by omega) (by omega)
  exact ⟨z, hz ▸ hj⟩

lemma par_move (L : Axis G) (g x y : G) : L.par (g * x) (g * y) ↔ L.par x y := by
  simp [par, mul_assoc]

lemma skip {i j l : ℤ} {g : G} (h : L.par (S.c i) (g * S.c j))
    (h' : L.par (S.c (i + 1)) (g * S.c l)) (t : ℤ) (hj : j ≠ t) (hl : l ≠ t) :
    (L.atPt (S.c t) (S.c j) - L.atPt (S.c t) (S.c l)).natAbs ≤ 4 * S.E := by
  have n1 : ¬ L.par (g * S.c t) (S.c i) := fun he => hj
    (S.par_index ((par_move L g _ _).mp (trans_par (rev_par h) (rev_par he))))
  have n2 : ¬ L.par (g * S.c t) (S.c (i + 1)) := fun he => hl
    (S.par_index ((par_move L g _ _).mp (trans_par (rev_par h') (rev_par he))))
  have := right_view n1 h; have := right_view n2 h'
  have := S.step i _ n1; have := S.Ek
  rw [← invPt L g (S.c t) (S.c j), ← invPt L g (S.c t) (S.c l)]
  omega

lemma consecutive {i j l : ℤ} {g : G} (h : L.par (S.c i) (g * S.c j))
    (h' : L.par (S.c (i + 1)) (g * S.c l)) : (l - j).natAbs ≤ 1 := by
  have aux (t : ℤ) (hj : j ≠ t) (hl : l ≠ t) := S.skip h h' t hj hl
  have := S.Epos
  by_cases he : j + 1 < l
  · have := aux (j + 1) (by omega) (by omega)
    have := (S.ordered _ _ he).2.1; have := S.back j; have := S.large (j + 1); omega
  by_cases he' : l + 1 < j
  · have := aux (l + 1) (by omega) (by omega)
    have := (S.ordered _ _ he').2.1; have := S.back l; have := S.large (l + 1); omega
  omega

lemma two_fix {i : ℤ} {g : G} (h : L.par (S.c i) (g * S.c i))
    (h' : L.par (S.c (i + 1)) (g * S.c (i + 1))) : g = 1 := by
  obtain ⟨n, hn⟩ := h
  change L.s ^ n = (S.c i)⁻¹ * (g * S.c i) at hn
  have hne : (S.c (i + 1))⁻¹ * S.c i ∉ Subgroup.zpowers L.s := fun he => S.distinct i (rev_par he)
  have hz := malnormal (L := L) hne n (by rw [hn]; simpa [par, mul_assoc] using h')
  rw [hz, zpow_zero] at hn
  simpa [mul_assoc] using congrArg (fun a => S.c i * a * (S.c i)⁻¹) hn.symm

lemma aligned {g : G} {m n : ℤ} (hm : m ≤ n) (hf : S.pos (g * S.c m) + 4 < S.pos (g * S.c n)) :
    g ∈ Subgroup.zpowers S.r := by
  let i := S.pos (g * S.c m) + 1
  obtain ⟨z, h⟩ := S.next_tag (g := g) hm i (by dsimp [i]; omega) (by dsimp [i]; omega)
  obtain ⟨w, h'⟩ := S.next_tag (g := g) hm (i + 1) (by dsimp [i]; omega) (by dsimp [i]; omega)
  have lim := S.consecutive h h'
  have eq : w = z := by
    have := S.long
    rcases lt_trichotomy w z with e | e | e
    · have := Int.mul_le_mul_of_nonneg_right (show w + 1 ≤ z by omega) (show 0 ≤ S.period by omega)
      rw [add_mul, one_mul] at this; omega
    · exact e
    · have := Int.mul_le_mul_of_nonneg_right (show z + 1 ≤ w by omega) (show 0 ≤ S.period by omega)
      rw [add_mul, one_mul] at this; omega
  subst w
  rw [S.periodic, ← mul_assoc] at h h'
  exact ⟨-z, by change S.r ^ (-z) = g; rw [zpow_neg, ← mul_eq_one_iff_eq_inv.mp (S.two_fix h h')]⟩

lemma across {g : G} (h : g ∉ Subgroup.zpowers S.r) (m n : ℤ) :
    (S.pos (g * S.c n) - S.pos (g * S.c m)).natAbs ≤ 4 := by
  have aux (a b : ℤ) (he : a ≤ b) : (S.pos (g * S.c b) - S.pos (g * S.c a)).natAbs ≤ 4 := by
    have hf : ¬ S.pos (g * S.c a) + 4 < S.pos (g * S.c b) := fun e => h (S.aligned he e)
    by_cases hr : S.pos (g * S.c b) + 4 < S.pos (g * S.c a)
    · let i := S.pos (g * S.c b) + 1
      have := S.early (show i + 1 < S.pos (g * S.c a) by dsimp [i]; omega)
      have := S.late (show S.pos (g * S.c b) < i by dsimp [i]; omega)
      have := S.large i; have := S.Epos
      rcases S.catch_turn g (S.c i) a b he with hh | ⟨j, hj, hh⟩
      · omega
      have := S.large j; omega
    omega
  rcases le_total m n with he | he
  · exact aux m n he
  · have := aux n m he; omega

lemma jump {x y : G} (h : 12 < (S.pos x - S.pos y).natAbs) :
    ∃ i : ℤ, 6 < (S.pos x - i).natAbs ∧ ∀ z, (S.pos x - S.pos z).natAbs ≤ 4 →
      20 * S.E < (L.atPt (S.c i) z - L.atPt (S.c i) y).natAbs := by
  have := S.Epos
  by_cases hxy : S.pos x < S.pos y
  · let i := S.pos x + 7
    have hi : i = S.pos x + 7 := rfl
    refine ⟨i, by omega, fun z hz => ?_⟩
    have := S.late (show S.pos z < i by omega)
    have := S.early (show i + 1 < S.pos y by omega)
    have := S.large i; omega
  · let i := S.pos x - 7
    have hi : i = S.pos x - 7 := rfl
    refine ⟨i, by omega, fun z hz => ?_⟩
    have := S.early (show i + 1 < S.pos z by omega)
    have := S.late (show S.pos y < i by omega)
    have := S.large i; omega

lemma close_par {i : ℤ} {x : G} (h : L.par (S.c i) x) : (S.pos x - i).natAbs ≤ 2 := by
  have := S.Ek; have := S.Epos
  by_cases ht : S.pos x < i - 1
  · have ne := (S.ordered (i - 1) i (by omega)).1
    have := right_view ne h
    have := S.late ht
    have := (S.ordered (i - 1) i (by omega)).2.1
    have := S.large (i - 1); omega
  by_cases ht' : i + 1 + 1 < S.pos x
  · have := right_view (fun e => S.distinct i (rev_par e)) h
    have := S.early ht'; have := S.back i; have := S.large (i + 1); omega
  omega

lemma lateral {x y : G} (h : L.par x y) : (S.pos x - S.pos y).natAbs ≤ 12 := by
  by_contra! hd
  obtain ⟨i, hi, hj⟩ := S.jump hd
  have hn : ¬ L.par (S.c i) x := fun e => by have := S.close_par e; omega
  have := right_view hn h; have := hj x (by omega); have := S.Ek; have := S.Epos; omega

lemma crossing {g x : G} (ng : g ∉ Subgroup.zpowers S.r)
    (h : 12 < (S.pos g - S.pos (g * x)).natAbs) : (S.pos g⁻¹ - S.pos x).natAbs ≤ 12 := by
  by_contra! h'
  obtain ⟨i, hi, hi'⟩ := S.jump h
  obtain ⟨j, hj, hj'⟩ := S.jump h'
  have ha := S.across ng 0 j
  have hb := S.across (g := g⁻¹) (fun e => ng (by simpa using (Subgroup.zpowers S.r).inv_mem e)) 0 i
  rw [S.init, mul_one] at ha hb
  have hp := hi' _ (show (S.pos g - S.pos (g * S.c j)).natAbs ≤ 4 by omega)
  have hq := hj' _ (show (S.pos g⁻¹ - S.pos (g⁻¹ * S.c i)).natAbs ≤ 4 by omega)
  rw [← invPt L g _ (g⁻¹ * S.c i), ← invPt L g _ x, mul_inv_cancel_left] at hq
  have := S.Ek; have := S.Epos
  by_cases ne : L.par (S.c i) (g * S.c j)
  · have := S.close_par ne; omega
  have := view ne (z := g * x) (by omega); omega

lemma bounded_pos (x : G) : ∃ n : ℕ, ∀ g : G, (S.pos (g * x) - S.pos g).natAbs ≤ n := by
  induction S.walk x with
  | refl => exact ⟨0, by simp⟩
  | @tail a b _ hab ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 12, fun g => ?_⟩
    have := hn g
    by_contra! he
    obtain ⟨i, hi, hj⟩ := S.jump (x := g * a) (y := g * b) (by omega)
    have := hj (g * a) (by omega)
    have hh := hab (g⁻¹ * S.c i)
    rw [← invPt L g _ a, ← invPt L g _ b, mul_inv_cancel_left] at hh
    have := S.Epos; omega

lemma bounded_turn : ∃ C : ℕ, ∀ i, S.T i ≤ C := by
  -- A bound on the labels is supplied by the finite alphabet of one period.
  have ht : ∀ j, S.T j ≤ S.T (j % S.period) + 2 * S.E := by
    intro j
    have h₁ := S.forward j
    have h₂ := S.forward (j % S.period)
    have ha := S.periodic (j / S.period) (j % S.period)
    have hb := S.periodic (j / S.period) (j % S.period + 1)
    have eq : (j / S.period) * S.period + j % S.period = j := by
      rw [add_comm, Int.emod_add_ediv_mul]
    rw [eq] at ha
    rw [← add_assoc, eq] at hb
    rw [ha, hb, invPt] at h₁; omega
  have hh (n : ℕ) : ∃ C : ℕ, ∀ j : ℤ, 0 ≤ j → j ≤ n → S.T j + 2 * S.E ≤ C := by
    induction n with
    | zero =>
      exact ⟨(S.T 0 + 2 * S.E).toNat, fun j hj hj' => by rw [show j = 0 by omega]; omega⟩
    | succ n ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨C + (S.T (n + 1) + 2 * S.E).toNat, fun j hj hj' => ?_⟩
      by_cases he : j ≤ n
      · have := hC j hj he; omega
      rw [show j = (n : ℤ) + 1 by omega]; omega
  obtain ⟨C, hC⟩ := hh S.period.toNat
  have := S.long
  exact ⟨C, fun i => (ht i).trans (hC _ (Int.emod_nonneg _ (by omega))
    (by have := Int.emod_lt_of_pos i (show 0 < S.period by omega); omega))⟩

lemma range_old : ∃ C : ℕ, ∀ (g : G) (j : ℤ), (L.p (g * S.c j) - L.p g).natAbs ≤ C := by
  obtain ⟨M, hM⟩ := S.bounded_turn
  refine ⟨M + 12 * S.E.toNat, fun g j => ?_⟩
  have aux (l r : ℤ) (h : l ≤ r) :
      (L.p (g * S.c r) - L.p (g * S.c l)).natAbs ≤ M + 12 * S.E.toNat := by
    have := S.Epos
    rcases S.catch_turn g 1 l r h with he | ⟨i, _, hi⟩
    · simp only [atPt, inv_one, one_mul] at he; omega
    have := hM i; have := S.large i
    simp only [atPt, inv_one, one_mul] at hi; omega
  rcases le_total 0 j with he | he
  · simpa [S.init] using aux _ _ he
  · have := aux _ _ he; rw [S.init, mul_one] at this; omega

lemma mixed : ∃ C : ℕ, ∀ g x : G, 12 < (S.pos g - S.pos (g * x)).natAbs →
    (L.p g⁻¹ - L.p x).natAbs ≤ C := by
  obtain ⟨M, hM⟩ := S.range_old
  refine ⟨M + L.k, fun g x h => ?_⟩
  obtain ⟨i, hi, hj⟩ := S.jump h
  have hn : ¬ L.par (S.c i) g := fun e => by have := S.close_par e; omega
  have := S.Epos; have := S.Ek
  have := hj g (by omega)
  have hp := view hn (z := g * x) (by omega)
  simp only [atPt, inv_mul_cancel_left] at hp
  have := hM g⁻¹ i; omega

lemma power (n : ℤ) : S.c (n * S.period) = S.r ^ n := by simpa [S.init] using S.periodic n 0

lemma none_par (m : ℤ) (h : S.r ^ m ∈ Subgroup.zpowers L.s) : m = 0 := by
  have hp : L.par (S.c 0) (S.c (m * S.period)) := by simp [par, S.init, S.power, h]
  have he := S.par_index hp
  have := S.long
  exact (mul_eq_zero.mp he.symm).resolve_right (by omega)

lemma s_out : L.s ∉ Subgroup.zpowers S.r := by
  rintro ⟨m, hm⟩
  change S.r ^ m = L.s at hm
  have := S.none_par m (by rw [hm]; exact Subgroup.mem_zpowers _)
  rw [this, zpow_zero] at hm
  have := cyclic (L := L) 1
  rw [zpow_one, ← hm, L.zero] at this; omega

lemma div_general (a b n : ℤ) (h : (a - b).natAbs ≤ n * S.period) :
    (a / S.period - b / S.period).natAbs ≤ n := by
  have h1 (u v : ℤ) (h : u ≤ v + n * S.period) : u / S.period ≤ v / S.period + n := by
    have := S.long
    have hh := Int.ediv_le_ediv (show 0 < S.period by omega) h
    rwa [Int.add_mul_ediv_right _ _ (by omega)] at hh
  have := h1 a b (by omega); have := h1 b a (by omega); omega

lemma div_bound (a b : ℤ) (h : (a - b).natAbs ≤ 12) :
    (a / S.period - b / S.period).natAbs ≤ 1 := by
  have := S.div_general a b 1 (by rw [one_mul]; have := S.long; omega); omega

lemma div_wide (a b : ℤ) (n : ℕ) (h : (a - b).natAbs ≤ n) :
    (a / S.period - b / S.period).natAbs ≤ n + 1 := by
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ S.period by have := S.long; omega)
    (show (0 : ℤ) ≤ n by omega)
  rw [mul_one] at this
  have := S.div_general a b n (by omega); omega

noncomputable def newAxis : Axis G where
  s := S.r
  b := L.s
  outside := S.s_out
  p g := S.pos g / S.period
  k := 1
  zero := by have := S.coord 0; rw [S.init] at this; simp [this]
  shift n x := by
    rw [S.add, add_comm, Int.add_mul_ediv_right _ _ (by have := S.long; omega), add_comm]
  right x hx n := by
    have he := S.across hx 0 (n * S.period)
    rw [S.power, S.init, mul_one] at he
    exact div_bound S _ _ (by omega)
  weak x hx y h := by
    exact div_bound S _ _ (S.crossing hx (by
      by_contra! hl; exact h.not_ge (div_bound S _ _ hl)))
  bounded g := by
    obtain ⟨n, hn⟩ := S.bounded_pos g
    refine ⟨n + 1, fun x => ?_⟩
    exact S.div_wide _ _ n (hn x)

lemma pos_one : S.pos 1 = 0 := by simpa [S.init] using S.coord 0

lemma avoids {z : G} (hz : z ≠ 1) (h : ∀ g : G, ∃ N : ℕ, ∀ m : ℤ,
    (S.pos (g * z ^ m) - S.pos g).natAbs ≤ N) : S.newAxis.Avoids z := by
  intro x hx
  obtain ⟨i, hi⟩ := hx
  change S.r ^ i = x * z * x⁻¹ at hi
  by_cases he : i = 0
  · subst i
    rw [zpow_zero] at hi
    exact hz (mul_left_cancel ((mul_inv_eq_one.mp hi.symm).trans (mul_one x).symm))
  obtain ⟨N, hN⟩ := h x
  let j : ℤ := N + 1
  have e : x * z ^ j = S.r ^ (i * j) * x := by rw [zpow_mul, hi, conj_zpow]; group
  have eq := hN j
  rw [e, S.add, add_sub_cancel_right, Int.natAbs_mul, Int.natAbs_mul] at eq
  have := Nat.le_mul_of_pos_right (i.natAbs * j.natAbs)
    (Int.natAbs_pos.mpr (by have := S.long; omega : S.period ≠ 0))
  have := Nat.le_mul_of_pos_left j.natAbs (Int.natAbs_pos.mpr he)
  dsimp [j] at *; omega

end Track

def WalkBound (L : Axis G) (N : ℕ) := ∀ g,
  Relation.ReflTransGen (fun x y => ∀ z, (L.atPt z x - L.atPt z y).natAbs ≤ N) 1 g

lemma gen_bound [Group.FG G] (L : Axis G) : ∃ N, L.WalkBound N := by
  classical
  obtain ⟨n, s, _, hs⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  choose B hB using L.bounded
  let N := s.sup B
  let r := fun x y => ∀ z, (L.atPt z x - L.atPt z y).natAbs ≤ N
  have trans (a b : G) (h : Relation.ReflTransGen r 1 b) : Relation.ReflTransGen r a (a * b) := by
    induction h with
    | refl => rw [mul_one]
    | @tail x y _ hxy ih =>
      refine .tail ih (fun z => ?_)
      have he := hxy (a⁻¹ * z)
      simpa [atPt, mul_assoc] using he
  have rev (a b : G) (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact .head (fun z => by have := he z; omega) ih
  refine ⟨N, fun g => ?_⟩
  have hg : g ∈ Subgroup.closure (s : Set G) := by rw [hs]; exact Subgroup.mem_top _
  change Relation.ReflTransGen r 1 g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    refine .single fun z => ?_
    have h : B x ≤ N := Finset.le_sup (f := B) (show x ∈ s from hx)
    have := hB x (z⁻¹)
    simp only [atPt, mul_one]; omega
  | one => exact .refl
  | mul a b _ _ ha hb => exact ha.trans (trans a b hb)
  | inv a _ ha => exact rev _ _ (by simpa using trans a⁻¹ _ ha)

private def seq (f : ℤ → G) (z : ℤ) : G :=
  Int.inductionOn' (motive := fun _ => G) z 0 1 (fun k _ x => x * f k)
    (fun k _ x => x * (f (k - 1))⁻¹)

private lemma seq_zero (f : ℤ → G) : seq f 0 = 1 := Int.inductionOn'_self
private lemma seq_next (f : ℤ → G) (z : ℤ) : seq f (z + 1) = seq f z * f z := by
  by_cases hz : 0 ≤ z
  · unfold seq; rw [Int.inductionOn'_add_one hz]
  have hp (i : ℤ) (hi : i ≤ 0) : seq f (i - 1) = seq f i * (f (i - 1))⁻¹ := by
    unfold seq; rw [Int.inductionOn'_sub_one hi]
  have h := hp (z + 1) (by omega)
  rw [add_sub_cancel_right] at h
  rw [h, inv_mul_cancel_right]

private lemma seq_period (f : ℤ → G) (P : ℤ) (h : ∀ n i, f (n * P + i) = f i) :
    ∀ n i, seq f (n * P + i) = seq f P ^ n * seq f i := by
  have eq (n i : ℤ) : seq f (n * P + i) = seq f (n * P) * seq f i := by
    induction i using Int.induction_on with
    | zero => simp [seq_zero]
    | succ i ih => rw [← add_assoc, seq_next, h, ih, seq_next, mul_assoc]
    | pred i ih =>
      apply mul_right_cancel (b := f (-(i : ℤ) - 1))
      rw [mul_assoc, ← seq_next, sub_add_cancel, ← h n (-(i : ℤ) - 1), ← seq_next]
      rwa [add_assoc, sub_add_cancel]
  have eq' (n : ℤ) : seq f (n * P) = (seq f P) ^ n := by
    induction n using Int.induction_on with
    | zero => simp [seq_zero]
    | succ i ih => rw [add_mul, one_mul, eq, ih, zpow_add, zpow_one]
    | pred i ih =>
      apply mul_right_cancel (b := seq f P)
      rw [← eq, sub_mul, one_mul, sub_add_cancel, ih, zpow_sub, zpow_one, inv_mul_cancel_right]
  intro n i; rw [eq, eq']

/-- One period ends with `z⁻¹`; all other letters lie in H. -/
lemma make_track [Group.FG G] (L : Axis G) (H : Subgroup G) (hs : L.s ∈ H) (hb : L.b ∈ H)
    (z : G) (hz : z ∉ Subgroup.zpowers L.s) (P : ℤ) (hP : 50 < P) (D : ℕ) :
    ∃ S : Track L, S.period = P ∧ D ≤ S.E ∧ S.r * z ∈ H := by
  obtain ⟨N, hN⟩ := gen_bound L
  obtain ⟨m, hm⟩ := L.bounded L.b
  obtain ⟨n, hn⟩ := L.bounded z⁻¹
  let E : ℤ := 1 + (N : ℤ) + D + L.k + m + n + (L.p L.b).natAbs +
    (L.p L.b⁻¹).natAbs + (L.p z).natAbs + (L.p z⁻¹).natAbs
  have he : E > 0 := by dsimp [E]; omega
  have hk : L.k ≤ E := by dsimp [E]; omega
  let T (i : ℤ) := 100 * E + (i % P) * (30 * E)
  let v (i : ℤ) := if i % P = P - 1 then z⁻¹ else L.b
  let f (i : ℤ) := L.s ^ (T i) * v i
  let c := seq f
  have per (n i : ℤ) : f (n * P + i) = f i := by
    simp [f, T, v, add_comm (n * P), Int.add_mul_emod_self_right]
  have ht (i : ℤ) : 100 * E ≤ T i := by
    have := Int.mul_nonneg (Int.emod_nonneg i (by omega : P ≠ 0)) (show 0 ≤ 30 * E by omega)
    unfold T; omega
  have ht' (i j : ℤ) (lo : -(20 * E) ≤ T i - T j) (up : T i - T j ≤ 20 * E) :
      ∃ n, i = n * P + j := by
    unfold T at lo up
    have eq : i % P = j % P := by
      rcases lt_trichotomy (i % P) (j % P) with hh | hh | hh
      · have := Int.mul_le_mul_of_nonneg_right (show i % P + 1 ≤ j % P by omega)
          (show 0 ≤ 30 * E by omega)
        rw [add_mul, one_mul] at this; omega
      · exact hh
      · have := Int.mul_le_mul_of_nonneg_right (show j % P + 1 ≤ i % P by omega)
          (show 0 ≤ 30 * E by omega)
        rw [add_mul, one_mul] at this; omega
    exact ⟨i / P - j / P, by
      rw [sub_mul]; have := Int.emod_add_ediv_mul i P; have := Int.emod_add_ediv_mul j P; omega⟩
  have hvi (i : ℤ) : v i ∉ Subgroup.zpowers L.s := by
    unfold v; split
    · exact fun h => hz (by simpa using (Subgroup.zpowers L.s).inv_mem h)
    · exact L.outside
  have hw : ∀ g,
      Relation.ReflTransGen (fun x y => ∀ u, (L.atPt u x - L.atPt u y).natAbs ≤ E) 1 g := by
    intro g
    induction hN g with
    | refl => exact .refl
    | tail _ h ih =>
      have hne : (N : ℤ) ≤ E := by dsimp [E]; omega
      exact .tail ih (fun x => by have := h x; omega)
  have hc (i : ℤ) : c (i + 1) = c i * (L.s ^ (T i) * v i) := seq_next f i
  have hdis (i : ℤ) : ¬L.par (c i) (c (i + 1)) := by
    rw [par, hc, inv_mul_cancel_left]
    intro h
    have hm : L.s ^ T i ∈ Subgroup.zpowers L.s := ⟨_, rfl⟩
    exact hvi i
      (by simpa using (Subgroup.zpowers L.s).mul_mem ((Subgroup.zpowers L.s).inv_mem hm) h)
  have hfwd (i : ℤ) : (L.atPt (c i) (c (i + 1)) - T i).natAbs ≤ E := by
    rw [atPt, hc, inv_mul_cancel_left, L.shift]; dsimp [v, E]; split <;> omega
  have hbk (i : ℤ) : (L.atPt (c (i + 1)) (c i)).natAbs ≤ 2 * E := by
    have hh := L.right (v i)⁻¹
      (fun h => hvi i (by simpa using (Subgroup.zpowers L.s).inv_mem h)) (-(T i))
    rw [zpow_neg] at hh
    simp only [atPt, hc, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    have : ((L.p (v i)⁻¹).natAbs : ℤ) ≤ E := by
      dsimp [v, E]; split <;> (try simp only [inv_inv]) <;> omega
    omega
  have hstep (i : ℤ) (x : G) (h : ¬L.par x (c i)) :
      (L.atPt x (c i) - L.atPt x (c (i + 1))).natAbs ≤ 2 * E := by
    have hr := L.right _ h (T i)
    have hq (a : G) : (L.p (a * v i) - L.p a).natAbs ≤ E := by
      dsimp [v, E]; split <;> have := hm a <;> have := hn a <;> omega
    rw [atPt, atPt, hc, ← mul_assoc, ← mul_assoc]
    have := hq (x⁻¹ * c i * L.s ^ T i); omega
  refine ⟨⟨E, he, hk, P, hP, c P, c, seq_zero f, seq_period f P per, T, ht, ht', hdis, hfwd, hbk,
    hstep, hw⟩, rfl, by dsimp [E]; omega, ?_⟩
  change c P * z ∈ H
  have hold (j : ℕ) (hj : (j : ℤ) ≤ P - 1) : c j ∈ H := by
    induction j with
    | zero => simp [c, seq_zero]
    | succ j ih =>
      rw [Nat.cast_succ, hc]
      have hv : v j = L.b := by
        unfold v; rw [Int.emod_eq_of_lt (by omega) (by omega), ite_eq_right (by omega)]
      rw [hv]; exact H.mul_mem (ih (by omega)) (H.mul_mem (H.zpow_mem hs _) hb)
  have hold' : c (P - 1) ∈ H := by
    simpa only [Int.toNat_of_nonneg (show 0 ≤ P - 1 by omega)] using hold (P - 1).toNat (by omega)
  have hv : v (P - 1) = z⁻¹ := by
    unfold v; rw [Int.emod_eq_of_lt (by omega) (by omega), ite_eq_left rfl]
  have e := hc (P - 1); rw [sub_add_cancel, hv] at e
  rw [e, mul_assoc, inv_mul_cancel_right]; exact H.mul_mem hold' (H.zpow_mem hs _)

lemma choose_bound (L : Axis G) (x : G) (hx : x ≠ 1) :
    ∃ D : ℕ, ∀ S : Track L, D ≤ S.E → S.newAxis.Avoids x := by
  by_cases ha : L.Avoids x
  · obtain ⟨D, hD⟩ := uniform x ha
    refine ⟨D, fun S he => S.avoids hx (fun g => ⟨12, fun m => ?_⟩)⟩
    by_contra! h
    obtain ⟨i, _, hh⟩ := S.jump h
    have hd := hD ((S.c i)⁻¹ * g) m
    rw [mul_assoc] at hd
    have hp := hh (g * x ^ m) (by omega)
    unfold atPt at hp
    have := S.Epos; omega
  unfold Avoids at ha
  push Not at ha
  obtain ⟨a, ha⟩ := ha
  refine ⟨0, fun S _ => S.avoids hx (fun g => ?_)⟩
  obtain ⟨N, hN⟩ := S.bounded_pos a
  refine ⟨2 * N + 12, fun m => ?_⟩
  have hp : L.par (g * a⁻¹) (g * a⁻¹ * (a * x * a⁻¹) ^ m) := by
    rw [par, inv_mul_cancel_left]; exact (Subgroup.zpowers _).zpow_mem ha _
  have hh := S.lateral hp
  have := hN (g * a⁻¹)
  rw [inv_mul_cancel_right] at this
  have h' := hN (g * a⁻¹ * (a * x * a⁻¹) ^ m)
  rw [conj_zpow, show g * a⁻¹ * (a * x ^ m * a⁻¹) * a = g * x ^ m by group] at h'
  rw [conj_zpow] at hh; omega

lemma choose_pair [Group.FG G] (L : Axis G) {x a : G} (hx : x ≠ 1) (ha : a ≠ 1) :
    ∃ M : Axis G, ∃ D, Controls M.p D (Subgroup.zpowers x) (Subgroup.zpowers a) := by
  obtain ⟨d, hd⟩ := choose_bound L x hx
  obtain ⟨e, he⟩ := choose_bound L a ha
  obtain ⟨S, _, h, _⟩ := make_track L ⊤ (Subgroup.mem_top _) (Subgroup.mem_top _) L.b L.outside
    60 (by decide) (d + e)
  exact ⟨S.newAxis, controls_of_avoids (hd S (by omega)) (he S (by omega))⟩

end Axis
end Lines

namespace Sharp.Frame
variable {G : Type} [Group G] (F : Frame G)
noncomputable def wind : Wind.Data G F.Vertex where
  d := F.gap
  k := 240 * F.k
  kp := by have := F.kp; omega
  active := F.actives
  rot i := MulAction.stabilizer G i
  act := F.active_move
  inv := F.gap_move
  symm := F.gap_symm
  self := F.gap_self
  zero := F.gap_zero
  tri := F.gap_tri
  strong := fun {i a b} h => F.gap_strong (show 200 * F.k < F.gap i a b by omega)
  fin := fun x y => (F.gap_fin x y).subset
    (fun i h => lt_of_le_of_lt (by omega : 200 * F.k ≤ 240 * F.k) h)
  fix := fun h => h
  conj g i h hh := by
    change h • i = i at hh
    change (g * h * g⁻¹) • (g • i) = g • i
    rw [mul_smul, inv_smul_smul, mul_smul, hh]
  jump := fun hi hg hn => F.jump hi hg hn
  reduce := fun hi => F.reduce hi

def hub := F.atG false 1
def pin : F.Vertex := (F.hub, F.hub)
def centre : F.Vertex := (F.atG true 1, F.atG true 1)
lemma ca : F.centre ∈ F.wind.active := ⟨rfl, rfl⟩
lemma po : F.pin ∉ F.wind.active := fun h => Bool.false_ne_true h.2
lemma stabilizes {i : F.Vertex} (hi : i ∈ F.wind.active) {g : G} (h : i = g • i) :
    g ∈ F.wind.kernel :=
  F.wind.sub_hull hi (show g • i = i from h.symm)
lemma killed : F.s true ∈ F.wind.kernel := by
  have he : F.atG true 1 = F.s true • F.atG true 1 := by
    rw [F.move, F.eq, inv_one, one_mul, mul_one]; exact Subgroup.mem_zpowers _
  exact F.stabilizes F.ca (Prod.ext he he)

instance kn : F.wind.kernel.Normal := ⟨fun _ h g => F.wind.normal h g⟩
noncomputable abbrev q := QuotientGroup.mk' F.wind.kernel

lemma kmem {g : G} : F.q g = 1 ↔ g ∈ F.wind.kernel := QuotientGroup.eq_one_iff _
lemma fixes {g : G} : g • F.hub = F.hub ↔ g ∈ Subgroup.zpowers (F.s false) := by
  rw [hub, F.move, eq_comm, F.eq, inv_one, one_mul, mul_one]

lemma fixed (n : ℤ) : F.s false ^ n • F.hub = F.hub := F.fixes.mpr ⟨n, rfl⟩
lemma fixed_pin (n : ℤ) : F.s false ^ n • F.pin = F.pin := Prod.ext (F.fixed n) (F.fixed n)

lemma origin {x : G} : F.eval F.hub x = F.eval F.hub 1 + F.p false x := by
  have he : F.atG false (F.rep F.hub) = F.atG false 1 := F.rep_eq F.hub
  obtain ⟨n, hn⟩ := F.pow_of_eq he
  have hn' : (F.rep F.hub)⁻¹ = F.s false ^ n := by
    simpa using congrArg (fun z => (F.rep F.hub)⁻¹ * z) hn
  change F.p false ((F.rep F.hub)⁻¹ * x) = F.p false ((F.rep F.hub)⁻¹ * 1) + _
  rw [hn', F.shift, F.shift, F.zero, add_zero]

open scoped Classical in
noncomputable def loc (g : G) := if g • F.hub = F.hub then F.p false g
  else F.base.q F.hub (g • F.hub) - F.eval F.hub 1

lemma loc_est (g : G) : (F.loc g - F.p false g).natAbs ≤ 7 * F.k := by
  unfold loc; split
  · omega
  next h =>
    have := F.estimate (Ne.symm h) (y := g) (by rw [F.tag_move, hub, F.move, mul_one]; rfl)
    rw [F.origin] at this; omega

lemma loc_left (n : ℤ) (x : G) : F.loc (F.s false ^ n * x) = n + F.loc x := by
  have he := F.fixed n
  have hp : (F.s false ^ n * x) • F.hub = F.hub ↔ x • F.hub = F.hub := by
    rw [mul_smul]; exact ⟨fun e => MulAction.injective _ (e.trans he.symm), fun e => by rw [e, he]⟩
  by_cases h : x • F.hub = F.hub
  · simp [loc, h, hp.mpr h, F.shift]
  rw [loc, loc, ite_eq_right (mt hp.mp h), ite_eq_right h, mul_smul]
  have em := F.moved (F.s false ^ n) (Ne.symm h)
  rw [he] at em
  have ht := F.move_eval (F.s false ^ n) F.hub 1
  rw [he, F.origin, F.shift, F.zero] at ht
  simp only [Bool.false_eq_true, ite_false, mul_one, add_zero] at ht
  rw [em]; omega

lemma loc_right (x : G) (hx : x • F.hub ≠ F.hub) (n : ℤ) : F.loc (x * F.s false ^ n) = F.loc x := by
  simp [loc, mul_smul, F.fixed, hx]

def OK (x : G) := ∀ i ∈ F.wind.active, F.gap i F.pin (x • F.pin) ≤ 62 * (240 * F.k)

lemma okay_one : F.OK 1 := by intro i _; rw [one_smul, F.gap_self]; omega
lemma okay_inv {x : G} (h : F.OK x) : F.OK x⁻¹ := by
  intro i hi
  rw [← F.gap_move x, smul_inv_smul, F.gap_symm]
  exact h _ ((F.active_move ..).mpr hi)
lemma okay_left (n : ℤ) {x : G} (h : F.OK x) : F.OK (F.s false ^ n * x) := by
  intro i hi
  rw [mul_smul, ← F.gap_move (F.s false ^ n)⁻¹, inv_smul_smul, ← zpow_neg, F.fixed_pin]
  exact h _ ((F.active_move ..).mpr hi)
lemma okay_right (n : ℤ) {x : G} (h : F.OK x) : F.OK (x * F.s false ^ n) := by
  intro i hi; rw [mul_smul, F.fixed_pin]; exact h _ hi

lemma reps (b : G ⧸ F.wind.kernel) : ∃ x, F.q x = b ∧ F.OK x := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective F.wind.kernel b
  obtain ⟨g, hg, hmin⟩ := F.wind.min_rep F.wind.kernel F.pin (x • F.pin)
  refine ⟨g * x, by rw [map_mul, F.kmem.mpr hg, one_mul], ?_⟩
  intro i hi; rw [mul_smul]
  exact F.wind.short hmin hi (F.wind.sub_hull hi)

lemma separate {x y : G} (he : F.q x = F.q y) (ne : x ≠ y) :
    ∃ i ∈ F.wind.active, 90 * (240 * F.k) < F.gap i (x • F.pin) (y • F.pin) := by
  have hmem : x⁻¹ * y ∈ F.wind.kernel := F.kmem.mp (by rw [map_mul, map_inv, he, inv_mul_cancel])
  obtain ⟨i, hi, hd⟩ := (F.wind.greendlinger F.ca).big hmem (mt inv_mul_eq_one.mp ne) F.po
  refine ⟨x • i, (F.active_move ..).mpr hi, ?_⟩
  rw [mul_smul] at hd
  change 90 * (240 * F.k) < F.gap i F.pin (x⁻¹ • y • F.pin) at hd
  rwa [← F.gap_move x, smul_inv_smul] at hd

lemma anchor_eq {x y : G} (hx : F.OK x) (hy : F.OK y) (he : F.q x = F.q y) : F.loc x = F.loc y := by
  by_cases h : x = y
  · rw [h]
  obtain ⟨i, hi, hd⟩ := F.separate he h
  have h1 := hx i hi; have h2 := hy i hi
  have ht := F.gap_tri (show i ≠ F.pin from fun e => F.po (e ▸ hi)) (x • F.pin) (y • F.pin)
  rw [F.gap_symm i (x • F.pin) F.pin] at ht
  have aux (z : G) (hz : 200 * F.k < F.gap i F.pin (z • F.pin)) : z • F.hub ≠ F.hub ∧
      F.base.q F.hub (z • F.hub) = F.base.q F.hub i.1 := by
    obtain ⟨u, v⟩ := i
    change u = v ∧ u.tag = true at hi; obtain ⟨rfl, _⟩ := hi
    change 200 * F.k < F.gap (u, u) (F.hub, F.hub) (z • F.hub, z • F.hub) at hz
    rw [F.gap_diag] at hz
    have ne : F.hub ≠ z • F.hub := by intro e; rw [← e, F.d_self] at hz; omega
    refine ⟨ne.symm, ?_⟩
    unfold dist at hz; split at hz
    · omega
    next he =>
      exact (F.base.strong (not_or.mp he).1 (not_or.mp he).2 ne
        (by change 12 * (3 * F.k) < _; omega)).symm
  have hk := F.kp
  obtain ⟨nx, ex⟩ := aux x (by omega)
  obtain ⟨ny, ey⟩ := aux y (by omega)
  simp [loc, nx, ny, ex, ey]

lemma split_ok {x y : G} (hx : F.OK x) (hy : F.OK y)
    (h : 100 * F.k < (F.loc x - F.loc y).natAbs) : F.OK (x⁻¹ * y) := by
  intro i hi
  rw [← F.gap_move x, mul_smul, smul_inv_smul]
  let j := x • i
  have hj : j ∈ F.wind.active := (F.active_move ..).mpr hi
  change F.gap j (x • F.pin) (y • F.pin) ≤ _
  by_cases ex : x • F.hub = F.hub
  · rw [show x • F.pin = F.pin from Prod.ext ex ex]; exact hy _ hj
  by_cases ey : y • F.hub = F.hub
  · rw [show y • F.pin = F.pin from Prod.ext ey ey, F.gap_symm]; exact hx _ hj
  have hd : 100 * F.k < F.dist F.hub (x • F.hub) (y • F.hub) := by
    unfold loc at h
    rw [ite_eq_right ex, ite_eq_right ey, sub_sub_sub_cancel_right] at h
    simpa [dist, Ne.symm ex, Ne.symm ey] using h
  have ne : F.hub ≠ j.1 := by
    intro he
    have he' : j.1.tag = true := hj.2
    rw [← he] at he'; contradiction
  have ht := F.d_tri ne (x • F.hub) (y • F.hub)
  have hjj : j = (j.1, j.1) := Prod.ext rfl (show j.1 = j.2 from hj.1).symm
  rw [F.d_symm F.hub (x • F.hub) j.1] at ht
  by_cases h1 : 36 * F.k < F.dist F.hub j.1 (x • F.hub)
  · have hh := hy j hj
    rw [hjj] at hh ⊢
    simp only [pin, Prod.smul_mk, gap_diag] at hh ⊢
    rwa [← F.d_strong h1]
  have h2 : 36 * F.k < F.dist F.hub j.1 (y • F.hub) := by omega
  have hh := hx j hj
  rw [hjj] at hh ⊢
  simp only [pin, Prod.smul_mk, gap_diag] at hh ⊢
  rwa [F.d_symm, ← F.d_strong h2]

noncomputable def value (b : G ⧸ F.wind.kernel) := F.loc (F.reps b).choose
lemma val_eq {x : G} (h : F.OK x) : F.value (F.q x) = F.loc x :=
  F.anchor_eq (F.reps _).choose_spec.2 h (F.reps _).choose_spec.1

lemma val_left (n : ℤ) (b : G ⧸ F.wind.kernel) :
    F.value (F.q (F.s false) ^ n * b) = n + F.value b := by
  obtain ⟨x, rfl, hx⟩ := F.reps b
  rw [← map_zpow, ← map_mul, F.val_eq (F.okay_left n hx), F.val_eq hx, F.loc_left]

lemma val_right (a : G ⧸ F.wind.kernel) (ha : a ∉ Subgroup.zpowers (F.q (F.s false))) (n : ℤ) :
    F.value (a * F.q (F.s false) ^ n) = F.value a := by
  obtain ⟨x, rfl, hx⟩ := F.reps a
  have ne : x • F.hub ≠ F.hub := by
    intro he; obtain ⟨m, hm⟩ := F.fixes.mp he
    exact ha ⟨m, (map_zpow F.q _ _).symm.trans (congrArg F.q hm)⟩
  rw [← map_zpow, ← map_mul, F.val_eq (F.okay_right n hx), F.val_eq hx, F.loc_right x ne]

lemma val_weak (a : G ⧸ F.wind.kernel) (ha : a ∉ Subgroup.zpowers (F.q (F.s false)))
    (b : G ⧸ F.wind.kernel) (h : 100 * F.k < (F.value a - F.value (a * b)).natAbs) :
    F.value a⁻¹ = F.value b := by
  obtain ⟨x, rfl, hx⟩ := F.reps a
  have ne : x • F.hub ≠ F.hub := by
    intro he; obtain ⟨m, hm⟩ := F.fixes.mp he
    exact ha ⟨m, (map_zpow F.q _ _).symm.trans (congrArg F.q hm)⟩
  obtain ⟨y, he, hy⟩ := F.reps (F.q x * b)
  rw [← he, F.val_eq hx, F.val_eq hy] at h
  have hos := F.split_ok hx hy h
  have eqb : F.q (x⁻¹ * y) = b := by rw [map_mul, map_inv, he, inv_mul_cancel_left]
  rw [← eqb, ← map_inv, F.val_eq (F.okay_inv hx), F.val_eq hos]
  by_cases ey : y • F.hub = F.hub
  · obtain ⟨m, hm⟩ := F.fixes.mp ey
    change F.s false ^ m = y at hm
    rw [← hm, F.loc_right _ (fun e => ne (inv_smul_eq_iff.mp e).symm)]
  have en : x • F.hub ≠ y • F.hub := by
    intro e; simp [loc, ey, e] at h
  have e1 : x⁻¹ • F.hub ≠ F.hub := fun e => ne (inv_smul_eq_iff.mp e).symm
  have e2 : (x⁻¹ * y) • F.hub ≠ F.hub := by
    rw [mul_smul]; exact fun e => en (inv_smul_eq_iff.mp e).symm
  unfold loc at h ⊢
  rw [ite_eq_right ne, ite_eq_right ey, sub_sub_sub_cancel_right] at h
  rw [ite_eq_right e1, ite_eq_right e2, mul_smul]
  have eq := F.base.strong (Ne.symm ne) (Ne.symm ey) en (by change 12 * (3 * F.k) < _; omega)
  have h1 := F.moved x⁻¹ ne
  have h2 := F.moved x⁻¹ en
  rw [inv_smul_smul, eq] at h1
  rw [inv_smul_smul] at h2
  rw [h1, h2]

lemma val_small {x y : G} (hs : ∀ a z, (F.p a (z * x) - F.p a (z * y)).natAbs ≤ F.k) :
    (F.value (F.q x) - F.value (F.q y)).natAbs ≤ 100 * F.k := by
  obtain ⟨u, eu, hu⟩ := F.reps (F.q x)
  obtain ⟨v, ev, hv⟩ := F.reps (F.q y)
  rw [← eu, ← ev, F.val_eq hu, F.val_eq hv]
  by_contra! hd
  have ho := F.split_ok hu hv hd
  have eq : u⁻¹ * v = x⁻¹ * y := by
    by_contra ne
    obtain ⟨i, hi, he⟩ := F.separate (x := u⁻¹ * v) (y := x⁻¹ * y)
      (by rw [map_mul, map_inv, eu, ev, map_mul, map_inv]) ne
    have short : F.gap i F.pin ((x⁻¹ * y) • F.pin) ≤ 15 * F.k := by
      have hh := F.d_bound (x • i.1) false false x y (hs _ _)
      rw [← F.gap_move x, mul_smul, smul_inv_smul]
      have hii : i = (i.1, i.1) := Prod.ext rfl (show i.1 = i.2 from hi.1).symm
      rw [hii]; simpa [pin, hub, Prod.smul_mk, gap_diag, move] using hh
    have := F.gap_tri (show i ≠ F.pin from fun e => F.po (e ▸ hi)) ((u⁻¹ * v) • F.pin)
      ((x⁻¹ * y) • F.pin)
    rw [F.gap_symm i _ F.pin] at this
    have := ho i hi; omega
  have hh := hs false (u * x⁻¹)
  rw [inv_mul_cancel_right, mul_assoc, ← eq, mul_inv_cancel_left] at hh
  have := F.loc_est u; have := F.loc_est v; omega

lemma val_bounded (b : G ⧸ F.wind.kernel) : ∃ n : ℕ, ∀ a,
    (F.value (a * b) - F.value a).natAbs ≤ n := by
  obtain ⟨g, rfl, hg⟩ := F.reps b
  clear hg
  induction F.walk g with
  | refl => exact ⟨0, by simp⟩
  | @tail x y _ h ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 100 * F.k, fun a => ?_⟩
    obtain ⟨w, rfl, _⟩ := F.reps a
    have hh := F.val_small (x := w * x) (y := w * y)
      (fun a z => by simpa [mul_assoc] using h a (z * w))
    rw [map_mul, map_mul] at hh
    have := hn (F.q w); omega

def Gentle (g : G) := ∀ a z, (F.p a (z * g) - F.p a z).natAbs ≤ F.k

lemma gentle_gap {g : G} (h : F.Gentle g) (i : F.Vertex) (hi : i ∈ F.wind.active) :
    F.gap i F.pin (g • F.pin) ≤ 15 * F.k := by
  obtain ⟨i, j⟩ := i
  change i = j ∧ i.tag = true at hi
  obtain ⟨rfl, _⟩ := hi
  have he := F.d_bound i false false g 1 (by rw [eval, eval, mul_one]; exact h _ _)
  rw [F.d_symm] at he
  change F.gap (i, i) (F.hub, F.hub) (g • F.hub, g • F.hub) ≤ _
  rwa [F.gap_diag, hub, F.move, mul_one]

lemma outside {g : G} (h : F.Gentle g) (hg : g ∉ Subgroup.zpowers (F.s false)) :
    F.q g ∉ Subgroup.zpowers (F.q (F.s false)) := by
  rintro ⟨n, hn⟩
  change F.q (F.s false) ^ n = F.q g at hn
  rw [← map_zpow] at hn
  obtain ⟨i, hi, hd⟩ := F.separate hn (fun e => hg ⟨n, e⟩)
  rw [F.fixed_pin] at hd
  have := F.gentle_gap h i hi; omega

noncomputable def survive (g : G) (h : F.Gentle g) (hg : g ∉ Subgroup.zpowers (F.s false)) :
    Lines.Axis (G ⧸ F.wind.kernel) where
  s := F.q (F.s false)
  b := F.q g
  outside := F.outside h hg
  p := F.value
  k := 100 * F.k
  zero := by simpa [loc, F.zero] using F.val_eq F.okay_one
  shift := F.val_left
  right x hx n := by rw [F.val_right x hx]; simp
  weak x hx y hxy := by rw [F.val_weak x hx y hxy]; simp
  bounded := F.val_bounded

end Sharp.Frame

namespace Lines.Axis.Track
variable {G : Type} [Group G] {L : Axis G} (S : Track L)

lemma tiny {x y : G} (h : ∀ z, (L.atPt z x - L.atPt z y).natAbs ≤ S.E) (z : G) :
    (S.pos (z * x) - S.pos (z * y)).natAbs ≤ 12 := by
  by_contra! he
  obtain ⟨i, _, hi⟩ := S.jump he
  have := hi (z * x) (by omega)
  have hh := h (z⁻¹ * S.c i)
  rw [← invPt L z _ x, ← invPt L z _ y, mul_inv_cancel_left] at hh
  have := S.Epos; omega

lemma frame (hp : S.period = 288000) (a b : G)
    (ha : ∀ z, (L.p (z * a) - L.p z).natAbs ≤ S.E)
    (hb : ∀ z, (L.p (z * b) - L.p z).natAbs ≤ S.E) :
    ∃ F : Sharp.Frame G, F.s true = S.r ∧ F.s false = L.s ∧ F.Gentle a ∧ F.Gentle b := by
  obtain ⟨A, hA⟩ := S.range_old
  obtain ⟨M, hM⟩ := S.mixed
  let B : ℕ := 1 + A + M + S.E.toNat
  let k := 12 * B
  have he : S.E ≤ k := by dsimp [k, B]; omega
  have hk : L.k ≤ k := by have := S.Ek; omega
  have ha' : A ≤ k := by dsimp [k, B]; omega
  have hm' : M ≤ k := by dsimp [k, B]; omega
  have hb' : 0 < B := by dsimp [B]; omega
  let s (t : Bool) := if t then S.r else L.s
  let p (t : Bool) (g : G) := if t then (B : ℤ) * S.pos g else L.p g
  have scale (x y : ℤ) : ((B : ℤ) * x - B * y).natAbs ≤ k ↔ (x - y).natAbs ≤ 12 := by
    rw [← mul_sub, Int.natAbs_mul, Int.natAbs_natCast, show k = B * 12 by exact Nat.mul_comm ..]
    exact Nat.mul_le_mul_left_iff hb'
  have shift (t : Bool) (n : ℤ) (x : G) :
      p t (s t ^ n * x) = n * (if t then (24000 : ℤ) * k else 1) + p t x := by
    cases t
    · simpa [s, p] using L.shift n x
    · simp only [s, p, ite_true, S.add, hp, k, Nat.cast_mul, Nat.cast_ofNat]
      rw [mul_add, ← mul_assoc, mul_comm (B : ℤ) n, mul_assoc, mul_comm (B : ℤ) 288000,
        ← mul_assoc (24000 : ℤ)]; rfl
  have rt (i j : Bool) (g : G) (ne : i ≠ j ∨ g ∉ Subgroup.zpowers (s i)) (n : ℤ) :
      (p i (g * s j ^ n) - p i g).natAbs ≤ k := by
    cases i <;> cases j <;> simp only [s, p, Bool.false_eq_true, ite_true, ite_false] at *
    · exact (L.right _ (ne.resolve_left (by simp)) _).trans hk
    · have := hA g (n * S.period); rw [S.power] at this; omega
    · apply (scale _ _).mpr
      exact S.lateral (x := g * L.s ^ n) (y := g)
        (rev_par (by rw [par, inv_mul_cancel_left]; exact ⟨n, rfl⟩))
    · apply (scale _ _).mpr
      have := S.across (g := g) (ne.resolve_left (by simp)) 0 (n * S.period)
      rw [S.power, S.init, mul_one] at this; omega
  have wk (i j : Bool) (g : G) (ne : i ≠ j ∨ g ∉ Subgroup.zpowers (s i)) (x : G)
      (hh : k < (p i g - p i (g * x)).natAbs) : (p j g⁻¹ - p j x).natAbs ≤ k := by
    cases i <;> cases j <;> simp only [s, p, Bool.false_eq_true, ite_true, ite_false] at *
    · exact (L.weak _ (ne.resolve_left (by simp)) _ (lt_of_le_of_lt hk hh)).trans hk
    · apply (scale _ _).mpr
      by_contra! hd
      have he := hM g⁻¹ (g * x) (by rwa [inv_mul_cancel_left])
      rw [inv_inv] at he; omega
    · exact (hM _ _ (by by_contra! h; exact hh.not_ge ((scale _ _).mpr h))).trans hm'
    · exact (scale _ _).mpr (S.crossing (ne.resolve_left (by simp))
        (by by_contra! h; exact hh.not_ge ((scale _ _).mpr h)))
  have small (x y : G) (h : ∀ z, (L.atPt z x - L.atPt z y).natAbs ≤ S.E) (t : Bool) (z : G) :
      (p t (z * x) - p t (z * y)).natAbs ≤ k := by
    cases t
    · have hh := h z⁻¹; rw [atPt, atPt, inv_inv] at hh; change (L.p _ - L.p _).natAbs ≤ k; omega
    · exact (scale _ _).mpr (S.tiny h z)
  have walk (x : G) :
      Relation.ReflTransGen (fun x y => ∀ t z, (p t (z * x) - p t (z * y)).natAbs ≤ k) 1 x := by
    induction S.walk x with
    | refl => exact .refl
    | tail _ h ih => exact .tail ih (small _ _ h)
  let F : Sharp.Frame G := ⟨s, p, k, by dsimp [k]; omega,
    fun t => by cases t <;> simp [p, L.zero, S.pos_one], shift, rt, wk, walk⟩
  have gentle (g : G) (h : ∀ z, (L.p (z * g) - L.p z).natAbs ≤ S.E) : F.Gentle g := by
    intro t z
    have hh := small g 1 (fun x => by rw [atPt, atPt, mul_one]; exact h _) t z
    rw [mul_one] at hh; exact hh
  exact ⟨F, rfl, rfl, gentle a ha, gentle b hb⟩

end Lines.Axis.Track

open HNNExtension HNNExtension.NormalWord
open TorsionFreeThreeClassesIndexTwoKourovka11Problem42Wanted (cyclicIso torsionImpliesOne_hnn)

section Limit

variable {F : Type} [Group F]

lemma isMulTorsionFree_iff {G : Type} [Group G] :
    IsMulTorsionFree G ↔ ∀ g : G, IsOfFinOrder g → g = 1 := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  exact forall_congr' fun g => ⟨fun h hg => by_contra fun ne => h ne hg, fun h ne hg => ne (h hg)⟩

/-- A quotient of `F` with the generating map remembered. -/
structure Mark (F : Type) [Group F] where
  G : Type
  [grp : Group G]
  q : F →* G
  onto : Function.Surjective q

attribute [instance] Mark.grp

lemma conclude {G : Type} [Group G] [Group.FG G] (a : G) (ha : a ^ 2 ≠ 1)
    (h : ∀ x : G, x ≠ 1 → IsConj x a) : existsFGTwoConjugacyClasses := by
  have ha' : a ≠ 1 := fun e => ha (by simp [e])
  refine ⟨G, inferInstance, inferInstance, ?_, ⟨fun e => ha (e.injective ?_)⟩⟩
  · let f : Bool → ConjClasses G := fun b => ConjClasses.mk (if b then a else 1)
    have hf : Function.Bijective f := by
      constructor
      · intro x y e
        have he := ConjClasses.mk_eq_mk_iff_isConj.mp e
        cases x <;> cases y <;> first | rfl | exact (ha' (isConj_one_left.mp he)).elim |
          exact (ha' (isConj_one_right.mp he)).elim
      · intro c
        obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
        by_cases hx : x = 1
        · exact ⟨false, by subst x; rfl⟩
        · exact ⟨true, ConjClasses.mk_eq_mk_iff_isConj.mpr (h x hx).symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hf), Nat.card_eq_fintype_card]
    rfl
  · rw [map_pow, map_one]
    have allsq : ∀ z : ZMod 2, z + z = 0 := by decide
    rw [pow_two]
    exact congrArg Multiplicative.ofAdd (allsq (e a).toAdd)

/-- Let `F` be a finitely generated countable group. Suppose that `P` holds for one marked quotient
of `F` and that all marked quotients with `P` are torsion-free and have `a ≠ 1`. If, for each `x`,
every marked quotient with `P` has a further quotient with `P` in which `x` is `1` or conjugate to
`a`, then the quotient of `F` by the union of a chain of such kernels is finitely generated and
torsion-free, and in it `a ≠ 1` and every element other than `1` is conjugate to `a`. -/
lemma by_quotients [Group.FG F] [Countable F] (a : F) (P : Mark F → Prop)
    (s : Mark F) (hs : P s) (keep : ∀ S, P S → S.q a ≠ 1) (tf : ∀ S, P S → IsMulTorsionFree S.G)
    (step : ∀ S, P S → ∀ x : F, ∃ T, P T ∧ S.q.ker ≤ T.q.ker ∧
      (T.q x = 1 ∨ IsConj (T.q x) (T.q a))) :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsMulTorsionFree G ∧
      ∃ a : G, a ≠ 1 ∧ ∀ x : G, x ≠ 1 → IsConj x a := by
  classical
  obtain ⟨w, hw⟩ := exists_surjective_nat F
  let next (i : ℕ) (S : Subtype P) : Subtype P :=
    ⟨(step S.val S.property (w i)).choose, (step S.val S.property (w i)).choose_spec.1⟩
  let seq : ℕ → Subtype P := Nat.rec ⟨s, hs⟩ next
  let f (i : ℕ) := (seq i).val.q
  have spec (i : ℕ) : (f i).ker ≤ (f (i + 1)).ker ∧
      (f (i + 1) (w i) = 1 ∨ IsConj (f (i + 1) (w i)) (f (i + 1) a)) :=
    (step (seq i).val (seq i).property (w i)).choose_spec.2
  have mono : Monotone (fun i => (f i).ker) := monotone_nat_of_le_succ fun i => (spec i).1
  let N : Subgroup F := ⨆ i, (f i).ker
  let q := QuotientGroup.mk' N
  have desc (i : ℕ) (x y : F) (e : f i x = f i y) : q x = q y := by
    rw [← div_eq_one, ← map_div]
    exact (QuotientGroup.eq_one_iff _).mpr ((le_iSup (fun j => (f j).ker) i : (f i).ker ≤ N)
      (show x / y ∈ (f i).ker by simp [MonoidHom.mem_ker, e]))
  have stage (x : F) (h : q x = 1) : ∃ i, f i x = 1 := by
    have hm : x ∈ N := (QuotientGroup.eq_one_iff _).mp h
    rwa [show N = _ from rfl, Subgroup.mem_iSup_of_directed mono.directed_le] at hm
  refine ⟨F ⧸ N, inferInstance, inferInstance, ?_, q a, ?_, ?_⟩
  · refine isMulTorsionFree_iff.mpr fun y hy => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨n, hn, he⟩ := hy.exists_pow_eq_one
    obtain ⟨i, hi⟩ := stage (x ^ n) (by rw [map_pow]; exact he)
    rw [map_pow] at hi
    have h1 := isMulTorsionFree_iff.mp (tf _ (seq i).property) _
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hi⟩)
    exact (desc i x 1 (h1.trans (map_one _).symm)).trans (map_one _)
  · intro h
    obtain ⟨i, hi⟩ := stage _ h
    exact keep _ (seq i).property hi
  · intro b hb
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N b
    obtain ⟨i, rfl⟩ := hw x
    rcases (spec i).2 with h | h
    · exact (hb ((desc (i + 1) _ 1 (h.trans (map_one (f (i + 1))).symm)).trans (map_one _))).elim
    obtain ⟨c, hc⟩ := isConj_iff.mp h
    obtain ⟨y, rfl⟩ := (seq (i + 1)).val.onto c
    apply isConj_iff.mpr
    refine ⟨q y, ?_⟩
    change q y * q (w i) * (q y)⁻¹ = q a
    rw [← map_inv, ← map_mul, ← map_mul]
    exact desc (i + 1) _ _ (by rw [map_mul, map_mul, map_inv]; exact hc)

end Limit

section Filling

variable {G : Type} [Group G]

noncomputable abbrev pairIso (x a : G) (hx : ¬ IsOfFinOrder x) (ha : ¬ IsOfFinOrder a) :=
  (cyclicIso x hx).symm.trans (cyclicIso a ha)

abbrev JoinPair (x a : G) (hx : ¬ IsOfFinOrder x) (ha : ¬ IsOfFinOrder a) :=
  HNNExtension G _ _ (pairIso x a hx ha)

lemma joins (x a : G) (hx : ¬ IsOfFinOrder x) (ha : ¬ IsOfFinOrder a) :
    IsConj (of x : JoinPair x a hx ha) (of a) := by
  refine isConj_iff.mpr ⟨t, ?_⟩
  have rel := (equiv_eq_conj (φ := pairIso x a hx ha) (cyclicIso x hx (.ofAdd 1))).symm
  simp only [pairIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at rel
  change t * of (x ^ (1 : ℤ)) * t⁻¹ = (of (a ^ (1 : ℤ)) : JoinPair x a hx ha) at rel
  simpa using rel

variable (P : (K : Type) → [Group K] → Prop)

/-- A certificate for a single quotient step: a quotient `Q` of the HNN extension by the group that
the rotations of `sys` at active centres generate, in which the base group still generates and `P`
holds. -/
structure Filling (x a : G) (hx : ¬ IsOfFinOrder x) (ha : ¬ IsOfFinOrder a) where
  X : Type
  [action : MulAction (JoinPair x a hx ha) X]
  sys : Wind.Data (JoinPair x a hx ha) X
  ghost : sys.Ghosts
  centre : X
  active : centre ∈ sys.active
  stab : ∀ i ∈ sys.active, ∀ g, i = g • i → g ∈ sys.kernel
  pin : X
  outside : pin ∉ sys.active
  protect : ∀ i ∈ sys.active, sys.d i pin ((of a : JoinPair x a hx ha) • pin) ≤ 90 * sys.k
  code : ∃ b : G, (t : JoinPair x a hx ha) * (of b)⁻¹ ∈ sys.kernel
  Q : Type
  [grp : Group Q]
  q : JoinPair x a hx ha →* Q
  onto : Function.Surjective q
  ker : q.ker = sys.kernel
  propagate : P Q

attribute [instance] Filling.grp

lemma Filling.base_onto {x a : G} {hx : ¬IsOfFinOrder x} {ha : ¬IsOfFinOrder a}
    (F : Filling P x a hx ha) : Function.Surjective (F.q.comp of) := by
  intro y
  obtain ⟨z, rfl⟩ := F.onto y
  change F.q z ∈ (F.q.comp of).range
  induction z using HNNExtension.induction_on with
  | of b => exact ⟨b, rfl⟩
  | t =>
    obtain ⟨b, hb⟩ := F.code
    rw [← F.ker, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hb
    exact ⟨b, hb.symm⟩
  | mul _ _ ih jh => rw [map_mul]; exact Subgroup.mul_mem _ ih jh
  | inv _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih

lemma Filling.tf {x a : G} {hx : ¬IsOfFinOrder x} {ha : ¬IsOfFinOrder a}
    (F : Filling P x a hx ha) (ht : IsMulTorsionFree G) : IsMulTorsionFree F.Q := by
  refine isMulTorsionFree_iff.mpr fun y hy => ?_
  obtain ⟨n, hn, he⟩ := hy.exists_pow_eq_one
  obtain ⟨z, rfl⟩ := F.onto y
  let := F.action
  apply F.sys.root_closed F.active F.ghost F.stab _ F.q F.ker z n hn.ne' he
  intro g k hk eq
  exact torsionImpliesOne_hnn (pairIso x a hx ha) (isMulTorsionFree_iff.mp ht) g
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, Nat.pos_of_ne_zero hk, eq⟩)

lemma Filling.keep {x a : G} {hx : ¬IsOfFinOrder x} {ha : ¬IsOfFinOrder a}
    (F : Filling P x a hx ha) : F.q (of a) ≠ 1 := by
  let := F.action
  intro h
  have hmem : of a ∈ F.sys.kernel := by rw [← F.ker, MonoidHom.mem_ker]; exact h
  have hne : (of a : JoinPair x a hx ha) ≠ 1 := by
    intro he
    exact ha (by
      rw [(of_injective (pairIso x a hx ha)) (he.trans (map_one of).symm)]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, one_pow _⟩)
  obtain ⟨i, hi, hd⟩ := (F.sys.greendlinger F.active).big hmem hne F.outside
  exact hd.not_ge (F.protect i hi)

/-- What the limit argument needs, proved in `all_fillings`: a nontrivial finitely generated initial
group and closure under encoding the stable letter for any pair of nonidentity elements. -/
def HasFillings : Prop :=
  ∃ P : (K : Type) → [Group K] → Prop,
    (∃ (G : Type) (_ : Group G) (_ : Group.FG G) (_ : Countable G),
      P G ∧ IsMulTorsionFree G ∧ ∃ a : G, a ≠ 1) ∧
    ∀ (G : Type) [Group G] [Group.FG G], P G → IsMulTorsionFree G → ∀ x a : G,
      ∀ hx : ¬ IsOfFinOrder x, ∀ ha : ¬ IsOfFinOrder a, Nonempty (Filling P x a hx ha)

lemma torsionFree_of_fillings (h : HasFillings) :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsMulTorsionFree G ∧
      ∃ a : G, a ≠ 1 ∧ ∀ x : G, x ≠ 1 → IsConj x a := by
  obtain ⟨P, ⟨G, inst, fg, cnt, hp, ht, a, ha⟩, step⟩ := h
  let C (S : Mark G) := P S.G ∧ IsMulTorsionFree S.G ∧ S.q a ≠ 1
  let I : Mark G := ⟨G, MonoidHom.id _, Function.surjective_id⟩
  apply by_quotients a C I ⟨hp, ht, ha⟩ (fun S hS => hS.2.2) (fun S hS => hS.2.1)
  · intro S hS x
    by_cases he : S.q x = 1
    · exact ⟨S, hS, le_rfl, .inl he⟩
    have : Group.FG S.G := Group.fg_of_surjective S.onto
    have hx : ¬ IsOfFinOrder (S.q x) := fun e => he (isMulTorsionFree_iff.mp hS.2.1 _ e)
    have ha' : ¬ IsOfFinOrder (S.q a) := fun e => hS.2.2 (isMulTorsionFree_iff.mp hS.2.1 _ e)
    obtain ⟨F⟩ := step _ hS.1 hS.2.1 _ _ hx ha'
    let T : Mark G := ⟨F.Q, (F.q.comp of).comp S.q, (F.base_onto P).comp S.onto⟩
    refine ⟨T, ⟨F.propagate, F.tf P hS.2.1, F.keep P⟩, ?_, .inr ?_⟩
    · intro g hg
      change S.q g = 1 at hg
      change F.q (of (S.q g)) = 1
      rw [hg, map_one, map_one]
    · exact F.q.map_isConj (joins _ _ hx ha')

lemma of_fillings (h : HasFillings) : existsFGTwoConjugacyClasses := by
  obtain ⟨G, _, _, tf, a, ha, hconj⟩ := torsionFree_of_fillings h
  exact conclude a (fun he => ha (isMulTorsionFree_iff.mp tf _
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, he⟩))) hconj

end Filling

section Build
open Lines

lemma fg_join {G : Type} [Group G] [Group.FG G] {A B : Subgroup G} (φ : A ≃* B) :
    Group.FG (HNNExtension G A B φ) := by
  obtain ⟨s, hs, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let f : G →* HNNExtension G A B φ := of
  let T : Set (HNNExtension G A B φ) := insert t (f '' s)
  refine Group.fg_iff.mpr ⟨T, top_unique (fun x _ => ?_), (hfin.image f).insert _⟩
  induction x using HNNExtension.induction_on with
  | of g =>
    have hle : Subgroup.closure s ≤ (Subgroup.closure T).comap f := by
      apply (Subgroup.closure_le _).mpr
      exact fun x hx => Subgroup.subset_closure (show f x ∈ T from .inr ⟨x, hx, rfl⟩)
    exact hle (show g ∈ Subgroup.closure s by rw [hs]; exact Subgroup.mem_top _)
  | t => exact Subgroup.subset_closure (Set.mem_insert ..)
  | mul _ _ ha hb => exact Subgroup.mul_mem _ (ha (Subgroup.mem_top _)) (hb (Subgroup.mem_top _))
  | inv _ ha => exact Subgroup.inv_mem _ (ha (Subgroup.mem_top _))

lemma stable_out {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B) :
    (t : HNNExtension G A B φ) ∉ of.range := by
  let w : ReducedWord G A B := ⟨1, [(1, 1)], .singleton _⟩
  intro h
  have he : w.prod φ = t := by simp [w, ReducedWord.prod]
  have := ReducedWord.toList_eq_nil_of_mem_of_range φ w (by rwa [he])
  exact List.cons_ne_nil _ _ this

def Rich (G : Type) [Group G] : Prop := Nonempty (Axis G)

lemma fill_step {G : Type} [Group G] [Group.FG G] (hG : Rich G)
    (x a : G) (hx : ¬ IsOfFinOrder x) (ha : ¬ IsOfFinOrder a) :
    Nonempty (Filling Rich x a hx ha) := by
  obtain ⟨M⟩ := hG
  have aux (z : G) (h : ¬ IsOfFinOrder z) : z ≠ 1 := by
    rintro rfl; exact h (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, one_pow _⟩)
  obtain ⟨B, C, hC⟩ := M.choose_pair (aux _ hx) (aux _ ha)
  let φ := pairIso x a hx ha
  let d : TransversalPair G (Subgroup.zpowers x) (Subgroup.zpowers a) :=
    Classical.choice inferInstance
  let L := Lines.extend φ d B C hC
  let f : G →* JoinPair x a hx ha := of
  have : Group.FG (JoinPair x a hx ha) := fg_join φ
  have hsb : L.s ∈ f.range := ⟨B.s, rfl⟩
  have hbb : L.b ∈ f.range := ⟨B.b, rfl⟩
  have nt : (t : JoinPair x a hx ha) ∉ Subgroup.zpowers L.s := fun e =>
    stable_out φ (by obtain ⟨n, hn⟩ := e; rw [← hn]; exact f.range.zpow_mem hsb n)
  obtain ⟨u, hu⟩ := L.bounded (f a)
  obtain ⟨v, hv⟩ := L.bounded L.b
  obtain ⟨S, hp, he, b, hb⟩ := L.make_track f.range hsb hbb t nt 288000 (by decide) (u + v)
  obtain ⟨F, hR, hs, hgent, hbg⟩ := S.frame hp (f a) L.b (fun z => by have := hu z; omega)
    (fun z => by have := hv z; omega)
  have old : L.b ∉ Subgroup.zpowers (F.s false) := by rw [hs]; exact L.outside
  have code : (t : JoinPair x a hx ha) * (of b)⁻¹ ∈ F.wind.kernel := by
    change t * (f b)⁻¹ ∈ F.wind.kernel
    rw [hb, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, ← hR]
    exact F.wind.kernel.inv_mem F.killed
  refine ⟨{
    X := F.Vertex
    sys := F.wind
    ghost := fun i hi => F.ghosts hi
    centre := F.centre
    active := F.ca
    stab := fun i hi g h => F.stabilizes hi h
    pin := F.pin
    outside := F.po
    protect := fun i hi => (F.gentle_gap hgent i hi).trans ?_
    code := ⟨b, code⟩
    Q := (JoinPair x a hx ha) ⧸ F.wind.kernel
    q := F.q
    onto := QuotientGroup.mk'_surjective F.wind.kernel
    ker := QuotientGroup.ker_mk' F.wind.kernel
    propagate := ⟨F.survive L.b hbg old⟩ }⟩
  change 15 * F.k ≤ 90 * (240 * F.k); omega

private abbrev Z := Multiplicative ℤ
private abbrev gen : Z := Multiplicative.ofAdd 1
private abbrev iso := MulEquiv.refl (⊥ : Subgroup Z)
private abbrev Start := HNNExtension Z ⊥ ⊥ iso

private lemma power_gen (a : Z) : gen ^ a.toAdd = a := by
  apply Multiplicative.toAdd.injective
  simp [gen]

private lemma startRich : Rich Start := by
  let d : TransversalPair Z ⊥ ⊥ := Classical.choice inferInstance
  let p : Z → ℤ := Multiplicative.toAdd
  have hc : Controls p 0 ⊥ ⊥ := by
    intro u x y hxy
    have he : toSubgroup (⊥ : Subgroup Z) ⊥ u = ⊥ := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
    rw [he, Subgroup.mem_bot, inv_mul_eq_one] at hxy
    simp [hxy]
  have bound (g : Z) : ∃ l : ℕ, ∀ x : Z, (p (x * g) - p x).natAbs ≤ l := by
    refine ⟨(p g).natAbs, fun x => ?_⟩
    simp [p]
  have ne (x : Start) (h : x ∉ Subgroup.zpowers (of gen)) : x ∉ of.range := by
    rintro ⟨a, rfl⟩
    exact h ⟨a.toAdd, by change (of gen : Start) ^ a.toAdd = of a; rw [← map_zpow, power_gen]⟩
  refine ⟨{
    s := of gen
    b := t
    outside := fun h => stable_out iso (by
      obtain ⟨n, hn⟩ := h; rw [← hn]; exact of.range.zpow_mem ⟨gen, rfl⟩ n)
    p := fun x => p (hd iso d x)
    k := 0
    zero := by rw [hd_one]; rfl
    shift := ?_
    right := ?_
    weak := ?_
    bounded := hnn_bounded iso d p 0 bound hc }⟩
  · intro n x; rw [← map_zpow, hd_mul]; simp [p, gen]
  · intro x hx n
    rw [← map_zpow]
    have := hnn_right iso d p 0 hc x (ne x hx) (gen ^ n)
    omega
  · intro x hx y h
    exact (hnn_triangle iso d p 0 hc x (ne x hx) y).resolve_left (not_le.mpr h)

lemma all_fillings : HasFillings := by
  have fgZ : Group.FG Z := by
    apply Group.fg_iff.mpr
    refine ⟨{gen}, top_unique (fun x _ => ?_), Set.finite_singleton _⟩
    exact (power_gen x) ▸ (Subgroup.closure {gen}).zpow_mem
      (Subgroup.subset_closure (Set.mem_singleton _)) x.toAdd
  have fg : Group.FG Start := fg_join iso
  have count : Countable Start := by
    obtain ⟨α, hα, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp fg
    exact Function.Surjective.countable hf
  have tf : IsMulTorsionFree Start :=
    isMulTorsionFree_iff.mpr (torsionImpliesOne_hnn iso (fun _ hf => hf.eq_one'))
  refine ⟨Rich, ⟨Start, inferInstance, fg, count, startRich, tf, t, ?_⟩, ?_⟩
  · intro h; exact stable_out iso (by rw [h]; exact of.range.one_mem)
  · intro G _ _ h _ x a hx ha
    exact fill_step h x a hx ha

end Build

/-- **A finitely generated torsion-free group with two conjugacy classes.** There is a finitely
generated torsion-free group with an element `a ≠ 1` to which every element other than `1` is
conjugate. This strengthens `existsFGTwoConjugacyClasses_holds`, whose docstring credits the problem
and its answer. -/
public theorem exists_fg_torsionFree_isConj :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsMulTorsionFree G ∧
      ∃ a : G, a ≠ 1 ∧ ∀ x : G, x ≠ 1 → IsConj x a :=
  torsionFree_of_fillings all_fillings

/--
Resolved true: Osin constructs infinite finitely generated groups with exactly `n` conjugacy classes
for every `n ≥ 2`, in particular a finitely generated group other than `ℤ/2ℤ` all of whose
non-trivial elements are conjugate. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved
Problems in Group Theory: The Kourovka Notebook, Problem 9.10 (V. S. Guba); resolution:
D. Osin, Small cancellations over relatively hyperbolic groups and embedding theorems, Ann. of Math.
172 (2010), 1-39, abstract: infinite finitely generated groups with exactly n conjugacy classes for
every n ≥ 2, in particular an affirmative answer to the question of a finitely generated group other
than ℤ/2ℤ all of whose non-trivial elements are conjugate,
https://doi.org/10.4007/annals.2010.172.1.
-/
public theorem existsFGTwoConjugacyClasses_holds : existsFGTwoConjugacyClasses := by
  exact of_fillings all_fillings

end MathlibExt.GroupTheory.TwoConjugacyClassesFinitelyGeneratedKourovka9Problem10Wanted
