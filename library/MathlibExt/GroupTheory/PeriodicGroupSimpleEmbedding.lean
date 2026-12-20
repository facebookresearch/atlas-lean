/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Geometry.Group.WordMetric
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Embedding periodic groups in simple periodic groups

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 11.106 (R.
Phillips). UnsolvedMath record UM-00700798 (`KOU-11.106`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

We construct a tower of periodic groups. At each step every nonidentity element of the old
group normally generates at least the whole old group in the new one. The direct limit is
therefore simple. The proof here does not require any periodic quotient theorem.
-/

namespace MathlibExt.GroupTheory.PeriodicGroupSimpleEmbeddingKourovka11Problem106Wanted

open Equiv Filter Set
open scoped Pointwise

noncomputable section

variable {G H : Type} [Group G] [Group H]

/-! ### A group of permutations in a bounded band

There is one column of registers `ℤ → G` per element `i` of `H`, with origin `c i`.
A permutation only modifies finitely many offsets from the origin, using a finite set of
left multipliers across all columns. Unless `G` is locally finite, each multiplier must
depend only on registers strictly below the register being modified.
-/

private abbrev Columns (H G : Type) := H → Perm (ℤ → G)

private def disp (p : Columns H G) (i : H) (z : ℤ → G) (j : ℤ) : G :=
  p i z j * (z j)⁻¹

private def InBand (c : H → ℤ) (t : Finset ℤ) (p : Columns H G) : Prop :=
  ∀ i z j, j - c i ∉ t → p i z j = z j

private def Triangular (p : Columns H G) : Prop :=
  ∀ i z w j, (∀ k < j, z k = w k) → disp p i z j = disp p i w j

private abbrev LocFin (G : Type) [Group G] :=
  ∀ s : Set G, s.Finite → Finite (Subgroup.closure s)

omit [Group H] [Group G] in
private theorem band_pow {c : H → ℤ} {t : Finset ℤ} {p : Columns H G} (hp : InBand c t p)
    (n : ℕ) : InBand c t (p ^ n) := by
  intro i z j hj
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Pi.mul_apply, Perm.mul_apply, hp i _ j hj, ih]

private def moves (G : Type) [Group G] (c : H → ℤ) : Submonoid (Columns H G) where
  carrier := {p | (∃ t, InBand c t p) ∧ (∃ s : Set G, s.Finite ∧ ∀ i z j, disp p i z j ∈ s) ∧
    (¬ LocFin G → Triangular p)}
  one_mem' := by
    refine ⟨⟨∅, fun _ _ _ _ => rfl⟩, ⟨{1}, finite_singleton _, ?_⟩, ?_⟩ <;> simp [Triangular, disp]
  mul_mem' := by
    rintro p q ⟨⟨t, ht⟩, ⟨s, hs, hp⟩, tp⟩ ⟨⟨u, hu⟩, ⟨r, hr, hq⟩, tq⟩
    have mul (i : H) (z : ℤ → G) (j : ℤ) :
        disp (p * q) i z j = disp p i (q i z) j * disp q i z j := by
      simp [disp, mul_assoc]
    refine ⟨⟨t ∪ u, ?_⟩, ⟨s * r, hs.mul hr, ?_⟩, ?_⟩
    · intro i z j hj
      simp only [Finset.mem_union, not_or] at hj
      rw [Pi.mul_apply, Perm.mul_apply, ht _ _ _ hj.1, hu _ _ _ hj.2]
    · intro i z j
      rw [mul]
      exact mul_mem_mul (hp ..) (hq ..)
    · intro h i z w j he
      rw [mul, mul, tq h i z w j he, tp h i (q i z) (q i w) j]
      intro k hk
      have e := tq h i z w k (fun a ha => he a (ha.trans hk))
      unfold disp at e
      rw [he k hk] at e
      exact mul_right_cancel e

omit [Group H] in
private theorem common_power (hG : ∀ g : G, IsOfFinOrder g) {s : Set G} (hs : s.Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ g ∈ s, g ^ n = 1 := by
  obtain ⟨m, hm⟩ := (hs.image orderOf).bddAbove
  exact ⟨m.factorial, Nat.factorial_pos _, fun g hg => orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_factorial (hG g).orderOf_pos (hm (mem_image_of_mem _ hg)))⟩

omit [Group H] in
private theorem triangular_torsion (hG : ∀ g : G, IsOfFinOrder g) (h : ¬ LocFin G)
    {c : H → ℤ} {p : Columns H G} (hp : p ∈ moves G c) {t : Finset ℤ} (ht : InBand c t p) :
    IsOfFinOrder p := by
  induction t using Finset.induction_on_min generalizing p with
  | empty =>
    have e : p = 1 := by
      funext i
      exact Perm.ext fun z => funext fun j => ht i z j (by simp)
    rw [e]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, one_pow _⟩
  | insert a t ha ih =>
    obtain ⟨s, hs, hd⟩ := hp.2.1
    obtain ⟨n, hn, he⟩ := common_power hG hs
    apply IsOfFinOrder.of_pow (n := n) _ hn.ne'
    apply ih ((moves G c).pow_mem hp n)
    intro i z j hj
    by_cases e : j - c i = a
    · have low (m : ℕ) : ∀ k < j, (p ^ m) i z k = z k := by
        intro k hk
        apply band_pow ht
        rw [Finset.mem_insert]
        rintro (heq | hmem)
        · omega
        · have := ha _ hmem
          omega
      have pow (m : ℕ) : (p ^ m) i z j = disp p i z j ^ m * z j := by
        induction m with
        | zero => simp
        | succ m hm =>
          have eqn := hp.2.2 h i ((p ^ m) i z) z j (low m)
          rw [pow_succ', Pi.mul_apply, Perm.mul_apply, pow_succ', mul_assoc, ← hm, ← eqn]
          simp [disp]
      rw [pow n, he _ (hd ..), one_mul]
    · exact band_pow ht n i z j (by simp [e, hj])

omit [Group H] in
/-- In the locally finite case, all orbits have size bounded by the number of possible
tuples of displacements in the band, independently of the column and the initial state. -/
private theorem local_torsion (h : LocFin G) {c : H → ℤ} {p : Columns H G}
    (hp : p ∈ moves G c) {t : Finset ℤ} (ht : InBand c t p) : IsOfFinOrder p := by
  classical
  obtain ⟨s, hs, hd⟩ := hp.2.1
  let A := Subgroup.closure s
  let : Finite A := h s hs
  let : Fintype A := Fintype.ofFinite _
  let m := Fintype.card (↥t → A)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m.factorial, Nat.factorial_pos _, ?_⟩
  funext i
  apply Perm.ext
  intro z
  have mem (n : ℕ) (j : ℤ) : disp (p ^ n) i z j ∈ A := by
    induction n with
    | zero => simp [disp]
    | succ n ih =>
      have hmul := A.mul_mem (Subgroup.subset_closure (hd i ((p ^ n) i z) j)) ih
      rw [pow_succ']
      simpa [disp, mul_assoc] using hmul
  let code (n : Fin (m + 1)) (j : ↥t) : A := ⟨_, mem n (j + c i)⟩
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by simp [m])
  have rep : ∃ a b : Fin (m + 1), a < b ∧ code a = code b := by
    rcases hab.lt_or_gt with hlt | hlt
    · exact ⟨a, b, hlt, he⟩
    · exact ⟨b, a, hlt, he.symm⟩
  obtain ⟨a, b, hab, he⟩ := rep
  have eqn : (p ^ a.val) i z = (p ^ b.val) i z := by
    funext j
    by_cases hj : j - c i ∈ t
    · have heq := congrArg Subtype.val (congrFun he ⟨_, hj⟩)
      change disp (p ^ a.val) i z (j - c i + c i) = disp (p ^ b.val) i z (j - c i + c i) at heq
      rw [sub_add_cancel] at heq
      exact mul_right_cancel heq
    · rw [band_pow ht _ _ _ _ hj, band_pow ht _ _ _ _ hj]
  have fix : (p ^ (b.val - a.val)) i z = z := by
    apply ((p ^ a.val) i).injective
    rw [← Perm.mul_apply, ← Pi.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le, eqn]
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (show 0 < b.val - a.val by omega)
    (show b.val - a.val ≤ m by omega)
  rw [hk, pow_mul]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Pi.mul_apply, Perm.mul_apply, fix, ih]

omit [Group H] in
private theorem moves_torsion (hG : ∀ g : G, IsOfFinOrder g) {c : H → ℤ} {p : Columns H G}
    (hp : p ∈ moves G c) : IsOfFinOrder p := by
  obtain ⟨t, ht⟩ := hp.1
  by_cases h : LocFin G
  · exact local_torsion h hp ht
  · exact triangular_torsion hG h hp ht

private def base (hG : ∀ g : G, IsOfFinOrder g) (c : H → ℤ) : Subgroup (Columns H G) where
  toSubmonoid := moves G c
  inv_mem' := by
    intro p hp
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (moves_torsion hG hp)
    obtain _ | n := n
    · omega
    rw [pow_succ] at he
    rw [← eq_inv_of_mul_eq_one_left he]
    exact (moves G c).pow_mem hp _

/-! ### Columns and their heights

The registers `a`, `b`, `c` in each column play the roles of a control, an intermediate
register and the output. Finitely many translates of the output height suffice to reach
the control height in every column.
-/

private structure Layout (G H : Type) [Group G] [Group H] where
  a : H → ℤ
  b : H → ℤ
  c : H → ℤ
  ab : ∀ i, a i ≠ b i
  ac : ∀ i, a i ≠ c i
  bc : ∀ i, b i ≠ c i
  ordered : ¬ LocFin G → ∀ i, a i < b i ∧ b i < c i
  near : (range fun i => b i - c i).Finite
  bounded : ∀ h, (range fun i => c (h⁻¹ * i) - c i).Finite
  cover : ∃ s : Set H, s.Finite ∧ ∀ i, ∃ h ∈ s, c (h⁻¹ * i) = a i

private theorem descending {ι : Type} [Finite ι] (P : Group.Generators H ι) [Infinite H] :
    ∃ f : H → ℤ, (∀ h, (range fun i => f (h⁻¹ * i) - f i).Finite) ∧
      ∃ s : Set H, s.Finite ∧ ∀ i, ∃ h ∈ s, f (h⁻¹ * i) = f i - 1 := by
  let U := Ultrafilter.of (cofinite : Filter H)
  let l : H → ℤ := fun x => P.wordLength x
  have lip (x y : H) : l (x * y) - l y ∈ Icc (-l x) (l x) := by
    have e := P.wordLength_mul_le x y
    have d := P.wordLength_mul_le x⁻¹ (x * y)
    rw [inv_mul_cancel_left, P.wordLength_inv] at d
    rw [mem_Icc]
    unfold l
    omega
  have lim (i : H) : ∃ n : ℤ, ∀ᶠ j in (U : Filter H), l (i * j) - l j = n := by
    obtain ⟨n, _, hn⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U)
      (P := fun n j => l (i * j) - l j = n) (finite_Icc (-l i) (l i))).mp
      (Eventually.of_forall fun j => ⟨_, lip i j, rfl⟩)
    exact ⟨n, hn⟩
  choose f hf using lim
  refine ⟨f, ?_, ?_⟩
  · intro h
    apply (finite_Icc (-l h⁻¹) (l h⁻¹)).subset
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, h₁, h₂⟩ := ((hf (h⁻¹ * i)).and (hf i)).exists
    rw [mul_assoc] at h₁
    dsimp only
    rw [← h₁, ← h₂, sub_sub_sub_cancel_right]
    exact lip _ _
  let gen := fun u : ι × Bool => cond u.2 (P.val u.1) (P.val u.1)⁻¹
  have step (x : H) (hx : x ≠ 1) : ∃ h ∈ range gen, l (h⁻¹ * x) = l x - 1 := by
    obtain ⟨w, hw, rfl⟩ := P.exists_isGeodesic x
    cases w with
    | nil => simp at hx
    | cons u w =>
      refine ⟨gen u, mem_range_self _, ?_⟩
      have e := P.wordLength_wordProd_le w
      have d := P.wordLength_wordProd_le [u]
      have t := P.wordLength_mul_le (gen u) (P.wordProd w)
      rw [Group.Generators.wordProd_singleton] at d
      change P.wordLength (gen u) ≤ 1 at d
      have he := hw.eq
      rw [List.length_cons, Group.Generators.wordProd_cons] at he
      unfold l
      rw [Group.Generators.wordProd_cons]
      change (P.wordLength ((gen u)⁻¹ * (gen u * P.wordProd w)) : ℤ) =
        P.wordLength (gen u * P.wordProd w) - 1
      rw [inv_mul_cancel_left]
      unfold gen at *
      omega
  refine ⟨range gen, finite_range _, fun i => ?_⟩
  have ev : ∀ᶠ j in (U : Filter H), ∃ h ∈ range gen, l (h⁻¹ * (i * j)) = l (i * j) - 1 := by
    filter_upwards [(eventually_cofinite_ne i⁻¹).filter_mono (Ultrafilter.of_le cofinite)]
      with j hj using step _ (fun e => hj (eq_inv_of_mul_eq_one_right e))
  obtain ⟨h, hh, he⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_range gen)).mp ev
  obtain ⟨j, h₁, h₂, h₃⟩ := (he.and ((hf i).and (hf (h⁻¹ * i)))).exists
  rw [mul_assoc] at h₃
  exact ⟨h, hh, by omega⟩

private theorem exists_layout (hG : ∀ g : G, IsOfFinOrder g) :
    ∃ (H : Type) (_ : Group H), (∀ h : H, IsOfFinOrder h) ∧ Nonempty (Layout G H) := by
  classical
  by_cases h : LocFin G
  · let c : Perm Bool → ℤ := fun i => if i = 1 then 0 else 2
    refine ⟨Perm Bool, inferInstance, isOfFinOrder_of_finite, ⟨{
      a := fun i => 2 - c i, b := fun _ => 1, c := c
      ab := fun i => by unfold c; split <;> decide
      ac := fun i => by unfold c; split <;> decide
      bc := fun i => by unfold c; split <;> decide
      ordered := fun hn => (hn h).elim
      near := finite_range _, bounded := fun _ => finite_range _
      cover := ⟨univ, finite_univ, ?_⟩ }⟩⟩
    intro i
    by_cases hi : i = 1
    · subst i
      exact ⟨swap true false, mem_univ _, by decide⟩
    · exact ⟨i, mem_univ _, by simp [c, hi]⟩
  · unfold LocFin at h
    push Not at h
    obtain ⟨s, hs, hI⟩ := h
    let K := Subgroup.closure s
    let : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr ((Subgroup.fg_iff K).mpr ⟨s, rfl, hs⟩)
    obtain ⟨r, hr, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG K)
    let : Finite r := hfin.to_subtype
    let : Infinite K := hI
    obtain ⟨f, hf, t, ht, hstep⟩ := descending (Group.Generators.ofSet hr)
    refine ⟨K, inferInstance, ?_, ⟨{
      a := fun i => 2 * f i - 2, b := fun i => 2 * f i - 1, c := fun i => 2 * f i
      ab := fun i => by omega, ac := fun i => by omega, bc := fun i => by omega
      ordered := fun _ i => by omega
      near := ?_, bounded := ?_, cover := ⟨t, ht, ?_⟩ }⟩⟩
    · intro x
      obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (hG x)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext (by simpa using he)⟩
    · apply (finite_singleton (-1 : ℤ)).subset
      rintro _ ⟨i, rfl⟩
      change 2 * f i - 1 - 2 * f i = -1
      omega
    · intro u
      apply ((hf u).image (2 * ·)).subset
      rintro _ ⟨i, rfl⟩
      exact ⟨_, mem_range_self i, mul_sub ..⟩
    · intro i
      obtain ⟨u, hu, e⟩ := hstep i
      exact ⟨u, hu, by omega⟩

namespace Layout

variable (L : Layout G H) (hG : ∀ g : G, IsOfFinOrder g)

private def shift (h : H) (p : base hG L.c) : base hG L.c := by
  refine ⟨fun i => p.val (h⁻¹ * i), ?_⟩
  obtain ⟨⟨t, ht⟩, ⟨s, hs, hd⟩, hp⟩ := p.property
  refine ⟨⟨((t.finite_toSet).add (L.bounded h)).toFinset, ?_⟩,
    ⟨s, hs, fun i => hd (h⁻¹ * i)⟩, fun e i => hp e (h⁻¹ * i)⟩
  intro i z j hj
  apply ht
  intro hm
  apply hj
  rw [Set.Finite.mem_toFinset]
  exact ⟨_, hm, _, mem_range_self i, sub_add_sub_cancel ..⟩

private def action : H →* MulAut (base hG L.c) where
  toFun h := {
    toFun := L.shift hG h
    invFun := L.shift hG h⁻¹
    left_inv p := Subtype.ext (funext fun i => by
      change p.val (h⁻¹ * ((h⁻¹)⁻¹ * i)) = p.val i
      simp)
    right_inv p := Subtype.ext (funext fun i => by
      change p.val ((h⁻¹)⁻¹ * (h⁻¹ * i)) = p.val i
      simp)
    map_mul' _ _ := rfl }
  map_one' := MulEquiv.ext fun p => Subtype.ext (funext fun i => by
    change p.val ((1 : H)⁻¹ * i) = p.val i
    simp)
  map_mul' h k := MulEquiv.ext fun p => Subtype.ext (funext fun i => by
    change p.val ((h * k)⁻¹ * i) = p.val (k⁻¹ * (h⁻¹ * i))
    simp [mul_assoc])

private abbrev Extension := base hG L.c ⋊[L.action hG] H

open SemidirectProduct

private theorem torsion (hH : ∀ h : H, IsOfFinOrder h) (w : L.Extension hG) : IsOfFinOrder w := by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (hH (rightHom w))
  rw [← map_pow] at he
  obtain ⟨p, hp⟩ := (show w ^ n ∈ (inl : base hG L.c →* L.Extension hG).range by
    rw [range_inl_eq_ker_rightHom]; exact he)
  apply IsOfFinOrder.of_pow (n := n) _ hn.ne'
  obtain ⟨m, hm, em⟩ := isOfFinOrder_iff_pow_eq_one.mp (moves_torsion hG p.property)
  rw [← hp]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by
    rw [← map_pow, show p ^ m = 1 from Subtype.ext em, map_one]⟩

end Layout

end

end MathlibExt.GroupTheory.PeriodicGroupSimpleEmbeddingKourovka11Problem106Wanted
