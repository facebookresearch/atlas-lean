/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Geometry.Group.WordMetric
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Torsion
import Mathlib.Order.Filter.Ultrafilter.Basic
import MathlibExt.GroupTheory.LocallyFinite

/-!
# Embedding periodic groups in simple periodic groups

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 11.106 (R.
Phillips) (not read; unverified). UnsolvedMath record UM-00700798 (`KOU-11.106`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

We construct a tower of periodic groups. At each step every nonidentity element of the old
group normally generates at least the whole old group in the new one. The direct limit is
therefore simple. The proof here does not require any periodic quotient theorem.

The key is to put different copies of the same translation at different heights. If the group
is not locally finite, take an infinite finitely generated subgroup `H` of the input itself.
Index columns by `H` and put the translation in column `i` at twice the height `f i` from
`descending`. The shifts by `H` have bounded height difference, so they preserve the group of
bounded-band triangular permutations. Each column has a lower neighbour, allowing a conjugate
of any nontrivial translation to control that column's output. If the input is locally finite,
two columns suffice: arbitrary dependence within their finite bands still gives finite orbits
of uniformly bounded size for each permutation, so the two columns can control each other.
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

open MathlibExt.GroupTheory.GroupClassesShared (IsLocallyFinite)

omit [Group H] [Group G] in
private theorem band_pow {c : H → ℤ} {t : Finset ℤ} {p : Columns H G} (hp : InBand c t p)
    (n : ℕ) : InBand c t (p ^ n) := by
  intro i z j hj
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Pi.mul_apply, Perm.mul_apply, hp i _ j hj, ih]

private def moves (G : Type) [Group G] (c : H → ℤ) : Submonoid (Columns H G) where
  carrier := {p | (∃ t, InBand c t p) ∧ (∃ s : Set G, s.Finite ∧ ∀ i z j, disp p i z j ∈ s) ∧
    (¬ IsLocallyFinite G → Triangular p)}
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
private theorem triangular_power {ok : ℕ → Prop} (one : ok 1)
    (mul : ∀ n m, ok n → ok m → ok (n * m))
    (common : ∀ s : Set G, s.Finite → ∃ n : ℕ, ok n ∧ ∀ x ∈ s, x ^ n = 1)
    (h : ¬ IsLocallyFinite G) {c : H → ℤ} {p : Columns H G} (hp : p ∈ moves G c)
    {t : Finset ℤ} (ht : InBand c t p) : ∃ n, ok n ∧ p ^ n = 1 := by
  induction t using Finset.induction_on_min generalizing p with
  | empty =>
    have e : p = 1 := by
      funext i
      exact Perm.ext fun z => funext fun j => ht i z j (by simp)
    rw [e]
    exact ⟨1, one, one_pow _⟩
  | insert a t ha ih =>
    obtain ⟨s, hs, hd⟩ := hp.2.1
    obtain ⟨n, hn, he⟩ := common s hs
    suffices ∃ m, ok m ∧ (p ^ n) ^ m = 1 by
      obtain ⟨m, hm, hm'⟩ := this
      exact ⟨n * m, mul n m hn hm, by rw [pow_mul, hm']⟩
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
private theorem triangular_torsion (hG : ∀ g : G, IsOfFinOrder g) (h : ¬ IsLocallyFinite G)
    {c : H → ℤ} {p : Columns H G} (hp : p ∈ moves G c) {t : Finset ℤ} (ht : InBand c t p) :
    IsOfFinOrder p := by
  exact isOfFinOrder_iff_pow_eq_one.mpr (triangular_power (ok := fun n => 0 < n)
    Nat.one_pos (fun _ _ => Nat.mul_pos) (fun _ => common_power hG) h hp ht)

omit [Group H] in
/-- In the locally finite case, all orbits have size bounded by the number of possible
tuples of displacements in the band, independently of the column and the initial state. -/
private theorem local_torsion (h : IsLocallyFinite G) {c : H → ℤ} {p : Columns H G}
    (hp : p ∈ moves G c) {t : Finset ℤ} (ht : InBand c t p) : IsOfFinOrder p := by
  classical
  obtain ⟨s, hs, hd⟩ := hp.2.1
  let A := Subgroup.closure s
  let : Finite A := by simpa [A] using h hs.toFinset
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
  by_cases h : IsLocallyFinite G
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
  ordered : ¬ IsLocallyFinite G → ∀ i, a i < b i ∧ b i < c i
  near : (range fun i => b i - c i).Finite
  bounded : ∀ h, (range fun i => c (h⁻¹ * i) - c i).Finite
  cover : ∃ s : Set H, s.Finite ∧ ∀ i, ∃ h ∈ s, c (h⁻¹ * i) = a i

/-- Take an ultrafilter limit of `|i j| - |j|` as `j` escapes finite sets. At fixed `i` the
possible differences form a finite set, so the limit is attained on an ultrafilter-large set.
Dropping the first letter of a shortest word for `i j` gives a descending neighbour: one of
the finitely many choices of first letter works on an ultrafilter-large set as well. -/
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

private theorem infinite_layout [Infinite H] [Group.FG H] : Nonempty (Layout G H) := by
  classical
  obtain ⟨r, hr, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
  let : Finite r := hfin.to_subtype
  obtain ⟨f, hf, t, ht, hstep⟩ := descending (Group.Generators.ofSet hr)
  refine ⟨{
    a := fun i => 2 * f i - 2, b := fun i => 2 * f i - 1, c := fun i => 2 * f i
    ab := fun i => by omega, ac := fun i => by omega, bc := fun i => by omega
    ordered := fun _ i => by omega
    near := ?_, bounded := ?_, cover := ⟨t, ht, ?_⟩ }⟩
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

private theorem exists_layout (hG : ∀ g : G, IsOfFinOrder g) :
    ∃ (H : Type) (_ : Group H), (∀ h : H, IsOfFinOrder h) ∧ Nonempty (Layout G H) := by
  classical
  by_cases h : IsLocallyFinite G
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
  · unfold IsLocallyFinite at h
    push Not at h
    obtain ⟨s, hI⟩ := h
    let K := Subgroup.closure (s : Set G)
    let : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr
      ((Subgroup.fg_iff K).mpr ⟨s, rfl, s.finite_toSet⟩)
    let : Infinite K := hI
    refine ⟨K, inferInstance, ?_, infinite_layout⟩
    intro x
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (hG x)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext (by simpa using he)⟩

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
  have t : IsMulTorsion (base hG L.c) := fun p =>
    Submonoid.isOfFinOrder_coe.mp (moves_torsion hG p.property)
  exact IsMulTorsion.extension_closed (f := rightHom) range_inl_eq_ker_rightHom hH
    (IsMulTorsion.of_surjective inl.rangeRestrict_surjective t) w

/-! ### Controlled translations

Colour each orbit of left multiplication by `x` equivariantly with values in the finite
subgroup generated by `x`. In particular, if `x ≠ 1`, adjacent colours differ.
-/

omit [Group H] in
private theorem colouring (x : G) (hx : IsOfFinOrder x) :
    ∃ r : G → G, (range r).Finite ∧ ∀ z, r (x * z) = x * r z := by
  classical
  let R := QuotientGroup.rightRel (Subgroup.zpowers x)
  let rep := fun z : G => (Quotient.mk R z).out
  refine ⟨fun z => z * (rep z)⁻¹, ?_, ?_⟩
  · refine (Finset.finite_toSet ((Finset.range (orderOf x)).image (x ^ ·))).subset ?_
    rintro _ ⟨z, rfl⟩
    apply hx.mem_zpowers_iff_mem_range_orderOf.mp
    apply QuotientGroup.rightRel_apply.mp
    exact Quotient.exact (Quotient.out_eq (Quotient.mk R z))
  · intro z
    have e : Quotient.mk R (x * z) = Quotient.mk R z := by
      symm
      apply Quotient.sound
      apply (QuotientGroup.rightRel_apply (s := Subgroup.zpowers x) (x := z) (y := x * z)).mpr
      rw [mul_inv_cancel_right]
      exact Subgroup.mem_zpowers x
    simp only [rep, e, mul_assoc]

private theorem gate (k : H → ℤ) (near : (range fun i => k i - L.c i).Finite)
    (f : H → (ℤ → G) → G) (fin : ∃ s : Set G, s.Finite ∧ ∀ i z, f i z ∈ s)
    (ind : ∀ i z w, (∀ j, j ≠ k i → z j = w j) → f i z = f i w)
    (low : ¬ IsLocallyFinite G → ∀ i z w, (∀ j < k i, z j = w j) → f i z = f i w) :
    ∃ p : base hG L.c, ∀ i z j, p.val i z j = if j = k i then f i z * z j else z j := by
  let u (i : H) (z : ℤ → G) (j : ℤ) := if j = k i then f i z * z j else z j
  let v (i : H) (z : ℤ → G) (j : ℤ) := if j = k i then (f i z)⁻¹ * z j else z j
  let p : Columns H G := fun i => {
    toFun := u i
    invFun := v i
    left_inv := fun z => by
      have eq := ind i (u i z) z (fun j hj => ite_eq_right hj)
      funext j
      simp only [v, eq, u]
      split <;> simp
    right_inv := fun z => by
      have eq := ind i (v i z) z (fun j hj => ite_eq_right hj)
      funext j
      simp only [u, eq, v]
      split <;> simp }
  refine ⟨⟨p, ?_⟩, fun _ _ _ => rfl⟩
  obtain ⟨s, hs, hf⟩ := fin
  have d (i : H) (z : ℤ → G) (j : ℤ) : disp p i z j = if j = k i then f i z else 1 := by
    change u i z j * (z j)⁻¹ = _
    unfold u
    split <;> simp
  refine ⟨⟨near.toFinset, ?_⟩, ⟨insert 1 s, hs.insert _, ?_⟩, ?_⟩
  · intro i z j hj
    exact ite_eq_right (fun he => hj (by
      subst j
      rw [Set.Finite.mem_toFinset]
      exact mem_range_self i))
  · intro i z j
    rw [d]
    split <;> simp [hf]
  · intro h i z w j e
    rw [d, d]
    split
    · subst j; rw [low h i z w e]
    · rfl

open Classical in
private theorem output_exists (s : Set (H × G)) (r : G → G) (hr : (range r).Finite) :
    ∃ p : base hG L.c, ∀ i z j, p.val i z j =
      if j = L.c i ∧ (i, z (L.a i)) ∈ s then r (z (L.b i)) * z j else z j := by
  obtain ⟨p, hp⟩ := L.gate hG L.c (by simp)
    (fun i z => if (i, z (L.a i)) ∈ s then r (z (L.b i)) else 1)
    ⟨insert 1 (range r), hr.insert _, fun i z => by split <;> simp⟩
    (fun i z w e => by rw [e _ (L.ac i), e _ (L.bc i)])
    (fun h i z w e => by
      obtain ⟨ha, hb⟩ := L.ordered h i
      rw [e _ (ha.trans hb), e _ hb])
  exact ⟨p, fun i z j => by rw [hp]; split_ifs <;> simp_all⟩

open Classical in
private theorem middle_exists (s : Set (H × G)) (y : G) :
    ∃ p : base hG L.c, ∀ i z j, p.val i z j =
      if j = L.b i ∧ (i, z (L.a i)) ∈ s then y * z j else z j := by
  obtain ⟨p, hp⟩ := L.gate hG L.b L.near
    (fun i z => if (i, z (L.a i)) ∈ s then y else 1)
    ⟨{1, y}, by simp, fun i z => by split <;> simp⟩
    (fun i z w e => by rw [e _ (L.ab i)])
    (fun h i z w e => by rw [e _ (L.ordered h i).1])
  exact ⟨p, fun i z j => by rw [hp]; split_ifs <;> simp_all⟩

private def output (y : G) (s : Set (H × G)) : base hG L.c :=
  (L.output_exists hG s (fun _ => y) (by simp)).choose

open Classical in
private theorem output_apply (y : G) (s : Set (H × G)) (i : H) (z : ℤ → G) (j : ℤ) :
    (L.output hG y s).val i z j = if j = L.c i ∧ (i, z (L.a i)) ∈ s then y * z j else z j :=
  (L.output_exists hG s (fun _ => y) (by simp)).choose_spec i z j

private def diagonal : G →* base hG L.c where
  toFun y := L.output hG y univ
  map_one' := by
    apply Subtype.ext
    funext i
    apply Perm.ext
    intro z
    funext j
    simp [output_apply]
  map_mul' x y := by
    apply Subtype.ext
    funext i
    apply Perm.ext
    intro z
    funext j
    simp only [Subgroup.coe_mul, Pi.mul_apply, Perm.mul_apply, output_apply, mem_univ, and_true]
    split <;> simp [mul_assoc]

private theorem diagonal_apply (x : G) (i : H) (z : ℤ → G) (j : ℤ) :
    (L.diagonal hG x).val i z j = if j = L.c i then x * z j else z j := by
  change (L.output hG x univ).val i z j = _
  simp [output_apply]

private theorem injective : Function.Injective (L.diagonal hG) := by
  intro x y he
  have eq := congrArg (fun p : base hG L.c => p.val 1 1 (L.c 1)) he
  simpa [diagonal_apply] using eq

/-! ### Normal generation

Work modulo a normal subgroup killing the diagonal translation by `x`. On a set `s` of
column/control pairs moved off itself by a translate `X` of that translation, use `U` to
multiply the intermediate register by `y`, and `V` to multiply the output by its colour.
Then `X U X⁻¹` commutes with `V`, so `U` commutes with `V` in the quotient. But `V U`
differs from `U V` by exactly the desired output translation on `s`.
-/

variable {Q : Type} [Group Q]

private theorem kill_piece (π : base hG L.c →* Q) (x y : G) (h : H)
    (hk : π (L.action hG h (L.diagonal hG x)) = 1) (s : Set (H × G))
    (reach : ∀ i z, (i, z) ∈ s → L.c (h⁻¹ * i) = L.a i)
    (sep : ∀ i z, (i, z) ∈ s → (i, x * z) ∉ s) : π (L.output hG y s) = 1 := by
  classical
  let X := L.action hG h (L.diagonal hG x)
  have hX (i : H) (z : ℤ → G) (j : ℤ) :
      X.val i z j = if j = L.c (h⁻¹ * i) then x * z j else z j := L.diagonal_apply hG x _ _ _
  let s' : Set (H × G) := {p | (p.1, x⁻¹ * p.2) ∈ s}
  obtain ⟨U, hu⟩ := L.middle_exists hG s y
  obtain ⟨W, hw⟩ := L.middle_exists hG s' y
  obtain ⟨r, hr, er⟩ := colouring y (hG y)
  obtain ⟨V, hv⟩ := L.output_exists hG s r hr
  have conj : X * U = W * X := by
    apply Subtype.ext
    funext i
    apply Perm.ext
    intro z
    funext j
    simp only [Subgroup.coe_mul, Pi.mul_apply, Perm.mul_apply, hX, hu, hw, s', mem_ofPred_eq]
    by_cases ha : L.c (h⁻¹ * i) = L.a i
    · by_cases hj : j = L.a i
      · simp [ha, hj, L.ab i]
      · simp [ha, hj]
    · have off (v : G) : (i, v) ∉ s := fun hm => ha (reach i v hm)
      simp [off]
  have commute : W * V = V * W := by
    apply Subtype.ext
    funext i
    apply Perm.ext
    intro z
    funext j
    simp only [Subgroup.coe_mul, Pi.mul_apply, Perm.mul_apply, hv, hw, L.ac i, L.ab i,
      false_and, ite_false]
    by_cases hs : (i, z (L.a i)) ∈ s
    · have he : (i, z (L.a i)) ∉ s' := fun hm =>
        sep i (x⁻¹ * z (L.a i)) hm (by simpa using hs)
      simp [he]
    · simp [hs]
  have diff : V * U = L.output hG y s * (U * V) := by
    apply Subtype.ext
    funext i
    apply Perm.ext
    intro z
    funext j
    simp only [Subgroup.coe_mul, Pi.mul_apply, Perm.mul_apply, output_apply, hu, hv,
      L.ac i, L.ab i, false_and, ite_false]
    by_cases hj : j = L.c i
    · by_cases hs : (i, z (L.a i)) ∈ s <;> simp [hj, hs, (L.bc i).symm, er, mul_assoc]
    · simp [hj]
  have eq : π U = π W := by
    simpa only [map_mul, show π X = 1 from hk, one_mul, mul_one] using congrArg π conj
  have comm : π (U * V) = π (V * U) := by rw [map_mul, map_mul, eq, ← map_mul, commute, map_mul]
  apply mul_right_cancel (b := π (U * V))
  rw [← map_mul, ← diff, one_mul, comm]

private theorem kill_partition {ι : Type} (π : base hG L.c →* Q) (y : G)
    (f : H × G → ι) (hf : (range f).Finite)
    (kill : ∀ k, π (L.output hG y {p | f p = k}) = 1) : π (L.diagonal hG y) = 1 := by
  classical
  have aux (s : Set ι) (hs : s.Finite) : π (L.output hG y (f ⁻¹' s)) = 1 := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      have e : L.output hG y (f ⁻¹' ∅) = 1 := by
        apply Subtype.ext
        funext i
        apply Perm.ext
        intro z
        funext j
        simp [output_apply]
      rw [e, map_one]
    | @insert k s hk _ ih =>
      have e : L.output hG y (f ⁻¹' insert k s) =
          L.output hG y {p | f p = k} * L.output hG y (f ⁻¹' s) := by
        apply Subtype.ext
        funext i
        apply Perm.ext
        intro z
        funext j
        simp only [Subgroup.coe_mul, Pi.mul_apply, Perm.mul_apply, output_apply, L.ac i,
          false_and, ite_false, mem_preimage, mem_insert_iff, mem_ofPred_eq]
        by_cases he : f (i, z (L.a i)) = k <;> simp [he, hk]
      rw [e, map_mul, kill, ih, one_mul]
  change π (L.output hG y univ) = 1
  simpa only [preimage_range] using aux _ hf

private theorem kill (π : L.Extension hG →* Q) (x : G) (hx : x ≠ 1)
    (hk : π (inl (L.diagonal hG x)) = 1) (y : G) : π (inl (L.diagonal hG y)) = 1 := by
  obtain ⟨s, hs, hcov⟩ := L.cover
  choose u hu eu using hcov
  obtain ⟨r, hr, er⟩ := colouring x (hG x)
  let f := fun p : H × G => (u p.1, r p.2)
  apply L.kill_partition hG (π.comp inl) y f ((hs.prod hr).subset ?_)
  · rintro ⟨h, g⟩
    apply L.kill_piece hG _ x y h
    · simp [inl_aut, hk]
    · intro i z hz
      have e : u i = h := congrArg Prod.fst (show (u i, r z) = (h, g) from hz)
      rw [← e, eu]
    · intro i z hz hz'
      have eq : r (x * z) = r z := congrArg Prod.snd
        ((show f (i, x * z) = (h, g) from hz').trans (show f (i, z) = (h, g) from hz).symm)
      rw [er] at eq
      exact hx (mul_right_cancel (eq.trans (one_mul _).symm))
  · rintro _ ⟨p, rfl⟩
    exact ⟨hu p.1, mem_range_self _⟩

end Layout

/-! ### Iterating the construction -/

private structure Stage where
  carrier : Type
  [group : Group carrier]
  torsion : ∀ x : carrier, IsOfFinOrder x

attribute [local instance] Stage.group

private theorem enlarge (A : Stage) :
    ∃ B : Stage, ∃ f : A.carrier →* B.carrier, Function.Injective f ∧
      ∀ (Q : Type) [Group Q] (π : B.carrier →* Q) (x : A.carrier),
        x ≠ 1 → π (f x) = 1 → ∀ y, π (f y) = 1 := by
  obtain ⟨H, grp, hH, ⟨L⟩⟩ := exists_layout A.torsion
  exact ⟨⟨L.Extension A.torsion, L.torsion A.torsion hH⟩,
    SemidirectProduct.inl.comp (L.diagonal A.torsion),
    SemidirectProduct.inl_injective.comp (L.injective A.torsion),
    fun _ _ => L.kill A.torsion⟩

private theorem simple_limit_with (exp : ℕ → ℕ) (F : ℕ → Type) [∀ n, Group (F n)]
    [Nontrivial (F 0)] (torsion : ∀ n, ∀ x : F n, ∃ k, x ^ exp k = 1)
    (e : ∀ n, F n →* F (n + 1))
    (inj : ∀ n, Function.Injective (e n))
    (kill : ∀ n (Q : Type) [Group Q] (π : F (n + 1) →* Q) (x : F n),
      x ≠ 1 → π (e n x) = 1 → ∀ y, π (e n y) = 1) :
    ∃ (S : Type) (_ : Group S), IsSimpleGroup S ∧ (∀ s : S, ∃ k, s ^ exp k = 1) ∧
      ∃ f : F 0 →* S, Function.Injective f := by
  let f (i j : ℕ) (h : i ≤ j) : F i →* F j :=
    Nat.leRecOn (motive := fun k => F i →* F k) h
      (fun {k} g => (e k).comp g) (MonoidHom.id _)
  have self (i : ℕ) (x : F i) : f i i le_rfl x = x := by
    unfold f
    rw [Nat.leRecOn_self]
    rfl
  have succ (i j : ℕ) (h : i ≤ j) (x : F i) :
      f i (j + 1) (Nat.le.step h) x = e j (f i j h x) := by
    unfold f
    rw [Nat.leRecOn_succ h]
    rfl
  have system : DirectedSystem F (fun i j h => ⇑(f i j h)) := by
    refine ⟨self, ?_⟩
    intro k j i hij hjk x
    induction hjk with
    | refl => exact self _ _
    | @step k h ih => rw [succ _ _ h, succ _ _ (hij.trans h), ih]
  have hinj (i j : ℕ) (h : i ≤ j) : Function.Injective (f i j h) := by
    intro x y he
    induction h with
    | refl => simpa only [self] using he
    | @step k h ih =>
      rw [succ i k h, succ i k h] at he
      exact ih (inj k he)
  let S := DirectLimit F f
  let g (i : ℕ) : F i →* S := {
    toFun := fun x => ⟦⟨i, x⟩⟧
    map_one' := (DirectLimit.one_def i).symm
    map_mul' := fun x y => (DirectLimit.mul_def i x y).symm }
  have hg : Function.Injective (g 0) := DirectLimit.mk_injective f hinj 0
  have : Nontrivial S := hg.nontrivial
  refine ⟨S, inferInstance, ⟨?_⟩, ?_, g 0, hg⟩
  · intro N hN
    by_cases h : N = ⊥
    · exact Or.inl h
    right
    have step (i : ℕ) (x : F i) : g i x = g (i + 1) (e i x) := by
      have h := DirectLimit.eq_of_le (F := F) (f := f) ⟨i, x⟩ (i + 1) (Nat.le_succ i)
      change g i x = g (i + 1) (f i (i + 1) _ x) at h
      rw [succ i i le_rfl, self] at h
      exact h
    have all (x y : S) : x ≠ 1 → x ∈ N → y ∈ N := by
      induction x, y using DirectLimit.induction₂ f with
      | _ i x y =>
        change g i x ≠ 1 → g i x ∈ N → g i y ∈ N
        intro hx hxN
        have hne : x ≠ 1 := fun he => hx (he ▸ map_one (g i))
        rw [step] at hxN ⊢
        exact (QuotientGroup.eq_one_iff _).mp (kill i (S ⧸ N)
          ((QuotientGroup.mk' N).comp (g (i + 1))) x hne ((QuotientGroup.eq_one_iff _).mpr hxN) y)
    rw [N.eq_bot_iff_forall] at h
    push Not at h
    obtain ⟨x, hx, hne⟩ := h
    exact N.eq_top_iff'.mpr fun y => all x y hne hx
  · exact DirectLimit.induction f fun i x => by
      obtain ⟨k, hk⟩ := torsion i x
      exact ⟨k, show (g i x) ^ exp k = 1 by rw [← map_pow, hk, map_one]⟩

private theorem simple_limit (F : ℕ → Type) [∀ n, Group (F n)] [Nontrivial (F 0)]
    (torsion : ∀ n, ∀ x : F n, IsOfFinOrder x) (e : ∀ n, F n →* F (n + 1))
    (inj : ∀ n, Function.Injective (e n))
    (kill : ∀ n (Q : Type) [Group Q] (π : F (n + 1) →* Q) (x : F n),
      x ≠ 1 → π (e n x) = 1 → ∀ y, π (e n y) = 1) :
    ∃ (S : Type) (_ : Group S), IsSimpleGroup S ∧ (∀ s : S, IsOfFinOrder s) ∧
      ∃ f : F 0 →* S, Function.Injective f := by
  have ht (n : ℕ) (x : F n) : ∃ k : ℕ, x ^ (k + 1) = 1 := by
    obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (torsion n x)
    exact ⟨k - 1, by rwa [Nat.sub_add_cancel hk]⟩
  obtain ⟨S, grp, hS, hs, emb⟩ := simple_limit_with (· + 1) F ht e inj kill
  refine ⟨S, grp, hS, fun s => ?_, emb⟩
  obtain ⟨k, hk⟩ := hs s
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k + 1, Nat.succ_pos _, hk⟩

private theorem tower (A : Stage) [Nontrivial A.carrier] :
    ∃ (S : Type) (_ : Group S), IsSimpleGroup S ∧ (∀ s : S, IsOfFinOrder s) ∧
      ∃ f : A.carrier →* S, Function.Injective f := by
  choose next emb inj kill using enlarge
  let B : ℕ → Stage := Nat.rec (motive := fun _ => Stage) A fun _ b => next b
  exact @simple_limit (fun n => (B n).carrier) (fun n => (B n).group) ‹Nontrivial A.carrier›
    (fun n => (B n).torsion) (fun n => emb (B n)) (fun n => inj (B n)) (fun n => kill (B n))

private structure TwoStage (H : Type) [Group H] where
  carrier : Type
  [group : Group carrier]
  two : IsPGroup 2 carrier
  emb : H →* carrier
  inj : Function.Injective emb

attribute [local instance] TwoStage.group

open SemidirectProduct in
private theorem enlargeTwo [Infinite H] [Group.FG H] (hH : IsPGroup 2 H) (A : TwoStage H) :
    ∃ B : TwoStage H, ∃ f : A.carrier →* B.carrier, Function.Injective f ∧
      ∀ (Q : Type) [Group Q] (π : B.carrier →* Q) (x : A.carrier),
        x ≠ 1 → π (f x) = 1 → ∀ y, π (f y) = 1 := by
  -- Use the original group as the shift group at every stage. Its embedded copy forces
  -- the triangular condition on moves, even after finite generation is lost.
  obtain ⟨L⟩ := infinite_layout (G := A.carrier) (H := H)
  have h : ¬ IsLocallyFinite A.carrier := by
    intro localFin
    obtain ⟨_, s, _, hs⟩ := Group.fg_iff'.mp (inferInstance : Group.FG H)
    have fin := Group.IsLocallyFinite.of_injective localFin A.emb A.inj s
    rw [hs] at fin
    exact (inferInstance : Infinite H).not_finite (Finite.of_equiv _ Subgroup.topEquiv.toEquiv)
  let powers := Submonoid.powers (2 : ℕ)
  have common (s : Set A.carrier) (hs : s.Finite) : ∃ n ∈ powers, ∀ x ∈ s, x ^ n = 1 := by
    choose k hk using isPGroup_iff_pow_pow_eq_one.mp A.two
    obtain ⟨m, hm⟩ := (hs.image k).bddAbove
    refine ⟨2 ^ m, ⟨m, rfl⟩, fun x hx => ?_⟩
    have le : k x ≤ m := hm (mem_image_of_mem _ hx)
    rw [← Nat.add_sub_of_le le, pow_add, pow_mul, hk, one_pow]
  have ho := A.two.isOfFinOrder (by decide)
  have hb : IsPGroup 2 (base ho L.c) := by
    intro p
    obtain ⟨s, hs⟩ := p.property.1
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := triangular_power (ok := (· ∈ powers)) powers.one_mem
      (fun _ _ => powers.mul_mem) common h p.property hs
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  have he : IsPGroup 2 (L.Extension ho) := by
    have hk : IsPGroup 2 (rightHom : L.Extension ho →* H).ker := by
      rw [← range_inl_eq_ker_rightHom]
      exact hb.of_surjective inl.rangeRestrict inl.rangeRestrict_surjective
    have ht := (hH.to_subgroup ⊤).comap_of_ker_isPGroup _ hk
    rw [Subgroup.comap_top] at ht
    exact ht.of_equiv Subgroup.topEquiv
  let e : A.carrier →* L.Extension ho := inl.comp (L.diagonal ho)
  have hi : Function.Injective e := inl_injective.comp (L.injective ho)
  exact ⟨⟨_, he, e.comp A.emb, hi.comp A.inj⟩, e, hi, fun _ _ => L.kill ho⟩

/-- Every infinite finitely generated 2-group in `Type` admits an injective homomorphism
into a simple 2-group in `Type`. -/
public theorem embedsInSimpleTwoGroup [Infinite H] [Group.FG H] (hH : IsPGroup 2 H) :
    ∃ (S : Type) (_ : Group S), IsSimpleGroup S ∧ IsPGroup 2 S ∧
      ∃ j : H →* S, Function.Injective j := by
  let A : TwoStage H := ⟨H, hH, MonoidHom.id H, Function.injective_id⟩
  choose next emb inj kill using enlargeTwo hH
  let B : ℕ → TwoStage H := Nat.rec (motive := fun _ => TwoStage H) A fun _ b => next b
  exact @simple_limit_with (2 ^ ·) (fun n => (B n).carrier) (fun n => (B n).group)
    (inferInstance : Nontrivial H) (fun n => (B n).two) (fun n => emb (B n))
    (fun n => inj (B n)) (fun n => kill (B n))

end

@[expose] public section

/-- **Kourovka Problem 11.106 (periodic groups in simple periodic groups).** The statement, posed
by R. Phillips, that every periodic group embeds in a simple periodic group: for every group $G$ in
which every element has finite order, there are a simple group $S$ in which every element has finite
order and an injective homomorphism $G \to S$. -/
def periodicGroupEmbedsInSimplePeriodic : Prop :=
  ∀ (G : Type) [Group G], (∀ g : G, IsOfFinOrder g) →
    ∃ (S : Type) (_ : Group S), IsSimpleGroup S ∧ (∀ s : S, IsOfFinOrder s) ∧
      ∃ f : G →* S, Function.Injective f

/--
**Every periodic group embeds in a simple periodic group.** For every group $G$ in which every
element has finite order, there are a simple group $S$ in which every element has finite order and
an injective homomorphism $G \to S$. This answers Kourovka Problem 11.106 (R. Phillips) in the
affirmative; the result is due to A. Yu. Olshanskii (1992).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 11.106 (R.
Phillips) (not read; unverified); resolution: A. Yu. Olshanskii, Embedding periodic groups in simple
periodic groups, Ukr. Mat. Zh. 44 (1992), 845-847 (Russian); English translation: Ukrain. Math. J.
44 (1992), 761-763 (not read; unverified).
-/
public theorem periodicGroupEmbedsInSimplePeriodic_holds :
    periodicGroupEmbedsInSimplePeriodic := by
  intro G grp hG
  -- Include a nontrivial finite factor so that the limit is nontrivial even for the trivial group.
  have h (x : G × Perm Bool) : IsOfFinOrder x :=
    IsOfFinOrder.prod_iff.mpr ⟨hG x.1, isOfFinOrder_of_finite x.2⟩
  let A : Stage := ⟨G × Perm Bool, h⟩
  have : Nontrivial A.carrier := (inferInstance : Nontrivial (G × Perm Bool))
  obtain ⟨S, groupS, simple, torsion, f, hf⟩ := tower A
  exact ⟨S, groupS, simple, torsion, f.comp (MonoidHom.inl G (Perm Bool)),
    hf.comp (fun _ _ e => congrArg Prod.fst e)⟩

end

end MathlibExt.GroupTheory.PeriodicGroupSimpleEmbeddingKourovka11Problem106Wanted
