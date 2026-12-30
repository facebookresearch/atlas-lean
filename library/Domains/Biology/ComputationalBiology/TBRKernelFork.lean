/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelCut

/-!
# The local incidence count at a fork

There are six exterior cells numbered 0 to 5, from the two sides of the first tree
crossed with the three sides of the second. The next four indices are the leaves on
the fork. The first tree has the four leaves in order between rows. The second tree
has 6 and 7 on column 1, 8 on column 0 and 9 on column 2, in order towards the centre.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel.Fork

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

abbrev Tag := Fin 10
abbrev Region := Tag → Bool

def inside (i : Tag) : Bool := decide (6 ≤ i.val)

def row (k : Fin 5) (i : Tag) : Bool :=
  decide (i.val < 3) || (inside i && decide (i.val < 6 + k.val))

def col (j : Fin 7) (i : Tag) : Bool :=
  match j.val with
  | 0 => decide (i.val = 0 ∨ i.val = 3)
  | 1 => decide (i.val = 0 ∨ i.val = 3 ∨ i.val = 8)
  | 2 => decide (i.val = 1 ∨ i.val = 4)
  | 3 => decide (i.val = 1 ∨ i.val = 4 ∨ i.val = 6)
  | 4 => decide (i.val = 1 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 7)
  | 5 => decide (i.val = 2 ∨ i.val = 5)
  | _ => decide (i.val = 2 ∨ i.val = 5 ∨ i.val = 9)

def val (b : Bool) : ℕ := if b then 1 else 0

def count (h : Region) := val (h 0) + val (h 1) + val (h 2) + val (h 3) + val (h 4) + val (h 5)

def savings (h : Region) :=
  val (!h 6 && (h 7 || h 8 || h 9 || h 4 || h 5 || h 1)) +
  val (!h 7 && (h 8 || h 9 || h 4 || h 5 || h 1 || h 6)) +
  val (!h 8) + val (!h 9 && (h 4 || h 5 || h 2))

/- A small set of conflicting quartets, each with taxon 0 and three further positions,
and witnesses (the row and column cuts giving different topologies). -/
def conflicts : List (Tag × Tag × Tag × Fin 5 × Fin 7) :=
  [(1,6,7,0,3), (2,4,5,0,5), (1,8,9,0,1), (8,2,6,0,1), (9,4,7,2,4),
   (8,5,7,2,1), (1,4,6,0,2), (9,2,5,0,5), (1,4,7,0,2), (4,5,6,1,3),
   (1,5,6,0,3), (8,2,4,0,1), (9,2,6,0,6), (8,6,7,1,1), (1,4,5,0,2),
   (1,5,7,0,4), (1,8,7,0,1), (9,2,7,0,6), (5,6,7,1,4), (8,6,9,1,1),
   (1,4,9,0,2), (1,5,8,0,1), (1,6,8,0,1), (9,4,5,4,6), (4,6,7,1,3)]

def checked (h : Region) : Bool :=
  conflicts.all fun q => !(h q.1 && h q.2.1 && h q.2.2.1)

def anchor (h : Region) : Bool := h 0 && !h 3 &&
  (h 1 || h 2 || h 4 || h 5 || h 6 || h 7 || h 8 || h 9)

def table (b c d e f g h i : Bool) : Region := fun j =>
  match j.val with
  | 0 => true
  | 1 => b
  | 2 => c
  | 3 => false
  | 4 => d
  | 5 => e
  | 6 => f
  | 7 => g
  | 8 => h
  | _ => i

theorem table_test : ∀ b c d e f g h i : Bool,
    let q := table b c d e f g h i
    anchor q = true → checked q = true → count q ≤ savings q := by
  decide

theorem table_bound {h : Region} (ha : anchor h = true) (hg : checked h = true) :
    count h ≤ savings h := by
  have hey := ha
  simp only [anchor, Bool.and_eq_true, Bool.not_eq_true'] at hey
  have h₀ : h 0 = true := hey.1.1
  have h₃ : h 3 = false := hey.1.2
  have he : h = table (h 1) (h 2) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) := by
    funext j
    fin_cases j <;> first | rfl | exact h₀ | exact h₃
  rw [he] at ha hg ⊢
  exact table_test _ _ _ _ _ _ _ _ ha hg

def fourCorners (i j k : Tag) (r : Fin 5) (c : Fin 7) : Prop :=
  ∀ p q : Bool, ∃ z ∈ [0, i, j, k], row r z = p ∧ col c z = q

instance cornersDec (i j k : Tag) (r : Fin 5) (c : Fin 7) : Decidable (fourCorners i j k r c) :=
  inferInstanceAs (Decidable (∀ p q : Bool, ∃ z ∈ [0, i, j, k], row r z = p ∧ col c z = q))

theorem conflicts_correct : ∀ q ∈ conflicts,
    fourCorners q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  intro q hq
  fin_cases hq <;> decide

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {x : X} {f : X → Tag} {A B C : Finset X} {P : Finset (Finset X)} {i j : Tag}

/- A displayed split, allowing either side to be empty after deletion of `x`. -/
def Displays (T : UnrootedBinaryTree X) (x : X) (f : X → Tag) (r : Region) : Prop :=
  ∃ D : Finset X, ChainCond T D ∧ ∀ z, z ≠ x → (z ∈ D ↔ r (f z) = true)

def coreSet (x : X) (f : X → Tag) := Finset.univ.filter fun z => z ≠ x ∧ inside (f z)

theorem mem_coreSet {z : X} : z ∈ coreSet x f ↔ z ≠ x ∧ inside (f z) = true := by
  simp [coreSet]

def sees (f : X → Tag) (A : Finset X) : Region := fun i => decide (∃ z ∈ A, f z = i)

omit [Fintype X] [DecidableEq X] in
theorem sees_iff : sees f A i = true ↔ ∃ z ∈ A, f z = i := by simp [sees]

omit [Fintype X] [DecidableEq X] in
theorem sees_of_mem {z : X} (hz : z ∈ A) : sees f A (f z) = true :=
  sees_iff.mpr ⟨z, hz, rfl⟩

structure Frame (T T' : UnrootedBinaryTree X) (x : X) (f : X → Tag) : Prop where
  left : ∀ r, Displays T x f (row r)
  right : ∀ c, Displays T' x f (col c)
  core : ∀ i, inside i = true → ∃ z, z ≠ x ∧ f z = i
  unique : ∀ z w, z ≠ x → w ≠ x → inside (f z) = true → f z = f w → z = w
  agree : PairsAgree T T' (coreSet x f)

theorem Frame.checked_of_agree (h : Frame T T' x f) (hx : x ∉ B)
    (hb : PairsAgree T T' B) (h₀ : sees f B 0 = true) : checked (sees f B) = true := by
  rw [checked, List.all_eq_true]
  rintro ⟨i, j, k, l, r⟩ hq
  have h4 := conflicts_correct _ hq
  change fourCorners i j k l r at h4
  simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true]
  by_contra! hh
  have hall : ∀ t ∈ [0, i, j, k], sees f B t = true := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp_all
  obtain ⟨L, hl, hrl⟩ := h.left l
  obtain ⟨R, hr, hrr⟩ := h.right r
  have hit : ∀ p q : Bool, ∃ z ∈ B, (z ∈ L ↔ p = true) ∧ (z ∈ R ↔ q = true) := by
    intro p q
    obtain ⟨t, ht, ht₁, ht₂⟩ := h4 p q
    obtain ⟨z, hz, hft⟩ := sees_iff.mp (hall t ht)
    have hzx : z ≠ x := fun e => hx (e ▸ hz)
    exact ⟨z, hz, by rw [hrl z hzx, hft, ht₁], by rw [hrr z hzx, hft, ht₂]⟩
  obtain ⟨u, hu, hu₁, hu₂⟩ := hit true true
  obtain ⟨v, hv, hv₁, hv₂⟩ := hit true false
  obtain ⟨w, hw, hw₁, hw₂⟩ := hit false true
  obtain ⟨y, hy, hy₁, hy₂⟩ := hit false false
  simp only [iff_true, Bool.false_eq_true, iff_false] at hu₁ hu₂ hv₁ hv₂ hw₁ hw₂ hy₁ hy₂
  exact hb.not_four (hl.mem hu₁ hw₁) (hr.mem hu₂ hv₂) hu₁ hu₂ hv₁ hv₂ hw₁ hw₂ hy₁ hy₂ hu hv hw hy

def Cross (h r : Region) : Prop :=
  (∃ i, h i = true ∧ r i = true) ∧ ∃ j, h j = true ∧ r j = false

theorem Displays.no_two {r : Region} (h : Displays T x f r) (ha : x ∉ A) (hb : x ∉ B)
    (hs : Separates T A B) (h₁ : Cross (sees f A) r) (h₂ : Cross (sees f B) r) : False := by
  obtain ⟨D, hd, hr⟩ := h
  have aux : ∀ {C}, x ∉ C → Cross (sees f C) r → Across D C := by
    rintro C hc ⟨⟨i, hi, h₁⟩, j, hj, h₂⟩
    obtain ⟨z, hz, rfl⟩ := sees_iff.mp hi
    obtain ⟨w, hw, rfl⟩ := sees_iff.mp hj
    have hzd := (hr z (fun e => hc (e ▸ hz))).mpr h₁
    exact ⟨⟨z, Finset.mem_inter.mpr ⟨hz, hzd⟩⟩, fun h => Bool.false_ne_true
      (h₂.symm.trans ((hr w (fun e => hc (e ▸ hw))).mp (h hw)))⟩
  have hda := aux ha h₁
  obtain ⟨u, hu⟩ := hda.1
  obtain ⟨v, -, hv⟩ := Finset.not_subset.mp hda.2
  exact hs.not_across (hd.mem (Finset.mem_inter.mp hu).2 hv) hda (aux hb h₂)

def Through (h r s : Region) : Prop :=
  (∃ i, h i = true ∧ r i = true) ∧ ∃ j, h j = true ∧ s j = false

def Join (i : Tag) (r s : Region) : Prop :=
  r i = false ∧ s i = true ∧ ∀ j, (s j = true ↔ j = i ∨ r j = true)

theorem through_single {r s : Region} (hr : Displays T x f r) (hs : Displays T x f s)
    (hj : Join i r s) (ha : x ∉ A) (hb : x ∉ B) (hsep : Separates T A B)
    (ht : Through (sees f B) r s) {z : X} (hz : z ∈ A) (hzi : f z = i) :
    ∀ w ∈ A, f w = i := by
  obtain ⟨D, hd, hm⟩ := hr
  obtain ⟨E, he, he'⟩ := hs
  obtain ⟨hz₁, hz₂, hj⟩ := hj
  obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := ht
  obtain ⟨l, hl, hfl⟩ := sees_iff.mp hu
  obtain ⟨k, hk, hfk⟩ := sees_iff.mp hv
  have hz' : z ≠ x := fun h => ha (h ▸ hz)
  have hl' : l ≠ x := fun h => hb (h ▸ hl)
  have hk' : k ≠ x := fun h => hb (h ▸ hk)
  have hzd : z ∉ D := by simp [hm z hz', hzi, hz₁]
  have hze : z ∈ E := by simp [he' z hz', hzi, hz₂]
  have hld : l ∈ D := by simp [hm l hl', hfl, hu']
  have hke : k ∉ E := by simp [he' k hk', hfk, hv']
  have hle : l ∈ E := (he' l hl').mpr ((hj _).mpr (.inr ((hm _ hl').mp hld)))
  have hkd : k ∉ D := fun h => hke ((he' k hk').mpr ((hj _).mpr (.inr ((hm _ hk').mp h))))
  obtain ⟨V, hV, h₁, h₂⟩ := hsep
  have hlv := Finset.mem_compl.mp (h₂ hl)
  have hkv := Finset.mem_compl.mp (h₂ hk)
  intro w hw
  have hw' : w ≠ x := fun h => ha (h ▸ hw)
  have hwd : w ∉ D := fun h => not_four hV (hd.mem hld hzd) (h₁ hw) h (h₁ hz) hzd hlv hld hkv hkd
  have hwe : w ∈ E := by
    by_contra h
    exact not_four hV (he.mem hze hke) (h₁ hz) hze (h₁ hw) h hlv hle hkv hke
  exact ((hj (f w)).mp ((he' w hw').mp hwe)).resolve_right fun h => hwd ((hm w hw').mpr h)

theorem Frame.singleton (h : Frame T T' x f) (hp : IsForestFamilyOff T T' x P) (hb : B ∈ P)
    (hi : inside i = true) (hn : sees f B i = false)
    (ht : (∃ l m, Join i (row l) (row m) ∧ Through (sees f B) (row l) (row m)) ∨
      ∃ l m, Join i (col l) (col m) ∧ Through (sees f B) (col l) (col m)) :
    ∃ z, z ≠ x ∧ f z = i ∧ {z} ∈ P := by
  obtain ⟨z, hz, hzi⟩ := h.core i hi
  obtain ⟨A, ha, hm⟩ := hp.cover z hz
  have hne : A ≠ B := fun e => Bool.false_ne_true (hn.symm.trans
    (sees_iff.mpr ⟨z, e ▸ hm, hzi⟩))
  have he : ∀ w ∈ A, f w = i := by
    rcases ht with ⟨l, m, hj, h₀⟩ | ⟨l, m, hj, h₀⟩
    · exact through_single (h.left l) (h.left m) hj (hp.notMem A ha) (hp.notMem B hb)
        (hp.sep A ha B hb hne).1 h₀ hm hzi
    · exact through_single (h.right l) (h.right m) hj (hp.notMem A ha) (hp.notMem B hb)
        (hp.sep A ha B hb hne).2 h₀ hm hzi
  have hsub : A ⊆ {z} := fun w hw => Finset.mem_singleton.mpr
    (h.unique w z (fun e => hp.notMem A ha (e ▸ hw)) hz (by rwa [he w hw])
      ((he w hw).trans hzi.symm))
  exact ⟨z, hz, hzi, Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hm) ▸ ha⟩

end WantedExt.Biology.TBRKernelWanted.Kernel.Fork
