/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Mixed monsters of the second kind

Kourovka Problem 6.64(a) asks whether a group with the second-kind generation property can
contain both a nonidentity element of finite order and an element of infinite order.
The theorem `existsMixedMonsterSecondKind_holds` gives such a group.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, Archive of Solved Problems, Problem 6.64
(problem by V. P.
Shunkov). UnsolvedMath record UM-00700406 (`KOU-6.64`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.MonsterSecondKindExistenceKourovka6Problem64Wanted

noncomputable section

namespace Prefix

open Function Set Equiv

/- Binary prefix charts and their disjoint swaps -/

local notation "X" => Nat

abbrev C := X → X

abbrev E := Perm X

def L (x : X) := 2 * x

def R (x : X) := 2 * x + 1

inductive Addr : C → Prop
  | root : Addr id
  | left {f} : Addr f → Addr (L ∘ f)
  | right {f} : Addr f → Addr (R ∘ f)

inductive Tree (p : C → Prop) : C → Prop
  | leaf {f} : p f → Tree p f
  | node {f} : Tree p (f ∘ L) → Tree p (f ∘ R) → Tree p f

abbrev Reg := Tree Addr

abbrev D (f g : C) := Disjoint (range f) (range g)

abbrev PairOK (f g : C) := Injective f ∧ Injective g ∧ D f g

variable {f g h j : C} {p q : E}

lemma halves (x : X) : (∃ y, x = L y) ∨ ∃ y, x = R y := by
  unfold L R
  by_cases e : x % 2 = 0
  · exact .inl ⟨x / 2, by omega⟩
  · exact .inr ⟨x / 2, by omega⟩

lemma Li : Injective L := by intro x y; unfold L; omega

lemma Ri : Injective R := by intro x y; unfold R; omega

lemma LR : D L R := by
  apply disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  unfold R L at e; omega

lemma sub (f g : C) : range (f ∘ g) ⊆ range f := by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩

lemma apart (d : D f g) (x y) : f x ≠ g y :=
  fun e => disjoint_left.mp d (mem_range_self _) ⟨y, e.symm⟩

lemma dj (e : ∀ x y, f x ≠ g y) : D f g := by
  apply disjoint_left.mpr; rintro _ ⟨x, rfl⟩ ⟨y, h⟩; exact e x y h.symm

lemma PairOK.symm (a : PairOK f g) : PairOK g f := ⟨a.2.1, a.1, a.2.2.symm⟩

lemma dmap (a : Injective h) (d : D f g) : D (h ∘ f) (h ∘ g) :=
  dj fun x y e => apart d x y (a e)

lemma PairOK.map (a : PairOK f g) (b : Injective h) : PairOK (h ∘ f) (h ∘ g) :=
  ⟨b.comp a.1, b.comp a.2.1, dmap b a.2.2⟩

lemma PairOK.restrict (a : PairOK f g) (b : Injective h) (c : Injective j) :
    PairOK (f ∘ h) (g ∘ j) :=
  ⟨a.1.comp b, a.2.1.comp c, a.2.2.mono (sub ..) (sub ..)⟩

def Fix (p : E) (s : Set X) := ∀ ⦃x⦄, x ∉ s → p x = x

def Act (p : E) (f g : C) := ∀ x, p (f x) = g x

@[local simp] lemma back (p : E) (x) : p⁻¹ (p x) = x := p.symm_apply_apply x

@[local simp] lemma forth (p : E) (x) : p (p⁻¹ x) = x := p.apply_symm_apply x

lemma Act.comp (a : Act p f g) (b : Act q g h) : Act (q * p) f h :=
  fun x => by rw [Perm.mul_apply, a x, b x]

lemma Act.inv (a : Act p f g) : Act p⁻¹ g f := fun x => by rw [← a x, back]

lemma Act.eq (a : Act p f g) : p ∘ f = g := funext a

lemma Act.down (a : Act p f g) (h : C) : Act p (f ∘ h) (g ∘ h) := fun x => a (h x)

lemma Act.image (a : Act p f g) : p '' range f = range g := by rw [← range_comp, a.eq]

lemma fixAct {s} (a : Fix p s) (d : Disjoint (range f) s) : Act p f f :=
  fun _ => a (disjoint_left.mp d (mem_range_self _))

lemma Fix.mul {s} (a : Fix p s) (b : Fix q s) : Fix (p * q) s :=
  fun x hx => by rw [Perm.mul_apply, b hx, a hx]

lemma Fix.inv {s} (a : Fix p s) : Fix p⁻¹ s := fun x hx => (p.injective (by rw [forth, a hx]))

lemma Fix.mono {s t} (a : Fix p s) (e : s ⊆ t) : Fix p t := fun _ hx => a (mt (@e _) hx)

lemma Fix.inside {s} (a : Fix p s) {x} (h : x ∈ s) : p x ∈ s := by
  by_contra e; have := p.injective (a e); exact e (this.symm ▸ h : p x ∈ s)

lemma Fix.comm {s t} (a : Fix p s) (b : Fix q t) (d : Disjoint s t) : p * q = q * p := by
  ext x; simp only [Perm.mul_apply]
  by_cases hx : x ∈ s
  · rw [b (disjoint_left.mp d hx), b (disjoint_left.mp d (a.inside hx))]
  by_cases ht : x ∈ t
  · rw [a hx, a (disjoint_right.mp d (b.inside ht))]
  rw [a hx, b ht, a hx]

open Classical in
def flipFn (f g : C) (x : X) :=
  if x ∈ range f then g (invFun f x) else if x ∈ range g then f (invFun g x) else x

lemma flipL (a : PairOK f g) (x) : flipFn f g (f x) = g x := by
  simp [flipFn, leftInverse_invFun a.1 x]

lemma flipR (a : PairOK f g) (x) : flipFn f g (g x) = f x := by
  simp [flipFn, disjoint_right.mp a.2.2 (mem_range_self x), leftInverse_invFun a.2.1 x]

lemma splitX (f g : C) (x) : (∃ i, x = f i) ∨ (∃ i, x = g i) ∨ (x ∉ range f ∧ x ∉ range g) := by
  by_cases e : x ∈ range f
  · obtain ⟨i, rfl⟩ := e; exact .inl ⟨_, rfl⟩
  by_cases b : x ∈ range g
  · obtain ⟨i, rfl⟩ := b; exact .inr (.inl ⟨_, rfl⟩)
  exact .inr (.inr ⟨e, b⟩)

lemma flipInv (a : PairOK f g) : Involutive (flipFn f g) := by
  intro x; rcases splitX f g x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨u, v⟩
  · rw [flipL a, flipR a]
  · rw [flipR a, flipL a]
  · simp [flipFn, u, v]

open Classical in
def sw (f g : C) : E := if a : PairOK f g then ⟨flipFn f g, flipFn f g, flipInv a, flipInv a⟩ else 1

lemma sl (a : PairOK f g) : Act (sw f g) f g := fun x => by rw [sw, dite_eq_left a]; exact flipL a x

lemma sr (a : PairOK f g) : Act (sw f g) g f := fun x => by rw [sw, dite_eq_left a]; exact flipR a x

lemma sf (f g : C) : Fix (sw f g) (range f ∪ range g) := by
  intro x hx; rw [sw]; split
  · change flipFn _ _ _ = _
    simp [flipFn, mt (@Or.inl _ (x ∈ range g)) hx, mt (@Or.inr (x ∈ range f) _) hx]
  · rfl

lemma so (a : D h f) (b : D h g) : Act (sw f g) h h :=
  fixAct (sf ..) (disjoint_union_right.mpr ⟨a, b⟩)

@[local simp] lemma si (f g : C) : (sw f g)⁻¹ = sw f g := by
  unfold sw
  split
  · rfl
  · simp

@[local simp] lemma ss (f g : C) : sw f g * sw f g = 1 := by
  simpa only [si] using inv_mul_cancel (sw f g)

lemma uniq (a : PairOK f g) (u : Act p f g) (v : Act p g f) (w : Fix p (range f ∪ range g)) :
    p = sw f g := by
  ext x; rcases splitX f g x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, r⟩
  · rw [u i, sl a i]
  · rw [v i, sr a i]
  · have z : x ∉ range f ∪ range g := fun e => e.elim l r
    rw [w z, sf _ _ z]

lemma sc (a : PairOK f g) : sw f g = sw g f :=
  uniq a.symm (sr a) (sl a) (by rw [union_comm]; exact sf ..)

lemma conj (a : PairOK f g) (p : E) : p * sw f g * p⁻¹ = sw (p ∘ f) (p ∘ g) := by
  apply uniq (a.map p.injective)
  · intro i; simp only [Perm.mul_apply, comp_apply, back, sl a i]
  · intro i; simp only [Perm.mul_apply, comp_apply, back, sr a i]
  intro x hx
  have n : p⁻¹ x ∉ range f ∪ range g := by
    rintro (⟨i, e⟩ | ⟨i, e⟩)
    · exact hx (.inl ⟨i, by simp [e]⟩)
    · exact hx (.inr ⟨i, by simp [e]⟩)
  simp only [Perm.mul_apply, sf _ _ n, forth]

lemma transport (a : PairOK f g) (l : Act p f h) (r : Act p g j) : p * sw f g * p⁻¹ = sw h j := by
  rw [conj a, l.eq, r.eq]

def V : Subgroup E := Subgroup.closure {t | ∃ f g : C, Reg f ∧ Reg g ∧ PairOK f g ∧ t = sw f g}

lemma vm (a : Reg f) (b : Reg g) (c : PairOK f g) : sw f g ∈ V :=
  Subgroup.subset_closure ⟨_, _, a, b, c, rfl⟩

def Full (K : Subgroup E) (s : Set X) :=
  ∀ ⦃f g : C⦄, Reg f → Reg g → PairOK f g → range f ⊆ s → range g ⊆ s → sw f g ∈ K

/- Thirteen disjoint rows and their cyclic permutation -/

abbrev I := Fin 13

def Rows (v : I → C) := (∀ i, Reg (v i) ∧ Injective (v i)) ∧ ∀ i j, i ≠ j → D (v i) (v j)

def area (v : I → C) := ⋃ i, range (v i)

lemma Addr.comp {f g : C} (a : Addr f) (b : Addr g) : Addr (f ∘ g) := by
  induction a with
  | root => exact b
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

lemma regL (a : Reg f) : Reg (f ∘ L) := by
  cases a with
  | leaf b => exact .leaf (b.comp (.left .root))
  | node l r => exact l

lemma regR (a : Reg f) : Reg (f ∘ R) := by
  cases a with
  | leaf b => exact .leaf (b.comp (.right .root))
  | node l r => exact r

variable {v : I → C}

lemma Rows.ok (a : Rows v) {i j : I} (e : i ≠ j) : PairOK (v i) (v j) :=
  ⟨(a.1 i).2, (a.1 j).2, a.2 i j e⟩

lemma Rows.vm (a : Rows v) {i j : I} (e : i ≠ j) : sw (v i) (v j) ∈ V :=
  Prefix.vm (a.1 i).1 (a.1 j).1 (a.ok e)

lemma into (v : I → C) (i) : range (v i) ⊆ area v := subset_iUnion (fun k => range (v k)) i

lemma casesArea {x} (a : x ∈ area v) : ∃ i y, x = v i y := by
  obtain ⟨i, y, rfl⟩ := mem_iUnion.mp a; exact ⟨_, _, rfl⟩

lemma af (v : I → C) (i j) : Fix (sw (v i) (v j)) (area v) :=
  (sf ..).mono (union_subset (into ..) (into ..))

lemma ff {s : Set X} (a : range f ⊆ s) (b : range g ⊆ s) : Fix (sw f g) s :=
  (sf ..).mono (union_subset a b)

lemma Fix.pow {s} (a : Fix p s) (n : ℕ) : Fix (p ^ n) s := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ _ => rfl
  | succ n ih => rw [pow_succ]; exact ih.mul a

lemma Fix.conj {s} (a : Fix p s) (q : E) : Fix (q * p * q⁻¹) (q '' s) := by
  intro x hx
  have n : q⁻¹ x ∉ s := fun h => hx ⟨_, h, forth q x⟩
  simp only [Perm.mul_apply, a n, forth]

lemma swact (a : Rows v) (i j k : I) :
    Act (sw (v i) (v j)) (v k) (v (if k = i then j else if k = j then i else k)) := by
  by_cases e : i = j
  · subst j
    have n : ¬ PairOK (v i) (v i) := fun h => apart h.2.2 0 0 rfl
    rw [sw, dite_eq_right n]; split <;> simp_all [Act]
  by_cases b : k = i
  · subst k; rw [ite_eq_left rfl]; exact sl (a.ok e)
  rw [ite_eq_right b]; split
  · subst k; exact sr (a.ok e)
  · exact so (a.2 _ _ b) (a.2 _ _ (by assumption))

def word (v : I → C) : List (I × I) → E
  | [] => 1
  | (i, j) :: t => sw (v i) (v j) * word v t

def run : List (I × I) → I → I
  | [], k => k
  | (i, j) :: t, k => let u := run t k; if u = i then j else if u = j then i else u

lemma wa (a : Rows v) (t) (k : I) : Act (word v t) (v k) (v (run t k)) := by
  induction t with
  | nil => exact fun _ => rfl
  | cons u t ih => rcases u with ⟨i, j⟩; exact ih.comp (swact a i j _)

lemma wf (v : I → C) (t) : Fix (word v t) (area v) := by
  induction t with
  | nil => exact fun _ _ => rfl
  | cons u t ih => exact (af v u.1 u.2).mul ih

lemma wv (a : Rows v) (t) : word v t ∈ V := by
  induction t with
  | nil => exact V.one_mem
  | cons u t ih =>
    rcases u with ⟨i, j⟩; rw [word]; apply V.mul_mem _ ih
    by_cases e : i = j
    · subst j
      rw [sw, dite_eq_right (show ¬ PairOK (v i) (v i) from fun h => apart h.2.2 0 0 rfl)]
      exact V.one_mem
    exact a.vm e

def cycle : List (I × I) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12)]

def rot (v : I → C) := word v cycle

def up (i : I) : I := ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩

def dn (i : I) : I := ⟨(i.val + 12) % 13, Nat.mod_lt _ (by decide)⟩

lemma ra (a : Rows v) (i : I) : Act (rot v) (v i) (v (up i)) := by
  have e : ∀ i, run cycle i = up i := by decide
  rw [← e]; exact wa a _ _

lemma rb (a : Rows v) (i : I) : Act (rot v)⁻¹ (v i) (v (dn i)) := by
  have e := (ra a (dn i)).inv
  rw [show up (dn i) = i from (by decide : ∀ i, up (dn i) = i) i] at e; exact e

lemma iterAct {ι : Type} (w : ι → C) (t : ι → ι) (a : ∀ i, Act p (w i) (w (t i))) (n : ℕ) (i : ι) :
    Act (p ^ n) (w i) (w (t^[n] i)) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ => rfl
  | succ n ih => rw [pow_succ', iterate_succ_apply']; exact ih.comp (a _)

lemma rot13 (a : Rows v) : rot v ^ 13 = 1 := by
  have e : ∀ i : I, up^[13] i = i := by decide
  ext x; by_cases z : x ∈ area v
  · obtain ⟨i, y, rfl⟩ := casesArea z; have m := iterAct v up (ra a) 13 i y; rw [e] at m; exact m
  exact (wf v cycle).pow 13 z

/- Permutations exchanging rows with half-rows -/

def block (v : I → C) (i j k : I) := range (v i) ∪ range (v j) ∪ range (v k)

def zig (v : I → C) (i j k : I) := sw (v i) (v j ∘ L) * sw (v k) (v j ∘ R)

lemma zigf (v : I → C) (i j k) : Fix (zig v i j k) (block v i j k) := by
  unfold block zig
  exact (ff (subset_union_left.trans subset_union_left)
    ((sub ..).trans (subset_union_right.trans subset_union_left))).mul
    (ff subset_union_right ((sub ..).trans (subset_union_right.trans subset_union_left)))

lemma bs (v : I → C) (i j k) : block v i j k ⊆ area v :=
  union_subset (union_subset (into ..) (into ..)) (into ..)

lemma zigv (a : Rows v) {i j k} (u : i ≠ j) (w : k ≠ j) : zig v i j k ∈ V :=
  V.mul_mem (vm (a.1 i).1 (regL (a.1 j).1) ((a.ok u).restrict injective_id Li))
    (vm (a.1 k).1 (regR (a.1 j).1) ((a.ok w).restrict injective_id Ri))

lemma zigComm (a : Rows v) {i j k} (u : i ≠ j) (w : k ≠ j) (b : i ≠ k) :
    sw (v i) (v j ∘ L) * sw (v k) (v j ∘ R) = sw (v k) (v j ∘ R) * sw (v i) (v j ∘ L) := by
  apply (sf ..).comm (sf ..)
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨a.2 _ _ b, (a.2 _ _ u).mono_right (sub ..)⟩,
    disjoint_union_right.mpr ⟨(a.2 _ _ w).symm.mono_left (sub ..), dmap (a.1 j).2 LR⟩⟩

lemma zigi (a : Rows v) {i j k} (u : i ≠ j) (w : k ≠ j) (b : i ≠ k) :
    (zig v i j k)⁻¹ = zig v i j k := by
  unfold zig; rw [mul_inv_rev, si, si, zigComm a u w b]

lemma zigl (a : Rows v) {i j k} (u : i ≠ j) (b : i ≠ k) : Act (zig v i j k) (v i) (v j ∘ L) :=
  (so (a.2 _ _ b) ((a.2 _ _ u).mono_right (sub _ R))).comp (sl ((a.ok u).restrict injective_id Li))

lemma zigr (a : Rows v) {i j k} (u : i ≠ j) (w : k ≠ j) (b : i ≠ k) :
    Act (zig v i j k) (v k) (v j ∘ R) := by
  unfold zig; rw [zigComm a u w b]
  exact (so (a.2 _ _ b.symm) ((a.2 _ _ w).mono_right (sub _ L))).comp
    (sl ((a.ok w).restrict injective_id Ri))

def Z (v : I → C) := zig v 3 5 7

def Y (v : I → C) := zig v 2 4 6

def J (v : I → C) := Z v * Y v

def A (v : I → C) := sw (v 1) (v 12)

def Q (v : I → C) := J v * A v

def core (v : I → C) := block v 3 5 7 ∪ block v 2 4 6

lemma db (a : Rows v) {i j k l} (e : i ≠ j ∧ i ≠ k ∧ i ≠ l) :
    Disjoint (range (v i)) (block v j k l) :=
  disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨a.2 _ _ e.1, a.2 _ _ e.2.1⟩, a.2 _ _ e.2.2⟩

lemma dc (a : Rows v) {i} (e : i ≠ 3 ∧ i ≠ 5 ∧ i ≠ 7 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6) :
    Disjoint (range (v i)) (core v) :=
  disjoint_union_right.mpr ⟨db a ⟨e.1, e.2.1, e.2.2.1⟩, db a e.2.2.2⟩

lemma zf (v : I → C) : Fix (Z v) (block v 3 5 7) := zigf ..

lemma yf (v : I → C) : Fix (Y v) (block v 2 4 6) := zigf ..

lemma jf (v : I → C) : Fix (J v) (core v) :=
  ((zf v).mono subset_union_left).mul ((yf v).mono subset_union_right)

lemma zi (a : Rows v) : (Z v)⁻¹ = Z v := zigi a (by decide) (by decide) (by decide)

lemma ji (a : Rows v) : (J v)⁻¹ = J v := by
  have y : (Y v)⁻¹ = Y v := zigi a (by decide) (by decide) (by decide)
  unfold J; rw [mul_inv_rev, y, zi a]
  exact (yf v).comm (zf v) (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨db a (by decide),
      db a (by decide)⟩, db a (by decide)⟩)

lemma qi (a : Rows v) : (Q v)⁻¹ = Q v := by
  unfold Q A
  rw [mul_inv_rev, si, ji a]
  exact (sf ..).comm (jf v) (disjoint_union_left.mpr ⟨dc a (by decide), dc a (by decide)⟩)

lemma qf (v : I → C) : Fix (Q v) (area v) :=
  ((jf v).mono (union_subset (bs ..) (bs ..))).mul (af ..)

lemma qv (a : Rows v) : Q v ∈ V :=
  V.mul_mem (V.mul_mem (zigv a (by decide) (by decide)) (zigv a (by decide) (by decide)))
    (a.vm (by decide))

lemma qzero (a : Rows v) : Act (Q v) (v 0) (v 0) :=
  (so (a.2 0 1 (by decide)) (a.2 0 12 (by decide))).comp (fixAct (jf v) (dc a (by decide)))

lemma qlast (a : Rows v) : Act (Q v) (v 12) (v 1) :=
  (sr (a.ok (show (1 : I) ≠ 12 by decide))).comp (fixAct (jf v) (dc a (by decide)))

lemma cmul (p q r : E) : p * (q * r) * p⁻¹ = p * q * p⁻¹ * (p * r * p⁻¹) := by
  simp only [mul_assoc, inv_mul_cancel_left]

lemma zshift (a : Rows v) : (rot v)⁻¹ * Z v * ((rot v)⁻¹)⁻¹ = Y v := by
  unfold Z Y zig; rw [cmul]
  rw [transport (f := v 3) ((a.ok (show (3 : I) ≠ 5 by decide)).restrict injective_id Li)
      (rb a 3) ((rb a 5).down L),
    transport (f := v 7) ((a.ok (show (7 : I) ≠ 5 by decide)).restrict injective_id Ri)
      (rb a 7) ((rb a 5).down R)]
  rfl

lemma zz (a : Rows v) : Z v * Z v = 1 := by simpa only [zi a] using inv_mul_cancel (Z v)

lemma qr (a : Rows v) : Q v * (rot v)⁻¹ * Z v = Z v * A v * (rot v)⁻¹ := by
  have m : Q v = Z v * A v * Y v := by
    have e : Y v * A v = A v * Y v := (yf v).comm (sf ..)
      (disjoint_union_right.mpr ⟨(db a (by decide)).symm, (db a (by decide)).symm⟩)
    unfold Q J; rw [mul_assoc, e, mul_assoc]
  rw [m, ← zshift a]; simp only [mul_assoc, inv_inv, mul_inv_cancel_left, zz a, mul_one]

/- The seed and its order relations -/

def T (v : I → C) := sw (v 0) (v 1)

def seed (v : I → C) := Q v * (rot v)⁻¹ * T v

lemma sdF (v : I → C) : Fix (seed v) (area v) := ((qf v).mul (wf v cycle).inv).mul (af ..)

lemma sd0 (a : Rows v) : Act (seed v) (v 0) (v 0) :=
  (sl (a.ok (show (0 : I) ≠ 1 by decide))).comp ((rb a 1).comp (qzero a))

lemma sd1 (a : Rows v) : Act (seed v) (v 1) (v 1) :=
  (sr (a.ok (show (0 : I) ≠ 1 by decide))).comp ((rb a 0).comp (qlast a))

lemma pc (p q : E) (n : ℕ) : (p * q * p⁻¹) ^ n = p * q ^ n * p⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ, cmul]

lemma permOrder (p : E) (v : I → C) (t : I → I) (n : ℕ) (h : Fix p (area v))
    (w : ∀ i, Act p (v i) (v (t i))) (e : ∀ i, t^[n] i = i) : p ^ n = 1 := by
  ext x; by_cases z : x ∈ area v
  · obtain ⟨i, y, rfl⟩ := casesArea z; have m := iterAct v t w n i y; rw [e] at m; exact m
  exact h.pow n z

def short (i : I) :=
  let j := dn (if i = 0 then 1 else if i = 1 then 0 else i)
  if j = 1 then 12 else if j = 12 then 1 else j

lemma sd11 (a : Rows v) : seed v ^ 11 = 1 := by
  have o : (A v * (rot v)⁻¹ * T v) ^ 11 = 1 := by
    apply permOrder _ v short _ (((af ..).mul (wf v cycle).inv).mul (af ..))
    · intro i; exact (swact a 0 1 i).comp ((rb a _).comp (swact a 1 12 _))
    · decide
  have c : T v * Z v = Z v * T v := (sf ..).comm (zf v)
    (disjoint_union_left.mpr ⟨db a (by decide), db a (by decide)⟩)
  have m : seed v = Z v * (A v * (rot v)⁻¹ * T v) * (Z v)⁻¹ := by
    apply mul_right_cancel (b := Z v)
    rw [mul_assoc _ (Z v)⁻¹, inv_mul_cancel, mul_one, seed, mul_assoc, c, ← mul_assoc, qr a]
    simp only [mul_assoc]
  rw [m, pc, o, mul_one, mul_inv_cancel]

def tri (v : I → C) := A v * sw (v 12) (v 0)

lemma tri3 (a : Rows v) : tri v ^ 3 = 1 := by
  apply permOrder _ v (run [(1, 12), (12, 0)]) _ ((af ..).mul (af ..))
  · intro i; exact (swact a 12 0 i).comp (swact a 1 12 _)
  · decide

lemma j2 (a : Rows v) : J v ^ 2 = 1 := by
  simpa only [pow_two, ji a] using (show (J v)⁻¹ * J v = 1 from inv_mul_cancel _)

lemma jt (v : I → C) (a : Rows v) : Commute (J v) (tri v) :=
  (jf v).comm ((ff (subset_union_left.trans subset_union_left)
      (subset_union_right.trans subset_union_left)).mul
    (ff (subset_union_right.trans subset_union_left) subset_union_right) : Fix (tri v)
        (block v 1 12 0))
    (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨(dc a (by decide)).symm, (dc a
        (by decide)).symm⟩, (dc a (by decide)).symm⟩)

lemma sp (a : Rows v) : seed v * rot v = J v * tri v := by
  have e := transport (a.ok (show (0 : I) ≠ 1 by decide)) (rb a 0) (rb a 1)
  rw [inv_inv] at e
  change (rot v)⁻¹ * T v * rot v = sw (v 12) (v 0) at e
  rw [seed, mul_assoc, mul_assoc, ← mul_assoc (rot v)⁻¹, e, Q, mul_assoc]; rfl

lemma kill {p : E} {m : ℕ} (e : p ^ m = 1) (n : ℕ) : p ^ (m * n) = 1 := by rw [pow_mul, e, one_pow]

lemma sp6 (a : Rows v) : (seed v * rot v) ^ 6 = 1 := by
  rw [sp a, (jt v a).mul_pow, kill (j2 a) 3, kill (tri3 a) 2, one_mul]

lemma extract {K : Subgroup E} (a : Rows v) (hs : seed v ∈ K) (hp : rot v ∈ K) :
    J v ∈ K ∧ tri v ∈ K := by
  have h := K.mul_mem hs hp
  rw [sp a] at h
  have m := K.pow_mem h 3
  rw [(jt v a).mul_pow, tri3 a, mul_one, show 3 = 2 + 1 from rfl, pow_succ, j2 a, one_mul] at m
  refine ⟨m, ?_⟩
  simpa only [inv_mul_cancel_left] using K.mul_mem (K.inv_mem m) h

/- The bridge between the rows and the remaining chart -/

variable {b w z : C} {a : E} {K : Subgroup E}

def bridge (v : I → C) (b w z : C) := sw (v 0) b * T v * sw w z

lemma bp (d : E) (x : X) (n m : ℕ) (h : (d ^ n) x = x) : (d ^ (n * m)) x = x := by
  rw [pow_mul]; induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih => rw [pow_succ, Perm.mul_apply, h, ih]

lemma bridge12 (hv : Rows v) (mb : PairOK (v 0) b) (mw : PairOK w z)
    (db : Disjoint (range b) (area v)) (dw : Disjoint (range w) (area v))
    (dz : Disjoint (range z) (area v)) (wb : D w b) :
    bridge v b w z ^ 12 = 1 := by
  let d := bridge v b w z
  have e := hv.ok (show (0 : I) ≠ 1 by decide)
  have h0 : Act d (v 0) (v 1) :=
    ((so (dw.symm.mono_left (into v 0)) (dz.symm.mono_left (into v 0))).comp (sl e)).comp
        (so e.2.2.symm (db.symm.mono_left (into v 1)))
  have h1 : Act d (v 1) b :=
    ((so (dw.symm.mono_left (into v 1)) (dz.symm.mono_left (into v 1))).comp (sr e)).comp (sl mb)
  have hw : Act d z w :=
    ((sr mw).comp (fixAct (af v 0 1) dw)).comp (so (dw.mono_right (into ..)) wb)
  have hb (i) (n : b i ∉ range z) : d (b i) = v 0 i := by
    have m : b i ∉ range w ∪ range z := fun h => h.elim (disjoint_right.mp wb (mem_range_self _)) n
    change sw _ _ (sw (v 0) (v 1) (sw w z (b i))) = _
    rw [sf _ _ m, fixAct (af v 0 1) db i, sr mb i]
  have hx (i) (n : z i ∉ range b) : d (w i) = z i := by
    have m : z i ∉ range (v 0) ∪ range b :=
      fun h => h.elim (disjoint_left.mp (dz.mono_right (into ..)) (mem_range_self _)) n
    change sw _ _ (sw (v 0) (v 1) (sw w z (w i))) = _
    rw [sl mw i, fixAct (af v 0 1) dz i, sf _ _ m]
  have hh (i j) (r : z j = b i) : d (w j) = v 0 i := by
    change sw _ _ (sw (v 0) (v 1) (sw w z (w j))) = _
    rw [sl mw j, fixAct (af v 0 1) dz j, r, sr mb i]
  have shift {x y} (h : (d ^ 12) x = x) (r : d x = y) : (d ^ 12) y = y := by
    rw [← r, ← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, h]
  have b0 (i) : (d ^ 12) (v 0 i) = v 0 i := by
    by_cases n : b i ∈ range z
    · obtain ⟨j, r⟩ := n
      apply bp d _ 4 3
      simp only [pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply, h0 i, h1 i, ← r, hw j,
          hh i j r]
    apply bp d _ 3 4
    simp only [pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply, h0 i, h1 i, hb i n]
  have b1 (i) := shift (b0 i) (h0 i)
  have bb (i) := shift (b1 i) (h1 i)
  have bz (i) : (d ^ 12) (z i) = z i := by
    by_cases n : z i ∈ range b
    · obtain ⟨j, r⟩ := n; rw [← r]; exact bb j
    apply bp d _ 2 6; rw [pow_two, Perm.mul_apply, hw i, hx i n]
  ext x; change (d ^ 12) x = x
  rcases splitX (v 0) (v 1) x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, r⟩
  · exact b0 i
  · exact b1 i
  rcases splitX b w x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨m, n⟩
  · exact bb i
  · exact shift (bz i) (hw i)
  by_cases u : x ∈ range z
  · obtain ⟨i, rfl⟩ := u; exact bz i
  apply bp d _ 1 12; rw [pow_one]
  change sw _ _ (sw (v 0) (v 1) (sw w z x)) = _
  rw [sf w z (show x ∉ range w ∪ range z from fun e => e.elim n u),
      sf (v 0) (v 1) (show x ∉ range (v 0) ∪ range (v 1) from fun e => e.elim l r),
      sf (v 0) b (show x ∉ range (v 0) ∪ range b from fun e => e.elim l m)]

lemma swcomm (e : PairOK f g) (u : Act p f f) (r : Act p g g) : p * sw f g = sw f g * p := by
  have m := transport e u r
  have h := congrArg (fun t : E => t * p) m
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

lemma fixes {s} (a : Fix p s) (b : ∀ ⦃x⦄, x ∈ s → q x = x) : p * q = q * p := by
  apply a.comm (t := sᶜ)
  · exact fun x hx => b (not_not.mp hx)
  · exact disjoint_compl_right

lemma factor {u t m n : E}
    (mt : m * t = t * m) (ct : Q v * t = t * Q v)
    (sm : seed v * m = m * seed v) :
    u * m * Q v * t * (rot v)⁻¹ * n = u * t * seed v * (m * T v * n) := by
  have r : Q v * (rot v)⁻¹ = seed v * T v := by rw [seed, mul_assoc, T, ss, mul_one]
  rw [mul_assoc (u * m), ct, ← mul_assoc, mul_assoc u m, mt, ← mul_assoc, mul_assoc _ (Q v), r,
    ← mul_assoc _ (seed v), mul_assoc _ m, ← sm, ← mul_assoc]
  simp only [mul_assoc]

lemma getseed {u t m d : E} (hv : Rows v) (hd : d ∈ K) (eq : d = u * t * seed v * m)
    (hu : u ^ 13 = 1) (ht : t ^ 2 = 1) (hm : m ^ 12 = 1)
    (ut : Commute u t) (us : Commute u (seed v)) (um : Commute u m)
    (ts : Commute t (seed v)) (tm : Commute t m) (sm : Commute (seed v) m) : seed v ∈ K := by
  have r := K.pow_mem hd 936
  have s : seed v ^ 936 = seed v := by
    rw [show 936 = 11 * 85 + 1 by decide, pow_succ, kill (sd11 hv) 85, one_mul]
  rw [eq, ((um.mul_left tm).mul_left sm).mul_pow, (us.mul_left ts).mul_pow, ut.mul_pow,
      kill hu 72, kill ht 468, kill hm 78, s, one_mul, one_mul, mul_one] at r
  exact r

lemma getrot {e : E} (hv : Rows v) (hs : seed v ∈ K) (he : e ∈ K)
    (ha : ∀ x ∈ area v, e x = rot v x) : rot v ∈ K := by
  let t := (rot v)⁻¹ * e
  have ht : ∀ ⦃x⦄, x ∈ area v → t x = x := by
    intro x hx; unfold t; rw [Perm.mul_apply, ha x hx, back]
  have r : Commute (rot v) t := fixes (wf v cycle) ht
  have s : Commute (seed v) t := fixes (sdF v) ht
  have l : e = rot v * t := by unfold t; rw [mul_inv_cancel_left]
  have h := K.pow_mem (K.mul_mem hs he) 6
  rw [l, ← mul_assoc, (s.mul_left r).mul_pow, sp6 hv, one_mul] at h
  have m := K.mul_mem (K.pow_mem he 6) (K.inv_mem h)
  rw [l, r.mul_pow, mul_inv_cancel_right] at m
  have z := K.pow_mem m 11
  rw [← pow_mul, show 6 * 11 = 13 * 5 + 1 by decide, pow_succ, kill (rot13 hv) 5, one_mul] at z
  exact z

/- The conjugator and its commutator -/

def cp (a p : E) := a * p * a⁻¹

lemma cpinv (a p : E) : cp a⁻¹ p = a⁻¹ * p * a := by rw [cp, inv_inv]

lemma cpm (a p q : E) : cp a (p * q) = cp a p * cp a q := cmul ..

lemma cpi (a p : E) : cp a p⁻¹ = (cp a p)⁻¹ := by simp [cp, mul_assoc]

lemma cpback (a p : E) : cp a (cp a⁻¹ p) = p := by
  rw [cpinv, cp, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]

lemma cpmem (ha : a ∈ K) (hp : p ∈ K) : cp a p ∈ K := K.mul_mem (K.mul_mem ha hp) (K.inv_mem ha)

lemma calcD (hv : Rows v) (m : PairOK (v 0) b) :
    let u := cp a⁻¹ (rot v); let t := cp a (Q v); let g := u * sw (v 0) b * Q v
    g * a * g⁻¹ * a⁻¹ = u * sw (v 0) b * Q v * t * sw (a ∘ v 0) (a ∘ b) * (rot v)⁻¹ := by
  intro u t g
  have e : g * a * g⁻¹ * a⁻¹ = g * (cp a g)⁻¹ := by rw [← cpi, cp]; simp only [mul_assoc]
  have i : (cp a (Q v))⁻¹ = t := by rw [← cpi, qi hv]
  rw [e, show cp a g = rot v * sw (a ∘ v 0) (a ∘ b) * cp a (Q v) by
        unfold g u; rw [cpm, cpm, cpback, show cp a (sw (v 0) b) = _ from conj m a],
      mul_inv_rev, i, mul_inv_rev, si]
  simp only [mul_assoc, g]

lemma trFix (a : E) (p : E) {s} (h : Fix p s) : Fix (cp a⁻¹ p) (a ⁻¹' s) := by
  intro x hx; rw [cpinv, Perm.mul_apply, Perm.mul_apply, h (show a x ∉ s from hx), back]

set_option maxHeartbeats 1000000 in
-- Allow for the commutator factorisation and the simultaneous support conditions.
lemma genPair (hv : Rows v) (hb : Reg b) (hi : Injective b)
    (hu : Disjoint (area v) (a ⁻¹' area v)) (hw : Disjoint (area v) (a '' area v))
    (huw : Disjoint (a ⁻¹' area v) (a '' area v))
    (hB : range b = (area v ∪ a ⁻¹' area v ∪ a '' area v ∪ a ⁻¹' (a ⁻¹' area v))ᶜ) (ha : a ∈ V) :
    ∃ g ∈ V,
      let d := g * a * g⁻¹ * a⁻¹
      Act d (v 1) b ∧ Act d (v 0) (v 1) ∧
        ∀ K : Subgroup E, a ∈ K → d ∈ K → rot v ∈ K ∧ J v ∈ K ∧ tri v ∈ K := by
  let w := a ∘ v 0
  let z := a ∘ b
  let u := cp a⁻¹ (rot v)
  let t := cp a (Q v)
  let m := sw (v 0) b
  let n := sw w z
  let g := u * m * Q v
  have nb {x} (h : x ∈ range b) :=
    (show x ∉ area v ∪ a ⁻¹' area v ∪ a '' area v ∪ a ⁻¹' (a ⁻¹' area v) by rw [hB] at h; exact h)
  have db : Disjoint (range b) (area v) :=
    disjoint_left.mpr fun _ h e => nb h (.inl (.inl (.inl e)))
  have du : Disjoint (range b) (a ⁻¹' area v) :=
    disjoint_left.mpr fun _ h e => nb h (.inl (.inl (.inr e)))
  have dt : Disjoint (range b) (a '' area v) := disjoint_left.mpr fun _ h e => nb h (.inl (.inr e))
  have ws : range w ⊆ a '' area v := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, into v 0 (mem_range_self x), rfl⟩
  have dw := hw.symm.mono_left ws
  have dz : Disjoint (range z) (area v) := by
    apply disjoint_left.mpr; rintro _ ⟨x, rfl⟩ e; exact disjoint_left.mp du (mem_range_self x) e
  have zu : Disjoint (range z) (a ⁻¹' area v) := by
    apply disjoint_left.mpr; rintro _ ⟨x, rfl⟩ e; exact nb (mem_range_self x) (.inr e)
  have zt : Disjoint (range z) (a '' area v) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, h, e⟩; exact disjoint_left.mp db (mem_range_self x) (a.injective e ▸ h)
  have mb : PairOK (v 0) b := ⟨(hv.1 0).2, hi, db.symm.mono_left (into ..)⟩
  have wz : PairOK w z := mb.map a.injective
  have uf : Fix u (a ⁻¹' area v) := trFix a _ (wf v cycle)
  have tf : Fix t (a '' area v) := (qf v).conj a
  have tw : Act t w w := by
    intro x; unfold t w cp
    simp only [comp_apply, Perm.mul_apply, back, qzero hv x]
  have ug : u ∈ V := cpmem (V.inv_mem ha) (wv hv cycle)
  have mg : m ∈ V := vm (hv.1 0).1 hb mb
  refine ⟨g, V.mul_mem (V.mul_mem ug mg) (qv hv), ?_⟩
  let d := g * a * g⁻¹ * a⁻¹
  have sm : Commute (seed v) m := swcomm mb (sd0 hv) (fixAct (sdF v) db)
  have tm : Commute t m :=
    tf.comm (sf ..) (disjoint_union_right.mpr ⟨hw.symm.mono_right (into ..), dt.symm⟩)
  have sfv := sdF v
  have eq : d = u * t * seed v * bridge v b w z := by
    have nk : n * (rot v)⁻¹ = (rot v)⁻¹ * n := (sf ..).comm (wf v cycle).inv
        (disjoint_union_left.mpr ⟨dw, dz⟩)
    have eq0 : d = u * m * Q v * t * n * (rot v)⁻¹ := calcD (a := a) hv mb
    rw [eq0, mul_assoc _ n, nk, ← mul_assoc]
    exact factor tm.symm.eq ((qf v).comm tf hw) sm.eq
  have nt : Act n (v 1) (v 1) := so (dw.symm.mono_left (into ..)) (dz.symm.mono_left (into ..))
  have nd : Act n (v 0) (v 0) := so (dw.symm.mono_left (into ..)) (dz.symm.mono_left (into ..))
  have onb : Act (u * t * seed v) b b := (fixAct sfv db).comp ((fixAct tf dt).comp (fixAct uf du))
  have on1 : Act (u * t * seed v) (v 1) (v 1) :=
    (sd1 hv).comp ((fixAct tf (hw.mono_left (into ..))).comp (fixAct uf (hu.mono_left (into ..))))
  change Act d _ _ ∧ Act d _ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [eq]; exact (nt.comp ((sr (hv.ok (show (0 : I) ≠ 1 by decide))).comp (sl mb))).comp onb
  · rw [eq]; exact (nd.comp ((sl (hv.ok (show (0 : I) ≠ 1 by decide))).comp
      (so (hv.2 1 0 (by decide)) (db.symm.mono_left (into ..))))).comp on1
  intro K ak dk
  have um : Commute u m :=
    uf.comm (sf ..) (disjoint_union_right.mpr ⟨hu.symm.mono_right (into ..), du.symm⟩)
  have un : Commute u n := uf.comm (sf ..) (disjoint_union_right.mpr ⟨huw.mono_right ws, zu.symm⟩)
  have ub : Commute u (bridge v b w z) :=
    (um.mul_right (show Commute u (T v) from uf.comm (af ..) hu.symm)).mul_right un
  have tb : Commute t (bridge v b w z) :=
    (tm.mul_right (show Commute t (T v) from tf.comm (af ..) hw.symm)).mul_right
      (swcomm wz tw (fixAct tf zt))
  have sb : Commute (seed v) (bridge v b w z) :=
    (sm.mul_right (show Commute (seed v) (T v) from
      swcomm (hv.ok (by decide)) (sd0 hv) (sd1 hv))).mul_right
      (sfv.comm (sf ..) (disjoint_union_right.mpr ⟨dw.symm, dz.symm⟩))
  have tu : u ^ 13 = 1 := by unfold u cp; rw [pc, rot13 hv, mul_one, mul_inv_cancel]
  have tt : t ^ 2 = 1 := by
    have e : (Q v) ^ 2 = 1 := by rw [pow_two]; simpa only [qi hv] using inv_mul_cancel (Q v)
    unfold t cp; rw [pc, e, mul_one, mul_inv_cancel]
  have hs := getseed hv dk eq tu tt (bridge12 hv mb wz db dw dz (dt.symm.mono_left ws))
    (uf.comm tf huw) (uf.comm sfv hu.symm) ub (tf.comm sfv hw.symm) tb sb
  have hr : rot v ∈ K := by
    apply getrot hv hs (cpmem ak dk)
    intro x hx
    have ex : a⁻¹ x ∈ a ⁻¹' area v := by change a (a⁻¹ x) ∈ area v; rwa [forth]
    have bm : Fix (bridge v b w z) (a ⁻¹' area v)ᶜ := by
      have i : area v ⊆ (a ⁻¹' area v)ᶜ := fun _ h => disjoint_left.mp hu h
      exact ((ff ((into v 0).trans i) (fun _ h => disjoint_left.mp du h)).mul ((af ..).mono i)).mul
        (ff (fun _ h => disjoint_right.mp huw (ws h)) (fun _ h => disjoint_left.mp zu h))
    change cp a d x = _
    rw [eq, cp, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, bm (not_not.mpr ex), Perm.mul_apply,
        sfv (disjoint_right.mp hu ex), Perm.mul_apply, tf (disjoint_left.mp huw ex)]
    unfold u; rw [cpinv, Perm.mul_apply, Perm.mul_apply, forth, forth]
  exact ⟨hr, extract hv hs hr⟩

lemma Addr.inj (h : Addr f) : Injective f := by
  induction h with
  | root => exact injective_id
  | left _ ih => exact Li.comp ih
  | right _ ih => exact Ri.comp ih

/- Products of two swaps inside the generated subgroup -/

def Edge (K : Subgroup E) (v : I → C) (f g : C) := sw f g * T v ∈ K

lemma Edge.rev (e : Edge K v f g) (b : PairOK f g) : Edge K v g f := by
  unfold Edge; rw [← sc b]; exact e

lemma Edge.join (e : Edge K v f g) (e' : Edge K v h j) : sw f g * sw h j ∈ K := by
  unfold Edge T at *
  simpa only [mul_inv_rev, si, mul_assoc, ← mul_assoc (sw (v 0) (v 1)) (sw (v 0) (v 1)), ss,
      one_mul] using K.mul_mem e (K.inv_mem e')

lemma Edge.rel (e : Edge K v h j) (b : sw f g * sw h j ∈ K) : Edge K v f g := by
  unfold Edge at *
  have z := K.mul_mem b e; rw [← mul_assoc, mul_assoc (sw f g), ss, mul_one] at z; exact z

lemma Edge.chain (e : Edge K v f g) (e' : Edge K v g h) (u : PairOK f g)
    (w : PairOK g h) (d : D f h) : Edge K v f h := by
  have eq := transport w (sr u) (so d.symm w.2.2.symm)
  rw [si] at eq
  unfold Edge; rw [← eq, mul_assoc]; exact K.mul_mem (e.join e') e

lemma Edge.move (e : Edge K v f g) {f' g' h' j' : C} (e' : Edge K v h j)
    (u : PairOK f g) (w : PairOK h j) (hp : p ∈ K)
    (l : Act p f f') (r : Act p g g') (s : Act p h h') (t : Act p j j') (y : Edge K v h' j') :
        Edge K v f' g' := by
  have m := cpmem hp (e.join e')
  rw [cpm, cp, cp, transport u l r, transport w s t] at m
  exact y.rel m

set_option maxHeartbeats 1000000 in
-- Allow for finite checks over pairs of rows and powers of the rotation.
lemma rowedges (hv : Rows v) (hr : rot v ∈ K)
    (ht : tri v ∈ K) : ∀ {i j : I}, i ≠ j → Edge K v (v i) (v j) := by
  have step (i : I) (e : Edge K v (v i) (v (up i))) : Edge K v (v (up i)) (v (up (up i))) := by
    have r : ∀ i : I, ∃ n : Fin 13,
        up^[n.val] 12 = i ∧ up^[n.val] 0 = up i ∧ up^[n.val] 1 = up (up i) := by decide
    obtain ⟨n, x, y, z⟩ := r i
    have m := cpmem (K.pow_mem hr n.val) ht
    rw [tri, A, cpm, cp, cp,
      transport (hv.ok (by decide)) (iterAct v up (ra hv) _ 1) (iterAct v up (ra hv) _ 12),
      transport (hv.ok (by decide)) (iterAct v up (ra hv) _ 12) (iterAct v up (ra hv) _ 0),
      x, y, z] at m
    have a := hv.ok (show i ≠ up i from (by decide : ∀ i, i ≠ up i) i)
    have b := hv.ok (show up (up i) ≠ i from (by decide : ∀ i, up (up i) ≠ i) i)
    have c := hv.ok (show up (up i) ≠ up i from (by decide : ∀ i, up (up i) ≠ up i) i)
    exact ((e.rel m).chain e b a c.2.2).rev c
  have adj : ∀ i : I, Edge K v (v i) (v (up i)) := by
    have e : Edge K v (v 0) (v 1) := by unfold Edge T; rw [ss]; exact K.one_mem
    have r : ∀ n : ℕ, Edge K v (v (up^[n] 0)) (v (up (up^[n] 0))) := by
      intro n; induction n with
      | zero => exact e
      | succ n ih => rw [iterate_succ_apply']; exact step _ ih
    intro i; have m := r i.val
    rw [show up^[i.val] 0 = i from (by decide : ∀ i : I, up^[i.val] 0 = i) i] at m; exact m
  have reach (i : I) (n : ℕ) : i ≠ up^[n] i → Edge K v (v i) (v (up^[n] i)) := by
    induction n with
    | zero => exact fun h => (h rfl).elim
    | succ n ih =>
      rw [iterate_succ_apply']; intro h
      by_cases k : i = up^[n] i
      · rw [← k]; exact adj i
      exact (ih k).chain (adj _) (hv.ok k) (hv.ok ((by decide : ∀ i, i ≠ up i) _)) (hv.2 _ _ h)
  intro i j h
  obtain ⟨n, e⟩ := (by decide : ∀ i j : I, ∃ n : Fin 13, up^[n.val] i = j) i j
  subst j; exact reach _ _ h

def AllRows (K : Subgroup E) (v : I → C) := ∀ {i j : I}, i ≠ j → Edge K v (v i) (v j)

set_option maxHeartbeats 1000000 in
-- Allow for the calculations on iterated rotations of thirteen rows.
lemma descEdge (hv : Rows v) (hr : rot v ∈ K) (hj : J v ∈ K) (rows : AllRows K v)
    (hf : Addr f) (i j : I) (ne : i ≠ j) : Edge K v (v i ∘ f) (v j) := by
  have build {c t : C} (hc : Injective c) (ht : Addr t) (k : I) (hk : k ≠ 9)
      (a : Act (J v) (v k) (v 5 ∘ c))
      (e : Edge K v (v k ∘ t) (v 9)) (i j : I) (ne : i ≠ j) : Edge K v (v i ∘ (c ∘ t)) (v j) := by
    obtain ⟨n, r⟩ := (by decide : ∀ i : I, ∃ n : Fin 13, up^[n.val] 5 = i) i
    have m := iterAct v up (ra hv) n.val
    have a5 : Act (rot v ^ n.val) (v 5) (v i) := by rw [← r]; exact m 5
    have ax := (a.down t).comp (a5.down (c ∘ t))
    let l := up^[n.val] 9
    have eq : i ≠ l := by rw [← r]; exact (by decide : ∀ n : Fin 13, up^[n.val] 5 ≠ up^[n.val] 9) n
    have a9 := (fixAct (jf v) (dc hv (i := 9) (by decide))).comp (m 9)
    have a10 := (fixAct (jf v) (dc hv (i := 10) (by decide))).comp (m 10)
    have a11 := (fixAct (jf v) (dc hv (i := 11) (by decide))).comp (m 11)
    have ec : Edge K v (v i ∘ (c ∘ t)) (v l) := e.move (rows (show (10 : I) ≠ 11 by decide))
      ((hv.ok hk).restrict ht.inj injective_id) (hv.ok (by decide))
      (K.mul_mem (K.pow_mem hr n.val) hj)
      ax a9 a10 a11 (rows ((by decide : ∀ n : Fin 13, up^[n.val] 10 ≠ up^[n.val] 11) n))
    by_cases d : l = j
    · rw [← d]; exact ec
    exact ec.chain (rows d) ((hv.ok eq).restrict (hc.comp ht.inj) injective_id) (hv.ok d)
        ((hv.2 _ _ ne).mono_left (sub ..))
  induction hf generalizing i j with
  | root => exact rows ne
  | left h ih =>
    have a : Act (J v) (v 3) (v 5 ∘ L) :=
      (fixAct (yf v) (db hv (by decide))).comp (zigl hv (by decide) (by decide))
    exact build Li h 3 (by decide) a (ih 3 9 (by decide)) i j ne
  | right h ih =>
    have a : Act (J v) (v 7) (v 5 ∘ R) :=
      (fixAct (yf v) (db hv (by decide))).comp (zigr hv (by decide) (by decide) (by decide))
    exact build Ri h 7 (by decide) a (ih 7 9 (by decide)) i j ne

lemma splitSwap (ok : PairOK f g) : sw f g = sw (f ∘ L) (g ∘ L) * sw (f ∘ R) (g ∘ R) := by
  have l := ok.restrict Li Li
  have r := ok.restrict Ri Ri
  have d := dmap ok.1 LR
  have e := dmap ok.2.1 LR
  have u := (ok.restrict Li Ri).2.2
  have t := (ok.restrict Ri Li).2.2
  symm; apply uniq ok
  · intro x; rcases halves x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ((so d u).comp (sl l)) y
    · exact ((sl r).comp (so u.symm e.symm)) y
  · intro x; rcases halves x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ((so t.symm e).comp (sr l)) y
    · exact ((sr r).comp (so d.symm t)) y
  exact (ff ((sub ..).trans subset_union_left) ((sub ..).trans subset_union_right)).mul
    (ff ((sub ..).trans subset_union_left) ((sub ..).trans subset_union_right))

lemma atomSwap (hv : Rows v) (hr : rot v ∈ K) (hj : J v ∈ K) (ht : tri v ∈ K)
    (i j : I) (hf : Addr f) (hg : Addr g) (ok : PairOK (v i ∘ f) (v j ∘ g)) :
    sw (v i ∘ f) (v j ∘ g) ∈ K := by
  have rows : AllRows K v := rowedges hv hr ht
  obtain ⟨k, ki, kj⟩ := (by decide : ∀ i j : I, ∃ k : I, i ≠ k ∧ j ≠ k) i j
  have go {s t : C} (hs : Addr s) (ht : Addr t) (d : D (v i ∘ s) (v j ∘ t)) :
      Edge K v (v i ∘ s) (v j ∘ t) := by
    have m : PairOK (v j ∘ t) (v k) := (hv.ok kj).restrict ht.inj injective_id
    exact (descEdge hv hr hj rows hs i k ki).chain ((descEdge hv hr hj rows ht j k kj).rev m)
      ((hv.ok ki).restrict hs.inj injective_id) m.symm d
  rw [splitSwap ok]
  exact (go (hf.comp (.left .root)) (hg.comp (.left .root)) (ok.restrict Li Li).2.2).join
    (go (hf.comp (.right .root)) (hg.comp (.right .root)) (ok.restrict Ri Ri).2.2)

/- Finite binary refinements of charts -/

variable {P₁ P₂ : C → Prop}

def Stable (P₁ : C → Prop) := ∀ ⦃f g⦄, P₁ f → Addr g → P₁ (f ∘ g)

lemma Tree.mono (t : Tree P₁ f) (h : ∀ ⦃f⦄, P₁ f → P₂ f) : Tree P₂ f := by
  induction t with
  | leaf a => exact .leaf (h a)
  | node _ _ a b => exact .node a b

lemma Tree.bind (t : Tree P₁ f) (h : ∀ ⦃f⦄, P₁ f → Tree P₂ f) : Tree P₂ f := by
  induction t with
  | leaf a => exact h a
  | node _ _ a b => exact .node a b

lemma Tree.map (t : Tree P₁ f) (g : C) (h : ∀ ⦃f⦄, P₁ f → P₂ (g ∘ f)) : Tree P₂ (g ∘ f) := by
  induction t with
  | leaf a => exact .leaf (h a)
  | node _ _ a b => exact .node a b

lemma Tree.down (t : Tree P₁ f) (s : Stable P₁) (a : Addr g) : Tree P₁ (f ∘ g) := by
  induction a generalizing f with
  | root => exact t
  | left _ ih =>
    apply ih (f := f ∘ L)
    cases t with
    | leaf e => exact .leaf (s e (.left .root))
    | node l _ => exact l
  | right _ ih =>
    apply ih (f := f ∘ R)
    cases t with
    | leaf e => exact .leaf (s e (.right .root))
    | node _ r => exact r

lemma regdown (r : Reg f) (a : Addr g) : Reg (f ∘ g) := r.down (fun _ _ h e => h.comp e) a

lemma Tree.meet (t : Tree P₁ f) (u : Tree P₂ f) (s : Stable P₁) (r : Stable P₂) :
    Tree (fun x => P₁ x ∧ P₂ x) f := by
  induction t with
  | leaf a =>
    induction u with
    | leaf b => exact .leaf ⟨a, b⟩
    | node _ _ l k => exact .node (l (s a (.left .root))) (k (s a (.right .root)))
  | node _ _ l k => exact .node (l (u.down r (.left .root))) (k (u.down r (.right .root)))

lemma regcomp (a : Reg f) (b : Reg g) : Reg (f ∘ g) := by
  induction b with
  | leaf h => exact regdown a h
  | node _ _ l r => exact .node l r

def Cut (g f : C) := D f g ∨ ∃ i, Addr i ∧ f = g ∘ i

lemma cutStable (g : C) : Stable (Cut g) := by
  rintro f h (d | ⟨i, e, rfl⟩) a
  · exact .inl (d.mono_left (sub ..))
  · exact .inr ⟨_, e.comp a, rfl⟩

lemma atomCut (a : Addr g) : Tree (Cut g) id := by
  induction a with
  | root => exact .leaf (.inr ⟨_, .root, rfl⟩)
  | @left g _ ih =>
    refine .node (ih.map L ?_) (.leaf (.inl (LR.symm.mono_right (sub ..))))
    rintro f (d | ⟨i, e, rfl⟩)
    · exact .inl (dmap Li d)
    · exact .inr ⟨_, e, rfl⟩
  | @right g _ ih =>
    refine .node (.leaf (.inl (LR.mono_right (sub ..)))) (ih.map R ?_)
    rintro f (d | ⟨i, e, rfl⟩)
    · exact .inl (dmap Ri d)
    · exact .inr ⟨_, e, rfl⟩

lemma halvesRange (f : C) : range f = range (f ∘ L) ∪ range (f ∘ R) := by
  refine Subset.antisymm ?_ (union_subset (sub ..) (sub ..))
  rintro _ ⟨x, rfl⟩; rcases halves x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

lemma cutRoot (h : Reg g) : Tree (Cut g) id := by
  induction h with
  | leaf a => exact atomCut a
  | @node g _ _ l r =>
    apply (l.meet r (cutStable _) (cutStable _)).mono
    rintro f ⟨d | ⟨i, e, rfl⟩, u | ⟨j, b, eq⟩⟩
    · exact .inl (by unfold D; rw [halvesRange g]; exact disjoint_union_right.mpr ⟨d, u⟩)
    · exact .inr ⟨_, .right b, eq⟩
    · exact .inr ⟨_, .left e, rfl⟩
    · exact .inr ⟨_, .left e, rfl⟩

lemma regCut (a : Reg f) (b : Reg g) : Tree (Cut g) f :=
  a.bind fun _ i => (cutRoot b).down (cutStable _) i

lemma refineCut (a : Reg f) (b : Reg g) (c : Reg h) : Tree (fun x => Reg x ∧ Cut g x ∧ Cut h x) f :=
  (Tree.leaf a).meet ((regCut a b).meet (regCut a c) (cutStable _) (cutStable _))
    (fun _ _ e u => regdown e u) (fun _ _ e u => ⟨cutStable _ e.1 u, cutStable _ e.2 u⟩)

lemma swreg (a : Reg f) (b : Reg g) (e : PairOK f g) (c : Reg h) : Reg (sw f g ∘ h) := by
  have r := refineCut c a b
  have m : Tree Reg (sw f g ∘ h) := by
    apply r.map; rintro x ⟨u, v, w⟩
    rcases v with d | ⟨i, o, rfl⟩
    · rcases w with t | ⟨i, o, rfl⟩
      · rw [(so d t).eq]; exact u
      · rw [((sr e).down i).eq]; exact regdown a o
    rw [((sl e).down i).eq]; exact regdown b o
  exact m.bind fun _ z => z

lemma vreg (a : p ∈ V) (b : Reg f) : Reg (p ∘ f) := by
  suffices (∀ f, Reg f → Reg (p ∘ f)) ∧ ∀ f, Reg f → Reg ((p⁻¹ : E) ∘ f) from this.1 _ b
  induction a using Subgroup.closure_induction with
  | mem x h =>
    obtain ⟨u, w, r, s, t, rfl⟩ := h; rw [si]; exact ⟨fun _ => swreg r s t, fun _ => swreg r s t⟩
  | one => rw [inv_one]; exact ⟨fun _ h => h, fun _ h => h⟩
  | mul x y _ _ l r =>
    rw [mul_inv_rev]
    exact ⟨fun _ h => l.1 _ (r.1 _ h), fun _ h => r.2 _ (l.2 _ h)⟩
  | inv x _ h => rw [inv_inv]; exact h.symm

lemma allCuts {ι : Type} (s : List ι) (r : ι → C) (hr : ∀ i, Reg (r i)) (a : Reg f) :
    Tree (fun g => ∀ i ∈ s, Cut (r i) g) f := by
  induction s with
  | nil => exact .leaf (by simp)
  | cons i t ih =>
    apply ((regCut a (hr i)).meet ih (cutStable _) (fun _ _ h e j b => cutStable _ (h j b) e)).mono
    rintro g ⟨u, v⟩ j e
    rcases List.mem_cons.mp e with rfl | b
    · exact u
    · exact v _ b

lemma Tree.limit (a : Tree P₁ f) {s : Set X} (h : range f ⊆ s) :
    Tree (fun g => P₁ g ∧ range g ⊆ s) f := by
  induction a with
  | leaf e => exact .leaf ⟨e, h⟩
  | node _ _ l r => exact .node (l ((sub ..).trans h)) (r ((sub ..).trans h))

lemma treeSwap (a : Tree P₁ f) (b : Tree P₁ g) (d : PairOK f g) (s : Stable P₁)
    (e : ∀ ⦃x y⦄, P₁ x → P₁ y → PairOK x y → sw x y ∈ K) : sw f g ∈ K := by
  induction a generalizing g with
  | @leaf f m =>
    induction b generalizing f with
    | leaf n => exact e m n d
    | node _ _ l r =>
      rw [splitSwap d]
      exact K.mul_mem (l (s m (.left .root)) (d.restrict Li Li))
        (r (s m (.right .root)) (d.restrict Ri Ri))
  | node _ _ l r =>
    rw [splitSwap d]
    exact K.mul_mem (l (b.down s (.left .root)) (d.restrict Li Li))
      (r (b.down s (.right .root)) (d.restrict Ri Ri))

lemma localGen (hv : Rows v) (hr : rot v ∈ K) (hj : J v ∈ K) (ht : tri v ∈ K) :
    Full K (area v) := by
  let p := fun x : C => ∃ i u, Addr u ∧ x = v i ∘ u
  have t {f : C} (a : Reg f) (b : range f ⊆ area v) : Tree p f := by
    apply ((allCuts (List.finRange 13) v (fun i => (hv.1 i).1) a).limit b).mono
    rintro x ⟨c, h⟩
    obtain ⟨i, j, m⟩ := casesArea (h (mem_range_self 0))
    rcases c i (List.mem_finRange i) with d | u
    · exact (apart d 0 j m).elim
    exact ⟨_, u⟩
  intro f g a b d l r
  apply treeSwap (t a l) (t b r) d
  · rintro x y ⟨i, u, c, rfl⟩ k; exact ⟨i, _, c.comp k, rfl⟩
  rintro x y ⟨i, u, c, rfl⟩ ⟨j, w, e, rfl⟩ ok; exact atomSwap hv hr hj ht i j c e ok

/- Regions admitting finite refinements -/

def Pure (s : Set X) (f : C) := range f ⊆ s ∨ Disjoint (range f) s

def Nice (s : Set X) := ∀ ⦃f⦄, Reg f → Tree (Pure s) f

variable {s t : Set X}

lemma pureStable (s : Set X) : Stable (Pure s) := by
  rintro f g (h | h) _
  · exact .inl ((sub ..).trans h)
  · exact .inr (h.mono_left (sub ..))

lemma regNice (a : Reg f) : Nice (range f) := by
  intro g b; apply (regCut b a).mono
  rintro x (d | ⟨i, h, rfl⟩)
  · exact .inr d
  · exact .inl (sub ..)

lemma Nice.union (a : Nice s) (b : Nice t) : Nice (s ∪ t) := by
  intro x h; apply ((a h).meet (b h) (pureStable _) (pureStable _)).mono
  rintro g ⟨l | l, r | r⟩
  · exact .inl (l.trans subset_union_left)
  · exact .inl (l.trans subset_union_left)
  · exact .inl (r.trans subset_union_right)
  · exact .inr (disjoint_union_right.mpr ⟨l, r⟩)

lemma Nice.compl (a : Nice s) : Nice sᶜ := by
  intro x h; apply (a h).mono
  rintro g (l | l)
  · exact .inr (disjoint_compl_right.mono_left l)
  · exact .inl (fun _ e => disjoint_left.mp l e)

lemma Nice.inter (a : Nice s) (b : Nice t) : Nice (s ∩ t) := by
  simpa only [compl_union, compl_compl] using (a.compl.union b.compl).compl

lemma areaNice (hv : Rows v) : Nice (area v) := by
  intro f h; apply (allCuts (List.finRange 13) v (fun i => (hv.1 i).1) h).mono
  intro g b; by_cases d : Disjoint (range g) (area v)
  · exact .inr d
  obtain ⟨x, ⟨y, rfl⟩, u⟩ := not_disjoint_iff.mp d
  obtain ⟨i, j, e⟩ := casesArea u
  rcases b i (List.mem_finRange i) with z | ⟨k, _, rfl⟩
  · exact (apart z _ _ e).elim
  exact .inl ((sub ..).trans (into ..))

lemma Nice.image (a : Nice s) (hp : p ∈ V) : Nice (p '' s) := by
  intro f h
  have b := a (vreg (V.inv_mem hp) h)
  have z : p ∘ ((p⁻¹ : E) ∘ f) = f := by funext x; simp
  rw [← z]; apply b.map
  rintro g (l | l)
  · left; rw [range_comp]; exact image_mono l
  · right; rw [range_comp]; apply disjoint_left.mpr
    rintro _ ⟨x, u, rfl⟩ ⟨y, t, e⟩; exact disjoint_left.mp l u (p.injective e ▸ t)

lemma Nice.pre (a : Nice s) (hp : p ∈ V) : Nice (p ⁻¹' s) := by
  have e : p ⁻¹' s = (p⁻¹ : E) '' s := by
    ext x; constructor
    · intro h; exact ⟨_, h, back p x⟩
    · rintro ⟨y, h, rfl⟩; change p (p⁻¹ y) ∈ s; rwa [forth]
  rw [e]; exact a.image (V.inv_mem hp)

def fork (f g : C) (x : X) := if x % 2 = 0 then f (x / 2) else g (x / 2)

lemma forkL (f g) : fork f g ∘ L = f := by
  funext x; simp [fork, L]

lemma forkR (f g) : fork f g ∘ R = g := by
  funext x
  change fork f g (2 * x + 1) = _
  unfold fork
  rw [ite_eq_right (by omega), show (2 * x + 1) / 2 = x by omega]

lemma regfork (a : Reg f) (b : Reg g) : Reg (fork f g) := .node (by rwa [forkL]) (by rwa [forkR])

lemma forkRange (f g) : range (fork f g) = range f ∪ range g := by
  rw [halvesRange (fork f g), forkL, forkR]

lemma forkInj (a : PairOK f g) : Injective (fork f g) := by
  intro x y
  rcases halves x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases halves y with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [← comp_apply (f := fork f g), forkL, forkR]
  · exact fun e => congrArg _ (a.1 e)
  · exact fun e => (apart a.2.2 i j e).elim
  · exact fun e => (apart a.2.2 j i e.symm).elim
  · exact fun e => congrArg _ (a.2.1 e)

def Code (s : Set X) := ∃ f, Reg f ∧ Injective f ∧ range f = s

lemma Code.plus (a : Code s) (b : Code t) (d : Disjoint s t) : Code (s ∪ t) := by
  obtain ⟨f, u, i, rfl⟩ := a; obtain ⟨g, w, j, rfl⟩ := b
  exact ⟨_, regfork u w, forkInj ⟨i, j, d⟩, forkRange ..⟩

lemma Nice.code (a : Nice s) (n : s.Nonempty) : Code s := by
  have h {f : C} (t : Tree (Pure s) f) (r : Reg f) (i : Injective f) :
      (s ∩ range f).Nonempty → Code (s ∩ range f) := by
    induction t with
    | leaf b =>
      intro e; rcases b with l | l
      · exact ⟨_, r, i, (inter_eq_right.mpr l).symm⟩
      obtain ⟨x, u, v⟩ := e; exact (disjoint_left.mp l v u).elim
    | @node f _ _ l u =>
      rw [halvesRange f, inter_union_distrib_left]
      have b := l (regL r) (i.comp Li)
      have c := u (regR r) (i.comp Ri)
      intro e
      by_cases y : (s ∩ range (f ∘ L)).Nonempty
      · by_cases z : (s ∩ range (f ∘ R)).Nonempty
        · exact (b y).plus (c z) ((dmap i LR).mono inter_subset_right inter_subset_right)
        rw [not_nonempty_iff_eq_empty.mp z, union_empty]; exact b y
      rw [not_nonempty_iff_eq_empty.mp y, empty_union] at e ⊢; exact c e
  have u := h (a (.leaf .root)) (.leaf .root) injective_id
  rw [range_id, inter_univ] at u; exact u n

/- Local generation on overlapping regions -/

lemma Full.mono (a : Full K s) (e : t ⊆ s) : Full K t := by
  intro f g h b d u r; exact a h b d (u.trans e) (r.trans e)

lemma Full.image (a : Full K s) (hp : p ∈ K) (hv : p ∈ V) : Full K (p '' s) := by
  intro f g l r d u w
  have h {f : C} (b : range f ⊆ p '' s) : range ((p⁻¹ : E) ∘ f) ⊆ s := by
    rintro _ ⟨i, rfl⟩; obtain ⟨x, h, e⟩ := b (mem_range_self i)
    rw [comp_apply, ← e, back]; exact h
  have m := a (vreg (V.inv_mem hv) l) (vreg (V.inv_mem hv) r)
    (d.map (p⁻¹ : E).injective) (h u) (h w)
  rw [← conj d] at m; change cp p⁻¹ (sw f g) ∈ K at m
  have z := cpmem hp m; rwa [cpback] at z

lemma viaSwap (u : PairOK f g) (v : PairOK f h) (w : PairOK g h)
    (l : sw f h ∈ K) (r : sw g h ∈ K) : sw f g ∈ K := by
  have t := cpmem r l
  rw [cp, transport v (so u.2.2 v.2.2) (sr w)] at t; exact t

lemma Full.union (a : Full K s) (b : Full K t) (u : Nice s) (w : Nice t) (n : (s ∩ t).Nonempty) :
    Full K (s ∪ t) := by
  obtain ⟨z, rz, iz, ez⟩ := (u.inter w).code n
  let P := fun x => (Reg x ∧ range x ⊆ s ∪ t) ∧ Pure s x ∧ Pure t x
  have tree {f : C} (h : Reg f) (r : range f ⊆ s ∪ t) : Tree P f := by
    apply (Tree.leaf (p := fun x => Reg x ∧ range x ⊆ s ∪ t) (f := f) ⟨h, r⟩).meet
      ((u h).meet (w h) (pureStable _) (pureStable _))
    · exact fun _ _ e j => ⟨regdown e.1 j, (sub ..).trans e.2⟩
    exact fun _ _ e j => ⟨pureStable _ e.1 j, pureStable _ e.2 j⟩
  have bridge' {x y : C} (rx : Reg x) (ry : Reg y) (d : PairOK x y)
      (l : range x ⊆ s) (m : range y ⊆ t)
      (i : Disjoint (range x) t) (j : Disjoint (range y) s) : sw x y ∈ K := by
    have xz : PairOK x z := ⟨d.1, iz, i.mono_right (by rw [ez]; exact inter_subset_right)⟩
    have yz : PairOK y z := ⟨d.2.1, iz, j.mono_right (by rw [ez]; exact inter_subset_left)⟩
    exact viaSwap d xz yz (a rx rz xz l (by rw [ez]; exact inter_subset_left))
      (b ry rz yz m (by rw [ez]; exact inter_subset_right))
  have sub' {x : C} (r : range x ⊆ s ∪ t) (d : Disjoint (range x) s) : range x ⊆ t := fun _ h =>
      (r h).resolve_left (disjoint_left.mp d h)
  intro f g h i d l r
  apply treeSwap (tree h l) (tree i r) d
  · exact fun _ _ e j => ⟨⟨regdown e.1.1 j, (sub ..).trans e.1.2⟩, pureStable _ e.2.1 j,
      pureStable _ e.2.2 j⟩
  rintro x y ⟨⟨rx, ux⟩, sx, tx⟩ ⟨⟨ry, uy⟩, sy, ty⟩ ok
  rcases sx with m | m <;> rcases sy with p | p
  · exact a rx ry ok m p
  · rcases tx with q | q
    · exact b rx ry ok q (sub' uy p)
    exact bridge' rx ry ok m (sub' uy p) q p
  · rcases ty with q | q
    · exact b rx ry ok (sub' ux m) q
    rw [sc ok]; exact bridge' ry rx ok.symm p (sub' ux m) q m
  · exact b rx ry ok (sub' ux m) (sub' uy p)

lemma Full.pre (a : Full K s) (hp : p ∈ K) (hv : p ∈ V) : Full K (p ⁻¹' s) := by
  apply (a.image (K.inv_mem hp) (V.inv_mem hv)).mono
  exact fun x h => ⟨_, h, back p x⟩

lemma propagate (ha : a ∈ V) (ak : a ∈ K) (ns : Nice s) (nt : Nice t)
    (e : (t ∩ a '' t).Nonempty) (cover : t = (s ∪ a ⁻¹' s ∪ a '' s ∪ a ⁻¹' (a ⁻¹' s))ᶜ)
    (m : Full K (s ∪ t)) : V ≤ K := by
  have n := ns.union nt
  obtain ⟨x, xt, y, yt, rfl⟩ := e
  have h : Full K (s ∪ t ∪ a '' (s ∪ t)) :=
    m.union (m.image ak ha) n (n.image ha) ⟨_, .inr xt, _, .inr yt, rfl⟩
  have i := m.union (m.pre ak ha) n (n.pre ha) ⟨y, .inr yt, show a y ∈ s ∪ t from .inr xt⟩
  have j := i.union (i.pre ak ha) (n.union (n.pre ha)) ((n.union (n.pre ha)).pre ha)
    ⟨y, .inl (.inr yt), show a y ∈ s ∪ t ∪ a ⁻¹' (s ∪ t) from .inl (.inr xt)⟩
  have k := h.union j (n.union (n.image ha))
    ((n.union (n.pre ha)).union ((n.union (n.pre ha)).pre ha))
    ⟨y, .inl (.inr yt), .inl (.inl (.inr yt))⟩
  have f : Full K univ := by
    apply k.mono; intro z _
    by_cases l : z ∈ t
    · exact .inl (.inl (.inr l))
    rw [cover, mem_compl_iff, not_not] at l
    rcases l with ((r | r) | ⟨w, r, rfl⟩) | r
    · exact .inl (.inl (.inl r))
    · exact .inr (.inl (.inr (show a z ∈ s ∪ t from .inl r)))
    · exact .inl (.inr ⟨_, .inl r, rfl⟩)
    · exact .inr (.inr (show a z ∈ s ∪ t ∪ a ⁻¹' (s ∪ t) from .inr
        (show a (a z) ∈ s ∪ t from .inl r)))
  apply (Subgroup.closure_le K).mpr
  rintro _ ⟨u, w, r, t, ok, rfl⟩; exact f r t ok (subset_univ _) (subset_univ _)

lemma isolate (hv : Rows v) (hb : Reg b) (hi : Injective b)
    (hu : Disjoint (area v) (a ⁻¹' area v)) (hw : Disjoint (area v) (a '' area v))
    (huw : Disjoint (a ⁻¹' area v) (a '' area v))
    (hB : range b = (area v ∪ a ⁻¹' area v ∪ a '' area v ∪ a ⁻¹' (a ⁻¹' area v))ᶜ)
    (hB' : (range b ∩ a '' range b).Nonempty) (ha : a ∈ V) :
    ∃ g ∈ V, (g * a * g⁻¹ * a⁻¹ : E) ∘ v 1 = b ∧ V ≤ Subgroup.closure {a, g * a * g⁻¹} := by
  obtain ⟨g, hg, m, s, d⟩ := genPair hv hb hi hu hw huw hB ha
  refine ⟨g, hg, m.eq, ?_⟩
  let K := Subgroup.closure ({a, g * a * g⁻¹} : Set E)
  have ak : a ∈ K := Subgroup.subset_closure (by simp)
  have ck : g * a * g⁻¹ ∈ K := Subgroup.subset_closure (by simp)
  have dk := K.mul_mem ck (K.inv_mem ak)
  have dv := V.mul_mem (cpmem hg ha) (V.inv_mem ha)
  obtain ⟨p, j, t⟩ := d K ak dk
  have loc := localGen hv p j t
  have na := areaNice hv
  have df := loc.image dk dv
  have e := loc.union df na (na.image dv)
    ⟨v 1 0, into v 1 (mem_range_self _), v 0 0, into v 0 (mem_range_self _), s 0⟩
  apply propagate ha ak na (regNice hb) hB' hB
  apply e.mono; apply union_subset_union_right
  rw [← m.image]; exact image_mono (into ..)

/- A region disjoint from its first two translates -/

lemma separate (x y : X) (hne : x ≠ y) : ∃ f, Addr f ∧ x ∈ range f ∧ y ∉ range f := by
  induction hsum : x + y using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    rcases halves x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases halves y with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have e : i + j < n := by unfold L at *; omega
      obtain ⟨f, h, ⟨z, k⟩, u⟩ := ih _ e i j (fun b => hne (congrArg L b)) rfl
      exact ⟨_, .left h, ⟨z, congrArg L k⟩, fun ⟨w, r⟩ => u ⟨w, Li r⟩⟩
    · exact ⟨_, .left .root, ⟨i, rfl⟩, disjoint_right.mp LR (mem_range_self j)⟩
    · exact ⟨_, .right .root, ⟨i, rfl⟩, disjoint_left.mp LR (mem_range_self j)⟩
    · have e : i + j < n := by unfold R at *; omega
      obtain ⟨f, h, ⟨z, k⟩, u⟩ := ih _ e i j (fun b => hne (congrArg R b)) rfl
      exact ⟨_, .right h, ⟨z, congrArg R k⟩, fun ⟨w, r⟩ => u ⟨w, Ri r⟩⟩

def ray : ℕ → C
  | 0 => R
  | n + 1 => L ∘ ray n

lemma rayAddr (n) : Addr (ray n) := by
  induction n with
  | zero => exact .right .root
  | succ _ ih => exact .left ih

lemma rayD {i j} (e : i ≠ j) : D (ray i) (ray j) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact (e rfl).elim
    | succ j => exact LR.symm.mono_right (sub ..)
  | succ i ih =>
    cases j with
    | zero => exact LR.mono_left (sub ..)
    | succ j => exact dmap Li (ih (fun r => e (congrArg Nat.succ r)))

lemma tower (ha : a ∈ V) (hne : a * a ≠ 1) :
    ∃ s : Set X, Nice s ∧ s.Nonempty ∧ (∀ x ∈ s, a x ∉ s) ∧ ∀ x ∈ s, a (a x) ∉ s := by
  have h : ∃ x, a (a x) ≠ x := by
    by_contra b; apply hne; ext x; exact not_not.mp (fun e => b ⟨x, e⟩)
  obtain ⟨x, hx⟩ := h
  have d : x ≠ a x := by intro e; apply hx; rw [← e, ← e]
  obtain ⟨f, r, hf, l⟩ := separate x (a x) d
  obtain ⟨g, t, hg, m⟩ := separate x (a (a x)) hx.symm
  let s := range f ∩ range g
  have n : Nice s := (regNice (.leaf r)).inter (regNice (.leaf t))
  refine ⟨s ∩ (a ⁻¹' s)ᶜ ∩ (a ⁻¹' (a ⁻¹' s))ᶜ, (n.inter (n.pre ha).compl).inter
      ((n.pre ha).pre ha).compl,
    ⟨x, ⟨⟨hf, hg⟩, fun h => l h.1⟩, fun h => m h.2⟩, ?_, ?_⟩
  · exact fun _ h b => h.1.2 b.1.1
  exact fun _ h b => h.2 b.1.1

lemma smallArea (ns : Nice s) (n : s.Nonempty) :
    ∃ v, Rows v ∧ area v ⊆ s ∧ ∃ x ∈ s, x ∉ area v := by
  obtain ⟨f, r, i, rfl⟩ := ns.code n
  let v := fun j : I => f ∘ ray j.val
  have hv : Rows v := ⟨fun j => ⟨regdown r (rayAddr _), i.comp (rayAddr _).inj⟩,
    fun j k d => dmap i (rayD (fun h => d (Fin.ext h)))⟩
  refine ⟨v, hv, iUnion_subset fun _ => sub .., f (ray 13 0), mem_range_self _, ?_⟩
  intro h; obtain ⟨j, y, e⟩ := casesArea h
  exact apart (rayD (show 13 ≠ j.val from (Nat.ne_of_lt j.isLt).symm)) 0 y (i e)

def rest (a : E) (s : Set X) := (s ∪ a ⁻¹' s ∪ a '' s ∪ a ⁻¹' (a ⁻¹' s))ᶜ

lemma window (ha : a ∈ V) (hne : a * a ≠ 1) : ∃ v, Rows v ∧
    Disjoint (area v) (a ⁻¹' area v) ∧ Disjoint (area v) (a '' area v) ∧
    Disjoint (a ⁻¹' area v) (a '' area v) ∧ Nice (rest a (area v)) ∧
    (rest a (area v) ∩ a '' rest a (area v)).Nonempty := by
  obtain ⟨s, ns, n, h, j⟩ := tower ha hne
  obtain ⟨v, hv, m, x, xs, xv⟩ := smallArea ns n
  have nv := areaNice hv
  refine ⟨v, hv, disjoint_left.mpr (fun _ l r => h _ (m l) (m r)), ?_, ?_,
    (((nv.union (nv.pre ha)).union (nv.image ha)).union ((nv.pre ha).pre ha)).compl, ?_⟩
  · apply disjoint_left.mpr; rintro _ l ⟨y, r, rfl⟩; exact h y (m r) (m l)
  · apply disjoint_left.mpr; rintro _ l ⟨y, r, rfl⟩; exact j y (m r) (m l)
  have prev : a⁻¹ x ∉ s := fun r => h _ r (by rwa [forth])
  refine ⟨x, ?_, a⁻¹ x, ?_, forth a x⟩
  · rintro (((e | e) | ⟨y, r, e⟩) | e)
    · exact xv e
    · exact h _ xs (m e)
    · exact h _ (m r) (e.symm ▸ xs)
    · exact j _ xs (m e)
  · rintro (((e | e) | ⟨y, r, e⟩) | e)
    · exact prev (m e)
    · change a (a⁻¹ x) ∈ area v at e; rw [forth] at e; exact xv e
    · exact j _ (m r) (by rw [e, forth]; exact xs)
    · change a (a (a⁻¹ x)) ∈ area v at e; rw [forth] at e; exact h _ xs (m e)

/- Finite and infinite orders, and distinct generating conjugates -/

def stretch : E := sw L R * sw L (R ∘ L)

lemma lr : PairOK L R := ⟨Li, Ri, LR⟩

lemma ll : PairOK L (R ∘ L) := lr.restrict injective_id Li

lemma stretchV : stretch ∈ V := V.mul_mem (vm (.leaf (.left .root)) (.leaf (.right .root)) lr)
  (vm (.leaf (.left .root)) (.leaf (.right (.left .root))) ll)

lemma stretchAct : Act stretch L (L ∘ L) := (sl ll).comp ((sr lr).down L)

lemma stretchInj : Injective (fun n : ℕ => stretch ^ n) := by
  have e (n : ℕ) : (stretch ^ n) (L 1) = L (2 ^ n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, ih, stretchAct, pow_succ', comp_apply]; rfl
  intro i j h
  have m := e i; change stretch ^ i = stretch ^ j at h; rw [h, e] at m
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) (Li m.symm)

lemma many (a : E) (ha : a ∈ V) (hne : a * a ≠ 1) :
    {c : E | ∃ g ∈ V, c = g * a * g⁻¹ ∧ V ≤ Subgroup.closure {a, c}}.Infinite := by
  obtain ⟨v, hv, hu, hw, huw, n, e⟩ := window ha hne
  obtain ⟨f, r, i, hf⟩ := n.code (e.mono inter_subset_left)
  have ex (k : ℕ) : ∃ g ∈ V, (g * a * g⁻¹ * a⁻¹ : E) ∘ v 1 = f ∘ ⇑(stretch ^ k) ∧
      V ≤ Subgroup.closure {a, g * a * g⁻¹} := by
    have b : Reg ⇑(stretch ^ k) := vreg (V.pow_mem stretchV k) (show Reg id from .leaf .root)
    have eq : range (f ∘ ⇑(stretch ^ k)) = rest a (area v) := by
      rw [range_comp, (stretch ^ k).surjective.range_eq, image_univ, hf]
    apply isolate hv (regcomp r b) (i.comp (stretch ^ k).injective) hu hw huw eq _ ha
    rw [eq]; exact e
  choose g hg h using ex
  let c := fun k => g k * a * (g k)⁻¹
  have ci : Injective c := by
    intro j k z
    have e' : f ∘ ⇑(stretch ^ j) = f ∘ ⇑(stretch ^ k) := by
      rw [← (h j).1, ← (h k).1, show g j * a * (g j)⁻¹ = g k * a * (g k)⁻¹ from z]
    apply stretchInj; ext x; exact i (congrFun e' x)
  apply (Set.infinite_range_of_injective ci).mono
  rintro _ ⟨k, rfl⟩; exact ⟨_, hg k, rfl, (h k).2⟩

lemma mixed : (∃ x : V, x ≠ 1 ∧ IsOfFinOrder x) ∧ ∃ y : V, ¬ IsOfFinOrder y := by
  let x : V := ⟨sw L R, vm (.leaf (.left .root)) (.leaf (.right .root)) lr⟩
  let y : V := ⟨stretch, stretchV⟩
  refine ⟨⟨x, ?_, isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, ?_⟩⟩, y, ?_⟩
  · intro e
    have h := congrArg (fun p : V => (p : E) (L 0)) e
    change sw L R (L 0) = L 0 at h
    rw [sl lr 0] at h; exact apart LR 0 0 h.symm
  · rw [pow_two]; exact Subtype.ext (ss L R)
  · intro h; obtain ⟨n, pos, e⟩ := h.exists_pow_eq_one
    have u := congrArg (fun p : V => (p : E)) e
    change (↑(y ^ n) : E) = 1 at u
    rw [Subgroup.coe_pow] at u
    exact pos.ne' (stretchInj (show stretch ^ n = stretch ^ 0 by rw [pow_zero]; exact u))

/- Generation in the subgroup and avoidance of a proper subgroup -/

lemma liftGen (x y : V) (h : V ≤ Subgroup.closure ({↑x, ↑y} : Set E)) :
    Subgroup.closure {x, y} = ⊤ := by
  let K := Subgroup.closure ({x, y} : Set V)
  have aux {p : E} (a : p ∈ Subgroup.closure ({↑x, ↑y} : Set E)) :
      ∃ q : V, q ∈ K ∧ (q : E) = p := by
    induction a using Subgroup.closure_induction with
    | mem p e =>
      simp only [mem_insert_iff, mem_singleton_iff] at e
      rcases e with rfl | rfl
      · exact ⟨x, Subgroup.subset_closure (by simp), rfl⟩
      · exact ⟨y, Subgroup.subset_closure (by simp), rfl⟩
    | one => exact ⟨_, K.one_mem, rfl⟩
    | mul p q _ _ l r =>
      obtain ⟨u, m, rfl⟩ := l; obtain ⟨v, n, rfl⟩ := r; exact ⟨_, K.mul_mem m n, rfl⟩
    | inv p _ l => obtain ⟨u, m, rfl⟩ := l; exact ⟨_, K.inv_mem m, rfl⟩
  apply top_unique; intro p _
  obtain ⟨q, m, e⟩ := aux (h p.property)
  exact (Subtype.ext e : q = p) ▸ m

lemma avoid {G : Type} [Group G] (a g : G) (H : Subgroup G) (h : H ≠ ⊤)
    (gen : Subgroup.closure {a, g * a * g⁻¹} = ⊤) : ∃ u ∉ H, g * a * g⁻¹ = u⁻¹ * a * u := by
  by_cases b : g⁻¹ ∈ H
  · have n : a ∉ H := by
      intro m; apply h; apply top_unique; rw [← gen]; apply (Subgroup.closure_le H).mpr
      have v : g ∈ H := by simpa using H.inv_mem b
      intro p e; simp only [mem_insert_iff, mem_singleton_iff] at e
      rcases e with rfl | rfl
      · exact m
      exact H.mul_mem (H.mul_mem v m) b
    refine ⟨a * g⁻¹, fun t => n ?_, ?_⟩
    · simpa using H.mul_mem t (H.inv_mem b)
    · simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  exact ⟨g⁻¹, b, by rw [inv_inv]⟩

lemma monsterPart (x : V) (hx : orderOf x ∉ ({1, 2} : Set ℕ)) (H : Subgroup V) (hH : H ≠ ⊤) :
    {c : V | ∃ g ∉ H, c = g⁻¹ * x * g ∧ Subgroup.closure {x, c} = ⊤}.Infinite := by
  have n : (x : E) * x ≠ 1 := by
    intro e; have m : x ^ 2 = 1 := by rw [pow_two]; exact Subtype.ext e
    apply hx; simp only [mem_insert_iff, mem_singleton_iff]
    exact (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one m)
  apply Set.Infinite.of_image (fun p : V => (p : E))
  apply (many x x.property n).mono
  rintro _ ⟨g, hg, rfl, gen⟩
  let u : V := ⟨g, hg⟩
  have z := liftGen x (u * x * u⁻¹) gen
  obtain ⟨v, i, e⟩ := avoid x u H hH z
  exact ⟨_, ⟨v, i, e, z⟩, rfl⟩

end Prefix
end

@[expose] public section

/-- `G` is a monster of the second kind (V. P. Shunkov): `G` has an element of order greater than
`2` (infinite order included, `orderOf a = 0`), and for every such `a` and every proper subgroup
`H` there are infinitely many conjugates `c = g⁻¹ a g`, `g ∉ H`, with `⟨a, c⟩ = G`. -/
def IsMonsterSecondKind (G : Type) [Group G] : Prop :=
  (∃ a : G, orderOf a ∉ ({1, 2} : Set ℕ)) ∧
    ∀ a : G, orderOf a ∉ ({1, 2} : Set ℕ) → ∀ H : Subgroup G, H ≠ ⊤ →
      {c : G | ∃ g ∉ H, c = g⁻¹ * a * g ∧ Subgroup.closure {a, c} = ⊤}.Infinite

/-- Kourovka 6.64(a) (V. P. Shunkov): there is a mixed monster of the second kind (with non-trivial
elements of finite order and elements of infinite order). -/
def existsMixedMonsterSecondKind : Prop :=
  ∃ (G : Type) (_ : Group G), IsMonsterSecondKind G ∧ (∃ x : G, x ≠ 1 ∧ IsOfFinOrder x) ∧
    ∃ y : G, ¬ IsOfFinOrder y

/--
Resolved true: the Kourovka Archive answers 6.64 "Yes, such monsters exist, in both cases", citing
Olshanskii's book (1991); in particular some monster of the second kind has non-trivial elements of
finite order and elements of infinite order. Source: E. I. Khukhro and V. D. Mazurov (eds.),
Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026),
Archive of Solved Problems, Problem 6.64 (V. P. Shunkov); resolution: A. Yu. Olshanskii, The
geometry of defining relations in groups, Kluwer, Dordrecht, 1991, Kourovka Archive, Problem 6.64:
Yes, such monsters exist, in both cases (Olshanskii), https://arxiv.org/abs/1401.0300v49.
-/
public theorem existsMixedMonsterSecondKind_holds : existsMixedMonsterSecondKind := by
  obtain ⟨torsion, y, hy⟩ := Prefix.mixed
  refine ⟨Prefix.V, inferInstance, ⟨⟨y, ?_⟩, Prefix.monsterPart⟩, torsion, y, hy⟩
  intro h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  apply hy
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf y, by omega, pow_orderOf_eq_one y⟩

end

end MathlibExt.GroupTheory.MonsterSecondKindExistenceKourovka6Problem64Wanted
