/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Combinatorics.Graph.Simple
public import MathlibExt.GroupTheory.FreeBasisCayleyTree
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.Tactic

/-!
# The height kernel of a two-power cyclic amalgam

For positive integers $m,n$, take the group with one relation $a^m=b^n$. Its primitive
integer height sends $a$ to
$n/\gcd(m,n)$ and $b$ to $m/\gcd(m,n)$. The quotient of the coset tree by the height kernel
retains parallel edges; a particular spanning tree gives basis words in the original group.
The quotient graph and the rank computation are posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §1.3, Exercise 33,
printed p. 82.
-/

public section

noncomputable section
open Set Function
namespace TorusSeam
-- The height step of the first generator is A, that of the second is B.
structure Sizes where
  A : ℕ+
  B : ℕ+
  D : ℕ+
  cop : Nat.Coprime A B

namespace Sizes
variable (s : Sizes)

abbrev m :=
  (s.D : ℕ) * s.B

abbrev n :=
  (s.D : ℕ) * s.A

abbrev L :=
  (s.D : ℕ) * s.A * s.B

abbrev Edge :=
  Fin s.A × Fin s.B × Fin s.D

private def rem (n : ℕ+) (k : ℤ) : Fin n :=
  ⟨(k % n.val).toNat,
    by
    have hp : (0 : ℤ) < n.val := by exact_mod_cast n.property
    have hn := Int.emod_nonneg k hp.ne'; have h := Int.emod_lt_of_pos k hp; omega⟩

private lemma rem_val (n : ℕ+) (k : ℤ) : ((rem n k).val : ℤ) = k % n.val :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast n.property.ne'))

private lemma rem_add (n : ℕ+) (k l : ℤ) : rem n (k + n.val * l) = rem n k := by
  apply Fin.ext; apply Int.ofNat_inj.mp
  rw [rem_val, rem_val, Int.add_mul_emod_self_left]

private lemma rem_self {n : ℕ+} (i : Fin n) : rem n (i.val : ℤ) = i := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [rem_val,
    Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le _) (by exact_mod_cast i.isLt)]

-- Bézout coordinates decompose an integer uniquely as B*u + A*v + A*B*q.
private def eA :=
  Nat.gcdA s.A s.B

private def eB :=
  Nat.gcdB s.A s.B

private lemma bez : (s.A : ℕ) * s.eA + (s.B : ℕ) * s.eB = (1 : ℤ) := by
  rw [eA, eB, ← Nat.gcd_eq_gcd_ab, s.cop.gcd_eq_one]; rfl

def row (k : ℤ) : Fin s.A :=
  rem s.A (k * s.eB)

def col (k : ℤ) : Fin s.B :=
  rem s.B (k * s.eA)

private def offset (k : ℤ) : ℤ :=
  (k * s.eB) / (s.A : ℕ) + (k * s.eA) / (s.B : ℕ)

private def joinZ (u : Fin s.A) (v : Fin s.B) (q : ℤ) : ℤ :=
  (s.B : ℕ) * (u.val : ℤ) + (s.A : ℕ) * (v.val : ℤ) + (s.A : ℕ) * (s.B : ℕ) * q

private lemma joinParts (k : ℤ) : s.joinZ (s.row k) (s.col k) (s.offset k) = k := by
  unfold joinZ row col offset; rw [rem_val, rem_val]
  linear_combination
    (s.B : ℤ) * Int.emod_add_mul_ediv (k * s.eB) (s.A : ℕ) +
        (s.A : ℤ) * Int.emod_add_mul_ediv (k * s.eA) (s.B : ℕ) +
      k * s.bez

private lemma row_join (u : Fin s.A) (v : Fin s.B) (q : ℤ) : s.row (s.joinZ u v q) = u := by
  unfold row
  rw [show
      s.joinZ u v q * s.eB =
        u.val + (s.A : ℕ) * ((v.val + (s.B : ℕ) * q) * s.eB - u.val * s.eA)
      by unfold joinZ; linear_combination (u.val : ℤ) * s.bez,
    rem_add, rem_self]

private lemma col_join (u : Fin s.A) (v : Fin s.B) (q : ℤ) : s.col (s.joinZ u v q) = v := by
  unfold col
  rw [show
      s.joinZ u v q * s.eA =
        v.val + (s.B : ℕ) * ((u.val + (s.A : ℕ) * q) * s.eA - v.val * s.eB)
      by unfold joinZ; linear_combination (v.val : ℤ) * s.bez,
    rem_add, rem_self]

private lemma off_join (u : Fin s.A) (v : Fin s.B) (q : ℤ) :
    s.offset (s.joinZ u v q) = q := by
  have h := s.joinParts (s.joinZ u v q); rw [row_join, col_join] at h; unfold joinZ at h
  have H : ((s.A : ℕ) : ℤ) * (s.B : ℕ) ≠ 0 := by positivity
  exact mul_left_cancel₀ H (add_left_cancel h)

def edge (k : ℤ) : s.Edge :=
  (s.row k, s.col k, rem s.D (s.offset k))

def level (e : s.Edge) :=
  s.joinZ e.1 e.2.1 e.2.2.val

lemma edge_level (e : s.Edge) : s.edge (s.level e) = e := by
  rcases e with ⟨u, v, q⟩
  unfold level edge; rw [row_join, col_join, off_join, rem_self]

private lemma row_shift (k t : ℤ) : s.row (k + (s.A : ℕ) * t) = s.row k := by
  unfold row
  rw [add_mul, mul_assoc, rem_add]

private lemma col_shift (k t : ℤ) : s.col (k + (s.B : ℕ) * t) = s.col k := by
  unfold col
  rw [add_mul, mul_assoc, rem_add]

private lemma periodic (k t : ℤ) : s.edge (k + (s.L : ℤ) * t) = s.edge k := by
  let u := s.row k; let v := s.col k; let q := s.offset k
  have eq : k + (s.L : ℤ) * t = s.joinZ u v (q + (s.D : ℕ) * t) := by
    calc
      k + (s.L : ℤ) * t = s.joinZ u v q + (s.L : ℤ) * t :=
        congrArg (· + _) (s.joinParts k).symm
      _ = _ := by unfold joinZ L; push_cast; ring
  rw [eq, edge, row_join, col_join, off_join, rem_add]; rfl

private lemma off_diff (k : ℤ) : ∃ t : ℤ, k = s.level (s.edge k) + (s.L : ℤ) * t := by
  refine ⟨s.offset k / (s.D : ℕ), ?_⟩; conv_lhs => rw [← s.joinParts k]
  change s.joinZ _ _ _ = s.joinZ _ _ (↑(rem s.D (s.offset k)).val) + _; rw [rem_val]
  unfold joinZ L; dsimp only [edge]; push_cast
  linear_combination
    -((s.A : ℕ) : ℤ) * (s.B : ℕ) * Int.emod_add_mul_ediv (s.offset k) (s.D : ℕ)

lemma edge_eq (k l : ℤ) : s.edge k = s.edge l ↔ (s.L : ℤ) ∣ l - k := by
  constructor
  · intro e; obtain ⟨x, hx⟩ := s.off_diff k; obtain ⟨y, hy⟩ := s.off_diff l
    rw [e] at hx; exact ⟨y - x, by linear_combination hy - hx⟩
  · rintro ⟨q, h⟩; have e : l = k + s.L * q := by linarith
    rw [e, s.periodic]

private lemma row_eq (k l : ℤ) : s.row k = s.row l ↔ (s.A : ℤ) ∣ l - k := by
  constructor
  · intro h; have q := s.joinParts k; rw [h] at q
    exact
      ⟨(s.col l).val - (s.col k).val + (s.B : ℕ) * (s.offset l - s.offset k), by
        have w := s.joinParts l; unfold joinZ at q w; linear_combination q - w⟩
  · rintro ⟨q, h⟩; rw [show l = k + (s.A : ℕ) * q by linarith, s.row_shift]

private lemma col_eq (k l : ℤ) : s.col k = s.col l ↔ (s.B : ℤ) ∣ l - k := by
  constructor
  · intro h; have q := s.joinParts k; rw [h] at q
    exact
      ⟨(s.row l).val - (s.row k).val + (s.A : ℕ) * (s.offset l - s.offset k), by
        have w := s.joinParts l; unfold joinZ at q w; linear_combination q - w⟩
  · rintro ⟨q, h⟩; rw [show l = k + (s.B : ℕ) * q by linarith, s.col_shift]

private def zeroFin (n : ℕ+) : Fin n :=
  ⟨0, n.property⟩

private def axisA (u : Fin s.A) :=
  (s.B : ℤ) * u.val

private def axisB (v : Fin s.B) :=
  (s.A : ℤ) * v.val

private lemma edge_axisA (u : Fin s.A) :
    s.edge (s.axisA u) = (u, zeroFin s.B, zeroFin s.D) := by
  have e := s.edge_level (u, zeroFin s.B, zeroFin s.D)
  simpa [level, joinZ, axisA, zeroFin] using e

private lemma edge_axisB (v : Fin s.B) :
    s.edge (s.axisB v) = (zeroFin s.A, v, zeroFin s.D) := by
  have e := s.edge_level (zeroFin s.A, v, zeroFin s.D)
  simpa [level, joinZ, axisB, zeroFin] using e

private lemma atZero : s.edge 0 = (zeroFin s.A, zeroFin s.B, zeroFin s.D) := by
  simpa [axisA, zeroFin] using s.edge_axisA (zeroFin s.A)

private def stepA (k : ℤ) :=
  (s.col k).val + (s.B : ℤ) * s.offset k

private def stepB (k : ℤ) :=
  (s.row k).val + (s.A : ℤ) * s.offset k

private lemma coordA (k : ℤ) : k = s.axisA (s.row k) + (s.A : ℤ) * s.stepA k := by
  have h := s.joinParts k; unfold joinZ at h; unfold stepA axisA; linear_combination -h

private lemma coordB (k : ℤ) : k = s.axisB (s.col k) + (s.B : ℤ) * s.stepB k := by
  have h := s.joinParts k; unfold joinZ at h; unfold stepB axisB; linear_combination -h

private lemma incA (k t : ℤ) : s.stepA (k + (s.A : ℤ) * t) = s.stepA k + t := by
  have h := s.coordA (k + (s.A : ℤ) * t); rw [s.row_shift] at h
  have ne : (s.A : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ ne; linear_combination s.coordA k - h

private lemma incB (k t : ℤ) : s.stepB (k + (s.B : ℤ) * t) = s.stepB k + t := by
  have h := s.coordB (k + (s.B : ℤ) * t); rw [s.col_shift] at h
  have ne : (s.B : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ ne; linear_combination s.coordB k - h

def relator (m n : ℕ) : FreeGroup Bool :=
  FreeGroup.of false ^ m * (FreeGroup.of true ^ n)⁻¹

abbrev PowerGroup (m n : ℕ) :=
  PresentedGroup {relator m n}

local notation "G" => PowerGroup s.m s.n
local notation "Z" => Multiplicative ℤ
def first (s : Sizes) : PowerGroup s.m s.n :=
  PresentedGroup.of false

def second (s : Sizes) : PowerGroup s.m s.n :=
  PresentedGroup.of true

lemma common_power : s.first ^ s.m = s.second ^ s.n := by
  apply mul_inv_eq_one.mp
  have h := PresentedGroup.one_of_mem (rels := {relator s.m s.n}) (Set.mem_singleton _)
  change
    (PresentedGroup.mk _) (FreeGroup.of false ^ s.m * (FreeGroup.of true ^ s.n)⁻¹) =
      1 at h
  rw [map_mul, map_inv, map_pow, map_pow] at h; exact h

private def eval {J : Type*} [Group J] (x y : J) (eq : x ^ s.m = y ^ s.n) : G →* J :=
  PresentedGroup.toGroup (f := fun b : Bool ↦ if b then y else x)
    (by rintro r hr; rw [Set.mem_singleton_iff] at hr; subst r; simp [relator, eq])

private lemma evalA {J : Type*} [Group J] (x y : J) (eq) : s.eval x y eq s.first = x :=
  PresentedGroup.toGroup.of ..

private lemma evalB {J : Type*} [Group J] (x y : J) (eq) : s.eval x y eq s.second = y :=
  PresentedGroup.toGroup.of ..

private lemma balance : (s.A : ℤ) * s.m = (s.B : ℤ) * s.n := by
  unfold m n; push_cast
  ring

def height :=
  s.eval (Multiplicative.ofAdd (s.A : ℤ)) (Multiplicative.ofAdd (s.B : ℤ))
    (by
      apply Multiplicative.toAdd.injective
      change (s.m : ℕ) • (s.A : ℤ) = s.n • (s.B : ℤ); simp only [nsmul_eq_mul]
      linear_combination s.balance)

lemma height_first : s.height s.first = Multiplicative.ofAdd (s.A : ℤ) :=
  s.evalA ..

lemma height_second : s.height s.second = Multiplicative.ofAdd (s.B : ℤ) :=
  s.evalB ..

def kernel :=
  s.height.ker

-- At each height, the two factor frames differ by a height-zero word.
def ha (k : ℤ) : G :=
  s.second ^ ((s.row k).val : ℤ) * s.first ^ (s.stepA k)

def hb (k : ℤ) : G :=
  s.first ^ ((s.col k).val : ℤ) * s.second ^ (s.stepB k)

private lemma ha_shift (k j : ℤ) : s.ha (k + (s.A : ℤ) * j) = s.ha k * s.first ^ j := by
  simp only [ha, row_shift, incA, zpow_add, mul_assoc]

private lemma hb_shift (k j : ℤ) : s.hb (k + (s.B : ℤ) * j) = s.hb k * s.second ^ j := by
  simp only [hb, col_shift, incB, zpow_add, mul_assoc]

private lemma zero_steps : s.stepA 0 = 0 ∧ s.stepB 0 = 0 := by
  simp [stepA, stepB, offset, col, row, rem]

private lemma ha_zero : s.ha 0 = 1 := by simp [ha, s.zero_steps.1, row, rem]

private lemma hb_zero : s.hb 0 = 1 := by simp [hb, s.zero_steps.2, col, rem]

private lemma height_ha (k : ℤ) : s.height (s.ha k) = Multiplicative.ofAdd k := by
  simp only [ha, map_mul, map_zpow, height_first, height_second]
  apply Multiplicative.toAdd.injective
  change (s.row k).val • (s.B : ℤ) + s.stepA k • (s.A : ℤ) = k
  simp only [nsmul_eq_mul, zsmul_eq_mul]; have h := s.coordA k; unfold axisA at h
  linear_combination -h

private lemma height_hb (k : ℤ) : s.height (s.hb k) = Multiplicative.ofAdd k := by
  simp only [hb, map_mul, map_zpow, height_first, height_second]
  apply Multiplicative.toAdd.injective
  change (s.col k).val • (s.A : ℤ) + s.stepB k • (s.B : ℤ) = k
  simp only [nsmul_eq_mul, zsmul_eq_mul]; have h := s.coordB k; unfold axisB at h
  linear_combination -h

lemma height_surjective : Surjective s.height := fun k ↦
  ⟨s.ha k.toAdd, s.height_ha k.toAdd⟩

private def seam (k : ℤ) :=
  s.ha k * (s.hb k)⁻¹

private lemma height_seam (k : ℤ) : s.height (s.seam k) = 1 := by
  simp [seam, height_ha, height_hb]

private lemma seam_period (k t : ℤ) : s.seam (k + (s.L : ℤ) * t) = s.seam k := by
  have a : (s.L : ℤ) * t = s.A * ((s.m : ℤ) * t) := by unfold L m; push_cast; ring
  have b : (s.L : ℤ) * t = s.B * ((s.n : ℤ) * t) := by unfold L n; push_cast; ring
  unfold seam
  rw [show s.ha (k + s.L * t) = s.ha k * s.first ^ ((s.m : ℤ) * t) by rw [a, ha_shift],
    show s.hb (k + s.L * t) = s.hb k * s.second ^ ((s.n : ℤ) * t) by rw [b, hb_shift],
    zpow_mul, zpow_mul]
  simp only [zpow_natCast]; rw [common_power]; group

def Trunk (e : s.Edge) :=
  e.2.2.val = 0 ∧ (e.1.val = 0 ∨ e.2.1.val = 0)

lemma trunk_iff (e : s.Edge) :
    s.Trunk e ↔ e.2.2.val = 0 ∧ (e.1.val = 0 ∨ e.2.1.val = 0) := by rfl

abbrev Chord :=
  { e : s.Edge // ¬s.Trunk e }

private def label (e : s.Edge) : FreeGroup s.Chord := by
  classical exact if q : s.Trunk e then 1 else FreeGroup.of ⟨e, q⟩

def lab (k : ℤ) :=
  s.label (s.edge k)

private lemma label_trunk (e : s.Edge) (h : s.Trunk e) : s.label e = 1 := by
  simp [label, h]

private lemma lab_period (k t : ℤ) : s.lab (k + (s.L : ℤ) * t) = s.lab k :=
  congrArg s.label (s.periodic k t)

private lemma lab_zero : s.lab 0 = 1 := by
  rw [lab, atZero]
  exact s.label_trunk _ ⟨rfl, .inl rfl⟩

private lemma lab_axisA (u : Fin s.A) : s.lab (s.axisA u) = 1 := by
  rw [lab, edge_axisA]
  exact s.label_trunk _ ⟨rfl, .inr rfl⟩

private lemma lab_axisB (v : Fin s.B) : s.lab (s.axisB v) = 1 := by
  rw [lab, edge_axisB]
  exact s.label_trunk _ ⟨rfl, .inl rfl⟩

private lemma seam_level (e : s.Edge) :
    s.seam (s.level e) =
      (s.second ^ (e.1.val : ℤ) * s.first ^ ((e.2.1.val : ℤ) + (s.B : ℤ) * e.2.2.val)) *
        (s.first ^ (e.2.1.val : ℤ) *
            s.second ^ ((e.1.val : ℤ) + (s.A : ℤ) * e.2.2.val))⁻¹ :=
  by simp only [seam, ha, hb, stepA, stepB, level, row_join, col_join, off_join]

private lemma seam_trunk (e : s.Edge) (h : s.Trunk e) : s.seam (s.level e) = 1 := by
  obtain ⟨hq, hd⟩ := h; rw [seam_level]; rcases hd with hu | hv
  · simp only [hq, hu, Int.natCast_zero, mul_zero, add_zero, zpow_zero, one_mul, mul_one,
      mul_inv_cancel]
  · simp only [hq, hv, Int.natCast_zero, mul_zero, add_zero, zpow_zero, one_mul, mul_one,
      mul_inv_cancel]

private def gen (e : s.Chord) : s.kernel :=
  ⟨s.seam (s.level e.val), s.height_seam _⟩

private def realize : FreeGroup s.Chord →* s.kernel :=
  FreeGroup.lift s.gen

private lemma realize_lab (k : ℤ) : (s.realize (s.lab k)).val = s.seam k := by
  have e : s.seam k = s.seam (s.level (s.edge k)) := by
    obtain ⟨q, hq⟩ := s.off_diff k
    exact (congrArg s.seam hq).trans (s.seam_period ..)
  rw [e]; unfold lab label; split_ifs with h
  · exact (s.seam_trunk _ h).symm
  · change ((FreeGroup.lift s.gen) (FreeGroup.of _)).val = _
    rw [FreeGroup.lift_apply_of]; rfl

local notation "F" => FreeGroup s.Chord
local notation "State" => FreeGroup s.Chord × ℤ
private def shift (v : ℤ) : Z →* Equiv.Perm State where
  toFun
    j :=
    { toFun := fun p ↦ (p.1, p.2 + v * j.toAdd),
      invFun := fun p ↦ (p.1, p.2 - v * j.toAdd),
      left_inv := fun p ↦ Prod.ext rfl (add_sub_cancel_right ..),
      right_inv := fun p ↦ Prod.ext rfl (sub_add_cancel ..) }
  map_one' := by
    apply Equiv.ext; intro p; refine Prod.ext (by rfl) ?_
    change p.2 + v * 0 = p.2; ring
  map_mul' j
    k := by
    apply Equiv.ext; intro p; refine Prod.ext (by rfl) ?_
    change p.2 + v * (j.toAdd + k.toAdd) = p.2 + v * k.toAdd + v * j.toAdd; ring

-- In the first frame a step changes only height. A step in the second frame conjugates
-- that shift by this change of labels. The full common period closes the label change.
private def gauge : Equiv.Perm State :=
  { toFun := fun p ↦ (p.1 * s.lab p.2, p.2),
    invFun := fun p ↦ (p.1 * (s.lab p.2)⁻¹, p.2),
    left_inv := fun _ ↦ Prod.ext (mul_inv_cancel_right ..) rfl,
    right_inv := fun _ ↦ Prod.ext (inv_mul_cancel_right ..) rfl }

private def shA :=
  s.shift (s.A : ℤ)

private def shB :=
  (MulAut.conj s.gauge.symm).toMonoidHom.comp (s.shift (s.B : ℤ))

private lemma sh_a (j : ℤ) (w : F) (k : ℤ) :
    s.shA (Multiplicative.ofAdd j) (w, k) = (w, k + (s.A : ℤ) * j) := by rfl

private lemma sh_b (j : ℤ) (w : F) (k : ℤ) :
    s.shB (Multiplicative.ofAdd j) (w, k) =
      (w * s.lab k * (s.lab (k + (s.B : ℤ) * j))⁻¹, k + (s.B : ℤ) * j) :=
  by rfl

private def pA :=
  s.shA (Multiplicative.ofAdd 1)

private def pB :=
  s.shB (Multiplicative.ofAdd 1)

private lemma powA (j : ℤ) : s.pA ^ j = s.shA (Multiplicative.ofAdd j) := by
  rw [pA, ← map_zpow]; apply congrArg s.shA; apply Multiplicative.toAdd.injective
  change j • (1 : ℤ) = j; simp

private lemma powB (j : ℤ) : s.pB ^ j = s.shB (Multiplicative.ofAdd j) := by
  rw [pB, ← map_zpow]; apply congrArg s.shB; apply Multiplicative.toAdd.injective
  change j • (1 : ℤ) = j; simp

private lemma power_match : s.pA ^ s.m = s.pB ^ s.n := by
  rw [← zpow_natCast, ← zpow_natCast, powA, powB]; apply Equiv.ext; rintro ⟨w, k⟩
  rw [sh_a, sh_b]; have a : (s.A : ℤ) * s.m = s.L := by unfold m L; push_cast; ring
  have b : (s.B : ℤ) * s.n = s.L := s.balance.symm.trans a
  rw [a, b, show s.lab (k + s.L) = s.lab k by simpa using s.lab_period k 1,
    mul_inv_cancel_right]

private def machine :=
  s.eval (MulOpposite.op s.pA) (MulOpposite.op s.pB)
    (by rw [← MulOpposite.op_pow, ← MulOpposite.op_pow, power_match])

private def run (g : G) : Equiv.Perm State :=
  (s.machine g).unop

private lemma run_one (p : State) : s.run 1 p = p := by unfold run; rw [map_one]; rfl

private lemma run_mul (g h : G) (p : State) : s.run (g * h) p = s.run h (s.run g p) := by
  unfold run; rw [map_mul]; rfl

private lemma run_inv (g : G) : s.run g⁻¹ = (s.run g).symm := by
  unfold run
  rw [map_inv]; rfl

private lemma run_a (j : ℤ) (w : F) (k : ℤ) :
    s.run (s.first ^ j) (w, k) = (w, k + (s.A : ℤ) * j) := by
  change (s.machine (s.first ^ j)).unop _ = _
  rw [map_zpow, show s.machine s.first = MulOpposite.op s.pA from s.evalA .., ←
    MulOpposite.op_zpow]
  change (s.pA ^ j) _ = _; rw [powA, sh_a]

private lemma run_b (j : ℤ) (w : F) (k : ℤ) :
    s.run (s.second ^ j) (w, k) =
      (w * s.lab k * (s.lab (k + (s.B : ℤ) * j))⁻¹, k + (s.B : ℤ) * j) := by
  change (s.machine (s.second ^ j)).unop _ = _
  rw [map_zpow, show s.machine s.second = MulOpposite.op s.pB from s.evalB .., ←
    MulOpposite.op_zpow]
  change (s.pB ^ j) _ = _; rw [powB, sh_b]

private def decode (z : State) : G :=
  (s.realize z.1).val * s.ha z.2

private lemma step_a (j : ℤ) (z : State) :
    s.decode (s.run (s.first ^ j) z) = s.decode z * s.first ^ j := by
  rcases z with ⟨w, k⟩; rw [run_a]; change _ * s.ha (k + _) = (_ * s.ha k) * _
  rw [ha_shift, mul_assoc]

private lemma step_b (j : ℤ) (z : State) :
    s.decode (s.run (s.second ^ j) z) = s.decode z * s.second ^ j := by
  rcases z with ⟨w, k⟩; rw [run_b]; unfold decode; dsimp only [Prod.fst, Prod.snd]
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, realize_lab, seam,
    hb_shift]
  group

-- Reading a word acts on the right. Decoding the resulting state therefore multiplies
-- the decoded initial state by that same word, in its original order.
private lemma decode_run (g : G) (p : State) : s.decode (s.run g p) = s.decode p * g := by
  let H : Subgroup G :=
    { carrier := {u : G | ∀ z : State, s.decode (s.run u z) = s.decode z * u},
      one_mem' := fun z ↦ by rw [run_one, mul_one],
      mul_mem' := by intro x y hx hy z; rw [run_mul, hy, hx, mul_assoc],
      inv_mem' := by
        intro x hx z; have h := hx (s.run x⁻¹ z)
        change s.decode (s.run x (s.run x⁻¹ z)) = s.decode (s.run x⁻¹ z) * x at h
        rw [run_inv, Equiv.apply_symm_apply] at h; rw [run_inv]
        exact (eq_mul_inv_iff_mul_eq.mpr h.symm) }
  have full : H = ⊤ := by
    apply top_unique; rw [← PresentedGroup.closure_range_of]
    apply (Subgroup.closure_le H).mpr; rintro _ ⟨b, rfl⟩; cases b
    · exact fun z ↦ by simpa only [zpow_one, first] using s.step_a 1 z
    · exact fun z ↦ by simpa only [zpow_one, second] using s.step_b 1 z
  exact (show g ∈ H from full ▸ Subgroup.mem_top _) p

private lemma run_ha (k : ℤ) (w : F) : s.run (s.ha k) (w, 0) = (w, k) := by
  rw [ha, run_mul, run_b, zero_add, lab_zero, mul_one]
  change s.run _ (w * (s.lab (s.axisA (s.row k)))⁻¹, s.axisA (s.row k)) = _
  rw [lab_axisA, inv_one, mul_one, run_a, ← coordA]

private lemma run_hb (k : ℤ) (w : F) : s.run (s.hb k) (w, 0) = (w * (s.lab k)⁻¹, k) := by
  rw [hb, run_mul, run_a, zero_add]; change s.run _ (w, s.axisB (s.col k)) = _
  rw [run_b, lab_axisB, mul_one, ← coordB]

private lemma run_seam (k : ℤ) (w : F) : s.run (s.seam k) (w, 0) = (w * s.lab k, 0) := by
  rw [seam, run_mul, run_ha, run_inv]; apply (s.run (s.hb k)).symm_apply_eq.mpr
  rw [run_hb, mul_inv_cancel_right]

private lemma run_realize (v w : F) : s.run (s.realize v).val (w, 0) = (w * v, 0) := by
  let H : Subgroup F :=
    { carrier := {u : F | ∀ x : F, s.run (s.realize u).val (x, 0) = (x * u, 0)},
      one_mem' := by intro x; rw [map_one]; change s.run 1 _ = _; rw [run_one, mul_one],
      mul_mem' := by
        intro u v hu hv x
        rw [map_mul, Subgroup.coe_mul, run_mul, hu, hv, mul_assoc],
      inv_mem' := by
        intro u hu x; rw [map_inv, Subgroup.coe_inv, run_inv]
        apply (s.run (s.realize u).val).symm_apply_eq.mpr
        rw [hu, mul_assoc, inv_mul_cancel, mul_one] }
  have full : H = ⊤ := by
    apply top_unique; rw [← FreeGroup.closure_range_of]
    apply (Subgroup.closure_le H).mpr; rintro _ ⟨i, rfl⟩; intro x
    rw [realize, FreeGroup.lift_apply_of]
    change s.run (s.seam (s.level i.val)) (x, 0) = _
    rw [run_seam, lab, edge_level, label, dite_eq_right i.property]
  exact (show v ∈ H from full ▸ Subgroup.mem_top _) w

/-- **Non-tree edges of the height quotient index a basis in the actual height kernel.**

For positive integers $m,n$, write $A=n/d$ and $B=m/d$ for $d=\gcd(m,n)$. Use edge
coordinates $(u,v,q)$ with $0\le u<A$,
$0\le v<B$ and $0\le q<d$. Keep the copy $q=0$ whenever $u=0$ or $v=0$ as a spanning tree. The
free group on all other edge copies is isomorphic to the kernel of the primitive height
homomorphism.

Source: Derived here for the quotient graph and rank posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 33, printed p. 82, referring to Example 1.44, p. 76. -/
def basis : FreeGroup s.Chord ≃* s.kernel := by
  apply MulEquiv.ofBijective s.realize; constructor
  · intro u v e; have eq := congrArg (fun g : s.kernel ↦ s.run g.val (1, 0)) e
    rw [run_realize, run_realize, one_mul, one_mul] at eq; exact congrArg Prod.fst eq
  · rintro ⟨g, hg⟩; let z := s.run g (1, 0)
    have e : s.decode z = g := (s.decode_run g (1, 0)).trans (by simp [decode, ha_zero])
    have hz : z.2 = 0 := by
      have k := congrArg s.height e
      change s.height ((s.realize z.1).val * s.ha z.2) = s.height g at k
      rw [map_mul, (s.realize z.1).property, height_ha, one_mul,
        show s.height g = 1 from hg] at k
      exact congrArg Multiplicative.toAdd k
    refine ⟨z.1, Subtype.ext ?_⟩; change (s.realize z.1).val = g
    simpa only [decode, hz, ha_zero, mul_one] using e

lemma basis_letter (e : s.Chord) :
    (s.basis (FreeGroup.of e)).val = s.ha (s.level e.val) * (s.hb (s.level e.val))⁻¹ := by
  change ((FreeGroup.lift s.gen) (FreeGroup.of e)).val = _
  rw [FreeGroup.lift_apply_of]; rfl

private def trunks :
    { e : s.Edge // s.Trunk e } ≃ Fin s.B ⊕ { u : Fin s.A // u.val ≠ 0 } := by
  let f (e : { e : s.Edge // s.Trunk e }) :=
    if h : e.val.1.val = 0 then Sum.inl (β := { u : Fin s.A // u.val ≠ 0 }) e.val.2.1
    else .inr ⟨e.val.1, h⟩
  let g : Fin s.B ⊕ { u : Fin s.A // u.val ≠ 0 } → { e : s.Edge // s.Trunk e } :=
    Sum.elim (fun v ↦ ⟨(zeroFin s.A, v, zeroFin s.D), rfl, .inl rfl⟩)
      (fun u ↦ ⟨(u.val, zeroFin s.B, zeroFin s.D), rfl, .inr rfl⟩)
  refine ⟨f, g, ?_, ?_⟩
  · rintro ⟨⟨u, v, q⟩, hq, h⟩; change q.val = 0 at hq; change u.val = 0 ∨ v.val = 0 at h
    apply Subtype.ext; unfold f; dsimp only; split_ifs with hu
    · exact Prod.ext (Fin.ext hu.symm) (Prod.ext rfl (Fin.ext hq.symm))
    · exact Prod.ext rfl (Prod.ext (Fin.ext (h.resolve_left hu).symm) (Fin.ext hq.symm))
  · rintro (v | u)
    · simp [f, g, zeroFin]
    · change (if h : u.val.val = 0 then Sum.inl (zeroFin s.B) else Sum.inr ⟨u.val, h⟩) = Sum.inr u
      rw [dite_eq_right u.property]

abbrev rank :=
  s.L + 1 - s.A - s.B

lemma chord_count : Nat.card s.Chord = s.rank := by
  classical
  have single : Fintype.card { u : Fin s.A // u.val = 0 } = 1 := by
    simp
  have tree := Fintype.card_congr s.trunks
  rw [Fintype.card_sum, Fintype.card_fin,
    Fintype.card_subtype_compl (fun u : Fin s.A ↦ u.val = 0), single,
    Fintype.card_fin] at tree
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, tree]
  simp only [Fintype.card_prod, Fintype.card_fin]; unfold rank L
  rw [show (s.A : ℕ) * (s.B * s.D) = s.D * s.A * s.B by ring]
  exact
    (show ∀ x a b : ℕ, 0 < a → x - (b + (a - 1)) = x + 1 - a - b by omega) _ _ _
      s.A.property

def freeRank : FreeGroup (Fin s.rank) ≃* s.kernel := by
  classical
    let e :=
    Fintype.equivFinOfCardEq
      (show Fintype.card s.Chord = s.rank from
        Nat.card_eq_fintype_card.symm.trans s.chord_count)
  exact (FreeGroup.freeGroupCongr e.symm).trans s.basis

def encode (g : G) : State :=
  s.run g (1, 0)

private lemma decode_encode (g : G) : s.decode (s.encode g) = g :=
  (s.decode_run g _).trans (by simp [decode, ha_zero])

private lemma encode_decode (x : State) : s.encode (s.decode x) = x := by
  rcases x with ⟨w, k⟩; change s.run ((s.realize w).val * s.ha k) (1, 0) = _
  rw [run_mul, run_realize, one_mul, run_ha]

private lemma en_inj : Injective s.encode := fun _ _ h ↦
  (s.decode_encode _).symm.trans ((congrArg s.decode h).trans (s.decode_encode _))

private lemma en_a (g : G) (j : ℤ) :
    s.encode (g * s.first ^ j) = ((s.encode g).1, (s.encode g).2 + (s.A : ℤ) * j) :=
  (s.run_mul ..).trans (s.run_a j ..)

private lemma en_b (g : G) (j : ℤ) :
    s.encode (g * s.second ^ j) =
      ((s.encode g).1 * s.lab (s.encode g).2 *
          (s.lab ((s.encode g).2 + (s.B : ℤ) * j))⁻¹,
        (s.encode g).2 + (s.B : ℤ) * j) :=
  (s.run_mul ..).trans (s.run_b j ..)

private lemma en_c (g : G) (j : ℤ) :
    s.encode (g * (s.first ^ s.m) ^ j) =
      ((s.encode g).1, (s.encode g).2 + (s.L : ℤ) * j) := by
  rw [← zpow_natCast s.first s.m, ← zpow_mul, en_a]; congr 2; unfold L m; push_cast
  ring

private lemma en_ht (g : G) : (s.encode g).2 = (s.height g).toAdd := by
  have h := congrArg (fun x ↦ (s.height x).toAdd) (s.decode_encode g)
  change (s.height ((s.realize _).val * s.ha (s.encode g).2)).toAdd = _ at h
  rw [map_mul, (s.realize _).property, height_ha, one_mul] at h; exact h

private lemma en_left (k : s.kernel) (x : G) :
    s.encode (k.val * x) = (s.basis.symm k * (s.encode x).1, (s.encode x).2) := by
  have E (y : State) : s.decode (s.basis.symm k * y.1, y.2) = k.val * s.decode y := by
    change (s.realize (s.basis.symm k * y.1)).val * s.ha y.2 = _
    rw [map_mul, Subgroup.coe_mul]; change (s.basis (s.basis.symm k)).val * _ * _ = _
    rw [s.basis.apply_symm_apply, mul_assoc]; rfl
  have eq := E (s.encode x); rw [s.decode_encode] at eq; rw [← eq, s.encode_decode]

abbrev VA :=
  G ⧸ Subgroup.zpowers s.first

abbrev VB :=
  G ⧸ Subgroup.zpowers s.second

abbrev Arcs :=
  G ⧸ Subgroup.zpowers (s.first ^ s.m)

private def chart {Y : Type} (x : G) (p : G → Y) (sur : Surjective p)
    (same : ∀ u v, p u = p v ↔ ∃ j : ℤ, v = u * x ^ j) : (G ⧸ Subgroup.zpowers x) ≃ Y := by
  have comp (u v : G) :
    QuotientGroup.leftRel (Subgroup.zpowers x) u v ↔ Setoid.ker p u v := by
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_zpowers_iff]; change _ ↔ p u = p v
    rw [same]; constructor
    · rintro ⟨j, h⟩; exact ⟨j, by rw [h, mul_inv_cancel_left]⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, (inv_mul_cancel_left ..).symm⟩
  exact (Quotient.congrRight comp).trans (Setoid.quotientKerEquivOfSurjective _ sur)

private def readA (p : State) :=
  (p.1, s.row p.2)

private def readB (p : State) :=
  (p.1 * s.lab p.2, s.col p.2)

private def readE (p : State) :=
  (p.1, s.edge p.2)

def aChart : s.VA ≃ F × Fin s.A := by
  apply s.chart s.first (s.readA ∘ s.encode)
  · rintro ⟨w, u⟩; refine ⟨s.decode (w, s.axisA u), ?_⟩; rw [comp_apply, encode_decode]
    exact Prod.ext rfl (congrArg Prod.fst (s.edge_axisA u))
  · intro u v; constructor
    · intro h
      obtain ⟨a, b⟩ :=
        Prod.mk.inj (show (s.readA (s.encode u)) = s.readA (s.encode v) from h)
      obtain ⟨j, he⟩ := (s.row_eq ..).mp b
      exact ⟨j, s.en_inj (by rw [en_a]; exact Prod.ext a.symm (by linarith))⟩
    · rintro ⟨j, rfl⟩; simp only [comp_apply, en_a, readA, row_shift]

def bChart : s.VB ≃ F × Fin s.B := by
  apply s.chart s.second (s.readB ∘ s.encode)
  · rintro ⟨w, v⟩; refine ⟨s.decode (w, s.axisB v), ?_⟩; rw [comp_apply, encode_decode]
    change (w * s.lab (s.axisB v), _) = _; rw [lab_axisB, mul_one]
    exact Prod.ext rfl (congrArg (fun e : s.Edge ↦ e.2.1) (s.edge_axisB v))
  · intro u v; constructor
    · intro h
      obtain ⟨a, b⟩ :=
        Prod.mk.inj (show s.readB (s.encode u) = s.readB (s.encode v) from h)
      obtain ⟨j, he⟩ := (s.col_eq ..).mp b
      have eh : (s.encode v).2 = (s.encode u).2 + (s.B : ℤ) * j := by linarith
      exact
        ⟨j,
          s.en_inj
            (by rw [en_b, ← eh]; exact Prod.ext (eq_mul_inv_iff_mul_eq.mpr a.symm) rfl)⟩
    · rintro ⟨j, rfl⟩
      simp only [comp_apply, en_b, readB, col_shift, inv_mul_cancel_right]

def edgeChart : s.Arcs ≃ F × s.Edge := by
  apply s.chart (s.first ^ s.m) (s.readE ∘ s.encode)
  · rintro ⟨w, e⟩; refine ⟨s.decode (w, s.level e), ?_⟩; rw [comp_apply, encode_decode]
    exact Prod.ext rfl (s.edge_level e)
  · intro u v; constructor
    · intro h
      obtain ⟨a, b⟩ :=
        Prod.mk.inj (show s.readE (s.encode u) = s.readE (s.encode v) from h)
      obtain ⟨j, he⟩ := (s.edge_eq ..).mp b
      exact ⟨j, s.en_inj (by rw [en_c]; exact Prod.ext a.symm (by linarith))⟩
    · rintro ⟨j, rfl⟩; simp only [comp_apply, en_c, readE, periodic]

lemma aChart_mk (g : G) :
    s.aChart (QuotientGroup.mk g) = ((s.encode g).1, s.row (s.encode g).2) := by rfl

lemma bChart_mk (g : G) :
    s.bChart (QuotientGroup.mk g) =
      ((s.encode g).1 * s.lab (s.encode g).2, s.col (s.encode g).2) :=
  by rfl

lemma edgeChart_mk (g : G) :
    s.edgeChart (QuotientGroup.mk g) = ((s.encode g).1, s.edge (s.encode g).2) := by rfl

/-! ## The orbit graph of the height kernel -/
private lemma a_left (k : s.kernel) (x : s.VA) :
    s.aChart (k • x) = (s.basis.symm k * (s.aChart x).1, (s.aChart x).2) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change s.aChart (QuotientGroup.mk (k.val * g)) = _; rw [aChart_mk, aChart_mk, en_left]

private lemma b_left (k : s.kernel) (x : s.VB) :
    s.bChart (k • x) = (s.basis.symm k * (s.bChart x).1, (s.bChart x).2) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change s.bChart (QuotientGroup.mk (k.val * g)) = _; rw [bChart_mk, bChart_mk, en_left]
  exact Prod.ext (mul_assoc ..) rfl

private lemma e_left (k : s.kernel) (x : s.Arcs) :
    s.edgeChart (k • x) = (s.basis.symm k * (s.edgeChart x).1, (s.edgeChart x).2) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change s.edgeChart (QuotientGroup.mk (k.val * g)) = _
  rw [edgeChart_mk, edgeChart_mk, en_left]

-- Kernel translations multiply the free coordinate and preserve the finite coordinate.
private def orbitChart {X Y : Type} [MulAction s.kernel X] (e : X ≃ F × Y)
    (act : ∀ k x, e (k • x) = (s.basis.symm k * (e x).1, (e x).2)) :
    MulAction.orbitRel.Quotient s.kernel X ≃ Y := by
  let f (x : X) := (e x).2
  have cmp (x y : X) : MulAction.orbitRel s.kernel X x y ↔ Setoid.ker f x y := by
    change (∃ g : s.kernel, g • y = x) ↔ (e x).2 = (e y).2; constructor
    · rintro ⟨g, rfl⟩; rw [act]
    · intro h; refine ⟨s.basis ((e x).1 * (e y).1⁻¹), e.injective ?_⟩
      rw [act, s.basis.symm_apply_apply, inv_mul_cancel_right]; exact Prod.ext rfl h.symm
  exact
    (Quotient.congrRight cmp).trans
      (Setoid.quotientKerEquivOfSurjective f
        (fun y ↦ ⟨e.symm (1, y), congrArg Prod.snd (e.apply_symm_apply _)⟩))

abbrev AOrbits :=
  MulAction.orbitRel.Quotient s.kernel s.VA

abbrev BOrbits :=
  MulAction.orbitRel.Quotient s.kernel s.VB

abbrev EOrbits :=
  MulAction.orbitRel.Quotient s.kernel s.Arcs

def aOrbits : s.AOrbits ≃ Fin s.A :=
  s.orbitChart s.aChart s.a_left

def bOrbits : s.BOrbits ≃ Fin s.B :=
  s.orbitChart s.bChart s.b_left

def eOrbits : s.EOrbits ≃ s.Edge :=
  s.orbitChart s.edgeChart s.e_left

def aEnd (e : s.Arcs) : s.VA :=
  s.aChart.symm ((s.edgeChart e).1, (s.edgeChart e).2.1)

def bEnd (e : s.Arcs) : s.VB :=
  s.bChart.symm ((s.edgeChart e).1 * s.label (s.edgeChart e).2, (s.edgeChart e).2.2.1)

lemma ends_mk (g : G) :
    s.aEnd (QuotientGroup.mk g) = QuotientGroup.mk g ∧
      s.bEnd (QuotientGroup.mk g) = QuotientGroup.mk g := by
  constructor
  · apply s.aChart.symm_apply_eq.mpr; rw [aChart_mk, edgeChart_mk]; rfl
  · apply s.bChart.symm_apply_eq.mpr; rw [bChart_mk, edgeChart_mk]; rfl

def leftEnd (e : s.EOrbits) : s.AOrbits :=
  s.aOrbits.symm (s.eOrbits e).1

def rightEnd (e : s.EOrbits) : s.BOrbits :=
  s.bOrbits.symm (s.eOrbits e).2.1

/-- **Projecting a common-power coset to its two ends commutes with taking kernel orbits.**

For the action of the primitive height kernel on the cyclic-amalgam coset tree, the endpoints
of the orbit of an edge are exactly the orbits of that edge’s two endpoints.

Source: Derived here for the quotient graph and rank posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 33, printed p. 82, referring to Example 1.44, p. 76. -/
lemma quotient_endpoints (e : s.Arcs) :
    s.leftEnd (Quotient.mk _ e) = Quotient.mk _ (s.aEnd e) ∧
      s.rightEnd (Quotient.mk _ e) = Quotient.mk _ (s.bEnd e) := by
  constructor
  · apply s.aOrbits.symm_apply_eq.mpr
    change (s.edgeChart e).2.1 = (s.aChart (s.aChart.symm _)).2
    rw [s.aChart.apply_symm_apply]
  · apply s.bOrbits.symm_apply_eq.mpr
    change (s.edgeChart e).2.2.1 = (s.bChart (s.bChart.symm _)).2
    rw [s.bChart.apply_symm_apply]

private def bipartite {X Y E : Type} (a : E → X) (b : E → Y) : Graph (X ⊕ Y) E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := (u = .inl (a e) ∧ v = .inr (b e)) ∨ (v = .inl (a e) ∧ u = .inr (b e))
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨_, _, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ trivial

def cosetGraph :=
  bipartite s.aEnd s.bEnd

def quotientGraph :=
  bipartite s.leftEnd s.rightEnd

lemma quotient_link (e : s.EOrbits) (x : s.AOrbits) (y : s.BOrbits) :
    s.quotientGraph.IsLink e (.inl x) (.inr y) ↔
      (s.eOrbits e).1 = s.aOrbits x ∧ (s.eOrbits e).2.1 = s.bOrbits y := by
  change
    ((Sum.inl x = Sum.inl (β := s.BOrbits) (s.leftEnd e) ∧
          Sum.inr y = Sum.inr (α := s.AOrbits) (s.rightEnd e)) ∨
        (Sum.inr y = Sum.inl (s.leftEnd e) ∧ Sum.inl x = Sum.inr (s.rightEnd e))) ↔
      _
  simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, or_false]
  rw [leftEnd, rightEnd, Equiv.eq_symm_apply, Equiv.eq_symm_apply]
  exact and_congr eq_comm eq_comm

def parallel (x : s.AOrbits) (y : s.BOrbits) :
    { e : s.EOrbits // s.quotientGraph.IsLink e (.inl x) (.inr y) } ≃ Fin s.D where
  toFun e := (s.eOrbits e.val).2.2
  invFun
    t :=
    ⟨s.eOrbits.symm (s.aOrbits x, s.bOrbits y, t),
      (s.quotient_link ..).mpr (by rw [s.eOrbits.apply_symm_apply]; exact ⟨rfl, rfl⟩)⟩
  left_inv
    e := by
    apply Subtype.ext; apply s.eOrbits.symm_apply_eq.mpr
    obtain ⟨ha, hb⟩ := (s.quotient_link ..).mp e.property
    exact Prod.ext ha.symm (Prod.ext hb.symm rfl)
  right_inv t := congrArg (fun e : s.Edge ↦ e.2.2) (s.eOrbits.apply_symm_apply _)

lemma orbit_counts :
    Nat.card s.AOrbits = s.A ∧ Nat.card s.BOrbits = s.B ∧ Nat.card s.EOrbits = s.L := by
  refine
    ⟨(Nat.card_congr s.aOrbits).trans (Nat.card_fin _),
      (Nat.card_congr s.bOrbits).trans (Nat.card_fin _), ?_⟩
  rw [Nat.card_congr s.eOrbits]; simp [Edge, L]; ring

private lemma free_on_fibre {X Y : Type} [MulAction s.kernel X] (e : X ≃ F × Y)
    (act : ∀ k x, e (k • x) = (s.basis.symm k * (e x).1, (e x).2)) (g : s.kernel) (x : X)
    (h : g • x = x) : g = 1 := by
  apply s.basis.symm.injective; rw [map_one]
  apply mul_right_cancel (b := (e x).1)
  exact (congrArg Prod.fst ((act g x).symm.trans (congrArg e h))).trans (one_mul _).symm

/-- **The primitive height kernel acts freely on both colours of the torus seam tree.**

Let $m,n$ be positive integers. In the primitive height kernel of
$\langle a,b\mid a^m=b^n\rangle$, only the identity fixes a given coset of either cyclic factor.

Source: Derived here for the quotient graph and rank posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 33, printed p. 82, referring to Example 1.44, p. 76. -/
lemma vertex_actions_free (g : s.kernel) :
    (∀ x : s.VA, g • x = x → g = 1) ∧ (∀ y : s.VB, g • y = y → g = 1) :=
  ⟨s.free_on_fibre s.aChart s.a_left g, s.free_on_fibre s.bChart s.b_left g⟩

lemma arc_action_free (g : s.kernel) (e : s.Arcs) (h : g • e = e) : g = 1 :=
  s.free_on_fibre s.edgeChart s.e_left g e h

/-! ## Acyclicity of the coset graph before taking kernel orbits -/

local notation "Wide" => FreeGroup s.Edge
private def ea (u : Fin s.A) : s.Edge :=
  (u, zeroFin s.B, zeroFin s.D)

private def eb (v : Fin s.B) : s.Edge :=
  (zeroFin s.A, v, zeroFin s.D)

private def walkB (v : Fin s.B) : Wide :=
  FreeGroup.of (s.eb v)

private def walkA (u : Fin s.A) : Wide :=
  s.walkB (zeroFin s.B) * (FreeGroup.of (s.ea u))⁻¹

private lemma walkA0 : s.walkA (zeroFin s.A) = 1 :=
  mul_inv_cancel _

-- Read tree paths as words in distinct, oriented edge letters. The two paths from the root
-- to the ends of a non-tree edge turn its letter into a loop. Erasing tree letters recovers
-- the free loop label, so distinct lifted vertices embed in the free Cayley tree on edges.
private def expand : F →* Wide :=
  FreeGroup.lift fun e ↦ s.walkA e.val.1 * FreeGroup.of e.val * (s.walkB e.val.2.1)⁻¹

private def erase : Wide →* F :=
  FreeGroup.lift s.label

private lemma eraseB (v : Fin s.B) : s.erase (s.walkB v) = 1 := by
  change FreeGroup.lift _ (FreeGroup.of _) = _; rw [FreeGroup.lift_apply_of]
  exact s.label_trunk _ ⟨rfl, .inl rfl⟩

private lemma eraseA (u : Fin s.A) : s.erase (s.walkA u) = 1 := by
  rw [walkA, map_mul, map_inv, eraseB]
  change 1 * (FreeGroup.lift _ (FreeGroup.of _))⁻¹ = _
  rw [FreeGroup.lift_apply_of, s.label_trunk _ ⟨rfl, .inr rfl⟩]; simp

private lemma erase_expand (w : F) : s.erase (s.expand w) = w := by
  have eq : s.erase.comp s.expand = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro e; change s.erase (s.expand (FreeGroup.of e)) = FreeGroup.of e
    rw [expand, FreeGroup.lift_apply_of, map_mul, map_mul, map_inv, eraseA, eraseB,
      erase, FreeGroup.lift_apply_of, label, dite_eq_right e.property]
    simp
  exact DFunLike.congr_fun eq w

private lemma arrow_word (e : s.Edge) :
    s.expand (s.label e) * s.walkB e.2.1 = s.walkA e.1 * FreeGroup.of e := by
  classical
  by_cases h : s.Trunk e
  · rw [s.label_trunk _ h, map_one, one_mul]; obtain ⟨u, v, q⟩ := e
    obtain ⟨hq, hu | hv⟩ := h
    · obtain rfl : u = zeroFin s.A := Fin.ext hu
      obtain rfl : q = zeroFin s.D := Fin.ext hq; rw [walkA0, one_mul]; rfl
    · obtain rfl : v = zeroFin s.B := Fin.ext hv
      obtain rfl : q = zeroFin s.D := Fin.ext hq
      change _ = (s.walkB _ * (FreeGroup.of (s.ea u))⁻¹) * FreeGroup.of (s.ea u); group
  · rw [label, dite_eq_right h, expand, FreeGroup.lift_apply_of]; exact inv_mul_cancel_right ..

private def measure : Wide →* Multiplicative ℤ :=
  FreeGroup.lift (fun e ↦ Multiplicative.ofAdd (1 + (e.1.val : ℤ) + e.2.1.val))

private lemma walk_heightB (v : Fin s.B) :
    (s.measure (s.walkB v)).toAdd = 1 + (v.val : ℤ) := by
  rw [walkB, measure, FreeGroup.lift_apply_of]; change 1 + (0 : ℤ) + v.val = _; ring

private lemma walk_heightA (u : Fin s.A) :
    (s.measure (s.walkA u)).toAdd = -(u.val : ℤ) := by
  rw [walkA, map_mul, map_inv]
  change (s.measure (s.walkB _)).toAdd - (s.measure (FreeGroup.of (s.ea u))).toAdd = _
  rw [walk_heightB, measure, FreeGroup.lift_apply_of]
  change 1 + (0 : ℤ) - (1 + (u.val : ℤ) + 0) = _; ring

private def wordV : s.VA ⊕ s.VB → Wide :=
  Sum.elim (fun x ↦ s.expand (s.aChart x).1 * s.walkA (s.aChart x).2)
    (fun y ↦ s.expand (s.bChart y).1 * s.walkB (s.bChart y).2)

private lemma wordV_inj : Injective s.wordV := by
  rintro (x | x) (y | y) h <;> unfold wordV at h <;>
    dsimp only [Sum.elim_inl, Sum.elim_inr] at h
  all_goals
    have w := congrArg s.erase h
    simp only [map_mul, eraseA, eraseB, erase_expand, mul_one] at w
  all_goals
    rw [w] at h
    have ht := congrArg (fun g : Wide ↦ (s.measure g).toAdd) (mul_left_cancel h)
    simp only [walk_heightA, walk_heightB] at ht
  · exact congrArg Sum.inl (s.aChart.injective (Prod.ext w (Fin.ext (by omega))))
  · omega
  · omega
  · exact congrArg Sum.inr (s.bChart.injective (Prod.ext w (Fin.ext (by omega))))

private lemma a_read (e : s.Arcs) :
    s.aChart (s.aEnd e) = ((s.edgeChart e).1, (s.edgeChart e).2.1) :=
  s.aChart.apply_symm_apply _

private lemma b_read (e : s.Arcs) :
    s.bChart (s.bEnd e) =
      ((s.edgeChart e).1 * s.label (s.edgeChart e).2, (s.edgeChart e).2.2.1) :=
  s.bChart.apply_symm_apply _

private lemma edge_word (e : s.Arcs) :
    s.wordV (.inl (s.aEnd e)) * FreeGroup.of (s.edgeChart e).2 =
      s.wordV (.inr (s.bEnd e)) := by
  unfold wordV; dsimp only [Sum.elim_inl, Sum.elim_inr]; rw [a_read, b_read]
  dsimp only; rw [map_mul, mul_assoc, mul_assoc, arrow_word]

private lemma edge_ext (e f : s.Arcs) (ha : s.aEnd e = s.aEnd f)
    (hb : s.bEnd e = s.bEnd f) : e = f := by
  have t := s.edge_word e
  rw [ha, hb, ← s.edge_word f] at t; apply s.edgeChart.injective
  refine Prod.ext ?_ (FreeGroup.of_injective (mul_left_cancel t))
  exact
    (congrArg Prod.fst (s.a_read e)).symm.trans
      ((congrArg (fun x : s.VA ↦ (s.aChart x).1) ha).trans
        (congrArg Prod.fst (s.a_read f)))

instance cosetSimple : s.cosetGraph.Simple where
  not_isLoopAt e x := by rintro (⟨a, b⟩ | ⟨a, b⟩) <;> cases a.symm.trans b
  eq_of_isLink := by
    intro e f x y h k
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      try cases h1
    all_goals exact s.edge_ext _ _ (Sum.inl.inj h1) (Sum.inr.inj h2)

local notation "Tree" => s.cosetGraph.toSimpleGraph
private def av (w : F) (u : Fin s.A) : s.cosetGraph.vertexSet :=
  ⟨.inl (s.aChart.symm (w, u)), trivial⟩

private def bv (w : F) (v : Fin s.B) : s.cosetGraph.vertexSet :=
  ⟨.inr (s.bChart.symm (w, v)), trivial⟩

private lemma cross (w : F) (e : s.Edge) :
    s.cosetGraph.toSimpleGraph.Adj (s.av w e.1) (s.bv (w * s.label e) e.2.1) := by
  rw [Graph.toSimpleGraph_adj_iff]; refine ⟨s.edgeChart.symm (w, e), Or.inl ⟨?_, ?_⟩⟩
  · apply congrArg Sum.inl; change _ = s.aChart.symm _; rw [s.edgeChart.apply_symm_apply]
  · apply congrArg Sum.inr; change _ = s.bChart.symm _; rw [s.edgeChart.apply_symm_apply]

private lemma layer (w : F) (u : Fin s.A) (v : Fin s.B) :
    s.cosetGraph.toSimpleGraph.Reachable (s.av w u) (s.bv w v) := by
  have ha (x : Fin s.A) := (s.cross w (s.ea x)).reachable
  have hb (y : Fin s.B) := (s.cross w (s.eb y)).reachable
  have goA (x : Fin s.A) :
    s.cosetGraph.toSimpleGraph.Reachable (s.av w x) (s.bv w (zeroFin s.B)) := by
    have p := ha x; rw [s.label_trunk (s.ea x) ⟨rfl, .inr rfl⟩, mul_one] at p
    simpa only [ea] using p
  have goB (y : Fin s.B) :
    s.cosetGraph.toSimpleGraph.Reachable (s.av w (zeroFin s.A)) (s.bv w y) := by
    have p := hb y; rw [s.label_trunk (s.eb y) ⟨rfl, .inl rfl⟩, mul_one] at p
    simpa only [eb] using p
  exact (goA u).trans ((goA _).symm.trans (goB v))

private def root (w : F) :=
  s.av w (zeroFin s.A)

private lemma rootA (w : F) (u : Fin s.A) :
    s.cosetGraph.toSimpleGraph.Reachable (s.root w) (s.av w u) :=
  (s.layer w _ (zeroFin s.B)).trans (s.layer ..).symm

private lemma advance (w : F) (e : s.Chord) :
    s.cosetGraph.toSimpleGraph.Reachable (s.root w) (s.root (w * FreeGroup.of e)) := by
  have h : s.label e.val = FreeGroup.of e := by rw [label, dite_eq_right e.property]
  have p := (s.cross w e.val).reachable; rw [h] at p
  exact (s.rootA w _).trans (p.trans (s.layer (w * FreeGroup.of e) _ _).symm)

private lemma connected : s.cosetGraph.toSimpleGraph.Connected := by
  have go (g : F) (w : F) :
    s.cosetGraph.toSimpleGraph.Reachable (s.root w) (s.root (w * g)) := by
    induction g using FreeGroup.induction_on generalizing w with
    | one => rw [mul_one]
    | of e => exact s.advance w e
    | inv_of e _ =>
      have h := s.advance (w * (FreeGroup.of e)⁻¹) e
      rw [inv_mul_cancel_right] at h; exact h.symm
    | mul x y hx hy => rw [← mul_assoc]; exact (hx w).trans (hy _)
  have any (x : s.cosetGraph.vertexSet) :
    s.cosetGraph.toSimpleGraph.Reachable (s.root 1) x := by
    rcases x with ⟨v | v, h⟩
    · have a := go (s.aChart v).1 1; rw [one_mul] at a; apply a.trans
      have b := s.rootA (s.aChart v).1 (s.aChart v).2
      simpa only [av, Prod.mk.eta, Equiv.symm_apply_apply] using b
    · have a := go (s.bChart v).1 1; rw [one_mul] at a; apply a.trans
      have b := s.layer (s.bChart v).1 (zeroFin s.A) (s.bChart v).2
      simpa only [bv, Prod.mk.eta, Equiv.symm_apply_apply, root] using b
  let _ : Nonempty s.cosetGraph.vertexSet := ⟨s.root 1⟩
  exact ⟨fun x y ↦ (any x).symm.trans (any y)⟩

/-- **The cyclic-amalgam coset graph with common-power edges is a tree.**

For positive integers $m,n$, in the group $\langle a,b\mid a^m=b^n\rangle$ use left
cosets of the two cyclic factor
subgroups as vertices and left cosets of $\langle a^m\rangle$ as edges. The edge represented
by $g$ joins the two vertex cosets represented by $g$. The underlying undirected graph is
connected and acyclic.

Source: Derived here for the quotient graph and rank posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 33, printed p. 82, referring to Example 1.44, p. 76. -/
theorem coset_tree : s.cosetGraph.toSimpleGraph.IsTree := by
  let H := SimpleGraph.mulCayley (Set.range (FreeGroup.of : s.Edge → Wide))
  let f : Tree →g H :=
    { toFun := fun v ↦ s.wordV v.val
      map_rel' := by
        rintro x y adj; obtain ⟨e, he⟩ := (Graph.toSimpleGraph_adj_iff ..).mp adj
        apply (SimpleGraph.mulCayley_adj' ..).mpr
        refine
          ⟨fun h ↦ adj.ne (Subtype.ext (s.wordV_inj h)), FreeGroup.of (s.edgeChart e).2,
            mem_range_self _, ?_⟩
        rcases he with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · rw [hx, hy]; exact .inl (s.edge_word _)
        · rw [hx, hy]; exact .inr (s.edge_word _).symm }
  have ht : H.IsTree := (FreeGroupBasis.ofFreeGroup s.Edge).isTree_mulCayley
  exact ⟨s.connected, ht.isAcyclic.comap f (fun _ _ e ↦ Subtype.ext (s.wordV_inj e))⟩

/-! ## The natural height residues and the two power embeddings -/
private def residue {Y : Type} (q : ℕ) (r : ℤ → Y) (sur : Surjective r)
    (eq : ∀ k l, r k = r l ↔ (q : ℤ) ∣ l - k) : Y ≃ ZMod q := by
  let c (y : Y) : ZMod q := ((sur y).choose : ℤ)
  have atR (k : ℤ) : c (r k) = (k : ZMod q) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr ((eq ..).mp (sur _).choose_spec)
  refine Equiv.ofBijective c ⟨?_, ?_⟩
  · intro x y; obtain ⟨i, rfl⟩ := sur x; obtain ⟨j, rfl⟩ := sur y
    rw [atR, atR, eq, ZMod.intCast_eq_intCast_iff_dvd_sub]; exact id
  · intro t; obtain ⟨k, rfl⟩ := ZMod.intCast_surjective t; exact ⟨r k, atR k⟩

private lemma residue_at {Y : Type} (q : ℕ) (r : ℤ → Y) (sur : Surjective r)
    (eq : ∀ k l, r k = r l ↔ (q : ℤ) ∣ l - k) (k : ℤ) :
    residue q r sur eq (r k) = (k : ZMod q) :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr ((eq ..).mp (sur _).choose_spec)

private lemma row_onto : Surjective s.row := fun u ↦
  ⟨s.axisA u, congrArg Prod.fst (s.edge_axisA u)⟩

private lemma col_onto : Surjective s.col := fun v ↦
  ⟨s.axisB v, congrArg (fun e : s.Edge ↦ e.2.1) (s.edge_axisB v)⟩

def aResidue : s.AOrbits ≃ ZMod s.A :=
  s.aOrbits.trans (residue _ s.row s.row_onto s.row_eq)

def bResidue : s.BOrbits ≃ ZMod s.B :=
  s.bOrbits.trans (residue _ s.col s.col_onto s.col_eq)

def eResidue : s.EOrbits ≃ ZMod s.L :=
  s.eOrbits.trans (residue _ s.edge (fun e ↦ ⟨_, s.edge_level e⟩) s.edge_eq)

lemma residues_at (g : G) :
    s.aResidue (Quotient.mk _ (QuotientGroup.mk g)) = ((s.height g).toAdd : ZMod s.A) ∧
      s.bResidue (Quotient.mk _ (QuotientGroup.mk g)) = ((s.height g).toAdd : ZMod s.B) ∧
        s.eResidue (Quotient.mk _ (QuotientGroup.mk g)) =
          ((s.height g).toAdd : ZMod s.L) := by
  rw [← s.en_ht g]
  exact
    ⟨residue_at _ s.row s.row_onto s.row_eq _, residue_at _ s.col s.col_onto s.col_eq _,
      residue_at _ s.edge _ s.edge_eq _⟩

/-- **The ends of a height-kernel edge orbit are the two reductions of its height residue.**

For positive integers $m,n$, write $A=n/\gcd(m,n)$, $B=m/\gcd(m,n)$ and
$L=\operatorname{lcm}(m,n)$. Number edge orbits by
height modulo $L$. For every edge orbit the height of the end stabilized upstairs by a
conjugate of $\langle a\rangle$ is its reduction modulo $A$; at the other end it is the
reduction modulo $B$.

Source: Derived here for the quotient graph and rank posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 33, printed p. 82, referring to Example 1.44, p. 76. -/
lemma endpoint_residues (z : s.EOrbits) :
    s.aResidue (s.leftEnd z) =
        ZMod.castHom (show s.A.val ∣ s.L from ⟨s.D * s.B, by unfold L; ring⟩) (ZMod s.A)
          (s.eResidue z) ∧
      s.bResidue (s.rightEnd z) =
        ZMod.castHom (show s.B.val ∣ s.L from ⟨s.D * s.A, by unfold L; ring⟩) (ZMod s.B)
          (s.eResidue z) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [(s.quotient_endpoints _).1, (s.quotient_endpoints _).2, (s.ends_mk g).1,
    (s.ends_mk g).2, (s.residues_at g).1, (s.residues_at g).2.1, (s.residues_at g).2.2]
  simp

-- Compare the chosen two-generator presentation with Mathlib’s pushout of two power maps.
def powerMaps (b : Bool) : Z →* Z :=
  zpowersHom Z (Multiplicative.ofAdd (if b then (s.n : ℤ) else (s.m : ℤ)))

local notation "P" => Monoid.PushoutI («G» := fun _ : Bool ↦ Z) s.powerMaps
private def pushGen (b : Bool) : P :=
  Monoid.PushoutI.of b (Multiplicative.ofAdd 1)

private lemma p_pow (b : Bool) :
    s.pushGen b ^ (if b then s.n else s.m) =
      Monoid.PushoutI.base s.powerMaps (Multiplicative.ofAdd 1) := by
  unfold pushGen; rw [← map_pow, ← Monoid.PushoutI.of_apply_eq_base s.powerMaps b]
  apply congrArg (Monoid.PushoutI.of b); apply Multiplicative.toAdd.injective
  cases b <;> simp [powerMaps, zpowersHom_apply]

private def intoPush :=
  s.eval (s.pushGen false) (s.pushGen true) ((s.p_pow false).trans (s.p_pow true).symm)

private def leg (b : Bool) : Z →* G :=
  zpowersHom G (if b then s.second else s.first)

private lemma hleg (b : Bool) :
    (s.leg b).comp (s.powerMaps b) = zpowersHom G (s.first ^ s.m) := by
  apply MonoidHom.ext_mint; cases b
  · change
      s.first ^ ((Multiplicative.ofAdd (s.m : ℤ) ^ ((1 : ℤ))).toAdd) =
        (s.first ^ s.m) ^ ((1 : ℤ))
    rw [zpow_one, zpow_one]; exact zpow_natCast ..
  · change
      s.second ^ ((Multiplicative.ofAdd (s.n : ℤ) ^ ((1 : ℤ))).toAdd) =
        (s.first ^ s.m) ^ ((1 : ℤ))
    rw [zpow_one, zpow_one, s.common_power]; exact zpow_natCast ..

private def outPush : P →* G :=
  Monoid.PushoutI.lift s.leg (zpowersHom G (s.first ^ s.m)) s.hleg

private lemma out_gen (b : Bool) :
    s.outPush (s.pushGen b) = if b then s.second else s.first := by
  rw [outPush, pushGen, Monoid.PushoutI.lift_of]; simp [leg, zpowersHom_apply]

private lemma into_a : s.intoPush s.first = s.pushGen false :=
  s.evalA _ _ _

private lemma into_b : s.intoPush s.second = s.pushGen true :=
  s.evalB _ _ _

def pushoutEquiv : G ≃* P := by
  have a : s.outPush.comp s.intoPush = MonoidHom.id G := by
    apply PresentedGroup.ext; rintro (⟨⟩ | ⟨⟩)
    · exact (congrArg s.outPush s.into_a).trans (s.out_gen false)
    · exact (congrArg s.outPush s.into_b).trans (s.out_gen true)
  have b : s.intoPush.comp s.outPush = MonoidHom.id P := by
    apply Monoid.PushoutI.hom_ext_nonempty; intro i; apply MonoidHom.ext_mint
    change s.intoPush (s.outPush (s.pushGen i)) = s.pushGen i; rw [out_gen]; cases i
    · exact s.into_a
    · exact s.into_b
  exact
    { s.intoPush with
      invFun := s.outPush
      left_inv := DFunLike.congr_fun a
      right_inv := DFunLike.congr_fun b }

-- Passage from the original exponents to their coprime reduced steps.
def ofExponents (m n : ℕ+) : Sizes := by
  let d := m.val.gcd n.val; have hd : 0 < d := Nat.gcd_pos_of_pos_left _ m.property
  exact
    ⟨⟨n.val / d, Nat.div_pos (Nat.gcd_le_right _ n.property) hd⟩,
      ⟨m.val / d, Nat.div_pos (Nat.gcd_le_left _ m.property) hd⟩, ⟨d, hd⟩,
      (Nat.coprime_div_gcd_div_gcd hd).symm⟩

lemma exponents (m n : ℕ+) : (ofExponents m n).m = m ∧ (ofExponents m n).n = n := by
  change
    m.val.gcd n.val * (m.val / (m.val.gcd n.val)) = m.val ∧
      m.val.gcd n.val * (n.val / (m.val.gcd n.val)) = n.val
  exact
    ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)⟩

lemma common_period : s.m.lcm s.n = s.L := by
  rw [m, n, Nat.lcm_mul_left, s.cop.symm.lcm_eq_mul]; unfold L; ring

lemma reduced_rank : s.rank = s.D.val * s.B.val * s.A.val + 1 - s.B.val - s.A.val := by
  unfold rank L
  rw [show s.D.val * s.A.val * s.B.val = s.D.val * s.B.val * s.A.val by ring]; omega

lemma height_unique (φ : G →* Z) (ha : φ s.first = Multiplicative.ofAdd (s.A : ℤ))
    (hb : φ s.second = Multiplicative.ofAdd (s.B : ℤ)) : φ = s.height := by
  apply PresentedGroup.ext; intro b; cases b
  · exact ha.trans s.height_first.symm
  · exact hb.trans s.height_second.symm

private lemma original (m n : ℕ) (hm : s.m = m) (hn : s.n = n) :
    ∃ φ : PowerGroup m n →* Z,
      Surjective φ ∧
        φ (PresentedGroup.of false) = Multiplicative.ofAdd (s.A : ℤ) ∧
          φ (PresentedGroup.of true) = Multiplicative.ofAdd (s.B : ℤ) ∧
            Nonempty (FreeGroup (Fin s.rank) ≃* φ.ker) := by
  subst m; subst n
  exact ⟨s.height, s.height_surjective, s.height_first, s.height_second, ⟨s.freeRank⟩⟩

lemma rank_of_exponents (m n : ℕ+) :
    (ofExponents m n).rank = Nat.lcm m n + 1 - m.val / Nat.gcd m n - n.val / Nat.gcd m n := by
  let s := ofExponents m n
  obtain ⟨em, en⟩ := exponents m n
  have hL := s.common_period
  rw [em, en] at hL
  change s.rank = _
  rw [rank, ← hL]
  change _ + 1 - n.val / Nat.gcd m n - m.val / Nat.gcd m n = _
  omega

/-- **The primitive height kernel in a two-power cyclic amalgam is free of explicit rank.**

Let $m,n$ be positive, $d=\gcd(m,n)$ and $L=\operatorname{lcm}(m,n)$. In $G=\langle a,b\mid
a^m=b^n\rangle$, the height map to the integers taking $a$ to $n/d$ and $b$ to $m/d$ is
surjective. Its kernel is a free group on $L-m/d-n/d+1$ generators.

Source: The quotient graph and rank are posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 33, printed p. 82, referring to Example 1.44, p. 76. -/
theorem height_kernel (m n : ℕ+) :
    let d := Nat.gcd m n
    ∃ φ : PowerGroup m n →* Z,
      Surjective φ ∧
        φ (PresentedGroup.of false) = Multiplicative.ofAdd ((n.val / d : ℕ) : ℤ) ∧
          φ (PresentedGroup.of true) = Multiplicative.ofAdd ((m.val / d : ℕ) : ℤ) ∧
            Nonempty
              (FreeGroup (Fin (Nat.lcm m n + 1 - m.val / d - n.val / d)) ≃* φ.ker) := by
  let s := ofExponents m n
  obtain ⟨em, en⟩ := exponents m n
  have rank := rank_of_exponents m n
  obtain ⟨φ, sur, a, b, free⟩ := s.original _ _ em en; refine ⟨φ, sur, a, b, ?_⟩
  rw [← rank]; exact free

/-- **Each height-kernel basis element has a four-block word in the cyclic factors.**

Let $m,n$ be positive integers, $d=\gcd(m,n)$, $A=n/d$ and $B=m/d$. For each non-tree
edge $(u,v,q)$ the corresponding
basis generator in $\langle a,b\mid a^m=b^n\rangle$ is $(b^u a^{v+Bq})(a^v b^{u+Aq})^{-1}$.
This includes additional parallel copies between vertices already joined by a spanning-tree
edge.

Source: Derived here for the quotient graph and rank posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 33, printed p. 82, referring to Example 1.44, p. 76. -/
lemma chord_word (e : s.Chord) :
    (s.basis (FreeGroup.of e)).val =
      (s.second ^ (e.val.1.val : ℤ) *
          s.first ^ ((e.val.2.1.val : ℤ) + (s.B : ℤ) * e.val.2.2.val)) *
        (s.first ^ (e.val.2.1.val : ℤ) *
            s.second ^ ((e.val.1.val : ℤ) + (s.A : ℤ) * e.val.2.2.val))⁻¹ :=
  (s.basis_letter e).trans (s.seam_level e.val)

lemma chord_nontrivial (e : s.Chord) : s.basis (FreeGroup.of e) ≠ 1 := by
  rw [← s.basis.map_one, s.basis.injective.ne_iff]; exact FreeGroup.of_ne_one _

private def aStar (x : s.VA) : { e : s.Arcs // s.aEnd e = x } ≃ Fin s.B × Fin s.D where
  toFun e := (s.edgeChart e.val).2.2
  invFun
    p :=
    ⟨s.edgeChart.symm ((s.aChart x).1, (s.aChart x).2, p), by
      apply s.aChart.injective
      rw [a_read, s.edgeChart.apply_symm_apply]⟩
  left_inv
    e := by
    apply Subtype.ext; apply s.edgeChart.symm_apply_eq.mpr
    have h := (s.a_read e.val).symm.trans (congrArg s.aChart e.property)
    exact Prod.ext (congrArg Prod.fst h).symm (Prod.ext (congrArg Prod.snd h).symm rfl)
  right_inv p := congrArg (fun v : F × s.Edge ↦ v.2.2) (s.edgeChart.apply_symm_apply _)

private def bStar (x : s.VB) : { e : s.Arcs // s.bEnd e = x } ≃ Fin s.A × Fin s.D where
  toFun e := ((s.edgeChart e.val).2.1, (s.edgeChart e.val).2.2.2)
  invFun
    p :=
    let e : s.Edge := (p.1, (s.bChart x).2, p.2)
    ⟨s.edgeChart.symm ((s.bChart x).1 * (s.label e)⁻¹, e), by
      apply s.bChart.injective
      rw [b_read, s.edgeChart.apply_symm_apply]
      exact Prod.ext (inv_mul_cancel_right ..) rfl⟩
  left_inv
    z := by
    apply Subtype.ext; apply s.edgeChart.symm_apply_eq.mpr
    have h := (s.b_read z.val).symm.trans (congrArg s.bChart z.property)
    have k := (congrArg Prod.snd h).symm; dsimp only [Prod.snd] at k; rw [k]
    exact
      Prod.ext
        ((congrArg (fun w : F ↦ w * (s.label (s.edgeChart z.val).2)⁻¹)
              (congrArg Prod.fst h).symm).trans
          (mul_inv_cancel_right ..))
        rfl
  right_inv
    p :=
    congrArg (fun v : F × s.Edge ↦ (v.2.1, v.2.2.2)) (s.edgeChart.apply_symm_apply _)

/-- **The two vertex valences in the torus seam coset tree are the two exponents.**

For $G=\langle a,b\mid a^m=b^n\rangle$ with positive exponents, exactly $m$ edge cosets meet
each vertex of the $a$ factor, and exactly $n$ meet each vertex of the $b$ factor. These are
counts before taking orbits under the height kernel.

Source: Derived here for the quotient graph and rank posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 33, printed p. 82, referring to Example 1.44, p. 76. -/
lemma valences (a : s.VA) (b : s.VB) :
    Nat.card { e : s.Arcs // s.aEnd e = a } = s.m ∧
      Nat.card { e : s.Arcs // s.bEnd e = b } = s.n := by
  constructor
  · rw [Nat.card_congr (s.aStar a), Nat.card_prod, Nat.card_fin, Nat.card_fin, m,
      mul_comm]
  · rw [Nat.card_congr (s.bStar b), Nat.card_prod, Nat.card_fin, Nat.card_fin, n,
      mul_comm]

/-- **The height-kernel quotient of the torus seam tree is a complete bipartite multigraph.**

For positive integers $m,n$, let $G=\langle a,b\mid a^m=b^n\rangle$ and $d=\gcd(m,n)$.
Take the kernel of the primitive
integer height. In its quotient of the bipartite coset tree, colour $a$ denotes cosets of
$\langle a\rangle$ and colour $b$ denotes cosets of $\langle b\rangle$. There are $n/d$
vertices of colour $a$ and $m/d$ of colour $b$. Each pair of opposite colours is joined by
exactly $d$ distinct edges.

Source: The quotient graph and rank are posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 33, printed p. 82, referring to Example 1.44, p. 76. -/
theorem original_counts (m n : ℕ+) :
    let s := ofExponents m n
    let d := Nat.gcd m n
    Nat.card s.AOrbits = n.val / d ∧
      Nat.card s.BOrbits = m.val / d ∧
        ∀ a : s.AOrbits,
          ∀ b : s.BOrbits,
            Nat.card { e : s.EOrbits // s.quotientGraph.IsLink e (.inl a) (.inr b) } =
              d :=
  ⟨(ofExponents m n).orbit_counts.1, (ofExponents m n).orbit_counts.2.1, fun a b ↦
    (Nat.card_congr ((ofExponents m n).parallel a b)).trans (Nat.card_fin _)⟩

end Sizes
end TorusSeam
