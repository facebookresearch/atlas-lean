/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.DeriveFintype

/-!
# A periodic group with finite centralizers of non-identity elements

Infinitely many distinct finite subgroups can share a non-identity element even when
no non-identity element has infinite centralizer.
-/

namespace MathlibExt.GroupTheory.PeriodicGroupInfiniteCentralizerKourovka2Problem75Wanted

@[expose] public section

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.75 (S. P.
Strunkov). UnsolvedMath record UM-00700145 (`KOU-2.75`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

The family is an infinite set of (distinct) finite subgroups: with repetitions allowed, a single
finite subgroup of a finite group would qualify and the question would be trivial. Periodic is
`IsMulTorsion G`.
-/

/-- Kourovka 2.75 (S. P. Strunkov): if a periodic group `G` contains infinitely many distinct
finite subgroups whose intersection is non-trivial, then some non-identity element of `G` has an
infinite centralizer. -/
def periodicGroupHasInfiniteCentralizer : Prop :=
  ∀ (G : Type) [Group G], IsMulTorsion G →
    (∃ 𝓕 : Set (Subgroup G), 𝓕.Infinite ∧ (∀ H ∈ 𝓕, Finite H) ∧ (⨅ H ∈ 𝓕, H) ≠ ⊥) →
      ∃ g : G, g ≠ 1 ∧ (Subgroup.centralizer {g} : Set G).Infinite

end

section

variable {G H K : Type} [Group G] [Group H] [Group K]

structure Geometry (G : Type) [Group G] where
  d : G → G → ℕ
  zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  left : ∀ x y z, d (x * y) (x * z) = d y z
  proper : ∀ n, {x | d 1 x ≤ n}.Finite
  δ : ℕ
  path : ∀ x y i, i ≤ d x y → ∃ z, d x z ≤ i + δ ∧ d z y + i ≤ d x y + δ
  four : ∀ a b c e, d a c + d b e ≤ max (d a b + d c e) (d a e + d b c) + δ

structure Good (G : Type) [Group G] : Prop where
  geom : Nonempty (Geometry G)
  odd : ∀ x : G, x ^ 2 = 1 → x = 1
  small : ∀ x : G, x ≠ 1 → IsOfFinOrder x → {y | Commute x y}.Finite

structure Safe (f : G →* H) : Prop where
  keep : ∀ x, IsOfFinOrder x → f x = 1 → x = 1
  lift : ∀ x, x ≠ 1 → IsOfFinOrder x → ∀ y, Commute (f x) y → ∃ z, Commute x z ∧ f z = y

-- Three torsion properties needed from a long cyclic filling. The second (`old`)
-- concerns equal images, not arbitrary lifts of arbitrary subgroups.
structure Filling (f : G →* H) (P : Subgroup H) : Prop where
  geom : Nonempty (Geometry H)
  keep : ∀ u, IsOfFinOrder u → f u = 1 → u = 1
  old : ∀ u v, IsOfFinOrder u → IsOfFinOrder v → f u = f v →
    ∃ k, f k = 1 ∧ k * u * k⁻¹ = v
  classify : ∀ y, IsOfFinOrder y → (∃ u, IsOfFinOrder u ∧ f u = y) ∨
    ∃ t, t * y * t⁻¹ ∈ P
  odd : ∀ y ∈ P, y ^ 2 = 1 → y = 1
  finite : Finite P
  separated : ∀ y ∈ P, y ≠ 1 → ∀ z, z * y * z⁻¹ ∈ P → z ∈ P

lemma Filling.safe {f : G →* H} {P : Subgroup H} (p : Filling f P)
    (sur : Function.Surjective f) : Safe f := by
  refine ⟨p.keep, ?_⟩
  intro x _ hx y hy
  obtain ⟨b, rfl⟩ := sur y
  obtain ⟨k, hk, h⟩ := p.old x (b * x * b⁻¹) hx ((MulAut.conj b).toMonoidHom.isOfFinOrder hx) (by
    rw [map_mul, map_mul, map_inv, ← hy.eq, mul_inv_cancel_right])
  refine ⟨k⁻¹ * b, ?_, by simp [hk]⟩
  change x * (k⁻¹ * b) = k⁻¹ * b * x
  calc
    _ = k⁻¹ * (k * x * k⁻¹) * b := by group
    _ = _ := by rw [h]; group

lemma Filling.good {f : G →* H} {P : Subgroup H} (p : Filling f P)
    (sur : Function.Surjective f) (h : Good G) : Good H := by
  refine ⟨p.geom, ?_, ?_⟩
  · intro y hy
    rcases p.classify y (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hy⟩) with
      ⟨u, hu, rfl⟩ | ⟨t, ht⟩
    · have h2 := h.odd u (p.keep (u ^ 2) hu.pow (by rw [map_pow, hy]))
      rw [h2, map_one]
    · have he := p.odd _ ht (by rw [conj_pow, hy]; group)
      calc
        y = t⁻¹ * (t * y * t⁻¹) * t := by group
        _ = 1 := by rw [he]; group
  · intro y yn hy
    rcases p.classify y hy with ⟨u, hu, rfl⟩ | ⟨t, ht⟩
    · have un : u ≠ 1 := by rintro rfl; simp at yn
      apply ((h.small _ un hu).image f).subset
      exact fun z hz => (p.safe sur).lift _ un hu z hz
    · have hn : t * y * t⁻¹ ≠ 1 := by
        intro e
        apply yn
        calc
          y = t⁻¹ * (t * y * t⁻¹) * t := by group
          _ = 1 := by rw [e]; group
      let := p.finite
      apply ((Set.toFinite (P : Set H)).image (fun z => t⁻¹ * z * t)).subset
      intro z hz
      change Commute y z at hz
      refine ⟨t * z * t⁻¹, p.separated _ ht hn _ ?_, by group⟩
      convert ht using 1
      calc
        _ = t * (z * y) * z⁻¹ * t⁻¹ := by group
        _ = _ := by rw [← hz.eq]; group

namespace Geometry

variable (D : Geometry G)

lemma self (x : G) : D.d x x = 0 := (D.zero _ _).mpr rfl

lemma norm_eq (x y : G) : D.d 1 (x⁻¹ * y) = D.d x y := by
  rw [← D.left x, mul_one, mul_inv_cancel_left]

lemma displacement (x y : G) : D.d 1 (y⁻¹ * x * y) = D.d y (x * y) := by
  rw [mul_assoc, D.norm_eq]

lemma unbounded (x : G) (hx : ¬IsOfFinOrder x) (R : ℕ) : ∃ n : ℕ, R < D.d 1 (x ^ n) := by
  by_contra! h
  have fin := (D.proper R).subset (show Set.range (fun n : ℕ => x ^ n) ⊆ _ from by
    rintro _ ⟨n, rfl⟩; exact h n)
  exact (Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.mpr hx)) fin

-- Displacement by a fixed x bounds how much conjugation can shorten any power of x.
lemma short_control (x : G) (r : ℕ) : ∃ R, ∀ p, D.d p (x * p) ≤ r →
    ∀ n : ℕ, D.d 1 (x ^ n) ≤ D.d p (x ^ n * p) + R := by
  classical
  let c (p : G) := p⁻¹ * x * p
  have fin : ((Set.range c) ∩ {u | D.d 1 u ≤ r}).Finite := (D.proper r).inter_of_right _
  have b := (fin.image (fun u => D.d 1 (Function.invFun c u))).bddAbove
  obtain ⟨R, hb⟩ := b
  refine ⟨2 * R, ?_⟩
  intro p hp n
  let q := Function.invFun c (c p)
  have hc : D.d 1 (c p) ≤ r := by unfold c; rwa [D.displacement]
  have hq : D.d 1 q ≤ R := hb (show D.d 1 q ∈ _ from ⟨c p, ⟨⟨p, rfl⟩, hc⟩, rfl⟩)
  have eq : c q = c p := Function.invFun_eq ⟨p, rfl⟩
  have e := congrArg (fun a => a ^ n) eq
  change (q⁻¹ * x * q) ^ n = (p⁻¹ * x * p) ^ n at e
  have e' (v : G) : (v⁻¹ * x * v) ^ n = v⁻¹ * x ^ n * v := by
    have t : (v⁻¹ * x * (v⁻¹)⁻¹) ^ n = v⁻¹ * x ^ n * (v⁻¹)⁻¹ := conj_pow
    simpa only [inv_inv] using t
  rw [e', e'] at e
  have de : D.d q (x ^ n * q) = D.d p (x ^ n * p) := by
    rw [← D.displacement, ← D.displacement _ p, e]
  have a := D.tri 1 q (x ^ n)
  have b := D.tri q (x ^ n * q) (x ^ n)
  rw [de, D.symm (x ^ n * q)] at b
  have hq' := hq
  rw [← D.left (x ^ n) 1 q, mul_one] at hq'
  omega

lemma almost_double (x : G) : ∃ R, ∀ n : ℕ, D.d 1 (x ^ n) > R →
    2 * D.d 1 (x ^ n) ≤ D.d 1 (x ^ n * x ^ n) + R := by
  obtain ⟨R, hr⟩ := D.short_control x (2 * D.d 1 x + 4 * D.δ + 2)
  refine ⟨R + 5 * D.δ + 3, ?_⟩
  intro n hn
  let a := x ^ n
  let l := D.d 1 a
  obtain ⟨p, h₁, h₂⟩ := D.path 1 a (l / 2) (by unfold l; omega)
  have h₃ := D.four 1 p a (x * p)
  have h₄ := D.tri 1 x (x * p)
  have h₅ := D.tri a (x * a) (x * p)
  rw [show D.d x (x * p) = D.d 1 p by rw [← D.left x 1 p, mul_one]] at h₄
  rw [D.left, show x * a = a * x from (Commute.self_pow x n).eq] at h₅
  have e : D.d a (a * x) = D.d 1 x := by rw [← D.left a 1 x, mul_one]
  rw [e, D.symm a p] at h₅
  rw [D.symm a (x * p)] at h₃
  have low : D.d 1 a ≤ D.d p (a * p) + R := hr p (by
    rw [D.symm (x * p) a] at h₃
    unfold l at *
    omega) n
  have b := D.four 1 a (a * p) (a * a)
  have c := D.four 1 p a (a * p)
  have d : D.d a (a * p) = D.d 1 p := by rw [← D.left a 1 p, mul_one]
  have g : D.d a (a * a) = D.d 1 a := by rw [← D.left a 1 a, mul_one]
  rw [D.left a p a, d, g] at b
  rw [d] at c
  change D.d 1 a > _ at hn
  change 2 * D.d 1 a ≤ D.d 1 (a * a) + _
  unfold l at *
  omega

lemma along (x : G) (m n : ℕ) : D.d (x ^ m) (x ^ (m + n)) = D.d 1 (x ^ n) := by
  rw [pow_add, ← D.left (x ^ m) 1, mul_one]

-- Four-point propagation of a long almost-straight double segment.
lemma progress (a : G) (B : ℕ) (big : 2 * B + 4 * D.δ + 1 ≤ D.d 1 a)
    (dbl : 2 * D.d 1 a ≤ D.d 1 (a * a) + B) (n : ℕ) :
    D.d 1 (a ^ n) + D.d 1 a ≤ D.d 1 (a ^ (n + 1)) + (B + D.δ) := by
  induction n with
  | zero => simp [D.self]
  | succ n ih =>
    have h := D.four 1 (a ^ n) (a ^ (n + 1)) (a ^ (n + 2))
    rw [D.along, D.along, D.along a (n + 1) 1, pow_one, pow_two, show n + 2 = n + 1 + 1 by rfl] at h
    omega

lemma add_lower (a : G) (B : ℕ) (big : 2 * B + 4 * D.δ + 1 ≤ D.d 1 a)
    (dbl : 2 * D.d 1 a ≤ D.d 1 (a * a) + B) (m n : ℕ) :
    D.d 1 (a ^ m) + D.d 1 (a ^ n) ≤ D.d 1 (a ^ (m + n)) + (B + 2 * D.δ) := by
  cases n with
  | zero => simp [D.self]
  | succ n =>
    have h := D.four 1 (a ^ m) (a ^ (m + 1)) (a ^ (m + (n + 1)))
    rw [D.along a m (n + 1), D.along a m 1, pow_one,
      show m + (n + 1) = m + 1 + n by omega, D.along a (m + 1) n] at h
    rw [show m + (n + 1) = m + 1 + n by omega]
    have := D.progress a B big dbl m
    have := D.progress a B big dbl n
    omega

structure Straight (a : G) (K : ℕ) : Prop where
  large : 10 * (K + D.δ + 1) ≤ D.d 1 a
  add : ∀ n m : ℕ, D.d 1 (a ^ n) + D.d 1 (a ^ m) ≤ D.d 1 (a ^ (n + m)) + K

lemma straight_power (x : G) (hx : ¬IsOfFinOrder x) :
    ∃ n : ℕ, 0 < n ∧ ∃ K, Straight D (x ^ n) K := by
  obtain ⟨B, hb⟩ := D.almost_double x
  obtain ⟨n, hn⟩ := D.unbounded x hx (10 * (B + 2 * D.δ + D.δ + 1))
  have nn : 0 < n := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e, pow_zero, D.self] at hn
    omega
  refine ⟨n, nn, B + 2 * D.δ, hn.le, ?_⟩
  exact D.add_lower _ B (by omega) (hb n (by omega))

lemma mul_left_norm (a x : G) : D.d a (a * x) = D.d 1 x := by
  rw [← D.left a 1 x, mul_one]

lemma right_comm {a g : G} (h : Commute g a) (n m : ℕ) :
    D.d (a ^ n * g) (a ^ m * g) = D.d (a ^ n) (a ^ m) := by
  rw [← (h.pow_right n).eq, ← (h.pow_right m).eq, D.left]

variable {D} {a : G} {k : ℕ}

lemma Straight.growth (s : Straight D a k) (n : ℕ) : n ≤ D.d 1 (a ^ n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := s.add n 1
    rw [pow_one] at h
    have := s.large
    omega

lemma Straight.approx_mid (s : Straight D a k) (g : G) (comm : Commute g a)
    (n : ℕ) (far : 2 * D.d 1 g + 2 * k + 5 * D.δ + 1 ≤ n) :
    D.d 1 (a ^ n * g) + D.d (a ^ n * g) (a ^ (n+n)) ≤ D.d 1 (a ^ (n+n)) + 2 * k + 3 * D.δ := by
  let p := a ^ n * g
  let b := a ^ (n+n)
  have e : D.d g p = D.d 1 (a ^ n) := by unfold p; rw [← (comm.pow_right n).eq, D.mul_left_norm]
  have e' : D.d p (b * g) = D.d 1 (a ^ n) := by unfold p b; rw [D.right_comm comm, D.along]
  have e'' : D.d g (b * g) = D.d 1 b := by unfold b; rw [← (comm.pow_right _).eq, D.mul_left_norm]
  have L := s.growth n
  have h := s.add n n
  have f := D.four 1 g p (b * g)
  have f' := D.four b g p (b * g)
  have f'' := D.four 1 g (b * g) b
  have u := D.tri 1 (b * g) b
  have u' := D.tri 1 g b
  rw [D.symm (b * g), D.mul_left_norm] at u
  rw [e, e', e''] at f
  rw [e, e', e'', D.mul_left_norm, D.symm b p, D.symm b g] at f'
  rw [e'', D.symm (b * g), D.mul_left_norm] at f''
  unfold b p at *
  omega

lemma Straight.close (s : Straight D a k) (g : G) (comm : Commute g a) :
    ∃ b ∈ Subgroup.zpowers a, D.d b g ≤ 5 * k + 5 * D.δ + D.d 1 a := by
  let n := 2 * D.d 1 g + 2 * k + 5 * D.δ + 1
  have h := s.approx_mid g comm n le_rfl
  let p := a ^ n * g
  let t := min (D.d 1 p) (D.d 1 (a ^ (n+n)))
  have exists_m : ∃ m : ℕ, t ≤ D.d 1 (a ^ m) := ⟨n+n, min_le_right _ _⟩
  classical
  let m := Nat.find exists_m
  have mt : t ≤ D.d 1 (a ^ m) := Nat.find_spec exists_m
  have upper : D.d 1 (a ^ m) ≤ t + D.d 1 a := by
    by_cases e : m = 0
    · simp [e, D.self]
    have l : D.d 1 (a ^ (m - 1)) < t := lt_of_not_ge (Nat.find_min exists_m
      (show m - 1 < m by omega))
    have u := D.tri 1 (a ^ (m - 1)) (a ^ m)
    have d := D.along a (m - 1) 1
    rw [pow_one, Nat.sub_add_cancel (by omega : 1 ≤ m)] at d
    omega
  have le : m ≤ n+n := Nat.find_min' exists_m (min_le_right _ _)
  have h₁ := s.add m (n+n-m)
  have h₂ := D.along a m (n+n-m)
  rw [Nat.add_sub_of_le le] at h₁ h₂
  have f := D.four 1 (a ^ m) (a ^ (n+n)) p
  rw [D.symm (a ^ (n+n)) p, h₂] at f
  refine ⟨(a ^ n)⁻¹ * a ^ m, mul_mem (inv_mem (pow_mem (Subgroup.mem_zpowers a) _))
      (pow_mem (Subgroup.mem_zpowers a) _), ?_⟩
  rw [← D.left (a ^ n), mul_inv_cancel_left]
  unfold t at mt upper
  unfold p at mt upper f
  omega

end Geometry

lemma cyclic_of_central_zpowers (a : G) (ctr : a ∈ Subgroup.center G)
    [idx : (Subgroup.zpowers a).FiniteIndex] (ht : ∀ x : G, IsOfFinOrder x → x = 1) :
    IsCyclic G := by
  let S := Subgroup.zpowers a
  have le : S ≤ Subgroup.center G := Subgroup.zpowers_le.mpr ctr
  let : CommGroup S := IsCyclic.commGroup
  let f := MonoidHom.id S
  apply isCyclic_of_injective (MonoidHom.transfer f)
  rw [injective_iff_map_eq_one]
  intro x e
  have key : ∀ k : ℕ, ∀ y : G, y⁻¹ * x ^ k * y ∈ S → y⁻¹ * x ^ k * y = x ^ k := by
    intro k y h
    have u := Subgroup.mem_center_iff.mp (le h) y
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at u
    exact mul_right_cancel u.symm
  rw [MonoidHom.transfer_eq_pow f x key] at e
  exact ht _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨S.index, Subgroup.index_pos,
    congrArg (fun y : S => y.val) e⟩)

lemma Good.no_torsion {x y : G} (h : Good G) (hx : ¬ IsOfFinOrder x) (hy : Commute y x)
    (ht : IsOfFinOrder y) : y = 1 := by
  by_contra ne
  apply Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.mpr hx)
  exact (h.small y ne ht).subset (by rintro _ ⟨n, rfl⟩; exact hy.pow_right n)

lemma Good.centralizer_cyclic (h : Good G) (x : G) (hx : ¬ IsOfFinOrder x) :
    IsCyclic (Subgroup.centralizer {x}) := by
  let Z := Subgroup.centralizer {x}
  obtain ⟨D⟩ := h.geom
  obtain ⟨n, _, k, s⟩ := D.straight_power x hx
  let a : Z := ⟨x ^ n, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.self_pow x n).symm⟩
  have ctr : a ∈ Subgroup.center Z := Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext ((Subgroup.mem_centralizer_singleton_iff.mp y.property).pow_right n).eq
  let S := Subgroup.zpowers a
  let q : Z → Z ⧸ S := QuotientGroup.mk
  let R := 5 * k + 5 * D.δ + D.d 1 (x ^ n)
  have small := (D.proper R).preimage (f := fun z : Z => z.val) Subtype.val_injective.injOn
  have cover : Set.univ ⊆ q '' ((fun z : Z => z.val) ⁻¹' {u : G | D.d 1 u ≤ R}) := by
    intro u _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨b, ⟨m, rfl⟩, e⟩ := s.close g.val
      ((Subgroup.mem_centralizer_singleton_iff.mp g.property).pow_right n)
    refine ⟨(a ^ m)⁻¹ * g, ?_, ?_⟩
    · change D.d 1 (((x ^ n) ^ m)⁻¹ * g.val) ≤ R
      rwa [D.norm_eq]
    · apply QuotientGroup.eq.mpr
      have c := Subgroup.mem_center_iff.mp (Subgroup.zpowers_le.mpr ctr
        (show a ^ m ∈ S from Subgroup.zpow_mem_zpowers a _)) g⁻¹
      rw [mul_inv_rev, inv_inv, c, inv_mul_cancel_right]
      exact Subgroup.zpow_mem_zpowers _ _
  have : Finite (Z ⧸ S) := Set.finite_univ_iff.mp ((small.image q).subset cover)
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  apply cyclic_of_central_zpowers a ctr
  intro y hy
  exact Subtype.ext (h.no_torsion hx (Subgroup.mem_centralizer_singleton_iff.mp y.property)
    (Z.subtype.isOfFinOrder hy))

lemma Good.comm_trans (h : Good G) {x y z : G} (hy : ¬ IsOfFinOrder y)
    (e : Commute x y) (e' : Commute y z) : Commute x z := by
  let Z := Subgroup.centralizer {y}
  let : IsCyclic Z := h.centralizer_cyclic y hy
  let : CommGroup Z := IsCyclic.commGroup
  exact congrArg (fun b : Z => b.val)
    (mul_comm (⟨x, Subgroup.mem_centralizer_singleton_iff.mpr e⟩ : Z)
      (⟨z, Subgroup.mem_centralizer_singleton_iff.mpr e'.symm⟩ : Z))

lemma Good.conj_mem (h : Good G) {x y z b : G} (hx : ¬ IsOfFinOrder x)
    (hy : Commute y x) (nz : y ≠ 1) (conj : Commute (z * y * z⁻¹) x)
    (hb : Commute b x) : Commute (z * b * z⁻¹) x := by
  have nt : ¬IsOfFinOrder (z * y * z⁻¹) := by
    intro e
    have eq := h.no_torsion hx conj e
    apply nz
    calc
      _ = z⁻¹ * (z * y * z⁻¹) * z := by group
      _ = 1 := by rw [eq]; group
  exact h.comm_trans nt ((h.comm_trans hx hb hy.symm).map (MulAut.conj z).toMonoidHom) conj

lemma Good.malnormal (h : Good G) {x y z : G} (hx : ¬ IsOfFinOrder x)
    (hy : Commute y x) (nz : y ≠ 1) (conj : Commute (z * y * z⁻¹) x) : Commute z x := by
  let Z := Subgroup.centralizer {x}
  have : IsCyclic Z := h.centralizer_cyclic x hx
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Z)
  have generator : ∀ w : G, Commute w x → ∃ m : ℤ, g.val ^ m = w := by
    intro w hw
    obtain ⟨m, e⟩ := hg ⟨w, Subgroup.mem_centralizer_singleton_iff.mpr hw⟩
    exact ⟨m, congrArg (fun u : Z => u.val) e⟩
  have cg := Subgroup.mem_centralizer_singleton_iff.mp g.property
  have ng : ¬IsOfFinOrder g.val := by
    intro e
    obtain ⟨m, hm⟩ := generator x (Commute.refl x)
    rw [h.no_torsion hx cg e, one_zpow] at hm
    exact hx (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, by rw [pow_one, ← hm]⟩)
  obtain ⟨m, em⟩ := generator _ (h.conj_mem hx hy nz conj cg)
  have nt : z * y * z⁻¹ ≠ 1 := by
    intro eq
    apply nz
    calc
      _ = z⁻¹ * (z * y * z⁻¹) * z := by group
      _ = 1 := by rw [eq]; group
  have e : z⁻¹ * (z * y * z⁻¹) * (z⁻¹)⁻¹ = y := by group
  obtain ⟨n, en⟩ := generator _ (h.conj_mem (z := z⁻¹) hx conj nt (by rw [e]; exact hy) cg)
  have eq : m * n = 1 := by
    apply injective_zpow_iff_not_isOfFinOrder.mpr ng
    change g.val ^ (m*n) = g.val ^ (1 : ℤ)
    rw [zpow_mul, em, conj_zpow, en, zpow_one]; group
  have hm : IsUnit m := ⟨⟨m, n, eq, by rw [mul_comm, eq]⟩, rfl⟩
  have e2 : Commute (z ^ 2) g.val := by
    rcases Int.isUnit_iff.mp hm with eq | eq
    · rw [eq, zpow_one] at em
      exact (show Commute z g.val from by
        change z * g.val = g.val * z
        calc
          _ = (z * g.val * z⁻¹) * z := by group
          _ = _ := by rw [← em]).pow_left 2
    · rw [eq, zpow_neg_one] at em
      change z ^ 2 * g.val = g.val * z ^ 2
      calc
        _ = z * (z * g.val * z⁻¹) * z := by rw [pow_two]; group
        _ = z * g.val⁻¹ * z := by rw [← em]
        _ = (z * g.val * z⁻¹)⁻¹ * z ^ 2 := by rw [pow_two]; group
        _ = _ := by rw [← em, inv_inv]
  have e3 := h.comm_trans ng e2 cg
  by_cases h2 : IsOfFinOrder (z ^ 2)
  · rw [h.odd z (h.no_torsion hx e3 h2)]; exact Commute.one_left _
  exact h.comm_trans h2 (Commute.self_pow _ _) e3

namespace Axis

variable {D : Geometry G} {Z : Subgroup G}

abbrev Mal (Z : Subgroup G) := ∀ y ∈ Z, y ≠ 1 → ∀ z, z * y * z⁻¹ ∈ Z → z ∈ Z

def Line (Z : Subgroup G) (u v : G) := u⁻¹ * v ∈ Z

variable {a b c x y u v p q : G}

lemma Line.self (Z : Subgroup G) (a : G) : Line Z a a := by simp [Line]
lemma Line.symm (h : Line Z a b) : Line Z b a := by simpa [Line] using Z.inv_mem h
lemma Line.trans (h : Line Z a b) (e : Line Z b c) : Line Z a c := by
  simpa [Line, mul_assoc] using Z.mul_mem h e
lemma Line.left (h : Line Z a b) (g : G) : Line Z (g * a) (g * b) := by
  simpa [Line, mul_assoc] using h

-- The intersection of two bounded thickenings of distinct cosets has bounded diameter.
lemma overlap (D : Geometry G) (mal : Mal Z) (R : ℕ) :
    ∃ K, ∀ a b x y : G, Line Z a b → Line Z x y → ¬ Line Z a x →
      D.d a x ≤ R → D.d b y ≤ R → D.d a b ≤ K := by
  classical
  let good (t : G × G) (z : G) := z ∈ Z ∧ t.1⁻¹ * z * t.2 ∈ Z
  let rep (t : G × G) := if h : ∃ z, good t z then h.choose else 1
  have h := (((D.proper R).prod (D.proper R)).image (fun t => D.d 1 (rep t))).bddAbove
  obtain ⟨K,hK⟩ := h
  refine ⟨K, fun a b x y h₁ h₂ ne ax by' => ?_⟩
  let t := (a⁻¹ * x, b⁻¹ * y)
  have ok : good t (a⁻¹ * b) := by
    refine ⟨h₁, ?_⟩
    change (a⁻¹ * x)⁻¹ * (a⁻¹ * b) * (b⁻¹ * y) ∈ Z
    rw [show (a⁻¹ * x)⁻¹ * (a⁻¹ * b) * (b⁻¹ * y) = x⁻¹ * y by group]
    exact h₂
  have ok' : good t (rep t) := by
    unfold rep
    split
    · exact Exists.choose_spec _
    · exact False.elim (by grind)
  have eq : rep t = a⁻¹ * b := by
    by_contra e
    have hn : rep t * (a⁻¹ * b)⁻¹ ≠ 1 := mt mul_inv_eq_one.mp e
    have c := mal _ (Z.mul_mem ok'.1 (Z.inv_mem ok.1)) hn t.1⁻¹ (by
      convert Z.mul_mem ok'.2 (Z.inv_mem ok.2) using 1; group)
    exact ne (Z.inv_mem_iff.mp c)
  apply hK
  exact ⟨t, ⟨by change D.d 1 (a⁻¹ * x) ≤ R; rwa [D.norm_eq],
    by change D.d 1 (b⁻¹ * y) ≤ R; rwa [D.norm_eq]⟩, by dsimp only; rw [eq, D.norm_eq]⟩

def Convex (D : Geometry G) (Z : Subgroup G) (R : ℕ) :=
  ∀ a b, Line Z a b → ∀ p, D.d a p + D.d p b ≤ D.d a b + 10 * D.δ →
    ∃ q, Line Z a q ∧ D.d q p ≤ R

lemma convex (D : Geometry G) (Z : Subgroup G) [IsCyclic Z] [Infinite Z] (mal : Mal Z) :
    ∃ R, Convex D Z R := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (1 : Z)
  have nx : x.val ≠ 1 := fun e => hx (Subtype.ext e)
  let c (p : G) := p⁻¹ * x.val * p
  let r := D.d 1 x.val + 11 * D.δ
  obtain ⟨R,hR⟩ := ((D.proper r).image (fun z => D.d 1 (Function.invFun c z))).bddAbove
  refine ⟨R, ?_⟩
  have base : ∀ b ∈ Z, ∀ p, D.d 1 p + D.d p b ≤ D.d 1 b + 10 * D.δ →
      ∃ q ∈ Z, D.d q p ≤ R := by
    intro b hb p hp
    have e : x.val * b = b * x.val := by
      let : CommGroup Z := IsCyclic.commGroup
      exact congrArg Subtype.val (mul_comm x (⟨b, hb⟩ : Z))
    have h₁ := D.four 1 p b (x.val * p)
    have h₂ := D.tri 1 x.val (x.val * p)
    have h₃ := D.tri b (x.val * b) (x.val * p)
    rw [D.mul_left_norm] at h₂
    rw [D.left, e, D.mul_left_norm, D.symm b p] at h₃
    have h : D.d 1 (c p) ≤ r := by unfold c r; rw [D.displacement]; omega
    let q := Function.invFun c (c p)
    have hq : D.d 1 q ≤ R := hR ⟨c p, h, rfl⟩
    have eq : q⁻¹ * x.val * q = p⁻¹ * x.val * p := Function.invFun_eq (f := c) ⟨p, rfl⟩
    refine ⟨p * q⁻¹, mal _ x.property nx _ ?_, ?_⟩
    · rw [show p * q⁻¹ * x.val * (p * q⁻¹)⁻¹ = p * (q⁻¹ * x.val * q) * p⁻¹ by group, eq]
      simp [mul_assoc]
    · rw [← D.norm_eq, show (p * q⁻¹)⁻¹ * p = q by group]
      exact hq
  intro a b h p hp
  obtain ⟨q, hq, e⟩ := base (a⁻¹ * b) h (a⁻¹ * p) (by rwa [D.norm_eq, D.left, D.norm_eq])
  exact ⟨a * q, by simpa [Line] using hq, by rwa [← D.left a, mul_inv_cancel_left] at e⟩

variable {R : ℕ}

lemma Convex.near (h : Convex D Z R) (line : Line Z a b) {E : ℕ}
    (le : D.d a x + D.d x b ≤ D.d a b + E) : ∃ q, Line Z a q ∧ D.d x q ≤ E + 2 * D.δ + R := by
  obtain ⟨z, h₁, h₂⟩ := D.path a b (min (D.d a x) (D.d a b)) (min_le_right _ _)
  obtain ⟨q, hq, close⟩ := h a b line z (by omega)
  refine ⟨q, hq, ?_⟩
  have f := D.four a x b z
  rw [D.symm b z] at f
  have tr := D.tri x z q
  rw [D.symm z q] at tr
  omega

structure Gate (D : Geometry G) (Z : Subgroup G) (a x p : G) : Prop where
  line : Line Z a p
  min : ∀ z, Line Z a z → D.d x p ≤ D.d x z

lemma gate (D : Geometry G) (Z : Subgroup G) (a x : G) : ∃ p, Gate D Z a x p := by
  classical
  have ex : ∃ n, ∃ p, Line Z a p ∧ D.d x p = n := ⟨_, a, Line.self Z a, rfl⟩
  obtain ⟨p, h, e⟩ := Nat.find_spec ex
  exact ⟨p, h, fun z l => e.le.trans (Nat.find_min' ex ⟨z, l, rfl⟩)⟩

lemma Gate.lower (g : Gate D Z a x p) (cv : Convex D Z R) (l : Line Z a q) :
    D.d x p + D.d p q ≤ D.d x q + 2 * R + 5 * D.δ + 2 := by
  let k := R + 2 * D.δ + 1
  by_cases e : k ≤ D.d p q
  · obtain ⟨z, h₁, h₂⟩ := D.path p q k e
    obtain ⟨b, hb, hb'⟩ := cv p q (g.line.symm.trans l) z (by omega)
    have low := g.min _ (g.line.trans hb)
    have tr := D.tri x z b
    rw [D.symm z b] at tr
    have f := D.four p x q z
    rw [D.symm p x, D.symm q z] at f
    unfold k at *
    omega
  have h := g.min q l
  unfold k at e
  omega

lemma Gate.breaks (g : Gate D Z a x p) (j : Gate D Z a y q) (cv : Convex D Z R)
    (far : 2 * R + 6 * D.δ + 3 ≤ D.d p q) :
    D.d x p + D.d p q + D.d q y ≤ D.d x y + (4 * R + 11 * D.δ + 4) := by
  have h := g.lower cv j.line
  have h' := j.lower cv g.line
  have f := D.four x p q y
  rw [D.symm y q, D.symm q p, D.symm y p] at h'
  omega

structure System (D : Geometry G) (Z : Subgroup G) (K : ℕ) : Prop where
  big : D.δ + 1 ≤ K
  convex : Convex D Z K
  gate : ∀ {a b c p}, Gate D Z a b p → Line Z a c → D.d b p + D.d p c ≤ D.d b c + K
  breaks : ∀ {a x y p q}, Gate D Z a x p → Gate D Z a y q → K ≤ D.d p q →
    D.d x p + D.d p q + D.d q y ≤ D.d x y + K
  bounded : ∀ {a b x y p q}, ¬Line Z a b → Line Z b x → Line Z b y →
    Gate D Z a x p → Gate D Z a y q → D.d p q ≤ K

lemma system (D : Geometry G) (Z : Subgroup G) [IsCyclic Z] [Infinite Z] (mal : Mal Z) :
    ∃ K, System D Z K := by
  obtain ⟨R, cv⟩ := convex D Z mal
  let E := 4 * R + 11 * D.δ + 4
  obtain ⟨K, hk⟩ := overlap D mal (E + 2 * D.δ + R)
  refine ⟨K + E, ?_, ?_, ?_, ?_, ?_⟩
  · unfold E; omega
  · intro a b l p h
    obtain ⟨q, hq, e⟩ := cv a b l p h
    exact ⟨q, hq, by unfold E; omega⟩
  · intro a b c p g l
    have := g.lower cv l
    unfold E; omega
  · intro a x y p q g j far
    unfold E at *
    have := g.breaks j cv (by omega)
    omega
  intro a b x y p q ne lx ly g j
  by_cases e : 2 * R + 6 * D.δ + 3 ≤ D.d p q
  · have br : D.d x p + D.d p q + D.d q y ≤ D.d x y + E := g.breaks j cv e
    have xy := lx.symm.trans ly
    obtain ⟨u, hu, pu⟩ := cv.near (x := p) (E := E) xy (by have := D.tri p q y; omega)
    obtain ⟨v, hv, qv⟩ := cv.near (x := q) (E := E) xy (by have := D.tri x p q; omega)
    have l := hk p q u v (g.line.symm.trans j.line) (hu.symm.trans hv)
      (fun h => ne (g.line.trans (h.trans (lx.trans hu).symm))) pu qv
    omega
  unfold E; omega

noncomputable def foot (D : Geometry G) (Z : Subgroup G) (a x : G) : G :=
  a * (gate D Z 1 (a⁻¹ * x)).choose

noncomputable def sep (D : Geometry G) (Z : Subgroup G) (a x y : G) : ℕ :=
  D.d (foot D Z a x) (foot D Z a y)

lemma foot_gate (D : Geometry G) (Z : Subgroup G) (a x : G) : Gate D Z a x (foot D Z a x) := by
  have h := (gate D Z 1 (a⁻¹ * x)).choose_spec
  refine ⟨?_, ?_⟩
  · simpa only [mul_one, foot] using h.line.left a
  intro z l
  have h' := h.min (a⁻¹ * z) (by simpa only [Line, inv_one, one_mul] using l)
  rwa [← D.left a, mul_inv_cancel_left, D.left] at h'

lemma foot_left (D : Geometry G) (Z : Subgroup G) (g a x : G) :
    foot D Z (g * a) (g * x) = g * foot D Z a x := by simp [foot, mul_assoc]

lemma sep_left (D : Geometry G) (Z : Subgroup G) (g a x y : G) :
    sep D Z (g * a) (g * x) (g * y) = sep D Z a x y := by
  simp only [sep, foot_left, D.left]

lemma sep_symm (D : Geometry G) (Z : Subgroup G) (a x y : G) :
    sep D Z a x y = sep D Z a y x := D.symm _ _

lemma sep_tri (D : Geometry G) (Z : Subgroup G) (a x y z : G) :
    sep D Z a x z ≤ sep D Z a x y + sep D Z a y z := D.tri _ _ _

variable {K : ℕ}

lemma System.sep_le (S : System D Z K) (a x y : G) : sep D Z a x y ≤ D.d x y + K := by
  by_cases e : K ≤ sep D Z a x y
  · have := S.breaks (foot_gate D Z a x) (foot_gate D Z a y) e
    unfold sep at *; omega
  omega

lemma System.axis_change (S : System D Z K) (ab : Line Z a b) (x y : G) :
    sep D Z a x y ≤ sep D Z b x y + 2 * K := by
  have aux (z : G) : D.d (foot D Z a z) (foot D Z b z) ≤ K := by
    have h := foot_gate D Z a z
    have h' := foot_gate D Z b z
    have := S.gate h (ab.trans h'.line)
    have := h'.min _ (ab.symm.trans h.line)
    omega
  have h := D.tri (foot D Z a x) (foot D Z b x) (foot D Z a y)
  have h' := D.tri (foot D Z b x) (foot D Z b y) (foot D Z a y)
  rw [D.symm (foot D Z b y) (foot D Z a y)] at h'
  have := aux x
  have := aux y
  unfold sep; omega

lemma System.parallel (S : System D Z K) (ne : ¬Line Z a b) (h : Line Z b x) :
    sep D Z a b x ≤ K := S.bounded ne (Line.self Z b) h (foot_gate ..) (foot_gate ..)

lemma System.deep (S : System D Z K) (ne : ¬Line Z a b) (e : 3 * K < sep D Z a x b) :
    D.d x (foot D Z a x) < D.d x (foot D Z b x) := by
  have h := foot_gate D Z b x
  have q := S.parallel ne h.line
  have tr := sep_tri D Z a x (foot D Z b x) b
  rw [sep_symm _ _ _ (foot D Z b x) b] at tr
  have lo : 2 * K < sep D Z a x (foot D Z b x) := by omega
  have br := S.breaks (foot_gate D Z a x) (foot_gate D Z a (foot D Z b x))
    (show K ≤ sep D Z a x (foot D Z b x) by omega)
  unfold sep at *
  omega

lemma System.behrstock (S : System D Z K) (ne : ¬Line Z a b) (e : 3 * K < sep D Z a x b) :
    sep D Z b x a ≤ 3 * K := by
  by_contra! h
  exact (S.deep ne e).asymm (S.deep (fun l => ne l.symm) h)

lemma sep_self (D : Geometry G) (Z : Subgroup G) (a x : G) : sep D Z a x x = 0 := D.self _

structure Spins (D : Geometry G) (Z : Subgroup G) (K : ℕ) where
  R : G → Subgroup G
  sys : System D Z K
  same : ∀ {a b}, Line Z a b → R a = R b
  equiv : ∀ g a r, r ∈ R a → g * r * g⁻¹ ∈ R (g * a)
  fix : ∀ {a r}, r ∈ R a → Line Z a (r * a)
  long : ∀ {a r}, r ∈ R a → r ≠ 1 → ∀ x, 1000 * K ≤ sep D Z a x (r * x)

variable (S : Spins D Z K)

-- All projections on axes not yet used are small. The active axes are
-- exactly those meeting the new region or seeing a substantial projection.
structure Wind (S : Spins D Z K) where
  W : Set G
  H : Subgroup G
  act : ∀ g ∈ H, ∀ x ∈ W, g * x ∈ W
  small : ∀ a, ¬ S.R a ≤ H → ∀ x ∈ W, ∀ y ∈ W, sep D Z a x y ≤ 60 * K
  large : ∀ g ∈ H, g ≠ 1 → ∃ a r, r ∈ S.R a ∧ r ≠ 1 ∧ sep D Z a 1 (r * g) ≤ 66 * K
  base : (1 : G) ∈ W

namespace Wind

variable {S} (U : Wind S)

def Active (a : G) := ¬ S.R a ≤ U.H ∧ ((∃ p ∈ U.W, Line Z a p) ∨
  ∃ x ∈ U.W, ∃ y ∈ U.W, 20 * K < sep D Z a x y)

lemma active_mul (h : U.Active a) (g : G) (hg : g ∈ U.H) : U.Active (g * a) := by
  refine ⟨?_, ?_⟩
  · intro le
    apply h.1
    intro r hr
    have e := le (S.equiv g a r hr)
    simpa [mul_assoc] using U.H.mul_mem (U.H.mul_mem (U.H.inv_mem hg) e) hg
  rcases h.2 with ⟨p, hp, e⟩ | ⟨x, hx, y, hy, e⟩
  · exact .inl ⟨_, U.act _ hg _ hp, e.left _⟩
  exact .inr ⟨_, U.act _ hg _ hx, _, U.act _ hg _ hy, by rwa [sep_left]⟩

lemma sees (h : U.Active a) (ne : ¬ Line Z a b) :
    ∃ p ∈ U.W, sep D Z b a p ≤ 3 * K := by
  have ne' : ¬ Line Z b a := fun l => ne l.symm
  rcases h.2 with ⟨p,hp,l⟩ | ⟨x,hx,y,hy,e⟩
  · exact ⟨p, hp, (S.sys.parallel ne' l).trans (by omega)⟩
  by_cases u : 3 * K < sep D Z a x b
  · exact ⟨x, hx, by rw [sep_symm]; exact S.sys.behrstock ne u⟩
  have t := sep_tri D Z a x b y
  rw [sep_symm D Z a b y] at t
  exact ⟨y, hy, by rw [sep_symm]; exact S.sys.behrstock ne (by omega)⟩

-- The extra argument is the axis immediately preceding this word (if any).
inductive Word (U : Wind S) : Option G → G → Prop where
  | stop {p : Option G} {h : G} (mem : h ∈ U.H) : Word U p h
  | step {p : Option G} {a r g : G} (openA : U.Active a) (spin : r ∈ S.R a)
      (non : r ≠ 1) (sepA : ∀ b, p = some b → ¬ Line Z a b)
      (tail : Word U (some a) g) : Word U p (r * g)

variable {U} {o : Option G} {g r : G}

lemma Word.drop (t : Word U o g) : Word U none g := by
  cases t with
  | stop h => exact .stop h
  | step h s n _ t => exact .step h s n (by simp) t

lemma Word.move (t : Word U o g) (h : G) (hh : h ∈ U.H) :
    Word U (o.map (h * ·)) (h * g) := by
  induction t with
  | stop m => exact .stop (U.H.mul_mem hh m)
  | @step p a r g act s n dis t ih =>
    rw [show h * (r * g) = h * r * h⁻¹ * (h * g) by group]
    refine .step (active_mul U act h hh) (S.equiv h a r s) ?_ ?_ ih
    · intro e
      apply n
      calc
        _ = h⁻¹ * (h * r * h⁻¹) * h := by group
        _ = 1 := by rw [e]; group
    · intro b e l
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp e
      exact dis c hc (by simpa [Line, mul_assoc] using l)

lemma Word.prepend (t : Word U none g) (h : U.Active a) (m : r ∈ S.R a) : Word U none (r * g) := by
  by_cases e : r = 1
  · rwa [e, one_mul]
  cases t with
  | stop u => exact .step h m e (by simp) (.stop u)
  | @step _ b v w hb mv nv _ tail =>
    by_cases l : Line Z b a
    · rw [← mul_assoc]
      rw [← S.same l] at m
      by_cases eq : r * v = 1
      · rw [eq, one_mul]; exact tail.drop
      exact .step hb ((S.R b).mul_mem m mv) eq (by simp) tail
    exact .step h m e (by simp) (.step hb mv nv (by simpa) tail)

def nextH (U : Wind S) := Subgroup.closure ((U.H : Set G) ∪ {r | ∃ a, U.Active a ∧ r ∈ S.R a})

lemma old_le (U : Wind S) : U.H ≤ U.nextH := fun _ h => Subgroup.subset_closure (.inl h)
lemma new_le (h : U.Active a) : S.R a ≤ U.nextH := fun _ m =>
  Subgroup.subset_closure (.inr ⟨a,h,m⟩)

lemma normal (m : g ∈ U.nextH) : Word U none g := by
  let P (r : G) := ∀ w, Word U none w → Word U none (r * w)
  have mul : ∀ x y, P x → P y → P (x * y) := by
    intro x y f g w t
    rw [mul_assoc]; exact f _ (g _ t)
  suffices P g ∧ P g⁻¹ by simpa using this.1 1 (.stop U.H.one_mem)
  unfold nextH at m
  induction m using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with h | ⟨a, h, s⟩
    · exact ⟨fun _ t => t.move x h, fun _ t => t.move x⁻¹ (U.H.inv_mem h)⟩
    exact ⟨fun _ t => t.prepend h s, fun _ t => t.prepend h (inv_mem s)⟩
  | one => simp [P]
  | mul x y _ _ ih j => rw [mul_inv_rev]; exact ⟨mul _ _ ih.1 j.1, mul _ _ j.2 ih.2⟩
  | inv x _ ih => rw [inv_inv]; exact ih.symm

lemma Word.shadow (t : Word U o g) (hy : y ∈ U.W) :
    ∀ a, o = some a → U.Active a → ∀ w ∈ U.W, sep D Z a w (g * y) ≤ 66 * K := by
  induction t with
  | stop m =>
    intro a _ h w hw
    exact (U.small a h.1 w hw _ (U.act _ m _ hy)).trans (by omega)
  | @step p b r g openB spin non dis t ih =>
    intro a e openA w hw
    rw [mul_assoc]
    have ne := dis a e
    have cp := S.sys.big
    obtain ⟨v, hv, va⟩ := sees U openA (fun l => ne l.symm)
    have sp := S.long spin non (g * y)
    have sh := ih b rfl openB v hv
    have tr := sep_tri D Z b (g * y) v (r * (g * y))
    rw [sep_symm _ _ _ (g * y) v] at tr
    have tr' := sep_tri D Z b v a (r * (g * y))
    rw [sep_symm _ _ _ a (r * (g * y)), sep_symm _ _ _ v a] at tr'
    have be := S.sys.behrstock ne (show 3 * K < sep D Z b (r * (g * y)) a by omega)
    obtain ⟨u, hu, bu⟩ := sees U openB ne
    have sm := U.small a openA.1 w hw u hu
    have tr₁ := sep_tri D Z a w u (r * (g * y))
    have tr₂ := sep_tri D Z a u b (r * (g * y))
    rw [sep_symm _ _ _ u b, sep_symm _ _ _ b (r * (g * y))] at tr₂
    omega

lemma pivot (h : U.Active a) (spin : r ∈ S.R a) (ne : r ≠ 1) (t : Word U (some a) g)
    (hx : x ∈ U.W) (hy : y ∈ U.W) : 930 * K ≤ sep D Z a x (r * (g * y)) := by
  have sp := S.long spin ne (g * y)
  have tr := sep_tri D Z a (g * y) x (r * (g * y))
  rw [sep_symm _ _ _ (g * y) x] at tr
  have := t.shadow hy a rfl h x hx
  omega

lemma next_large (m : g ∈ U.nextH) (n : g ≠ 1) :
    ∃ a r, r ∈ S.R a ∧ r ≠ 1 ∧ sep D Z a 1 (r * g) ≤ 66 * K := by
  cases normal m with
  | stop h => exact U.large _ h n
  | @step _ a r g h s ne _ t =>
    have e := t.shadow U.base a rfl h 1 U.base
    exact ⟨a, r⁻¹, inv_mem s, inv_ne_one.mpr ne, by simpa using e⟩

def Near (U : Wind S) (b x : G) : Prop := ∃ w ∈ U.W, sep D Z b x w ≤ 8 * K

lemma behind (h : U.Active a) (spin : r ∈ S.R a) (ne : r ≠ 1) (u : U.Near a x)
    (ab : ¬Line Z a b) (hb : U.Active b) : U.Near b (r⁻¹ * x) := by
  obtain ⟨w,hw,xw⟩ := u
  obtain ⟨v,hv,bv⟩ := sees U h ab
  obtain ⟨p,hp,bp⟩ := sees U hb (fun l => ab l.symm)
  have cp := S.sys.big
  have sm := U.small a h.1 w hw p hp
  have sp := S.long ((S.R a).inv_mem spin) (inv_ne_one.mpr ne) x
  have t₁ := sep_tri D Z a x w p
  have t₂ := sep_tri D Z a x p b
  have t₃ := sep_tri D Z a x b (r⁻¹ * x)
  rw [sep_symm _ _ _ p b] at t₂
  rw [sep_symm _ _ _ b (r⁻¹ * x)] at t₃
  have be := S.sys.behrstock ab (show 3 * K < sep D Z a (r⁻¹ * x) b by omega)
  exact ⟨v,hv,(sep_tri D Z b _ a _).trans (by omega)⟩

lemma Word.external (t : Word U o g) (hy : y ∈ U.W) (b x : G) (outside : ¬S.R b ≤ U.nextH)
    (close : U.Near b x) (prior : ∀ a, U.Active a → (∀ d, o = some d → ¬Line Z a d) → U.Near a x) :
    sep D Z b x (g * y) ≤ 35 * K := by
  have small : ∀ a, ¬S.R a ≤ U.nextH → ∀ u ∈ U.W, ∀ v ∈ U.W, sep D Z a u v ≤ 20 * K := by
    intro a ext u hu v hv
    by_contra! high
    exact ext (new_le (U := U) ⟨fun h => ext (h.trans U.old_le), .inr ⟨u,hu,v,hv,high⟩⟩)
  induction t generalizing b x with
  | @stop p h mem =>
    obtain ⟨w, hw, e⟩ := close
    have := small b outside w hw _ (U.act h mem y hy)
    exact (sep_tri _ _ _ _ w _).trans (by omega)
  | @step p a r g act spin ne dis t ih =>
    rw [mul_assoc]
    have ab : ¬ Line Z a b := fun l => outside (by rw [← S.same l]; exact new_le act)
    have ba : ¬ Line Z b a := fun l => ab l.symm
    by_cases e : sep D Z b (r * (g * y)) a ≤ 3 * K
    · obtain ⟨v, hv, av⟩ := sees U act ab
      obtain ⟨w, hw, xw⟩ := close
      have := small b outside w hw v hv
      have f := sep_tri D Z b x w v
      have h := sep_tri D Z b x v a
      have h' := sep_tri D Z b x a (r * (g * y))
      rw [sep_symm _ _ _ v a] at h
      rw [sep_symm _ _ _ a (r * (g * y))] at h'
      omega
    have u := prior a act dis
    have sp := S.sys.behrstock ba (lt_of_not_ge e)
    have high : 3 * K < sep D Z a x b := by
      obtain ⟨w, hw, xw⟩ := u
      have cp := S.sys.big
      have lo := pivot act spin ne t hw hy
      have h₁ := sep_tri D Z a w x (r * (g * y))
      rw [sep_symm _ _ _ w x] at h₁
      have h₂ := sep_tri D Z a x b (r * (g * y))
      rw [sep_symm _ _ _ b (r * (g * y))] at h₂
      omega
    have be := S.sys.behrstock ab high
    have ext : ¬S.R (r⁻¹ * b) ≤ U.nextH := by
      intro le
      apply outside
      intro z hz
      have rm := new_le act spin
      have z' := le (S.equiv r⁻¹ b z hz)
      simpa [mul_assoc] using U.nextH.mul_mem (U.nextH.mul_mem rm z') (U.nextH.inv_mem rm)
    have ba' : ¬Line Z (r⁻¹ * b) a := fun l => ext (by rw [S.same l]; exact new_le act)
    obtain ⟨v, hv, av⟩ := sees U act (fun l => ba' l.symm)
    have h₁ := S.sys.parallel ba' (S.fix ((S.R a).inv_mem spin))
    have h₂ := sep_tri D Z (r⁻¹ * b) (r⁻¹ * x) (r⁻¹ * a) a
    rw [sep_left, sep_symm _ _ _ (r⁻¹ * a) a] at h₂
    have cl : U.Near (r⁻¹ * b) (r⁻¹ * x) := ⟨_, hv, (sep_tri _ _ _ _ a _).trans (by omega)⟩
    have e' := ih _ _ ext cl (fun c hc hd => behind act spin ne u
      (fun l => hd a rfl l.symm) hc)
    rwa [← sep_left D Z r⁻¹ b, inv_mul_cancel_left]

def seed (S : Spins D Z K) : Wind S where
  W := {1}
  H := ⊥
  act := by simp
  base := rfl
  small := by simp [sep_self]
  large := by simp

variable (U) in
def enlarge : Wind S where
  W := {x | ∃ g ∈ U.nextH, ∃ y ∈ U.W, D.d (g * y) x ≤ 3 * K}
  H := U.nextH
  act := by
    rintro h hh x ⟨g,hg,y,hy,e⟩
    exact ⟨_, U.nextH.mul_mem hh hg, y, hy, by rwa [mul_assoc, D.left]⟩
  base := ⟨1, one_mem _, 1, U.base, by simp [D.self]⟩
  large := fun _ m n => next_large m n
  small := by
    rintro a ext x ⟨g,hg,u,hu,ex⟩ y ⟨h,hh,v,hv,ey⟩
    have ext' : ¬ S.R (g⁻¹ * a) ≤ U.nextH := by
      intro le
      apply ext
      intro z hz
      have z' := le (S.equiv g⁻¹ a z hz)
      simpa [mul_assoc] using U.nextH.mul_mem (U.nextH.mul_mem hg z') (U.nextH.inv_mem hg)
    have close (b : G) : U.Near b u := ⟨u,hu,by rw [sep_self]; omega⟩
    have w := normal (U.nextH.mul_mem (U.nextH.inv_mem hg) hh)
    have mid := w.external hv _ u ext' (close _) (fun b _ _ => close b)
    rw [← sep_left D Z g, mul_inv_cancel_left, ← mul_assoc, mul_inv_cancel_left] at mid
    have lhs := S.sys.sep_le a (g * u) x
    have rhs := S.sys.sep_le a (h * v) y
    have t := sep_tri D Z a x (g * u) (h * v)
    have t' := sep_tri D Z a x (h * v) y
    rw [sep_symm _ _ _ x (g * u)] at t
    omega

def stage (S : Spins D Z K) : ℕ → Wind S
  | 0 => seed S
  | n + 1 => (stage S n).enlarge

lemma radius (S : Spins D Z K) (n : ℕ) (x : G) (h : D.d 1 x ≤ n) : x ∈ (stage S n).W := by
  induction n generalizing x with
  | zero =>
    have e := (D.zero 1 x).mp (Nat.eq_zero_of_le_zero h)
    rw [← e]; exact (stage S 0).base
  | succ n ih =>
    have k := S.sys.big
    by_cases e : D.d 1 x ≤ 3 * K
    · exact ⟨1, one_mem _, 1, (stage S n).base, by rwa [one_mul]⟩
    obtain ⟨y, hy, d⟩ := D.path 1 x (D.d 1 x - (D.δ + 1)) (by omega)
    exact ⟨1, one_mem _, y, ih y (by omega), by rw [one_mul]; omega⟩

end Wind

namespace Spins

def kernel (S : Spins D Z K) := Subgroup.closure {r | ∃ a, r ∈ S.R a}

lemma in_kernel {r a : G} (h : r ∈ S.R a) : r ∈ S.kernel := Subgroup.subset_closure ⟨a,h⟩

instance instNormalKernel : S.kernel.Normal where
  conj_mem := by
    intro r hr g
    unfold kernel at hr
    induction hr using Subgroup.closure_induction with
    | mem x h => obtain ⟨a,h⟩ := h; exact S.in_kernel (S.equiv g _ _ h)
    | one => simp
    | mul x y _ _ hx hy => simpa [mul_assoc] using S.kernel.mul_mem hx hy
    | inv x _ hx => simpa [mul_assoc] using S.kernel.inv_mem hx

lemma conj_ne_one {r : G} (g : G) (n : r ≠ 1) : g * r * g⁻¹ ≠ 1 := by
  intro e
  apply n
  calc
    _ = g⁻¹ * (g * r * g⁻¹) * g := by group
    _ = 1 := by rw [e]; group

lemma eventual (r : G) (hr : r ∈ S.kernel) : ∃ n, r ∈ (Wind.stage S n).H := by
  have m : Monotone (fun n => (Wind.stage S n).H) := monotone_nat_of_le_succ
    (fun n => (Wind.stage S n).old_le)
  unfold kernel at hr
  induction hr using Subgroup.closure_induction with
  | mem x h =>
    obtain ⟨a,h⟩ := h
    let n := D.d 1 a
    let U := Wind.stage S n
    by_cases le : S.R a ≤ U.H
    · exact ⟨n, le h⟩
    have act : U.Active a := ⟨le, .inl ⟨a, Wind.radius _ n _ le_rfl, Line.self Z a⟩⟩
    exact ⟨n + 1, Wind.new_le act h⟩
  | one => exact ⟨0, one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    exact ⟨max i j, (Wind.stage S _).H.mul_mem (m (le_max_left _ _) hi) (m (le_max_right _ _) hj)⟩
  | inv x _ hx => obtain ⟨i,h⟩ := hx; exact ⟨i,inv_mem h⟩

lemma shorten {g : G} (mem : g ∈ S.kernel) (ne : g ≠ 1) (x : G) :
    ∃ a r, r ∈ S.R a ∧ r ≠ 1 ∧ sep D Z a x (r * (g * x)) ≤ 66 * K ∧
      930 * K ≤ sep D Z a x (g * x) := by
  have h : x⁻¹ * g * x ∈ S.kernel := by
    simpa using (inferInstance : S.kernel.Normal).conj_mem g mem x⁻¹
  obtain ⟨n,hn⟩ := S.eventual _ h
  have z : x⁻¹ * g * x ≠ 1 := by simpa using conj_ne_one x⁻¹ ne
  obtain ⟨a,r,hr,nr,e⟩ := (Wind.stage S n).large _ hn z
  have sm : sep D Z (x * a) x (x * r * x⁻¹ * (g * x)) ≤ 66 * K := by
    rw [← sep_left D Z x a] at e
    simpa [mul_assoc] using e
  have non : x * r * x⁻¹ ≠ 1 := conj_ne_one x nr
  have m := S.equiv x a r hr
  refine ⟨_, _, m, non, sm, ?_⟩
  have co := S.long m non (g * x)
  have tr := sep_tri D Z (x * a) (g * x) x (x * r * x⁻¹ * (g * x))
  rw [sep_symm _ _ _ (g * x) x] at tr
  omega

lemma injectivity {x y : G} (h : x⁻¹ * y ∈ S.kernel) (d : D.d x y < 929 * K) : x = y := by
  by_contra ne
  have h' : y * x⁻¹ ∈ S.kernel := by
    simpa [mul_assoc] using (inferInstance : S.kernel.Normal).conj_mem _ h x
  obtain ⟨a,r,hr,nr,e,l⟩ := S.shorten h' (mt mul_inv_eq_one.mp (Ne.symm ne)) x
  rw [inv_mul_cancel_right] at l
  have := S.sys.sep_le a x y
  omega

abbrev Q := G ⧸ S.kernel
abbrev f : G →* S.Q := QuotientGroup.mk' S.kernel
abbrev P := Z.map S.f

lemma sur : Function.Surjective S.f := QuotientGroup.mk_surjective

lemma kill {r a : G} (m : r ∈ S.R a) : S.f r = 1 :=
  QuotientGroup.eq_one_iff _ |>.mpr (S.in_kernel m)

lemma repr (x y : S.Q) : ∃ n, ∃ a b, S.f a = x ∧ S.f b = y ∧ D.d a b = n := by
  obtain ⟨a,rfl⟩ := S.sur x
  obtain ⟨b,rfl⟩ := S.sur y
  exact ⟨_,a,b,rfl,rfl,rfl⟩

open Classical in
noncomputable def d (x y : S.Q) := Nat.find (S.repr x y)

lemma lift_from (x : G) (y : S.Q) : ∃ b, S.f b = y ∧ D.d x b = S.d (S.f x) y := by
  classical
  obtain ⟨a,b,ha,hb,e⟩ := Nat.find_spec (S.repr (S.f x) y)
  refine ⟨x * (a⁻¹ * b), by rw [map_mul, map_mul, map_inv, ha, hb, mul_inv_cancel_left], ?_⟩
  rw [D.mul_left_norm, D.norm_eq]
  exact e

lemma le (x y : G) : S.d (S.f x) (S.f y) ≤ D.d x y := by
  classical
  exact Nat.find_min' (S.repr _ _) ⟨x,y,rfl,rfl,rfl⟩

lemma self (x : S.Q) : S.d x x = 0 := by
  obtain ⟨x,rfl⟩ := S.sur x
  exact Nat.eq_zero_of_le_zero ((S.le x x).trans_eq (D.self x))

lemma symm (x y : S.Q) : S.d x y = S.d y x := by
  suffices ∀ x y, S.d x y ≤ S.d y x from le_antisymm (this _ _) (this _ _)
  intro x y
  obtain ⟨a,rfl⟩ := S.sur y
  obtain ⟨b,rfl,e⟩ := S.lift_from a x
  rw [← e, D.symm]; exact S.le _ _

lemma tri (x y z : S.Q) : S.d x z ≤ S.d x y + S.d y z := by
  obtain ⟨a,rfl⟩ := S.sur x
  obtain ⟨b,rfl,e⟩ := S.lift_from a y
  obtain ⟨c,rfl,u⟩ := S.lift_from b z
  rw [← e, ← u]; exact (S.le _ _).trans (D.tri a b c)

lemma left (x y z : S.Q) : S.d (x * y) (x * z) = S.d y z := by
  suffices ∀ x y z, S.d (x * y) (x * z) ≤ S.d y z from le_antisymm (this _ _ _)
    (by simpa using this x⁻¹ (x*y) (x*z))
  intro x y z
  obtain ⟨u,rfl⟩ := S.sur x
  obtain ⟨a,rfl⟩ := S.sur y
  obtain ⟨b,rfl,e⟩ := S.lift_from a z
  rw [← map_mul, ← map_mul, ← e, ← D.left u]
  exact S.le _ _

lemma geom_of_four (B : ℕ) (four : ∀ a b c e, S.d a c + S.d b e ≤
    max (S.d a b + S.d c e) (S.d a e + S.d b c) + B) : Nonempty (Geometry S.Q) := by
  refine ⟨⟨S.d, ?_, S.symm, S.tri, S.left, ?_, B + D.δ, ?_, ?_⟩⟩
  · intro x y
    obtain ⟨a,rfl⟩ := S.sur x
    obtain ⟨b,rfl,e⟩ := S.lift_from a y
    exact ⟨fun q => congrArg S.f ((D.zero _ _).mp (e.trans q)), fun q => by rw [q, S.self]⟩
  · intro n
    apply ((D.proper n).image S.f).subset
    intro y hy
    obtain ⟨b,rfl,e⟩ := S.lift_from 1 y
    rw [map_one] at e
    exact ⟨b, e.le.trans hy, rfl⟩
  · intro x y i hi
    obtain ⟨a,rfl⟩ := S.sur x
    obtain ⟨b,rfl,e⟩ := S.lift_from a y
    obtain ⟨p,hp,hq⟩ := D.path a b i (by omega)
    have := S.le a p
    have := S.le p b
    exact ⟨S.f p, by omega, by omega⟩
  intro a b c e; have := four a b c e; omega

lemma cross_bound {x y : G} (a : G) (h : D.d x y ≤ S.d (S.f x) (S.f y) + 10 * K)
    (r : G) (m : r ∈ S.R a) :
    sep D Z a x y ≤ D.d (foot D Z a x) (r * foot D Z a y) + 11 * K := by
  by_cases high : K ≤ sep D Z a x y
  · have k := S.sys.breaks (foot_gate D Z a x) (foot_gate D Z a y) high
    have h₁ := D.tri x (foot D Z a x) (r * y)
    have h₂ := D.tri (foot D Z a x) (r * foot D Z a y) (r * y)
    rw [D.left] at h₂
    have l := S.le x (r * y)
    rw [map_mul, S.kill m, one_mul] at l
    unfold sep at *; omega
  omega

lemma pair_bound {x y z a r : G} (m : r ∈ S.R a)
    (cl : sep D Z a x (r * z) ≤ 66 * K)
    (hi : 930 * K ≤ sep D Z a x z)
    (hxy : D.d x y ≤ S.d (S.f x) (S.f y) + 10 * K) : 420 * K ≤ sep D Z a y z := by
  have lo := S.cross_bound a hxy r m
  have g := foot_gate D Z a (r * z)
  have h := foot_gate D Z (r * a) (r * z)
  have e := S.sys.gate g ((S.fix m).trans h.line)
  have e' := h.min _ ((S.fix m).symm.trans g.line)
  have t := D.tri (foot D Z a x) (foot D Z a (r * z)) (r * foot D Z a y)
  have u := D.tri (foot D Z a (r * z)) (foot D Z (r * a) (r * z)) (r * foot D Z a y)
  rw [foot_left, D.left, D.symm (foot D Z a z)] at u
  rw [foot_left] at e e'
  have t' := sep_tri D Z a x y z
  unfold sep at *
  omega

lemma pair_bound' {x y z a r : G} (m : r ∈ S.R a)
    (cl : sep D Z a x (r * z) ≤ 66 * K)
    (hi : 930 * K ≤ sep D Z a x z)
    (hyz : D.d y z ≤ S.d (S.f y) (S.f z) + 10 * K) : 420 * K ≤ sep D Z a x y := by
  have h := S.cross_bound a (x := z) (y := y) (by rwa [D.symm, S.symm]) r⁻¹ (inv_mem m)
  rw [← D.left r, mul_inv_cancel_left, D.symm (r * foot D Z a z)] at h
  have g := foot_gate D Z a (r * z)
  have f := foot_gate D Z (r * a) (r * z)
  have e := S.sys.gate g ((S.fix m).trans f.line)
  have e' := f.min _ ((S.fix m).symm.trans g.line)
  have t := D.tri (foot D Z a y) (foot D Z a x) (r * foot D Z a z)
  have u := D.tri (foot D Z a x) (foot D Z a (r * z)) (r * foot D Z a z)
  rw [D.symm (foot D Z a y) (foot D Z a x)] at t
  rw [foot_left] at e e'
  rw [sep_symm _ _ a z y] at h
  have t' := sep_tri D Z a x y z
  unfold sep at *
  omega

include S

lemma radial {a b x y : G} (ne : ¬Line Z a b) (h : 400 * K ≤ sep D Z a x y)
    (h' : 400 * K ≤ sep D Z b x y) :
    D.d x (foot D Z a x) + 100 * K ≤ D.d x (foot D Z b x) ∨
    D.d x (foot D Z b x) + 100 * K ≤ D.d x (foot D Z a x) := by
  have aux : ∀ a b, ¬Line Z a b → 110 * K ≤ sep D Z a x b →
      D.d x (foot D Z a x) + 100 * K ≤ D.d x (foot D Z b x) := by
    intro a b ne h
    have q := S.sys.parallel ne (foot_gate D Z b x).line
    have tr := sep_tri D Z a x (foot D Z b x) b
    rw [sep_symm _ _ _ (foot D Z b x) b] at tr
    have br := S.sys.breaks (foot_gate D Z a x) (foot_gate D Z a (foot D Z b x))
      (show K ≤ sep D Z a x (foot D Z b x) by omega)
    unfold sep at *; omega
  by_cases e : 110 * K ≤ sep D Z a x b
  · exact .inl (aux _ _ ne e)
  have t := sep_tri D Z a x b y
  rw [sep_symm _ _ _ b y] at t
  have be := S.sys.behrstock ne (show 3 * K < sep D Z a y b by omega)
  have u := sep_tri D Z b x a y
  rw [sep_symm _ _ _ a y] at u
  exact .inr (aux _ _ (fun l => ne l.symm) (by omega))

lemma center (u : G) (hu : IsOfFinOrder u) : ∃ p, D.d p (u * p) ≤ 5 * K := by
  classical
  let O := Subgroup.zpowers u
  have fin : (O : Set G).Finite := by
    have : Finite O := not_infinite_iff_finite.mp (fun h => (infinite_zpowers.mp h) hu)
    exact Set.toFinite _
  have e : ∃ n, ∃ p, ∀ z ∈ O, D.d p z ≤ n := by
    obtain ⟨n,h⟩ := (fin.image (D.d 1)).bddAbove
    exact ⟨n,1,fun z hz => h (Set.mem_image_of_mem _ hz)⟩
  let n := Nat.find e
  obtain ⟨p,hp⟩ := Nat.find_spec e
  refine ⟨p, ?_⟩
  by_contra! far
  have big := S.sys.big
  obtain ⟨q,h₁,h₂⟩ := D.path p (u * p) (D.d p (u * p) / 2) (by omega)
  have less : ∀ z ∈ O, D.d q z < n := by
    intro z hz
    have e := hp _ (O.mul_mem (O.inv_mem (Subgroup.mem_zpowers u)) hz)
    rw [← D.left u, mul_inv_cancel_left] at e
    have W := D.four p q (u * p) z
    have h := hp z hz
    unfold n; omega
  have l := less 1 O.one_mem
  have c : n ≤ n-1 := Nat.find_min' e ⟨q,fun z hz => by have := less z hz; omega⟩
  omega

lemma keep {u : G} (hu : IsOfFinOrder u) (eq : S.f u = 1) : u = 1 := by
  obtain ⟨p,hp⟩ := S.center u hu
  have k := S.sys.big
  have e := S.injectivity (x := p) (y := u * p) (QuotientGroup.eq.mp (show S.f p = S.f (u * p)
    by rw [map_mul, eq, one_mul])) (by omega)
  exact mul_right_cancel (e.symm.trans (one_mul p).symm)

lemma old_pair [IsCyclic Z] [Infinite Z] {u v x y : G}
    (hu : D.d x (u * x) ≤ 5 * K) (hv : D.d y (v * y) ≤ 5 * K)
    (eq : S.f u = S.f v) (tight : D.d x y = S.d (S.f x) (S.f y))
    (nv : v ≠ 1) (tv : IsOfFinOrder v) : u = v := by
  by_contra bad
  have g : v⁻¹ * u ∈ S.kernel := QuotientGroup.eq.mp eq.symm
  obtain ⟨a,r,m,ne,e,l⟩ := S.shorten g (mt inv_mul_eq_one.mp (Ne.symm bad)) x
  let z := v⁻¹ * u * x
  have d : D.d y z ≤ S.d (S.f y) (S.f z) + 10*K := by
    have ez : S.f z = S.f x := by
      unfold z
      rw [map_mul, map_mul, map_inv, eq, inv_mul_cancel, one_mul]
    rw [ez,S.symm,← tight,← D.left v]
    have f := D.tri (v*y) y (u*x)
    have h := D.tri y x (u*x)
    rw [D.symm (v*y) y] at f
    rw [D.symm y x] at h
    unfold z; rw [mul_assoc v⁻¹, mul_inv_cancel_left]; omega
  have p₁ := S.pair_bound' m e l d
  have p₂ := S.pair_bound m e l (show D.d x y ≤ S.d (S.f x) (S.f y) + 10*K by omega)
  rw [← sep_left D Z v, mul_assoc v⁻¹, mul_inv_cancel_left] at p₂
  have q₁ : 400 * K ≤ sep D Z a y x := by rw [sep_symm]; omega
  have q₂ : 400 * K ≤ sep D Z (v*a) y x := by
    have h := S.sys.sep_le (v*a) y (v*y)
    have h' := S.sys.sep_le (v*a) x (u*x)
    have t := sep_tri D Z (v*a) (v*y) y (u*x)
    rw [sep_symm _ _ _ (v*y) y] at t
    have t' := sep_tri D Z (v*a) y x (u*x)
    omega
  have ab : ¬Line Z a (v*a) := by
    intro ha
    have mem : a⁻¹ * v * a ∈ Z := by rw [mul_assoc]; exact ha
    have tor : IsOfFinOrder (⟨_,mem⟩ : Z) := by
      obtain ⟨n,hn,pow⟩ := tv.exists_pow_eq_one
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext ?_⟩
      change (a⁻¹ * v * a)^n = 1
      have t : (a⁻¹ * v * (a⁻¹)⁻¹)^n = a⁻¹ * v^n * (a⁻¹)⁻¹ := conj_pow
      simpa [pow] using t
    have t : (⟨_,mem⟩ : Z) = 1 := by
      by_contra bad
      exact (infinite_zpowers.mp (IsCyclic.infinite_of_ne_bot
        (show Subgroup.zpowers (⟨_,mem⟩ : Z) ≠ ⊥ by simpa using bad))) tor
    exact conj_ne_one a⁻¹ nv (by simpa using congrArg (fun b : Z => b.val) t)
  have mn := (foot_gate D Z (v*a) y).min _ ((foot_gate D Z a y).line.left v)
  have mn' := (foot_gate D Z (v*a) (v*y)).min _ (foot_gate D Z (v*a) y).line
  rw [foot_left, D.left] at mn'
  have t := D.tri y (v*y) (v*foot D Z a y)
  rw [D.left] at t
  have t' := D.tri (v*y) y (foot D Z (v*a) y)
  rw [D.symm (v*y) y] at t'
  have k := S.sys.big
  rcases S.radial ab q₁ q₂ with h|h <;> omega

lemma old [IsCyclic Z] [Infinite Z] {u v : G} (hu : IsOfFinOrder u) (hv : IsOfFinOrder v)
    (eq : S.f u = S.f v) : ∃ k, S.f k = 1 ∧ k * u * k⁻¹ = v := by
  by_cases h : v = 1
  · subst v
    rw [map_one] at eq
    exact ⟨1, map_one _, by simp [S.keep hu eq]⟩
  obtain ⟨x,hx⟩ := S.center v hv
  obtain ⟨y,hy⟩ := S.center u hu
  obtain ⟨z,hz,d⟩ := S.lift_from x (S.f y)
  let k := z * y⁻¹
  have ek : S.f k = 1 := by unfold k; rw [map_mul, map_inv, hz, mul_inv_cancel]
  refine ⟨k,ek,S.old_pair (x := z) (y := x) ?_ hx ?_ ?_ h hv⟩
  · have h' := hy
    rw [← D.left k, show k * y = z by unfold k; group] at h'
    rw [show k * u * k⁻¹ * z = k * (u * y) by unfold k; group]
    exact h'
  · rw [map_mul, map_mul, map_inv, ek, eq]; group
  · rwa [D.symm, S.symm, hz]

end Spins

lemma System.mono {L : ℕ} (s : System D Z K) (h : K ≤ L) : System D Z L where
  big := s.big.trans h
  convex := by
    intro a b l p u
    obtain ⟨q,hq,e⟩ := s.convex a b l p u
    exact ⟨q,hq,e.trans h⟩
  gate := fun g l => (s.gate g l).trans (Nat.add_le_add_left h _)
  breaks := fun g j l => (s.breaks g j (h.trans l)).trans (Nat.add_le_add_left h _)
  bounded := fun ne lx ly g j => (s.bounded ne lx ly g j).trans h

lemma generator (Z : Subgroup G) [IsCyclic Z] : ∃ t, Z = Subgroup.zpowers t := by
  obtain ⟨t,ht⟩ := IsCyclic.exists_generator (α := Z)
  refine ⟨t.val,le_antisymm ?_ (Subgroup.zpowers_le.mpr t.property)⟩
  intro y hy
  obtain ⟨n,hn⟩ := ht ⟨y,hy⟩
  exact ⟨n,congrArg Subtype.val hn⟩

lemma powers_avoid (D : Geometry G) {t : G} (inf : ¬IsOfFinOrder t) (L : ℕ) :
    ∃ n : ℕ, ∀ r ∈ Subgroup.zpowers (t ^ (2*n+1)), r ≠ 1 → L ≤ D.d 1 r := by
  have i := injective_zpow_iff_not_isOfFinOrder.mpr inf
  obtain ⟨m,h⟩ := (((D.proper L).preimage i.injOn).image Int.natAbs).bddAbove
  refine ⟨m, ?_⟩
  rintro _ ⟨q, rfl⟩ ne
  by_contra! small
  have qn : q ≠ 0 := by intro e; simp [e] at ne
  have e : (t ^ (2*m+1)) ^ q = t ^ (((2*m+1 : ℕ) : ℤ) * q) := by rw [zpow_mul, zpow_natCast]
  rw [e] at small
  have le : Int.natAbs (((2*m+1 : ℕ) : ℤ) * q) ≤ m := h ⟨_, small.le, rfl⟩
  rw [Int.natAbs_mul, Int.natAbs_natCast] at le
  have p : 0 < q.natAbs := Int.natAbs_pos.mpr qn
  have := Nat.le_mul_of_pos_right (2*m+1) p
  omega

lemma cyclic_spin (sys : System D Z K) [IsCyclic Z] [Infinite Z] :
    ∃ S : Spins D Z K, Finite S.P ∧ ∀ y ∈ S.P, y ^ 2 = 1 → y = 1 := by
  obtain ⟨t,ht⟩ := generator Z
  have hi : Infinite (Subgroup.zpowers t) := ht ▸ (inferInstance : Infinite Z)
  obtain ⟨n,long⟩ := powers_avoid D (infinite_zpowers.mp hi) (1001*K)
  let B := Subgroup.zpowers (t ^ (2*n+1))
  let A (a : G) := B.map (MulAut.conj a).toMonoidHom
  have sub : B ≤ Z :=
    Subgroup.zpowers_le.mpr (Z.pow_mem (by rw [ht]; exact Subgroup.mem_zpowers _) _)
  have comm : ∀ u ∈ Z, ∀ v ∈ B, u * v = v * u := by
    intro u hu v hv
    let : CommGroup Z := IsCyclic.commGroup
    exact congrArg (fun b : Z => b.val) (mul_comm (⟨u,hu⟩ : Z) (⟨v,sub hv⟩ : Z))
  have same : ∀ a b, Line Z a b → A b ≤ A a := by
    rintro a b l _ ⟨v,hv,rfl⟩
    refine ⟨v,hv,?_⟩
    change a * v * a⁻¹ = b * v * b⁻¹
    calc
      _ = a * (v * (a⁻¹ * b)) * b⁻¹ := by group
      _ = _ := by rw [← comm _ l _ hv]; group
  have equiv : ∀ g a r, r ∈ A a → g * r * g⁻¹ ∈ A (g * a) := by
    rintro g a _ ⟨v,hv,rfl⟩
    refine ⟨v,hv,?_⟩
    change g * a * v * (g * a)⁻¹ = g * (a * v * a⁻¹) * g⁻¹
    group
  have fix : ∀ {a r}, r ∈ A a → Line Z a (r * a) := by
    rintro a _ ⟨v,hv,rfl⟩
    change a⁻¹ * (a * v * a⁻¹ * a) ∈ Z
    simpa [mul_assoc] using sub hv
  have big : ∀ {a r}, r ∈ A a → r ≠ 1 → ∀ x, 1000*K ≤ sep D Z a x (r * x) := by
    rintro a r mem ne x
    let p := foot D Z a x
    have h : 1001 * K ≤ D.d p (r * p) := by
      obtain ⟨v,hv,rfl⟩ := mem
      change 1001*K ≤ D.d p (a * v * a⁻¹ * p)
      have e : p⁻¹ * (a * v * a⁻¹ * p) = v := by
        calc
          _ = (a⁻¹ * p)⁻¹ * (v * (a⁻¹ * p)) := by group
          _ = v := by rw [← comm _ (foot_gate D Z a x).line _ hv, inv_mul_cancel_left]
      rw [← D.norm_eq,e]
      exact long v hv (by rintro rfl; exact ne (map_one _))
    have g := foot_gate D Z a (r*x)
    have g' := foot_gate D Z (r*a) (r*x)
    have e := sys.gate g ((fix mem).trans g'.line)
    have e' := g'.min _ ((fix mem).symm.trans g.line)
    rw [foot_left] at e e'
    have l := D.tri p (foot D Z a (r*x)) (r*p)
    unfold p at *
    unfold sep; omega
  let S : Spins D Z K := ⟨A,sys,fun {_ _} l => le_antisymm (same _ _ l.symm) (same _ _ l),
    equiv,fix,big⟩
  have killed : (S.f t) ^ (2*n+1) = 1 := by
    rw [← map_pow]
    apply S.kill (a := 1)
    change t ^ (2*n+1) ∈ A 1
    exact ⟨t ^ (2*n+1),Subgroup.mem_zpowers _, by simp⟩
  have p : S.P = Subgroup.zpowers (S.f t) :=
    (congrArg (fun P : Subgroup G => P.map S.f) ht).trans (S.f.map_zpowers t)
  have fn : Finite S.P := by
    rw [p]
    exact not_infinite_iff_finite.mp (fun h => infinite_zpowers.mp h
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,by omega,killed⟩))
  refine ⟨S,fn,?_⟩
  rw [p]
  rintro y ⟨q,rfl⟩ e
  have h : ((S.f t)^q) ^ (2*n+1) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, killed, one_zpow]
  rwa [pow_succ, pow_mul, e, one_pow, one_mul] at h

namespace Spins

variable {D : Geometry G} {Z : Subgroup G} {K : ℕ} (S : Spins D Z K)

structure Arc (S : Spins D Z K) where
  a : G
  b : G
  straight : D.d a b = S.d (S.f a) (S.f b)

namespace Arc
variable {S} (I J : S.Arc)
abbrev A := S.f I.a
abbrev B := S.f I.b
noncomputable abbrev L := S.d I.A I.B

def region : Set S.Q :=
  {u | ∃ z, S.f z = u ∧ D.d I.a z + D.d z I.b ≤ I.L + 2*K}

lemma atA : I.A ∈ I.region := ⟨I.a,rfl,by rw [D.self,I.straight]; unfold L A B; omega⟩
lemma atB : I.B ∈ I.region := ⟨I.b,rfl,by rw [D.self,I.straight]; unfold L A B; omega⟩

lemma between {x : S.Q} (h : x ∈ I.region) : S.d I.A x + S.d x I.B ≤ I.L + 2*K := by
  obtain ⟨z,rfl,e⟩ := h
  exact (Nat.add_le_add (S.le _ _) (S.le _ _)).trans e

structure Corner (I J : S.Arc) (x y : S.Q) : Prop where
  mem : x ∈ I.region
  mem' : y ∈ J.region
  close : S.d x y ≤ 150*K
  best : ∀ u ∈ I.region, ∀ v ∈ J.region, S.d u v ≤ 150*K →
    S.d I.A x + S.d y J.B ≤ S.d I.A u + S.d v J.B

lemma corner (join : I.B = J.A) : ∃ x y, Corner I J x y := by
  classical
  have e : ∃ n, ∃ x ∈ I.region, ∃ y ∈ J.region, S.d x y ≤ 150*K ∧
      S.d I.A x + S.d y J.B = n :=
    ⟨_,I.B,I.atB,J.A,J.atA,by rw [join,S.self]; omega,rfl⟩
  obtain ⟨x,hx,y,hy,c,l⟩ := Nat.find_spec e
  exact ⟨x,y,hx,hy,c,fun u hu v hv d => l.le.trans (Nat.find_min' e ⟨u,hu,v,hv,d,rfl⟩)⟩

structure Leg (I : S.Arc) (x y : G) : Prop where
  start : S.f x ∈ I.region
  stop : S.f y ∈ I.region
  short : D.d x y ≤ S.d (S.f x) (S.f y) + 10*K
  ordered : S.d I.A (S.f x) + D.d x y + S.d (S.f y) I.B ≤ I.L + 6*K
  near : ∀ p, D.d x p + D.d p y ≤ D.d x y + K →
    ∃ u ∈ I.region, S.d (S.f p) u ≤ 12*K

lemma leg {x y : S.Q} (hx : x ∈ I.region) (hy : y ∈ I.region)
    (order : S.d I.A x + S.d y I.B + 10 * K ≤ I.L) :
    ∃ p q, S.f p = x ∧ S.f q = y ∧ I.Leg p q := by
  obtain ⟨p,rfl,hp⟩ := hx
  obtain ⟨q,rfl,hq⟩ := hy
  have e : D.d I.a I.b = I.L := I.straight
  have f := D.four I.a p I.b q
  rw [D.symm I.b q] at f
  have k := S.sys.big
  have t : I.L ≤ S.d I.A (S.f p) + S.d (S.f p) I.B := S.tri _ _ _
  have t' : I.L ≤ S.d I.A (S.f q) + S.d (S.f q) I.B := S.tri _ _ _
  have h₁ : S.d I.A (S.f p) ≤ D.d I.a p := S.le _ _
  have h₂ : S.d (S.f p) I.B ≤ D.d p I.b := S.le _ _
  have h₃ : S.d I.A (S.f q) ≤ D.d I.a q := S.le _ _
  have h₄ : S.d (S.f q) I.B ≤ D.d q I.b := S.le _ _
  have lin : D.d I.a p + D.d p q + D.d q I.b ≤ I.L + 5*K := by omega
  have tr := S.tri I.A (S.f p) I.B
  change I.L ≤ _ at tr
  have tr' := S.tri (S.f p) (S.f q) I.B
  refine ⟨p,q,rfl,rfl,⟨p,rfl,hp⟩,⟨q,rfl,hq⟩,by omega,by omega,?_⟩
  intro z hz
  have a₁ := D.tri I.a p z
  have a₂ := D.tri z q I.b
  obtain ⟨w,hw,hw'⟩ := D.path I.a I.b (min (D.d I.a z) I.L) (by omega)
  have four := D.four I.a z I.b w
  rw [D.symm I.b w] at four
  exact ⟨_,⟨w,rfl,by omega⟩,(S.le z w).trans (by omega)⟩

variable {I J} {x y p q a : G}

lemma Leg.slide (l : I.Leg x y) {g : G} (h : S.f g = 1) : I.Leg (g*x) (g*y) := by
  have ex : S.f (g*x) = S.f x := by rw [map_mul,h,one_mul]
  have ey : S.f (g*y) = S.f y := by rw [map_mul,h,one_mul]
  constructor
  · rw [ex]; exact l.start
  · rw [ey]; exact l.stop
  · rw [ex,ey,D.left]; exact l.short
  · rw [ex,ey,D.left]; exact l.ordered
  intro p hp
  have h₁ : D.d (g*x) p = D.d x (g⁻¹*p) := by rw [← D.left g x,mul_inv_cancel_left]
  have h₂ : D.d p (g*y) = D.d (g⁻¹*p) y := by rw [← D.left g (g⁻¹*p),mul_inv_cancel_left]
  rw [D.left,h₁,h₂] at hp
  obtain ⟨u,m,c⟩ := l.near _ hp
  rw [map_mul,map_inv,h,inv_one,one_mul] at c
  exact ⟨u,m,c⟩

lemma Leg.follow (l : I.Leg x y) (z : G) (c : S.d (S.f z) (S.f x) ≤ 150 * K) :
    ∃ u v, S.f u = S.f x ∧ S.f v = S.f y ∧ I.Leg u v ∧ D.d z u ≤ 150*K := by
  obtain ⟨u,e,d⟩ := S.lift_from z (S.f x)
  let g := u * x⁻¹
  have h : S.f g = 1 := by unfold g; rw [map_mul,map_inv,e,mul_inv_cancel]
  refine ⟨g*x,g*y, by rw [map_mul,h,one_mul], by rw [map_mul,h,one_mul], l.slide h, ?_⟩
  unfold g
  rw [inv_mul_cancel_right,d]; exact c

lemma Corner.refuse (l : I.Leg x y) (l' : J.Leg p q) (c : Corner I J (S.f y) (S.f p))
    (e : 200 * K ≤ sep D Z a x y) (e' : 200 * K ≤ sep D Z a p q) :
    100*K < S.d (S.f (foot D Z a x)) (S.f (foot D Z a q)) := by
  by_contra! short
  have b := S.sys.breaks (foot_gate D Z a x) (foot_gate D Z a y)
    (show K ≤ sep D Z a x y by omega)
  have b' := S.sys.breaks (foot_gate D Z a p) (foot_gate D Z a q)
    (show K ≤ sep D Z a p q by omega)
  obtain ⟨u,mu,du⟩ := l.near (foot D Z a x)
    (by have := D.tri (foot D Z a x) (foot D Z a y) y; omega)
  obtain ⟨v,mv,dv⟩ := l'.near (foot D Z a q)
    (by have := D.tri p (foot D Z a p) (foot D Z a q); omega)
  have best := c.best u mu v mv (by
    have := S.tri u (S.f (foot D Z a x)) v
    have := S.tri (S.f (foot D Z a x)) (S.f (foot D Z a q)) v
    rw [S.symm] at du
    omega)
  have win : S.d I.A u + 150*K ≤ S.d I.A (S.f y) := by
    have := l.ordered
    have t : I.L ≤ S.d I.A (S.f y) + S.d (S.f y) I.B := S.tri _ _ _
    have := S.tri I.A (S.f x) u
    have := S.tri (S.f x) (S.f (foot D Z a x)) u
    have := S.le x (foot D Z a x)
    unfold sep at e; omega
  have win' : S.d v J.B + 150*K ≤ S.d (S.f p) J.B := by
    have := l'.ordered
    have t : J.L ≤ S.d J.A (S.f p) + S.d (S.f p) J.B := S.tri _ _ _
    have := S.tri v (S.f q) J.B
    have := S.tri v (S.f (foot D Z a q)) (S.f q)
    have := S.le (foot D Z a q) q
    rw [S.symm] at dv
    unfold sep at e'; omega
  have := S.sys.big
  omega

variable {M N : S.Arc}

lemma order {u x y v : S.Q} (c : M.Corner I u x) (c' : I.Corner J y v)
    (e : M.B = I.A) (e' : I.B = J.A)
    (bad : M.L + J.L + 1000 * K < S.d I.A J.B + S.d M.A I.B) :
    S.d I.A x + S.d y I.B + 10*K ≤ I.L := by
  have b₁ := M.between c.mem
  have b₂ := I.between c.mem'
  have b₃ := I.between c'.mem
  have b₄ := J.between c'.mem'
  rw [e] at b₁
  rw [← e'] at b₄
  have c₁ := c.close
  have c₂ := c'.close
  have := S.tri I.A y J.B
  have := S.tri y v J.B
  have := S.tri M.A u I.B
  have := S.tri u x I.B
  have t := S.tri I.A u x
  rw [S.symm I.A u] at t
  have t' := S.tri y v I.B
  rw [S.symm v I.B] at t'
  omega

def Hit (I : S.Arc) (a : G) := ∃ u ∈ I.region, ∃ z, Line Z a z ∧ S.d u (S.f z) ≤ 160*K

lemma no_opposite {R : ℕ} (bd : ∀ t ∈ S.P, S.d 1 t ≤ R) (a : G)
    (bad : I.L + M.L + (1000 * K + 2 * R) < S.d I.A M.A + S.d I.B M.B) :
    ¬I.Hit a ∨ ¬M.Hit a := by
  by_contra! both
  obtain ⟨⟨u,hu,x,lx,hx⟩,v,hv,y,ly,hy⟩ := both
  have inP : (S.f x)⁻¹ * S.f y ∈ S.P := by
    rw [← map_inv, ← map_mul]; exact ⟨_,lx.symm.trans ly,rfl⟩
  have close := bd _ inP
  rw [← S.left (S.f x) 1, mul_one, mul_inv_cancel_left] at close
  have := I.between hu
  have := M.between hv
  have := S.tri u (S.f x) v
  have := S.tri (S.f x) (S.f y) v
  rw [S.symm] at hy
  have := S.tri I.A u M.A
  have t := S.tri u v M.A
  rw [S.symm v M.A] at t
  have t' := S.tri I.B u M.B
  rw [S.symm I.B u] at t'
  have := S.tri u v M.B
  omega

lemma off {a x y : G} (e : ¬I.Hit a) (l : I.Leg x y) : sep D Z a x y ≤ K := by
  by_contra! h
  have b := S.sys.breaks (foot_gate D Z a x) (foot_gate D Z a y) h.le
  have t := D.tri (foot D Z a x) (foot D Z a y) y
  obtain ⟨u,hu,d⟩ := l.near (foot D Z a x) (by omega)
  exact e ⟨u,hu,_,(foot_gate D Z a x).line,by rw [S.symm]; omega⟩

lemma gap_off {a x y : G} (e : ¬I.Hit a) (hx : S.f x ∈ I.region)
    (d : D.d x y ≤ 150 * K) : sep D Z a x y ≤ K := by
  by_contra! h
  have b := S.sys.breaks (foot_gate D Z a x) (foot_gate D Z a y) h.le
  exact e ⟨_,hx,_,(foot_gate D Z a x).line,(S.le _ _).trans (by omega)⟩

lemma gap_off' {a x y : G} (e : ¬I.Hit a) (hy : S.f y ∈ I.region)
    (d : D.d x y ≤ 150 * K) : sep D Z a x y ≤ K := by
  rw [sep_symm]; exact gap_off e hy (by rwa [D.symm])

noncomputable def proj (S : Spins D Z K) (a x : G) := S.f (foot D Z a x)

lemma proj_le (S : Spins D Z K) (a x y : G) : S.d (proj S a x) (proj S a y) ≤ sep D Z a x y :=
  S.le _ _

lemma leg_proj {x y : G} (l : I.Leg x y) (a : G) :
    sep D Z a x y ≤ S.d (proj S a x) (proj S a y) + 11*K := by
  by_cases h : K ≤ sep D Z a x y
  · have b := S.sys.breaks (foot_gate D Z a x) (foot_gate D Z a y) h
    have := l.short
    have := S.tri (S.f x) (proj S a x) (S.f y)
    have := S.tri (proj S a x) (proj S a y) (S.f y)
    have := S.le x (foot D Z a x)
    have := S.le (foot D Z a y) y
    unfold proj sep at *; omega
  omega

lemma gap_cap {S : Spins D Z K} {a x y : G} (e : D.d x y ≤ 150 * K) : sep D Z a x y ≤ 151 * K :=
  (S.sys.sep_le a x y).trans (by omega)

lemma rim {a x y z w : G} (h : S.d (proj S a x) (proj S a w) ≤ 67 * K) :
    S.d (proj S a y) (proj S a z) ≤ sep D Z a x y + 67*K + sep D Z a z w := by
  have l := proj_le S a x y
  have r := proj_le S a z w
  have t := S.tri (proj S a y) (proj S a x) (proj S a z)
  have t' := S.tri (proj S a x) (proj S a w) (proj S a z)
  rw [S.symm (proj S a y) (proj S a x)] at t
  rw [S.symm (proj S a w) (proj S a z)] at t'
  omega

lemma pivot_clash {a x i y j z m w n t : G}
    (hi : 930 * K ≤ sep D Z a x t) (sm : S.d (proj S a x) (proj S a t) ≤ 67 * K)
    (l₁ : I.Leg x i) (l₂ : J.Leg y j) (l₃ : M.Leg z m) (l₄ : N.Leg w n)
    (h₁ : D.d i y ≤ 150 * K) (h₂ : D.d j z ≤ 150 * K) (h₃ : D.d m w ≤ 150 * K)
    (h₄ : D.d n t ≤ 150 * K) (te : S.f t = S.f x)
    (c₁ : I.Corner J (S.f i) (S.f y)) (c₂ : J.Corner M (S.f j) (S.f z))
    (c₃ : M.Corner N (S.f m) (S.f w)) (c₄ : N.Corner I (S.f n) (S.f x))
    (off₁ : ¬I.Hit a ∨ ¬M.Hit a) (off₂ : ¬J.Hit a ∨ ¬N.Hit a) : False := by
  have big := S.sys.big
  have tt : S.f t ∈ I.region := te.symm ▸ l₁.start
  have tr := sep_tri D Z a
  have t₁ := tr x i y
  have t₂ := tr x y j
  have t₃ := tr x j z
  have t₄ := tr x z m
  have t₅ := tr x m w
  have t₆ := tr x w n
  have t₇ := tr x n t
  have r₁ := tr i y t
  have r₂ := tr y j t
  have r₃ := tr j z t
  have r₄ := tr z m t
  have r₅ := tr m w t
  have r₆ := tr w n t
  have p₁ := (leg_proj l₁ a).trans (Nat.add_le_add_right (rim (y := x) (z := i) sm) _)
  have p₂ := (leg_proj l₂ a).trans (Nat.add_le_add_right (rim (y := y) (z := j) sm) _)
  have p₃ := (leg_proj l₃ a).trans (Nat.add_le_add_right (rim (y := z) (z := m) sm) _)
  have p₄ := (leg_proj l₄ a).trans (Nat.add_le_add_right (rim (y := w) (z := n) sm) _)
  have d₀ := sep_self D Z a x
  rcases off₁ with u|u <;> rcases off₂ with v|v
  · have := off u l₁
    have := off v l₂
    have := gap_off u l₁.stop h₁
    have := gap_off v l₂.stop h₂
    have := gap_off' u tt h₄
    have := gap_cap (S := S) (a := a) h₃
    have := rim (y := z) (z := n) sm
    exact (not_lt_of_ge (show S.d (proj S a z) (proj S a n) ≤ 100*K by omega))
      (Corner.refuse l₃ l₄ c₃ (a := a) (by omega) (by omega))
  · have := off u l₁
    have := off v l₄
    have := gap_off u l₁.stop h₁
    have := gap_off' v l₄.start h₃
    have := gap_off' u tt h₄
    have := gap_cap (S := S) (a := a) h₂
    have := rim (y := y) (z := m) sm
    exact (not_lt_of_ge (show S.d (proj S a y) (proj S a m) ≤ 100*K by omega))
      (Corner.refuse l₂ l₃ c₂ (a := a) (by omega) (by omega))
  · have := off u l₃
    have := off v l₂
    have := gap_off' v l₂.start h₁
    have := gap_off v l₂.stop h₂
    have := gap_off u l₃.stop h₃
    have := gap_cap (S := S) (a := a) h₄
    have := tr i y j
    have := tr i j z
    have := tr i z m
    have := tr i m w
    have h := proj_le S a i w
    rw [S.symm] at h
    exact (not_lt_of_ge (show S.d (proj S a w) (proj S a i) ≤ 100*K by omega))
      (Corner.refuse l₄ l₁ c₄ (a := a) (by omega) (by omega))
  · have := off u l₃
    have := off v l₄
    have := gap_off' u l₃.start h₂
    have := gap_off u l₃.stop h₃
    have := gap_off v l₄.stop h₄
    have := gap_cap (S := S) (a := a) h₁
    have := rim (y := x) (z := j) sm
    exact (not_lt_of_ge (show S.d (proj S a x) (proj S a j) ≤ 100*K by omega))
      (Corner.refuse l₁ l₂ c₁ (a := a) (by omega) (by omega))

lemma close_chain {R : ℕ} (bd : ∀ t ∈ S.P, S.d 1 t ≤ R)
    {x i y j z m w n t : G} (l₁ : I.Leg x i) (l₂ : J.Leg y j) (l₃ : M.Leg z m) (l₄ : N.Leg w n)
    (h₁ : D.d i y ≤ 150 * K) (h₂ : D.d j z ≤ 150 * K) (h₃ : D.d m w ≤ 150 * K)
    (h₄ : D.d n t ≤ 150 * K) (te : S.f t = S.f x)
    (c₁ : I.Corner J (S.f i) (S.f y)) (c₂ : J.Corner M (S.f j) (S.f z))
    (c₃ : M.Corner N (S.f m) (S.f w)) (c₄ : N.Corner I (S.f n) (S.f x))
    (bad₁ : I.L + M.L + (1000 * K + 2 * R) < S.d I.A M.A + S.d I.B M.B)
    (bad₂ : J.L + N.L + (1000 * K + 2 * R) < S.d J.A N.A + S.d J.B N.B) : t = x := by
  by_contra ne
  have h : t * x⁻¹ ∈ S.kernel := (QuotientGroup.eq_one_iff _).mp
    (show S.f (t*x⁻¹) = 1 by rw [map_mul,map_inv,te,mul_inv_cancel])
  obtain ⟨a,r,hr,_,sm,hi⟩ := S.shorten h (mt mul_inv_eq_one.mp ne) x
  rw [inv_mul_cancel_right] at sm hi
  have g := foot_gate D Z a (r*t)
  have g' := foot_gate D Z (r*a) (r*t)
  have e := S.sys.gate g ((S.fix hr).trans g'.line)
  have e' := g'.min _ ((S.fix hr).symm.trans g.line)
  rw [foot_left] at e e'
  have q : S.d (proj S a x) (proj S a t) ≤ 67*K := by
    have l := S.le (foot D Z a x) (r * foot D Z a t)
    rw [map_mul,S.kill hr,one_mul] at l
    have h := D.tri (foot D Z a x) (foot D Z a (r*t)) (r * foot D Z a t)
    unfold sep at sm
    exact l.trans (by omega)
  exact pivot_clash hi q l₁ l₂ l₃ l₄ h₁ h₂ h₃ h₄ te c₁ c₂ c₃ c₄
    (no_opposite bd a bad₁) (no_opposite bd a bad₂)

lemma next_bound {x i y : G} (l : I.Leg x i) (e : I.B = J.A) (gap : D.d i y ≤ 150 * K) :
    S.d I.A (S.f x) + D.d x y + S.d J.A (S.f y) ≤ I.L + 306*K := by
  have t := D.tri x i y
  have b := S.tri J.A (S.f i) (S.f y)
  rw [S.symm J.A (S.f i),← e] at b
  have := S.le i y
  have := l.ordered
  rw [← e]
  omega

lemma diagonal (S : Spins D Z K) (u v : S.Q) (x y : G) :
    S.d u v ≤ S.d u (S.f x) + D.d x y + S.d v (S.f y) := by
  have h := S.tri u (S.f x) v
  have h' := S.tri (S.f x) (S.f y) v
  rw [S.symm (S.f y) v] at h'
  have := S.le x y
  omega

lemma quad {R : ℕ} (bd : ∀ t ∈ S.P, S.d 1 t ≤ R)
    (ab : I.B = J.A) (bc : J.B = M.A) (cd : M.B = N.A) (da : N.B = I.A) :
    S.d I.A M.A + S.d J.A N.A ≤ max (I.L + M.L) (J.L + N.L) + (1000*K + 2*R) := by
  by_contra! bad
  have b₁ : I.L + M.L + (1000*K + 2*R) < S.d I.A M.A + S.d I.B M.B := by
    rw [ab,cd]; omega
  have b₂ : J.L + N.L + (1000*K + 2*R) < S.d J.A N.A + S.d J.B N.B := by
    rw [bc,da,S.symm M.A I.A]; omega
  obtain ⟨i,y,c₁⟩ := I.corner J ab
  obtain ⟨j,z,c₂⟩ := J.corner M bc
  obtain ⟨m,w,c₃⟩ := M.corner N cd
  obtain ⟨n,x,c₄⟩ := N.corner I da
  obtain ⟨x₁,i₁,rfl,rfl,l₁⟩ := I.leg c₄.mem' c₁.mem (order c₄ c₁ da ab (by
    rw [bc,ab,S.symm N.A J.A]; omega))
  obtain ⟨y₀,j₀,rfl,rfl,l₂'⟩ := J.leg c₁.mem' c₂.mem (order c₁ c₂ ab bc (by
    rw [cd,bc]; omega))
  obtain ⟨z₀,m₀,rfl,rfl,l₃'⟩ := M.leg c₂.mem' c₃.mem (order c₂ c₃ bc cd (by
    rw [da,cd,S.symm M.A I.A]; omega))
  obtain ⟨w₀,n₀,rfl,rfl,l₄'⟩ := N.leg c₃.mem' c₄.mem (order c₃ c₄ cd da (by
    rw [ab,da,S.symm N.A J.A,S.symm M.A I.A]; omega))
  obtain ⟨y₁,j₁,ey,ej,l₂,h₁⟩ := l₂'.follow i₁ c₁.close
  rw [← ey] at c₁
  rw [← ej] at c₂
  obtain ⟨z₁,m₁,ez,em,l₃,h₂⟩ := l₃'.follow j₁ c₂.close
  rw [← ez] at c₂
  rw [← em] at c₃
  obtain ⟨w₁,n₁,ew,en,l₄,h₃⟩ := l₄'.follow m₁ c₃.close
  rw [← ew] at c₃
  rw [← en] at c₄
  obtain ⟨t,et,d⟩ := S.lift_from n₁ (S.f x₁)
  have h₄ := d.le.trans c₄.close
  have e := close_chain bd l₁ l₂ l₃ l₄ h₁ h₂ h₃ h₄ et c₁ c₂ c₃ c₄ b₁ b₂
  rw [e] at h₄
  have r₁ := next_bound l₁ ab h₁
  have r₂ := next_bound l₂ bc h₂
  have r₃ := next_bound l₃ cd h₃
  have r₄ := next_bound l₄ da h₄
  have t₁ := diagonal S I.A M.A x₁ z₁
  have t₂ := diagonal S J.A N.A y₁ w₁
  have f := D.four x₁ y₁ z₁ w₁
  rw [D.symm x₁ w₁] at f
  have := S.sys.big
  omega

lemma exists_arc (S : Spins D Z K) (a b : S.Q) : ∃ I : S.Arc, I.A = a ∧ I.B = b := by
  obtain ⟨x,rfl⟩ := S.sur a
  obtain ⟨y,rfl,e⟩ := S.lift_from x b
  exact ⟨⟨x,y,e⟩,rfl,rfl⟩

end Arc

lemma hyperbolic (fin : Finite S.P) :
    Nonempty (Geometry S.Q) := by
  obtain ⟨R,bd⟩ := ((Set.toFinite (S.P : Set S.Q)).image (S.d 1)).bddAbove
  apply S.geom_of_four (1000*K + 2*R)
  intro a b c d
  obtain ⟨I,rfl,rfl⟩ := Arc.exists_arc S a b
  obtain ⟨J,ab,rfl⟩ := Arc.exists_arc S I.B c
  obtain ⟨M,bc,rfl⟩ := Arc.exists_arc S J.B d
  obtain ⟨N,cd,da⟩ := Arc.exists_arc S M.B I.A
  have h := Arc.quad (R := R) (fun t ht => bd ⟨t,ht,rfl⟩) ab.symm bc.symm cd.symm da
  unfold Arc.L at h
  rw [ab,bc,cd,da,S.symm M.B I.A,add_comm (S.d I.B J.B) (S.d I.A M.B)] at h
  exact h

def Uniform (D : Geometry G) (K : ℕ) : Prop :=
  ∀ x, ¬IsOfFinOrder x → D.d 1 x ≤ 30 * D.δ + 10 → ∃ l : ℕ, 0 < l ∧ D.d 1 (x ^ l) ≤ K ∧
    ∀ n : ℕ, D.d 1 ((x ^ l)^n) + D.d 1 (x ^ l) ≤ D.d 1 (x ^ l * (x ^ l)^n) + K

lemma uniform_bound (D : Geometry G) : ∃ R, ∀ K ≥ R, Uniform D K := by
  have aux : ∀ x : G, ∃ r : ℕ, ¬IsOfFinOrder x → ∃ l : ℕ, 0 < l ∧ D.d 1 (x ^ l) ≤ r ∧
      ∀ n : ℕ, D.d 1 ((x ^ l)^n) + D.d 1 (x ^ l) ≤ D.d 1 (x ^ l * (x ^ l)^n) + r := by
    intro x
    by_cases ht : IsOfFinOrder x
    · exact ⟨0,fun h => (h ht).elim⟩
    obtain ⟨l,hl,B,t⟩ := D.straight_power x ht
    refine ⟨D.d 1 (x^l) + B, fun _ => ⟨l,hl,by omega,fun n => ?_⟩⟩
    have h := t.add n 1
    rw [pow_one,pow_succ'] at h
    omega
  choose r hr using aux
  obtain ⟨R,h⟩ := ((D.proper (30 * D.δ + 10)).image r).bddAbove
  refine ⟨R, fun K le x hx short => ?_⟩
  have b : r x ≤ K := (show r x ≤ R from h ⟨x,short,rfl⟩).trans le
  obtain ⟨n,hn,d,t⟩ := hr x hx
  exact ⟨n,hn,d.trans b, fun i => (t i).trans (Nat.add_le_add_left b _)⟩

lemma progress_min (D : Geometry G) {x : G} (lo : ∀ p, D.d 1 x ≤ D.d p (x * p))
    (big : 30 * D.δ + 10 < D.d 1 x) (n : ℕ) :
    D.d 1 (x^n) + D.d 1 x ≤ D.d 1 (x * x^n) + (6 * D.δ + 3) := by
  rw [← pow_succ', show 6 * D.δ + 3 = 5 * D.δ + 3 + D.δ by omega]
  apply D.progress x (5 * D.δ + 3) (by omega)
  obtain ⟨p,hp,hq⟩ := D.path 1 x (D.d 1 x / 2) (by omega)
  have b := D.four 1 x (x*p) (x*x)
  have c := D.four 1 p x (x*p)
  rw [D.left x p x, D.mul_left_norm, D.mul_left_norm] at b
  rw [D.mul_left_norm] at c
  have := lo p
  omega

lemma slide (S : Spins D Z K) {x w a p q : G} (ne : ¬ Line Z a (x*a))
    (lp : Line Z a p) (lq : Line Z a q) (step : D.d w (x * w) = D.d 1 x)
    (prog : D.d 1 w + D.d 1 x ≤ D.d 1 (x * w) + K)
    (long : D.d 1 p + D.d p q + D.d q w ≤ D.d 1 w + K)
    (large : 930 * K ≤ D.d p q) : D.d q (x*p) + 100 * K < D.d 1 x := by
  let u := foot D Z a (x*p)
  let v := foot D Z a (x*q)
  have gu := foot_gate D Z a (x*p)
  have gv := foot_gate D Z a (x*q)
  have k := S.sys.big
  have uv : D.d u v ≤ K := S.sys.bounded ne (lp.left x) (lq.left x) gu gv
  have pair : D.d p (x*q) + D.d q (x*p) ≤ D.d p (x*p) + D.d q (x*q) + 4*K := by
    have hu : D.d (x*p) u + D.d u p ≤ D.d (x*p) p + K := S.sys.gate gu lp
    have hv : D.d (x*q) v + D.d v q ≤ D.d (x*q) q + K := S.sys.gate gv lq
    have e := D.tri (x*p) u q
    have f := D.tri (x*q) v p
    have g := D.tri v u p
    have h := D.tri u v q
    rw [D.symm v u] at g
    rw [D.symm p (x*q),D.symm q (x*p),D.symm p (x*p),D.symm q (x*q)]
    omega
  have shift : ∀ z, D.d 1 z + D.d z w ≤ D.d 1 w + K →
      D.d z (x*z) ≤ D.d 1 x + 3*K := by
    intro z e
    have t := D.four 1 z (x*w) (x*z)
    rw [D.left,D.symm w z] at t
    have h := D.tri 1 x (x*z)
    rw [D.mul_left_norm] at h
    have h' := D.tri z w (x*w)
    omega
  have pw := D.tri p q w
  have oq := D.tri 1 p q
  have low := D.tri 1 p (x*w)
  have low' := D.tri p (x*q) (x*w)
  rw [D.left] at low'
  have sp := shift p (by omega)
  have sq := shift q (by omega)
  have t := D.tri p (x*p) q
  rw [D.symm (x*p) q] at t
  have f := D.four 1 q (x*w) (x*p)
  rw [D.left,D.symm w p] at f
  have h := D.tri 1 x (x*p)
  rw [D.mul_left_norm] at h
  have l := D.tri q w (x*w)
  omega

lemma classify (mal : Mal Z) (unif : Uniform D K)
    (bk : 6 * D.δ + 3 ≤ K) (y : S.Q) (hy : IsOfFinOrder y) :
    (∃ u, IsOfFinOrder u ∧ S.f u = y) ∨ ∃ t, t * y * t⁻¹ ∈ S.P := by
  classical
  have ex : ∃ n, ∃ x b : G, S.f x = S.f b * y * (S.f b)⁻¹ ∧ D.d 1 x = n := by
    obtain ⟨x,rfl⟩ := S.sur y
    exact ⟨_,x,1,by rw [map_one]; group,rfl⟩
  obtain ⟨x,b,eq,e⟩ := Nat.find_spec ex
  by_cases hx : IsOfFinOrder x
  · left
    refine ⟨b⁻¹ * x * b,?_,?_⟩
    · simpa [MulAut.conj_apply] using (MulAut.conj b⁻¹).toMonoidHom.isOfFinOrder hx
    rw [map_mul,map_mul,map_inv,eq]; group
  have minimal : ∀ p r, r ∈ S.kernel → D.d 1 x ≤ D.d p (r * (x * p)) := by
    intro p r hr
    apply e.le.trans
    apply Nat.find_min' ex
    have fr : S.f r = 1 := (QuotientGroup.eq_one_iff _).mpr hr
    refine ⟨p⁻¹ * (r * (x * p)),p⁻¹*b,?_,D.norm_eq _ _⟩
    simp only [map_mul,map_inv,fr,eq]; group
  have aux : ∃ l : ℕ, 0 < l ∧ (∀ p r, r ∈ S.kernel →
      D.d 1 (x^l) ≤ D.d p (r * (x^l * p)) + K) ∧
      ∀ n : ℕ, D.d 1 ((x^l)^n) + D.d 1 (x^l) ≤ D.d 1 (x^l * (x^l)^n) + K := by
    by_cases h : D.d 1 x ≤ 30 * D.δ + 10
    · obtain ⟨l,hl,short,pr⟩ := unif x hx h
      exact ⟨l,hl,fun p r _ => short.trans (Nat.le_add_left _ _),pr⟩
    refine ⟨1,Nat.one_pos,?_⟩
    rw [pow_one]
    have low : ∀ p, D.d 1 x ≤ D.d p (x*p) := fun p => by simpa using minimal p 1 S.kernel.one_mem
    exact ⟨fun p r hr => (minimal p r hr).trans (Nat.le_add_right _ _),
      fun n => (progress_min D low (by omega) n).trans (Nat.add_le_add_left bk _)⟩
  obtain ⟨l,hl,low,pr⟩ := aux
  let A := x^l
  obtain ⟨n,hn,yn⟩ := hy.exists_pow_eq_one
  have ker : A^n ∈ S.kernel := by
    apply (QuotientGroup.eq_one_iff _).mp
    change S.f (A^n) = 1
    unfold A
    rw [map_pow, map_pow, eq, ← pow_mul, Nat.mul_comm, pow_mul, conj_pow, yn, mul_one,
      mul_inv_cancel, one_pow]
  have non : A^n ≠ 1 := by
    intro h
    exact hx (isOfFinOrder_iff_pow_eq_one.mpr ⟨l*n,Nat.mul_pos hl hn,by rw [pow_mul]; exact h⟩)
  obtain ⟨a,r,m,nr,sm,high⟩ := S.shorten ker non 1
  rw [mul_one] at sm high
  by_cases axis : Line Z a (A*a)
  · right
    have nc : a⁻¹ * (A*a) ≠ 1 := by
      intro eq'
      have t : A = 1 := mul_right_cancel ((inv_mul_eq_one.mp eq').symm.trans (one_mul a).symm)
      exact non (by rw [t,one_pow])
    have h := mal _ axis nc (a⁻¹ * x * a) (by
      convert (show a⁻¹ * (A*a) ∈ Z from axis) using 1
      calc
        _ = a⁻¹ * (x * A) * x⁻¹ * a := by group
        _ = _ := by rw [(Commute.self_pow x l).eq]; unfold A; group)
    refine ⟨(S.f a)⁻¹ * S.f b, a⁻¹ * x * a,h,?_⟩
    rw [map_mul,map_mul,map_inv,eq]; group
  let p := foot D Z a 1
  let q := foot D Z a (A^n)
  have pg := foot_gate D Z a 1
  have qg := foot_gate D Z a (A^n)
  have step : D.d (A^n) (A * A^n) = D.d 1 A := by rw [(Commute.self_pow A n).eq,D.mul_left_norm]
  have br := S.sys.breaks pg qg (show K ≤ sep D Z a 1 (A^n) by omega)
  have sh : D.d q (A*p) + 100*K < D.d 1 A := S.slide axis pg.line qg.line step (pr n) br high
  have g := foot_gate D Z a (r*A^n)
  have g' := foot_gate D Z (r*a) (r*A^n)
  have e₁ := S.sys.gate g ((S.fix m).trans g'.line)
  have e₂ := g'.min _ ((S.fix m).symm.trans g.line)
  rw [foot_left] at e₁ e₂
  have d₁ := D.tri p (foot D Z a (r*A^n)) (r*q)
  have d₂ := D.tri p (r*q) (r*(A*p))
  rw [D.left] at d₂
  have l₁ : D.d 1 A ≤ D.d p (r * (A*p)) + K := low p r (S.in_kernel m)
  unfold sep at sm
  change D.d p (foot D Z a (r*A^n)) ≤ _ at sm
  change _ + D.d _ (r*q) ≤ _ at e₁
  omega

variable {p q x y z w a r u v : G}

lemma foot_on (l : Line Z a x) : foot D Z a x = x := by
  have e := (foot_gate D Z a x).min _ l
  rw [D.self] at e
  exact ((D.zero _ _).mp (by omega)).symm

lemma spin_point (m : r ∈ S.R a) (l : Line Z a x) : Line Z x (r*x) :=
  l.symm.trans ((S.fix m).trans (l.left r))

lemma spin_gap (m : r ∈ S.R a) (x : G) :
    D.d (foot D Z a (r*x)) (r * foot D Z a x) ≤ K := by
  have g := foot_gate D Z a (r*x)
  have g' := foot_gate D Z (r*a) (r*x)
  have e := S.sys.gate g ((S.fix m).trans g'.line)
  have e' := g'.min _ ((S.fix m).symm.trans g.line)
  rw [foot_left] at e e'
  omega

lemma spin_sep (m : r ∈ S.R a) (x y : G) :
    sep D Z a (r*x) (r*y) ≤ sep D Z a x y + 2*K := by
  have h := S.sys.axis_change (S.fix m) (r*x) (r*y)
  rwa [sep_left] at h

structure MinPair (S : Spins D Z K) (p x : G) : Prop where
  lo : ∀ b c, Line S.P (S.f p) (S.f b) → Line S.P (S.f x) (S.f c) → D.d p x ≤ D.d b c

variable {S} in
lemma MinPair.symm (m : S.MinPair p x) : S.MinPair x p where
  lo b c lb lc := by rw [D.symm, D.symm b]; exact m.lo _ _ lc lb

variable {S} in
lemma MinPair.tight (m : S.MinPair p x) : D.d p x = S.d (S.f p) (S.f x) := by
  obtain ⟨y, e, l⟩ := S.lift_from p (S.f x)
  apply le_antisymm _ (S.le _ _)
  rw [← l]
  exact m.lo _ _ (Line.self ..) (by rw [e]; exact Line.self ..)

variable {S} in
lemma MinPair.shift (m : S.MinPair p x) (g : G) : S.MinPair (g*p) (g*x) where
  lo b c lb lc := by
    have h := m.lo (g⁻¹ * b) (g⁻¹ * c)
      (by simpa only [Line, map_mul, map_inv, mul_inv_rev, mul_assoc] using lb)
      (by simpa only [Line, map_mul, map_inv, mul_inv_rev, mul_assoc] using lc)
    rwa [D.left g⁻¹, ← D.left g p x] at h

lemma projects (h : Line Z a x) : Line S.P (S.f a) (S.f x) := by
  change (S.f a)⁻¹ * S.f x ∈ Z.map S.f
  rw [← map_inv, ← map_mul]; exact ⟨_,h,rfl⟩

variable {S} in
lemma MinPair.low (m : S.MinPair p x) (l : Line S.P (S.f p) (S.f a)) :
    sep D Z a p x ≤ K := by
  by_contra! e
  have b := S.sys.breaks (foot_gate D Z a p) (foot_gate D Z a x) e.le
  have h := m.lo _ x (l.trans (S.projects (foot_gate D Z a x).line)) (Line.self ..)
  unfold sep at e; omega

variable {S} in
lemma MinPair.radius (m : S.MinPair p x) (l : Line Z p q) (ne : ¬ Line Z a p)
    (high : 400 * K ≤ sep D Z a p x) :
    D.d p (foot D Z a p) ≤ D.d q (foot D Z a q) + 2 * K := by
  have small := S.sys.parallel ne l
  have b := S.sys.breaks (foot_gate D Z a p) (foot_gate D Z a x) (by unfold sep at high; omega)
  have h := m.lo q x (S.projects l) (Line.self ..)
  have t₁ := D.tri q (foot D Z a q) x
  have t₂ := D.tri (foot D Z a q) (foot D Z a p) x
  have t₃ := D.tri (foot D Z a p) (foot D Z a x) x
  rw [D.symm (foot D Z a q) (foot D Z a p)] at t₂
  unfold sep at *; omega

lemma fork (mal : Mal Z) (m : S.MinPair p x) (l : Line Z p (u * p))
    (nu : u ≠ 1) (ne : ¬ Line Z a p) (h : 400 * K ≤ sep D Z a p x)
    (h' : 400 * K ≤ sep D Z a (u * p) (u * x)) : False := by
  have distinct : ¬Line Z a (u⁻¹ * a) := by
    intro eq
    have t : a⁻¹ * u * a ∈ Z := by
      have := Z.inv_mem eq
      simpa [mul_assoc] using this
    have pn : p⁻¹ * (u*p) ≠ 1 := by
      intro e
      exact nu (mul_right_cancel ((inv_mul_eq_one.mp e).symm.trans (one_mul p).symm))
    have c := mal _ l pn (a⁻¹ * p) (by
      rw [show a⁻¹ * p * (p⁻¹ * (u*p)) * (a⁻¹ * p)⁻¹ = a⁻¹ * u * a by group]
      exact t)
    exact ne c
  have hh : 400*K ≤ sep D Z (u⁻¹*a) p x := by
    rwa [← sep_left D Z u (u⁻¹*a), mul_inv_cancel_left]
  have e : D.d p (foot D Z (u⁻¹*a) p) = D.d (u*p) (foot D Z a (u*p)) := by
    rw [← D.left u p, ← foot_left, mul_inv_cancel_left]
  have h₁ := m.radius l ne h
  have h₂ := (m.shift u).radius l.symm (fun c => ne (c.trans l.symm)) h'
  have := S.sys.big
  rcases S.radial distinct h hh with c|c <;> omega

structure Gap (S : Spins D Z K) (p q : G) : Prop where
  line : Line Z p q
  low : ∀ v, Line Z p v → S.f v = S.f q → D.d p q ≤ D.d p v

lemma gap (p : G) (Y : S.Q) (h : Line S.P (S.f p) Y) : ∃ q, S.f q = Y ∧ S.Gap p q := by
  classical
  have ex : ∃ n, ∃ q, S.f q = Y ∧ Line Z p q ∧ D.d p q = n := by
    obtain ⟨b,hb,e⟩ := h
    exact ⟨_,p*b,by rw [map_mul,e,mul_inv_cancel_left],by simpa [Line] using hb,rfl⟩
  obtain ⟨q,eq,l,d⟩ := Nat.find_spec ex
  exact ⟨q,eq,l,fun v lv e => d.le.trans (Nat.find_min' ex ⟨v,e.trans eq,lv,rfl⟩)⟩

variable {S} in
lemma Gap.bound (h : S.Gap p q) (m : r ∈ S.R a) :
    sep D Z a p q ≤ sep D Z a p (r*q) + K := by
  by_cases e : Line Z a p
  · have l := e.trans h.line
    have l' := S.spin_point m l
    unfold sep
    rw [foot_on e, foot_on l, foot_on (l.trans l')]
    exact (h.low _ (h.line.trans l') (by rw [map_mul,S.kill m,one_mul])).trans
      (Nat.le_add_right _ _)
  exact (S.sys.parallel e h.line).trans (Nat.le_add_left _ _)

lemma gap_contra (m : r ∈ S.R a) (cl : sep D Z a x (r * w) ≤ 66 * K)
    (hi : 930 * K ≤ sep D Z a x w) (l : sep D Z a x p ≤ K)
    (l' : sep D Z a q z ≤ K) (g : S.Gap p q) (g' : S.Gap z w) (diff : ¬Line Z p z) : False := by
  have cp := S.sys.big
  have t₁ := sep_tri D Z a x p q
  have t₂ := sep_tri D Z a x q z
  have t₃ := sep_tri D Z a x z w
  by_cases e : Line Z a p
  · have nz : ¬Line Z a z := fun hz => diff (e.symm.trans hz)
    have q₁ := g.bound m
    have q₂ := sep_tri D Z a p x (r*q)
    have q₃ := sep_tri D Z a x (r*w) (r*q)
    have q₄ := S.spin_sep m w q
    have q₅ := sep_tri D Z a q z w
    have q₆ := S.sys.parallel nz g'.line
    rw [sep_symm _ _ _ p x] at q₂
    rw [sep_symm _ _ _ w q] at q₄
    omega
  have q₁ := g'.bound m
  have q₂ := sep_tri D Z a z x (r*w)
  rw [sep_symm _ _ _ z x] at q₂
  have q₃ := S.sys.parallel e g.line
  omega

lemma shifted_legs (m : r ∈ S.R a) (cl : sep D Z a x (r * w) ≤ 66 * K)
    (hi : 930 * K ≤ sep D Z a x w) (pq : sep D Z a p q ≤ K) (zw : sep D Z a z w ≤ K)
    (left : D.d x p = S.d (S.f x) (S.f p)) (right : D.d q z = S.d (S.f q) (S.f z)) :
    400*K ≤ sep D Z a p x ∧ 400*K ≤ sep D Z a q z := by
  have t := sep_tri D Z a x p q
  have t' := sep_tri D Z a x q z
  have t'' := sep_tri D Z a x z w
  have l := S.cross_bound a (x := x) (y := p) (by omega) r m
  have h := S.cross_bound a (x := z) (y := q) (by rw [D.symm,S.symm,right]; omega)
    r⁻¹ (inv_mem m)
  rw [← D.left r, mul_inv_cancel_left, D.symm (r * foot D Z a z)] at h
  rw [sep_symm _ _ _ z q] at h
  have d := S.spin_gap m w
  have f := D.tri (foot D Z a x) (foot D Z a (r*w)) (r*foot D Z a w)
  have b := D.tri (foot D Z a x) (r*foot D Z a w) (r*foot D Z a p)
  have c := D.tri (foot D Z a q) (foot D Z a x) (r*foot D Z a z)
  have e := D.tri (foot D Z a x) (r*foot D Z a w) (r*foot D Z a z)
  rw [D.left,D.symm (foot D Z a w)] at b e
  rw [D.symm (foot D Z a q) (foot D Z a x)] at c
  have l₁ := sep_tri D Z a p q z
  have l₂ := sep_tri D Z a p z w
  rw [sep_symm _ _ _ p x]
  unfold sep at *
  constructor <;> omega

lemma separated (mal : Mal Z)
    (y : S.Q) (hy : y ∈ S.P) (ne : y ≠ 1) (z : S.Q) (hz : z * y * z⁻¹ ∈ S.P) :
    z ∈ S.P := by
  classical
  by_contra out
  have ex : ∃ n, ∃ p x, S.f p ∈ S.P ∧ z * S.f x ∈ S.P ∧ D.d p x = n := by
    obtain ⟨x,e⟩ := S.sur z⁻¹
    exact ⟨_, 1, x, by rw [map_one]; exact one_mem _, by rw [e,mul_inv_cancel]; exact one_mem _,rfl⟩
  obtain ⟨p,x,hp,hx,eq⟩ := Nat.find_spec ex
  have pair : S.MinPair p x := by
    constructor
    intro b c l l'
    apply eq.le.trans
    apply Nat.find_min' ex
    refine ⟨b,c,?_,?_,rfl⟩
    · simpa [mul_assoc] using S.P.mul_mem hp l
    · simpa [mul_assoc] using S.P.mul_mem hx l'
  have px : ¬Line Z p x := by
    intro e
    have x' : S.f x ∈ S.P := by simpa [mul_assoc] using S.P.mul_mem hp (S.projects e)
    exact out (by simpa using S.P.mul_mem hx (S.P.inv_mem x'))
  obtain ⟨q,fq,g⟩ := S.gap p (y * S.f p) (S.P.mul_mem (inv_mem hp) (mul_mem hy hp))
  let u := q * p⁻¹
  have up : u*p = q := inv_mul_cancel_right _ _
  have fu : S.f u = y := by unfold u; rw [map_mul,map_inv,fq,mul_inv_cancel_right]
  have nu : u ≠ 1 := fun e => ne (by rw [← fu,e,map_one])
  have l : Line Z p (u*p) := up.symm ▸ g.line
  have eq' : Line S.P (S.f (u*x)) (S.f x) := by
    rw [map_mul,fu]
    change (y * S.f x)⁻¹ * S.f x ∈ S.P
    convert S.P.mul_mem (S.P.mul_mem (S.P.inv_mem hx) (S.P.inv_mem hz)) hx using 1
    group
  obtain ⟨w, fw, gap'⟩ := S.gap (u*x) _ eq'
  have wx : w ≠ x := by
    intro ew
    subst w
    have n : p⁻¹ * (u*p) ≠ 1 := fun e => nu (mul_right_cancel
      ((inv_mul_eq_one.mp e).symm.trans (one_mul p).symm))
    have b := mal _ l n (x⁻¹ * p) (by
      rw [show x⁻¹ * p * (p⁻¹ * (u*p)) * (x⁻¹ * p)⁻¹ = x⁻¹ * (u*x) by group]
      exact gap'.line.symm)
    exact px (Line.symm (show Line Z x p from b))
  have wk : w * x⁻¹ ∈ S.kernel := QuotientGroup.eq_one_iff _ |>.mp
    (show S.f (w*x⁻¹) = 1 by rw [map_mul,map_inv,fw,mul_inv_cancel])
  obtain ⟨a,r,m,_,cl,hi⟩ := S.shorten wk (mt mul_inv_eq_one.mp wx) x
  rw [inv_mul_cancel_right] at cl hi
  have pair' := pair.shift u
  have diff : ¬Line Z p (u*x) := fun e => px (by
    simpa only [inv_mul_cancel_left] using (l.symm.trans e).left u⁻¹)
  have cross : Line S.P (S.f a) (S.f p) ∨ Line S.P (S.f a) (S.f x) → False := by
    intro e
    have low : sep D Z a x p ≤ K ∧ sep D Z a (u*p) (u*x) ≤ K := by
      rcases e with h|h
      · rw [sep_symm _ _ _ x p]
        exact ⟨pair.low h.symm, pair'.low (((S.projects l).symm).trans h.symm)⟩
      · rw [sep_symm _ _ _ (u*p) (u*x)]
        exact ⟨pair.symm.low h.symm, pair'.symm.low (eq'.trans h.symm)⟩
    apply S.gap_contra m cl hi low.1 low.2 _ gap' diff
    rwa [up]
  have n₁ : ¬Line Z a p := fun e => cross (.inl (S.projects e))
  have n₂ : ¬Line Z a (u*x) := fun e => cross (.inr ((S.projects e).trans eq'))
  have high := S.shifted_legs m cl hi (S.sys.parallel n₁ l) (S.sys.parallel n₂ gap'.line)
    pair.symm.tight pair'.tight
  exact S.fork mal pair l nu n₁ high.1 high.2

end Spins
end Axis

lemma cyclic_filling (D : Geometry G) (Z : Subgroup G) [IsCyclic Z] [Infinite Z]
    (mal : ∀ y ∈ Z, y ≠ 1 → ∀ z, z * y * z⁻¹ ∈ Z → z ∈ Z)
    (s : Set G) (hs : s.Finite) :
    ∃ (H : Type) (_ : Group H) (f : G →* H), Function.Surjective f ∧
      Filling f (Z.map f) ∧ Set.InjOn f s := by
  obtain ⟨K, sys⟩ := Axis.system D Z mal
  obtain ⟨M, bd⟩ := ((hs.prod hs).image (fun z => D.d z.1 z.2)).bddAbove
  obtain ⟨R,unif⟩ := Axis.Spins.uniform_bound D
  obtain ⟨S, fin, odd⟩ := Axis.cyclic_spin
    (sys.mono (show K ≤ 10 * K + M + R + 1 by omega))
  refine ⟨S.Q, inferInstance, S.f, S.sur, ⟨S.hyperbolic fin, fun _ => S.keep,
    fun _ _ => S.old, S.classify mal (unif _ (by omega)) (by have := sys.big; omega),
    odd, fin, S.separated mal⟩, ?_⟩
  intro x hx y hy e
  have b : D.d x y ≤ M := bd ⟨(x,y),⟨hx,hy⟩,rfl⟩
  exact S.injectivity (QuotientGroup.eq.mp e) (by omega)

lemma long_filling (h : Good G) (s : Set G) (hs : s.Finite) (x : G) (hx : ¬IsOfFinOrder x) :
    ∃ (H : Type) (_ : Group H) (f : G →* H) (P : Subgroup H), Function.Surjective f ∧
      Filling f P ∧ Set.InjOn f s ∧ f x ∈ P := by
  let Z := Subgroup.centralizer {x}
  have : IsCyclic Z := h.centralizer_cyclic x hx
  have : Infinite Z := Infinite.of_injective (fun n : ℕ =>
    (⟨x ^ n, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.self_pow x n).symm⟩ : Z))
      (fun _ _ e => injective_pow_iff_not_isOfFinOrder.mpr hx (congrArg Subtype.val e))
  have mal : ∀ y ∈ Z, y ≠ 1 → ∀ z, z * y * z⁻¹ ∈ Z → z ∈ Z := by
    intro y hy ne z hz
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h.malnormal hx
      (Subgroup.mem_centralizer_singleton_iff.mp hy) ne
      (Subgroup.mem_centralizer_singleton_iff.mp hz))
  obtain ⟨D⟩ := h.geom
  obtain ⟨H, gH, f, sur, p, hi⟩ := cyclic_filling D Z mal s hs
  exact ⟨H, gH, f, _, sur, p, hi, x, Subgroup.mem_centralizer_singleton_iff.mpr (.refl x), rfl⟩

lemma fill (h : Good G) (s : Set G) (hs : s.Finite) (x : G) (hx : ¬IsOfFinOrder x) :
    ∃ (H : Type) (_ : Group H) (f : G →* H), Good H ∧ Safe f ∧ Set.InjOn f s ∧
      IsOfFinOrder (f x) := by
  obtain ⟨H, g, f, P, sur, p, hi, hxP⟩ := long_filling h s hs x hx
  let _ := p.finite
  exact ⟨H, g, f, p.good sur h, p.safe sur, hi,
    P.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨f x, hxP⟩ : P))⟩

namespace Amalgam

variable {V : Bool → Subgroup G} {C : Subgroup G} {x y z : G} {i j k l : Bool} {n m : ℕ}

inductive Run (V : Bool → Subgroup G) (C : Subgroup G) : ℕ → Bool → Bool → G → Prop where
  | single {i : Bool} {x : G} (hx : x ∈ V i) (out : x ∉ C) : Run V C 0 i i x
  | cons {i j k : Bool} {x y : G} {n : ℕ} (hx : x ∈ V i) (out : x ∉ C) (ne : i ≠ j)
      (tail : Run V C n j k y) : Run V C (n + 1) i k (x * y)

lemma Run.append (r : Run V C n i j x) (s : Run V C m k l y) (ne : j ≠ k) :
    Run V C (m + 1 + n) i l (x * y) := by
  induction r with
  | single hx out => exact .cons hx out ne s
  | cons hx out e t ih => rw [mul_assoc]; exact .cons hx out e (ih ne)

lemma Run.rev (r : Run V C n i j x) : Run V C n j i x⁻¹ := by
  induction r with
  | single hx out => exact .single (inv_mem hx) (by simpa)
  | @cons i j k x y n hx out e t ih =>
    rw [mul_inv_rev, Nat.add_comm n 1]
    exact ih.append (.single (inv_mem hx) (by simpa)) e.symm

structure Free (V : Bool → Subgroup G) (C : Subgroup G) : Prop where
  sub : ∀ i, C ≤ V i
  nontriv : ∀ {n i j x}, Run V C n i j x → x ∉ C
  gen : ∀ x, x ∈ C ∨ ∃ n i j, Run V C n i j x

lemma Run.exclude (r : Run V C n i j x) (F : Free V C) (ne : i ≠ k) : x ∉ V k := by
  intro h
  have s : Run V C 0 k k x⁻¹ := .single (inv_mem h) (by simpa using F.nontriv r)
  exact F.nontriv (s.append r ne.symm) (by simp)

lemma Run.cyclic (r : Run V C n i j x) (F : Free V C) (ne : i ≠ j) : ¬ IsOfFinOrder x := by
  intro hx
  obtain ⟨m, hm, e⟩ := hx.exists_pow_eq_one
  have aux : ∀ q : ℕ, ∃ p, Run V C p i j (x ^ (q + 1)) := by
    intro q
    induction q with
    | zero => exact ⟨n, by simpa⟩
    | succ q ih =>
      obtain ⟨p, s⟩ := ih
      rw [pow_succ]
      exact ⟨_, s.append r ne.symm⟩
  obtain ⟨p, s⟩ := aux (m - 1)
  rw [Nat.sub_add_cancel hm, e] at s
  exact F.nontriv s C.one_mem

lemma Run.mulC (r : Run V C n i j x) (sub : ∀ k, C ≤ V k) (hy : y ∈ C) :
    Run V C n i j (y * x) := by
  have keep : ∀ z, z ∉ C → y * z ∉ C := by
    intro z out h
    exact out (by simpa using C.mul_mem (C.inv_mem hy) h)
  cases r with
  | single hx out => exact .single (mul_mem (sub _ hy) hx) (keep _ out)
  | cons hx out e tail => rw [← mul_assoc]; exact .cons (mul_mem (sub _ hy) hx) (keep _ out) e tail

lemma Run.shorten (r : Run V C n i j x) (sub : ∀ k, C ≤ V k) (hy : y ∈ V i) :
    y * x ∈ C ∨ ∃ m ≤ n, ∃ k l, Run V C m k l (y * x) := by
  cases r with
  | single hx out =>
    by_cases h : y * x ∈ C
    · exact .inl h
    exact .inr ⟨0, le_rfl, _, _, .single (mul_mem hy hx) h⟩
  | @cons i j k a b n ha out e tail =>
    rw [← mul_assoc]
    by_cases h : y * a ∈ C
    · exact .inr ⟨n, Nat.le_succ _, _, _, tail.mulC sub h⟩
    exact .inr ⟨n + 1, le_rfl, _, _, .cons (mul_mem hy ha) h e tail⟩

lemma Run.torsion (r : Run V C n i j x) (F : Free V C) (hx : IsOfFinOrder x) :
    ∃ b i, b * x * b⁻¹ ∈ V i := by
  induction n using Nat.strong_induction_on generalizing x i j with
  | ind n ih =>
    have ij : i = j := by by_contra e; exact r.cyclic F e hx
    subst j
    cases r with
    | single hx _ => exact ⟨1, _, by simpa using hx⟩
    | @cons i j k a b n ha out e t =>
      have ht : IsOfFinOrder (b * a) := by
        simpa [MulAut.conj_apply, mul_assoc] using (MulAut.conj a⁻¹).toMonoidHom.isOfFinOrder hx
      have aux : ∃ c l, c * (b * a) * c⁻¹ ∈ V l := by
        rcases t.rev.shorten F.sub (inv_mem ha) with h | ⟨m, le, p, q, u⟩
        · exact ⟨1, i, by simpa using F.sub i (C.inv_mem h)⟩
        have v : Run V C m q p (b * a) := by simpa using u.rev
        exact ih m (by omega) v ht
      obtain ⟨c, l, hc⟩ := aux
      refine ⟨c * a⁻¹, l, ?_⟩
      convert hc using 1
      group

def Strict (V : Bool → Subgroup G) (C : Subgroup G) : Prop :=
  ∀ x ∈ C, x ≠ 1 → ∀ b ∈ V true, b ∉ C → b * x * b⁻¹ ∉ C

lemma Run.wrap (F : Free V C) (r : Run V C n i j x) (ne : k ≠ i) (ne' : j ≠ k)
    (hy : y ∈ V k) (out : y ∉ C) :
    (∃ m, Run V C m k k (y * x * y⁻¹)) ∧ y * x * y⁻¹ ∉ V l := by
  have w := (Run.cons hy out ne r).append (Run.single (inv_mem hy) (by simpa using out)) ne'
  refine ⟨⟨_, w⟩, ?_⟩
  by_cases e : k = l
  · subst l
    intro h
    have m := (V k).mul_mem ((V k).mul_mem ((V k).inv_mem hy) h) hy
    exact r.exclude F ne.symm (by simpa [mul_assoc] using m)
  exact w.exclude F e

lemma conj_ne (a : G) (h : x ≠ 1) : a * x * a⁻¹ ≠ 1 := by
  intro e
  apply h
  calc
    _ = a⁻¹ * (a * x * a⁻¹) * a := by group
    _ = _ := by rw [e]; group

lemma Run.conj (F : Free V C) (M : Strict V C) (r : Run V C n i j z)
    (hx : x ∈ V k) (ne : x ≠ 1) (outside : k = true → ∀ b ∈ V k, b * x * b⁻¹ ∉ C) :
    (i = k ∧ z ∈ V k) ∨ ((∃ m, Run V C m i i (z * x * z⁻¹)) ∧ z * x * z⁻¹ ∉ V k) := by
  have step : ∀ {p b w}, b ∈ V p → b ∉ C → p ≠ k → w ∈ V k →
      ((∃ m, Run V C m p p (b * (w * x * w⁻¹) * b⁻¹)) ∧ b * (w * x * w⁻¹) * b⁻¹ ∉ V k) := by
    intro p b w hb ho e hw
    by_cases h : w * x * w⁻¹ ∈ C
    · have kt : k ≠ true := fun u => outside u w hw h
      have pt : p = true := by cases p <;> cases k <;> simp_all
      subst p
      have s := Run.single (mul_mem (mul_mem hb (F.sub true h)) (inv_mem hb))
        (M _ h (conj_ne w ne) b hb ho)
      exact ⟨⟨_, s⟩, s.exclude F e⟩
    exact (Run.single (mul_mem (mul_mem hw hx) (inv_mem hw)) h).wrap F e e.symm hb ho
  induction r with
  | @single i b hb ho =>
    by_cases e : i = k
    · exact .inl ⟨e, e ▸ hb⟩
    exact .inr (by simpa using step hb ho e (one_mem (V k)))
  | @cons i j l b w n hb ho e r ih =>
    right
    have eq : b * w * x * (b * w)⁻¹ = b * (w * x * w⁻¹) * b⁻¹ := by group
    rw [eq]
    rcases ih with ⟨rfl, hw⟩ | ⟨⟨m, t⟩, _⟩
    · exact step hb ho e hw
    exact t.wrap F e e.symm hb ho

lemma central (F : Free V C) (M : Strict V C) (hx : x ∈ V k) (ne : x ≠ 1)
    (outside : k = true → ∀ b ∈ V k, b * x * b⁻¹ ∉ C) (comm : Commute x z) : z ∈ V k := by
  rcases F.gen z with hz | ⟨n, i, j, r⟩
  · exact F.sub k hz
  rcases r.conj F M hx ne outside with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  exfalso
  apply h
  rwa [← comm.eq, mul_inv_cancel_right]

open Monoid

section PO

variable {T : Bool → Type} [∀ i, Group (T i)] (φ : ∀ i, H →* T i)

abbrev vert (i : Bool) : Subgroup (PushoutI φ) := (PushoutI.of i).range
abbrev edge : Subgroup (PushoutI φ) := (PushoutI.base φ).range

lemma edge_le (i : Bool) : edge φ ≤ vert φ i := by
  rintro x ⟨h, rfl⟩
  exact ⟨φ i h, PushoutI.of_apply_eq_base φ i h⟩

lemma toWord {n : ℕ} {i j : Bool} {x : PushoutI φ} (r : Run (vert φ) (edge φ) n i j x) :
    ∃ w : CoprodI.Word T, PushoutI.Reduced φ w ∧ PushoutI.ofCoprodI w.prod = x ∧
      w.toList.head?.map Sigma.fst = some i := by
  have aux : ∀ i (a : T i), PushoutI.of i a ∉ edge φ → a ∉ (φ i).range := by
    rintro i a h ⟨u, rfl⟩
    exact h ⟨u, (PushoutI.of_apply_eq_base φ i u).symm⟩
  induction r with
  | @single i x hx out =>
    obtain ⟨a, rfl⟩ := hx
    have ha := aux i a out
    have ane : a ≠ 1 := fun e => ha (by rw [e]; exact one_mem _)
    let w : CoprodI.Word T := ⟨[⟨i, a⟩], by simp [ane], by simp⟩
    exact ⟨w, by simpa [PushoutI.Reduced, w] using ha, by simp [w, CoprodI.Word.prod], rfl⟩
  | @cons i j k x y n hx out e tail ih =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨w, hw, rfl, head⟩ := ih
    have ha := aux i a out
    have ane : a ≠ 1 := fun d => ha (by rw [d]; exact one_mem _)
    have chain : (⟨i, a⟩ :: w.toList).IsChain (fun p q => p.1 ≠ q.1) := by
      refine List.isChain_cons.mpr ⟨?_, w.chain_ne⟩
      intro p hp
      have e' : p.1 = j := by simpa [show w.toList.head? = some p from hp] using head
      exact e'.symm ▸ e
    let u : CoprodI.Word T := ⟨⟨i, a⟩ :: w.toList, by simpa [ane] using w.ne_one, chain⟩
    refine ⟨u, ?_, by simp [u, CoprodI.Word.prod], rfl⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact ha
    exact hw _ h

lemma free (inj : ∀ i, Function.Injective (φ i)) : Free (vert φ) (edge φ) := by
  refine ⟨edge_le φ, ?_, ?_⟩
  · intro n i j x r hx
    obtain ⟨w, hw, he, hh⟩ := toWord φ r
    rw [← he] at hx
    rw [hw.eq_empty_of_mem_range inj hx] at hh
    simp [CoprodI.Word.empty] at hh
  · let E (x : PushoutI φ) := x ∈ edge φ ∨ ∃ n i j, Run (vert φ) (edge φ) n i j x
    have act : ∀ i x, x ∈ vert φ i → ∀ y, E y → E (x * y) := by
      intro i x hx y hy
      rcases hy with h | ⟨n, k, l, t⟩
      · by_cases h' : x * y ∈ edge φ
        · exact .inl h'
        exact .inr ⟨0, i, i, .single (mul_mem hx (edge_le φ i h)) h'⟩
      by_cases h : x ∈ edge φ
      · exact .inr ⟨_, _, _, t.mulC (edge_le φ) h⟩
      by_cases e : i = k
      · subst i
        rcases t.shorten (edge_le φ) hx with h' | ⟨m, _, p, q, s⟩
        · exact .inl h'
        exact .inr ⟨m, p, q, s⟩
      exact .inr ⟨_, _, _, .cons hx h e t⟩
    intro x
    suffices ∀ y, E y → E (x * y) by simpa only [mul_one] using this 1 (.inl (one_mem _))
    induction x using PushoutI.induction_on with
    | of i a => exact act i _ ⟨a, rfl⟩
    | base b => exact act false _ (edge_le φ false ⟨b, rfl⟩)
    | mul x y ix iy => intro z hz; rw [mul_assoc]; exact ix _ (iy _ hz)

end PO

abbrev Three := Multiplicative (ZMod 3)

def embed3 (a : G) (ha : a ^ 3 = 1) : Three →* G where
  toFun t := a ^ t.toAdd.val
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ ha, pow_add]

lemma embed3_inj (a : G) (ha : a ^ 3 = 1) (ne : a ≠ 1) : Function.Injective (embed3 a ha) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  change a ^ x.toAdd.val = 1 at hx
  have h : x.toAdd.val = 0 := by
    have l := x.toAdd.val_lt
    have l' : x.toAdd.val = 0 ∨ x.toAdd.val = 1 ∨ x.toAdd.val = 2 := by omega
    rcases l' with h | h | h
    · exact h
    · rw [h, pow_one] at hx; contradiction
    · rw [h] at hx; rw [pow_succ, hx, one_mul] at ha; contradiction
  exact Multiplicative.toAdd.injective (ZMod.val_injective _ h)

@[ext] structure Frobenius where
  b : ZMod 7
  u : ZMod 3
  deriving DecidableEq, Fintype

def twist (u : ZMod 3) : ZMod 7 := 2 ^ u.val

lemma twist_add : ∀ u v, twist (u + v) = twist u * twist v := by decide
lemma twist_zero : twist 0 = 1 := by decide

instance instGroupFrobenius : Group Frobenius where
  one := ⟨0, 0⟩
  mul x y := ⟨x.b + twist x.u * y.b, x.u + y.u⟩
  inv x := ⟨-(twist (-x.u) * x.b), -x.u⟩
  one_mul x := Frobenius.ext (by change 0 + twist 0 * x.b = _; simp [twist_zero]) (zero_add _)
  mul_one x := Frobenius.ext (by change x.b + twist x.u * 0 = _; simp) (add_zero _)
  mul_assoc x y z := by
    refine Frobenius.ext ?_ (add_assoc x.u y.u z.u)
    change x.b + twist x.u * y.b + twist (x.u + y.u) * z.b =
      x.b + twist x.u * (y.b + twist y.u * z.b)
    simp [twist_add, mul_add, mul_assoc, add_assoc]
  inv_mul_cancel x := Frobenius.ext (neg_add_cancel (twist (-x.u) * x.b)) (neg_add_cancel x.u)

def right3 : Three →* Frobenius where
  toFun u := ⟨0, u.toAdd⟩
  map_one' := rfl
  map_mul' _ _ := by
    ext
    · change 0 = 0 + _ * (0 : ZMod 7)
      simp
    · rfl

lemma right3_inj : Function.Injective right3 := fun _ _ e =>
  Multiplicative.toAdd.injective (congrArg Frobenius.u e)

lemma right3_iff (b : Frobenius) : b ∈ right3.range ↔ b.b = 0 := by
  constructor
  · rintro ⟨u, rfl⟩; rfl
  · intro e; exact ⟨Multiplicative.ofAdd b.u, Frobenius.ext e.symm rfl⟩

set_option maxHeartbeats 1000000 in
-- `decide` checks all pairs of elements from the groups of orders 3 and 21.
lemma strict3 : ∀ u : Three, u ≠ 1 → ∀ b : Frobenius, b.b ≠ 0 →
    (b * right3 u * b⁻¹).b ≠ 0 := by decide

lemma odd3 : ∀ x : Frobenius, x ^ 2 = 1 → x = 1 := by decide

lemma keep_central {f : H →* G} (hf : Function.Injective f) (hr : V false = f.range)
    (F : Free V C) (M : Strict V C) : Safe f := by
  refine ⟨fun x _ e => hf (e.trans (map_one _).symm), ?_⟩
  intro x ne _ y comm
  have hx : f x ∈ V false := hr.symm ▸ (show f x ∈ f.range from ⟨x, rfl⟩)
  have hne : f x ≠ 1 := fun e => ne (hf (e.trans (map_one _).symm))
  have hy := central F M hx hne (by simp) comm
  rw [hr] at hy
  obtain ⟨z, rfl⟩ := hy
  exact ⟨z, hf (by rw [map_mul, map_mul]; exact comm.eq), rfl⟩

lemma small_conj (b x : G) (fin : {z | Commute (b * x * b⁻¹) z}.Finite) :
    {z | Commute x z}.Finite := by
  have em := (MulAut.conj b).injective
  apply (fin.preimage em.injOn).subset
  intro z hz
  exact Commute.map (show Commute x z from hz) (MulAut.conj b).toMonoidHom

lemma good {f : H →* G} (hf : Function.Injective f) (hg : Good H) (hr : V false = f.range)
    (F : Free V C) (M : Strict V C) (fin : (V true : Set G).Finite)
    (odd : ∀ x ∈ V true, x ^ 2 = 1 → x = 1) (geo : Nonempty (Geometry G)) : Good G := by
  have safe := keep_central hf hr F M
  have tor : ∀ x : G, IsOfFinOrder x → ∃ b i, b * x * b⁻¹ ∈ V i := by
    intro x hx
    rcases F.gen x with h | ⟨n, i, j, t⟩
    · exact ⟨1, false, by simpa using F.sub false h⟩
    exact t.torsion F hx
  have small0 : ∀ x ∈ V false, x ≠ 1 → IsOfFinOrder x → {z | Commute x z}.Finite := by
    rw [hr]
    rintro _ ⟨x, rfl⟩ hne ht
    have nx : x ≠ 1 := fun h => hne (by rw [h, map_one])
    obtain ⟨n, hn, e⟩ := ht.exists_pow_eq_one
    have tx : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n, hn, hf (by rw [map_pow, map_one, e])⟩
    exact ((hg.small x nx tx).image f).subset (fun z hz => safe.lift x nx tx z hz)
  refine ⟨geo, ?_, ?_⟩
  · intro x h2
    by_contra ne
    obtain ⟨b, i, hi⟩ := tor x (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, h2⟩)
    apply conj_ne b ne
    have hc : (b * x * b⁻¹) ^ 2 = 1 := by rw [conj_pow, h2]; group
    cases i with
    | true => exact odd _ hi hc
    | false =>
      rw [hr] at hi
      obtain ⟨y, hy⟩ := hi
      rw [← hy]
      have hy2 := hg.odd y (hf (by rw [map_pow, hy, hc, map_one]))
      rw [hy2, map_one]
  · intro x ne ht
    obtain ⟨b, i, hi⟩ := tor x ht
    apply small_conj b
    have n := conj_ne b ne
    have t : IsOfFinOrder (b * x * b⁻¹) := (MulAut.conj b).toMonoidHom.isOfFinOrder ht
    cases i with
    | false => exact small0 _ hi n t
    | true =>
      by_cases ho : ∀ w ∈ V true, w * (b * x * b⁻¹) * w⁻¹ ∉ C
      · exact fin.subset (fun z hz => central F M hi n (fun _ => ho) hz)
      push Not at ho
      obtain ⟨w, _, hw⟩ := ho
      exact small_conj w _ (small0 _ (F.sub false hw) (conj_ne w n)
        ((MulAut.conj w).toMonoidHom.isOfFinOrder t))

structure Weights (V : Bool → Subgroup G) (C : Subgroup G) where
  w : Bool → G → ℕ
  D : ℕ
  vanish : ∀ i x, x ∈ V i → (w i x = 0 ↔ x ∈ C)
  inv : ∀ i x, x ∈ V i → w i x⁻¹ = w i x
  subadd : ∀ i x, x ∈ V i → ∀ y ∈ V i, w i (x * y) ≤ w i x + w i y
  proper : ∀ i n, {x | x ∈ V i ∧ w i x ≤ n}.Finite
  path : ∀ i x, x ∈ V i → ∀ n ≤ w i x,
    ∃ y ∈ V i, w i y ≤ n + D ∧ w i (y⁻¹ * x) + n ≤ w i x + D
  four : ∀ i a, a ∈ V i → ∀ b ∈ V i, ∀ c ∈ V i,
    w i (a⁻¹ * c) + w i b ≤ max (w i (a⁻¹ * b) + w i c) (w i a + w i (b⁻¹ * c)) + D

variable {W : Weights V C}

inductive Route (W : Weights V C) : Bool → G → ℕ → Prop where
  | nil {i : Bool} {x : G} (h : x ∈ C) : Route W i x 0
  | cons {i : Bool} {x y : G} {n : ℕ} (h : x ∈ V i) (o : x ∉ C) (r : Route W (!i) y n) :
      Route W i (x * y) (W.w i x + n)

lemma Route.starts (F : Free V C) (r : Route W i x n) :
    (x ∈ C ∧ n = 0) ∨ ∃ m j, Run V C m i j x := by
  induction r with
  | nil h => exact .inl ⟨h, rfl⟩
  | @cons i a b m h o r ih =>
    right
    rcases ih with ⟨hb, rfl⟩ | ⟨l, j, t⟩
    · exact ⟨0, i, .single (mul_mem h (F.sub i hb)) (fun e =>
        o (by simpa using C.mul_mem e (C.inv_mem hb)))⟩
    exact ⟨_, _, .cons h o (by simp) t⟩

lemma Route.shift (F : Free V C) (r : Route W i x n) (hy : y ∈ C) : Route W i (y * x) n := by
  cases r with
  | nil h => exact .nil (mul_mem hy h)
  | @cons i a b m h o t =>
    have yv := F.sub i hy
    have hz := (W.vanish i _ yv).mpr hy
    have hv := (V i).mul_mem yv h
    have e : W.w i (y * a) = W.w i a := by
      have h₁ := W.subadd i _ yv _ h
      have h₂ := W.subadd i _ ((V i).inv_mem yv) _ hv
      rw [inv_mul_cancel_left, W.inv i y yv] at h₂
      omega
    have out : y * a ∉ C := fun p => o (by simpa using C.mul_mem (C.inv_mem hy) p)
    rw [← mul_assoc, ← e]
    exact .cons hv out t

lemma Route.cross (F : Free V C) (r : Route W (!i) x n) (s : Route W (!i) y m)
    (h : z ∈ V i) (o : z ∉ C) : ∃ j, Route W j (x⁻¹ * z * y) (n + W.w i z + m) := by
  suffices aux : ∀ {k x y z n m}, Route W k x n → Route W k y m →
      z ∈ V (!k) → z ∉ C → ∃ j, Route W j (x⁻¹ * z * y) (n + W.w (!k) z + m) by
    simpa using aux r s (z := z) (by simpa using h) o
  intro k x y z n m r
  induction r generalizing y z m with
  | @nil i x hx =>
    intro s h o
    rw [zero_add, mul_assoc]
    have t : Route W (!i) (z * y) (W.w (!i) z + m) := .cons h o (by simpa using s)
    exact ⟨_, t.shift F (inv_mem hx)⟩
  | @cons i a b n ha oa r ih =>
    intro s h o
    have t : Route W (!i) (z * y) (W.w (!i) z + m) := .cons h o (by simpa using s)
    have q := ih (z := a⁻¹) t (by simpa using (V i).inv_mem ha) (by simpa using oa)
    simp only [Bool.not_not, W.inv i a ha] at q
    rw [mul_inv_rev, mul_assoc, mul_assoc]
    rw [show W.w i a + n + W.w (!i) z + m = n + W.w i a + (W.w (!i) z + m) by omega]
    simpa only [mul_assoc] using q

lemma Route.expose (r : Route W j x n) (i : Bool) :
    ∃ a ∈ V i, ∃ b m, Route W (!i) b m ∧ x = a * b ∧ n = W.w i a + m := by
  have z := (W.vanish i 1 (one_mem _)).mpr C.one_mem
  by_cases e : j = i
  · subst j
    cases r with
    | nil h => exact ⟨1, one_mem _, _, _, .nil h, (one_mul _).symm, by omega⟩
    | cons h _ t => exact ⟨_, h, _, _, t, rfl, rfl⟩
  have e' : j = !i := by cases i <;> cases j <;> simp_all
  subst j
  exact ⟨1, one_mem _, _, _, r, (one_mul _).symm, by omega⟩

lemma Route.diff (F : Free V C) (r : Route W i x n) (s : Route W j y m) :
    ∃ k l, Route W k (x⁻¹ * y) l ∧ l ≤ n + m ∧ n ≤ l + m ∧ m ≤ l + n := by
  induction r generalizing y j m with
  | nil h => exact ⟨_, _, s.shift F (inv_mem h), by omega, by omega, by omega⟩
  | @cons i a b n ha oa r ih =>
    obtain ⟨c, hc, d, p, t, rfl, rfl⟩ := s.expose i
    have v := (V i).mul_mem ((V i).inv_mem ha) hc
    have u := W.subadd i _ ((V i).inv_mem ha) _ hc
    rw [W.inv i a ha] at u
    have u' := W.subadd i _ ha _ v
    rw [mul_inv_cancel_left] at u'
    have u'' := W.subadd i _ hc _ ((V i).inv_mem v)
    rw [W.inv i _ v, mul_inv_rev, inv_inv, mul_inv_cancel_left] at u''
    rw [show (a * b)⁻¹ * (c * d) = b⁻¹ * (a⁻¹ * c) * d by group]
    by_cases h : a⁻¹ * c ∈ C
    · rw [mul_assoc]
      have hz := (W.vanish i _ v).mpr h
      obtain ⟨k, l, w, h₁, h₂, h₃⟩ := ih (t.shift F h)
      exact ⟨k, l, w, by omega, by omega, by omega⟩
    obtain ⟨k, w⟩ := r.cross F t v h
    exact ⟨k, _, w, by omega, by omega, by omega⟩

lemma route_all (F : Free V C) (W : Weights V C) (x : G) : ∃ n i, Route W i x n := by
  rcases F.gen x with h | ⟨m, i, j, r⟩
  · exact ⟨0, false, .nil h⟩
  suffices ∃ n, Route W i x n by exact ⟨_, i, this.choose_spec⟩
  induction r with
  | @single i x h o =>
    simpa only [mul_one] using (show ∃ n, Route W i (x * 1) n from
      ⟨_, .cons h o (.nil C.one_mem)⟩)
  | @cons i j k a b n h o e t ih =>
    have d : j = !i := by cases i <;> cases j <;> simp_all
    subst j
    obtain ⟨l, r⟩ := ih
    exact ⟨_, .cons h o r⟩

noncomputable def len (F : Free V C) (W : Weights V C) (x : G) := (route_all F W x).choose

lemma Route.len_eq (F : Free V C) (r : Route W i x n) : len F W x = n := by
  obtain ⟨j, s⟩ : ∃ j, Route W j x (len F W x) := (route_all F W x).choose_spec
  obtain ⟨k, l, t, _, a, b⟩ := r.diff F s
  rw [inv_mul_cancel] at t
  rcases t.starts F with ⟨_, e⟩ | ⟨_, _, p⟩
  · omega
  exact (F.nontriv p C.one_mem).elim

lemma onV (F : Free V C) (W : Weights V C) (hx : x ∈ V i) : len F W x = W.w i x := by
  by_cases h : x ∈ C
  · rw [(W.vanish i _ hx).mpr h]; exact (Route.nil (i := i) h).len_eq F
  simpa using (Route.cons (W := W) hx h (.nil C.one_mem)).len_eq F

lemma bounds (F : Free V C) (W : Weights V C) (x y : G) :
    len F W (x⁻¹ * y) ≤ len F W x + len F W y ∧ len F W x ≤ len F W (x⁻¹ * y) + len F W y ∧
    len F W y ≤ len F W (x⁻¹ * y) + len F W x := by
  obtain ⟨m, i, r⟩ := route_all F W x
  obtain ⟨n, j, s⟩ := route_all F W y
  obtain ⟨k, l, t, h⟩ := r.diff F s
  rwa [t.len_eq F, r.len_eq F, s.len_eq F]

lemma len_inv (F : Free V C) (W : Weights V C) (x : G) : len F W x⁻¹ = len F W x := by
  have h := bounds F W x 1
  have z : len F W 1 = 0 := (Route.nil (i := false) C.one_mem).len_eq F
  rw [z, mul_one] at h
  omega

lemma len_mul (F : Free V C) (W : Weights V C) (x y : G) :
    len F W (x * y) ≤ len F W x + len F W y := by
  simpa only [inv_inv, len_inv] using (bounds F W x⁻¹ y).1

lemma len_tri (F : Free V C) (W : Weights V C) (x y z : G) :
    len F W (x⁻¹ * z) ≤ len F W (x⁻¹ * y) + len F W (y⁻¹ * z) := by
  simpa [mul_assoc] using len_mul F W (x⁻¹ * y) (y⁻¹ * z)

lemma length_join (F : Free V C) (r : Route W (!i) x n) (h : y ∈ V i) :
    len F W (y * x) = W.w i y + n := by
  by_cases o : y ∈ C
  · rw [(W.vanish i _ h).mpr o, zero_add]; exact (r.shift F o).len_eq F
  exact (Route.cons h o r).len_eq F

lemma length_split (F : Free V C) {a b : G} (ha : a ∈ V i) (hb : b ∈ V i)
    (r : Route W (!i) x n) (s : Route W (!i) y m) :
    len F W ((a * x)⁻¹ * (b * y)) ≤ n + W.w i (a⁻¹ * b) + m ∧
    (a⁻¹ * b ∉ C → len F W ((a * x)⁻¹ * (b * y)) = n + W.w i (a⁻¹ * b) + m) := by
  rw [show (a * x)⁻¹ * (b * y) = x⁻¹ * (a⁻¹ * b) * y by group]
  have hv := (V i).mul_mem ((V i).inv_mem ha) hb
  refine ⟨?_, fun o => (r.cross F s hv o).choose_spec.len_eq F⟩
  rw [mul_assoc, ← r.len_eq F]
  exact (bounds F W x (a⁻¹ * b * y)).1.trans (by rw [length_join F s hv, add_assoc])

lemma length_path (F : Free V C) (r : Route W i x n) (p : ℕ) (hp : p ≤ n) :
    ∃ y, len F W y ≤ p + W.D ∧ len F W (y⁻¹ * x) + p ≤ n + W.D := by
  induction r generalizing p with
  | nil h =>
    refine ⟨1, ?_, ?_⟩
    · rw [(Route.nil (i := false) C.one_mem).len_eq F]; omega
    · rw [inv_one, one_mul, (Route.nil (i := false) h).len_eq F]; omega
  | @cons i a b n ha oa r ih =>
    by_cases p₁ : p ≤ W.w i a
    · obtain ⟨c, hc, h₁, h₂⟩ := W.path i a ha p p₁
      refine ⟨c, by rw [onV F W hc]; exact h₁, ?_⟩
      rw [← mul_assoc, length_join F r ((V i).mul_mem ((V i).inv_mem hc) ha)]
      omega
    obtain ⟨c, h₁, h₂⟩ := ih (p - W.w i a) (by omega)
    refine ⟨a * c, (len_mul F W a c).trans ?_, ?_⟩
    · rw [onV F W ha]; omega
    · rw [show (a * c)⁻¹ * (a * b) = c⁻¹ * b by group]; omega

lemma length_proper (F : Free V C) (W : Weights V C) (fin : (V true : Set G).Finite)
    (q : ℕ) : {x | len F W x ≤ q}.Finite := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    have fs := (W.proper false q).union (W.proper true q)
    have ft := Set.finite_iUnion (fun p : Fin q => ih p p.isLt)
    apply (fin.union ((fs.prod ft).image (fun z : G × G => z.1 * z.2))).subset
    intro x hx
    change len F W x ≤ q at hx
    obtain ⟨n, i, r⟩ := route_all F W x
    rw [r.len_eq F] at hx
    cases r with
    | nil h => exact .inl (F.sub _ h)
    | @cons i a b m ha oa r =>
      have nz : W.w i a ≠ 0 := fun e => oa ((W.vanish i _ ha).mp e)
      refine .inr ⟨(a,b), ⟨?_, Set.mem_iUnion.mpr ⟨⟨m, by omega⟩, (r.len_eq F).le⟩⟩, rfl⟩
      cases i
      · exact .inl ⟨ha, Nat.le_trans (Nat.le_add_right _ _) hx⟩
      · exact .inr ⟨ha, Nat.le_trans (Nat.le_add_right _ _) hx⟩

lemma length_four (F : Free V C) (W : Weights V C) (x y z : G) :
    len F W (x⁻¹ * z) + len F W y ≤
      max (len F W (x⁻¹ * y) + len F W z) (len F W x + len F W (y⁻¹ * z)) + W.D := by
  obtain ⟨n, i, r⟩ := route_all F W y
  induction r generalizing x z with
  | @nil i y h =>
    rw [(Route.nil (i := true) h).len_eq F, add_zero]
    have a := (bounds F W x y).2.1
    rw [(Route.nil (i := true) h).len_eq F] at a
    have b := (bounds F W x z).1
    omega
  | @cons i b y n hb ob r ih =>
    obtain ⟨_, _, rx⟩ := route_all F W x
    obtain ⟨_, _, rz⟩ := route_all F W z
    obtain ⟨a, ha, x, l, s, rfl, _⟩ := rx.expose i
    obtain ⟨c, hc, z, m, t, rfl, _⟩ := rz.expose i
    rw [length_join F r hb, length_join F s ha, length_join F t hc]
    have h₁ := (length_split F ha hc s t).1
    have h₂ := (length_split F ha hb s r).2
    have h₃ := (length_split F hb hc r t).2
    have h₄ := W.four i a ha b hb c hc
    have vab := (V i).mul_mem ((V i).inv_mem ha) hb
    have vbc := (V i).mul_mem ((V i).inv_mem hb) hc
    have w := (V i).mul_mem ((V i).inv_mem ha) hc
    by_cases p : a⁻¹ * b ∈ C
    · have e := (W.vanish i _ vab).mpr p
      have e' : W.w i b = W.w i a := by
        have h := W.subadd i a ha _ vab
        rw [mul_inv_cancel_left] at h
        have h' := W.subadd i b hb _ ((V i).inv_mem vab)
        rw [W.inv i _ vab, mul_inv_rev, inv_inv, mul_inv_cancel_left] at h'
        omega
      by_cases q : b⁻¹ * c ∈ C
      · have d : b⁻¹ * a ∈ C := by simpa using C.inv_mem p
        have e'' : W.w i c = W.w i b := by
          have h := W.subadd i b hb _ vbc
          rw [mul_inv_cancel_left] at h
          have h' := W.subadd i c hc _ ((V i).inv_mem vbc)
          rw [W.inv i _ vbc, mul_inv_rev, inv_inv, mul_inv_cancel_left] at h'
          have := (W.vanish i _ vbc).mpr q
          omega
        have h := ih (b⁻¹ * a * x) (b⁻¹ * c * z)
        rw [(s.shift F d).len_eq F, (t.shift F q).len_eq F, r.len_eq F,
          show (b⁻¹ * a * x)⁻¹ * (b⁻¹ * c * z) = (a * x)⁻¹ * (c * z) by group,
          show (b⁻¹ * a * x)⁻¹ * y = (a * x)⁻¹ * (b * y) by group,
          show y⁻¹ * (b⁻¹ * c * z) = (b * y)⁻¹ * (c * z) by group] at h
        omega
      have h := W.subadd i _ vab _ vbc
      rw [show a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c by group] at h
      rw [h₃ q]
      omega
    rw [h₂ p]
    by_cases q : b⁻¹ * c ∈ C
    · have e := (W.vanish i _ vbc).mpr q
      have h := W.subadd i _ vab _ vbc
      rw [show a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c by group] at h
      have h' := W.subadd i c hc _ ((V i).inv_mem vbc)
      rw [W.inv i _ vbc, mul_inv_rev, inv_inv, mul_inv_cancel_left] at h'
      omega
    rw [h₃ q]
    omega

lemma geometry_of_weights (F : Free V C) (W : Weights V C) (fin : (V true : Set G).Finite) :
    Nonempty (Geometry G) := by
  classical
  let d (x y : G) := len F W (x⁻¹ * y)
  have zero : ∀ x, d x x = 0 := by
    intro x
    unfold d
    rw [inv_mul_cancel, (Route.nil (i := true) C.one_mem).len_eq F]
  have sy : ∀ x y, d x y = d y x := by
    intro x y
    unfold d
    rw [← len_inv F W (x⁻¹ * y), mul_inv_rev, inv_inv]
  have four : ∀ a b c e, d a c + d b e ≤ max (d a b + d c e) (d a e + d b c) + W.D := by
    intro a b c e
    have q := length_four F W (e⁻¹ * a) (e⁻¹ * b) (e⁻¹ * c)
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at q
    rw [sy b e, sy c e, sy a e]
    exact q
  refine ⟨⟨fun x y => d x y + if x = y then 0 else 1, ?_, ?_, ?_, ?_, ?_, W.D + 2, ?_, ?_⟩⟩
  · intro x y; by_cases e : x = y <;> simp [e, zero]
  · intro x y; rw [sy]; simp [eq_comm]
  · intro a b c
    have h : d a c ≤ d a b + d b c := len_tri F W a b c
    split_ifs <;> first | omega | grind
  · intro a b c; simp [d, mul_assoc]
  · intro n
    apply (length_proper F W fin n).subset
    intro x hx
    change d 1 x + _ ≤ n at hx
    simpa [d] using (Nat.le_trans (Nat.le_add_right _ _) hx)
  · intro a b p hp
    have le : p ≤ d a b + 1 := by split_ifs at hp <;> omega
    obtain ⟨n, i, r⟩ := route_all F W (a⁻¹ * b)
    have eq : d a b = n := r.len_eq F
    obtain ⟨y, u, v⟩ := length_path F r (min p n) (min_le_right _ _)
    have e : d a (a * y) = len F W y := by simp [d]
    have e' : d (a * y) b = len F W (y⁻¹ * (a⁻¹ * b)) := by simp [d, mul_assoc]
    exact ⟨a * y, by rw [e]; split_ifs <;> omega, by rw [e']; split_ifs <;> omega⟩
  · intro a b c e
    have h := four a b c e
    have u : ∀ a b : G, (if a = b then 0 else 1 : ℕ) ≤ 1 := by intro a b; split <;> omega
    have := u a c
    have := u b e
    omega

lemma thicken (D : Geometry H) (B : Subgroup H) (fin : (B : Set H).Finite) :
    ∃ (w : H → ℕ) (R : ℕ), (∀ x, w x = 0 ↔ x ∈ B) ∧ (∀ x, w x⁻¹ = w x) ∧
      (∀ x y, w (x * y) ≤ w x + w y) ∧
      ∀ x y, w (x⁻¹ * y) ≤ D.d x y + R ∧ D.d x y ≤ w (x⁻¹ * y) + R := by
  classical
  let _ := fin.fintype
  have maxi : ∀ x : H, ∃ m : ℕ, (∃ a ∈ B, ∃ b ∈ B, D.d a (x * b) = m) ∧
      ∀ a ∈ B, ∀ b ∈ B, D.d a (x * b) ≤ m := by
    intro x
    let g (z : B × B) := D.d z.1 (x * z.2)
    obtain ⟨⟨a,b⟩, _, h⟩ := Finset.univ.exists_max_image g Finset.univ_nonempty
    exact ⟨_, ⟨a, a.property, b, b.property, rfl⟩, fun u hu v hv =>
      h (⟨u,hu⟩,⟨v,hv⟩) (Finset.mem_univ _)⟩
  choose m hit bound using maxi
  let w (x : H) := if x ∈ B then 0 else m x + 1
  have vanish : ∀ x, w x = 0 ↔ x ∈ B := by intro x; simp [w]
  have mi : ∀ x, m x⁻¹ ≤ m x := by
    intro x
    obtain ⟨a, ha, b, hb, e⟩ := hit x⁻¹
    rw [← e, ← D.left x, mul_inv_cancel_left, D.symm]
    exact bound x b hb a ha
  have wn : ∀ x, w x ≤ m x + 1 := by intro x; unfold w; split <;> omega
  have ub : ∀ x, x ∉ B → ∀ a ∈ B, ∀ b ∈ B, D.d a (x * b) + 1 ≤ w x := by
    intro x h a ha b hb
    simp only [w, ite_eq_right h, Nat.add_le_add_iff_right]
    exact bound x a ha b hb
  refine ⟨w, 2 * m 1 + 1, vanish, ?_, ?_, ?_⟩
  · intro x
    have q := mi x⁻¹
    rw [inv_inv] at q
    simp only [w, inv_mem_iff, le_antisymm (mi x) q]
  · intro x y
    by_cases h : x * y ∈ B
    · rw [(vanish _).mpr h]; omega
    obtain ⟨a, ha, b, hb, e⟩ := hit (x * y)
    apply (wn _).trans
    rw [← e, mul_assoc]
    by_cases hx : x ∈ B
    · have hy : y ∉ B := fun he => h (B.mul_mem hx he)
      rw [← D.left x⁻¹, inv_mul_cancel_left]
      exact (ub y hy _ (mul_mem (inv_mem hx) ha) b hb).trans (Nat.le_add_left _ _)
    by_cases hy : y ∈ B
    · exact (ub x hx _ ha _ (mul_mem hy hb)).trans (Nat.le_add_right _ _)
    have h₁ := ub x hx a ha 1 B.one_mem
    rw [mul_one] at h₁
    have h₂ := ub y hy 1 B.one_mem b hb
    rw [← D.left x, mul_one] at h₂
    have := D.tri a x (x * (y * b))
    omega
  · intro x y
    have radius : ∀ a ∈ B, D.d 1 a ≤ m 1 := fun a ha =>
      by simpa using bound 1 1 B.one_mem a ha
    have e : D.d x y = D.d 1 (x⁻¹ * y) := by rw [← D.left x 1, mul_one, mul_inv_cancel_left]
    rw [e]
    generalize x⁻¹ * y = z
    obtain ⟨a, ha, b, hb, eq⟩ := hit z
    have h₁ := D.tri a 1 (z * b)
    have h₂ := D.tri 1 z (z * b)
    have la := radius a ha
    have lb := radius b hb
    rw [D.symm a 1] at h₁
    rw [← D.left z, mul_one] at lb
    have lw := wn z
    have up := bound z 1 B.one_mem 1 B.one_mem
    rw [mul_one] at up
    by_cases h : z ∈ B
    · have := radius z h; omega
    · have l := ub z h 1 B.one_mem 1 B.one_mem
      rw [mul_one] at l
      omega

-- Combination along a finite subgroup, in the case of a single finite new vertex.
lemma combine {f : H →* G} (hf : Function.Injective f) (d : Nonempty (Geometry H))
    (hr : V false = f.range) (F : Free V C) (fin : (V true : Set G).Finite) :
    Nonempty (Geometry G) := by
  classical
  obtain ⟨D⟩ := d
  have cf : (C : Set G).Finite := fin.subset (F.sub true)
  obtain ⟨w, R, vn, sy, tr, near⟩ := thicken D (C.comap f) (cf.preimage hf.injOn)
  let u (i : Bool) (x : G) := if i then (if x ∈ C then 0 else 1) else w (Function.invFun f x)
  have u0 (x : H) : u false (f x) = w x := by simp [u, Function.leftInverse_invFun hf x]
  have u1 (x : G) : u true x ≤ 1 := by simp [u]; split <;> omega
  have near0 (x : H) : w x ≤ D.d 1 x + R ∧ D.d 1 x ≤ w x + R := by simpa using near 1 x
  let K := 4 * R + D.δ + 2
  apply geometry_of_weights F _ fin
  refine ⟨u, K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_|_) x hx
    · rw [hr] at hx
      obtain ⟨x, rfl⟩ := hx
      rw [u0, vn]; rfl
    · simp [u]
  · rintro (_|_) x hx
    · rw [hr] at hx
      obtain ⟨x, rfl⟩ := hx
      rw [← map_inv, u0, u0, sy]
    · simp [u]
  · rintro (_|_) x hx y hy
    · rw [hr] at hx hy
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      rw [← map_mul, u0, u0, u0]; exact tr x y
    · have h : x ∈ C → y ∈ C → x * y ∈ C := fun a b => C.mul_mem a b
      simp only [u, ↓reduceIte]; split_ifs <;> first | omega | grind
  · rintro (_|_) n
    · apply ((D.proper (n + R)).image f).subset
      rintro x ⟨hx, le⟩
      rw [hr] at hx
      obtain ⟨x, rfl⟩ := hx
      rw [u0] at le
      exact ⟨x, (near0 x).2.trans (Nat.add_le_add_right le _), rfl⟩
    exact fin.subset fun _ hx => hx.1
  · rintro (_|_) x hx n le
    · rw [hr] at hx
      obtain ⟨x, rfl⟩ := hx
      rw [u0] at le ⊢
      obtain ⟨y, hy, he⟩ := D.path 1 x (min n (D.d 1 x)) (min_le_right _ _)
      refine ⟨f y, hr.symm ▸ (show f y ∈ f.range from ⟨y, rfl⟩), ?_⟩
      rw [← map_inv, ← map_mul, u0, u0]
      have := near0 x
      have := near0 y
      have := near y x
      unfold K
      constructor <;> omega
    · refine ⟨1, one_mem _, ?_⟩
      rw [inv_one, one_mul]
      have := u1 x
      have := u1 1
      unfold K
      constructor <;> omega
  · rintro (_|_) a ha b hb c hc
    · rw [hr] at ha hb hc
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      obtain ⟨c, rfl⟩ := hc
      simp only [← map_inv, ← map_mul, u0]
      have := near a c
      have := near a b
      have := near b c
      have := near0 b
      have := near0 c
      have := near0 a
      have h := D.four a b c 1
      rw [D.symm b 1, D.symm c 1, D.symm a 1] at h
      unfold K
      omega
    · have := u1 (a⁻¹ * c)
      have := u1 b
      unfold K
      omega

abbrev sides (G : Type) : Bool → Type
  | false => G
  | true => Frobenius

instance sideGroup (G : Type) [Group G] : ∀ i, Group (sides G i)
  | false => (inferInstance : Group G)
  | true => (inferInstance : Group Frobenius)

def glue (a : G) (ha : a ^ 3 = 1) : ∀ i, Three →* sides G i
  | false => embed3 a ha
  | true => right3

end Amalgam

open Amalgam Monoid in
lemma attach (h : Good G) (a : G) (ha : a ≠ 1) (ha3 : a ^ 3 = 1) :
    ∃ (H : Type) (_ : Group H) (f : G →* H), Good H ∧ Safe f ∧ Function.Injective f ∧
      ∃ B : Subgroup H, Finite B ∧ f a ∈ B ∧ ¬(B : Set H) ⊆ Set.range f := by
  let φ := glue a ha3
  let H := PushoutI φ
  let f : G →* H := PushoutI.of (φ := φ) false
  let g : Frobenius →* H := PushoutI.of (φ := φ) true
  let V := vert φ
  let C := edge φ
  have inj : ∀ i, Function.Injective (φ i) := by
    rintro (_|_)
    · exact embed3_inj _ ha3 ha
    · exact right3_inj
  have hf : Function.Injective f := PushoutI.of_injective inj false
  have hg : Function.Injective g := PushoutI.of_injective inj true
  have F : Free V C := free φ inj
  have inC : ∀ x, g x ∈ C ↔ x.b = 0 := by
    intro x
    rw [← right3_iff]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, hg ((PushoutI.of_apply_eq_base φ true u).trans hu)⟩
    rintro ⟨u, rfl⟩
    exact ⟨u, (PushoutI.of_apply_eq_base φ true u).symm⟩
  have M : Strict V C := by
    rintro _ ⟨u, rfl⟩ hn _ ⟨b, rfl⟩ hb
    have un : u ≠ 1 := fun e => hn (by rw [e, map_one])
    rw [← PushoutI.of_apply_eq_base φ true]
    change g b * g (right3 u) * (g b)⁻¹ ∉ C
    rw [← map_inv, ← map_mul, ← map_mul, inC]
    exact strict3 u un b (fun h => hb ((inC _).mpr h))
  have fin : (V true : Set H).Finite := Set.finite_range g
  have odd : ∀ x ∈ V true, x ^ 2 = 1 → x = 1 := by
    rintro _ ⟨x, rfl⟩ e
    have hx := odd3 x (hg (by rw [map_pow, map_one]; exact e))
    change g x = 1
    rw [hx, map_one]
  have hr : V false = f.range := rfl
  refine ⟨H, _, f, good hf h hr F M fin odd (combine hf h.geom hr F fin),
    keep_central hf hr F M, hf, V true, fin.to_subtype, ?_, ?_⟩
  · let u : Three := Multiplicative.ofAdd 1
    have eq : φ false u = a := by change a ^ 1 = a; rw [pow_one]
    rw [← eq]
    exact F.sub true ⟨u, (PushoutI.of_apply_eq_base φ false u).symm⟩
  · let b : Frobenius := ⟨1, 0⟩
    have r : Run V C 0 true true (g b) := .single ⟨b, rfl⟩ (by rw [inC]; decide)
    intro bad
    exact r.exclude F (show true ≠ false by decide) (bad (show g b ∈ V true from ⟨b, rfl⟩))

lemma Safe.refl (G : Type) [Group G] : Safe (MonoidHom.id G) :=
  ⟨fun _ _ h => h, fun _ _ _ y h => ⟨y, h, rfl⟩⟩

lemma Safe.comp {f : G →* H} {g : H →* K} (hg : Safe g) (hf : Safe f) : Safe (g.comp f) := by
  refine ⟨fun x hx e => hf.keep x hx (hg.keep _ (f.isOfFinOrder hx) e), ?_⟩
  intro x ne hx y comm
  obtain ⟨z, hz, rfl⟩ := hg.lift _ (ne ∘ hf.keep x hx) (f.isOfFinOrder hx) y comm
  obtain ⟨w, hw, rfl⟩ := hf.lift _ ne hx z hz
  exact ⟨w, hw, rfl⟩

lemma fill_set_aux (h : Good G) (s : Set G) (hs : s.Finite) (u : Set G) (hu : u.Finite) :
    ∃ (H : Type) (_ : Group H) (f : G →* H), Good H ∧ Safe f ∧ Set.InjOn f s ∧
      ∀ x ∈ u, IsOfFinOrder (f x) := by
  induction u, hu using Set.Finite.induction_on with
  | empty => exact ⟨G, _, .id G, h, Safe.refl G, fun _ _ _ _ e => e, by simp⟩
  | @insert x u _ _ ih =>
    obtain ⟨H, gH, f, hg, hf, hi, ht⟩ := ih
    by_cases hx : IsOfFinOrder (f x)
    · exact ⟨H, gH, f, hg, hf, hi, Set.forall_mem_insert.mpr ⟨hx, ht⟩⟩
    obtain ⟨K, gK, g, hk, hsafe, hj, hx'⟩ := fill hg _ (hs.image f) _ hx
    exact ⟨K, gK, g.comp f, hk, hsafe.comp hf, hj.comp hi (Set.mapsTo_image f s),
      Set.forall_mem_insert.mpr ⟨hx', fun y hy => g.isOfFinOrder (ht y hy)⟩⟩

lemma fill_set (h : Good G) (s : Set G) (hs : s.Finite) :
    ∃ (H : Type) (_ : Group H) (f : G →* H), Good H ∧ Safe f ∧ Set.InjOn f s ∧
      ∀ x ∈ s, IsOfFinOrder (f x) := fill_set_aux h s hs s hs

structure Stage where
  G : Type
  grp : Group G
  good : Good G
  a : G
  ne : a ≠ 1
  cube : a ^ 3 = 1
  s : Set G
  fin : s.Finite
  mem : a ∈ s
  tors : ∀ x ∈ s, IsOfFinOrder x

attribute [instance] Stage.grp

structure Step (A B : Stage) where
  f : A.G →* B.G
  safe : Safe f
  fixed : f A.a = B.a
  inj : Set.InjOn f A.s
  keep : ∀ x ∈ A.s, f x ∈ B.s
  inv : ∀ x ∈ A.s, f x⁻¹ ∈ B.s
  mul : ∀ x ∈ A.s, ∀ y ∈ A.s, f (x * y) ∈ B.s
  fresh : ∃ C : Subgroup B.G, (C : Set B.G) ⊆ B.s ∧ B.a ∈ C ∧ ¬(C : Set B.G) ⊆ f '' A.s

noncomputable def finiteGeometry (G : Type) [Group G] [Finite G] : Geometry G := by
  classical
  refine ⟨fun x y => if x = y then 0 else 1, by simp, ?_, ?_, ?_,
    fun _ => Set.toFinite _, 2, ?_, ?_⟩
  · intro x y; simp [eq_comm]
  · intro x y z; split_ifs <;> simp_all
  · intro x y z; simp
  · intro x y i hi
    refine ⟨x, by simp, by split_ifs at hi ⊢ <;> omega⟩
  · intro a b c d
    split_ifs <;> omega

lemma start : Nonempty Stage := by
  let T := Multiplicative (ZMod 3)
  let a : T := Multiplicative.ofAdd 1
  have hg : Good T := ⟨⟨finiteGeometry T⟩, by decide, fun _ _ _ => Set.toFinite _⟩
  exact ⟨⟨T, inferInstance, hg, a, by decide, by decide, Set.univ, Set.finite_univ,
    Set.mem_univ _, fun _ _ => isOfFinOrder_of_finite _⟩⟩

lemma grow (A : Stage) : ∃ B, Nonempty (Step A B) := by
  obtain ⟨H, gH, i, hg, safe, inj, C, cfin, ca, fresh⟩ := attach A.good A.a A.ne A.cube
  let r := i '' A.s
  let s : Set H := ((C : Set H) ∪ r) ∪ ((fun x : H => x⁻¹) '' r ∪
    (fun z : H × H => z.1 * z.2) '' (r ×ˢ r))
  have fr := A.fin.image i
  have fs : s.Finite := ((Set.toFinite (C : Set H)).union fr).union
    ((fr.image _).union ((fr.prod fr).image _))
  have hc : (C : Set H) ⊆ s := fun _ h => .inl (.inl h)
  have hr : ∀ x ∈ A.s, i x ∈ s := fun x h => .inl (.inr ⟨x, h, rfl⟩)
  obtain ⟨K, gK, f, hk, sf, fi, ht⟩ := fill_set hg s fs
  let B : Stage := ⟨K, gK, hk, f (i A.a), A.ne ∘ (sf.comp safe).keep _ (A.tors _ A.mem),
    by rw [← map_pow, ← map_pow, A.cube, map_one, map_one], f '' s, fs.image _,
    ⟨_, hc ca, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact ht x hx⟩
  refine ⟨B, ⟨⟨f.comp i, sf.comp safe, rfl, fun x hx y hy e =>
    inj (fi (hr x hx) (hr y hy) e), fun x hx => ⟨_, hr x hx, rfl⟩, ?_, ?_, ?_⟩⟩⟩
  · intro x hx
    exact ⟨(i x)⁻¹, .inr (.inl ⟨i x, ⟨x, hx, rfl⟩, rfl⟩), by simp⟩
  · intro x hx y hy
    exact ⟨i x * i y, .inr (.inr ⟨(i x, i y), ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩), by simp⟩
  · refine ⟨C.map f, ?_, ⟨_, ca, rfl⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hc hx, rfl⟩
    · intro bad
      apply fresh
      intro x hx
      obtain ⟨y, hy, e⟩ := bad (show f x ∈ C.map f from ⟨x, hx, rfl⟩)
      exact ⟨y, fi (hr y hy) (hc hx) e⟩

section Tower

variable (A : ℕ → Stage) (t : ∀ n, Step (A n) (A (n + 1)))

def tailKer : Subgroup (∀ n, (A n).G) where
  carrier := {x | ∃ N, ∀ n ≥ N, x n = 1}
  one_mem' := ⟨0, fun _ _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨k, hk⟩
    exact ⟨max m k, fun n hn => by simp [hm n (by omega), hk n (by omega)]⟩
  inv_mem' := by
    rintro x ⟨m, hm⟩
    exact ⟨m, fun n hn => by simp [hm n hn]⟩

instance instNormalTailKer : (tailKer A).Normal where
  conj_mem := by
    rintro x ⟨m, hm⟩ y
    exact ⟨m, fun n hn => by simp [hm n hn]⟩

abbrev L := (∀ n, (A n).G) ⧸ tailKer A

lemma eq_tail (x y : ∀ n, (A n).G) : QuotientGroup.mk (s := tailKer A) x = QuotientGroup.mk y ↔
    ∃ N, ∀ n ≥ N, x n = y n := by
  rw [QuotientGroup.eq]
  change (∃ N, ∀ n ≥ N, (x n)⁻¹ * y n = 1) ↔ _
  simp only [inv_mul_eq_one]

def push (i j : ℕ) (h : i ≤ j) : (A i).G →* (A j).G :=
  Nat.leRec (motive := fun j _ => (A i).G →* (A j).G) (MonoidHom.id _) (fun n _ g =>
    (t n).f.comp g) h

lemma push_succ {i j : ℕ} (h : i ≤ j) :
    push A t i (j + 1) (by omega) = (t j).f.comp (push A t i j h) := by
  unfold push
  rw [Nat.leRec_succ]

lemma push_props {i j : ℕ} (h : i ≤ j) :
    Safe (push A t i j h) ∧ Set.InjOn (push A t i j h) (A i).s ∧
    Set.MapsTo (push A t i j h) (A i).s (A j).s ∧ push A t i j h (A i).a = (A j).a := by
  induction j, h using Nat.le_induction with
  | base =>
    have e : push A t i i le_rfl = MonoidHom.id _ := by simp [push]
    rw [e]
    exact ⟨Safe.refl _, fun _ _ _ _ eq => eq, fun _ hm => hm, rfl⟩
  | succ j le ih =>
    rw [push_succ A t le]
    obtain ⟨s, inj, m, fix⟩ := ih
    exact ⟨(t j).safe.comp s, (t j).inj.comp inj m, fun _ hx => (t j).keep _ (m hx),
      by rw [MonoidHom.comp_apply, fix, (t j).fixed]⟩

def seqHom (i : ℕ) : (A i).G →* (∀ n, (A n).G) :=
  MonoidHom.pi fun j => if h : i ≤ j then push A t i j h else 1

def emb (i : ℕ) : (A i).G →* L A := (QuotientGroup.mk' (tailKer A)).comp (seqHom A t i)

lemma seqHom_eq {i j : ℕ} (h : i ≤ j) (x : (A i).G) :
    seqHom A t i x j = push A t i j h x := by simp [seqHom, h]

lemma emb_eq {i : ℕ} {x y : (A i).G} : emb A t i x = emb A t i y ↔
    ∃ j, ∃ h : i ≤ j, push A t i j h x = push A t i j h y := by
  rw [show emb A t i x = emb A t i y ↔ _ from eq_tail A (seqHom A t i x) (seqHom A t i y)]
  constructor
  · rintro ⟨N, h⟩
    let j := max N i
    have le : i ≤ j := le_max_right _ _
    exact ⟨j, le, by rw [← seqHom_eq A t le, ← seqHom_eq A t le, h j (le_max_left _ _)]⟩
  · rintro ⟨j, h, e⟩
    refine ⟨j, fun n hn => ?_⟩
    have le := h.trans hn
    rw [seqHom_eq A t le, seqHom_eq A t le]
    induction n, hn using Nat.le_induction with
    | base => exact e
    | succ k hk ih =>
      rw [push_succ A t (h.trans hk), MonoidHom.comp_apply, MonoidHom.comp_apply, ih (h.trans hk)]

lemma emb_step (i : ℕ) (x : (A i).G) :
    emb A t (i + 1) ((t i).f x) = emb A t i x := by
  apply (eq_tail A _ _).mpr
  refine ⟨i + 1, fun n le => ?_⟩
  rw [seqHom_eq A t le, seqHom_eq A t (show i ≤ n by omega)]
  induction n, le using Nat.le_induction with
  | base => rw [push_succ A t (le_refl i)]; simp [push]
  | succ k le ih =>
    rw [push_succ A t le, push_succ A t (show i ≤ k by omega), MonoidHom.comp_apply,
      MonoidHom.comp_apply, ih]

lemma emb_push {i j : ℕ} (h : i ≤ j) (x : (A i).G) :
    emb A t j (push A t i j h x) = emb A t i x := by
  induction j, h using Nat.le_induction with
  | base => simp [push]
  | succ j h ih => rw [push_succ A t h, MonoidHom.comp_apply, emb_step, ih]

lemma emb_inj (i : ℕ) : Set.InjOn (emb A t i) (A i).s := by
  intro x hx y hy e
  obtain ⟨j, h, eq⟩ := (emb_eq A t).mp e
  exact (push_props A t h).2.1 hx hy eq

lemma emb_ne (i : ℕ) : emb A t i (A i).a ≠ 1 := by
  intro e
  rw [← map_one (emb A t i)] at e
  obtain ⟨j, h, eq⟩ := (emb_eq A t).mp e
  rw [(push_props A t h).2.2.2, map_one] at eq
  exact (A j).ne eq

def layers (i : ℕ) : Set (L A) := emb A t i '' (A i).s

lemma nested : Monotone (layers A t) := by
  intro i j h
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (push_props A t h).2.2.1 hx, emb_push A t h x⟩

def towerGroup : Subgroup (L A) where
  carrier := {x | ∃ i, x ∈ layers A t i}
  one_mem' := by
    let a := (A 0).a
    have hc := (t 0).inv a (A 0).mem
    refine ⟨2, _, (t 1).mul _ hc _ ((t 0).keep _ (A 0).mem), ?_⟩
    simp [a]
  inv_mem' := by
    rintro _ ⟨i, x, hx, rfl⟩
    exact ⟨i + 1, _, (t i).inv x hx, by rw [emb_step, map_inv]⟩
  mul_mem' := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    let k := max i j
    obtain ⟨u, hu, rfl⟩ := nested A t (show i ≤ k by omega) hi
    obtain ⟨v, hv, rfl⟩ := nested A t (show j ≤ k by omega) hj
    exact ⟨k + 1, _, (t k).mul u hu v hv, by rw [emb_step, map_mul]⟩

lemma tower_torsion : IsMulTorsion (towerGroup A t) := by
  rintro ⟨_, i, x, hx, rfl⟩
  obtain ⟨n, hn, e⟩ := ((emb A t i).isOfFinOrder ((A i).tors x hx)).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext e⟩

lemma lift_commuting {x : L A} (hx : x ∈ towerGroup A t) (i : ℕ) (u : (A i).G)
    (hu : IsOfFinOrder u) (ne : u ≠ 1) (comm : Commute (emb A t i u) x) :
    ∃ z, Commute u z ∧ emb A t i z = x := by
  obtain ⟨j, hj⟩ := hx
  let k := max i j
  obtain ⟨v, _, rfl⟩ := nested A t (show j ≤ k by omega) hj
  let h : i ≤ k := le_max_left _ _
  let w := push A t i k h u
  have e : emb A t k (w * v) = emb A t k (v * w) := by
    rw [map_mul, map_mul, show emb A t k w = _ from emb_push A t h u, comm.eq]
  obtain ⟨l, hl, el⟩ := (emb_eq A t).mp e
  rw [map_mul, map_mul] at el
  have s := ((push_props A t hl).1).comp (push_props A t h).1
  obtain ⟨z, hz, he⟩ := s.lift u ne hu (push A t k l hl v) el
  refine ⟨z, hz, ?_⟩
  rw [← emb_push A t h z, ← emb_push A t hl (push A t i k h z), ← emb_push A t hl v]
  exact congrArg (emb A t l) he

lemma tower_centralizer (x : towerGroup A t) (ne : x ≠ 1) :
    (Subgroup.centralizer {x} : Set (towerGroup A t)).Finite := by
  obtain ⟨i, u, hu, e⟩ := x.property
  have un : u ≠ 1 := by
    rintro rfl
    apply ne
    exact Subtype.ext (e.symm.trans (map_one _))
  have tu := (A i).tors u hu
  have small := ((A i).good.small u un tu).image (emb A t i)
  apply (small.preimage (f := fun z : towerGroup A t => z.val) Subtype.val_injective.injOn).subset
  intro z hz
  have h := (Subgroup.mem_centralizer_singleton_iff.mp hz)
  apply lift_commuting A t z.property i u tu un
  rw [e]
  exact congrArg (fun b : towerGroup A t => b.val) h.symm

def common : towerGroup A t := ⟨emb A t 0 (A 0).a, 0, _, (A 0).mem, rfl⟩

lemma new_group (i : ℕ) : ∃ D : Subgroup (towerGroup A t), Finite D ∧ common A t ∈ D ∧
    (∀ z ∈ D, (z : L A) ∈ layers A t (i + 1)) ∧ ∃ z ∈ D, (z : L A) ∉ layers A t i := by
  obtain ⟨C, hc, ha, fresh⟩ := (t i).fresh
  let f : C →* towerGroup A t := ((emb A t (i + 1)).comp C.subtype).codRestrict (towerGroup A t)
    (fun x => ⟨i + 1, x.val, hc x.property, rfl⟩)
  have cf : (C : Set (A (i + 1)).G).Finite := (A (i + 1)).fin.subset hc
  have : Finite C := cf.to_subtype
  refine ⟨f.range, ?_, ⟨⟨_, ha⟩, ?_⟩, ?_, ?_⟩
  · exact (Set.finite_range f).to_subtype
  · apply Subtype.ext
    change emb A t (i + 1) (A (i + 1)).a = emb A t 0 (A 0).a
    rw [← (push_props A t (Nat.zero_le (i + 1))).2.2.2, emb_push]
  · rintro _ ⟨x, rfl⟩
    exact ⟨x.val, hc x.property, rfl⟩
  · obtain ⟨x, hx, hbad⟩ := Set.not_subset.mp fresh
    let w : C := ⟨x, hx⟩
    refine ⟨f w, ⟨w, rfl⟩, ?_⟩
    rintro ⟨y, hy, e⟩
    apply hbad
    refine ⟨y, hy, emb_inj A t _ ((t i).keep y hy) (hc hx) ?_⟩
    rw [emb_step]
    exact e

include t in
lemma limit : ¬periodicGroupHasInfiniteCentralizer := by
  intro bad
  choose D fin mem inside outside using new_group A t
  have different : ∀ i j, i < j → D i ≠ D j := by
    intro i j lt eq
    obtain ⟨z, hz, hn⟩ := outside j
    rw [← eq] at hz
    exact hn (nested A t lt (inside i z hz))
  have inj : Function.Injective D := by
    intro i j e
    exact le_antisymm (le_of_not_gt (fun h => different _ _ h e.symm))
      (le_of_not_gt (fun h => different _ _ h e))
  apply (show ¬∃ g : towerGroup A t, g ≠ 1 ∧
      (Subgroup.centralizer {g} : Set (towerGroup A t)).Infinite
    from by rintro ⟨x, ne, hi⟩; exact hi (tower_centralizer A t x ne))
  apply bad _ (tower_torsion A t)
  refine ⟨Set.range D, Set.infinite_range_of_injective inj, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact fin i
  · intro eq
    have hm : common A t ∈ ⨅ H ∈ Set.range D, H := by
      simp only [Subgroup.mem_iInf]
      rintro _ ⟨i, rfl⟩
      exact mem i
    rw [eq, Subgroup.mem_bot] at hm
    exact emb_ne A t 0 (congrArg (fun x : towerGroup A t => x.val) hm)

end Tower

end

/--
Resolved false: the Kourovka Archive answers 2.75 "Not always", citing Lossov (1988). Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.75 (S. P. Strunkov);
resolution: K. I. Lossov, Dep. no. 5528-V88, VINITI, Moscow, 1988 (Russian), Kourovka Archive,
Problem 2.75: Not always (Lossov), https://arxiv.org/abs/1401.0300v49.
-/
public theorem periodicGroupHasInfiniteCentralizer_refuted :
    ¬ periodicGroupHasInfiniteCentralizer := by
  classical
  choose next link using grow
  let A (n : ℕ) : Stage := Nat.rec (motive := fun _ => Stage) start.some (fun _ B => next B) n
  exact limit A (fun n => (link (A n)).some)

end MathlibExt.GroupTheory.PeriodicGroupInfiniteCentralizerKourovka2Problem75Wanted
