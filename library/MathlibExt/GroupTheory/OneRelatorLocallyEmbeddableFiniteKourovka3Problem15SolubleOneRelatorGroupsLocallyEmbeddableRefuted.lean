/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Solvable
public import MathlibExt.GroupTheory.OneRelatorLocallyEmbeddableFiniteKourovka3Problem15

import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-relator groups in soluble varieties need not be locally embeddable into finite groups

This module proves `solubleOneRelatorGroupsLocallyEmbeddable_refuted`, disproving
`solubleOneRelatorGroupsLocallyEmbeddable`. The counterexample is the group
$F_2 / (F_2^{(3)} \langle\langle r \rangle\rangle)$ with $r = (a b^2)^{-1} b^3 a$. The group is
defined by the relation $a b^2 = b^3 a$ in the variety of soluble groups of derived length at
most three.

In a finite group the relation $a b^2 = b^3 a$ forces $a b a^{-1}$ to commute with $b$. Here
$a b a^{-1}$ and $b$ do not commute. To see this, the group acts on $\mathbb{Z} \times \mathbb{Q}
\times \mathbb{Z}$ by permutations of the triangular shape
$(i, s, n) \mapsto (i + m, s + \tau(i), n + F(i, s))$. Such permutations form a group of
derived length at most three. The generator $a$ shifts the first coordinate. On layer $i$ the
generator $b$ translates the rational coordinate by $\theta_i = (2/3)^i / 2$, so that
$2 \theta_i = 3 \theta_{i+1}$. It also adds to the last coordinate the change of a twist, which
is the indicator of the integers on the positive layers and zero elsewhere. A product-preserving
injection of a finite subset into a finite group would make the two products
$(a b a^{-1}) b$ and $b (a b a^{-1})$ equal, which they are not.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
  Notebook*, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.15
  (M. I. Kargapolov) (not read; unverified).
* A. I. Budkin and V. A. Gorbunov, Algebra and Logic **14** (1975), 73-84 (not read; unverified).
  The permutation model used here is self-contained.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorLocallyEmbeddableFiniteKourovka3Problem15Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.15 (M. I.
Kargapolov) (not read; unverified). UnsolvedMath record UM-00700169 (`KOU-3.15`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`U`-embeddability in finite groups is stated as local embeddability: every finite subset `M` maps
injectively into a finite group preserving the products `x y` with `x, y, x y ∈ M`. This is
equivalent to the submodel formulation (apply it to `M ∪ M M ∪ {1} ∪ M⁻¹` to get reflection of
products and preservation of `1` and inverses). One-relator groups are `PresentedGroup {r}`, `r ∈
FreeGroup (Fin n)`; in (b) the group defined by `r` in the variety of soluble groups of derived
length at most `k` is `F_n / (F_n^(k) ⟨⟨r⟩⟩)`, and the claim is stated for every `k`.
-/


/-- Kourovka 3.15(b) (M. I. Kargapolov): for every `k`, every group defined by one relation in the
variety of soluble groups of derived length at most `k`, i.e. `F_n / (F_n^(k) ⟨⟨r⟩⟩)`, is
`U`-embeddable in the class of finite groups. -/
def solubleOneRelatorGroupsLocallyEmbeddable : Prop :=
  ∀ (k n : ℕ) (r : FreeGroup (Fin n)), IsLocallyEmbeddableIntoFinite
    (FreeGroup (Fin n) ⧸
      (Subgroup.derivedSeries (FreeGroup (Fin n)) k ⊔ Subgroup.normalClosure {r}))

section Helpers

open scoped commutatorElement

/- In a finite group, `a b² = b³ a` makes `a b a⁻¹` commute with `b`: the order of `b` is odd, so
`b` is a power of `b²` and `a b a⁻¹` is the same power of `b³`. -/
private theorem commute_conj_of_finite {A : Type} [Group A] [Finite A] {a b : A}
    (h : a * b ^ 2 = b ^ 3 * a) : Commute (a * b * a⁻¹) b := by
  have hsq : (a * b * a⁻¹) ^ 2 = b ^ 3 := by rw [conj_pow, h, mul_inv_cancel_right]
  have ho : 0 < orderOf b := orderOf_pos b
  have hodd : orderOf b % 2 = 1 := by
    by_contra hne
    set k := orderOf b / 2
    have h2 : b ^ (2 * k) = 1 := by
      rw [show 2 * k = orderOf b by omega]
      exact pow_orderOf_eq_one b
    have h3 : b ^ (3 * k) = 1 := by
      rw [pow_mul, ← hsq, ← pow_mul, conj_pow, h2, mul_one, mul_inv_cancel]
    have h1 : b ^ k = 1 := by
      have e : b ^ (3 * k) = b ^ (2 * k) * b ^ k := by rw [← pow_add]; ring_nf
      rw [h3, h2, one_mul] at e
      exact e.symm
    have := orderOf_le_of_pow_eq_one (by omega : 0 < k) h1
    omega
  have hb : b = (b ^ 2) ^ ((orderOf b + 1) / 2) := by
    rw [← pow_mul, show 2 * ((orderOf b + 1) / 2) = orderOf b + 1 by omega, pow_succ,
      pow_orderOf_eq_one, one_mul]
  have hc : a * b * a⁻¹ = (b ^ 3) ^ ((orderOf b + 1) / 2) := by
    calc
      a * b * a⁻¹ = a * (b ^ 2) ^ ((orderOf b + 1) / 2) * a⁻¹ := by rw [← hb]
      _ = (a * b ^ 2 * a⁻¹) ^ ((orderOf b + 1) / 2) := conj_pow.symm
      _ = (b ^ 3) ^ ((orderOf b + 1) / 2) := by rw [h, mul_inv_cancel_right]
  rw [hc]
  exact ((Commute.refl b).pow_left 3).pow_left _

/- A group with `a b² = b³ a` in which `a b a⁻¹` and `b` do not commute is not locally
embeddable into finite groups. -/
private theorem not_locallyEmbeddable_of {G : Type} [Group G] {a b : G}
    (h : a * b ^ 2 = b ^ 3 * a) (hnc : ¬ Commute (a * b * a⁻¹) b) :
    ¬ IsLocallyEmbeddableIntoFinite G := by
  classical
  intro hG
  let c := a * b * a⁻¹
  let M : Finset G := {a, a⁻¹, b, b ^ 2, b ^ 3, a * b ^ 2, a * b, c, b * c}
  obtain ⟨A, _, _, f, -, hf⟩ := isLocallyEmbeddableIntoFinite_iff_mul_eq.mp hG M
  have hb2 : f b * f b = f (b ^ 2) :=
    (hf b (by simp [M]) b (by simp [M]) _ (by simp [M])).2 (sq b).symm
  have hb3 : f b * f (b ^ 2) = f (b ^ 3) :=
    (hf b (by simp [M]) _ (by simp [M]) _ (by simp [M])).2 (pow_succ' b 2).symm
  have hab2 : f a * f (b ^ 2) = f (a * b ^ 2) :=
    (hf a (by simp [M]) _ (by simp [M]) _ (by simp [M])).2 rfl
  have hb3a : f (b ^ 3) * f a = f (a * b ^ 2) :=
    (hf _ (by simp [M]) a (by simp [M]) _ (by simp [M])).2 h.symm
  have hab : f a * f b = f (a * b) :=
    (hf a (by simp [M]) b (by simp [M]) _ (by simp [M])).2 rfl
  have hai : f a⁻¹ * f (a * b) = f b :=
    (hf _ (by simp [M]) _ (by simp [M]) b (by simp [M])).2 (inv_mul_cancel_left a b)
  have habi : f (a * b) * f a⁻¹ = f c :=
    (hf _ (by simp [M]) _ (by simp [M]) c (by simp [M])).2 rfl
  have hbc : f b * f c = f (b * c) :=
    (hf b (by simp [M]) c (by simp [M]) _ (by simp [M])).2 rfl
  have hinv : f a⁻¹ = (f a)⁻¹ := by
    rw [← hab, ← mul_assoc] at hai
    exact eq_inv_of_mul_eq_one_left (mul_eq_right.mp hai)
  have hrel : f a * f b ^ 2 = f b ^ 3 * f a := by
    have e2 : f b ^ 2 = f (b ^ 2) := by rw [sq, hb2]
    have e3 : f b ^ 3 = f (b ^ 3) := by rw [pow_succ', e2, hb3]
    rw [e2, e3, hab2, hb3a]
  have hfc : f c = f a * f b * (f a)⁻¹ := by rw [← habi, ← hab, hinv]
  have hcomm : f c * f b = f (b * c) := by
    rw [← hbc, hfc]
    exact (commute_conj_of_finite hrel).eq
  exact hnc ((hf c (by simp [M]) b (by simp [M]) (b * c) (by simp [M])).1 hcomm)

/- The points permuted by the soluble model. -/
private abbrev Pt : Type := ℤ × ℚ × ℤ

/- The rotation angle on layer `i`, chosen so that two rotations on layer `i` equal three
rotations on layer `i + 1`. -/
private def angle (i : ℤ) : ℚ := (2 / 3 : ℚ) ^ i / 2

private theorem angle_add_angle (i : ℤ) :
    angle i + angle i = angle (i + 1) + angle (i + 1) + angle (i + 1) := by
  simp only [angle, zpow_add_one₀ (by norm_num : (2 / 3 : ℚ) ≠ 0)]
  ring

/- The indicator of the integers, a function of period one. -/
private def ind (s : ℚ) : ℤ := if Int.fract s = 0 then 1 else 0

private theorem ind_eq_zero {s : ℚ} (h0 : 0 < s) (h1 : s < 1) : ind s = 0 := by
  rw [ind, Int.fract_eq_self.2 ⟨h0.le, h1⟩]
  simp [h0.ne']

/- The twist: the indicator of the integers on the positive layers and zero elsewhere. -/
private def twist (i : ℤ) (s : ℚ) : ℤ := if 0 < i then ind s else 0

private theorem twist_step (i : ℤ) (s : ℚ) :
    twist i (s + (angle i + angle i)) - twist i s =
      twist (i + 1) (s + (angle i + angle i)) - twist (i + 1) s := by
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · simp [twist, show ¬ 0 < i by omega, show ¬ 0 < i + 1 by omega]
  · have h : angle 0 + angle 0 = 1 := by norm_num [angle]
    simp [twist, h, ind, Int.fract_add_one]
  · simp [twist, hi, show 0 < i + 1 by omega]

/- The image of `a`: shift the layer. -/
private def permA : Equiv.Perm Pt where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by simp
  right_inv p := by simp

/- The image of `b`: on layer `i`, the rotation by `angle i` conjugated by the twist. -/
private def permB : Equiv.Perm Pt where
  toFun p := (p.1, p.2.1 + angle p.1,
    p.2.2 + (twist p.1 (p.2.1 + angle p.1) - twist p.1 p.2.1))
  invFun p := (p.1, p.2.1 - angle p.1,
    p.2.2 - (twist p.1 p.2.1 - twist p.1 (p.2.1 - angle p.1)))
  left_inv := by
    rintro ⟨i, s, n⟩
    simp
  right_inv := by
    rintro ⟨i, s, n⟩
    simp

private theorem permA_apply (i : ℤ) (s : ℚ) (n : ℤ) : permA (i, s, n) = (i + 1, s, n) := rfl

private theorem permA_inv_apply (i : ℤ) (s : ℚ) (n : ℤ) :
    permA⁻¹ (i, s, n) = (i - 1, s, n) := rfl

private theorem permB_apply (i : ℤ) (s : ℚ) (n : ℤ) :
    permB (i, s, n) = (i, s + angle i, n + (twist i (s + angle i) - twist i s)) := rfl

private theorem perm_relation : permA * permB ^ 2 = permB ^ 3 * permA := by
  apply Equiv.ext
  rintro ⟨i, s, n⟩
  have hθ := angle_add_angle i
  have hg := twist_step i s
  have e : s + angle (i + 1) + angle (i + 1) + angle (i + 1) = s + (angle i + angle i) := by
    linarith
  have e' : s + angle i + angle i = s + (angle i + angle i) := by ring
  simp only [sq, pow_three, Equiv.Perm.mul_apply, permA_apply, permB_apply]
  rw [e, e']
  simp only [Prod.mk.injEq]
  exact ⟨trivial, trivial, by linarith⟩

private theorem perm_not_commute : ¬ Commute (permA * permB * permA⁻¹) permB := by
  intro h
  have e := congrArg (fun σ : Equiv.Perm Pt ↦ (σ (1, 0, 0)).2.2) h.eq
  have h0 : angle 0 = 1 / 2 := by norm_num [angle]
  have h1 : angle 1 = 1 / 3 := by norm_num [angle]
  have i13 : ind (1 / 3) = 0 := ind_eq_zero (by norm_num) (by norm_num)
  have i12 : ind (1 / 2) = 0 := ind_eq_zero (by norm_num) (by norm_num)
  have i56 : ind (5 / 6) = 0 := ind_eq_zero (by norm_num) (by norm_num)
  have i0 : ind 0 = 1 := by simp [ind]
  simp only [Equiv.Perm.mul_apply, permA_inv_apply, permA_apply, permB_apply, sub_self,
    zero_add, h0, h1, twist] at e
  norm_num [i13, i12, i0] at e
  rw [i56] at e
  norm_num at e

/- Triangular permutations `(i, s, n) ↦ (i + m, s + τ i, n + F i s)`. -/
private def tri : Subgroup (Equiv.Perm Pt) where
  carrier := {σ | ∃ (m : ℤ) (τ : ℤ → ℚ) (F : ℤ → ℚ → ℤ),
    ∀ i s n, σ (i, s, n) = (i + m, s + τ i, n + F i s)}
  one_mem' := ⟨0, 0, 0, fun i s n ↦ by simp⟩
  mul_mem' := by
    rintro σ₁ σ₂ ⟨m₁, τ₁, F₁, h₁⟩ ⟨m₂, τ₂, F₂, h₂⟩
    refine ⟨m₂ + m₁, fun i ↦ τ₂ i + τ₁ (i + m₂),
      fun i s ↦ F₂ i s + F₁ (i + m₂) (s + τ₂ i), fun i s n ↦ ?_⟩
    rw [Equiv.Perm.mul_apply, h₂, h₁]
    simp only [Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  inv_mem' := by
    rintro σ ⟨m, τ, F, h⟩
    refine ⟨-m, fun i ↦ -τ (i + -m), fun i s ↦ -F (i + -m) (s + -τ (i + -m)),
      fun i s n ↦ ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, h]
    simp only [Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

private theorem mem_tri {σ : Equiv.Perm Pt} : σ ∈ tri ↔ ∃ (m : ℤ) (τ : ℤ → ℚ)
    (F : ℤ → ℚ → ℤ), ∀ i s n, σ (i, s, n) = (i + m, s + τ i, n + F i s) := Iff.rfl

private theorem perm_apply_inv (σ : Equiv.Perm Pt) (p : Pt) : σ (σ⁻¹ p) = p :=
  σ.apply_symm_apply p

/- Permutations preserving a function of the points. -/
private def fib {β : Type} (f : Pt → β) : Subgroup (Equiv.Perm Pt) where
  carrier := {σ | ∀ p, f (σ p) = f p}
  one_mem' _ := rfl
  mul_mem' h₁ h₂ p := (h₁ _).trans (h₂ p)
  inv_mem' {σ} h p := by simpa using (h (σ⁻¹ p)).symm

private theorem mem_fib {β : Type} {f : Pt → β} {σ : Equiv.Perm Pt} :
    σ ∈ fib f ↔ ∀ p, f (σ p) = f p := Iff.rfl

private theorem tri_fst {σ : Equiv.Perm Pt} (h : σ ∈ tri) :
    ∃ m : ℤ, ∀ p : Pt, (σ p).1 = p.1 + m := by
  obtain ⟨m, τ, F, h⟩ := mem_tri.1 h
  exact ⟨m, fun ⟨i, s, n⟩ ↦ by rw [h]⟩

private theorem tri_snd {σ : Equiv.Perm Pt} (h : σ ∈ tri) :
    ∃ τ : ℤ → ℚ, ∀ p : Pt, (σ p).2.1 = p.2.1 + τ p.1 := by
  obtain ⟨m, τ, F, h⟩ := mem_tri.1 h
  exact ⟨τ, fun ⟨i, s, n⟩ ↦ by rw [h]⟩

private theorem commutator_mem_of {H : Subgroup (Equiv.Perm Pt)} {g h : Equiv.Perm Pt}
    (hg : g ∈ H) (hh : h ∈ H) : ⁅g, h⁆ ∈ H := by
  rw [commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg)) (H.inv_mem hh)

private theorem step_one (g : Equiv.Perm Pt) (hg : g ∈ tri) (h : Equiv.Perm Pt) (hh : h ∈ tri) :
    ⁅g, h⁆ ∈ tri ⊓ fib Prod.fst := by
  refine Subgroup.mem_inf.2 ⟨commutator_mem_of hg hh, mem_fib.2 fun p ↦ ?_⟩
  obtain ⟨m₁, h₁⟩ := tri_fst hg
  obtain ⟨m₂, h₂⟩ := tri_fst hh
  obtain ⟨m₃, h₃⟩ := tri_fst (tri.inv_mem hg)
  obtain ⟨m₄, h₄⟩ := tri_fst (tri.inv_mem hh)
  have e₁ := h₁ (g⁻¹ p)
  have e₂ := h₂ (h⁻¹ p)
  rw [perm_apply_inv, h₃] at e₁
  rw [perm_apply_inv, h₄] at e₂
  rw [commutatorElement_def]
  simp only [Equiv.Perm.mul_apply]
  rw [h₁, h₂, h₃, h₄]
  omega

private theorem step_two (g : Equiv.Perm Pt) (hg : g ∈ tri ⊓ fib Prod.fst) (h : Equiv.Perm Pt)
    (hh : h ∈ tri ⊓ fib Prod.fst) : ⁅g, h⁆ ∈ tri ⊓ fib (fun p : Pt ↦ (p.1, p.2.1)) := by
  have hc := commutator_mem_of hg hh
  refine Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hc).1, mem_fib.2 fun p ↦ ?_⟩
  have hgi := Subgroup.inv_mem _ hg
  have hhi := Subgroup.inv_mem _ hh
  obtain ⟨τ₁, t₁⟩ := tri_snd (Subgroup.mem_inf.1 hg).1
  obtain ⟨τ₂, t₂⟩ := tri_snd (Subgroup.mem_inf.1 hh).1
  obtain ⟨τ₃, t₃⟩ := tri_snd (Subgroup.mem_inf.1 hgi).1
  obtain ⟨τ₄, t₄⟩ := tri_snd (Subgroup.mem_inf.1 hhi).1
  have k₁ := mem_fib.1 (Subgroup.mem_inf.1 hg).2
  have k₂ := mem_fib.1 (Subgroup.mem_inf.1 hh).2
  have k₃ := mem_fib.1 (Subgroup.mem_inf.1 hgi).2
  have k₄ := mem_fib.1 (Subgroup.mem_inf.1 hhi).2
  have e₁ := t₁ (g⁻¹ p)
  have e₂ := t₂ (h⁻¹ p)
  rw [perm_apply_inv, t₃, k₃] at e₁
  rw [perm_apply_inv, t₄, k₄] at e₂
  simp only [Prod.mk.injEq]
  refine ⟨mem_fib.1 (Subgroup.mem_inf.1 hc).2 p, ?_⟩
  rw [commutatorElement_def]
  simp only [Equiv.Perm.mul_apply, t₁, t₂, t₃, t₄, k₂, k₃, k₄]
  linarith

private theorem tri_fib_form {σ : Equiv.Perm Pt}
    (hσ : σ ∈ tri ⊓ fib (fun p : Pt ↦ (p.1, p.2.1))) :
    ∃ F : ℤ → ℚ → ℤ, ∀ i s n, σ (i, s, n) = (i, s, n + F i s) := by
  obtain ⟨m, τ, F, h⟩ := mem_tri.1 (Subgroup.mem_inf.1 hσ).1
  refine ⟨F, fun i s n ↦ ?_⟩
  have e := mem_fib.1 (Subgroup.mem_inf.1 hσ).2 (i, s, n)
  rw [h] at e
  simp only [Prod.mk.injEq] at e
  rw [h, e.1, e.2]

private theorem step_three (g : Equiv.Perm Pt) (hg : g ∈ tri ⊓ fib (fun p : Pt ↦ (p.1, p.2.1)))
    (h : Equiv.Perm Pt) (hh : h ∈ tri ⊓ fib (fun p : Pt ↦ (p.1, p.2.1))) :
    ⁅g, h⁆ ∈ (⊥ : Subgroup (Equiv.Perm Pt)) := by
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  obtain ⟨F₁, h₁⟩ := tri_fib_form hg
  obtain ⟨F₂, h₂⟩ := tri_fib_form hh
  apply Equiv.ext
  rintro ⟨i, s, n⟩
  simp only [Equiv.Perm.mul_apply, h₁, h₂, Prod.mk.injEq]
  exact ⟨trivial, trivial, by ring⟩

/- The relator `(a b²)⁻¹ (b³ a)` of the counterexample. -/
private abbrev rel : FreeGroup (Fin 2) :=
  (FreeGroup.of 0 * FreeGroup.of 1 ^ 2)⁻¹ * (FreeGroup.of 1 ^ 3 * FreeGroup.of 0)

/- The images of the two free generators. -/
private def gens (i : Fin 2) : Equiv.Perm Pt := if i = 0 then permA else permB

private abbrev rep : FreeGroup (Fin 2) →* Equiv.Perm Pt := FreeGroup.lift gens

private theorem rep_of_zero : rep (FreeGroup.of 0) = permA := by
  simp [rep, gens]

private theorem rep_of_one : rep (FreeGroup.of 1) = permB := by
  simp [rep, gens]

private theorem permA_mem : permA ∈ tri := mem_tri.2 ⟨1, 0, 0, fun i s n ↦ by simp [permA_apply]⟩

private theorem permB_mem : permB ∈ tri :=
  mem_tri.2 ⟨0, angle, fun i s ↦ twist i (s + angle i) - twist i s,
    fun i s n ↦ by simp [permB_apply]⟩

private theorem rep_derived_le :
    Subgroup.derivedSeries (FreeGroup (Fin 2)) 3 ≤ rep.ker := by
  have step : ∀ (H K : Subgroup (Equiv.Perm Pt)), (∀ g ∈ H, ∀ h ∈ H, ⁅g, h⁆ ∈ K) →
      ∀ n, (Subgroup.derivedSeries (FreeGroup (Fin 2)) n).map rep ≤ H →
        (Subgroup.derivedSeries (FreeGroup (Fin 2)) (n + 1)).map rep ≤ K := by
    intro H K hHK n hn
    rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator]
    exact (Subgroup.commutator_mono hn hn).trans (Subgroup.commutator_le.2 hHK)
  have h0 : (Subgroup.derivedSeries (FreeGroup (Fin 2)) 0).map rep ≤ tri := by
    rw [Subgroup.derivedSeries_zero, ← MonoidHom.range_eq_map]
    refine FreeGroup.range_lift_le ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = 0
    · simpa [gens, hi] using permA_mem
    · simpa [gens, hi] using permB_mem
  have h3 := step _ _ step_three 2 (step _ _ step_two 1 (step _ _ step_one 0 h0))
  intro w hw
  exact Subgroup.mem_bot.1 (h3 (Subgroup.mem_map_of_mem rep hw))

private theorem rep_rel : rep rel = 1 := by
  rw [rel, map_mul, map_inv, map_mul, map_mul, map_pow, map_pow, rep_of_zero, rep_of_one,
    perm_relation, inv_mul_cancel]

/- The normal subgroup defining the counterexample with derived length three. -/
private abbrev relN : Subgroup (FreeGroup (Fin 2)) :=
  Subgroup.derivedSeries (FreeGroup (Fin 2)) 3 ⊔ Subgroup.normalClosure {rel}

private theorem relN_le_ker : relN ≤ rep.ker :=
  sup_le rep_derived_le (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 rep_rel))

end Helpers

/--
Resolved false: there exists a group defined by one relation in the variety of soluble groups of
derived length at most `3` that is not locally embeddable into finite groups (a counterexample via
triangular permutations on `ℤ × ℚ × ℤ`). Source: E. I. Khukhro and V.
D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.15 (M. I. Kargapolov)
(not read; unverified); resolution: A. I. Budkin and V. A. Gorbunov, Algebra and Logic 14 (1975),
73-84 (not read; unverified); Yu. I. Merzlyakov (1969) (not read; unverified); Baumslag and
Solitar (1962) (not read; unverified); arXiv:1401.0300v49 (not read; unverified).
-/
public theorem solubleOneRelatorGroupsLocallyEmbeddable_refuted :
    ¬ solubleOneRelatorGroupsLocallyEmbeddable := by
  intro h
  let ψ : FreeGroup (Fin 2) ⧸ relN →* Equiv.Perm Pt := QuotientGroup.lift relN rep relN_le_ker
  have hrel : ((FreeGroup.of 0 * FreeGroup.of 1 ^ 2 : FreeGroup (Fin 2)) :
      FreeGroup (Fin 2) ⧸ relN) = ((FreeGroup.of 1 ^ 3 * FreeGroup.of 0 : FreeGroup (Fin 2)) :
      FreeGroup (Fin 2) ⧸ relN) :=
    QuotientGroup.eq.2 (Subgroup.mem_sup_right (Subgroup.subset_normalClosure rfl))
  refine not_locallyEmbeddable_of (a := ((FreeGroup.of 0 : FreeGroup (Fin 2)) :
      FreeGroup (Fin 2) ⧸ relN)) (b := ((FreeGroup.of 1 : FreeGroup (Fin 2)) :
      FreeGroup (Fin 2) ⧸ relN)) ?_ ?_ (h 3 2 rel)
  · simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_pow] using hrel
  · intro hc
    apply perm_not_commute
    have := hc.map ψ
    simpa [ψ, QuotientGroup.lift_mk, gens] using this

end MathlibExt.GroupTheory.OneRelatorLocallyEmbeddableFiniteKourovka3Problem15Wanted
