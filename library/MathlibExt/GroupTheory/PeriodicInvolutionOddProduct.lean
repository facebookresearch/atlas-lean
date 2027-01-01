/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Involutions with odd-order products in periodic groups (Kourovka Notebook Problem 11.13)

Kourovka Notebook, Archive of Solved Problems, Problem 11.13 (A. V. Borovik): if `G` is a periodic
group with an involution `i` such that `i^g · i` has odd order for all `g ∈ G`, does the image of
`i` in `G / O(G)` lie in the centre of `G / O(G)`?
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.CompletePartialOrder

import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.OddInvolution.PeriodicLimit

@[expose] public section

namespace MathlibExt.GroupTheory.InvolutionOddProductCentralKourovka11Problem13Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 11.13 (A. V.
Borovik). UnsolvedMath record UM-00700706 (`KOU-11.13`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`O(G)` is the join of all normal subgroups consisting of elements of odd order (in a periodic group
this join is the largest such subgroup). `i^g = g⁻¹ i g`. Centrality of the image of `i` is stated
without forming the quotient: every `g i g⁻¹ i⁻¹` lies in `O(G)`. For finite `G` the answer is yes
(Glauberman's Z*-theorem).
-/

/-- **Odd core from normal subgroups of odd-order elements.** For a group $G$, $O(G)$ is the join,
in the lattice of subgroups of $G$, of all normal subgroups $N$ of $G$ such that every element of
$N$ has finite odd order. In a periodic group this join is again a normal subgroup consisting of
elements of odd order, so it is the largest such subgroup. -/
def oddCore (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ ∀ x ∈ N, Odd (orderOf x)}

/-- **Borovik's question on involutions with odd-order products (Kourovka 11.13).** For a group
$G$, let $O(G)$ be the join of all normal subgroups of $G$ all of whose elements have odd order.
This is the statement that for every periodic group $G$ and every involution $i \in G$ such that
$g^{-1} i g i$ has odd order for every $g \in G$, the image of $i$ in $G / O(G)$ is central, that
is, $g i g^{-1} i^{-1} \in O(G)$ for every $g \in G$. -/
def periodicInvolutionCentralModOddCore : Prop :=
  ∀ (G : Type) [Group G], (∀ g : G, IsOfFinOrder g) → ∀ i : G, orderOf i = 2 →
    (∀ g : G, Odd (orderOf (g⁻¹ * i * g * i))) → ∀ g : G, g * i * g⁻¹ * i⁻¹ ∈ oddCore G

-- Normal subgroups consisting of odd-order elements are directed under inclusion.
private lemma odd_of_mem_oddCore {G : Type*} [Group G] (x : G) (hx : x ∈ oddCore G) :
    Odd (orderOf x) := by
  let S := {N : Subgroup G | N.Normal ∧ ∀ y ∈ N, Odd (orderOf y)}
  have hne : S.Nonempty := by
    refine ⟨⊥, inferInstance, ?_⟩
    intro y hy
    rw [Subgroup.mem_bot.mp hy, orderOf_one]
    exact odd_one
  have hdir : DirectedOn (· ≤ ·) S := by
    rintro A ⟨hA, ha⟩ B ⟨hB, hb⟩
    refine ⟨A ⊔ B, ⟨inferInstance, ?_⟩, le_sup_left, le_sup_right⟩
    intro y hy
    obtain ⟨a, h₁, b, h₂, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
    have h : (a * b) ^ orderOf a ∈ B := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' B ((a * b) ^ orderOf a) = 1
      have he : QuotientGroup.mk' B b = 1 := (QuotientGroup.eq_one_iff _).mpr h₂
      rw [map_pow, map_mul, he, mul_one, ← map_pow, pow_orderOf_eq_one, map_one]
    exact ((ha a h₁).mul (hb _ h)).of_dvd_nat
      (orderOf_dvd_of_pow_eq_one (by rw [pow_mul, pow_orderOf_eq_one]))
  obtain ⟨N, ⟨_, hn⟩, hy⟩ := (Subgroup.mem_sSup_of_directedOn hne hdir).mp hx
  exact hn x hy

private lemma eq_one_of_odd_square {G : Type*} [Group G] {x : G}
    (ho : Odd (orderOf x)) (hs : x ^ 2 = 1) : x = 1 := by
  obtain ⟨k, hk⟩ := ho
  have he := pow_orderOf_eq_one x
  rwa [hk, pow_succ, pow_mul, hs, one_pow, one_mul] at he

namespace Sandwich

variable {E : Type} [Group E]

-- Include both orientations so that inversion is itself a member.
private def translations (E : Type) [Group E] : Subgroup (Equiv.Perm E) where
  carrier := {f | ∃ a b : E, (∀ x, f x = a * x * b) ∨ (∀ x, f x = a * x⁻¹ * b)}
  one_mem' := ⟨1, 1, Or.inl (by intro x; simp)⟩
  mul_mem' := by
    rintro f g ⟨a, b, h | h⟩ ⟨c, d, k | k⟩
    · exact ⟨a * c, d * b, Or.inl (fun x => by simp [Equiv.Perm.mul_apply, h, k, mul_assoc])⟩
    · exact ⟨a * c, d * b, Or.inr (fun x => by simp [Equiv.Perm.mul_apply, h, k, mul_assoc])⟩
    · exact ⟨a * d⁻¹, c⁻¹ * b, Or.inr (fun x => by simp [Equiv.Perm.mul_apply, h, k, mul_assoc])⟩
    · exact ⟨a * d⁻¹, c⁻¹ * b, Or.inl (fun x => by simp [Equiv.Perm.mul_apply, h, k, mul_assoc])⟩
  inv_mem' := by
    rintro f ⟨a, b, h | h⟩
    · refine ⟨a⁻¹, b⁻¹, Or.inl fun x => f.injective ?_⟩
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, h]
      group
    · refine ⟨b, a, Or.inr fun x => f.injective ?_⟩
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, h]
      group

private def inversion (E : Type) [Group E] : translations E :=
  ⟨Equiv.inv E, 1, 1, Or.inr (fun x => by simp)⟩

private def left : E →* translations E where
  toFun a := ⟨Equiv.mulLeft a, a, 1, Or.inl (fun x => by simp)⟩
  map_one' := Subtype.ext (Equiv.ext fun x => one_mul x)
  map_mul' a b := Subtype.ext (Equiv.ext fun x => mul_assoc a b x)

private def right (b : E) : translations E :=
  ⟨Equiv.mulRight b, 1, b, Or.inl (fun x => by simp)⟩

private lemma commutator_left (a : E) :
    left a * inversion E * (left a)⁻¹ * (inversion E)⁻¹ = left a * right a := by
  rw [← map_inv]
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change a * (a⁻¹ * x⁻¹)⁻¹ = a * (x * a)
  group

private lemma conjugate_product (g : translations E) :
    ∃ d : E, g⁻¹ * inversion E * g * inversion E = left d * right d := by
  obtain ⟨a, b, h | h⟩ := g.property
  · refine ⟨a⁻¹ * b⁻¹, ?_⟩
    rw [mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul]
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change (g.val (x⁻¹))⁻¹ = g.val ((a⁻¹ * b⁻¹) * (x * (a⁻¹ * b⁻¹)))
    rw [h, h]
    group
  · refine ⟨b * a, ?_⟩
    rw [mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul]
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change (g.val (x⁻¹))⁻¹ = g.val ((b * a) * (x * (b * a)))
    rw [h, h]
    group

private lemma power_apply (f : translations E) (a b : E) (h : ∀ x, f.val x = a * x * b)
    (n : ℕ) : ∀ x, (f ^ n).val x = a ^ n * x * b ^ n := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [pow_succ' f, Subgroup.coe_mul, Equiv.Perm.mul_apply, h, ih, pow_succ' a, pow_succ b]
    group

private lemma odd_product
    (hp : ∀ x : E, ∃ m : ℕ, Odd m ∧ (x ^ m) ^ 2 = 1 ∧ ∀ y, x ^ m * y = y * x ^ m)
    (g : translations E) : Odd (orderOf (g⁻¹ * inversion E * g * inversion E)) := by
  obtain ⟨a, ha⟩ := conjugate_product g
  obtain ⟨m, hm, he, hc⟩ := hp a
  rw [ha]
  apply hm.of_dvd_nat
  apply orderOf_dvd_of_pow_eq_one
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rw [power_apply _ a a (fun x => (mul_assoc a x a).symm), hc, mul_assoc, ← pow_two, he, mul_one]
  rfl

private lemma periodic (hp : ∀ x : E, IsOfFinOrder x) (f : translations E) : IsOfFinOrder f := by
  have base (u : translations E) (a b : E) (h : ∀ x, u.val x = a * x * b) : IsOfFinOrder u := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨orderOf a * orderOf b, Nat.mul_pos (hp a).orderOf_pos (hp b).orderOf_pos, ?_⟩
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rw [power_apply u a b h, pow_mul a, pow_orderOf_eq_one, one_pow, one_mul,
      mul_comm (orderOf a), pow_mul b, pow_orderOf_eq_one, one_pow, mul_one]
    rfl
  obtain ⟨a, b, h | h⟩ := f.property
  · exact base _ _ _ h
  · apply IsOfFinOrder.of_pow (n := 2) _ (by decide)
    apply base _ (a * b⁻¹) (a⁻¹ * b)
    intro x
    rw [pow_two, Subgroup.coe_mul, Equiv.Perm.mul_apply, h, h]
    group

-- In the quotient, centrality of inversion would identify each left translation
-- with an inverse right translation. The images of all left translations would commute.
private lemma noncentral (a b c : E) (hn : a ^ 2 * b ^ 2 * c ^ 2 ≠ 1)
    (hs : (a ^ 2 * b ^ 2 * c ^ 2) ^ 2 = 1) (ho : ∀ x : E, Odd (orderOf (x ^ 2))) :
    ¬ ∀ g : translations E, g * inversion E * g⁻¹ * (inversion E)⁻¹ ∈ oddCore (translations E) := by
  intro h
  have : (oddCore (translations E)).Normal := Subgroup.sSup_normal _ fun _ hN => hN.1
  let q := QuotientGroup.mk' (oddCore (translations E))
  let L := q.comp left
  have he (x : E) : L x = (q (right x))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [MonoidHom.comp_apply, ← map_mul, ← commutator_left]
    exact (QuotientGroup.eq_one_iff _).mpr (h _)
  have hc (x y : E) : Commute (L x) (L y) := by
    have hxy : Commute (left x) (right y) :=
      Subtype.ext (Equiv.ext fun z => (mul_assoc x z y).symm)
    rw [he y]
    exact (hxy.map q).inv_right
  have mul_odd (x y : E) (hx : Odd (orderOf (L x))) (hy : Odd (orderOf (L y))) :
      Odd (orderOf (L (x * y))) := by
    rw [map_mul]
    exact (hx.mul hy).of_dvd_nat (hc x y).orderOf_mul_dvd_mul_orderOf
  have sq_odd (x : E) := (ho x).of_dvd_nat (orderOf_map_dvd L (x ^ 2))
  let z := a ^ 2 * b ^ 2 * c ^ 2
  have hz : Odd (orderOf (L z)) :=
    mul_odd _ _ (mul_odd _ _ (sq_odd a) (sq_odd b)) (sq_odd c)
  have hq : L z = 1 := eq_one_of_odd_square hz (by rw [← map_pow, show z ^ 2 = 1 from hs, map_one])
  have hmem : left z ∈ oddCore (translations E) := (QuotientGroup.eq_one_iff _).mp hq
  have hl := eq_one_of_odd_square (odd_of_mem_oddCore _ hmem)
    (by rw [← map_pow, show z ^ 2 = 1 from hs, map_one])
  have hx := congrArg (fun u : translations E => u.val 1) hl
  change z * 1 = 1 at hx
  exact hn (by simpa using hx)

end Sandwich

/--
**A periodic counterexample to Borovik's question (Kourovka 11.13).** For a group $G$, let $O(G)$
be the join of all normal subgroups of $G$ all of whose elements have odd order. There exist a
periodic group $G$ and an involution $i \in G$ such that $g^{-1} i g i$ has odd order for every
$g \in G$, but the image of $i$ in $G / O(G)$ is not central: $g i g^{-1} i^{-1} \notin O(G)$ for
some $g \in G$. This answers Kourovka Problem 11.13 in the negative.

For finite groups the answer is yes, by Glauberman's $Z^*$-theorem.

Source: E. I. Khukhro
and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 11.13 (A. V. Borovik); resolution: E.
B. Durakov and A. I. Sozutov, Algebra and Logic 52, no. 5 (2013), 422-425, Kourovka Archive, Problem
11.13.
-/
public theorem periodicInvolutionCentralModOddCore_refuted :
    ¬ periodicInvolutionCentralModOddCore := by
  intro h
  obtain ⟨E, _, a, b, c, hn, hs, hp⟩ := MathlibExt.GroupTheory.OddInvolution.exists_three_squares
  have hfin (x : E) : IsOfFinOrder x := by
    obtain ⟨m, ⟨k, rfl⟩, he, _⟩ := hp x
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨(2 * k + 1) * 2, by omega, by rw [pow_mul, he]⟩
  have ho (x : E) : Odd (orderOf (x ^ 2)) := by
    obtain ⟨m, hm, he, _⟩ := hp x
    exact hm.of_dvd_nat (orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, he]))
  have hbad := Sandwich.noncentral a b c hn hs ho
  have hi : orderOf (Sandwich.inversion E) = 2 := by
    apply orderOf_eq_prime
    · rw [pow_two]
      exact Subtype.ext (Equiv.ext fun x => inv_inv x)
    · intro he
      apply hbad
      intro g
      simp [he]
  exact hbad (h (Sandwich.translations E) (Sandwich.periodic hfin)
    (Sandwich.inversion E) hi (Sandwich.odd_product hp))

end MathlibExt.GroupTheory.InvolutionOddProductCentralKourovka11Problem13Wanted
