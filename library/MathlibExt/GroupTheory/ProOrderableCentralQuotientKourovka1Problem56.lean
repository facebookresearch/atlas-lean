/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.Zorn
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Pro-orderability need not lift from the quotient by the centre

Some torsion-free group is not pro-orderable even though its quotient by its centre is
pro-orderable.

Problem adapted from ulamai/UnsolvedMath v1.8.0, record UM-00700051 (`KOU-1.56`), CC BY 4.0.
The construction and the proof below are derived here.

## References

* *Unsolved Problems in Group Theory: The Kourovka Notebook*, Problems 1.35 and 1.56
  (not read; unverified).
-/

namespace MathlibExt.GroupTheory.ProOrderableCentralQuotientKourovka1Problem56Wanted

@[expose] public section

/-- `P` is the positive cone `{g | 1 ≤ g}` of a partial order of `G` invariant under multiplication
on both sides, the order `a ≤ b ↔ a⁻¹ * b ∈ P`.

Source: *Unsolved Problems in Group Theory: The Kourovka Notebook*, Problem 1.56
(not read; unverified). -/
def IsPartialOrderCone {G : Type} [Group G] (P : Set G) : Prop :=
  1 ∈ P ∧ (∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) ∧ (∀ a ∈ P, a⁻¹ ∈ P → a = 1) ∧
    ∀ g : G, ∀ a ∈ P, g * a * g⁻¹ ∈ P

/-- A group `G` is pro-orderable if every bi-invariant partial order of `G` extends to a
bi-invariant linear order: each positive cone `P` is contained in a positive cone `Q` with
`a ∈ Q ∨ a⁻¹ ∈ Q` for all `a`.

Source: *Unsolved Problems in Group Theory: The Kourovka Notebook*, Problems 1.35 and 1.56
(not read; unverified). -/
def IsProOrderable (G : Type) [Group G] : Prop :=
  ∀ P : Set G, IsPartialOrderCone P →
    ∃ Q : Set G, IsPartialOrderCone Q ∧ (∀ a : G, a ∈ Q ∨ a⁻¹ ∈ Q) ∧ P ⊆ Q

/-- The assertion that a torsion-free group whose quotient by its centre is pro-orderable is
itself pro-orderable. Pro-orderability means that every bi-invariant partial order extends to
a bi-invariant linear order.

Source: *Unsolved Problems in Group Theory: The Kourovka Notebook*, Problem 1.56
(not read; unverified). -/
def proOrderableModCentreImpliesProOrderable : Prop :=
  ∀ (G : Type) [Group G], (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) →
    IsProOrderable (G ⧸ Subgroup.center G) → IsProOrderable G

end

noncomputable section

open LaurentPolynomial

private abbrev R := LaurentPolynomial ℤ
local notation "τ" => (LaurentPolynomial.T (R := ℤ))
private abbrev A := R × R
private def ev : R →+* ℤ := eval₂ (RingHom.id ℤ) (-1)
private def sign (n : ℤ) : ℤ := ev (T n)

@[simp] private lemma sign_zero : sign 0 = 1 := by simp [sign]
@[simp] private lemma sign_one : sign 1 = -1 := by simp [sign, ev, eval₂_T]
private lemma sign_add (n m : ℤ) : sign (n + m) = sign n * sign m := by
  rw [sign, T_add, map_mul]; rfl

@[simp] private lemma sign_sq (n : ℤ) : sign n * sign n = 1 := by
  rw [sign, ev, eval₂_T]
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ n) with h | h <;> simp [h]

@[simp] private lemma sign_neg (n : ℤ) : sign (-n) = sign n := by
  calc
    _ = sign (-n) * (sign n * sign n) := by rw [sign_sq, mul_one]
    _ = _ := by rw [← mul_assoc, ← sign_add, neg_add_cancel, sign_zero, one_mul]

@[simp] private lemma ev_shift (n : ℤ) (a : R) : ev (T n * a) = sign n * ev a :=
  map_mul _ _ _

/-- The shift exponent, two Laurent polynomials and the central coordinate. -/
@[ext] private structure Cover where
  n : ℤ
  a : A
  z : ℤ

private instance instOneCover : One Cover := ⟨⟨0, 0, 0⟩⟩
private instance instMulCover : Mul Cover where
  mul g h := ⟨g.n + h.n, g.a + τ g.n • h.a, g.z + h.z + ev g.a.1 * sign g.n * ev h.a.2⟩
private instance instInvCover : Inv Cover where
  inv g := ⟨-g.n, -(τ (-g.n) • g.a), -g.z + ev g.a.1 * ev g.a.2⟩

@[simp] private lemma one_n : (1 : Cover).n = 0 := rfl
@[simp] private lemma one_a : (1 : Cover).a = 0 := rfl
@[simp] private lemma one_z : (1 : Cover).z = 0 := rfl
@[simp] private lemma mul_n (g h : Cover) : (g * h).n = g.n + h.n := rfl
@[simp] private lemma mul_a (g h : Cover) : (g * h).a = g.a + τ g.n • h.a := rfl
@[simp] private lemma mul_z (g h : Cover) :
    (g * h).z = g.z + h.z + ev g.a.1 * sign g.n * ev h.a.2 := rfl
@[simp] private lemma inv_n (g : Cover) : g⁻¹.n = -g.n := rfl
@[simp] private lemma inv_a (g : Cover) : g⁻¹.a = -(τ (-g.n) • g.a) := rfl
@[simp] private lemma inv_z (g : Cover) : g⁻¹.z = -g.z + ev g.a.1 * ev g.a.2 := rfl

private instance instGroupCover : Group Cover where
  one_mul g := by apply Cover.ext <;> simp
  mul_one g := by apply Cover.ext <;> simp
  mul_assoc g h k := by
    refine Cover.ext (add_assoc ..) ?_ ?_
    · simp only [mul_a, mul_n, T_add, mul_smul, smul_add, add_assoc]
    · simp only [mul_z, mul_n, mul_a, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, map_add, ev_shift, sign_add]
      linear_combination ev h.a.1 * sign h.n * ev k.a.2 * sign_sq g.n
  inv_mul_cancel g := by
    refine Cover.ext (neg_add_cancel _) (neg_add_cancel _) ?_
    simp only [mul_z, inv_z, inv_a, inv_n, one_z, Prod.fst_neg, Prod.smul_fst, smul_eq_mul,
      map_neg, ev_shift, sign_neg]
    linear_combination -ev g.a.1 * ev g.a.2 * sign_sq g.n

private lemma torsionFree (g : Cover) (hne : g ≠ 1) (h : IsOfFinOrder g) : False := by
  obtain ⟨k, hk, he⟩ := h.exists_pow_eq_one
  apply hne
  have hn (m : ℕ) : (g ^ m).n = m * g.n := by
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ, ih, add_mul]
  have hn0 : g.n = 0 := by simpa [he, hk.ne'] using (hn k).symm
  have ha (m : ℕ) : (g ^ m).a = (m : R) • g.a := by
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ, ih, hn, hn0, add_smul]
  have hk0 : (k : R) ≠ 0 := fun h0 => by simpa [hk.ne'] using congrArg ev h0
  have ha0 : g.a = 0 := by simpa [he, smul_eq_zero, hk0] using (ha k).symm
  have hz (m : ℕ) : (g ^ m).z = m * g.z := by
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ, ih, ha0, add_mul]
  exact Cover.ext hn0 ha0 (by simpa [he, hk.ne'] using (hz k).symm)

/-! ### The partial order upstairs -/

-- On the kernel of the evaluated action the pair (z, n) is additive and unchanged by
-- conjugation. Pull back strict lexicographic positivity, adjoining only the identity.
private def positive (g : Cover) : Prop :=
  sign g.n = 1 ∧ ev g.a.1 = 0 ∧ ev g.a.2 = 0 ∧ (0 < g.z ∨ g.z = 0 ∧ 0 < g.n)

private lemma cone : IsPartialOrderCone {g : Cover | g = 1 ∨ positive g} := by
  refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
  · rintro g (rfl | ⟨hs, hx, hy, h⟩) k hk
    · simpa using hk
    rcases hk with rfl | ⟨ht, hu, hv, h'⟩
    · simp [positive, hs, hx, hy, h]
    right
    simp only [positive, mul_n, mul_a, mul_z, sign_add, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_add, ev_shift, hs, ht, hx, hy, hu, hv]
    simp only [one_mul, mul_zero, zero_mul, add_zero, true_and]
    omega
  · rintro g (rfl | ⟨_, hx, _, h⟩) hi
    · rfl
    rcases hi with hi | ⟨_, _, _, h'⟩
    · exact inv_eq_one.mp hi
    simp only [inv_z, inv_n, hx, zero_mul, add_zero] at h'
    omega
  · rintro g x (rfl | ⟨hs, hx, hy, h⟩)
    · left; simp
    right
    have hn : (g * x * g⁻¹).n = x.n := by simp
    have hz : (g * x * g⁻¹).z = x.z := by
      simp only [mul_z, inv_z, mul_a, inv_a, mul_n, Prod.fst_add, Prod.smul_fst, Prod.snd_neg,
        Prod.smul_snd, smul_eq_mul, map_add, map_neg, ev_shift, sign_add, sign_neg, hs, hx, hy]
      linear_combination -ev g.a.1 * ev g.a.2 * sign_sq g.n
    unfold positive
    rw [hn, hz]
    refine ⟨hs, ?_, ?_, h⟩ <;>
      simp only [mul_n, mul_a, inv_a, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_neg, Prod.snd_neg, smul_eq_mul, map_add, map_neg, ev_shift, sign_add, sign_neg,
        hs, hx, hy, mul_one, mul_zero, add_zero, mul_neg] <;>
      simp only [← mul_assoc, sign_sq, one_mul, add_neg_cancel]

private lemma not_proOrderable : ¬ IsProOrderable Cover := by
  intro h
  obtain ⟨P, ⟨_, mul, anti, conj⟩, total, sub⟩ := h _ cone
  let t : Cover := ⟨1, 0, 0⟩
  have ht : t ∈ P := by
    rcases total t with ht | ht
    · exact ht
    have hs : sign 2 = 1 := (sign_add 1 1).trans (sign_sq 1)
    have ht2 : t * t ∈ P := sub (Or.inr (by simp [positive, t, hs]))
    have h1 := anti _ ht2 (by rw [mul_inv_rev]; exact mul _ ht _ ht)
    have hn := congrArg Cover.n h1
    simp [t] at hn
  -- The four evaluated horizontal increments are (2,0), (0,-2), (-2,0), (0,2).
  let c (a : A) := (⟨0, a, 0⟩ : Cover) * t * (⟨0, a, 0⟩ : Cover)⁻¹
  let w := c (1, 0) * c (0, 1) * c (-1, 0) * c (0, -1)
  have hc (a) : c a ∈ P := conj _ _ ht
  have hw : w ∈ P := mul _ (mul _ (mul _ (hc _) _ (hc _)) _ (hc _)) _ (hc _)
  have hi : w⁻¹ ∈ P := by
    apply sub
    right
    simp only [positive, w, c, t, mul_n, mul_a, mul_z, inv_n, inv_a, inv_z, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero,
      Prod.snd_zero, smul_eq_mul, map_add, map_neg, ev_shift, map_one, map_zero, sign_add,
      sign_neg, sign_zero, sign_one]
    norm_num
  have hn := congrArg Cover.n (anti _ hw hi)
  norm_num [w, c, t] at hn

/-! ### A criterion for extending arbitrary cones -/

section

variable {G : Type} [Group G]

-- Nonempty products of conjugates, allowing conjugation of a whole product at once.
private inductive Product (x : G) : G → Prop
  | self : Product x x
  | mul {a b} : Product x a → Product x b → Product x (a * b)
  | conj (g : G) {a} : Product x a → Product x (g * a * g⁻¹)

private lemma Product.inv {x y : G} (h : Product x y) : Product x⁻¹ y⁻¹ := by
  induction h with
  | self => exact .self
  | mul _ _ ha hb => rw [mul_inv_rev]; exact hb.mul ha
  | conj g _ ha => simpa [mul_assoc] using ha.conj g

private lemma Product.mem {x y : G} (h : Product x y) {P : Set G} (hp : IsPartialOrderCone P)
    (hx : x ∈ P) : y ∈ P := by
  induction h with
  | self => exact hx
  | mul _ _ ha hb => exact hp.2.1 _ ha _ hb
  | conj g _ ha => exact hp.2.2.2 g _ ha

-- If a maximal cone omits x, some product of conjugates has its inverse in the cone.
private lemma obstruction {P : Set G} (hP : Maximal IsPartialOrderCone P)
    {x : G} (hx : x ∉ P) : ∃ y, Product x y ∧ y⁻¹ ∈ P := by
  by_contra! hf
  obtain ⟨one, mul, anti, conj⟩ := hP.prop
  let extra : Set G := {z | ∃ a ∈ P, ∃ b, Product x b ∧ z = a * b}
  let Q := P ∪ extra
  have left {a b} (ha : a ∈ extra) (hb : b ∈ Q) : a * b ∈ extra := by
    obtain ⟨p, hp, y, hy, rfl⟩ := ha
    rcases hb with hb | ⟨q, hq, z, hz, rfl⟩
    · exact ⟨p * b, mul _ hp _ hb, _, hy.conj b⁻¹, by group⟩
    · exact ⟨p * q, mul _ hp _ hq, _, (hy.conj q⁻¹).mul hz, by group⟩
  have no : 1 ∉ extra := by
    rintro ⟨p, hp, y, hy, h⟩
    exact hf y hy (by rwa [inv_eq_of_mul_eq_one_left h.symm])
  have hQ : IsPartialOrderCone Q := by
    refine ⟨Or.inl one, ?_, ?_, ?_⟩
    · rintro a (ha | ha) b hb
      · rcases hb with hb | ⟨q, hq, z, hz, rfl⟩
        · exact Or.inl (mul _ ha _ hb)
        · exact Or.inr ⟨a * q, mul _ ha _ hq, z, hz, (mul_assoc ..).symm⟩
      · exact Or.inr (left ha hb)
    · rintro a ha hi
      rcases ha with ha | ha
      · rcases hi with hi | hi
        · exact anti _ ha hi
        · exact (no (by simpa using left hi (Or.inl ha))).elim
      · exact (no (by simpa using left ha hi)).elim
    · rintro g a (ha | ⟨p, hp, y, hy, rfl⟩)
      · exact Or.inl (conj _ _ ha)
      · exact Or.inr ⟨_, conj g p hp, _, hy.conj g, by group⟩
  have hsub : Q ⊆ P := hP.2 hQ Set.subset_union_left
  exact hx (hsub (Or.inr ⟨1, one, x, .self, (one_mul _).symm⟩))

private lemma proOrderable_of_common_product
    (common : ∀ x : G, x ≠ 1 → ∀ y z, Product x y → Product x z →
      ∃ w, Product y w ∧ Product z w ∧ w ≠ 1) : IsProOrderable G := by
  intro P hp
  have hm : ∃ Q, P ⊆ Q ∧ Maximal IsPartialOrderCone Q := by
    apply zorn_subset_nonempty {Q : Set G | IsPartialOrderCone Q} _ P hp
    rintro c hc hchain ⟨s, hs⟩
    have h (t) (ht : t ∈ c) : IsPartialOrderCone t := hc ht
    refine ⟨⋃₀ c, ⟨Set.mem_sUnion_of_mem (h s hs).1 hs, ?_, ?_, ?_⟩,
      fun _ ht => Set.subset_sUnion_of_mem ht⟩
    · rintro x ⟨u, hu, hx⟩ y ⟨v, hv, hy⟩
      obtain ⟨t, ht, h₁, h₂⟩ := hchain.directedOn _ hu _ hv
      exact ⟨t, ht, (h t ht).2.1 _ (h₁ hx) _ (h₂ hy)⟩
    · rintro x ⟨u, hu, hx⟩ ⟨v, hv, hi⟩
      obtain ⟨t, ht, h₁, h₂⟩ := hchain.directedOn _ hu _ hv
      exact (h t ht).2.2.1 _ (h₁ hx) (h₂ hi)
    · rintro g x ⟨t, ht, hx⟩
      exact ⟨t, ht, (h t ht).2.2.2 g x hx⟩
  obtain ⟨Q, hsub, hQ⟩ := hm
  refine ⟨Q, hQ.prop, ?_, hsub⟩
  intro x
  by_contra! hn
  obtain ⟨y, hy, hyi⟩ := obstruction hQ hn.1
  obtain ⟨z, hz, hzi⟩ := obstruction hQ hn.2
  have hz' : Product x z⁻¹ := by simpa using hz.inv
  obtain ⟨w, hw, hw', hne⟩ := common x (by rintro rfl; exact hn.1 hQ.prop.1) y z⁻¹ hy hz'
  exact hne (hQ.prop.2.2.1 w (hw'.mem hQ.prop hzi) (hw.inv.mem hQ.prop hyi))

end

/-! ### Coordinates in the central quotient -/

private abbrev H := Cover ⧸ Subgroup.center Cover
private def q (n : ℤ) (a : A) : H := QuotientGroup.mk (⟨n, a, 0⟩ : Cover)

private lemma forget_height (g : Cover) : (g : H) = q g.n g.a := by
  apply QuotientGroup.eq.mpr
  apply Subgroup.mem_center_iff.mpr
  intro h
  apply Cover.ext <;> simp [add_comm]

private lemma coordinates (x : H) : ∃ n a, x = q n a := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨g.n, g.a, forget_height g⟩

private lemma q_mul (n m : ℤ) (a b : A) :
    q n a * q m b = q (n + m) (a + τ n • b) :=
  forget_height ((⟨n, a, 0⟩ : Cover) * (⟨m, b, 0⟩ : Cover))

private lemma q_conj (m n : ℤ) (b a : A) :
    q m b * q n a * (q m b)⁻¹ = q n (τ m • a + (1 - τ n) • b) := by
  rw [mul_inv_eq_iff_eq_mul, q_mul, q_mul, add_comm m n]
  congr 1
  module

private lemma shift_eq_one {n : ℤ} (he : τ n = 1) : n = 0 := by
  by_contra hn
  have hc := congrArg (fun p : R => p.coeff 0) he
  simp [hn] at hc

private lemma q_trivial {n : ℤ} {a : A} (he : q n a = 1) : n = 0 ∧ a = 0 := by
  have hc := Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp he)
  have hn := congrArg (fun g => g.a.1) (hc ⟨0, (1, 0), 0⟩)
  have ha := congrArg Cover.a (hc ⟨1, 0, 0⟩)
  simp only [mul_a, Prod.fst_add, Prod.smul_fst, smul_eq_mul, T_zero, one_smul,
    mul_one, zero_add, smul_zero, add_zero] at hn ha
  refine ⟨shift_eq_one (add_left_cancel (by rw [← hn, add_comm])), ?_⟩
  have h : (τ 1 - 1) • a = 0 := by rw [sub_smul, one_smul, ha, sub_self]
  exact (smul_eq_zero.mp h).resolve_left fun h' => one_ne_zero (shift_eq_one (sub_eq_zero.mp h'))

/-! ### Positive combinations of shifts -/

-- `Weight m p` means that p is a sum of m monomials with coefficient one, with m positive.
private inductive Weight : ℕ → R → Prop
  | mono (k : ℤ) : Weight 1 (τ k)
  | add {m l p r} : Weight m p → Weight l r → Weight (m + l) (p + r)

private lemma Weight.unit : Weight 1 1 := .mono 0

private lemma Weight.shift (k : ℤ) {m p} (h : Weight m p) : Weight m (τ k * p) := by
  induction h with
  | mono l => rw [← T_add]; exact .mono _
  | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'

private lemma Weight.pos {m p} (h : Weight m p) : 0 < m := by
  induction h with
  | mono _ => exact Nat.zero_lt_one
  | add _ _ ih ih' => exact add_pos ih ih'

private lemma Weight.ne_zero {m p} (h : Weight m p) : p ≠ 0 := by
  let f : R →+* ℤ := eval₂ (RingHom.id ℤ) 1
  have hf : f p = m := by
    induction h with
    | mono k => simp [f, eval₂_T]
    | add _ _ ih ih' => rw [map_add, ih, ih', Nat.cast_add]
  intro hp
  simpa [hp, h.pos.ne'] using hf.symm

private lemma Weight.mul {m l p r} (h : Weight m p) (h' : Weight l r) :
    Weight (m * l) (p * r) := by
  induction h with
  | mono k => rw [one_mul]; exact h'.shift k
  | add _ _ ih ih' => rw [add_mul, add_mul]; exact ih.add ih'

private lemma geom_weight (n : ℤ) {m : ℕ} (hm : 0 < m) :
    Weight m (∑ i ∈ Finset.range m, τ n ^ i) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using Weight.unit
  | succ k _ ih => rw [geom_sum_succ]; exact (ih.shift n).add .unit

-- Conjugation by a shift removes the twist from multiplication. Thus any positive
-- combination of shifts acts on the horizontal coordinate of a product. Conjugating
-- one factor by a translation also allows an arbitrary correction in (1 - T^n)A.
private lemma combine {x : H} {n : ℤ} {a : A} (hx : Product x (q n a))
    {m p} (h : Weight m p) (b : A) : Product x (q (m * n) (p • a + (1 - τ n) • b)) := by
  induction h generalizing b with
  | mono k => simpa only [q_conj, Nat.cast_one, one_mul] using hx.conj (q k b)
  | @add i j p r _ _ ih ih' =>
    have h' := (ih b).mul ((ih' 0).conj (q (-(i * n)) 0))
    rw [q_conj, q_mul, smul_zero, add_zero, smul_zero, add_zero, ← mul_smul, ← T_add,
      add_neg_cancel, T_zero, one_smul, add_right_comm] at h'
    rw [Nat.cast_add, add_mul, add_smul]
    exact h'

-- Products starting at (n, a) have a controlled error in the horizontal coordinate:
-- it lies in (1 - T^n)A, even when the product's own exponent has grown to m*n.
private lemma product_shape {n : ℤ} {a : A} {y : H} (hy : Product (q n a) y) :
    ∃ m p b, Weight m p ∧ y = q (m * n) (p • a + (1 - τ n) • b) := by
  induction hy with
  | self => exact ⟨1, 1, 0, .unit, by simp⟩
  | mul _ _ ih ih' =>
    obtain ⟨i, p, b, hp, rfl⟩ := ih
    obtain ⟨j, r, c, hr, rfl⟩ := ih'
    refine ⟨i + j, p + τ (i * n) * r, b + τ (i * n) • c, hp.add (hr.shift _), ?_⟩
    rw [q_mul, Nat.cast_add, add_mul]
    congr 1
    module
  | conj g _ ih =>
    obtain ⟨m, p, b, hp, rfl⟩ := ih
    obtain ⟨k, c, rfl⟩ := coordinates g
    refine ⟨m, τ k * p, τ k • b + (∑ i ∈ Finset.range m, τ n ^ i) • c, hp.shift k, ?_⟩
    rw [q_conj, ← T_pow, ← geom_sum_mul_neg]
    congr 1
    module

-- Sum m translates. The geometric sum turns the error into (1 - T^(m*n))b,
-- so conjugating just one factor by the translation -b removes it.
private lemma straighten {n : ℤ} {a : A} {y : H} (hy : Product (q n a) y) :
    ∃ k r, Weight k r ∧ Product y (q (k * n) (r • a)) := by
  obtain ⟨m, p, b, hp, rfl⟩ := product_shape hy
  let s := ∑ i ∈ Finset.range m, τ n ^ i
  have hs : Weight m s := geom_weight n hp.pos
  refine ⟨m * m, s * p, hs.mul hp, ?_⟩
  have step := combine (Product.self (x := q (m * n) (p • a + (1 - τ n) • b))) hs (-b)
  have herr : s * (1 - τ n) = 1 - τ (m * n) := (geom_sum_mul_neg _ m).trans (by rw [T_pow])
  rw [smul_add, ← mul_smul, ← mul_smul, herr, smul_neg, add_neg_cancel_right] at step
  rw [Nat.cast_mul, mul_assoc]
  exact step

private lemma quotient_proOrderable : IsProOrderable H := by
  apply proOrderable_of_common_product
  intro x hx y z hy hz
  obtain ⟨n, a, rfl⟩ := coordinates x
  obtain ⟨m, p, hp, hy'⟩ := straighten hy
  obtain ⟨l, r, hr, hz'⟩ := straighten hz
  -- The two straightened weights commute, and neither can annihilate a nonzero vector.
  refine ⟨q (l * (m * n)) (r • p • a), ?_, ?_, ?_⟩
  · simpa only [smul_zero, add_zero] using combine hy' hr 0
  · rw [mul_left_comm, smul_comm r p]
    simpa only [smul_zero, add_zero] using combine hz' hp 0
  · intro he
    obtain ⟨hn, ha⟩ := q_trivial he
    have hn0 : n = 0 := by simpa [hr.pos.ne', hp.pos.ne'] using hn
    have ha0 : a = 0 := by simpa [smul_eq_zero, hp.ne_zero, hr.ne_zero] using ha
    apply hx
    rw [hn0, ha0]
    rfl

end

/-- There exists a torsion-free group whose quotient by its centre is pro-orderable but which
is not itself pro-orderable. Here pro-orderability means that every bi-invariant partial order
extends to a bi-invariant linear order.

Source: *Unsolved Problems in Group Theory: The Kourovka Notebook*, Problem 1.56
(not read; unverified), including the resolution credit to M. I. Kargapolov, A. I. Kokorin and
V. M. Kopytov, Algebra i Logika 4 (1965), no. 6, pp. 21–27 (Russian)
(not read; unverified). The counterexample and proof are derived here. -/
public theorem proOrderableModCentreImpliesProOrderable_refuted :
    ¬ proOrderableModCentreImpliesProOrderable := by
  intro h
  exact not_proOrderable (h Cover torsionFree quotient_proOrderable)

end MathlibExt.GroupTheory.ProOrderableCentralQuotientKourovka1Problem56Wanted
