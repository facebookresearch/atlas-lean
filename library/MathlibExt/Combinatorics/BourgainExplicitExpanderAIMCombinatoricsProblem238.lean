/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Expansion by the polynomial x² + xy

`bourgainExpanderSquarePlusProduct_holds` proves Bourgain's expander property for
`f(x, y) = x² + xy` over prime fields, with the exponent `ε = 1 / (2 · 10¹⁸)` and `c = 1`.

The proof is a growth argument in the affine group of `ZMod p`. For distinct nonzero `a, b ∈ A`,
the affine map `x ↦ (a / b) x + a² - a b` sends `b² + b y` to `a² + a y`, so if the image set
`S = f(A × B)` were small, many of these maps would send a large part of `S` into `S`. Random
sampling then produces a large set of such maps with small product set. Iterating its quotient
set keeps it small, while a sum-product step, using a commutator translation and a projection
with few collisions, forces some bounded power of it to be large. The two bounds contradict.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.BourgainExplicitExpanderAIMCombinatoricsProblem238Wanted
/-- **Bourgain's expander property for x² + xy.** The statement that there is a real
$\varepsilon > 0$ such that for every real $C \ge 1$ there are a real $c > 0$ and a natural number
$p_0$ such that for every prime $p \ge p_0$ and all sets $A, B \subseteq \mathbb{F}_p$ with
$\sqrt{p}/C \le |A| \le C\sqrt{p}$ and $\sqrt{p}/C \le |B| \le C\sqrt{p}$, the set
$\{a^2 + ab : a \in A,\ b \in B\}$ has at least $c\, p^{1/2 + \varepsilon}$ elements.

This says that $f(x, y) = x^2 + xy$ answers Bourgain's question (AIM, Recent trends in additive
combinatorics, Problem 3.1). -/
def bourgainExpanderSquarePlusProduct : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
    ∀ A B : Finset (ZMod p),
      Real.sqrt p / C ≤ A.card → (A.card : ℝ) ≤ C * Real.sqrt p →
      Real.sqrt p / C ≤ B.card → (B.card : ℝ) ≤ C * Real.sqrt p →
      c * (p : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ ((A ×ˢ B).image fun x => x.1 ^ 2 + x.1 * x.2).card

section Helpers

open Finset
open scoped Pointwise

private noncomputable def size {α : Type} (s : Finset α) : ℝ := s.card

private lemma szprod {α β : Type} (s : Finset α) (t : Finset β) :
    size (s ×ˢ t) = size s * size t := by simp [size]

private lemma mono {α : Type} {s t : Finset α} (h : s ⊆ t) : size s ≤ size t := by
  exact Nat.cast_le.mpr (card_le_card h)

private lemma inject {α β : Type} {s : Finset α} {t : Finset β} (f : α → β)
    (hf : ∀ x ∈ s, f x ∈ t) (hi : Set.InjOn f s) : size s ≤ size t :=
  Nat.cast_le.mpr (card_le_card_of_injOn f hf hi)

private lemma pack {α β : Type} (s : Finset α) (t : Finset β)
    (U : α → Finset β) (r : ℝ) (hs : ∀ x ∈ s, U x ⊆ t)
    (hr : ∀ x ∈ s, r ≤ size (U x))
    (hd : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ U x, z ∈ U y → x = y) :
    size s * r ≤ size t := by
  classical
  have h : (s : Set α).PairwiseDisjoint U := by
    intro x hx y hy hxy
    exact disjoint_left.mpr fun z hz hz' => hxy (hd x hx y hy z hz hz')
  calc
    _ = ∑ _x ∈ s, r := by simp [size]
    _ ≤ ∑ x ∈ s, size (U x) := sum_le_sum hr
    _ = size (s.biUnion U) := by simp [size, card_biUnion h]
    _ ≤ _ := mono (biUnion_subset.mpr hs)

private lemma sample {α β : Type} [DecidableEq β]
    (s : Finset α) (t : Finset β) (U : α → Finset β) (n : ℕ) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : ∀ x ∈ s, U x ⊆ t)
    (hl : ∀ x ∈ s, a ≤ size (U x))
    (h : size t ^ n * c + (size s * size s) * b ^ n < size s * a ^ n) :
    ∃ d ⊆ s, c ≤ size d ∧ ∀ x ∈ d, ∀ y ∈ d, b ≤ size (U x ∩ U y) := by
  classical
  let P := fun v : Finset β => Fintype.piFinset (fun _ : Fin n => v)
  have pc (v : Finset β) : size (P v) = size v ^ n := by simp [P, size]
  let B := (s ×ˢ s).filter fun z => size (U z.1 ∩ U z.2) < b
  let D := fun w : Fin n → β => s.filter fun x => w ∈ P (U x)
  let E := fun w : Fin n → β => B.filter fun z => w ∈ P (U z.1 ∩ U z.2)
  have count {γ : Type} (v : Finset γ) (V : γ → Finset β)
      (hv : ∀ z ∈ v, V z ⊆ t) :
      ∑ w ∈ P t, size (v.filter fun z => w ∈ P (V z)) = ∑ z ∈ v, size (V z) ^ n := by
    simp only [size, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm]
    refine sum_congr rfl fun z hz => ?_
    have eq : (P t).filter (· ∈ P (V z)) = P (V z) := by
      ext w
      simp only [mem_filter, P, Fintype.mem_piFinset]
      exact and_iff_right_of_imp fun hw i => hv z hz (hw i)
    simpa only [size, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      using (congrArg size eq).trans (pc _)
  have hi : size s * a ^ n ≤ ∑ w ∈ P t, size (D w) := by
    rw [show (∑ w ∈ P t, size (D w)) = _ from count s U hu]
    simpa [size] using sum_le_sum (s := s) fun x hx => pow_le_pow_left₀ ha (hl x hx) n
  have lo : ∑ w ∈ P t, size (E w) ≤ size s * size s * b ^ n := by
    have sub : B ⊆ s ×ˢ s := filter_subset _ _
    rw [show (∑ w ∈ P t, size (E w)) = _ from count B
      (fun z => U z.1 ∩ U z.2) fun z hz =>
        inter_subset_left.trans (hu _ (mem_product.mp (sub hz)).1)]
    calc
      _ ≤ ∑ _z ∈ B, b ^ n := sum_le_sum fun z hz =>
        pow_le_pow_left₀ (Nat.cast_nonneg _) (mem_filter.mp hz).2.le n
      _ = size B * b ^ n := by simp [size]
      _ ≤ _ := by rw [← szprod]; exact mul_le_mul_of_nonneg_right (mono sub) (by positivity)
  obtain ⟨w, _, hw⟩ : ∃ w ∈ P t, c + size (E w) < size (D w) := by
    by_contra! hn
    have hh := hi.trans (sum_le_sum hn)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← size, pc] at hh
    linarith
  refine ⟨D w \ (E w).image Prod.fst, (sdiff_subset.trans (filter_subset _ _)), ?_, ?_⟩
  · have hh := card_le_card_sdiff_add_card (s := D w) (t := (E w).image Prod.fst)
    have hh' := hh.trans (Nat.add_le_add_left (card_image_le) _)
    have hhR : size (D w) ≤ size (D w \ (E w).image Prod.fst) + size (E w) := by
      unfold size
      exact_mod_cast hh'
    unfold size at hw hhR ⊢
    linarith
  · intro x hx y hy
    obtain ⟨hx, he⟩ := mem_sdiff.mp hx
    obtain ⟨hx, hux⟩ := mem_filter.mp hx
    obtain ⟨hy, huy⟩ := mem_filter.mp (mem_sdiff.mp hy).1
    by_contra! bad
    exact he (mem_image.mpr ⟨(x, y), mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, bad⟩, Fintype.mem_piFinset.mpr fun i =>
        mem_inter.mpr ⟨Fintype.mem_piFinset.mp hux i, Fintype.mem_piFinset.mp huy i⟩⟩, rfl⟩)

private lemma sn {α : Type} (s : Finset α) : 0 ≤ size s := Nat.cast_nonneg _

private lemma simg {α β : Type} [DecidableEq β] (f : α → β) (s : Finset α) :
    size (s.image f) ≤ size s := Nat.cast_le.mpr card_image_le

private lemma si {α β : Type} [DecidableEq β] (f : α → β) (s : Finset α)
    (h : Function.Injective f) : size (s.image f) = size s :=
  congrArg Nat.cast (card_image_of_injective s h)

variable {G : Type} [Group G] [DecidableEq G]

private lemma extend (D P T : Finset G) (b : ℝ)
    (h : ∀ g ∈ P, b ≤ size (D ∩ D.image (g * ·))) :
    size (T * P * D) * b ≤ size (T * D) * size (D⁻¹ * D) := by
  classical
  let V := fun z : G => ((T * D) ×ˢ (D⁻¹ * D)).filter fun u => u.1 * u.2 = z
  rw [← szprod]
  refine pack _ _ V _ (fun _ _ => filter_subset _ _) ?_ ?_
  · intro z hz
    obtain ⟨u, hu, d, hd, rfl⟩ := mem_mul.mp hz
    obtain ⟨t, ht, g, hg, rfl⟩ := mem_mul.mp hu
    refine (h g hg).trans (inject (fun x => (t * x, (g⁻¹ * x)⁻¹ * d)) ?_ ?_)
    · intro x hx
      obtain ⟨hx, hx'⟩ := mem_inter.mp hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      simp only [inv_mul_cancel_left]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mul_mem_mul ht hx,
        mul_mem_mul (mem_inv.mpr (by simpa using hy)) hd⟩, by simp [mul_assoc]⟩
    · exact fun _ _ _ _ he => mul_left_cancel (congrArg Prod.fst he)
  · exact fun _ _ _ _ _ h₁ h₂ => (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2

private lemma iterateBound (D P : Finset G) (b L : ℝ) (hb : 0 < b) (hL : 0 ≤ L)
    (h : ∀ g ∈ P, b ≤ size (D ∩ D.image (g * ·))) (hq : size (D⁻¹ * D) ≤ L * b)
    (hd : D.Nonempty) (n : ℕ) : size (P ^ n) ≤ size D * L ^ n := by
  have main : size (P ^ n * D) ≤ size D * L ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← mul_assoc]
      apply le_of_mul_le_mul_right _ hb
      refine (extend D P _ b h).trans ?_
      rw [mul_assoc]
      exact mul_le_mul ih hq (sn _) (mul_nonneg (sn _) (pow_nonneg hL _))
  obtain ⟨d, hd⟩ := hd
  exact le_trans (inject (· * d) (fun _ hx => mul_mem_mul hx hd)
    (fun _ _ _ _ e => mul_right_cancel e)) main

private structure Aff (F : Type) [Field F] where
  m : Fˣ
  v : F
  deriving DecidableEq

variable {F : Type} [Field F]

private lemma ae {x y : Aff F} (h : (x.m : F) = y.m) (k : x.v = y.v) : x = y := by
  cases x
  cases y
  congr
  · exact Units.ext h

private instance {K : Type} [Field K] : Group (Aff K) where
  mul x y := ⟨x.m * y.m, x.m * y.v + x.v⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.m⁻¹, -(↑x.m⁻¹ : K) * x.v⟩
  mul_assoc x y z := by
    apply ae
    · exact congrArg Units.val (mul_assoc x.m y.m z.m)
    · change (↑(x.m * y.m) : K) * z.v + (x.m * y.v + x.v) =
        (x.m : K) * (y.m * z.v + y.v) + x.v
      rw [Units.val_mul]
      ring
  one_mul x := by
    apply ae
    · exact congrArg Units.val (one_mul x.m)
    · change (↑(1 : Kˣ) : K) * x.v + 0 = x.v
      simp
  mul_one x := by
    apply ae
    · exact congrArg Units.val (mul_one x.m)
    · change (x.m : K) * 0 + x.v = x.v
      simp
  inv_mul_cancel x := by
    apply ae
    · exact congrArg Units.val (inv_mul_cancel x.m)
    · change (↑x.m⁻¹ : K) * x.v + -(↑x.m⁻¹ : K) * x.v = 0
      ring

private def act (g : Aff F) (x : F) := (g.m : F) * x + g.v

private lemma acti (g : Aff F) : Function.Injective (act g) :=
  fun _ _ h => mul_left_cancel₀ g.m.ne_zero (add_right_cancel h)

private lemma actmul (g h : Aff F) (x : F) : act (g * h) x = act g (act h x) := by
  change (↑(g.m * h.m) : F) * x + (g.m * h.v + g.v) = _
  unfold act
  rw [Units.val_mul]
  ring

private lemma cancelAct (g : Aff F) (x : F) : act g⁻¹ (act g x) = x := by
  rw [← actmul, inv_mul_cancel]
  change (↑(1 : Fˣ) : F) * x + 0 = x
  simp

private lemma twoPoints {g h : Aff F} {x y : F} (hne : x ≠ y)
    (hx : act g x = act h x) (hy : act g y = act h y) : g = h := by
  unfold act at hx hy
  have hm : (g.m : F) = h.m := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hx - hy
  rw [hm] at hx
  exact ae hm (add_left_cancel hx)

variable [DecidableEq F]

private def good (S : Finset F) (g : Aff F) := S.filter fun x => act g x ∈ S

private lemma rich (S : Finset F) (D : Finset (Aff F)) (b : ℝ) (hb : 2 ≤ b)
    (h : ∀ g ∈ D, ∀ k ∈ D, b ≤ size (good S g⁻¹ ∩ good S k⁻¹)) :
    size (D⁻¹ * D) * (b * (b / 2)) ≤ (size S * size S) * (size S * size S) := by
  let V := fun g : Aff F => ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun z =>
    z.1.1 ≠ z.1.2 ∧ act g z.1.1 = z.2.1 ∧ act g z.1.2 = z.2.2
  rw [← szprod, ← szprod]
  refine pack _ _ V _ (fun _ _ => filter_subset _ _) ?_ ?_
  · intro z hz
    obtain ⟨g, hg, k, hk, rfl⟩ := mem_mul.mp hz
    have hg' : g⁻¹ ∈ D := by simpa using hg
    let U := good S g ∩ good S k⁻¹
    have hu : b ≤ size U := by simpa only [inv_inv] using h g⁻¹ hg' k hk
    let W := fun x : F => (U.erase x).image fun y =>
      ((act k⁻¹ x, act k⁻¹ y), (act g x, act g y))
    refine (mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ b / 2)).trans
      (pack U _ W _ ?_ ?_ ?_)
    · intro x hx w hw
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
      obtain ⟨hyx, hy⟩ := mem_erase.mp hy
      have info (a : F) (ha : a ∈ U) : act k⁻¹ a ∈ S ∧ act g a ∈ S :=
        ⟨(mem_filter.mp (mem_inter.mp ha).2).2, (mem_filter.mp (mem_inter.mp ha).1).2⟩
      have eq (a : F) : act (g * k) (act k⁻¹ a) = act g a := by
        rw [actmul, ← actmul k, mul_inv_cancel]
        simp [act, show (1 : Aff F).m = 1 from rfl, show (1 : Aff F).v = 0 from rfl]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨(info x hx).1, (info y hy).1⟩,
        mem_product.mpr ⟨(info x hx).2, (info y hy).2⟩⟩, (acti _).ne hyx.symm, eq x, eq y⟩
    · intro x hx
      unfold W
      rw [si _ _ (fun _ _ e => acti g (congrArg (fun z => z.2.2) e))]
      have he : ((U.erase x).card : ℝ) + 1 = U.card := by exact_mod_cast card_erase_add_one hx
      unfold size at hu ⊢
      linarith
    · intro x _ y _ z hx hy
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      obtain ⟨d, _, e⟩ := mem_image.mp hy
      exact acti g (congrArg (fun z => z.2.1) e.symm)
  · intro x _ y _ z hx hy
    obtain ⟨hne, ha, hb'⟩ := (mem_filter.mp hx).2
    obtain ⟨_, hc, hd⟩ := (mem_filter.mp hy).2
    exact twoPoints hne (ha.trans hc.symm) (hb'.trans hd.symm)


omit [Field F] in
private lemma collisions {α : Type} (s : Finset α) (f : α → F) :
    size s ^ 2 ≤ size (s.image f) *
      size ((s ×ˢ s).filter fun z => f z.1 = f z.2) := by
  classical
  let V := fun x => s.filter fun y => f y = x
  let T := s.image f
  have hc : size s = ∑ x ∈ T, size (V x) := by
    unfold size V
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := f) (s := s)
      (t := T) (fun _ hx => mem_image_of_mem f hx)]
  calc
    _ = (∑ x ∈ T, size (V x)) ^ 2 := congrArg (· ^ 2) hc
    _ ≤ size T * ∑ x ∈ T, size (V x) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sn T)
      let W := fun x => V x ×ˢ V x
      have hd : (T : Set F).PairwiseDisjoint W := by
        intro x _ y _ hxy
        exact disjoint_left.mpr fun z hx hy => hxy
          ((mem_filter.mp (mem_product.mp hx).1).2.symm.trans
            (mem_filter.mp (mem_product.mp hy).1).2)
      have he : ∑ x ∈ T, size (V x) ^ 2 = size (T.biUnion W) := by
        simp [size, card_biUnion hd, W, sq]
      rw [he]
      apply mono
      intro z hz
      obtain ⟨x, _, h⟩ := mem_biUnion.mp hz
      obtain ⟨ha, hb⟩ := mem_product.mp h
      obtain ⟨ha, hx⟩ := mem_filter.mp ha
      obtain ⟨hb, hy⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hx.trans hy.symm⟩

private def proj (r : F) (z : F × F) := z.1 + r * z.2

variable {p : ℕ} [Fact p.Prime]

private lemma projection (X : Finset (ZMod p × ZMod p)) (L : ℝ)
    (hl : 0 ≤ L) (hx : 2 * L < size X) (hp : 2 * L < p) :
    ∃ r : ZMod p, L < size (X.image (proj r)) := by
  let U := fun r : ZMod p => (X ×ˢ X).filter fun z =>
    proj r z.1 = proj r z.2 ∧ z.1 ≠ z.2
  have hpos : (0 : ℝ) < p := by linarith
  obtain ⟨r, hr⟩ : ∃ r, size (U r) ≤ size X * size X / p := by
    by_contra! hn
    obtain ⟨a, _, ha⟩ := exists_min_image (univ : Finset (ZMod p)) (fun r => size (U r))
      univ_nonempty
    have h := pack univ (X ×ˢ X) U (size (U a)) (fun _ _ => filter_subset _ _) ha
    have hd : ∀ x ∈ (univ : Finset (ZMod p)), ∀ y ∈ (univ : Finset (ZMod p)),
        ∀ z ∈ U x, z ∈ U y → x = y := by
      intro x _ y _ z hz hz'
      obtain ⟨he, hne⟩ := (mem_filter.mp hz).2
      have he' := (mem_filter.mp hz').2.1
      unfold proj at he he'
      have h₂ : z.1.2 ≠ z.2.2 := by
        intro hh
        rw [hh] at he
        exact hne (Prod.ext (add_right_cancel he) hh)
      apply mul_right_cancel₀ (sub_ne_zero.mpr h₂)
      linear_combination he - he'
    have hh := h hd
    rw [szprod, show size (univ : Finset (ZMod p)) = p by simp [size, ZMod.card]] at hh
    exact (not_lt.mpr hh) ((div_lt_iff₀' hpos).mp (hn a))
  refine ⟨r, ?_⟩
  by_contra! hn
  have sub : ((X ×ˢ X).filter fun z => proj r z.1 = proj r z.2) ⊆
      U r ∪ X.image (fun x => (x, x)) := by
    intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    by_cases h : z.1 = z.2
    · exact mem_union_right _ (mem_image.mpr ⟨_, (mem_product.mp hz).1, Prod.ext rfl h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hz, he, h⟩)
  have hU : size (U r ∪ X.image (fun x => (x, x))) ≤ size (U r) + size X := by
    unfold size
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have h := (collisions X (proj r)).trans
    (mul_le_mul hn ((mono sub).trans hU) (sn _) hl)
  have h₁ := mul_lt_mul_of_pos_right hx (by linarith : 0 < size X)
  have h₂ := mul_lt_mul_of_pos_right hp (show 0 < size X * size X / p by
    have : 0 < size X := by linarith
    positivity)
  rw [mul_div_cancel₀ _ hpos.ne'] at h₂
  nlinarith [mul_le_mul_of_nonneg_left hr hl]


private lemma pivot (M : Finset (ZMod p)) (L : ℝ) (hl : 0 ≤ L) (hm : 1 < size M)
    (hx : 2 * L < size M * size M) (hp : 2 * L < p) :
    ∃ r a b c d : ZMod p, a ∈ M ∧ b ∈ M ∧ c ∈ M ∧ d ∈ M ∧ c ≠ d ∧
      (c - d) * r = a - b + (c - d) ∧ L < size ((M ×ˢ M).image (proj r)) := by
  let X := M ×ˢ M
  obtain ⟨r, hr⟩ := projection X L hl (by rwa [show size X = _ from szprod M M]) hp
  have ex : ∃ n : ℕ, L < size (X.image (proj (n : ZMod p))) :=
    ⟨r.val, by rwa [ZMod.natCast_zmod_val]⟩
  have h := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero =>
    rw [he, Nat.cast_zero] at h
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (show 1 < M.card by
      unfold size at hm
      exact_mod_cast hm)
    exact ⟨0, y, x, x, y, hy, hx, hx, hy, ne, by ring, h⟩
  | succ n =>
    rw [he, Nat.cast_succ] at h
    have hn : size (X.image (proj (n : ZMod p))) ≤ L :=
      le_of_not_gt (Nat.find_min ex (by omega : n < Nat.find ex))
    have bad : ¬ Set.InjOn (proj (n : ZMod p)) X := by
      intro hi
      have hc : size (X.image (proj (n : ZMod p))) = size X := congrArg Nat.cast
        (card_image_of_injOn hi)
      rw [hc, show size X = _ from szprod M M] at hn
      linarith
    unfold Set.InjOn at bad
    push Not at bad
    obtain ⟨x, hx, y, hy, eq, ne⟩ := bad
    obtain ⟨h₁, h₂⟩ := mem_product.mp hx
    obtain ⟨h₃, h₄⟩ := mem_product.mp hy
    unfold proj at eq
    refine ⟨_, _, _, _, _, h₃, h₁, h₂, h₄, ?_, ?_, h⟩
    · intro e
      rw [e] at eq
      exact ne (Prod.ext (add_right_cancel eq) e)
    · linear_combination eq

private def slope (g : Aff F) : F := g.m

private def trn (x : F) : Aff F := ⟨1, x⟩

omit [DecidableEq F] in
private lemma smulAff (g h : Aff F) : slope (g * h) = slope g * slope h :=
  Units.val_mul _ _

omit [DecidableEq F] in
private lemma vmul (g h : Aff F) : (g * h).v = slope g * h.v + g.v := rfl

omit [DecidableEq F] in
private lemma trnadd (x y : F) : trn (x + y) = trn x * trn y := by
  apply ae
  · exact congrArg Units.val (one_mul (1 : Fˣ)).symm
  · rw [vmul]
    simp [trn, slope, add_comm]

omit [DecidableEq F] in
private lemma conjTrn (g : Aff F) (x : F) :
    trn (slope g * x) = g * trn x * g⁻¹ := by
  rw [eq_comm, mul_inv_eq_iff_eq_mul]
  apply ae
  · change slope (g * trn x) = slope (trn (slope g * x) * g)
    simp [smulAff, show slope (trn x) = 1 by simp [slope, trn],
      show slope (trn (slope g * x)) = 1 by simp [slope, trn]]
  · rw [vmul, vmul]
    simp [slope, trn, add_comm]

private lemma word {P : Finset G} {g h : G} {m n : ℕ} (hg : g ∈ P ^ m) (hh : h ∈ P ^ n) :
    g * h ∈ P ^ (m + n) := by rw [pow_add]; exact mul_mem_mul hg hh

private lemma singleWord {P : Finset G} {g : G} (h : g ∈ P) : g ∈ P ^ 1 := by simpa

private lemma translated {P : Finset (Aff F)} (hs : ∀ g ∈ P, g⁻¹ ∈ P)
    {t : F} (ht : trn t ∈ P ^ 4) {a b : F} (ha : a ∈ P.image slope)
    (hb : b ∈ P.image slope) : trn (a * b * t) ∈ P ^ 8 := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  rw [mul_assoc, conjTrn, conjTrn]
  exact word (word (singleWord hx)
    (word (word (singleWord hy) ht) (singleWord (hs _ hy)))) (singleWord (hs _ hx))

private lemma trnsub {P : Finset (Aff F)} {x y : F} {m n : ℕ}
    (hx : trn x ∈ P ^ m) (hy : trn (-y) ∈ P ^ n) : trn (x - y) ∈ P ^ (m + n) := by
  rw [sub_eq_add_neg, trnadd]
  exact word hx hy

set_option maxRecDepth 8000 in
-- Elaborating pointwise powers of finsets reduces deeply nested products.
private lemma spread {P : Finset (Aff F)} (hs : ∀ g ∈ P, g⁻¹ ∈ P)
    {t : F} (ht : trn t ∈ P ^ 4) (ht' : trn (-t) ∈ P ^ 4)
    {a b c d x y r : F} (ha : a ∈ P.image slope) (hb : b ∈ P.image slope)
    (hc : c ∈ P.image slope) (hd : d ∈ P.image slope)
    (hx : x ∈ P.image slope) (hy : y ∈ P.image slope)
    (he : (c - d) * r = a - b + (c - d)) :
    trn ((c - d) * (x + r * y) * t) ∈ P ^ 48 := by
  have diff {i j k : F} (hi : i ∈ P.image slope) (hj : j ∈ P.image slope)
      (hk : k ∈ P.image slope) : trn ((i - j) * k * t) ∈ P ^ 16 := by
    rw [sub_mul, sub_mul]
    exact trnsub (translated hs ht hi hk) (by rw [← mul_neg]; exact translated hs ht' hj hk)
  rw [mul_add, ← mul_assoc (c - d) r, he, add_mul, add_mul, add_mul, trnadd, trnadd]
  have hw := word (P := P) (m := 16) (n := 32) (diff hc hd hx)
    (word (P := P) (m := 16) (n := 16) (diff ha hb hy) (diff hc hd hy))
  exact hw


private lemma commTrn {P : Finset (Aff F)} (hs : ∀ g ∈ P, g⁻¹ ∈ P)
    {g h : Aff F} (hg : g ∈ P) (hh : h ∈ P) :
    trn ((g * h).v - (h * g).v) ∈ P ^ 4 := by
  have eq : trn ((g * h).v - (h * g).v) = (g * h) * (h * g)⁻¹ := by
    rw [eq_comm, mul_inv_eq_iff_eq_mul]
    apply ae
    · change slope (g * h) = slope (trn _ * (h * g))
      rw [smulAff, smulAff, smulAff]
      simp [slope, trn, mul_comm]
    · rw [vmul (trn _)]
      simp [slope, trn]
  rw [eq, mul_inv_rev]
  exact word (word (singleWord hg) (singleWord hh))
    (word (singleWord (hs _ hg)) (singleWord (hs _ hh)))

set_option maxRecDepth 8000 in
-- Elaborating pointwise powers of finsets reduces deeply nested products.
private lemma grow (P : Finset (Aff (ZMod p))) (hs : ∀ g ∈ P, g⁻¹ ∈ P)
    (hn : ∃ g ∈ P, ∃ h ∈ P, g * h ≠ h * g) (L : ℝ) (hl : 0 ≤ L)
    (hm : 1 < size (P.image slope)) (hx : 2 * L < size (P.image slope) * size (P.image slope))
    (hp : 2 * L < p) : size (P.image slope) * L ≤ size (P ^ 49) := by
  obtain ⟨g, hg, h, hh, hne⟩ := hn
  let t := (g * h).v - (h * g).v
  have ht : t ≠ 0 := by
    intro he
    apply hne
    refine ae ?_ (sub_eq_zero.mp he)
    change slope (g * h) = slope (h * g)
    rw [smulAff, smulAff, mul_comm]
  have ht' : trn (-t) ∈ P ^ 4 := by
    rw [show -t = (h * g).v - (g * h).v by unfold t; ring]
    exact commTrn hs hh hg
  let M := P.image slope
  obtain ⟨r, a, b, c, d, ha, hb, hc, hd, ne, he, hi⟩ := pivot M L hl hm hx hp
  let Y := (M ×ˢ M).image (proj r)
  let f := fun y => trn ((c - d) * y * t)
  have hf : Function.Injective f := by
    intro x y eq
    exact mul_left_cancel₀ (sub_ne_zero.mpr ne)
      (mul_right_cancel₀ ht (congrArg Aff.v eq))
  have sub : ∀ y ∈ Y, f y ∈ P ^ 48 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact spread hs (commTrn hs hg hh) ht' ha hb hc hd
      (mem_product.mp hz).1 (mem_product.mp hz).2 he
  let V := fun m => (P ^ 49).filter fun z => slope z = m
  refine pack M _ V _ (fun _ _ => filter_subset _ _) ?_ ?_
  · intro m hm'
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hm'
    refine hi.le.trans (inject (fun y => f y * x) ?_
      (fun _ _ _ _ e => hf (mul_right_cancel e)))
    intro y hy
    exact mem_filter.mpr ⟨word (P := P) (m := 48) (n := 1) (sub y hy) (singleWord hx'),
      by rw [smulAff]; simp [f, slope, trn]⟩
  exact fun _ _ _ _ _ hx' hy => (mem_filter.mp hx').2.symm.trans (mem_filter.mp hy).2


private def line (z : Fˣ × Fˣ) : Aff F :=
  ⟨z.1 / z.2, (z.1 : F) ^ 2 - z.1 * z.2⟩

private def pairs (U : Finset Fˣ) := (U ×ˢ U).filter fun z => z.1 ≠ z.2

omit [DecidableEq F] in
private lemma lineEval (a b : Fˣ) (x : F) :
    act (line (a, b)) ((b : F) ^ 2 + b * x) = (a : F) ^ 2 + a * x := by
  simp [act, line]
  field_simp
  ring

omit [DecidableEq F] in
private lemma fiber (a b c d : Fˣ) (hab : a ≠ b) (he : line (a, b) = line (c, d)) :
    (c, d) = (a, b) ∨ (c, d) = (-a, -b) := by
  have hm : (a : F) / b = (c : F) / d := by simpa [slope, line] using congrArg slope he
  have hv : (a : F) ^ 2 - a * b = (c : F) ^ 2 - c * d := congrArg Aff.v he
  have eq := (div_eq_div_iff b.ne_zero d.ne_zero).mp hm
  have hn : (a : F) ≠ b := fun e => hab (Units.ext e)
  have sq : (a : F) ^ 2 = (c : F) ^ 2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination (a : F) * hv - (c : F) * eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
  · rw [e] at eq
    exact Or.inl (Prod.ext (Units.ext e.symm) (Units.ext (mul_left_cancel₀ c.ne_zero eq)))
  · rw [e, neg_mul, ← mul_neg] at eq
    have hh := mul_left_cancel₀ c.ne_zero eq
    right
    apply Prod.ext <;> apply Units.ext
    · simp [e]
    · simpa using (neg_eq_iff_eq_neg.mp hh)

private lemma lineSize (U : Finset Fˣ) :
    size U * size U ≤ 2 * size ((pairs U).image line) + size U := by
  have bd := card_le_mul_card_image (f := line) (pairs U) 2 (by
    intro g hg
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hg
    refine le_trans (card_le_card (t := {(a,b), (-a,-b)}) ?_) (by
      simpa using card_insert_le (a,b) {(-a,-b)})
    rintro ⟨c,d⟩ hz
    simpa only [mem_insert, mem_singleton] using
      fiber a b c d (mem_filter.mp hab).2 (mem_filter.mp hz).2.symm)
  have sub : U ×ˢ U ⊆ pairs U ∪ U.image (fun a => (a, a)) := by
    rintro ⟨a,b⟩ h
    by_cases e : a = b
    · exact mem_union_right _ (mem_image.mpr ⟨_, (mem_product.mp h).1, Prod.ext rfl e⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨h, e⟩)
  rw [← szprod]
  unfold size
  exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add bd card_image_le))

private lemma fixedBound (U : Finset Fˣ) (E : Finset (Aff F))
    (hE : E ⊆ (pairs U).image line) (x y : F) (h : ∀ g ∈ E, act g x = y) :
    size E ≤ 2 * size U := by
  let V := (pairs U).filter fun z => line z ∈ E
  have sub : E ⊆ V.image line := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp (hE hz)
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨hw, hz⟩, rfl⟩
  refine (mono sub).trans ((simg _ _).trans ?_)
  have bd : V.card ≤ 2 * U.card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.snd)
      (fun _ hz => (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2)
    intro b _
    let W := V.filter fun z => z.2 = b
    let u := (x - (b : F) ^ 2) / b
    have eq (a : Fˣ) (ha : (a,b) ∈ W) : (a : F) ^ 2 + a * u = y := by
      have hx : (b : F) ^ 2 + b * u = x := by
        unfold u
        rw [mul_div_cancel₀ _ b.ne_zero]
        ring
      rw [← lineEval a b, hx]
      exact h _ (mem_filter.mp (mem_filter.mp ha).1).2
    rcases W.eq_empty_or_nonempty with he | ⟨⟨a,d⟩, ha⟩
    · change W.card ≤ 2
      simp [he]
    have hd : d = b := (mem_filter.mp ha).2
    subst d
    let f := fun z : Fˣ × Fˣ => (z.1 : F)
    have hi : Set.InjOn f W := by
      intro z hz w hw e
      exact Prod.ext (Units.ext e) ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    change W.card ≤ 2
    rw [← card_image_of_injOn hi]
    refine le_trans (card_le_card (t := {(a : F), -a - u}) ?_) (by
      simpa using card_insert_le (a : F) {-a - u})
    intro z hz
    obtain ⟨⟨c,d⟩, hc, rfl⟩ := mem_image.mp hz
    have hd : d = b := (mem_filter.mp hc).2
    subst d
    have hh : ((c : F) - a) * (c - (-a - u) : F) = 0 := by
      linear_combination eq c hc - eq a ha
    simpa [f, mul_eq_zero, sub_eq_zero] using hh
  unfold size
  exact_mod_cast bd


private lemma sePos {α : Type} {s : Finset α} (h : 0 < size s) : s.Nonempty :=
  card_pos.mp (Nat.cast_pos.mp h)

private lemma slopes (U : Finset Fˣ) (E : Finset (Aff F)) (he : E ⊆ (pairs U).image line)
    (hpos : E.Nonempty) : size E ≤ size ((E * E⁻¹).image slope) * size U := by
  obtain ⟨k, hk⟩ := hpos
  let V := (pairs U).filter fun z => line z ∈ E
  have sub : E ⊆ V.image line := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp (he hz)
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨hw, hz⟩, rfl⟩
  rw [← szprod]
  refine (mono sub).trans ((simg _ _).trans (inject
    (fun z => (slope (line z * k⁻¹), z.2)) ?_ ?_))
  · intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ (mul_mem_mul h (by simpa using hk)),
      (mem_product.mp (mem_filter.mp hz).1).2⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ eq
    have e : b = d := congrArg Prod.snd eq
    subst d
    have hm : slope (line (a,b) * k⁻¹) = slope (line (c,b) * k⁻¹) := congrArg Prod.fst eq
    rw [smulAff, smulAff] at hm
    have hs := mul_right_cancel₀ (k⁻¹).m.ne_zero hm
    have hd : a / b = c / b := Units.ext hs
    exact Prod.ext (div_left_inj.mp hd) rfl

private lemma noncomm (U : Finset Fˣ) (E : Finset (Aff F)) (he : E ⊆ (pairs U).image line)
    (hl : 2 * size U < size E) (hm : 1 < size ((E * E⁻¹).image slope)) :
    ∃ g ∈ E * E⁻¹, ∃ h ∈ E * E⁻¹, g * h ≠ h * g := by
  by_contra! hn
  let P := E * E⁻¹
  obtain ⟨g, hg, hne⟩ : ∃ g ∈ P, slope g ≠ 1 := by
    by_contra! h
    have sub : P.image slope ⊆ {1} := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_singleton.mpr (h _ hx)
    exact hm.not_ge ((mono sub).trans (by simp [size]))
  let y := g.v / (1 - slope g)
  have uniq (z : F) : act g z = z ↔ z = y := by
    rw [show y = g.v / (1 - slope g) from rfl, eq_div_iff (sub_ne_zero.mpr hne.symm)]
    change slope g * z + g.v = z ↔ _
    constructor
    · intro h
      linear_combination -h
    · intro h
      linear_combination -h
  have hy := (uniq y).mpr rfl
  obtain ⟨k, hk⟩ := sePos (show 0 < size E by linarith [sn U])
  apply hl.not_ge
  apply fixedBound U E he (act k⁻¹ y) y
  intro x hx
  rw [← actmul]
  apply (uniq _).mp
  rw [← actmul, hn g hg _ (mul_mem_mul hx (by simpa using hk)), actmul, hy]

private lemma popular (D E : Finset G) (b : ℝ)
    (he : ∀ x ∈ E, ∀ y ∈ E, b ≤ size (D.image (x⁻¹ * ·) ∩ D.image (y⁻¹ * ·))) :
    ∀ g ∈ E * E⁻¹, b ≤ size (D ∩ D.image (g * ·)) := by
  intro g hg
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hg
  have hy' : y⁻¹ ∈ E := by simpa using hy
  refine (he x hx _ hy').trans (inject (x * ·) ?_ (fun _ _ _ _ h => mul_left_cancel h))
  intro z hz
  obtain ⟨hx, hy⟩ := mem_inter.mp hz
  obtain ⟨a, ha, ea⟩ := mem_image.mp hx
  obtain ⟨c, hc, ec⟩ := mem_image.mp hy
  apply mem_inter.mpr
  constructor
  · rwa [← ea, mul_inv_cancel_left]
  · exact mem_image.mpr ⟨c, hc, by rw [← ec, inv_inv, mul_assoc]⟩


variable {K : ℝ}

private lemma gap (hk : 4 < K) {a b : ℕ} (h : a < b) : 2 * K ^ a < K ^ b := by
  have hk' : 0 < K := by linarith
  calc
    _ < K * K ^ a := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = K ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h

private lemma samplePow {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (U : α → Finset β) (n a b c l u v : ℕ) (hk : 4 < K)
    (hs : K ^ l ≤ size s) (hs' : size s ≤ K ^ u) (ht : size t ≤ K ^ v)
    (hu : ∀ x ∈ s, U x ⊆ t) (hl : ∀ x ∈ s, K ^ a ≤ size (U x))
    (h₁ : v * n + c < l + a * n) (h₂ : u + u + b * n < l + a * n) :
    ∃ d ⊆ s, K ^ c ≤ size d ∧ ∀ x ∈ d, ∀ y ∈ d, K ^ b ≤ size (U x ∩ U y) := by
  have hk' : 0 < K := by linarith
  apply sample s t U n (K ^ a) _ _ (by positivity) (by positivity) hu hl
  have h₃ : size t ^ n * K ^ c ≤ K ^ (v * n + c) := by
    rw [pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sn _) ht n) (by positivity)
  have h₄ : size s * size s * (K ^ b) ^ n ≤ K ^ (u + u + b * n) := by
    rw [pow_add, pow_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hs' hs' (sn _) (by positivity)) (by positivity)
  have h₅ : K ^ (l + a * n) ≤ size s * (K ^ a) ^ n := by
    rw [pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  linarith only [gap hk h₁, gap hk h₂, h₃, h₄, h₅]

-- All size estimates use a common base K with p = K^(2N).
local notation "N" => (1000000000000000000 : ℕ)
local notation "R" => (1000000000 : ℕ)

private lemma unitBounds (U : Finset Fˣ) (hk : 4 < K)
    (hl : K ^ (N - 2) ≤ size U) (hu : size U ≤ K ^ (N + 1)) :
    K ^ (2 * N - 6) ≤ size ((pairs U).image line) ∧
    size ((pairs U).image line) ≤ K ^ (2 * N + 2) := by
  have hk' : 0 < K := by linarith
  have h₁ := mul_self_le_mul_self (by positivity) hl
  have h₂ := mul_self_le_mul_self (sn U) hu
  rw [← pow_add] at h₁ h₂
  constructor
  · have g₁ := gap hk (show 2 * N - 6 < 2 * N - 5 by decide)
    have g₂ := gap hk (show N + 1 < 2 * N - 5 by decide)
    have g₃ := gap hk (show 2 * N - 5 < N - 2 + (N - 2) by decide)
    linarith only [g₁, g₂, g₃, lineSize U, hu, h₁, sn U]
  · refine (simg _ _).trans ((mono (show pairs U ⊆ U ×ˢ U from filter_subset _ _)).trans ?_)
    rw [szprod]
    exact h₂

private lemma firstStep (U : Finset Fˣ) (S : Finset F) (hk : 4 < K)
    (hl : K ^ (N - 2) ≤ size U) (hu : size U ≤ K ^ (N + 1)) (ht : size S ≤ K ^ (N + 1))
    (hr : ∀ g ∈ (pairs U).image line, K ^ (N - 1) ≤ size (good S g⁻¹)) :
    ∃ D ⊆ (pairs U).image line, K ^ (2 * N - 3 * R) ≤ size D ∧
      size (D⁻¹ * D) ≤ K ^ (2 * N + 10 * R) := by
  have hk' : 0 < K := by linarith
  obtain ⟨h₁, h₂⟩ := unitBounds U hk hl hu
  obtain ⟨D, hd, hd', hc⟩ := samplePow _ S (fun g => good S g⁻¹) R (N - 1) (N - 4 * R)
    (2 * N - 3 * R) _ _ _ hk h₁ h₂ ht (fun _ _ => filter_subset _ _) hr (by decide) (by decide)
  refine ⟨D, hd, hd', ?_⟩
  let b := K ^ (N - 4 * R)
  have hb : 2 ≤ b := by simpa [b] using (gap hk (show 0 < N - 4 * R by decide)).le
  have h := rich S D b hb hc
  have hs := mul_self_le_mul_self (sn S) ht
  have hh := h.trans (mul_self_le_mul_self (mul_nonneg (sn S) (sn S)) hs)
  apply le_of_mul_le_mul_right _ (show 0 < b * (b / 2) by unfold b; positivity)
  refine hh.trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm _ 2]
  unfold b
  simp only [← pow_add]
  exact (gap hk (by decide)).le


private lemma twoLt {x : ℝ} (h0 : 0 < x) (h : 2 * x < x) : False := by linarith

set_option maxRecDepth 8000 in
-- Elaborating pointwise powers of finsets reduces deeply nested products.
private lemma core (U : Finset (ZMod p)ˣ) (S : Finset (ZMod p)) (hk : 4 < K)
    (hp : (p : ℝ) = K ^ (2 * N))
    (hl : K ^ (N - 2) ≤ size U) (hu : size U ≤ K ^ (N + 1)) (ht : size S ≤ K ^ (N + 1))
    (hr : ∀ g ∈ (pairs U).image line, K ^ (N - 1) ≤ size (good S g⁻¹)) : False := by
  have hk' : 0 < K := by linarith
  obtain ⟨D, hD, hd, hq⟩ := firstStep U S hk hl hu ht hr
  have hDu : size D ≤ K ^ (2 * N + 2) := (mono hD).trans (unitBounds U hk hl hu).2
  obtain ⟨E, hE, he, hc⟩ := samplePow D (D⁻¹ * D) (fun x => D.image (x⁻¹ * ·)) 1000
    (2 * N - 3 * R) (2 * N - 3 * N / 1000) (2 * N - 20000 * R) (2 * N - 3 * R) (2 * N + 2)
    (2 * N + 10 * R) hk hd hDu hq
    (by
      intro x hx y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact mul_mem_mul (by simpa using hx) hz)
    (fun x _ => hd.trans (si (x⁻¹ * ·) D (mul_right_injective x⁻¹)).ge) (by decide) (by decide)
  have hpop := popular D E _ hc
  have hDne : D.Nonempty := sePos ((pow_pos hk' _).trans_le hd)
  have hup := iterateBound D (E * E⁻¹) _ (K ^ (2 * N + 10 * R - (2 * N - 3 * N / 1000)))
    (pow_pos hk' _) (pow_pos hk' _).le hpop
    (by rw [← pow_add, Nat.sub_add_cancel (by decide)]; exact hq) hDne 49
  have hEl : E ⊆ (pairs U).image line := hE.trans hD
  have hEne : E.Nonempty := sePos ((pow_pos hk' _).trans_le he)
  have hsl := slopes U E hEl hEne
  have hMl : K ^ (N - 20000 * R - 1) ≤ size ((E * E⁻¹).image slope) := by
    have h1 : K ^ (N - 20000 * R - 1) * K ^ (N + 1) ≤
        size ((E * E⁻¹).image slope) * K ^ (N + 1) := by
      rw [← pow_add, show N - 20000 * R - 1 + (N + 1) = 2 * N - 20000 * R by norm_num]
      exact he.trans (hsl.trans (mul_le_mul_of_nonneg_left hu (sn _)))
    exact le_of_mul_le_mul_right h1 (pow_pos hk' _)
  have hM1 : 1 < size ((E * E⁻¹).image slope) := by
    have h1 := gap hk (show 0 < N - 20000 * R - 1 by decide)
    rw [pow_zero, mul_one] at h1
    exact one_lt_two.trans (h1.trans_le hMl)
  have hn := noncomm U E hEl (by
    have h1 := gap hk (show N + 1 < 2 * N - 20000 * R by decide)
    exact ((mul_le_mul_of_nonneg_left hu zero_le_two).trans_lt h1).trans_le he) hM1
  have hs : ∀ g ∈ E * E⁻¹, g⁻¹ ∈ E * E⁻¹ := by
    intro g hg
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hg
    rw [mul_inv_rev]
    exact mul_mem_mul (by simpa using hy) (by simpa using hx)
  have hlow := grow (E * E⁻¹) hs hn
    (K ^ ((N - 20000 * R - 1) + (N - 20000 * R - 1) - 1)) (pow_pos hk' _).le hM1
    (by
      have h1 := gap hk (show (N - 20000 * R - 1) + (N - 20000 * R - 1) - 1 <
        (N - 20000 * R - 1) + (N - 20000 * R - 1) by decide)
      have h2 := mul_self_le_mul_self (pow_pos hk' _).le hMl
      rw [← pow_add] at h2
      exact h1.trans_le h2)
    (by rw [hp]; exact gap hk (by decide))
  have e1 := mul_le_mul_of_nonneg_right hMl
    (pow_pos hk' ((N - 20000 * R - 1) + (N - 20000 * R - 1) - 1)).le
  have e2 : size D * (K ^ (2 * N + 10 * R - (2 * N - 3 * N / 1000))) ^ 49 ≤
      K ^ (2 * N + 2 + (2 * N + 10 * R - (2 * N - 3 * N / 1000)) * 49) := by
    rw [pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_right hDu (by positivity)
  rw [← pow_add] at e1
  have e3 := gap hk (show 2 * N + 2 + (2 * N + 10 * R - (2 * N - 3 * N / 1000)) * 49 <
    (N - 20000 * R - 1) + ((N - 20000 * R - 1) + (N - 20000 * R - 1) - 1) by decide)
  exact twoLt (pow_pos hk' _) (e3.trans_le (e1.trans (hlow.trans (hup.trans e2))))

private lemma final (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℝ, 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime →
    p₀ ≤ p → ∀ A B : Finset (ZMod p),
      Real.sqrt p / C ≤ A.card → (A.card : ℝ) ≤ C * Real.sqrt p →
      Real.sqrt p / C ≤ B.card → (B.card : ℝ) ≤ C * Real.sqrt p →
      c * (p : ℝ) ^ ((1 : ℝ) / 2 + 1 / 2000000000000000000) ≤
        ((A ×ˢ B).image fun x => x.1 ^ 2 + x.1 * x.2).card := by
  refine ⟨1, one_pos, ⌈(max 5 C) ^ (2 * N)⌉₊ + 1, ?_⟩
  intro p hp hp₀ A B hA hA' hB _
  have := Fact.mk hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (p : ℝ) ^ ((1 : ℝ) / (2 * N)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ Real.rpow_nonneg hp0.le _
  have hqp : q ^ (2 * N) = (p : ℝ) := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  have hbig : max 5 C < q := by
    by_contra! h
    have h1 := pow_le_pow_left₀ hq0 h (2 * N)
    have h2 := Nat.le_ceil ((max 5 C) ^ (2 * N))
    have h3 : (⌈(max 5 C) ^ (2 * N)⌉₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp₀
    linarith
  have hk : 4 < q := by linarith [le_max_left 5 C]
  have hCq : C < q := lt_of_le_of_lt (le_max_right 5 C) hbig
  have hq1 : 0 < q := by linarith
  have hsq : Real.sqrt p = q ^ N := by
    rw [← hqp, pow_mul', Real.sqrt_sq (pow_nonneg hq0 _)]
  have hexp : (p : ℝ) ^ ((1 : ℝ) / 2 + 1 / 2000000000000000000) = q ^ (N + 1) := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    congr 1
    push_cast
    ring
  have hlow (s : Finset (ZMod p)) (h : Real.sqrt p / C ≤ s.card) : q ^ (N - 1) ≤ size s := by
    have h1 : q ^ N = q ^ (N - 1) * q := by rw [← pow_succ]
    have h2 : q ^ (N - 1) * C ≤ q ^ (N - 1) * q :=
      mul_le_mul_of_nonneg_left hCq.le (pow_nonneg hq0 _)
    rw [hsq, div_le_iff₀ (by linarith)] at h
    exact le_of_mul_le_mul_right (by unfold size; linarith) (by linarith : 0 < C)
  rw [one_mul, hexp]
  by_contra! hlt
  let U : Finset (ZMod p)ˣ := univ.filter fun u : (ZMod p)ˣ => (u : ZMod p) ∈ A
  let S := (A ×ˢ B).image fun x => x.1 ^ 2 + x.1 * x.2
  have hUimg : U.image (fun u : (ZMod p)ˣ => (u : ZMod p)) = A.erase 0 := by
    ext x
    simp only [U, mem_image, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.ne_zero, hu⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨Units.mk0 x hx, hx', rfl⟩
  have hUe : size U = size (A.erase 0) := by
    rw [← hUimg, si _ _ Units.val_injective]
  have hAe : size A ≤ size (A.erase 0) + 1 := by
    unfold size
    exact_mod_cast (card_le_card (insert_erase_subset 0 A)).trans (card_insert_le _ _)
  have hl : q ^ (N - 2) ≤ size U := by
    have h1 : q ^ (N - 1) = q ^ (N - 2) * q := by rw [← pow_succ]
    have h2 : 1 ≤ q ^ (N - 2) := one_le_pow₀ (by linarith)
    have h3 := hlow A hA
    nlinarith
  have hu : size U ≤ q ^ (N + 1) := by
    rw [hUe]
    refine (mono (erase_subset 0 A)).trans ?_
    rw [pow_succ', ← hsq]
    exact hA'.trans (mul_le_mul_of_nonneg_right hCq.le (Real.sqrt_nonneg _))
  have hBl := hlow B hB
  refine core U S hk hqp.symm hl hu hlt.le ?_
  intro g hg
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hg
  obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hab).1
  have ha' : (a : ZMod p) ∈ A := (mem_filter.mp ha).2
  have hb' : (b : ZMod p) ∈ A := (mem_filter.mp hb).2
  refine hBl.trans (inject (fun x => (a : ZMod p) ^ 2 + a * x) ?_ ?_)
  · intro x hx
    refine mem_filter.mpr ⟨mem_image.mpr ⟨((a : ZMod p), x), mem_product.mpr ⟨ha', hx⟩, rfl⟩, ?_⟩
    show act (line (a, b))⁻¹ ((a : ZMod p) ^ 2 + a * x) ∈ S
    rw [← lineEval a b x, cancelAct]
    exact mem_image.mpr ⟨((b : ZMod p), x), mem_product.mpr ⟨hb', hx⟩, rfl⟩
  · intro x _ y _ h
    exact mul_left_cancel₀ a.ne_zero (add_left_cancel h)

end Helpers

/--
**x² + xy is an explicit expander over prime fields.** Bourgain's expander property for
$f(x, y) = x^2 + xy$ holds: there is a real $\varepsilon > 0$ such that for every real $C \ge 1$
there are a real $c > 0$ and a natural number $p_0$ such that for every prime $p \ge p_0$ and all
sets $A, B \subseteq \mathbb{F}_p$ with $\sqrt{p}/C \le |A| \le C\sqrt{p}$ and
$\sqrt{p}/C \le |B| \le C\sqrt{p}$, the set
$f(A, B) = \{a^2 + ab : a \in A,\ b \in B\}$ has at least $c\, p^{1/2 + \varepsilon}$ elements.

Bourgain proved that $|f(A, B)| \gtrsim p^{\eta}$ for some $\eta > \delta$ whenever
$|A| \sim |B| \sim p^{\delta}$ with $0 < \delta < 1$ (as Shen recalls; $\delta = 1/2$ is the AIM
question). Stevens and de Zeeuw (Corollary 12) later gave an explicit exponent:
$|f(A, B)| \gg \min\{|A|^{1/2} |B|^{3/4}, |B|^2\}$ for $A \ne \{0\}$ and $|A|^2 |B| \ll p^2$,
which for $|A|, |B|$ between $p^{1/2}/C$ and $C p^{1/2}$ is $\gg_C p^{5/8}$, so
$\varepsilon = 1/8$ works for every $C$.

Source: AIM workshop Recent trends in additive
combinatorics (2004), problem list collected by E. Croot and V. F. Lev,
https://aimath.org/WWN/additivecomb/additivecomb.pdf, Problem 3.1 (J. Bourgain); resolution: J.
Bourgain, More on the sum-product phenomenon in prime fields and its applications, Int. J. Number
Theory 1 (2005), 1-32; explicit exponent: S. Stevens and F. de Zeeuw, An improved point-line
incidence bound over arbitrary fields, Bull. Lond. Math. Soc. 49 (2017), 842-858, arXiv:1609.06284;
C.-Y. Shen, On the sum product estimates and two variables expanders, Publ. Mat. 54 (2010), 149-157,
Shen, Section 1, recalling Bourgain: F(x, y) = x² + xy satisfies |F(A, B)| ≳ p^ε for some ε > δ
whenever |A| ∼ |B| ∼ p^δ, 0 < δ < 1 (δ = 1/2 is the AIM question); Stevens-de Zeeuw, Section 4 and
Corollary 12: for f(x, y) = x² + xy and finite A, B ⊂ F with A ≠ {0} (if char F = p > 0, assuming
|A|²|B| ≪ p²), |f(A, B)| ≫ min{|A|^{1/2}|B|^{3/4}, |B|²}; they recall Bourgain's theorem that |f(A,
B)| ≫ N^{1+δ} when |A| = |B| = N ≈ p^ε, https://doi.org/10.1112/blms.12077.
-/
public theorem bourgainExpanderSquarePlusProduct_holds : bourgainExpanderSquarePlusProduct :=
  ⟨1 / 2000000000000000000, by norm_num, final⟩

end MathlibExt.Combinatorics.BourgainExplicitExpanderAIMCombinatoricsProblem238Wanted
