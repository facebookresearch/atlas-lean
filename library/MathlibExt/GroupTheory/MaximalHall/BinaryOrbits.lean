/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Nonzero orbits in a binary space of order 32

For an irreducible subgroup of the linear group, consider a smallest nonzero orbit
among vectors and covectors. Its sum is fixed and hence zero. Each nonzero member
of the opposite space therefore has positive even weight on the orbit. Counting
incidences and pairs of incidences rules out an orbit of size at most 15.
-/

namespace MaximalHall
open Finset MulAction
local notation "F" => ZMod 2

-- Multiplicities of the seven possible positive even weights, in increasing order.
private theorem incompatible_moments (m a b c d e f g : ℕ) (hl : 1 ≤ m) (hu : m ≤ 15)
    (count : a + b + c + d + e + f + g = 31)
    (first : a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g = 8 * m)
    (second : a + 4 * b + 9 * c + 16 * d + 25 * e + 36 * f + 49 * g = 2 * m * (m + 1))
    (ha : a = 0 ∨ m ≤ a) (hb : b = 0 ∨ m ≤ b) (hc : c = 0 ∨ m ≤ c)
    (hd : d = 0 ∨ m ≤ d ∧ 8 ≤ m) (he : e = 0 ∨ m ≤ e ∧ 10 ≤ m)
    (hf : f = 0 ∨ m ≤ f ∧ 12 ≤ m) (hg : g = 0 ∨ m ≤ g ∧ 14 ≤ m) : False := by
  interval_cases m <;> norm_num at * <;> omega

private theorem weight_count {W : Type*} (B : Finset W) (m : ℕ) (w : W → ℕ)
    (h : B.card = 31) (h₁ : ∑ y ∈ B, w y = 16 * m) (h₂ : ∑ y ∈ B, (w y) ^ 2 = 8 * m * (m + 1))
    (hl : 1 ≤ m) (hu : m ≤ 15) (bounds : ∀ y ∈ B, 0 < w y ∧ w y ≤ m ∧ Even (w y))
    (fib : ∀ y ∈ B, m ≤ (B.filter fun z => w z = w y).card) : False := by
  let b (j : ℕ) := (B.filter fun y => w y = j).card
  have size (j) : b j = 0 ∨ m ≤ b j ∧ j ≤ m := by
    by_cases hj : b j = 0
    · exact Or.inl hj
    obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hj)
    obtain ⟨hyB, rfl⟩ := mem_filter.mp hy
    exact Or.inr ⟨fib y hyB, (bounds y hyB).2.1⟩
  let T : Finset ℕ := {2, 4, 6, 8, 10, 12, 14}
  have ht : ∀ y ∈ B, w y ∈ T := by
    intro y hy
    obtain ⟨hp, hle, ⟨k, hk⟩⟩ := bounds y hy
    simp [T]
    omega
  have regroup (f : ℕ → ℕ) : (∑ j ∈ T, b j * f j) = ∑ y ∈ B, f (w y) := by
    rw [← sum_fiberwise_of_maps_to ht (fun y => f (w y))]
    refine sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy => congrArg f (mem_filter.mp hy).2.symm
  have s₀ := regroup (fun _ => 1)
  have s₁ := (regroup id).trans h₁
  have s₂ := (regroup (· ^ 2)).trans h₂
  norm_num [T, h] at s₀ s₁ s₂
  apply incompatible_moments m (b 2) (b 4) (b 6) (b 8) (b 10) (b 12) (b 14) hl hu
  · omega
  · omega
  · rw [show 8 * m * (m + 1) = 4 * (2 * m * (m + 1)) by ring] at s₂
    omega
  · exact (size 2).imp_right And.left
  · exact (size 4).imp_right And.left
  · exact (size 6).imp_right And.left
  · exact size 8
  · exact size 10
  · exact size 12
  · exact size 14

private theorem incidence_moments {V W : Type*} [DecidableEq V]
    (A : Finset V) (B : Finset W) (u : V → W → ℕ)
    (single : ∀ x ∈ A, ∑ y ∈ B, u x y = 16)
    (joint : ∀ x ∈ A, ∀ z ∈ A, ∑ y ∈ B, u x y * u z y = if x = z then 16 else 8) :
    (∑ y ∈ B, ∑ x ∈ A, u x y) = 16 * A.card ∧
    (∑ y ∈ B, (∑ x ∈ A, u x y) ^ 2) = 8 * A.card * (A.card + 1) := by
  constructor
  · rw [sum_comm, sum_congr rfl single, sum_const, smul_eq_mul, mul_comm]
  · simp_rw [sq, sum_mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _x ∈ A, (8 + A.card * 8) := by
        refine sum_congr rfl fun x hx => ?_
        rw [sum_comm, sum_congr rfl (joint x hx)]
        simp_rw [show ∀ z : V, (if x = z then 16 else 8 : ℕ) = (if x = z then 8 else 0) + 8 by
          intro z; split <;> norm_num]
        rw [sum_add_distrib]
        simp [hx]
      _ = _ := by rw [sum_const, smul_eq_mul]; ring

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W]
  [Fintype W]

-- Translation by a point of value one interchanges the two fibers.
private theorem half (p : W →ₗ[F] F) (hc : Fintype.card W = 32) (v : W) (hv : p v = 1) :
    ∑ y, (p y).val = 16 := by
  have hs : (∑ y, (p (y + v)).val) = ∑ y, (p y).val :=
    Equiv.sum_comp (Equiv.addRight v) (fun y => (p y).val)
  have he : (∑ y, (p y).val) + ∑ y, (p (y + v)).val = 32 := by
    rw [← sum_add_distrib]
    simp_rw [map_add, hv, show ∀ a : F, a.val + (a + 1).val = 1 by decide]
    simp [hc]
  omega

omit [AddCommGroup W] [Module F W] in
private theorem joint_count (u v : W → F) (hu : ∑ y, (u y).val = 16)
    (hv : ∑ y, (v y).val = 16) (huv : ∑ y, (u y + v y).val = 16) :
    ∑ y, (u y).val * (v y).val = 8 := by
  have e : 2 * (∑ y, (u y).val * (v y).val) + ∑ y, (u y + v y).val =
      (∑ y, (u y).val) + ∑ y, (v y).val := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => (show ∀ a b : F,
      2 * (a.val * b.val) + (a + b).val = a.val + b.val by decide) _ _
  omega

variable (G : Type*) [Group G] [DistribMulAction G V] [DistribMulAction G W]

-- The hypothesis on evaluations expresses that every nonzero orbit spans.
private theorem large_orbit [Finite V] (p : V →ₗ[F] W →ₗ[F] F) (hc : Fintype.card W = 32)
    (pair : ∀ g : G, ∀ x y, p (g • x) (g • y) = p x y)
    (detect : ∀ x : V, x ≠ 0 → ∀ y : W, y ≠ 0 → ∃ g : G, p (g • x) y ≠ 0)
    (a : V) (ha : a ≠ 0)
    (least : ∀ y : W, y ≠ 0 → (orbit G a).ncard ≤ (orbit G y).ncard) :
    15 < (orbit G a).ncard := by
  classical
  let A := (Set.toFinite (orbit G a)).toFinset
  have cardA : A.card = (orbit G a).ncard := (Set.ncard_eq_toFinset_card _).symm
  have mem (x : V) : x ∈ A ↔ x ∈ orbit G a := Set.Finite.mem_toFinset _
  have nz (x) (hx : x ∈ A) : x ≠ 0 := by
    obtain ⟨g, rfl⟩ := (mem x).mp hx
    exact mt (smul_eq_zero_iff_eq g).mp ha
  have inv (g : G) (x) (hx : x ∈ A) : g • x ∈ A :=
    (mem _).mpr (mem_orbit_of_mem_orbit g ((mem _).mp hx))
  have sum_zero : ∑ x ∈ A, x = 0 := by
    by_contra hn
    have hi : Function.Injective (p (∑ x ∈ A, x)) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro y hy
      by_contra hne
      obtain ⟨g, hg⟩ := detect _ hn y hne
      have fix : g • ∑ x ∈ A, x = ∑ x ∈ A, x := by
        rw [smul_sum]
        refine sum_bij (fun x _ => g • x) (inv g) ?_ ?_ (fun _ _ => rfl)
        · exact fun _ _ _ _ h => (MulAction.toPerm g).injective h
        · exact fun b hb => ⟨g⁻¹ • b, inv _ _ hb, smul_inv_smul g b⟩
      rw [fix] at hg
      exact hg hy
    have hle := Fintype.card_le_of_injective _ hi
    simp [hc, ZMod.card] at hle
  let B := (univ : Finset W).erase 0
  let u (x : V) (y : W) := (p x y).val
  let w (y : W) := ∑ x ∈ A, u x y
  have hu (x : V) (hx : x ≠ 0) : ∑ y, u x y = 16 := by
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hy⟩ := exists_ne (0 : W)
    obtain ⟨g, hg⟩ := detect x hx y hy
    apply half (p x) hc (g⁻¹ • y)
    rw [← pair g, smul_inv_smul]
    exact (show ∀ t : F, t ≠ 0 → t = 1 by decide) _ hg
  have erase (f : W → ℕ) (hf : f 0 = 0) : ∑ y ∈ B, f y = ∑ y, f y := by
    simpa only [hf, add_zero] using sum_erase_add univ f (mem_univ (0 : W))
  have single (x) (hx : x ∈ A) : ∑ y ∈ B, u x y = 16 :=
    (erase (u x) (by simp [u])).trans (hu x (nz x hx))
  have joint (x) (hx : x ∈ A) (z) (hz : z ∈ A) :
      ∑ y ∈ B, u x y * u z y = if x = z then 16 else 8 := by
    split
    · subst z
      have e : ∀ t : F, t.val * t.val = t.val := by decide
      exact (sum_congr rfl fun y _ => e (p x y)).trans (single x hx)
    · rename_i hne
      have hsum : ∑ y, (p x y + p z y).val = 16 := by
        simpa [u, show ∀ s t : F, s - t = s + t by decide] using hu (x-z) (sub_ne_zero.mpr hne)
      exact (erase (fun y => u x y * u z y) (by simp [u])).trans
        (joint_count (p x) (p z) (hu x (nz x hx)) (hu z (nz z hz)) hsum)
  obtain ⟨s₁, s₂⟩ := incidence_moments A B u single joint
  by_contra! small
  apply weight_count B A.card w (by simp [B, hc]) s₁ s₂
    (card_pos.mpr ⟨a, (mem _).mpr (mem_orbit_self a)⟩) (cardA.trans_le small)
  · intro y hy
    obtain ⟨g, hg⟩ := detect a ha y (mem_erase.mp hy).1
    refine ⟨sum_pos' (fun _ _ => Nat.zero_le _) ⟨g • a, (mem _).mpr ⟨g, rfl⟩, ?_⟩, ?_, ?_⟩
    · exact (show ∀ t : F, t ≠ 0 → 0 < t.val by decide) _ hg
    · calc
        _ ≤ ∑ _x ∈ A, 1 := sum_le_sum fun x _ => (show ∀ t : F, t.val ≤ 1 by decide) (p x y)
        _ = _ := by simp
    · have e : (w y : F) = 0 := by
        simpa [w, u] using congrArg (fun x => p x y) sum_zero
      exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp e)
  · intro y hy
    have hn := (mem_erase.mp hy).1
    have sub : orbit G y ⊆ (↑(B.filter fun z => w z = w y) : Set W) := by
      rintro z ⟨g, rfl⟩
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨mt (smul_eq_zero_iff_eq g).mp hn, mem_univ _⟩, ?_⟩
      symm
      refine sum_bij (fun x _ => g • x) (inv g) ?_ ?_ ?_
      · exact fun _ _ _ _ h => (MulAction.toPerm g).injective h
      · exact fun b hb => ⟨g⁻¹ • b, inv _ _ hb, smul_inv_smul g b⟩
      · exact fun x _ => congrArg ZMod.val (pair g x y).symm
    exact cardA.trans_le ((least y hn).trans
      ((Set.ncard_le_ncard sub).trans_eq (Set.ncard_coe_finset _)))

/-- On a binary vector space with 32 elements, a subgroup of the general linear
group with no proper nonzero invariant subspace is transitive on nonzero vectors. -/
public theorem transitive_of_irreducible (H : Subgroup (V ≃ₗ[F] V)) (hc : Nat.card V = 32)
    (irr : ∀ S : Submodule F V, (∀ g : H, ∀ x ∈ S, g • x ∈ S) → S = ⊥ ∨ S = ⊤)
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) : ∃ g : H, g • x = y := by
  classical
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite V
  let e := (Module.Free.chooseBasis F V).toDualEquiv
  let := Fintype.ofEquiv V e.toEquiv
  have hV : Fintype.card V = 32 := by rwa [← Nat.card_eq_fintype_card]
  have hD : Fintype.card (Module.Dual F V) = 32 := (Fintype.card_congr e.toEquiv).symm.trans hV
  let dual : H →* (Module.Dual F V ≃ₗ[F] Module.Dual F V) :=
    { toFun := fun g => g.val.symm.dualMap
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl }
  let := DistribMulAction.compHom (Module.Dual F V) dual
  have pairing (g : H) (v : V) (f : Module.Dual F V) :
      (g • f) (g • v) = f v := by
    change f (g.val.symm (g.val v)) = f v
    rw [LinearEquiv.symm_apply_apply]
  have detect (v : V) (hv : v ≠ 0) (f : Module.Dual F V) (hf : f ≠ 0) :
      ∃ g : H, f (g • v) ≠ 0 := by
    let S := Submodule.span F (orbit H v)
    have stable (g : H) (u : V) (hu : u ∈ S) : g • u ∈ S := by
      have h : S.map g.val.toLinearMap ≤ S := by
        rw [Submodule.map_span]
        apply Submodule.span_mono
        rintro _ ⟨z, hz, rfl⟩
        exact mem_orbit_of_mem_orbit g hz
      exact h ⟨u, hu, rfl⟩
    have mem : v ∈ S := Submodule.subset_span (mem_orbit_self v)
    rcases irr S stable with h | h
    · exact (hv (by simpa [h] using mem)).elim
    by_contra! hzero
    have hle : S ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact hzero g
    exact hf (LinearMap.ker_eq_top.mp (top_unique (h ▸ hle)))
  -- A least vector orbit can be compared directly with each covector orbit.
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image {z : V | z ≠ 0}
    (fun z => (orbit H z).ncard) (Set.toFinite _) ⟨x, hx⟩
  have big : 15 < (orbit H a).ncard := by
    by_cases h : ∀ f : Module.Dual F V, f ≠ 0 → (orbit H a).ncard ≤ (orbit H f).ncard
    · exact large_orbit H (Module.Dual.eval F V) hD pairing detect a ha h
    push Not at h
    obtain ⟨f, hf, hlt⟩ := h
    refine lt_trans (large_orbit H (Module.Dual.eval F V).flip hV
      (fun g u v => pairing g v u) ?_ f hf (fun z hz => hlt.le.trans (hmin z hz))) hlt
    intro u hu v hv
    obtain ⟨g, hg⟩ := detect v hv u hu
    refine ⟨g⁻¹, ?_⟩
    change (g⁻¹ • u) v ≠ 0
    rwa [← pairing g v, smul_inv_smul]
  by_contra hn
  have dis : Disjoint (orbit H x) (orbit H y) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact hn (orbit_eq_iff.mp ((orbit_eq_iff.mpr hz').symm.trans (orbit_eq_iff.mpr hz)))
  have sub : orbit H x ∪ orbit H y ⊆ ({0} : Set V)ᶜ := by
    rintro _ (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · exact mt (smul_eq_zero_iff_eq g).mp hx
    · exact mt (smul_eq_zero_iff_eq g).mp hy
  have bound := Set.ncard_le_ncard sub
  rw [Set.ncard_union_eq dis, Set.ncard_compl, hc, Set.ncard_singleton] at bound
  have h₁ := big.trans_le (hmin x hx)
  have h₂ := big.trans_le (hmin y hy)
  omega

end MaximalHall
