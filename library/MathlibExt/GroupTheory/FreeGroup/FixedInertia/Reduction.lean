/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Rank
import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Periodic
import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Characters
import MathlibExt.GroupTheory.FreeGroup.FixedInertia.CyclicShift
import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Transfer
import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Twist
import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Interpolation
import MathlibExt.GroupTheory.FreeGroup.FixedInertia.StableImage
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-!
# From prime order to arbitrary endomorphisms

Use the small-defect estimates to bound intersections and obtain finite free
bases. For finite order, restrict to the fixed subgroup of a power killed by a
prime, decreasing the exponent. For arbitrary automorphisms, restrict to the
periodic subgroup. For endomorphisms, pass first to the stable image.
-/

namespace FreeGroup.FixedInertia

variable {G J : Type} [Group G] [Finite J]

private theorem small_bound (a : FreeGroupBasis J G) (H : Subgroup G)
    (hb : ∀ {K I : Type} [Finite I] (b : FreeGroupBasis K H) (i : I ↪ K),
      SmallDefect (fun t => (b (i t)).val)) :
    ∃ (K : Type) (_ : Finite K) (_ : FreeGroupBasis K H), IntersectionBound H := by
  let := a.isFreeGroup
  let b := IsFreeGroup.basis H
  have hfin := finite_of_smallDefect a (fun j => (b j).val) (fun i => hb b i)
  refine ⟨_, hfin, b, IntersectionBound.of_basis_bound a H ?_⟩
  intro S L I _ c i
  exact transfer_bound a (fun w hw τ o ht =>
    twist_defect a (fun a w ρ σ τ => interpolate_defect a w ρ σ τ) w hw τ o ht)
    H b (hb b (Function.Embedding.refl _)) S c i

private theorem fixed_restriction (f : G →* G) (H : Subgroup G) (σ : H ≃* H)
    (hf : ∀ x, f x = x → x ∈ H) (hs : ∀ x : H, (σ x).val = f x)
    (hH : IntersectionBound H)
    (hσ : IntersectionBound (MonoidHom.eqLocus σ.toMonoidHom (MonoidHom.id H))) :
    IntersectionBound (MonoidHom.eqLocus f (MonoidHom.id G)) := by
  convert hH.trans hσ using 1
  ext x
  constructor
  · intro hx
    let y : H := ⟨x, hf x hx⟩
    exact ⟨y, Subtype.ext ((hs y).trans hx), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hs y).symm.trans (congrArg Subtype.val (show σ y = y from hy))

private theorem power_restriction (φ : G ≃* G) (n : ℕ)
    (H : Subgroup G) (h : ∀ x : G, x ∈ H ↔ (φ ^ n) x = x) :
    ∃ σ : H ≃* H, (∀ x : H, (σ x).val = φ x) ∧ σ ^ n = 1 := by
  have hφ (x : G) : φ x ∈ H ↔ x ∈ H := by
    have hc : φ ((φ ^ n) x) = (φ ^ n) (φ x) :=
      DFunLike.congr_fun (Commute.self_pow φ n).eq x
    rw [h, h, ← hc, φ.injective.eq_iff]
  have he : H.map φ.toMonoidHom = H := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hφ y).mpr hy
    · intro hx
      obtain ⟨y, rfl⟩ := φ.surjective x
      exact ⟨y, (hφ y).mp hx, rfl⟩
  let σ := (φ.subgroupMap H).trans (MulEquiv.subgroupCongr he)
  have hs (x : H) : (σ x).val = φ x := rfl
  refine ⟨σ, hs, MulEquiv.ext fun x => Subtype.ext ?_⟩
  have hv (k : ℕ) : ((σ ^ k) x).val = (φ ^ k) x.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change (σ ((σ ^ k) x)).val = φ ((φ ^ k) x.val)
      rw [hs, ih]
  exact (hv n).trans ((h _).mp x.property)

private theorem finite_order_bound (n : ℕ) (hn : 0 < n) (a : FreeGroupBasis J G)
    (φ : G ≃* G) (hφ : φ ^ n = 1) :
    IntersectionBound (MonoidHom.eqLocus φ.toMonoidHom (MonoidHom.id G)) := by
  induction n using Nat.strong_induction_on generalizing J G with
  | ind n ih =>
    by_cases he : n = 1
    · rw [he, pow_one] at hφ
      subst φ
      have ht : MonoidHom.eqLocus (1 : G ≃* G).toMonoidHom (MonoidHom.id G) = ⊤ :=
        top_unique fun _ _ => rfl
      rw [ht]
      exact fun S => ⟨S, le_rfl, (top_inf_eq _).symm⟩
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
    let := Fact.mk hp
    let m := n / p
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have ht : (φ ^ m) ^ p = 1 := by rw [← pow_mul, Nat.div_mul_cancel hd, hφ]
    let A : Twist J G p := ⟨a, φ ^ m, ht⟩
    let H := MonoidHom.eqLocus (φ ^ m).toMonoidHom (MonoidHom.id G)
    obtain ⟨K, _, b, hH⟩ := small_bound a H (fun b i =>
      A.fixed_smallDefect (cyclic_descent A.Orbits A.d A.rotation A.rotation_pow
        A.d_rotation A.d_squared A.d_exact A.bounded A.rotation_ne) b i)
    obtain ⟨σ, hs, ho⟩ := power_restriction φ m H fun _ => Iff.rfl
    refine fixed_restriction _ H σ ?_ hs hH (ih m (Nat.div_lt_self hn hp.one_lt) hm b σ ho)
    intro x hx
    change (φ ^ m) x = x
    rw [← zpow_natCast]
    exact MulAction.mem_fixedBy_zpow (g := (φ : MulAut G)) (a := x) hx m

private theorem automorphism_bound (a : FreeGroupBasis J G) (φ : G ≃* G) :
    IntersectionBound (MonoidHom.eqLocus φ.toMonoidHom (MonoidHom.id G)) := by
  obtain ⟨K, _, b, hH⟩ := small_bound a (periodic φ) (fun b i => periodic_smallDefect a φ b i)
  obtain ⟨M, hM, hm⟩ := common_period φ b
  have he : (φ ^ M).toMonoidHom.comp (periodic φ).subtype = (periodic φ).subtype := by
    apply b.ext_hom
    intro j
    change (φ ^ M) (b j).val = (b j).val
    simpa only [Nat.mul_one] using hm 1 j
  have hp (x : G) : x ∈ periodic φ ↔ (φ ^ M) x = x :=
    ⟨fun hx => DFunLike.congr_fun he ⟨x, hx⟩, fun h => ⟨M, hM, h⟩⟩
  obtain ⟨σ, hs, ho⟩ := power_restriction φ M _ hp
  refine fixed_restriction _ _ σ ?_ hs hH (finite_order_bound M hM b σ ho)
  exact fun x hx => ⟨1, Nat.one_pos, by rw [pow_one]; exact hx⟩

/-- For an endomorphism of a group with a finite free basis, the intersection of
its fixed subgroup with the subgroup generated by a finite set can be generated
by at most as many elements as that set. -/
public theorem fixed_intersection_bound (a : FreeGroupBasis J G) (f : G →* G) :
    IntersectionBound (MonoidHom.eqLocus f (MonoidHom.id G)) := by
  obtain ⟨H, σ, hf, hs, hb⟩ := stable_image a f
  obtain ⟨K, _, b, hH⟩ := small_bound a H hb
  exact fixed_restriction f H σ hf hs hH (automorphism_bound b σ)

end FreeGroup.FixedInertia
