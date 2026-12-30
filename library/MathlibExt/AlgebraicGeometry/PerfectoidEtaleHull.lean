/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidGenericCopies
import MathlibExt.AlgebraicGeometry.PerfectoidBoundedFamily
import MathlibExt.AlgebraicGeometry.PerfectoidEtaleAlgebraic
import MathlibExt.AlgebraicGeometry.PerfectoidEtaleLimit
import MathlibExt.AlgebraicGeometry.PerfectoidEtaleSystems
import MathlibExt.AlgebraicGeometry.PerfectoidFieldPairs
import MathlibExt.AlgebraicGeometry.PerfectoidHullRoots
import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact
import MathlibExt.AlgebraicGeometry.PerfectoidSpaFunctions
import MathlibExt.RingTheory.UniformTatePair
import Mathlib.RingTheory.Valuation.Quotient

/-!
# The étale hull of an affine perfectoid in a product of geometric points

A map from a bounded product of algebraically closed valued field pairs to an affine perfectoid
factors as a map surjective on points followed by a pro-étale map. Every idempotent of the
product ring comes from the intermediate ring.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison

open CategoryTheory
open AffinePerfectoidVSite PerfectoidLocalModels
open MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} [Fact p.Prime]

/-- The `B y` are algebraically closed valued field pairs. Their maps into `Q` detect equality
and membership in the plus ring, and every family bounded by a common inverse power of the
parameter of `Q` comes from `Q`. -/
structure IsPointProduct {Y : Type} (B : Y → Affine p) (Q : Affine p) (j : ∀ y, B y ⟶ Q) :
    Prop where
  closed : ∀ y, ∃ b : Space p (B y), IsClosedPoint (B y) b
  roots : ∀ y, HasRoots (B y).ring
  ext : ∀ a b : Q.ring, (∀ y, (j y).hom a = (j y).hom b) → a = b
  plus_iff : ∀ a : Q.ring, a ∈ Q.plus ↔ ∀ y, (j y).hom a ∈ (B y).plus
  lift : ∀ a : ∀ y, (B y).ring, (∃ n : ℕ, ∀ y, (j y).hom Q.parameter ^ n * a y ∈ (B y).plus) →
    ∃ b : Q.ring, ∀ y, (j y).hom b = a y

/-- Every affine perfectoid receives a map, onto on points, from a product of geometric points. -/
theorem exists_pointProduct (U : Affine p) :
    ∃ (Y : Type) (B : Y → Affine p) (Q : Affine p) (j : ∀ y, B y ⟶ Q) (f : Q ⟶ U),
      IsPointProduct B Q j ∧ Function.Surjective (spaceMap p f) := by
  choose B s b hb hs hr using fun x : Space p U ↦ exists_geometricPoint U x
  have : Nontrivial U.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have : Nonempty (Space p U) := U.toHuberPair.nonempty_space
  obtain ⟨Q, j, f, hf, he, hp, hl⟩ := exists_boundedProduct s
  exact ⟨_, B, Q, j, f, ⟨fun x ↦ ⟨b x, hb x⟩, hr, he, hp, hl⟩, fun x ↦ ⟨spaceMap p (j x) (b x),
    (congrArg (fun q : B x ⟶ U ↦ spaceMap p q (b x)) (hf x)).trans (hs x)⟩⟩

namespace IsPointProduct

variable {Y : Type} {B : Y → Affine p} {Q : Affine p} {j : ∀ y, B y ⟶ Q}
  (hQ : IsPointProduct B Q j)

include hQ

private theorem factor_valuation (y : Y) (a : (B y).ring) :
    a ∈ (B y).plus ∨ ∃ b ∈ (B y).plus, a * b = 1 := by
  obtain ⟨_, h⟩ := hQ.closed y
  let _ := h.1.toField
  by_cases ha : a ∈ (B y).plus
  · exact Or.inl ha
  · exact Or.inr ⟨a⁻¹, (h.mem_or_inv_mem a).resolve_left ha,
      mul_inv_cancel₀ (fun e ↦ ha (e ▸ (B y).plus.zero_mem))⟩

-- An idempotent cuts out a part on which `a` is integral and a complementary part on which `a` has
-- an integral inverse.
private theorem exists_split (a : Q.ring) :
    ∃ e b : Q.ring, e * e = e ∧ a * e ∈ Q.plus ∧ b ∈ Q.plus ∧ a * b = 1 - e := by
  have h (y : Y) : ∃ e b : (B y).ring, e ∈ (B y).plus ∧ b ∈ (B y).plus ∧ e * e = e ∧
      (j y).hom a * e ∈ (B y).plus ∧ (j y).hom a * b = 1 - e := by
    rcases hQ.factor_valuation y ((j y).hom a) with ha | ⟨b, hb, h⟩
    · exact ⟨1, 0, (B y).plus.one_mem, (B y).plus.zero_mem, mul_one 1, by rwa [mul_one],
        by rw [mul_zero, sub_self]⟩
    · exact ⟨0, b, (B y).plus.zero_mem, hb, mul_zero 0,
        by rw [mul_zero]; exact (B y).plus.zero_mem, by rw [h, sub_zero]⟩
  choose e b he hb hee hae hab using h
  obtain ⟨e', he'⟩ := hQ.lift e ⟨0, fun y ↦ by simpa using he y⟩
  obtain ⟨b', hb'⟩ := hQ.lift b ⟨0, fun y ↦ by simpa using hb y⟩
  refine ⟨e', b', hQ.ext _ _ fun y ↦ ?_, (hQ.plus_iff _).mpr fun y ↦ ?_,
    (hQ.plus_iff _).mpr fun y ↦ ?_, hQ.ext _ _ fun y ↦ ?_⟩
  · rw [map_mul, he', hee]
  · rw [map_mul, he']
    exact hae y
  · rw [hb']
    exact hb y
  · rw [map_mul, hb', hab, map_sub, map_one, he']

-- An element not vanishing at a valued field point is invertible on a set of factors whose
-- idempotent does not vanish there.
private theorem exists_mul_eq_one {M : Affine p} {m : Space p M} (hm : IsClosedPoint M m)
    (q : M ⟶ Q) (a : Q.ring) (ha : q.hom a ≠ 0) :
    ∃ b, a * b * (a * b) = a * b ∧ q.hom (a * b) = 1 := by
  obtain ⟨c, hc⟩ := hm.1.mul_inv_cancel ha
  obtain ⟨n, hn⟩ := (M.eventually_pow_mul_mem (Q.parameter_nilpotent.map q.continuous) c).exists
  let u : Q.ring := ↑(Q.parameter ^ (n + 1))⁻¹
  have hu : q.hom u * q.hom Q.parameter ^ (n + 1) = 1 := by
    rw [← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, Units.inv_mul, map_one]
  obtain ⟨e, b, he, hae, -, hab⟩ := hQ.exists_split (a * u)
  rw [mul_assoc] at hab
  refine ⟨u * b, by rw [hab]; linear_combination he, ?_⟩
  have hq : q.hom e = 0 ∨ q.hom e = 1 := by
    let _ := hm.1.toField
    exact (mul_eq_zero.mp (by rw [mul_sub, ← map_mul, he, mul_one, sub_self] :
      q.hom e * (q.hom e - 1) = 0)).imp_right sub_eq_zero.mp
  rw [hab, map_sub, map_one, hq.resolve_right fun h ↦ ?_, sub_zero]
  refine image_parameter_mul_ne_one q (M.plus.mul_mem hn (q.plus _ hae)) ?_
  rw [map_mul, map_mul, h, mul_one]
  linear_combination (q.hom u * q.hom Q.parameter ^ (n + 1)) * hc + hu

-- Modulo the kernel of a valued field point, every element or its inverse is integral.
private theorem exists_plus_or_inverse {M : Affine p} {m : Space p M} (hm : IsClosedPoint M m)
    (q : M ⟶ Q) (a : Q.ring) :
    (∃ b ∈ Q.plus, q.hom b = q.hom a) ∨ ∃ b ∈ Q.plus, q.hom (a * b) = 1 := by
  let _ := hm.1.toField
  obtain ⟨e, b, he, hae, hb, hab⟩ := hQ.exists_split a
  have hq : q.hom e * (q.hom e - 1) = 0 := by rw [mul_sub, ← map_mul, he, mul_one, sub_self]
  rcases mul_eq_zero.mp hq with hq | hq
  · exact Or.inr ⟨b, hb, by rw [hab, map_sub, map_one, hq, sub_zero]⟩
  · exact Or.inl ⟨a * e, hae, by rw [map_mul, sub_eq_zero.mp hq, mul_one]⟩

-- The kernel at a valued field point is determined by the idempotents.
private theorem ker_le {M : Affine p} {m : Space p M} (hm : IsClosedPoint M m) (q₁ q₂ : M ⟶ Q)
    (h : ∀ e : Q.ring, e * e = e → q₁.hom e = q₂.hom e) (a : Q.ring) (ha : q₁.hom a = 0) :
    q₂.hom a = 0 := by
  by_contra hn
  let _ := hm.1.toField
  obtain ⟨b, hb, hb'⟩ := hQ.exists_mul_eq_one hm q₂ a hn
  rw [← h _ hb, map_mul, ha, zero_mul] at hb'
  exact zero_ne_one hb'

-- Monic polynomials of positive degree over a product of geometric points have roots.
private theorem hasRoots : HasRoots Q.ring := by
  intro f hf hd
  have hr (y : Y) : ∃ r : (B y).ring, (f.map (j y).hom).eval r = 0 := by
    have : Nontrivial (B y).ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
    exact hQ.roots y _ (hf.map _) (by rwa [hf.natDegree_map])
  choose r hr using hr
  obtain ⟨n, hn⟩ := ((Finset.range (f.natDegree + 1)).eventually_all.mpr fun k _ ↦
    Q.toHuberPair.eventually_pow_mul_mem Q.parameter_nilpotent (f.coeff k)).exists
  have hn' (k : ℕ) : (Q.parameter : Q.ring) ^ n * f.coeff k ∈ Q.plus := by
    by_cases hk : k ∈ Finset.range (f.natDegree + 1)
    · exact hn k hk
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hk), mul_zero]
      exact Q.plus.zero_mem
  obtain ⟨a, ha⟩ := hQ.lift r ⟨n, fun y ↦ by
    refine scaled_root_mem (B y).toHuberPair _ (hf.map _) (fun k ↦ ?_) (hr y)
    rw [Polynomial.coeff_map, ← map_pow, ← map_mul]
    exact (j y).plus _ (hn' k)⟩
  refine ⟨a, hQ.ext _ _ fun y ↦ ?_⟩
  rw [map_zero, ← hr y, Polynomial.eval_map, ← ha, Polynomial.eval₂_at_apply]

open Polynomial in
-- Monic polynomials over a product of geometric points split.
private theorem exists_splitting (n : ℕ) : ∀ f : Polynomial Q.ring, f.Monic → f.natDegree = n →
    ∃ s : Multiset Q.ring, f = (s.map fun a ↦ X - C a).prod := by
  have : Nontrivial Q.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  induction n with
  | zero => exact fun f hf hd ↦ ⟨0, by simpa using eq_one_of_monic_natDegree_zero hf hd⟩
  | succ n ih =>
    intro f hf hd
    obtain ⟨a, ha⟩ := hQ.hasRoots f hf (by omega)
    obtain ⟨h, rfl⟩ := dvd_iff_isRoot.mpr ha
    have hh : h.Monic := (monic_X_sub_C a).of_mul_monic_left hf
    rw [(monic_X_sub_C a).natDegree_mul hh, natDegree_X_sub_C] at hd
    obtain ⟨s, hs⟩ := ih h hh (by omega)
    exact ⟨a ::ₘ s, by rw [Multiset.map_cons, Multiset.prod_cons, ← hs]⟩

end IsPointProduct

-- If either a residue class or its inverse has an integral representative, the image of
-- the plus ring in the quotient is integrally closed.
private theorem quotient_plus_integral {T L : Affine p} (q : L ⟶ T)
    (h : ∀ a, (∃ b ∈ T.plus, q.hom b = q.hom a) ∨ ∃ b ∈ T.plus, q.hom (a * b) = 1) :
    IsIntegrallyClosedIn (T.plus.map (Ideal.Quotient.mk (RingHom.ker q.hom)))
      (T.ring ⧸ RingHom.ker q.hom) := by
  have hmk {a b : T.ring} (he : q.hom a = q.hom b) :
      Ideal.Quotient.mk (RingHom.ker q.hom) a = Ideal.Quotient.mk _ b :=
    Ideal.Quotient.eq.mpr (by rw [RingHom.mem_ker, map_sub, he, sub_self])
  refine Subring.isIntegrallyClosedIn_iff.mpr fun {x} hx ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rcases h a with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
  · exact ⟨b, hb, hmk e⟩
  · refine mem_of_isIntegral_of_mul_eq_one _ ⟨b, hb, rfl⟩ ?_ hx
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (RingHom.ker q.hom))]
    exact hmk (e.trans (map_one _).symm)

-- Two valued field points of a product of geometric points with the same idempotents factor
-- through one algebraically closed valued field pair.
/-- Points of `Q` that agree on idempotents factor through one algebraically closed field pair. -/
theorem IsPointProduct.exists_component {Y : Type} {B : Y → Affine p} {Q : Affine p}
    {j : ∀ y, B y ⟶ Q} (hQ : IsPointProduct B Q j) {M : Affine p} {m : Space p M}
    (hm : IsClosedPoint M m) (q₁ q₂ : M ⟶ Q)
    (h : ∀ e : Q.ring, e * e = e → q₁.hom e = q₂.hom e) :
    ∃ (L : Affine p) (l : Space p L) (i : L ⟶ Q) (u₁ u₂ : M ⟶ L), IsClosedPoint L l ∧
      HasRoots L.ring ∧ u₁ ≫ i = q₁ ∧ u₂ ≫ i = q₂ ∧
      ∀ b, b ∈ L.plus ↔ ∃ a ∈ Q.plus, i.hom a = b := by
  let I := RingHom.ker q₁.hom
  have : Nontrivial M.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have hI : IsClosed (I : Set Q.ring) := (isClosed_singleton (x := (0 : M.ring))).preimage
    q₁.continuous
  have hne : I ≠ ⊤ := RingHom.ker_ne_top _
  obtain ⟨L, i, hi, hk, hp, hu⟩ := exists_quotient Q I hI hne
    (quotient_plus_integral q₁ (hQ.exists_plus_or_inverse hm q₁))
  have hi' {a b : Q.ring} (h : q₁.hom a = q₁.hom b) : i.hom a = i.hom b := by
    rw [← sub_eq_zero, ← map_sub, hk, RingHom.mem_ker, map_sub, h, sub_self]
  obtain ⟨l, hl⟩ := exists_isClosedPoint L fun x ↦ by
    obtain ⟨a, rfl⟩ := hi x
    rcases hQ.exists_plus_or_inverse hm q₁ a with ⟨b, hb, h⟩ | ⟨b, hb, h⟩
    · exact Or.inl (hi' h ▸ i.plus b hb)
    · exact Or.inr ⟨i.hom b, i.plus b hb, by
        rw [← map_mul, hi' (h.trans (map_one _).symm), map_one]⟩
  obtain ⟨u₁, h₁⟩ := hu M q₁ fun a ha ↦ ha
  obtain ⟨u₂, h₂⟩ := hu M q₂ fun a ha ↦ hQ.ker_le hm q₁ q₂ h a ha
  refine ⟨L, l, i, u₁, u₂, hl, fun f hf hd ↦ ?_, h₁, h₂, hp⟩
  obtain ⟨g, rfl, hg, hg'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts f).mpr fun k ↦ hi (f.coeff k)) hf
  obtain ⟨a, ha⟩ := hQ.hasRoots g hg' (by rwa [hg])
  exact ⟨i.hom a, by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, ha, map_zero]⟩

-- The restriction of a function on the hull to `Q` detects invertibility.
private theorem isUnit_of_hull {J : Type} {Q P : Affine p} {g : Q ⟶ P} (V : J → EtaleNbhd g)
    (hunit : ∀ (i : J) (a : (V i).space.ring), IsUnit ((V i).point.hom a) →
      ∃ (k : J) (c : V k ⟶ V i), IsUnit (c.hom.hom a))
    {T : Affine p} (q : Q ⟶ T) (hplus : ∀ a, a ∈ T.plus ↔ q.hom a ∈ Q.plus)
    (hc : ∀ i, ∃ c : T ⟶ (V i).space, q ≫ c = (V i).point)
    (hd : ∀ a : T.ring, ∃ (i : J) (b : (V i).space.ring), q.hom a - (V i).point.hom b ∈ Q.plus)
    (a : T.ring) (ha : IsUnit (q.hom a)) : IsUnit a := by
  have hinj := T.toHuberPair.injective_of_mem_plus_iff T.parameter_nilpotent hplus
  let ϖ := T.parameter
  let π : Q.ringˣ := Units.map q.hom.toMonoidHom ϖ
  have hπ : IsTopologicallyNilpotent (π : Q.ring) := T.parameter_nilpotent.map q.continuous
  have hπv := Q.toHuberPair.not_one_vle hπ
  obtain ⟨z, hz⟩ := ha.exists_right_inv
  obtain ⟨n, hn⟩ := (Q.toHuberPair.eventually_pow_mul_mem hπ z).exists
  obtain ⟨i, b, hb⟩ := hd ((↑(ϖ ^ (n + 1))⁻¹ : T.ring) * a)
  obtain ⟨c, hc'⟩ := hc i
  have hcb : q.hom (c.hom b) = (V i).point.hom b := congrArg (fun k : Q ⟶ _ ↦ k.hom b) hc'
  have hpa : q.hom ((↑(ϖ ^ (n + 1))⁻¹ : T.ring) * a) * (π : Q.ring) =
      (↑(π ^ n)⁻¹ : Q.ring) * q.hom a := by
    have : q.hom (↑(ϖ ^ (n + 1))⁻¹ : T.ring) = (↑(π ^ (n + 1))⁻¹ : Q.ring) := by
      change ((Units.map q.hom.toMonoidHom (ϖ ^ (n + 1))⁻¹ : Q.ringˣ) : Q.ring) = _
      rw [map_inv, map_pow]
    rw [map_mul, this, pow_succ, mul_inv_rev, Units.val_mul]
    calc _ = (↑π⁻¹ * (π : Q.ring)) * (↑(π ^ n)⁻¹ * q.hom a) := by ring
      _ = _ := by rw [Units.inv_mul, one_mul]
  -- the approximation is large at every point of `Q`
  have hlarge (v : Space p Q) : v.1.relation.vle 1 ((V i).point.hom b * π) := by
    let _ := v.1.relation
    have h₁ : v.1.relation.vle 1 ((↑(π ^ n)⁻¹ : Q.ring) * q.hom a) := by
      have := v.1.relation.mul_vle_mul_left (v.2.2 _ hn) ((↑(π ^ n)⁻¹ : Q.ring) * q.hom a)
      rw [one_mul] at this
      convert this using 1
      calc (1 : Q.ring) = (((π ^ n : Q.ringˣ) : Q.ring) * ↑(π ^ n)⁻¹) * (q.hom a * z) := by
            rw [Units.mul_inv, hz, one_mul]
        _ = _ := by rw [Units.val_pow_eq_pow_val]; ring
    by_contra h₂
    have h₃ : v.1.relation.vlt ((q.hom ((↑(ϖ ^ (n + 1))⁻¹ : T.ring) * a) -
        (V i).point.hom b) * π) 1 := by
      refine fun h ↦ hπv v (v.1.relation.vle_trans h ?_)
      simpa using v.1.relation.mul_vle_mul_left (v.2.2 _ hb) (π : Q.ring)
    have e : (↑(π ^ n)⁻¹ : Q.ring) * q.hom a = (q.hom ((↑(ϖ ^ (n + 1))⁻¹ : T.ring) * a) -
        (V i).point.hom b) * π + (V i).point.hom b * π := by
      rw [← hpa]
      ring
    rw [e] at h₁
    rcases ValuativeRel.vle_add_cases ((q.hom ((↑(ϖ ^ (n + 1))⁻¹ : T.ring) * a) -
      (V i).point.hom b) * π) ((V i).point.hom b * π) with h | h
    · exact h₃ (v.1.relation.vle_trans h₁ h)
    · exact h₂ (v.1.relation.vle_trans h₁ h)
  have hub : IsUnit ((V i).point.hom b * (π : Q.ring)) := Q.toHuberPair.isUnit_iff _ |>.mpr
    fun v h ↦ v.1.relation.not_vle_one_zero (v.1.relation.vle_trans (hlarge v) h)
  obtain ⟨k, u, hu⟩ := hunit i b (isUnit_of_mul_isUnit_left hub)
  obtain ⟨d, hd'⟩ := hc k
  have hcd : c.hom b = d.hom (u.hom.hom b) := hinj (by
    rw [hcb, ← u.point]
    exact (congrArg (fun k : Q ⟶ _ ↦ k.hom (u.hom.hom b)) hd').symm)
  have hx : IsUnit (c.hom b * (ϖ : T.ring)) := by
    rw [hcd]
    exact (hu.map d.hom).mul ϖ.isUnit
  obtain ⟨x, hx⟩ := hx
  have hxi : (↑x⁻¹ : T.ring) ∈ T.plus := (hplus _).mpr <| Q.toHuberPair.mem_plus_iff _ |>.mpr
    fun v ↦ by
      have := v.1.relation.mul_vle_mul_left (hlarge v) (q.hom ↑x⁻¹)
      have e : (V i).point.hom b * (π : Q.ring) * q.hom ↑x⁻¹ = 1 := by
        rw [← hcb]
        change q.hom (c.hom b) * q.hom ϖ * _ = 1
        rw [← map_mul, ← hx, ← map_mul, Units.mul_inv, map_one]
      rwa [one_mul, e] at this
  refine T.toHuberPair.isUnit_iff _ |>.mpr fun w hw ↦
    T.toHuberPair.not_one_vle T.parameter_nilpotent w ?_
  let _ := w.1.relation
  have h₁ : w.1.relation.vle 1 (c.hom b * (ϖ : T.ring)) := by
    have := w.1.relation.mul_vle_mul_left (w.2.2 _ hxi) (x : T.ring)
    rwa [Units.inv_mul, one_mul, hx] at this
  have hy : (↑(ϖ ^ (n + 1))⁻¹ : T.ring) * a - c.hom b ∈ T.plus := (hplus _).mpr (by
    rwa [map_sub, hcb])
  have h₂ : w.1.relation.vle (c.hom b) 1 := by
    have h0 : w.1.relation.vle ((↑(ϖ ^ (n + 1))⁻¹ : T.ring) * a) 1 := by
      have := w.1.relation.mul_vle_mul_left hw (↑(ϖ ^ (n + 1))⁻¹ : T.ring)
      rw [zero_mul, mul_comm] at this
      exact this.trans (ValuativeRel.zero_vle 1)
    have := w.1.relation.vle_add h0 (w.2.2 _ (T.plus.neg_mem hy))
    simpa using this
  refine h₁.trans ?_
  simpa using w.1.relation.mul_vle_mul_left h₂ (ϖ : T.ring)

-- A point vanishing on the kernel of a surjective map of affine perfectoid rings, whose plus ring
-- is the image of the plus ring, comes from the quotient.
private theorem exists_point_of_quotient {T C : Affine p} (π : C ⟶ T)
    (hπ : Function.Surjective π.hom)
    (hp : ∀ b, b ∈ C.plus ↔ ∃ a ∈ T.plus, π.hom a = b) (w : Space p T)
    (h : ∀ a, π.hom a = 0 → w.1.relation.vle a 0) : ∃ v, spaceMap p π v = w := by
  let _ := w.1.relation
  let V := ValuativeRel.valuation T.ring
  have hker : RingHom.ker π.hom ≤ V.supp := fun x hx ↦
    ValuativeRel.valuation_eq_zero_iff.mpr (h x hx)
  let e := RingHom.quotientKerEquivOfSurjective hπ
  let v := (V.onQuot hker).comap e.symm.toRingHom
  let r := ValuativeRel.ofValuation v
  have hr (a : T.ring) : v (π.hom a) = V a := by
    change V.onQuot hker (e.symm (π.hom a)) = _
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
    rfl
  have hR (a b : T.ring) : r.vle (π.hom a) (π.hom b) ↔ w.1.relation.vle a b := by
    change v (π.hom a) ≤ v (π.hom b) ↔ _
    rw [hr, hr]
    exact V.vle_iff_le.symm
  have hplus (x : C.ring) (hx : x ∈ C.plus) : r.vle x 1 := by
    obtain ⟨a, ha, rfl⟩ := (hp x).mp hx
    rw [← map_one π.hom, hR]
    exact w.2.2 a ha
  let s := Units.map π.hom.toMonoidHom T.parameter
  have hs : ¬ r.vle 1 s := by
    change ¬ r.vle 1 (π.hom T.parameter)
    rw [← map_one π.hom, hR]
    exact T.toHuberPair.not_one_vle T.parameter_nilpotent w
  have hvis (x : C.ring) (hx : ¬ r.vle x 0) : ∃ u : C.ringˣ, r.vle u x := by
    obtain ⟨a, rfl⟩ := hπ x
    rw [← map_zero π.hom, hR] at hx
    obtain ⟨u, hu⟩ := T.toHuberPair.exists_unit_vle w hx
    exact ⟨Units.map π.hom.toMonoidHom u, (hR _ _).mpr hu⟩
  obtain ⟨z, hz⟩ := C.toHuberPair.exists_space_eq r hplus hs hvis
  refine ⟨z, Subtype.ext (AffineAdicSpectra.Spectrum.ext (ValuativeRel.ext ?_))⟩
  funext a b
  change z.1.relation.vle (π.hom a) (π.hom b) = _
  rw [hz]
  exact propext (hR a b)

-- A function on the hull not vanishing at a valued field point is invertible there.
private theorem IsPointProduct.exists_mul_eq_one_of_hull {Y : Type} {B : Y → Affine p}
    {Q : Affine p} {j : ∀ y, B y ⟶ Q} (hQ : IsPointProduct B Q j) {T : Affine p} (q : Q ⟶ T)
    (hidem : ∀ e : Q.ring, e * e = e → ∃ a, q.hom a = e)
    (hunit : ∀ a : T.ring, IsUnit (q.hom a) → IsUnit a) {L : Affine p} {l : Space p L}
    (hl : IsClosedPoint L l) (i : L ⟶ Q) (a : T.ring) (ha : (i ≫ q).hom a ≠ 0) :
    ∃ b, (i ≫ q).hom (a * b) = 1 := by
  obtain ⟨b, hb, hb'⟩ := hQ.exists_mul_eq_one hl i (q.hom a) ha
  obtain ⟨e, he⟩ := hidem _ hb
  have hu : IsUnit (a * e + (1 - e)) := hunit _ (by
    refine IsUnit.of_mul_eq_one (b * q.hom e + (1 - q.hom e)) ?_
    rw [map_add, map_mul, map_sub, map_one, he]
    linear_combination (q.hom a * b + 2 - q.hom a - b) * hb)
  obtain ⟨u, hu⟩ := hu
  refine ⟨e * ↑u⁻¹, ?_⟩
  have h1 : i.hom (q.hom e) = 1 := by rw [he]; exact hb'
  have h2 : a * (e * ↑u⁻¹) = 1 - (1 - e) * ↑u⁻¹ := by
    have := u.mul_inv
    rw [hu] at this
    linear_combination this
  change i.hom (q.hom _) = 1
  rw [h2, map_sub, map_sub, map_mul, map_mul, map_sub, map_sub, h1]
  simp

-- Let `i : L ⟶ Q` be a map for which the plus ring of `L` is the image of that of `Q`. A function
-- on the hull that is integral on `L` agrees there with an integral function on the hull.
private theorem IsPointProduct.exists_plus_of_hull {Y : Type} {B : Y → Affine p} {Q : Affine p}
    {j : ∀ y, B y ⟶ Q} (hQ : IsPointProduct B Q j) {T : Affine p} (q : Q ⟶ T)
    (hplus : ∀ a, a ∈ T.plus ↔ q.hom a ∈ Q.plus)
    (hidem : ∀ e : Q.ring, e * e = e → ∃ a, q.hom a = e) {L : Affine p}
    (i : L ⟶ Q) (hp : ∀ b, b ∈ L.plus ↔ ∃ a ∈ Q.plus, i.hom a = b)
    (a : T.ring) (ha : (i ≫ q).hom a ∈ L.plus) :
    ∃ b ∈ T.plus, (i ≫ q).hom b = (i ≫ q).hom a := by
  obtain ⟨x, hx, hxa⟩ := (hp _).mp ha
  obtain ⟨e, b, he, hae, -, hab⟩ := hQ.exists_split (q.hom a - x)
  obtain ⟨e', he'⟩ := hidem e he
  have h1e : i.hom e = 1 := by
    have := congrArg i.hom hab
    rw [map_mul, map_sub, hxa, map_sub, map_one] at this
    change (i.hom (q.hom a) - i.hom (q.hom a)) * _ = _ at this
    rw [sub_self, zero_mul] at this
    exact (sub_eq_zero.mp this.symm).symm
  refine ⟨a * e', (hplus _).mpr ?_, ?_⟩
  · rw [map_mul, he', show q.hom a * e = (q.hom a - x) * e + x * e by ring]
    exact Q.plus.add_mem hae (Q.plus.mul_mem hx (Q.mem_plus_of_mul_self he))
  · change i.hom (q.hom _) = i.hom (q.hom _)
    rw [map_mul, he', map_mul, h1e, mul_one]

-- A map from a product of geometric points that reaches every idempotent and detects units and
-- integrality is surjective on points.
private theorem IsPointProduct.surjective_of_hull {Y : Type} {B : Y → Affine p} {Q : Affine p}
    {j : ∀ y, B y ⟶ Q} (hQ : IsPointProduct B Q j) {T : Affine p} (q : Q ⟶ T)
    (hplus : ∀ a, a ∈ T.plus ↔ q.hom a ∈ Q.plus)
    (hidem : ∀ e : Q.ring, e * e = e → ∃ a, q.hom a = e)
    (hunit : ∀ a : T.ring, IsUnit (q.hom a) → IsUnit a) : Function.Surjective (spaceMap p q) := by
  have hinj := T.toHuberPair.injective_of_mem_plus_iff T.parameter_nilpotent hplus
  intro w
  have h00 {R : Type} [CommRing R] (r : ValuativeRel R) : r.vle 0 0 := (r.vle_total 0 0).elim id id
  have hprime {R : Type} [CommRing R] (r : ValuativeRel R) {e : R} (he : e * e = e) :
      r.vle e 0 ↔ ¬ r.vle (1 - e) 0 := by
    constructor
    · intro h h'
      have := r.vle_add h h'
      rw [add_sub_cancel] at this
      exact r.not_vle_one_zero this
    · intro h
      refine r.vle_mul_cancel h ?_
      rw [zero_mul, mul_sub, mul_one, he, sub_self]
  -- a point of `Q` with the same idempotents as `w`
  let K := {e : Q.ring // e * e = e ∧ ∃ a, q.hom a = e ∧ ¬ w.1.relation.vle a 0}
  let S : K → Set (Space p Q) := fun e ↦ {t | ¬ t.1.relation.vle e.1 0}
  have : Nonempty K := ⟨⟨1, mul_one 1, 1, map_one _, w.1.relation.not_vle_one_zero⟩⟩
  have hSc (e : K) : IsClosed (S e) := by
    refine isOpen_compl_iff.mp ?_
    have : (S e)ᶜ = Subtype.val ⁻¹' AffineAdicSpectra.basicOpen (1 - e.1) (1 - e.1) := by
      ext t
      change ¬ ¬ t.1.relation.vle e.1 0 ↔ (_ ∧ ¬ _)
      rw [not_not, hprime _ e.2.1]
      exact (and_iff_right ((t.1.relation.vle_total _ _).elim id id)).symm
    rw [this]
    exact (TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, _, rfl⟩ :
      IsOpen (AffineAdicSpectra.basicOpen (1 - e.1) (1 - e.1))).preimage continuous_subtype_val
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (by
      rintro ⟨e₁, h₁, a₁, rfl, hw₁⟩ ⟨e₂, h₂, a₂, rfl, hw₂⟩
      refine ⟨⟨q.hom a₁ * q.hom a₂, by rw [mul_mul_mul_comm, h₁, h₂], a₁ * a₂, map_mul _ _ _,
        fun h ↦ hw₁ (w.1.relation.vle_mul_cancel hw₂ (by rwa [zero_mul]))⟩, fun t ht h ↦ ht ?_,
        fun t ht h ↦ ht ?_⟩
      · simpa using t.1.relation.mul_vle_mul_left h (q.hom a₂)
      · simpa [mul_comm] using t.1.relation.mul_vle_mul_left h (q.hom a₁))
    (by
      rintro ⟨_, -, a, rfl, ha⟩
      by_contra hn
      refine ha ?_
      have : q.hom a = 0 := Q.toHuberPair.eq_zero_of_forall_vle fun t ↦ by
        by_contra h
        exact hn ⟨t, h⟩
      rw [hinj (this.trans (map_zero _).symm)]
      exact h00 _)
    (fun e ↦ Q.toHuberPair.isCompact_space.of_isClosed_subset (hSc e) (Set.subset_univ _)) hSc
  have ht' (a : T.ring) (ha : q.hom a * q.hom a = q.hom a) (hw : w.1.relation.vle a 0) :
      t.1.relation.vle (q.hom a) 0 := by
    rw [hprime _ ha]
    refine Set.mem_iInter.mp ht ⟨1 - q.hom a, by linear_combination ha, 1 - a, by
      rw [map_sub, map_one], ?_⟩
    rwa [← hprime _ (hinj (by rw [map_mul, ha]))]
  obtain ⟨M, φ, m, hm, hφ, -⟩ := exists_geometricPoint Q t
  obtain ⟨L, l, i, u, -, hl, -, hu, -, hp⟩ := hQ.exists_component hm φ φ fun _ _ ↦ rfl
  let _ := hl.1.toField
  have hu' (x : Q.ring) : φ.hom x = u.hom (i.hom x) :=
    (congrArg (fun k : M ⟶ Q ↦ k.hom x) hu).symm
  have hM : Nontrivial M.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have hie (a : T.ring) (ha : q.hom a * q.hom a = q.hom a) (hw : w.1.relation.vle a 0) :
      i.hom (q.hom a) = 0 := by
    have := ht' a ha hw
    rw [← hφ] at this
    change m.1.relation.vle (φ.hom _) (φ.hom 0) at this
    rw [map_zero, hm.2.1, hu'] at this
    exact u.hom.injective (this.trans (map_zero _).symm)
  -- `w` vanishes on the kernel of the map to the residue field
  have hker (a : T.ring) (ha : (i ≫ q).hom a = 0) : w.1.relation.vle a 0 := by
    by_contra hn
    obtain ⟨n, hn'⟩ := T.parameter_nilpotent.exists_pow_mem_of_mem_nhds
      ((w.2.1 a).mem_nhds hn)
    let c : T.ring := (↑(T.parameter ^ n)⁻¹ : T.ring) * a
    obtain ⟨e, b, he, hce, -, hcb⟩ := hQ.exists_split (q.hom c)
    obtain ⟨e', rfl⟩ := hidem e he
    rw [← map_mul, ← hplus] at hce
    have hwe : w.1.relation.vle e' 0 := by
      by_contra hwe
      have hwe1 : w.1.relation.vle 1 e' := by
        refine w.1.relation.vle_mul_cancel hwe ?_
        rw [one_mul, hinj (by rw [map_mul, he] : q.hom (e' * e') = q.hom e')]
        exact (w.1.relation.vle_total _ _).elim id id
      refine hn' ?_
      have h₁ := w.1.relation.mul_vle_mul_left (w.2.2 _ hce) ((T.parameter ^ n : T.ringˣ) : T.ring)
      have e₁ : c * e' * ((T.parameter ^ n : T.ringˣ) : T.ring) = e' * a := by
        simp only [c]
        rw [mul_comm e' a, mul_right_comm, mul_right_comm _ a, Units.inv_mul, one_mul]
      rw [e₁, one_mul, Units.val_pow_eq_pow_val] at h₁
      have h₂ := w.1.relation.mul_vle_mul_left hwe1 a
      rw [one_mul] at h₂
      exact w.1.relation.vle_trans h₂ h₁
    have h1e := hie e' he hwe
    have := congrArg i.hom hcb
    rw [map_mul, map_mul, map_mul, map_sub, map_one, h1e, sub_zero,
      show i.hom (q.hom a) = 0 from ha, mul_zero, zero_mul] at this
    exact zero_ne_one this
  -- the residue field of `T`
  let I := RingHom.ker (i ≫ q).hom
  have hL : Nontrivial L.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have hI : IsClosed (I : Set T.ring) := (isClosed_singleton (x := (0 : L.ring))).preimage
    (i ≫ q).continuous
  have hlift (a : T.ring) (ha : (i ≫ q).hom a ∈ L.plus) :
      ∃ b ∈ T.plus, (i ≫ q).hom b = (i ≫ q).hom a :=
    hQ.exists_plus_of_hull q hplus hidem i hp a ha
  have hfield (a : T.ring) (ha : (i ≫ q).hom a ≠ 0) : ∃ b, (i ≫ q).hom (a * b) = 1 :=
    hQ.exists_mul_eq_one_of_hull q hidem hunit hl i a ha
  have hdich (a : T.ring) : (∃ b ∈ T.plus, (i ≫ q).hom b = (i ≫ q).hom a) ∨
      ∃ b ∈ T.plus, (i ≫ q).hom (a * b) = 1 := by
    by_cases ha : (i ≫ q).hom a ∈ L.plus
    · exact Or.inl (hlift a ha)
    · obtain ⟨b, hb⟩ := hfield a fun h ↦ ha (h ▸ L.plus.zero_mem)
      rw [map_mul] at hb
      have hbp : (i ≫ q).hom b ∈ L.plus := by
        rw [← inv_eq_of_mul_eq_one_right hb]
        exact (hl.mem_or_inv_mem _).resolve_left ha
      obtain ⟨c, hc, hcb⟩ := hlift b hbp
      exact Or.inr ⟨c, hc, by rw [map_mul, hcb, hb]⟩
  obtain ⟨C, π, hπ, hπk, hπp, hπu⟩ := exists_quotient T I hI (RingHom.ker_ne_top _)
    (quotient_plus_integral (i ≫ q) hdich)
  obtain ⟨k, hk⟩ := hπu L (i ≫ q) fun a ha ↦ ha
  have hk' (a : T.ring) : k.hom (π.hom a) = (i ≫ q).hom a := congrArg (fun r : L ⟶ T ↦ r.hom a) hk
  have : Nontrivial C.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have hkinj {x y : C.ring} (h : k.hom x = k.hom y) : x = y := by
    obtain ⟨a, rfl⟩ := hπ x
    obtain ⟨b, rfl⟩ := hπ y
    rw [hk', hk'] at h
    rw [← sub_eq_zero, ← map_sub, hπk, RingHom.mem_ker, map_sub, h, sub_self]
  have hC : IsClosedPoint C (spaceMap p k l) := by
    refine ⟨⟨exists_pair_ne _, mul_comm, fun {x} hx ↦ ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := hπ x
      obtain ⟨b, hb⟩ := hfield a fun h ↦ hx (hkinj (by rw [hk', h, map_zero]))
      exact ⟨π.hom b, hkinj (by rw [← map_mul, hk', hb, map_one])⟩
    · change l.1.relation.vle (k.hom x) (k.hom 0) ↔ _
      rw [map_zero, hl.2.1]
      exact ⟨fun h ↦ hkinj (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
    · change l.1.relation.vle (k.hom x) (k.hom 1) ↔ _
      rw [map_one, hl.2.2]
      refine ⟨fun h ↦ ?_, k.plus x⟩
      obtain ⟨a, rfl⟩ := hπ x
      rw [hk'] at h
      obtain ⟨b, hb, h'⟩ := hlift a h
      rw [← hkinj (by rw [hk', hk', h'] : k.hom (π.hom b) = k.hom (π.hom a))]
      exact π.plus b hb
  obtain ⟨v, hv⟩ := exists_point_of_quotient π hπ hπp w fun a ha ↦ hker a ((hπk a).mp ha)
  obtain ⟨t', ht'⟩ := surjective_of_closed hC k rfl v
  refine ⟨spaceMap p i t', ?_⟩
  rw [← hv, ← ht']
  exact (congrArg (fun r : L ⟶ T ↦ spaceMap p r t') hk).symm

-- A map from a product of geometric points to `P` factors through a pro-étale map `f : T ⟶ P`. The
-- map to `T` is surjective on points and reaches every idempotent, and the image of the ring of `T`
-- in every valued field pair over the product is an algebraically closed field.
/-- A map from a product of geometric points to `P` factors through a pro-étale map to `P`. -/
theorem IsPointProduct.exists_hull {Y : Type} {B : Y → Affine p} {Q : Affine p}
    {j : ∀ y, B y ⟶ Q} (hQ : IsPointProduct B Q j) {P : Affine p} (g : Q ⟶ P) :
    ∃ (T : Affine p) (h : Q ⟶ T) (f : T ⟶ P), h ≫ f = g ∧ IsProEtale p f ∧
      Function.Surjective (spaceMap p h) ∧ (∀ e : Q.ring, e * e = e → ∃ a, h.hom a = e) ∧
      ∀ (L : Affine p) (l : Space p L), IsClosedPoint L l → ∀ i : L ⟶ Q,
        (∀ a : T.ring, (i ≫ h).hom a ≠ 0 → ∃ b, (i ≫ h).hom (a * b) = 1) ∧
        ∀ q : Polynomial T.ring, q.Monic → q.natDegree ≠ 0 → ∃ a, (i ≫ h).hom (q.eval a) = 0 := by
  obtain ⟨J, V, _, hplus, hunit, hidem, hroot⟩ := EtaleNbhd.exists_small_system g
  obtain ⟨T, q, f, hf, hpro, hTplus, hc, hdense⟩ := exists_proEtale_limit V hplus
  have hU := isUnit_of_hull V hunit q hTplus hc hdense
  have hE (e : Q.ring) (he : e * e = e) : ∃ a, q.hom a = e := by
    obtain ⟨i, a, ha⟩ := hidem e he
    obtain ⟨c, hc⟩ := hc i
    exact ⟨c.hom a, (congrArg (fun k : Q ⟶ (V i).space ↦ k.hom a) hc).trans ha⟩
  refine ⟨T, q, f, hf, hpro, hQ.surjective_of_hull q hTplus hE hU, hE, fun L l hl i ↦ ?_⟩
  have hinv (a : T.ring) (ha : (i ≫ q).hom a ≠ 0) : ∃ b, (i ≫ q).hom (a * b) = 1 :=
    hQ.exists_mul_eq_one_of_hull q hE hU hl i a ha
  obtain ⟨L₀, l₀, i₀, u, -, hl₀, hL₀, hu, -, hp₀⟩ := hQ.exists_component hl i i fun _ _ ↦ rfl
  have hu' (x : Q.ring) : i.hom x = u.hom (i₀.hom x) := (congrArg (fun k : L ⟶ Q ↦ k.hom x) hu).symm
  refine ⟨hinv, fun F hF hd ↦ ?_⟩
  have hinv₀ (a : T.ring) (ha : (i₀ ≫ q).hom a ≠ 0) : ∃ b, (i₀ ≫ q).hom (a * b) = 1 := by
    have hinj₀ : Function.Injective u.hom := by
      let _ := hl₀.1.toField
      have : Nontrivial L.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
      exact u.hom.injective
    obtain ⟨b, hb⟩ := hinv a fun h ↦ ha (hinj₀ (by
      rw [map_zero]
      exact (hu' _).symm.trans h))
    exact ⟨b, hinj₀ ((hu' _).symm.trans (hb.trans (map_one _).symm))⟩
  have hlift (a : T.ring) (ha : (i₀ ≫ q).hom a ∈ L₀.plus) :
      ∃ b ∈ T.plus, (i₀ ≫ q).hom b = (i₀ ≫ q).hom a :=
    hQ.exists_plus_of_hull q hTplus hE i₀ hp₀ a ha
  have hq (x : P.ring) : q.hom (f.hom x) = g.hom x := congrArg (fun k : Q ⟶ P ↦ k.hom x) hf
  have hfg : (i₀ ≫ q) ≫ f = i₀ ≫ g := by rw [Category.assoc, hf]
  have halg (a : T.ring) (n : ℕ) : ∃ y : L₀.ring,
      l₀.1.relation.vle ((i₀ ≫ q).hom a - y) (((i₀ ≫ q) ≫ f).hom (P.parameter : P.ring) ^ n) ∧
      IsAlgebraic ((i₀ ≫ q) ≫ f).hom.range y := by
    rw [hfg]
    let u : T.ringˣ := Units.map f.hom.toMonoidHom P.parameter
    obtain ⟨k, b, hb⟩ := hdense ((↑(u ^ n)⁻¹ : T.ring) * a)
    obtain ⟨y, hy, hG⟩ := exists_algebraic_near hl₀ hL₀ i₀ (V k)
      ((V k).toBase.hom (P.parameter : P.ring) ^ n * b) n
    refine ⟨y, ?_, hG⟩
    have hk : (V k).point.hom ((V k).toBase.hom (P.parameter : P.ring)) = g.hom P.parameter :=
      congrArg (fun r : Q ⟶ P ↦ r.hom (P.parameter : P.ring)) (V k).fac
    have h₁ := l₀.1.relation.mul_vle_mul_left (l₀.2.2 _ (i₀.plus _ hb))
      ((i₀ ≫ g).hom (P.parameter : P.ring) ^ n)
    rw [one_mul] at h₁
    have e : (i₀ ≫ q).hom a - y = i₀.hom (q.hom ((↑(u ^ n)⁻¹ : T.ring) * a) - (V k).point.hom b) *
        (i₀ ≫ g).hom (P.parameter : P.ring) ^ n + ((i₀ ≫ (V k).point).hom
          ((V k).toBase.hom (P.parameter : P.ring) ^ n * b) - y) := by
      have h₂ : q.hom ((↑(u ^ n)⁻¹ : T.ring) * a) * g.hom (P.parameter : P.ring) ^ n = q.hom a := by
        rw [← hq, ← map_pow q.hom (f.hom _), ← map_mul]
        congr 1
        rw [mul_right_comm]
        change (↑(u ^ n)⁻¹ : T.ring) * (u : T.ring) ^ n * a = a
        rw [← Units.val_pow_eq_pow_val, Units.inv_mul, one_mul]
      change i₀.hom (q.hom a) - y =
        i₀.hom _ * i₀.hom (g.hom _) ^ n + (i₀.hom ((V k).point.hom _) - y)
      rw [map_mul (V k).point.hom, map_pow (V k).point.hom, hk, ← h₂]
      simp only [map_sub, map_mul, map_pow]
      ring
    rw [e]
    exact l₀.1.relation.vle_add h₁ hy
  have hroots (G : Polynomial P.ring) (hG : G.Monic) (hdG : ((i₀ ≫ q) ≫ f).hom G.discr ≠ 0)
      (r : L₀.ring) (hr : (G.map ((i₀ ≫ q) ≫ f).hom).eval r = 0) :
      ∃ a : T.ring, (i₀ ≫ q).hom a = r := by
    let _ := hl₀.1.toField
    have hdG' : i₀.hom (g.hom G.discr) ≠ 0 := by rw [← hq]; exact hdG
    obtain ⟨b, hb, hb'⟩ := hQ.exists_mul_eq_one hl₀ i₀ _ hdG'
    obtain ⟨s, hs⟩ := hQ.exists_splitting _ (G.map g.hom) (hG.map _) rfl
    have hG' : G.map ((i₀ ≫ q) ≫ f).hom = (G.map g.hom).map i₀.hom := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext fun x ↦ congrArg i₀.hom (hq x)
    rw [hG', hs, Polynomial.eval_map, Polynomial.eval₂_multiset_prod, Multiset.map_map,
      Multiset.prod_eq_zero_iff, Multiset.mem_map] at hr
    obtain ⟨t, ht, htr⟩ := hr
    have htr' : r = i₀.hom t := by
      simpa [sub_eq_zero] using htr
    obtain ⟨k, a, ha⟩ := hroot G (g.hom G.discr * b) t hG hb (by
      have : (G.map g.hom).eval t = 0 := by
        rw [hs, Polynomial.eval_multiset_prod, Multiset.map_map]
        exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨t, ht, by simp⟩)
      rw [this, mul_zero]) ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := hc k
    refine ⟨c.hom a, ?_⟩
    have : q.hom (c.hom a) = g.hom G.discr * b * t :=
      (congrArg (fun k : Q ⟶ (V _).space ↦ k.hom a) hc).trans ha
    change i₀.hom (q.hom (c.hom a)) = r
    rw [this, map_mul, hb', one_mul, htr']
  obtain ⟨a, ha⟩ := exists_root_of_dense_algebraic hl₀ hL₀ f (i₀ ≫ q) hinv₀ hlift halg hroots
    F hF hd
  exact ⟨a, (hu' _).trans ((congrArg u.hom ha).trans (map_zero _))⟩

end MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison
