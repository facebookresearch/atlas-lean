/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic

/-! # Four inverse branches of a cubic map over the five-adic integers -/

namespace MetaMathlibExt
open Filter Set
open scoped Topology
public local instance conradFivePrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private abbrev R :=
  ℤ_[5]

private abbrev k :=
  ZMod 5

/-- **A cubic map in two coordinates.**

The two polynomials define the map over both the five-adic integers and their residue rings. -/
@[expose]
public def conradFiveAdicCubicMap {A : Type*} [CommRing A] (z : A × A) : A × A :=
  (z.1 ^ 3 + z.1 * z.2 + 6 * z.2 ^ 3 - 1, z.1 ^ 2 * z.2 + z.1 * z.2 ^ 2 + 5 * z.2)

private abbrev F {A : Type*} [CommRing A] :=
  @conradFiveAdicCubicMap A _

private def red {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x : A × A) :=
  (f x.1, f x.2)

private lemma natural {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x : A × A) :
    red f (F x) = F (red f x) := by simp [red, F, conradFiveAdicCubicMap, map_ofNat]

private noncomputable abbrev ρ :=
  PadicInt.toZMod (p := 5)

private abbrev box {A : Type*} [CommRing A] (h : A →+* k) (b : k × k) :=
  {x : A × A | red h x = b}

private lemma compactSurj {X : Type*} [MetricSpace X] [CompactSpace X] (f : X → X)
    (h : Isometry f) : Function.Surjective f := by
  intro x; change x ∈ Set.range f; rw [← (isCompact_range h.continuous).isClosed.closure_eq];
  apply Metric.mem_closure_iff.mpr; intro ε E
  obtain ⟨a, s, S, T⟩ := CompactSpace.tendsto_subseq (fun n ↦ f^[n] x)
  obtain ⟨m, M⟩ := Metric.cauchySeq_iff.mp T.cauchySeq ε E
  have A := M m le_rfl (m + 1) (by omega); change dist (f^[s m] x) (f^[s (m + 1)] x) < ε at A
  obtain ⟨d, D⟩ := Nat.exists_eq_add_of_lt (S (by omega : m < m + 1)); rw [D] at A
  have I (n : ℕ) : Isometry (f^[n]) := by
    induction n with
    | zero => exact isometry_id
    | succ n ih => exact ih.comp h
  use f^[d + 1] x; refine ⟨⟨f^[d] x, (Function.iterate_succ_apply' ..).symm⟩, ?_⟩
  rw [show s m + d + 1 = s m + (d + 1) by omega, Function.iterate_add_apply,
    (I _).dist_eq] at A;
  exact A

private lemma normBound (a b x y : R) : ‖a * x + b * y‖ ≤ max ‖x‖ ‖y‖ := by
  apply (PadicInt.nonarchimedean _ _).trans; apply max_le <;> rw [norm_mul]
  · exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (le_max_left ..)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (le_max_right ..)

private lemma jac {x y u v : R} (X : ρ x = ρ u) (Y : ρ y = ρ v) (H : F (ρ x, ρ y) = 0) :
    max ‖(F (x, y)).1 - (F (u, v)).1‖ ‖(F (x, y)).2 - (F (u, v)).2‖ = max ‖x - u‖ ‖y - v‖ := by
  let a := x ^ 2 + x * u + u ^ 2 + y; let b := u + 6 * (y ^ 2 + y * v + v ^ 2);
  let c := (x + u) * y + y ^ 2; let d := u ^ 2 + u * (y + v) + 5
  let U := (F (x, y)).1 - (F (u, v)).1; let V := (F (x, y)).2 - (F (u, v)).2
  have A : U = a * (x - u) + b * (y - v) := by
    dsimp [U, a, b, F, conradFiveAdicCubicMap];
    ring
  have B : V = c * (x - u) + d * (y - v) := by
    dsimp [V, c, d, F, conradFiveAdicCubicMap];
    ring
  have chk :
    ∀ x y : k,
      F (x, y) = 0 →
        (x ^ 2 + x * x + x ^ 2 + y) * (x ^ 2 + x * (y + y) + 5) -
            (x + 6 * (y ^ 2 + y * y + y ^ 2)) * ((x + x) * y + y ^ 2) ≠
          0 :=
    by decide +kernel
  have E : ρ (a * d - b * c) ≠ 0 := by
    dsimp only [a, b, c, d];
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, ← X, ← Y]; exact chk _ _ H
  have J : IsUnit (a * d - b * c) := by
    by_contra K; apply E; change _ ∈ RingHom.ker ρ;
    rw [PadicInt.ker_toZMod]; exact K
  have W : (a * d - b * c) * (x - u) = d * U + (-b) * V := by rw [A, B]; ring
  have T : (a * d - b * c) * (y - v) = (-c) * U + a * V := by rw [A, B]; ring
  change max ‖U‖ ‖V‖ = _; apply le_antisymm
  · exact max_le (A ▸ normBound ..) (B ▸ normBound ..)
  · apply max_le
    · calc
        ‖x - u‖ = ‖(a * d - b * c) * (x - u)‖ := by
          rw [norm_mul, PadicInt.isUnit_iff.mp J, one_mul]
        _ ≤ _ := W ▸ normBound ..
    · calc
        ‖y - v‖ = ‖(a * d - b * c) * (y - v)‖ := by
          rw [norm_mul, PadicInt.isUnit_iff.mp J, one_mul]
        _ ≤ _ := T ▸ normBound ..

private lemma iso {b : k × k} (B : F b = 0) {x y : R × R} (X : red ρ x = b)
    (Y : red ρ y = b) : dist (F x) (F y) = dist x y := by
  rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm];
  exact
    jac (congrArg Prod.fst (X.trans Y.symm)) (congrArg Prod.snd (X.trans Y.symm))
      (show F (red ρ x) = 0 by rw [X, B])

private lemma redEq {x y : R} : ρ x = ρ y ↔ ‖x - y‖ ≤ (5 : ℝ)⁻¹ := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p];
  simpa using (PadicInt.norm_le_pow_iff_mem_span_pow (x - y) 1).symm

private noncomputable def rep (b : k × k) : R × R :=
  (b.1.val, b.2.val)

private lemma rep_spec (b : k × k) : red ρ (rep b) = b := by simp [red, rep]

private lemma bij (b : k × k) (B : F b = 0) : Set.BijOn F (box ρ b) (box ρ 0) := by
  let z := rep b
  have closed : IsClosed (box ρ b) := by
    have E : box ρ b = Metric.closedBall z (5 : ℝ)⁻¹ := by
      ext x; change red ρ x = b ↔ _;
      rw [← rep_spec b, Prod.ext_iff, Metric.mem_closedBall, Prod.dist_eq, max_le_iff,
        dist_eq_norm, dist_eq_norm];
      exact and_congr redEq redEq
    rw [E]; exact Metric.isClosed_closedBall
  let _ : CompactSpace (box ρ b) := isCompact_iff_compactSpace.mp closed.isCompact
  have into : MapsTo F (box ρ b) (box ρ 0) := fun x X ↦ by
    change red ρ (F x) = 0;
    rw [natural, show red ρ x = b from X, B]
  let g (x : box ρ b) : box ρ b :=
    ⟨F x.val + z, by
      change red ρ (F x.val + z) = b; have H := into x.prop;
      change red ρ (F x.val) = 0 at H;
      rw [show red ρ (F x.val + z) = red ρ (F x.val) + red ρ z by ext <;> simp [red], H,
        zero_add, rep_spec]⟩
  have G : Isometry g :=
    Isometry.of_dist_eq
      (fun x y ↦ by
        change dist (F x.val + z) (F y.val + z) = dist x.val y.val;
        rw [dist_add_right]; exact iso B x.prop y.prop)
  refine ⟨into, fun x X y Y E ↦ dist_eq_zero.mp (by rw [← iso B X Y, E, dist_self]), ?_⟩
  intro y Y;
  let t : box ρ b :=
    ⟨y + z, by
      change red ρ (y + z) = b;
      rw [show red ρ (y + z) = red ρ y + red ρ z by ext <;> simp [red],
        show red ρ y = 0 from Y, zero_add, rep_spec]⟩
  obtain ⟨x, X⟩ := compactSurj g G t;
  exact
    ⟨x.val, x.prop, add_right_cancel (show F x.val + z = y + z from congrArg Subtype.val X)⟩

private abbrev Q (n : ℕ) :=
  ZMod (5 ^ (n + 1))

private abbrev mod5 (n : ℕ) : Q n →+* k :=
  ZMod.castHom (dvd_pow_self _ (by omega)) _

private noncomputable abbrev π (n : ℕ) :=
  PadicInt.toZModPow (p := 5) (n + 1)

private lemma consistent (n : ℕ) (x : R) : mod5 n (π n x) = ρ x := by
  let t := (π n x).val;
  have E : π n x = π n (t : R) := by rw [map_natCast]; exact (ZMod.natCast_zmod_val _).symm
  have H : ((5 : R) ^ (n + 1)) ∣ x - t :=
    Ideal.mem_span_singleton.mp
      (by
        rw [←
          show RingHom.ker (π n) = Ideal.span {((5 : R) ^ (n + 1))} from
            PadicInt.ker_toZModPow _,
          RingHom.mem_ker, map_sub];
        exact sub_eq_zero.mpr E)
  have J : ρ (x - (t : R)) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton];
    exact (dvd_pow_self _ (by omega)).trans H
  rw [map_sub, map_natCast, sub_eq_zero] at J; rw [E, J, map_natCast, map_natCast]

private lemma representative (n : ℕ) (z : Q n × Q n) : ∃ x : R × R, red (π n) x = z :=
  ⟨(z.1.val, z.2.val), by simp [red]⟩

private lemma sameLevel (n : ℕ) (x y : R × R) :
    red (π n) x = red (π n) y ↔ dist x y ≤ (5 : ℝ) ^ (-(↑(n + 1) : ℤ)) := by
  have H (u v : R) : π n u = π n v ↔ ‖u - v‖ ≤ (5 : ℝ) ^ (-(↑(n + 1) : ℤ)) := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow];
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).symm
  rw [Prod.ext_iff, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm];
  exact and_congr (H ..) (H ..)

private lemma liftBoxes (n : ℕ) (x : R × R) : red (mod5 n) (red (π n) x) = red ρ x :=
  Prod.ext (consistent ..) (consistent ..)

private lemma bijLevel (n : ℕ) (b : k × k) (B : F b = 0) :
    Set.BijOn F (box (mod5 n) b) (box (mod5 n) 0) := by
  refine ⟨fun x H ↦ (natural _ x).trans ((congrArg F H).trans B), ?_, ?_⟩
  · intro x X y Y E; obtain ⟨u, rfl⟩ := representative n x;
    obtain ⟨v, rfl⟩ := representative n y
    have U := (liftBoxes n u).symm.trans X; have V := (liftBoxes n v).symm.trans Y
    apply (sameLevel ..).mpr; rw [← iso B U V, ← sameLevel, natural, natural]; exact E
  · intro y Y; obtain ⟨u, rfl⟩ := representative n y; have U := (liftBoxes n u).symm.trans Y;
    obtain ⟨x, X, E⟩ := (bij b B).surjOn U;
    exact ⟨red (π n) x, (liftBoxes ..).trans X, (natural _ x).symm.trans (congrArg _ E)⟩

private lemma fourBoxes (x : k × k) :
    F x = 0 ↔ x = (0, 1) ∨ x = (1, 0) ∨ x = (2, 3) ∨ x = (3, 2) :=
  (by decide +kernel :
      ∀ y : k × k, F y = 0 ↔ y = (0, 1) ∨ y = (1, 0) ∨ y = (2, 3) ∨ y = (3, 2))
    x

/-- **Four inverse branches on the five-adic residue boxes.**

The cubic map with coordinates $x^3+xy+6y^3-1$ and $x^2y+xy^2+5y$ has four branches above
$(5\mathbb Z_5)^2$. Their residue pairs are $(0,1),(1,0),(2,3),(3,2)$. On each box it
preserves the maximum distance and maps bijectively onto the target box. This bijection descends
to every finite precision; uniqueness in each box makes the solutions compatible under reduction.

Source: Keith Conrad, [A Multivariable Hensel's Lemma](https://kconrad.math.uconn.edu/blurbs/gradnumthy/multivarhensel.pdf#page=3),
Example 3.4. Conrad computes one lift of zero. The four inverse branches are derived here. -/
public theorem four_five_adic_cubic_inverse_branches :
    let r (x : ℤ_[5] × ℤ_[5]) := (PadicInt.toZMod x.1, PadicInt.toZMod x.2)
    let good (b : ZMod 5 × ZMod 5) := b = (0, 1) ∨ b = (1, 0) ∨ b = (2, 3) ∨ b = (3, 2)
    (∀ x : ℤ_[5] × ℤ_[5], r (conradFiveAdicCubicMap x) = 0 ↔ good (r x)) ∧
      ∀ b,
        good b →
          Set.BijOn conradFiveAdicCubicMap {x | r x = b} {y | r y = 0} ∧
            (∀ x y,
                r x = b →
                  r y = b →
                    dist (conradFiveAdicCubicMap x) (conradFiveAdicCubicMap y) = dist x y) ∧
              ∀ n : ℕ,
                let h := ZMod.castHom (dvd_pow_self 5 (by omega : n + 1 ≠ 0)) (ZMod 5)
                let q (x : ZMod (5 ^ (n + 1)) × ZMod (5 ^ (n + 1))) := (h x.1, h x.2)
                Set.BijOn conradFiveAdicCubicMap {x | q x = b} {y | q y = 0} :=
  by
  refine ⟨fun x ↦ (congrArg (· = 0) (natural ρ x)).to_iff.trans (fourBoxes _), ?_⟩;
  intro b B; have H := (fourBoxes _).mpr B;
  exact ⟨bij _ H, fun _ _ X Y ↦ iso H X Y, fun n ↦ bijLevel n b H⟩

/-- **The four roots modulo 625.**

At precision $5^4$ the zero fiber consists of $(595,301),(1,0),(132,403),(133,257)$.
These reduce to four different regular roots modulo five. -/
public theorem four_five_adic_roots_mod_625 (x : ZMod 625 × ZMod 625) :
    conradFiveAdicCubicMap x = 0 ↔
      x = (595, 301) ∨ x = (1, 0) ∨ x = (132, 403) ∨ x = (133, 257) := by
  let q := red (mod5 3);
  have uniq (z : Q 3 × Q 3) (Z : F z = 0) (X : F x = 0) (H : q x = q z) : x = z := by
    have B : F (q z) = 0 := (natural _ _).symm.trans (by rw [Z]; rfl);
    exact (bijLevel 3 (q z) B).injOn H rfl (X.trans Z.symm)
  constructor
  · intro H;
    have B : F (q x) = 0 :=
      (natural _ _).symm.trans
        (by change red (mod5 3) (conradFiveAdicCubicMap x) = 0; rw [H]; rfl);
    rcases (fourBoxes _).mp B with J | J | J | J
    · exact Or.inl (uniq _ (by decide) H J)
    · exact Or.inr (Or.inl (uniq _ (by decide) H J))
    · exact Or.inr (Or.inr (Or.inl (uniq _ (by decide) H J)))
    · exact Or.inr (Or.inr (Or.inr (uniq _ (by decide) H J)))
  · rintro (rfl | rfl | rfl | rfl) <;> decide +kernel

end MetaMathlibExt
