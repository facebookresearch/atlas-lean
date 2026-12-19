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
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # The value fibers of Gauss’s quintic at 241 -/
namespace MetaMathlibExt
namespace Gauss241
open Set
open scoped Topology
public instance gaussQuinticPrime241 : Fact (Nat.Prime 241) := ⟨by norm_num⟩
private abbrev k :=
  ZMod 241

private abbrev R :=
  ℤ_[241]

private abbrev f {T : Type*} [CommRing T] (x : T) :=
  x ^ 5 - 20 * x ^ 4 - 86 * x ^ 3 - 98 * x ^ 2 + 80 * x + 3

private abbrev dd {T : Type*} [CommRing T] (x y : T) :=
  x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4 -
          20 * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) -
        86 * (x ^ 2 + x * y + y ^ 2) -
      98 * (x + y) +
    80

private lemma subf {T : Type*} [CommRing T] (x y : T) : f x - f y = (x - y) * dd x y := by
  dsimp [f, dd]; ring

private lemma mapf {T U : Type*} [CommRing T] [CommRing U] (g : T →+* U) (x : T) :
    g (f x) = f (g x) := by simp [f, map_ofNat]

private noncomputable abbrev ρ :=
  PadicInt.toZMod (p := 241)

private lemma isod {x y : R} (H : ρ x = ρ y) : dist (f x) (f y) = dist x y := by
  have z : ρ (dd x y) ≠ 0 := by
    simp only [dd, map_add, map_mul, map_sub, map_pow, map_ofNat, H];
    exact (by decide +kernel : ∀ a : k, dd a a ≠ 0) _
  have u : IsUnit (dd x y) := by
    by_contra h; apply z; change _ ∈ RingHom.ker ρ;
    rw [PadicInt.ker_toZMod]; exact h
  rw [dist_eq_norm, dist_eq_norm, subf, norm_mul, PadicInt.isUnit_iff.mp u, mul_one]

private lemma redEq (x y : R) : ρ x = ρ y ↔ ‖x - y‖ ≤ (241 : ℝ)⁻¹ := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p];
  simpa using (PadicInt.norm_le_pow_iff_mem_span_pow (x - y) 1).symm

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

private lemma bij (b : k) : Set.BijOn f {x : R | ρ x = b} {y : R | ρ y = f b} := by
  let a : R := b.val; have A : ρ a = b := by simp [a]
  let B := {x : R | ρ x = b}
  have E : B = Metric.closedBall a (241 : ℝ)⁻¹ := by
    ext x; change (ρ x = b) ↔ _;
    rw [← A, Metric.mem_closedBall, dist_eq_norm, redEq]
  have : CompactSpace B :=
    isCompact_iff_compactSpace.mp (E ▸ Metric.isClosed_closedBall.isCompact)
  let g (x : B) : B :=
    ⟨f x.val - f a + a, by
      change ρ _ = b;
      rw [map_add, map_sub, mapf, mapf, show ρ x.val = b from x.prop, A, sub_self, zero_add]⟩
  have iso : Isometry g :=
    Isometry.of_dist_eq fun x y ↦ by
      change dist (f x.val - f a + a) (f y.val - f a + a) = _;
      rw [dist_add_right, dist_sub_right]; exact isod (x.prop.trans y.prop.symm)
  refine
    ⟨fun x X ↦ (mapf ρ x).trans (congrArg f X), fun x X y Y h ↦
      dist_eq_zero.mp (by rw [← isod (X.trans Y.symm), h, dist_self]), ?_⟩
  intro y Y;
  let t : B :=
    ⟨y - f a + a, by
      change ρ _ = b;
      rw [map_add, map_sub, mapf, A, show ρ y = f b from Y, sub_self, zero_add]⟩;
  obtain ⟨x, h⟩ := compactSurj g iso t;
  exact ⟨x.val, x.prop, sub_left_inj.mp (add_right_cancel (congrArg Subtype.val h))⟩

private abbrev Q (n : ℕ) :=
  ZMod (241 ^ (n + 1))

private abbrev red (n : ℕ) : Q n →+* k :=
  ZMod.castHom (dvd_pow_self _ (by omega)) _

private noncomputable abbrev π (n : ℕ) :=
  PadicInt.toZModPow (p := 241) (n + 1)

private lemma consistent (n : ℕ) (x : R) : red n (π n x) = ρ x := by
  let t := (π n x).val;
  have E : π n x = π n (t : R) := by rw [map_natCast]; exact (ZMod.natCast_zmod_val _).symm
  have H : ((241 : R) ^ (n + 1)) ∣ x - t :=
    Ideal.mem_span_singleton.mp
      (by
        rw [←
          show RingHom.ker (π n) = Ideal.span {((241 : R) ^ (n + 1))} from
            PadicInt.ker_toZModPow _,
          RingHom.mem_ker, map_sub];
        exact sub_eq_zero.mpr E)
  have J : ρ (x - (t : R)) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton];
    exact (dvd_pow_self _ (by omega)).trans H
  rw [map_sub, map_natCast, sub_eq_zero] at J; rw [E, J, map_natCast, map_natCast]

private lemma same (n : ℕ) (x y : R) :
    π n x = π n y ↔ dist x y ≤ (241 : ℝ) ^ (-(↑(n + 1) : ℤ)) := by
  rw [dist_eq_norm, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow];
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).symm

private lemma representative (n : ℕ) (x : Q n) : ∃ y : R, π n y = x :=
  ⟨x.val, by simp⟩

private lemma lev (n : ℕ) (b : k) :
    Set.BijOn f {x : Q n | red n x = b} {y : Q n | red n y = f b} := by
  refine ⟨fun x X ↦ (mapf _ x).trans (congrArg f X), ?_, ?_⟩
  · intro x X y Y h; obtain ⟨u, rfl⟩ := representative n x;
    obtain ⟨v, rfl⟩ := representative n y; apply (same n ..).mpr;
    rw [←
      isod (x := u) (y := v)
        (by rw [← consistent n u, ← consistent n v]; exact X.trans Y.symm),
      ← same n, mapf, mapf];
    exact h
  · intro y Y; obtain ⟨v, rfl⟩ := representative n y;
    obtain ⟨u, U, E⟩ := (bij b).surjOn (show ρ v = f b from (consistent n v).symm.trans Y);
    exact ⟨π n u, (consistent n u).trans U, (mapf ..).symm.trans (congrArg _ E)⟩

private lemma fiberEq {T : Type*} [CommRing T] (r : T →+* k)
    (h : ∀ b : k, Set.BijOn f {x : T | r x = b} {y : T | r y = f b}) (y : T) :
    Nat.card { x : T // f x = y } = Nat.card { b : k // f b = r y } := by
  let g (x : { x : T // f x = y }) : { b : k // f b = r y } :=
    ⟨r x.val, (mapf ..).symm.trans (congrArg r x.prop)⟩
  apply Nat.card_eq_of_bijective g; constructor
  · intro x x' H; apply Subtype.ext;
    apply (h (r x.val)).injOn rfl (congrArg Subtype.val H).symm;
    exact x.prop.trans x'.prop.symm
  · rintro ⟨b, B⟩; obtain ⟨v, V, E⟩ := (h b).surjOn (show r y = f b from B.symm);
    exact ⟨⟨v, E⟩, Subtype.ext V⟩

private abbrev sizes : k → ℕ := fun b ↦ (Finset.univ.filter fun a : k ↦ f a = b).card

private lemma shell_size (n : ℕ) (j : ℕ) :
    Nat.card { y : Q n // sizes (red n y) = j } =
      241 ^ n * Nat.card { b : k // sizes b = j } := by
  let e : Fin (241 ^ n) × k ≃ Q n :=
    (((Equiv.refl _).prodCongr (ZMod.finEquiv 241).symm.toEquiv).trans finProdFinEquiv).trans
      (ZMod.finEquiv _).toEquiv
  have E (a : Fin (241 ^ n) × k) : red n (e a) = a.2 := by
    rw [← ZMod.natCast_zmod_val (e a), map_natCast];
    have v : (e a).val = a.2.val + 241 * a.1.val := by
      have cm (u : ℕ) [NeZero u] (x : Fin (u * 241)) :
        ((ZMod.finEquiv (u * 241)) x).val = x.val := by
        cases u with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ u => rfl
      exact (cm _ _).trans (finProdFinEquiv_apply_val (a.1, (ZMod.finEquiv 241).symm a.2))
    rw [v]; simp [show (241 : k) = 0 by decide]
  let g : { y : Q n // sizes (red n y) = j } ≃ Fin (241 ^ n) × { b : k // sizes b = j } :=
    (e.symm.subtypeEquiv (q := fun a ↦ sizes a.2 = j)
          (fun y ↦ by rw [← E (e.symm y), e.apply_symm_apply])).trans
      ((Equiv.subtypeProdEquivSigmaSubtype
            (fun (_ : Fin (241 ^ n)) (b : k) ↦ sizes b = j)).trans
        (Equiv.sigmaEquivProd ..))
  rw [Nat.card_congr g, Nat.card_prod, Nat.card_fin]

private lemma cardk (b : k) : Nat.card { a : k // f a = b } = sizes b := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private def hist : Fin 6 → ℕ :=
  ![84, 96, 40, 20, 0, 1]

private lemma hdata (j : Fin 6) : Nat.card { b : k // sizes b = j.val } = hist j := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype];
  exact
    (by decide +kernel :
        ∀ i : Fin 6, (Finset.univ.filter (fun b : k ↦ sizes b = i.val)).card = hist i)
      j

private lemma exact_lev (n j : ℕ) :
    Nat.card { y : Q n // Nat.card { x : Q n // f x = y } = j } =
      241 ^ n * Nat.card { b : k // sizes b = j } := by
  have e (y : Q n) : Nat.card { x : Q n // f x = y } = sizes (red n y) :=
    (fiberEq _ (lev n) y).trans (cardk _)
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ by rw [e y])).trans (shell_size ..)

private def triple : Fin 5 → ℕ :=
  ![2 + 241 * 191 + 241 ^ 2 * 160, 3 + 241 * 238 + 241 ^ 2 * 16,
    4 + 241 * 192 + 241 ^ 2 * 221, 5 + 241 * 65 + 241 ^ 2 * 17, 6 + 241 * 37 + 241 ^ 2 * 65]

private lemma rootSpec (x : R) : f x = 0 → ∃ i : Fin 5, π 2 x = (triple i : Q 2) := by
  intro H; have r : f (ρ x) = 0 := by rw [← mapf, H, map_zero]
  have z := (by decide +kernel : ∀ a : k, f a = 0 → ∃ i : Fin 5, a = ↑(i.val + 2)) (ρ x) r;
  obtain ⟨i, I⟩ := z; use i
  apply (lev 2 ((i.val + 2 : ℕ) : k)).injOn ((consistent ..).trans I);
  · exact (by decide +kernel : ∀ i : Fin 5, red 2 (triple i : Q 2) = ((i.val + 2 : ℕ) : k)) i
  · rw [← mapf, H, map_zero]
    exact ((by decide +kernel : ∀ i : Fin 5, f (triple i : Q 2) = 0) i).symm

private lemma rootExist (i : Fin 5) : ∃ x : R, f x = 0 ∧ π 2 x = (triple i : Q 2) := by
  let b : k := ((i.val + 2 : ℕ) : k);
  have fb : f b = 0 := (by decide +kernel : ∀ i : Fin 5, f ((i.val + 2 : ℕ) : k) = 0) i
  obtain ⟨x, X, H⟩ := (bij b).surjOn (show ρ 0 = f b by rw [fb, map_zero]); use x, H;
  apply (lev 2 b).injOn ((consistent ..).trans X);
  · exact (by decide +kernel : ∀ i : Fin 5, red 2 (triple i : Q 2) = ((i.val + 2 : ℕ) : k)) i
  · rw [← mapf, H, map_zero]
    exact ((by decide +kernel : ∀ i : Fin 5, f (triple i : Q 2) = 0) i).symm

end Gauss241
open Gauss241

/-- **The value fibers of Gauss’s quintic at 241.**

Write $f(X)=X^5-20X^4-86X^3-98X^2+80X+3$. On each residue class in the 241-adic integers,
$f$ is an isometric bijection onto the class of its value. At precision $241^{n+1}$, the
numbers of target residues with zero, one, two, three, four and five preimages are,
respectively, $241^n$ times 84, 96, 40, 20, 0 and 1. A target has five preimages precisely
when its reduction modulo 241 is zero. This criterion also holds in the 241-adic integers.

Source: Keith Conrad, [Hensel’s Lemma](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf#page=24),
Appendix A, gives the five branches at zero. The derivative test and the count for every
target are derived here. -/
public theorem gauss_quintic_all_value_fibers_at_241 :
    let f {A : Type} [CommRing A] (x : A) : A :=
      x ^ 5 - 20 * x ^ 4 - 86 * x ^ 3 - 98 * x ^ 2 + 80 * x + 3
    (∀ b : ZMod 241,
        Set.BijOn (@f ℤ_[241] _) {x : ℤ_[241] | PadicInt.toZMod x = b}
            {y : ℤ_[241] | PadicInt.toZMod y = f b} ∧
          ∀ x y : ℤ_[241],
            PadicInt.toZMod x = b → PadicInt.toZMod y = b → dist (f x) (f y) = dist x y) ∧
      (∀ y : ℤ_[241], Nat.card { x : ℤ_[241] // f x = y } = 5 ↔ PadicInt.toZMod y = 0) ∧
        ∀ n : ℕ,
          let T := ZMod (241 ^ (n + 1));
          let size (y : T) := Nat.card { x : T // f x = y };
          (∀ j : Fin 6,
              Nat.card { y : T // size y = j.val } =
                241 ^ n * (![84, 96, 40, 20, 0, 1] : Fin 6 → ℕ) j) ∧
            (∀ y : T,
              size y = 5 ↔
                ZMod.castHom (dvd_pow_self 241 (by omega : n + 1 ≠ 0)) (ZMod 241) y = 0) := by
  have test : ∀ b : k, sizes b = 5 ↔ b = 0 := by decide +kernel
  refine
    ⟨fun b ↦ ⟨bij b, fun _ _ X Y ↦ isod (X.trans Y.symm)⟩, fun y ↦ ?_, fun n ↦
      ⟨fun j ↦ ?_, fun y ↦ ?_⟩⟩
  · change Nat.card { x : R // Gauss241.f x = y } = 5 ↔ _; rw [fiberEq ρ bij, cardk];
    exact test _
  · exact (exact_lev n j.val).trans (congrArg (241 ^ n * ·) (hdata j))
  · change Nat.card { x : Q n // Gauss241.f x = y } = 5 ↔ _; rw [fiberEq _ (lev n), cardk];
    exact test _

/-- **Three digits of each 241-adic zero of Gauss’s quintic.**

For the five zeros of $X^5-20X^4-86X^3-98X^2+80X+3$ over the 241-adic integers, the first
three digits, least significant first, are $(2,191,160)$, $(3,238,16)$, $(4,192,221)$,
$(5,65,17)$ and $(6,37,65)$. Every triple occurs and every zero gives one of these triples.

Source: Keith Conrad, [Hensel’s Lemma](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf#page=24),
Appendix A, gives the first two digits. The third digits follow by lifting once more. -/
public theorem gauss_quintic_three_digits_of_zeros :
    let V : Fin 5 → ℕ :=
      ![2 + 241 * 191 + 241 ^ 2 * 160, 3 + 241 * 238 + 241 ^ 2 * 16,
        4 + 241 * 192 + 241 ^ 2 * 221, 5 + 241 * 65 + 241 ^ 2 * 17,
        6 + 241 * 37 + 241 ^ 2 * 65]
    let f (x : ℤ_[241]) := x ^ 5 - 20 * x ^ 4 - 86 * x ^ 3 - 98 * x ^ 2 + 80 * x + 3
    (∀ x : ℤ_[241], f x = 0 → ∃ i : Fin 5, PadicInt.toZModPow 3 x = (V i : ZMod (241 ^ 3))) ∧
      (∀ i : Fin 5,
        ∃ x : ℤ_[241], f x = 0 ∧ PadicInt.toZModPow 3 x = (V i : ZMod (241 ^ 3))) :=
  ⟨rootSpec, rootExist⟩

end MetaMathlibExt
