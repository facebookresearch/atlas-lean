/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Assumptions.ModuleLWE

/-!
# Tests for decision Module-LWE

* The negacyclic ring `ℤ_q[X]/(X^n + 1)` has `q ^ n` elements for `q ≥ 1` and `n ≥ 1`.
* Degenerate cases: when the vectors of `R_q^m` form a one-point type, every distinguisher has
  decision Module-LWE advantage `0`; this covers `m = 0` samples and the modulus `q = 1`.
* A constant distinguisher has advantage `0` for all parameters and laws, so `DecisionModuleLWE`
  holds for the class of constant families: the assumption can hold.
* Non-vacuity: over `ℤ_2[X]/(X + 1)` with `m = d = 1`, the secret and the error both `0` and coins
  in `Unit`, the distinguisher "is `b = 0`?" outputs `1` on every real sample and with probability
  at most `1/2` on random ones, so `DecisionModuleLWE` fails for the class of all families.
* A nonzero product: with the secret the all-ones vector instead, the same distinguisher outputs
  `1` in the real experiment with probability `1/2`, since `A *ᵥ 1 = 0` only for `A = 0`.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions.ModuleLWETests

open Finset Cslib.Crypto.Framework Cslib.Crypto.PublicKey.Assumptions
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
open scoped Matrix

/-- A game that ignores its sample has the constant outcome. -/
private theorem map_const' {α : Type*} (p : PMF α) (b : Bool) : p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const p b

/-- For `q ≥ 1` and `n ≥ 1`, the negacyclic ring `ℤ_q[X]/(X^n + 1)` has `q ^ n` elements. -/
theorem card_negacyclicRing (q n : ℕ) [NeZero q] [NeZero n] :
    Fintype.card (NegacyclicRing (ZMod q) n) = q ^ n := by
  rw [Fintype.card_congr (NegacyclicRing.coeffEquiv (ZMod q) n).toEquiv]
  simp [ZMod.card]

/-- For `n ≥ 1`, `q ≥ 1`, all `m` and `d`, all secret and error laws and coins in a finite
nonempty type `S`: when `R_q^m` has at most one element, every distinguisher has decision
Module-LWE advantage `0`. -/
theorem mlweAdvantage_eq_zero_of_subsingleton {n q m d : ℕ} [NeZero n] [NeZero q] {S : Type*}
    [Fintype S] [Nonempty S] [Subsingleton (Fin m → NegacyclicRing (ZMod q) n)]
    (χs : PMF (Fin d → NegacyclicRing (ZMod q) n)) (χe : PMF (Fin m → NegacyclicRing (ZMod q) n))
    (D : Matrix (Fin m) (Fin d) (NegacyclicRing (ZMod q) n) →
      (Fin m → NegacyclicRing (ZMod q) n) → S → Bool) :
    mlweAdvantage χs χe D = 0 := by
  have hD : ∀ A v c, D A v c = D A 0 c := fun A v c => by rw [Subsingleton.elim v 0]
  let _ : Unique (Fin m → NegacyclicRing (ZMod q) n) := uniqueOfSubsingleton 0
  let g : Matrix (Fin m) (Fin d) (NegacyclicRing (ZMod q) n) × S → Bool := fun ω => D ω.1 0 ω.2
  have hreal : mlweReal χs χe D = (uniformOfFintype _).map g := by
    have : (fun ω : Matrix (Fin m) (Fin d) (NegacyclicRing (ZMod q) n) × S =>
        χs.bind fun s => χe.map fun e => D ω.1 (ω.1 *ᵥ s + e) ω.2) =
        fun ω => PMF.pure (g ω) := by
      funext ω
      simp only [hD ω.1 (ω.1 *ᵥ _ + _), map_const', PMF.bind_const, g]
    rw [mlweReal, this]
    exact PMF.bind_pure_comp _ _
  have hrand : mlweRand D = (uniformOfFintype _).map g := by
    let e := Equiv.prodCongr (Equiv.refl (Matrix (Fin m) (Fin d) (NegacyclicRing (ZMod q) n)))
      (Equiv.uniqueProd S (Fin m → NegacyclicRing (ZMod q) n))
    have : (fun ω : Matrix (Fin m) (Fin d) (NegacyclicRing (ZMod q) n) ×
        (Fin m → NegacyclicRing (ZMod q) n) × S => D ω.1 ω.2.1 ω.2.2) = g ∘ e := by
      funext ω
      simp [hD ω.1 ω.2.1, g, e]
    rw [mlweRand, this, ← PMF.map_comp, uniformOfFintype_map_equiv]
  rw [mlweAdvantage, hreal, hrand, advantage_self]

/-- With `m = 0` samples, every distinguisher has decision Module-LWE advantage `0`. -/
example {n q d : ℕ} [NeZero n] [NeZero q] {S : Type*} [Fintype S] [Nonempty S]
    (χs : PMF (Fin d → NegacyclicRing (ZMod q) n)) (χe : PMF (Fin 0 → NegacyclicRing (ZMod q) n))
    (D : Matrix (Fin 0) (Fin d) (NegacyclicRing (ZMod q) n) →
      (Fin 0 → NegacyclicRing (ZMod q) n) → S → Bool) :
    mlweAdvantage χs χe D = 0 :=
  mlweAdvantage_eq_zero_of_subsingleton χs χe D

/-- With the modulus `q = 1`, every distinguisher has decision Module-LWE advantage `0`. -/
example {n m d : ℕ} [NeZero n] {S : Type*} [Fintype S] [Nonempty S]
    (χs : PMF (Fin d → NegacyclicRing (ZMod 1) n)) (χe : PMF (Fin m → NegacyclicRing (ZMod 1) n))
    (D : Matrix (Fin m) (Fin d) (NegacyclicRing (ZMod 1) n) →
      (Fin m → NegacyclicRing (ZMod 1) n) → S → Bool) :
    mlweAdvantage χs χe D = 0 := by
  have : Subsingleton (NegacyclicRing (ZMod 1) n) :=
    (NegacyclicRing.coeffEquiv (ZMod 1) n).toEquiv.subsingleton
  exact mlweAdvantage_eq_zero_of_subsingleton χs χe D

/-- For all parameters and laws and coins in a finite nonempty type `S`, a constant distinguisher
has decision Module-LWE advantage `0`. -/
example {n q m d : ℕ} [NeZero n] [NeZero q] {S : Type*} [Fintype S] [Nonempty S]
    (χs : PMF (Fin d → NegacyclicRing (ZMod q) n)) (χe : PMF (Fin m → NegacyclicRing (ZMod q) n))
    (b : Bool) :
    mlweAdvantage χs χe (fun (_ : Matrix (Fin m) (Fin d) (NegacyclicRing (ZMod q) n))
      (_ : Fin m → NegacyclicRing (ZMod q) n) (_ : S) => b) = 0 := by
  simp [mlweAdvantage, mlweReal, mlweRand, advantage, map_const']

/-- Over `ℤ_2[X]/(X + 1)` with `m = d = 1` and coins in `Unit`, the distinguisher that outputs `1`
when `b = 0`. -/
noncomputable def isZero : Matrix (Fin 1) (Fin 1) (NegacyclicRing (ZMod 2) 1) →
    (Fin 1 → NegacyclicRing (ZMod 2) 1) → Unit → Bool :=
  fun _ b _ => decide (b = 0)

/-- Over `ℤ_2[X]/(X + 1)` with `m = d = 1`, the secret and the error both `0` and coins in
`Unit`, `isZero` has decision Module-LWE advantage at least `1/2`: it outputs `1` on every real
sample, and on a random one only when the uniform vector `u` is `0`, which has probability
`1/2`. -/
theorem half_le_mlweAdvantage_isZero :
    1 / 2 ≤ mlweAdvantage (PMF.pure 0) (PMF.pure 0) isZero := by
  classical
  have hreal : winProb (mlweReal (PMF.pure 0) (PMF.pure 0) isZero) = 1 := by
    have : (fun ω : Matrix (Fin 1) (Fin 1) (NegacyclicRing (ZMod 2) 1) × Unit =>
        (PMF.pure (0 : Fin 1 → NegacyclicRing (ZMod 2) 1)).bind fun s =>
          (PMF.pure (0 : Fin 1 → NegacyclicRing (ZMod 2) 1)).map fun e =>
            isZero ω.1 (ω.1 *ᵥ s + e) ω.2) = fun _ => PMF.pure true := by
      funext ω
      simp [isZero, PMF.pure_map]
    rw [mlweReal, this, PMF.bind_const, winProb_pure, ite_eq_left rfl]
  have hsub : (univ.filter fun ω : Matrix (Fin 1) (Fin 1) (NegacyclicRing (ZMod 2) 1) ×
      (Fin 1 → NegacyclicRing (ZMod 2) 1) × Unit => isZero ω.1 ω.2.1 ω.2.2 = true) ⊆
      univ.image fun ω : Matrix (Fin 1) (Fin 1) (NegacyclicRing (ZMod 2) 1) × Unit =>
        (ω.1, (0 : Fin 1 → NegacyclicRing (ZMod 2) 1), ω.2) := by
    rintro ⟨A, b, c⟩ h
    have hb : b = 0 := by simpa [isZero] using h
    exact mem_image.mpr ⟨(A, c), mem_univ _, by simp [hb]⟩
  have hcount := (card_le_card hsub).trans card_image_le
  rw [card_univ] at hcount
  have hrand : winProb (mlweRand isZero) ≤ 1 / 2 := by
    rw [mlweRand, winProb_map_uniform]
    set M := Fintype.card (Matrix (Fin 1) (Fin 1) (NegacyclicRing (ZMod 2) 1))
    have hM : (0 : ℝ) < M := by exact_mod_cast Fintype.card_pos
    simp only [Fintype.card_prod, Fintype.card_fun, card_negacyclicRing, Fintype.card_fin,
      Fintype.card_unit, mul_one, pow_one] at hcount ⊢
    have hcount' : ((univ.filter fun ω : Matrix (Fin 1) (Fin 1) (NegacyclicRing (ZMod 2) 1) ×
        (Fin 1 → NegacyclicRing (ZMod 2) 1) × Unit => isZero ω.1 ω.2.1 ω.2.2 = true).card : ℝ) ≤
        M := by exact_mod_cast hcount
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  rw [mlweAdvantage, advantage, hreal]
  rw [abs_of_nonneg (by linarith [winProb_le_one (mlweRand isZero)])]
  linarith

/-- Over `ℤ_2[X]/(X + 1)` with `m = d = 1`, the secret the all-ones vector `1`, the error `0` and
coins in `Unit`, the real sample is `(A, A *ᵥ 1)` and `A *ᵥ 1 = 0` only for `A = 0`, so `isZero`
outputs `1` in the real experiment with probability `1/2`, not `1` as with the secret `0`: the term
`A *ᵥ s` is not always `0`. -/
theorem winProb_mlweReal_one_isZero :
    winProb (mlweReal (PMF.pure 1) (PMF.pure 0) isZero) = 1 / 2 := by
  classical
  have hA : ∀ A : Matrix (Fin 1) (Fin 1) (NegacyclicRing (ZMod 2) 1),
      A *ᵥ (1 : Fin 1 → NegacyclicRing (ZMod 2) 1) = 0 ↔ A = 0 := by
    intro A
    constructor
    · intro h
      ext i j
      fin_cases i
      fin_cases j
      simpa [Matrix.mulVec, dotProduct] using congrFun h 0
    · rintro rfl
      simp
  have : (fun ω : Matrix (Fin 1) (Fin 1) (NegacyclicRing (ZMod 2) 1) × Unit =>
      (PMF.pure (1 : Fin 1 → NegacyclicRing (ZMod 2) 1)).bind fun s =>
        (PMF.pure (0 : Fin 1 → NegacyclicRing (ZMod 2) 1)).map fun e =>
          isZero ω.1 (ω.1 *ᵥ s + e) ω.2) = fun ω => PMF.pure (decide (ω.1 = 0)) := by
    funext ω
    simp [isZero, PMF.pure_map, hA]
  rw [mlweReal, this]
  rw [show ((uniformOfFintype (Matrix (Fin 1) (Fin 1) (NegacyclicRing (ZMod 2) 1) × Unit)).bind
      fun ω => PMF.pure (decide (ω.1 = 0))) =
      (uniformOfFintype _).map fun ω :
        Matrix (Fin 1) (Fin 1) (NegacyclicRing (ZMod 2) 1) × Unit => decide (ω.1 = 0)
      from PMF.bind_pure_comp _ _]
  rw [winProb_map_uniform]
  have hfilter : (univ.filter fun ω : Matrix (Fin 1) (Fin 1) (NegacyclicRing (ZMod 2) 1) × Unit =>
      decide (ω.1 = 0) = true) = {(0, ())} := by
    ext ⟨A, c⟩
    simp
  have hM : Fintype.card (Matrix (Fin 1) (Fin 1) (NegacyclicRing (ZMod 2) 1)) = 2 := by
    rw [Fintype.card_congr (Matrix.of (m := Fin 1) (n := Fin 1)
      (α := NegacyclicRing (ZMod 2) 1)).symm]
    simp [card_negacyclicRing]
  rw [hfilter, card_singleton, Fintype.card_prod, hM, Fintype.card_unit]
  norm_num

/-- **Non-vacuity of the decision Module-LWE assumption.** Over `ℤ_2[X]/(X + 1)` with
`m = d = 1`, the secret and the error both `0` and coins in `Unit` for every `κ`, the decision
Module-LWE assumption fails for the class of all distinguisher families: the constant family
`isZero` has advantage at least `1/2` for every `κ`. -/
example : ¬ DecisionModuleLWE (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
    (fun _ => Unit) (fun _ => True) :=
  fun h => not_negligibleAdv_const (by norm_num : (0 : ℝ) < 1 / 2)
    ((h (fun _ => isZero) trivial).mono fun _ => half_le_mlweAdvantage_isZero)

/-- Over `ℤ_2[X]/(X + 1)` with `m = d = 1`, the secret and the error both `0` and coins in
`Unit`, the decision Module-LWE assumption holds for the class of constant distinguisher families,
whose advantage is `0`. -/
example : DecisionModuleLWE (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
    (fun _ => Unit) (fun D => ∀ κ, ∃ b, D κ = fun _ _ _ => b) := by
  intro D hD
  refine negligibleAdv_zero.mono fun κ => ?_
  obtain ⟨b, hb⟩ := hD κ
  simp [hb, mlweAdvantage, mlweReal, mlweRand, advantage, map_const']

end Cslib.Crypto.PublicKey.Assumptions.ModuleLWETests
