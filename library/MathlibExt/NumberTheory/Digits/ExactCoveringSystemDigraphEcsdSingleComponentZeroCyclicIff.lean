/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraph
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.ZMod.UnitsCyclic
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeOneRelIso
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTwoNegTwoDescendants
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphNegTwoCyclicResidues

/-!
# Degree-2 ECSDs with one component and zero on a cycle

The edge relation `ecsdAdj` describes affine rules on the integers.
The theorem `ecsd_single_component_zero_cyclic_iff` classifies connectivity together
with a positive-length directed closed walk through zero for slopes in `{2, -2}`
and offsets with odd difference, excluding two negative slopes with difference
of absolute value one.

Statements from Dana Neidmann, [*Exact Covering System Digraphs of Degree 2 and
Non-Standard Binary Representations of
Integers*](https://math.colgate.edu/~integers/aa107/aa107.pdf),
INTEGERS 26 (2026), Article A107.
-/

namespace MetaMathlibExt

private theorem mapConnected (R S : ℤ → ℤ → Prop) (f : ℤ → ℤ)
    (hf : ∀ x y, R x y → S (f x) (f y)) (x y : ℤ)
    (h : Relation.EqvGen R x y) : Relation.EqvGen S (f x) (f y) := by
  induction h with
  | rel x y h => exact .rel _ _ (hf x y h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

private theorem connectedIso (R S : ℤ → ℤ → Prop) (e : R ≃r S)
    (h : ∀ x y, Relation.EqvGen R x y) : ∀ x y, Relation.EqvGen S x y := by
  intro x y
  simpa using mapConnected R S e (fun _ _ h => e.map_rel_iff.mpr h)
    (e.symm x) (e.symm y) (h _ _)

private theorem normalizedConnectedUnit (d₁ d₂ a : ℤ)
    (hd₁ : d₁ = 2 ∨ d₁ = -2) (hd₂ : d₂ = 2 ∨ d₂ = -2) (ha : Odd a)
    (hc : ∀ x y, Relation.EqvGen (ecsdAdj ![d₁, d₂] ![0, a]) x y) :
    a = 1 ∨ a = -1 := by
  have step (x y : ℤ) (h : ecsdAdj ![d₁, d₂] ![0, a] x y) :
      (a ∣ x ↔ a ∣ y) := by
    have hm : ∀ d : ℤ, (d = 2 ∨ d = -2) → (a ∣ d * x ↔ a ∣ x) := by
      intro d hd
      rcases hd with rfl | rfl
      · exact ha.isCoprime_two.dvd_mul_left_iff
      · simpa only [neg_mul, dvd_neg] using ha.isCoprime_two.dvd_mul_left_iff (z := x)
    rw [ecsdAdj_two] at h
    rcases h with h | h
    · rw [h, add_zero]
      exact (hm d₁ hd₁).symm
    · rw [h]
      have hadd : a ∣ d₂ * x + a ↔ a ∣ d₂ * x := by
        constructor
        · intro h
          simpa using dvd_sub h (dvd_refl a)
        · intro h
          exact dvd_add h (dvd_refl a)
      exact (hm d₂ hd₂).symm.trans hadd.symm
  have inv (x y : ℤ) (h : Relation.EqvGen (ecsdAdj ![d₁, d₂] ![0, a]) x y) :
      (a ∣ x ↔ a ∣ y) := by
    induction h with
    | rel x y h => exact step x y h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  obtain ⟨k, hk⟩ := (inv 0 1 (hc 0 1)).mp (dvd_zero a)
  exact Int.eq_one_or_neg_one_of_mul_eq_one hk.symm

private theorem positiveNotConnected (a₁ a₂ : ℤ) (ha : Odd (a₁ - a₂)) :
    ¬ ∀ x y, Relation.EqvGen (ecsdAdj ![2, 2] ![a₁, a₂]) x y := by
  intro hc
  obtain ⟨a, ha, ⟨e⟩⟩ := ecsd_type_one_relIso a₁ a₂ ha
  have hn := connectedIso _ _ e hc
  have hu := normalizedConnectedUnit 2 2 (-(a : ℤ)) (Or.inl rfl) (Or.inl rfl)
    (by
      have h : Odd (a : ℤ) := by exact_mod_cast ha
      exact h.neg) hn
  have h1 : a = 1 := by omega
  subst a
  have inv (x y : ℤ) (h : Relation.EqvGen (ecsdAdj ![2, 2] ![0, -(1 : ℤ)]) x y) :
      (x ≤ 0 ↔ y ≤ 0) := by
    induction h with
    | rel x y h => rw [ecsdAdj_two] at h; omega
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  have h := (inv 0 1 (hn 0 1)).mp (by omega)
  omega

private theorem mixedUnitConnected :
    ∀ x y, Relation.EqvGen (ecsdAdj ![2, -2] ![0, 1]) x y := by
  have reach (n : ℤ) : Relation.EqvGen (ecsdAdj ![2, -2] ![0, 1]) 0 n := by
    induction hn : n.natAbs using Nat.strong_induction_on generalizing n with
    | ind k ih =>
      by_cases h0 : n = 0
      · subst n
        exact .refl _
      by_cases hneg : n = -1
      · subst n
        exact .trans 0 1 (-1) (.rel _ _ ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by omega))))
          (.rel _ _ ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by omega))))
      by_cases he : n % 2 = 0
      · have heq : n = 2 * (n / 2) := by omega
        have hlt : (n / 2).natAbs < k := by
          have hna := Int.natCast_natAbs n
          have hpa := Int.natCast_natAbs (n / 2)
          rw [← hn]
          omega
        exact .trans _ _ _ (ih _ hlt _ rfl)
          (.rel _ _ ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by omega))))
      · have heq : n = -2 * ((1 - n) / 2) + 1 := by omega
        have hlt : ((1 - n) / 2).natAbs < k := by
          have hna := Int.natCast_natAbs n
          have hpa := Int.natCast_natAbs ((1 - n) / 2)
          rw [← hn]
          omega
        exact .trans _ _ _ (ih _ hlt _ rfl)
          (.rel _ _ ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr heq)))
  intro x y
  exact .trans _ _ _ (.symm _ _ (reach x)) (reach y)

private theorem mixedIff (a₁ a₂ : ℤ) (ha : Odd (a₁ - a₂)) :
    ((∀ x y, Relation.EqvGen (ecsdAdj ![2, -2] ![a₁, a₂]) x y) ∧
      Relation.TransGen (ecsdAdj ![2, -2] ![a₁, a₂]) 0 0) ↔
      a₁ = 0 ∧ (a₂ = 1 ∨ a₂ = -1) := by
  let b := 3 * a₁ + a₂
  have hb : Odd b := by rw [Int.odd_iff] at ha ⊢; dsimp [b]; omega
  have ho : (fun i : Fin 2 => ![a₁, a₂] i - (![2, -2] i - 1) * a₁) = ![0, b] := by
    ext i
    fin_cases i <;> simp [b]; ring
  have hiso : ∃ e : ecsdAdj ![2, -2] ![a₁, a₂] ≃r ecsdAdj ![2, -2] ![0, b],
      ∀ n, e n = n + a₁ := by
    have h := ecsdAdj_shift_relIso ![2, -2] ![a₁, a₂] a₁
    rw [ho] at h
    exact h
  obtain ⟨e, he⟩ := hiso
  constructor
  · rintro ⟨hc, hz⟩
    have hc' := connectedIso _ _ e hc
    have hu := normalizedConnectedUnit 2 (-2) b (Or.inl rfl) (Or.inr rfl) hb hc'
    have hz' : Relation.TransGen (ecsdAdj ![2, -2] ![0, b]) a₁ a₁ := by
      have h := Relation.TransGen.lift e (fun _ _ h => e.map_rel_iff.mpr h) _ _ hz
      change Relation.TransGen (ecsdAdj ![2, -2] ![0, b]) (e 0) (e 0) at h
      simpa only [he, zero_add] using h
    rcases hu with hb1 | hbn
    · rw [hb1] at hz'
      have hbounds := (ecsd_two_neg_two_cycles 1 (by decide)).2.1 a₁ |>.mp hz'
      have h0 : a₁ = 0 := by norm_num at hbounds; omega
      exact ⟨h0, Or.inl (by dsimp [b] at hb1; omega)⟩
    · rw [hbn] at hz'
      have ho : (fun i : Fin 2 => -![0, (-1 : ℤ)] i + (![2, -2] i - 1) * 0) =
          ![0, (1 : ℤ)] := by
        ext i
        fin_cases i <;> simp
      have hiso : ∃ f : ecsdAdj ![2, -2] ![0, (-1 : ℤ)] ≃r ecsdAdj ![2, -2] ![0, 1],
          ∀ n, f n = -n := by
        have h := ecsdAdj_neg_shift_relIso ![2, -2] ![0, (-1 : ℤ)] 0
        rw [ho] at h
        simpa only [add_zero] using h
      obtain ⟨f, hf⟩ := hiso
      have hz'' : Relation.TransGen (ecsdAdj ![2, -2] ![0, (1 : ℤ)]) (-a₁) (-a₁) := by
        have h := Relation.TransGen.lift f (fun _ _ h => f.map_rel_iff.mpr h) _ _ hz'
        change Relation.TransGen (ecsdAdj ![2, -2] ![0, (1 : ℤ)]) (f a₁) (f a₁) at h
        simpa only [hf] using h
      have hbounds := (ecsd_two_neg_two_cycles 1 (by decide)).2.1 (-a₁) |>.mp hz''
      have h0 : a₁ = 0 := by norm_num at hbounds; omega
      exact ⟨h0, Or.inr (by dsimp [b] at hbn; omega)⟩
  · rintro ⟨rfl, h | h⟩
    · subst a₂
      exact ⟨mixedUnitConnected, .single ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl rfl))⟩
    · subst a₂
      have ho : (fun i : Fin 2 => -![0, (1 : ℤ)] i + (![2, -2] i - 1) * 0) =
          ![0, (-1 : ℤ)] := by
        ext i
        fin_cases i <;> simp
      obtain ⟨f, _⟩ := ecsdAdj_neg_shift_relIso ![2, -2] ![0, (1 : ℤ)] 0
      have hc := connectedIso _ _ f mixedUnitConnected
      rw [ho] at hc
      exact ⟨hc, .single ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl rfl))⟩

private theorem negativeCyclicIff (b : ℤ) (q : ℕ) (hq : Odd q) (x : ℤ) :
    Relation.TransGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) x x ↔
      -(q : ℤ) ≤ 3 * x - b ∧ 3 * x - b ≤ 2 * q := by
  have hodd : Odd (3 * q) := (by decide : Odd (3 : ℕ)).mul hq
  have hcy := (ecsd_neg_two_neg_two_cycles (3 * q) hodd).2.1 (3 * x - b)
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hcy
  have mapEdge (u v : ℤ) (h : ecsdAdj ![-2, -2] ![b, b + (q : ℤ)] u v) :
      ecsdAdj ![-2, -2] ![0, 3 * (q : ℤ)] (3 * u - b) (3 * v - b) := by
    rw [ecsdAdj_two] at h ⊢
    rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  constructor
  · intro h
    have hw := Relation.TransGen.lift (fun u => 3 * u - b) mapEdge _ _ h
    have hb := hcy.mp hw
    omega
  · intro h
    have hw := hcy.mpr (by omega)
    have liftEdge (u v w : ℤ) (hu : u = 3 * w - b)
        (h : ecsdAdj ![-2, -2] ![0, 3 * (q : ℤ)] u v) :
        ∃ z : ℤ, v = 3 * z - b ∧ ecsdAdj ![-2, -2] ![b, b + (q : ℤ)] w z := by
      rw [ecsdAdj_two, hu] at h
      rcases h with h | h
      · exact ⟨-2 * w + b, by omega, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl rfl)⟩
      · exact ⟨-2 * w + b + q, by omega, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by omega))⟩
    have liftWalk (y : ℤ)
        (h : Relation.TransGen (ecsdAdj ![-2, -2] ![0, 3 * (q : ℤ)]) (3 * x - b) y) :
        ∃ z : ℤ, y = 3 * z - b ∧
          Relation.TransGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) x z := by
      induction h with
      | single he =>
        obtain ⟨z, hz, he⟩ := liftEdge _ _ x rfl he
        exact ⟨z, hz, .single he⟩
      | tail _ he ih =>
        obtain ⟨w, hw, hwalk⟩ := ih
        obtain ⟨z, hz, he⟩ := liftEdge _ _ w hw he
        exact ⟨z, hz, hwalk.tail he⟩
    obtain ⟨z, hz, hwalk⟩ := liftWalk _ hw
    have heq : z = x := by omega
    simpa only [heq] using hwalk

private theorem negativeConnectedNecessary (b : ℤ) (q : ℕ) (hq : Odd q) (hne : q ≠ 1)
    (hc : ∀ x y, Relation.EqvGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) x y) :
    (∃ m : ℕ, (q : ℤ) = 3 ^ m) ∧ ¬ 3 ∣ b ∧ ¬ 3 ∣ b + (q : ℤ) := by
  have primes (p : ℕ) (hp : p.Prime) (hd : p ∣ q) : p = 3 := by
    by_contra hp3
    have hcop : IsCoprime (p : ℤ) 3 := by
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using (Nat.coprime_primes hp Nat.prime_three).mpr hp3
    obtain ⟨v, w, hvw⟩ := hcop
    have ho : Odd (p : ℤ) := by exact_mod_cast hq.of_dvd_nat hd
    have hpd : (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast hd
    have step (x y : ℤ) (h : ecsdAdj ![-2, -2] ![b, b + (q : ℤ)] x y) :
        ((p : ℤ) ∣ 3 * x - b ↔ (p : ℤ) ∣ 3 * y - b) := by
      have hm : (p : ℤ) ∣ -2 * (3 * x - b) ↔ (p : ℤ) ∣ 3 * x - b := by
        simpa only [neg_mul, dvd_neg] using ho.isCoprime_two.dvd_mul_left_iff (z := 3 * x - b)
      rw [ecsdAdj_two] at h
      rcases h with rfl | rfl
      · have heq : 3 * (-2 * x + b) - b = -2 * (3 * x - b) := by ring
        rw [heq]
        exact hm.symm
      · have heq : 3 * (-2 * x + (b + (q : ℤ))) - b = -2 * (3 * x - b) + 3 * q := by ring
        rw [heq]
        have ht : (p : ℤ) ∣ 3 * (q : ℤ) := dvd_mul_of_dvd_right hpd _
        constructor
        · intro h
          exact dvd_add (hm.mpr h) ht
        · intro h
          apply hm.mp
          simpa using dvd_sub h ht
    have inv (x y : ℤ) (h : Relation.EqvGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) x y) :
        ((p : ℤ) ∣ 3 * x - b ↔ (p : ℤ) ∣ 3 * y - b) := by
      induction h with
      | rel x y h => exact step x y h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    have hx : (p : ℤ) ∣ 3 * (b * w) - b := by
      refine ⟨-b * v, ?_⟩
      have hw : w * 3 - 1 = -v * (p : ℤ) := by nlinarith only [hvw]
      calc
        3 * (b * w) - b = b * (w * 3 - 1) := by ring
        _ = b * (-v * (p : ℤ)) := by rw [hw]
        _ = (p : ℤ) * (-b * v) := by ring
    have hx1 := (inv (b * w) (b * w + 1) (hc _ _)).mp hx
    have hpdiv : (p : ℤ) ∣ 3 := by
      have h := dvd_sub hx1 hx
      have heq : (3 * (b * w + 1) - b) - (3 * (b * w) - b) = 3 := by ring
      rw [heq] at h
      exact h
    have hpn : p ∣ 3 := by exact_mod_cast hpdiv
    exact hp3 ((Nat.dvd_prime Nat.prime_three).mp hpn |>.resolve_left hp.ne_one)
  have heq := Nat.eq_prime_pow_of_unique_prime_dvd (ne_of_gt hq.pos) (fun hp hd => primes _ hp hd)
  have hpow : ∃ m : ℕ, (q : ℤ) = 3 ^ m := ⟨q.primeFactorsList.length, by exact_mod_cast heq⟩
  have h3q : (3 : ℤ) ∣ q := by
    obtain ⟨m, hm⟩ := hpow
    have hm0 : m ≠ 0 := by
      intro h
      simp only [h, pow_zero] at hm
      exact hne (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hm, pow_succ]
    exact dvd_mul_left _ _
  have nondiv (c : ℤ) (h : (3 : ℤ) ∣ c)
      (hc : ∀ x y, Relation.EqvGen (ecsdAdj ![-2, -2] ![c, c + (q : ℤ)]) x y) : False := by
    obtain ⟨k, rfl⟩ := h
    have ho : (fun i : Fin 2 => ![3 * k, 3 * k + (q : ℤ)] i -
        (![-2, (-2 : ℤ)] i - 1) * (-k)) = ![0, (q : ℤ)] := by
      ext i
      fin_cases i <;> simp
    obtain ⟨e, _⟩ := ecsdAdj_shift_relIso ![-2, -2] ![3 * k, 3 * k + (q : ℤ)] (-k)
    have hn := connectedIso _ _ e hc
    rw [ho] at hn
    have hu := normalizedConnectedUnit (-2) (-2) (q : ℤ) (Or.inr rfl) (Or.inr rfl)
      (by exact_mod_cast hq) hn
    have : q = 1 := by rcases hu with h | h <;> omega
    exact hne this
  have hb : ¬ (3 : ℤ) ∣ b := fun h => nondiv b h hc
  have hbq : ¬ (3 : ℤ) ∣ b + (q : ℤ) := by
    intro h
    exact hb (by simpa using dvd_sub h h3q)
  exact ⟨hpow, hb, hbq⟩

private theorem negativeReachCyclic (b : ℤ) (q : ℕ) (hq : Odd q) (n : ℤ) :
    ∃ x : ℤ, Relation.EqvGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) n x ∧
      Relation.TransGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) x x := by
  induction hn : (6 * n - 2 * b - (q : ℤ)).natAbs using Nat.strong_induction_on
      generalizing n with
  | ind k ih =>
    by_cases hcy : -(q : ℤ) ≤ 3 * n - b ∧ 3 * n - b ≤ 2 * q
    · exact ⟨n, .refl _, (negativeCyclicIff b q hq n).mpr hcy⟩
    have hp : 0 < (q : ℤ) := by exact_mod_cast hq.pos
    have ho : (q : ℤ) % 2 = 1 := by
      rw [← Int.odd_iff]
      exact_mod_cast hq
    have parent : ∃ p : ℤ, ecsdAdj ![-2, -2] ![b, b + (q : ℤ)] p n := by
      by_cases he : (n - b) % 2 = 0
      · exact ⟨(b - n) / 2, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by omega))⟩
      · exact ⟨(b + (q : ℤ) - n) / 2, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by omega))⟩
    obtain ⟨p, he⟩ := parent
    have hlt : (6 * p - 2 * b - (q : ℤ)).natAbs < k := by
      have hna := Int.natCast_natAbs (6 * n - 2 * b - (q : ℤ))
      have hpa := Int.natCast_natAbs (6 * p - 2 * b - (q : ℤ))
      rw [← hn]
      rw [ecsdAdj_two] at he
      rcases he with he | he <;> omega
    obtain ⟨x, hx, hxc⟩ := ih _ hlt p rfl
    exact ⟨x, .trans _ _ _ (.symm _ _ (.rel _ _ he)) hx, hxc⟩

private def negativeNext (b : ℤ) (q : ℕ) (x : ℤ) : ℤ :=
  if 2 * (3 * x - b) ≤ (q : ℤ) then -2 * x + b else -2 * x + b + q

private theorem negativeNextBounds (b : ℤ) (q : ℕ) (x : ℤ)
    (hx : -(q : ℤ) ≤ 3 * x - b ∧ 3 * x - b ≤ 2 * q) :
    -(q : ℤ) ≤ 3 * negativeNext b q x - b ∧
      3 * negativeNext b q x - b ≤ 2 * q := by
  unfold negativeNext
  split_ifs <;> omega

private theorem negativeNextEdge (b : ℤ) (q : ℕ) (x : ℤ) :
    ecsdAdj ![-2, -2] ![b, b + (q : ℤ)] x (negativeNext b q x) := by
  rw [ecsdAdj_two]
  unfold negativeNext
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (by omega)

private theorem negativeCyclicUnique (b : ℤ) (q : ℕ) (hq : Odd q)
    (h3q : (3 : ℤ) ∣ q) (hb : ¬ (3 : ℤ) ∣ b) (x y : ℤ)
    (hx : Relation.TransGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) x x)
    (hy : Relation.TransGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) y y)
    (he : x ≡ y [ZMOD q]) : x = y := by
  have hxb := (negativeCyclicIff b q hq x).mp hx
  have hyb := (negativeCyclicIff b q hq y).mp hy
  have strict (z : ℤ) (hz : -(q : ℤ) ≤ 3 * z - b ∧ 3 * z - b ≤ 2 * q) :
      -(q : ℤ) < 3 * z - b ∧ 3 * z - b < 2 * q := by
    have hl : 3 * z - b ≠ -(q : ℤ) := by
      intro h
      apply hb
      have : b = 3 * z + (q : ℤ) := by omega
      rw [this]
      exact dvd_add (dvd_mul_right _ _) h3q
    have hu : 3 * z - b ≠ 2 * (q : ℤ) := by
      intro h
      apply hb
      have : b = 3 * z - 2 * (q : ℤ) := by omega
      rw [this]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h3q _)
    omega
  have hx' := strict x hxb
  have hy' := strict y hyb
  have hdist : |x - y| < (q : ℤ) := by rw [abs_lt]; omega
  have hp : 0 < (q : ℤ) := by exact_mod_cast hq.pos
  have hd : (q : ℤ) ∣ x - y := he.symm.dvd
  have hn : (x - y).natAbs < (q : ℤ).natAbs := by
    have ha := Int.natCast_natAbs (x - y)
    have hqa := Int.natCast_natAbs (q : ℤ)
    rw [abs_of_pos hp] at hqa
    omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hn
  omega

private theorem negativeConnectedSufficient (b : ℤ) (q : ℕ) (hq : Odd q) (hne : q ≠ 1)
    (hm : ∃ m : ℕ, (q : ℤ) = 3 ^ m) (hb : ¬ (3 : ℤ) ∣ b) :
    ∀ x y, Relation.EqvGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) x y := by
  classical
  obtain ⟨m, hm⟩ := hm
  have hm0 : m ≠ 0 := by
    intro h
    simp only [h, pow_zero] at hm
    exact hne (by omega)
  have h3q : (3 : ℤ) ∣ q := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hm, pow_succ]
    exact dvd_mul_left _ _
  have ha : Odd (b - (b + (q : ℤ))) := by
    have ho : Odd (q : ℤ) := by exact_mod_cast hq
    simpa using ho.neg
  obtain ⟨x₀, hx₀, _⟩ := ecsd_neg_two_cyclic_residues b (b + (q : ℤ)) ha 0
  let v : ℕ → ℤ := fun k => (negativeNext b q)^[k] x₀
  have vsucc (k : ℕ) : v (k + 1) = negativeNext b q (v k) := by
    simp only [v, Function.iterate_succ_apply']
  have vc (k : ℕ) : Relation.TransGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) (v k) (v k) := by
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      rw [vsucc, negativeCyclicIff b q hq]
      exact negativeNextBounds b q _ ((negativeCyclicIff b q hq _).mp ih)
  have conn (k : ℕ) : Relation.EqvGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) x₀ (v k) := by
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      rw [vsucc]
      exact .trans _ _ _ ih (.rel _ _ (negativeNextEdge b q _))
  let N := 3 ^ (m + 1)
  have hn : N ≠ 0 := by dsimp [N]; positivity
  let : NeZero N := ⟨hn⟩
  let : NeZero q := ⟨ne_of_gt hq.pos⟩
  have hz : (((3 : ℤ) ^ (m + 1) : ℤ) : ZMod N) = 0 := by
    exact_mod_cast ZMod.natCast_self N
  have hzq : ((3 * (q : ℤ) : ℤ) : ZMod N) = 0 := by
    rw [hm, ← pow_succ']
    exact hz
  have nextphi (x : ℤ) : ((3 * negativeNext b q x - b : ℤ) : ZMod N) =
      -2 * ((3 * x - b : ℤ) : ZMod N) := by
    have heq : 3 * negativeNext b q x - b = -2 * (3 * x - b) ∨
        3 * negativeNext b q x - b = -2 * (3 * x - b) + 3 * q := by
      unfold negativeNext
      split_ifs
      · exact Or.inl (by ring)
      · exact Or.inr (by ring)
    rcases heq with heq | heq
    · rw [heq]
      push_cast
      ring
    · rw [heq, Int.cast_add, hzq, add_zero]
      push_cast
      ring
  have phi (k : ℕ) : ((3 * v k - b : ℤ) : ZMod N) =
      (-2 : ZMod N) ^ k * ((3 * x₀ - b : ℤ) : ZMod N) := by
    induction k with
    | zero => simp [v]
    | succ k ih => rw [vsucc, nextphi, ih, pow_succ]; ring
  have hnot : ¬ (3 : ℤ) ∣ 3 * x₀ - b := by
    intro h
    apply hb
    simpa using dvd_sub (dvd_mul_right (3 : ℤ) x₀) h
  have hcop : IsCoprime (3 * x₀ - b) (3 : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    apply hnot
    exact Int.natAbs_dvd_natAbs.mp (by simpa using h)
  have hunit : IsUnit ((3 * x₀ - b : ℤ) : ZMod N) := by
    have hh := (hcop.pow_right (n := m + 1)).map (Int.castRingHom (ZMod N))
    change IsCoprime ((3 * x₀ - b : ℤ) : ZMod N)
      (((3 : ℤ) ^ (m + 1) : ℤ) : ZMod N) at hh
    rw [hz] at hh
    exact isCoprime_zero_right.mp hh
  have hord : orderOf (-2 : ZMod N) = q := by
    have h := ZMod.orderOf_one_add_mul_prime Nat.prime_three (by decide) (-1) (by decide) m
    have hqn : q = 3 ^ m := by exact_mod_cast hm
    norm_num only [Nat.cast_ofNat, Int.cast_neg, Int.cast_one] at h
    simpa only [hqn] using h
  let f : Fin q → ZMod q := fun i => (v i : ZMod q)
  have hinj : Function.Injective f := by
    intro i j hij
    have he : v i ≡ v j [ZMOD q] := (ZMod.intCast_eq_intCast_iff _ _ _).mp hij
    have hmod : 3 * v i - b ≡ 3 * v j - b [ZMOD N] := by
      obtain ⟨t, ht⟩ := he.dvd
      apply Int.modEq_iff_dvd.mpr
      refine ⟨t, ?_⟩
      have hN : (N : ℤ) = 3 * (q : ℤ) := by
        dsimp [N]
        rw [hm, pow_succ']
      rw [hN]
      nlinarith [ht]
    have hp : (-2 : ZMod N) ^ (i : ℕ) = (-2 : ZMod N) ^ (j : ℕ) := by
      apply hunit.mul_right_cancel
      rw [← phi, ← phi]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (by change (i : ℕ) < orderOf (-2 : ZMod N); rw [hord]; exact i.isLt)
      (by change (j : ℕ) < orderOf (-2 : ZMod N); rw [hord]; exact j.isLt) hp
  have hsur : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩).2
  have allcyclic (x : ℤ)
      (hx : Relation.TransGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) x x) :
      Relation.EqvGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) x₀ x := by
    obtain ⟨i, hi⟩ := hsur (x : ZMod q)
    have he : v i ≡ x [ZMOD q] := (ZMod.intCast_eq_intCast_iff _ _ _).mp hi
    have heq := negativeCyclicUnique b q hq h3q hb (v i) x (vc i) hx he
    simpa only [heq] using conn i
  intro x y
  obtain ⟨u, hxu, hu⟩ := negativeReachCyclic b q hq x
  obtain ⟨w, hyw, hw⟩ := negativeReachCyclic b q hq y
  exact .trans _ _ _ (.trans _ _ _ hxu (.symm _ _ (allcyclic u hu)))
    (.trans _ _ _ (allcyclic w hw) (.symm _ _ hyw))

private theorem negativeConnectedIff (b : ℤ) (q : ℕ) (hq : Odd q) (hne : q ≠ 1) :
    (∀ x y, Relation.EqvGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) x y) ↔
      (∃ m : ℕ, (q : ℤ) = 3 ^ m) ∧ ¬ 3 ∣ b ∧ ¬ 3 ∣ b + (q : ℤ) := by
  constructor
  · exact negativeConnectedNecessary b q hq hne
  · rintro ⟨hm, hb, _⟩
    exact negativeConnectedSufficient b q hq hne hm hb

private theorem negativeOrderedIff (b : ℤ) (q : ℕ) (hq : Odd q) (hne : q ≠ 1) :
    ((∀ x y, Relation.EqvGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) x y) ∧
      Relation.TransGen (ecsdAdj ![-2, -2] ![b, b + (q : ℤ)]) 0 0) ↔
      (∃ m : ℕ, (q : ℤ) = 3 ^ m) ∧ ¬ 3 ∣ b ∧ ¬ 3 ∣ b + (q : ℤ) ∧
        max |b| |b + (q : ℤ)| ≤ 2 * q - 1 := by
  rw [negativeConnectedIff b q hq hne, negativeCyclicIff b q hq 0]
  have hp : 0 < (q : ℤ) := by exact_mod_cast hq.pos
  have strict (hm : ∃ m : ℕ, (q : ℤ) = 3 ^ m) (hb : ¬ 3 ∣ b) :
      (-((q : ℤ)) ≤ -b ∧ -b ≤ 2 * q) ↔ max |b| |b + (q : ℤ)| ≤ 2 * q - 1 := by
    obtain ⟨m, hm⟩ := hm
    have hm0 : m ≠ 0 := by
      intro h
      simp only [h, pow_zero] at hm
      have : q = 1 := by omega
      exact hne this
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hdiv : (3 : ℤ) ∣ q := by
      rw [hm, pow_succ]
      exact dvd_mul_left _ _
    have hl : b ≠ -2 * (q : ℤ) := by
      intro h
      apply hb
      rw [h]
      exact dvd_mul_of_dvd_right hdiv _
    have hu : b ≠ (q : ℤ) := by
      intro h
      exact hb (h ▸ hdiv)
    rw [max_le_iff, abs_le, abs_le]
    omega
  constructor
  · rintro ⟨⟨hm, hb, hc⟩, hz⟩
    exact ⟨hm, hb, hc, (strict hm hb).mp (by simpa using hz)⟩
  · rintro ⟨hm, hb, hc, hmax⟩
    exact ⟨⟨hm, hb, hc⟩, by simpa using (strict hm hb).mpr hmax⟩

private theorem negativeIff (a₁ a₂ : ℤ) (ha : Odd (a₁ - a₂))
    (hne : |a₁ - a₂| ≠ 1) :
    ((∀ x y, Relation.EqvGen (ecsdAdj ![-2, -2] ![a₁, a₂]) x y) ∧
      Relation.TransGen (ecsdAdj ![-2, -2] ![a₁, a₂]) 0 0) ↔
      (∃ m : ℕ, |a₁ - a₂| = 3 ^ m) ∧ ¬ 3 ∣ a₁ ∧ ¬ 3 ∣ a₂ ∧
        max |a₁| |a₂| ≤ 2 * |a₁ - a₂| - 1 := by
  let q := (a₁ - a₂).natAbs
  have hq : Odd q := ha.natAbs
  have hcast : (q : ℤ) = |a₁ - a₂| := Int.natCast_natAbs _
  have hq1 : q ≠ 1 := by intro h; apply hne; rw [← hcast, h]; rfl
  rcases le_total a₁ a₂ with hle | hle
  · have heq : a₂ = a₁ + (q : ℤ) := by
      rw [abs_of_nonpos (by omega)] at hcast
      omega
    have h := negativeOrderedIff a₁ q hq hq1
    rw [← heq, hcast] at h
    exact h
  · have heq : a₁ = a₂ + (q : ℤ) := by
      rw [abs_of_nonneg (by omega)] at hcast
      omega
    have h := negativeOrderedIff a₂ q hq hq1
    rw [← heq, hcast] at h
    have hswap : ecsdAdj ![-2, -2] ![a₁, a₂] = ecsdAdj ![-2, -2] ![a₂, a₁] := by
      funext x y
      simp only [ecsdAdj_two, or_comm]
    rw [hswap]
    simpa only [max_comm, and_assoc, and_left_comm, and_comm] using h

/-- **Degree-2 ECSDs with one component and $0$ on a cycle.** Let $d_1, d_2 \in \{2, -2\}$ and let
$a_1, a_2$ be integers with $a_1 - a_2$ odd, excluding the case $d_1 = d_2 = -2$ with
$|a_1 - a_2| = 1$. Consider the exact covering system digraph $G(d_1 n + a_1, d_2 n + a_2)$, with
an edge $m \to d_i m + a_i$ for every integer $m$ and $i = 1, 2$. It has a single component (any
two integers are joined by a path in its underlying undirected graph) and a directed walk of
positive length from $0$ back to $0$ if and only if one of the following holds: $d_1 = 2$,
$d_2 = -2$, $a_1 = 0$ and $a_2 = \pm 1$; or $d_1 = -2$, $d_2 = 2$, $a_2 = 0$ and $a_1 = \pm 1$;
or $d_1 = d_2 = -2$, $|a_1 - a_2| = 3^m$ for some integer $m \ge 0$, neither $a_1$ nor $a_2$ is
divisible by $3$, and $\max(|a_1|, |a_2|) \le 2|a_1 - a_2| - 1$.

The excluded case behaves differently: $G(-2n + 1, -2n + 2)$ has a single component and the
cycle $(0, 1)$, although $\max(1, 2) = 2 > 2 \cdot 1 - 1$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 17
(`integers-2026-A107-thm-17`). -/
public theorem ecsd_single_component_zero_cyclic_iff (d₁ d₂ a₁ a₂ : ℤ)
    (hd₁ : d₁ = 2 ∨ d₁ = -2) (hd₂ : d₂ = 2 ∨ d₂ = -2) (ha : Odd (a₁ - a₂))
    (hne : ¬ (d₁ = -2 ∧ d₂ = -2 ∧ |a₁ - a₂| = 1)) :
    ((∀ m n : ℤ, Relation.EqvGen (ecsdAdj ![d₁, d₂] ![a₁, a₂]) m n) ∧
        Relation.TransGen (ecsdAdj ![d₁, d₂] ![a₁, a₂]) 0 0) ↔
      (d₁ = 2 ∧ d₂ = -2 ∧ a₁ = 0 ∧ (a₂ = 1 ∨ a₂ = -1)) ∨
        (d₁ = -2 ∧ d₂ = 2 ∧ a₂ = 0 ∧ (a₁ = 1 ∨ a₁ = -1)) ∨
        (d₁ = -2 ∧ d₂ = -2 ∧ (∃ m : ℕ, |a₁ - a₂| = 3 ^ m) ∧ ¬ 3 ∣ a₁ ∧ ¬ 3 ∣ a₂ ∧
          max |a₁| |a₂| ≤ 2 * |a₁ - a₂| - 1) := by
  rcases hd₁ with rfl | rfl
  · rcases hd₂ with rfl | rfl
    · norm_num
      exact fun h => (positiveNotConnected a₁ a₂ ha h).elim
    · simpa using mixedIff a₁ a₂ ha
  · rcases hd₂ with rfl | rfl
    · have hswap : ecsdAdj ![-2, 2] ![a₁, a₂] = ecsdAdj ![2, -2] ![a₂, a₁] := by
        funext x y
        simp only [ecsdAdj_two, or_comm]
      have ha' : Odd (a₂ - a₁) := by simpa only [neg_sub] using ha.neg
      rw [hswap]
      simpa using mixedIff a₂ a₁ ha'
    · have hn : |a₁ - a₂| ≠ 1 := by simpa using hne
      simpa using negativeIff a₁ a₂ ha hn

end MetaMathlibExt
