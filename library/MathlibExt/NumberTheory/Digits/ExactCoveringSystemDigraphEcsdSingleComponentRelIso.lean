/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraph
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Logic.Relation
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

/-!
# Single-component degree-2 exact covering system digraphs

The theorem classifies connected integer affine digraphs with slopes in `{2, -2}`
and an odd difference between their offsets. Translation and reflection reduce
the offsets, and divisibility invariants restrict the normal forms. A sign
invariant excludes the case of two positive slopes.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Proposition 2
(`integers-2026-A107-prop-2`).
-/

namespace MetaMathlibExt

@[expose] public section

private theorem connected_invariant (R : ℤ → ℤ → Prop) (P : ℤ → Prop)
    (h : ∀ m n, Relation.EqvGen R m n)
    (hp : ∀ m n, R m n → (P m ↔ P n)) (m n : ℤ) : P m ↔ P n := by
  have he : Equivalence (fun m n => P m ↔ P n) :=
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  exact he.eqvGen_iff.mp ((h m n).mono hp)

private theorem connected_transport (R S : ℤ → ℤ → Prop) (e : R ≃r S)
    (h : ∀ m n, Relation.EqvGen R m n) : ∀ m n, Relation.EqvGen S m n := by
  have hm : ∀ m n, Relation.EqvGen R m n → Relation.EqvGen S (e m) (e n) := by
    intro m n hmn
    induction hmn with
    | rel m n hmn => exact .rel _ _ (e.map_rel_iff.mpr hmn)
    | refl m => exact .refl _
    | symm m n _ ih => exact .symm _ _ ih
    | trans m n k _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  intro m n
  simpa using hm (e.symm m) (e.symm n) (h _ _)

private theorem zero_offset_unit (d₁ d₂ b : ℤ)
    (hd₁ : d₁ = 2 ∨ d₁ = -2) (hd₂ : d₂ = 2 ∨ d₂ = -2) (hb : Odd b)
    (h : ∀ m n, Relation.EqvGen (ecsdAdj ![d₁, d₂] ![0, b]) m n) :
    b = 1 ∨ b = -1 := by
  have hd : ∀ d : ℤ, d = 2 ∨ d = -2 → ∀ m : ℤ, (b ∣ d * m ↔ b ∣ m) := by
    intro d hd m
    rcases hd with rfl | rfl
    · exact hb.isCoprime_two.dvd_mul_left_iff
    · simpa only [neg_mul, dvd_neg] using hb.isCoprime_two.dvd_mul_left_iff (z := m)
  have hp : ∀ m n, ecsdAdj ![d₁, d₂] ![0, b] m n → ((b ∣ m) ↔ b ∣ n) := by
    intro m n hmn
    rcases (ecsdAdj_two _ _ _ _ _ _).mp hmn with rfl | rfl
    · simpa only [add_zero] using (hd d₁ hd₁ m).symm
    · simpa only [dvd_add_self_right] using (hd d₂ hd₂ m).symm
  have hb1 : b ∣ (1 : ℤ) :=
    (connected_invariant _ (b ∣ ·) h hp 0 1).mp (dvd_zero _)
  exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hb1)

private theorem positive_slopes_disconnected (b : ℤ) (hb : b = 1 ∨ b = -1)
    (h : ∀ m n, Relation.EqvGen (ecsdAdj ![2, 2] ![0, b]) m n) : False := by
  rcases hb with rfl | rfl
  · have hp : ∀ m n, ecsdAdj ![2, 2] ![0, 1] m n → (0 ≤ m ↔ 0 ≤ n) := by
      intro m n hmn
      rw [ecsdAdj_two] at hmn
      omega
    have hi := (connected_invariant _ (0 ≤ ·) h hp 0 (-1)).mp (by omega)
    omega
  · have hp : ∀ m n, ecsdAdj ![2, 2] ![0, -1] m n → (m ≤ 0 ↔ n ≤ 0) := by
      intro m n hmn
      rw [ecsdAdj_two] at hmn
      omega
    have hi := (connected_invariant _ (· ≤ 0) h hp 0 1).mp (by omega)
    omega

private theorem one_offset_parameter (a : ℤ) (ha : Even a) (ham : a % 3 = 2)
    (h : ∀ m n, Relation.EqvGen (ecsdAdj ![-2, -2] ![1, a]) m n) :
    a = 0 ∨ a = 2 := by
  have hb : Odd (a - 1) := by
    rw [Int.even_iff] at ha
    rw [Int.odd_iff]
    omega
  have hp : ∀ m n, ecsdAdj ![-2, -2] ![1, a] m n →
      ((a - 1 ∣ 3 * m - 1) ↔ a - 1 ∣ 3 * n - 1) := by
    intro m n hmn
    have hm : (a - 1 ∣ -2 * (3 * m - 1)) ↔ a - 1 ∣ 3 * m - 1 := by
      simpa only [neg_mul, dvd_neg] using
        hb.isCoprime_two.dvd_mul_left_iff (z := 3 * m - 1)
    rcases (ecsdAdj_two _ _ _ _ _ _).mp hmn with rfl | rfl
    · have he : 3 * (-2 * m + 1) - 1 = -2 * (3 * m - 1) := by ring
      rw [he, hm]
    · have he : 3 * (-2 * m + a) - 1 = -2 * (3 * m - 1) + 3 * (a - 1) := by ring
      rw [he, dvd_add_left (dvd_mul_left _ _), hm]
  have haeq : 3 * (-(a / 3)) - 1 = -(a - 1) := by omega
  have ht : a - 1 ∣ 3 * (-(a / 3)) - 1 := by
    rw [haeq]
    exact dvd_neg.mpr (dvd_refl _)
  have hu := (connected_invariant _ (fun m => a - 1 ∣ 3 * m - 1) h hp (-(a / 3)) 0).mp ht
  have hu1 : a - 1 ∣ (1 : ℤ) := by simpa using hu
  have hunit := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hu1)
  omega

private theorem mixed_slopes_connected (x y : ℤ) (ha : Odd (x - y))
    (h : ∀ m n, Relation.EqvGen (ecsdAdj ![2, -2] ![x, y]) m n) :
    Nonempty (ecsdAdj ![2, -2] ![x, y] ≃r ecsdAdj ![2, -2] ![0, 1]) := by
  let b : ℤ := y + 3 * x
  obtain ⟨e, _⟩ := ecsdAdj_shift_relIso ![2, -2] ![x, y] x
  have hoff : (fun i : Fin 2 => ![x, y] i - (![2, -2] i - 1) * x) = ![0, b] := by
    apply funext
    rw [Fin.forall_fin_two]
    constructor <;> dsimp [b] <;> omega
  rw [hoff] at e
  have hb : Odd b := by
    rw [Int.odd_iff] at ha ⊢
    dsimp [b]
    omega
  have hc := connected_transport _ _ e h
  rcases zero_offset_unit 2 (-2) b (Or.inl rfl) (Or.inr rfl) hb hc with hb | hb
  · rw [hb] at e
    exact ⟨e⟩
  · rw [hb] at e
    refine ⟨e.trans ⟨Equiv.neg ℤ, ?_⟩⟩
    intro m n
    change ecsdAdj ![2, -2] ![0, 1] (-m) (-n) ↔ ecsdAdj ![2, -2] ![0, -1] m n
    rw [ecsdAdj_two, ecsdAdj_two]
    omega

private theorem negative_zero_connected (x y : ℤ) (ha : Odd (x - y)) (hx : x % 3 = 0)
    (h : ∀ m n, Relation.EqvGen (ecsdAdj ![-2, -2] ![x, y]) m n) :
    Nonempty (ecsdAdj ![-2, -2] ![x, y] ≃r ecsdAdj ![-2, -2] ![1, 0]) := by
  let k : ℤ := -(x / 3)
  let b : ℤ := y + 3 * k
  obtain ⟨e, _⟩ := ecsdAdj_shift_relIso ![-2, -2] ![x, y] k
  have hoff : (fun i : Fin 2 => ![x, y] i - (![-2, -2] i - 1) * k) = ![0, b] := by
    apply funext
    rw [Fin.forall_fin_two]
    constructor <;> dsimp [b, k] <;> omega
  rw [hoff] at e
  have hb : Odd b := by
    rw [Int.odd_iff] at ha ⊢
    dsimp [b, k]
    omega
  have hc := connected_transport _ _ e h
  rcases zero_offset_unit (-2) (-2) b (Or.inr rfl) (Or.inr rfl) hb hc with hb | hb
  · rw [hb] at e
    refine ⟨e.trans ⟨Equiv.refl _, ?_⟩⟩
    intro m n
    rw [ecsdAdj_two, ecsdAdj_two]
    exact or_comm
  · rw [hb] at e
    refine ⟨e.trans ⟨Equiv.neg ℤ, ?_⟩⟩
    intro m n
    change ecsdAdj ![-2, -2] ![1, 0] (-m) (-n) ↔ ecsdAdj ![-2, -2] ![0, -1] m n
    rw [ecsdAdj_two, ecsdAdj_two]
    omega

private theorem negative_one_connected (x y : ℤ) (ha : Odd (x - y))
    (hx : x % 3 = 1) (hy : y % 3 ≠ 0)
    (h : ∀ m n, Relation.EqvGen (ecsdAdj ![-2, -2] ![x, y]) m n) :
    ∃ a : ℤ, (a = 0 ∨ a = 2 ∨ a % 3 = 1) ∧
      Nonempty (ecsdAdj ![-2, -2] ![x, y] ≃r ecsdAdj ![-2, -2] ![1, a]) := by
  let k : ℤ := -(x / 3)
  let b : ℤ := y + 3 * k
  obtain ⟨e, _⟩ := ecsdAdj_shift_relIso ![-2, -2] ![x, y] k
  have hoff : (fun i : Fin 2 => ![x, y] i - (![-2, -2] i - 1) * k) = ![1, b] := by
    apply funext
    rw [Fin.forall_fin_two]
    constructor <;> dsimp [b, k] <;> omega
  rw [hoff] at e
  have hb : Even b := by
    rw [Int.odd_iff] at ha
    rw [Int.even_iff]
    dsimp [b, k]
    omega
  have hbmod : b % 3 = 1 ∨ b % 3 = 2 := by
    dsimp [b, k]
    omega
  refine ⟨b, ?_, ⟨e⟩⟩
  rcases hbmod with hbmod | hbmod
  · exact Or.inr (Or.inr hbmod)
  · have hc := connected_transport _ _ e h
    rcases one_offset_parameter b hb hbmod hc with hb | hb
    · exact Or.inl hb
    · exact Or.inr (Or.inl hb)

/-- **Single-component degree-2 ECSDs up to isomorphism.** Let $d_1, d_2 \in \{2, -2\}$ and let
$a_1, a_2$ be integers with $a_1 - a_2$ odd. If the exact covering system digraph
$G(d_1 n + a_1, d_2 n + a_2)$, with an edge $m \to d_i m + a_i$ for every integer $m$ and
$i = 1, 2$, has a single component, that is, any two integers are joined by a path in its
underlying undirected graph, then it is isomorphic as a digraph to $G(2n, -2n + 1)$ or to
$G(-2n + 1, -2n + a)$ for some integer $a$ with $a = 0$, $a = 2$ or $a \equiv 1 \pmod 3$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Proposition 2
(`integers-2026-A107-prop-2`). -/
public theorem ecsd_single_component_relIso (d₁ d₂ a₁ a₂ : ℤ)
    (hd₁ : d₁ = 2 ∨ d₁ = -2) (hd₂ : d₂ = 2 ∨ d₂ = -2) (ha : Odd (a₁ - a₂))
    (h : ∀ m n : ℤ, Relation.EqvGen (ecsdAdj ![d₁, d₂] ![a₁, a₂]) m n) :
    Nonempty (ecsdAdj ![d₁, d₂] ![a₁, a₂] ≃r ecsdAdj ![2, -2] ![0, 1]) ∨
      ∃ a : ℤ, (a = 0 ∨ a = 2 ∨ a % 3 = 1) ∧
        Nonempty (ecsdAdj ![d₁, d₂] ![a₁, a₂] ≃r ecsdAdj ![-2, -2] ![1, a])
    := by
  rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
  · obtain ⟨e, _⟩ := ecsdAdj_shift_relIso ![2, 2] ![a₁, a₂] a₁
    have hoff : (fun i : Fin 2 => ![a₁, a₂] i - (![2, 2] i - 1) * a₁) =
        ![0, a₂ - a₁] := by
      apply funext
      rw [Fin.forall_fin_two]
      constructor <;> dsimp <;> omega
    rw [hoff] at e
    have hb : Odd (a₂ - a₁) := by
      rw [Int.odd_iff] at ha ⊢
      omega
    have hc := connected_transport _ _ e h
    exact (positive_slopes_disconnected _
      (zero_offset_unit 2 2 _ (Or.inl rfl) (Or.inl rfl) hb hc) hc).elim
  · exact Or.inl (mixed_slopes_connected a₁ a₂ ha h)
  · let e : ecsdAdj ![-2, 2] ![a₁, a₂] ≃r ecsdAdj ![2, -2] ![a₂, a₁] :=
      ⟨Equiv.refl _, by intro m n; rw [ecsdAdj_two, ecsdAdj_two]; exact or_comm⟩
    have hb : Odd (a₂ - a₁) := by
      rw [Int.odd_iff] at ha ⊢
      omega
    obtain ⟨e'⟩ := mixed_slopes_connected a₂ a₁ hb (connected_transport _ _ e h)
    exact Or.inl ⟨e.trans e'⟩
  · by_cases h₁ : a₁ % 3 = 0
    · exact Or.inr ⟨0, Or.inl rfl, negative_zero_connected a₁ a₂ ha h₁ h⟩
    · by_cases h₂ : a₂ % 3 = 0
      · let e : ecsdAdj ![-2, -2] ![a₁, a₂] ≃r ecsdAdj ![-2, -2] ![a₂, a₁] :=
          ⟨Equiv.refl _, by intro m n; rw [ecsdAdj_two, ecsdAdj_two]; exact or_comm⟩
        have hb : Odd (a₂ - a₁) := by
          rw [Int.odd_iff] at ha ⊢
          omega
        obtain ⟨e'⟩ := negative_zero_connected a₂ a₁ hb h₂ (connected_transport _ _ e h)
        exact Or.inr ⟨0, Or.inl rfl, ⟨e.trans e'⟩⟩
      · by_cases h₁' : a₁ % 3 = 1
        · exact Or.inr (negative_one_connected a₁ a₂ ha h₁' h₂ h)
        · obtain ⟨e, _⟩ := ecsdAdj_neg_shift_relIso ![-2, -2] ![a₁, a₂] 0
          have hoff : (fun i : Fin 2 => -(![a₁, a₂] i) + (![-2, -2] i - 1) * 0) =
              ![-a₁, -a₂] := by
            apply funext
            rw [Fin.forall_fin_two]
            constructor <;> simp
          rw [hoff] at e
          have hb : Odd (-a₁ - -a₂) := by
            rw [Int.odd_iff] at ha ⊢
            omega
          have hx : (-a₁) % 3 = 1 := by omega
          have hy : (-a₂) % 3 ≠ 0 := by omega
          obtain ⟨a, ha', ⟨e'⟩⟩ :=
            negative_one_connected (-a₁) (-a₂) hb hx hy (connected_transport _ _ e h)
          exact Or.inr ⟨a, ha', ⟨e.trans e'⟩⟩

end

end MetaMathlibExt
