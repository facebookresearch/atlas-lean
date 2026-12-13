/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Rational fibers of the Atkin–Lehner map on the discriminant-six conic -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def pr : Fin 8 → ℕ :=
  ![5, 7, 11, 13, 17, 19, 23, 29]

private def onC {K : Type} [_i : CommRing K] (P : Option K × K) : Prop :=
  (match P.1 with
      | none => 1
      | some y => 1 + y ^ 2) +
      3 * P.2 ^ 2 =
    0

private def jmap {K : Type} [_i : Field K] (P : Option K × K) : Option K :=
  P.1.map (fun y ↦ (16 / 9 : K) * y ^ 2)

private def sg {K : Type} [_i : Neg K] (s : Bool) (x : K) : K :=
  if s then -x else x

private def flip {K : Type} [_i : CommRing K] (s t : Bool) (P : Option K × K) :
    Option K × K :=
  match P.1 with
  | none => (none, sg t P.2)
  | some y => (some (sg s (sg t y)), sg s P.2)

private def profile : Fin 8 → Fin 3 → ℕ :=
  ![![4, 1, 1], ![5, 2, 1], ![9, 0, 3], ![9, 3, 2], ![13, 1, 4], ![14, 2, 4], ![18, 0, 6],
    ![22, 1, 7]]

private def branch : Fin 8 → Finset ℕ :=
  ![{ 1 }, {0, 7}, ∅, {0, 4, 13}, { 2 }, {0, 19}, ∅, { 24 }]

private def points (n : ℕ) [_n : NeZero n] : Finset (Option (ZMod n) × ZMod n) :=
  univ.filter
    (fun P ↦
      (match P.1 with
          | none => (1 : ZMod n)
          | some y => 1 + y ^ 2) +
          3 * P.2 ^ 2 =
        0)

private def valJ (n : ℕ) [_n : NeZero n] (P : Option (ZMod n) × ZMod n) : ℕ :=
  match P.1 with
  | none => n
  | some y => ((16 : ZMod n) * (9 : ZMod n)⁻¹ * y ^ 2).val

private def fiber (n : ℕ) [_n : NeZero n] (j : ℕ) : ℕ :=
  ((points n).filter (fun P ↦ valJ n P = j)).card

private theorem sg2 {K : Type} [CommRing K] (b : Bool) (x : K) : (sg b x) ^ 2 = x ^ 2 := by
  cases b <;> simp [sg]

private theorem bySign {K : Type} [Field K] (x y : K) (h : x ^ 2 = y ^ 2) :
    ∃ b : Bool, sg b x = y := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp h) with e | e
  · exact ⟨false, e⟩
  · exact ⟨true, by simp [sg, e]⟩

private theorem orbitC {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (h16 : (16 / 9 : K) ≠ 0)
    (P Q : Option K × K) (hp : onC P) (hq : onC Q) :
    jmap P = jmap Q ↔ ∃ s t : Bool, flip s t P = Q := by
  rcases P with ⟨_ | p, z⟩ <;> rcases Q with ⟨_ | q, w⟩
  · have z2 : z ^ 2 = w ^ 2 := by
      change (1 : K) + 3 * z ^ 2 = 0 at hp
      change (1 : K) + 3 * w ^ 2 = 0 at hq; apply mul_left_cancel₀ h3;
      linear_combination hp - hq
    obtain ⟨b, hb⟩ := bySign z w z2;
    exact ⟨fun _ ↦ ⟨false, b, by simp [flip, hb]⟩, fun _ ↦ rfl⟩
  · simp [jmap, flip]
  · simp [jmap, flip]
  · constructor
    · intro he; have h : (16 / 9 : K) * p ^ 2 = (16 / 9 : K) * q ^ 2 := Option.some.inj he;
      have hpq := mul_left_cancel₀ h16 h
      change 1 + p ^ 2 + 3 * z ^ 2 = 0 at hp; change 1 + q ^ 2 + 3 * w ^ 2 = 0 at hq;
      rw [hpq] at hp;
      have z2 : z ^ 2 = w ^ 2 := by apply mul_left_cancel₀ h3; linear_combination hp - hq
      obtain ⟨s, hs⟩ := bySign z w z2; obtain ⟨t, ht⟩ := bySign p q hpq;
      refine ⟨s, xor s t, ?_⟩; cases s <;> cases t <;> simp_all [sg, flip]
    · rintro ⟨s, t, eq⟩; rw [← eq]; simp [jmap, flip, sg2]

private def pts (n : ℕ) [NeZero n] : Finset (Option (ZMod n) × ZMod n) :=
  univ.filter
    (fun P ↦
      (match P.1 with
          | none => (1 : ZMod n)
          | some y => 1 + y ^ 2) +
          3 * P.2 ^ 2 =
        0)

private def value (n : ℕ) [NeZero n] (P : Option (ZMod n) × ZMod n) : ℕ :=
  match P.1 with
  | none => n
  | some y => ((16 : ZMod n) * (9 : ZMod n)⁻¹ * y ^ 2).val

private def fib (n : ℕ) [NeZero n] (j : ℕ) :=
  ((pts n).filter (fun P ↦ value n P = j)).card

private def calcC (n : ℕ) [NeZero n] (d : ℕ) :=
  ((range (n + 1)).filter (fun j ↦ fib n j = d)).card

private instance nz (i : Fin 8) : NeZero (pr i) :=
  ⟨(by decide +kernel : ∀ j : Fin 8, pr j ≠ 0) i⟩

private instance primeP (i : Fin 8) : Fact (pr i).Prime :=
  ⟨(by decide +kernel : ∀ j : Fin 8, (pr j).Prime) i⟩

private theorem census (i : Fin 8) :
    (pts (pr i)).card = pr i + 1 ∧
      (∀ l : Fin 3, calcC (pr i) ((![0, 2, 4] : Fin 3 → ℕ) l) = profile i l) ∧
        ((range (pr i + 1)).filter (fun j ↦ fib (pr i) j = 2)) = branch i :=
  by fin_cases i <;> decide +kernel

/-- **Rational fibers of the Atkin–Lehner map on the discriminant-six conic**

Over a field of characteristic neither two nor three, take $j=(16y^2:9x^2)$ on the conic
$x^2+y^2+3z^2=0$. Two points rational over that field with the same value differ by sign
changes of $x$ and $y$. Use the charts $(1:y:z)$ and
$(0:1:z)$, including $z=0$ in the first chart. For $p=5,7,11,13,17,19,23,29$, the
numbers of values with zero, two and four preimages respectively are
$(4,1,1),(5,2,1),(9,0,3),(9,3,2),(13,1,4),(14,2,4),(18,0,6),(22,1,7)$.
The values with two preimages form the respective sets $\{1\},\{0,\infty\},\varnothing$,
$\{0,4,\infty\},\{2\},\{0,\infty\},\varnothing,\{24\}$. Each nonempty rational fiber
is a single orbit; some rational values on the quotient have no rational preimage.

Source: John Voight, [Shimura curve computations](https://jvoight.github.io/articles/shimura-clay-proceedings-071707.pdf#page=6),
§§4.2, 4.6, pp. 5–7, the conic and the two Atkin–Lehner sign changes. The finite-field
counts for this coordinate convention are derived here. -/
public theorem rational_fibers_of_the_atkin_lehner_map_on_the_discriminant_six_conic :
    let pr : Fin 8 → ℕ := ![5, 7, 11, 13, 17, 19, 23, 29]
    let onC {K : Type} [_i : CommRing K] (P : Option K × K) : Prop :=
      (match P.1 with
          | none => 1
          | some y => 1 + y ^ 2) +
          3 * P.2 ^ 2 =
        0
    let jmap {K : Type} [_i : Field K] (P : Option K × K) : Option K :=
      P.1.map (fun y ↦ (16 / 9 : K) * y ^ 2)
    let sg {K : Type} [_i : Neg K] (s : Bool) (x : K) : K := if s then -x else x
    let flip {K : Type} [_i : CommRing K] (s t : Bool) (P : Option K × K) : Option K × K :=
      match P.1 with
      | none => (none, sg t P.2)
      | some y => (some (sg s (sg t y)), sg s P.2)
    let profile : Fin 8 → Fin 3 → ℕ :=
      ![![4, 1, 1], ![5, 2, 1], ![9, 0, 3], ![9, 3, 2], ![13, 1, 4], ![14, 2, 4], ![18, 0, 6],
        ![22, 1, 7]]
    let branch : Fin 8 → Finset ℕ :=
      ![{ 1 }, {0, 7}, ∅, {0, 4, 13}, { 2 }, {0, 19}, ∅, { 24 }]
    let points (n : ℕ) [_n : NeZero n] : Finset (Option (ZMod n) × ZMod n) :=
      univ.filter
        (fun P ↦
          (match P.1 with
              | none => (1 : ZMod n)
              | some y => 1 + y ^ 2) +
              3 * P.2 ^ 2 =
            0)
    let valJ (n : ℕ) [_n : NeZero n] (P : Option (ZMod n) × ZMod n) : ℕ :=
      match P.1 with
      | none => n
      | some y => ((16 : ZMod n) * (9 : ZMod n)⁻¹ * y ^ 2).val
    let fiber (n : ℕ) [_n : NeZero n] (j : ℕ) : ℕ :=
      ((points n).filter (fun P ↦ valJ n P = j)).card
    (∀ (K : Type) [_i : Field K],
        (3 : K) ≠ 0 →
          (16 / 9 : K) ≠ 0 →
            ∀ P Q : Option K × K,
              onC P → onC Q → (jmap P = jmap Q ↔ ∃ s t : Bool, flip s t P = Q)) ∧
      ∀ i : Fin 8,
        let n := pr i;
        letI : NeZero n := ⟨by fin_cases i <;> decide⟩;
        (points n).card = n + 1 ∧
          (∀ l : Fin 3,
              ((range (n + 1)).filter (fun j ↦ fiber n j = (![0, 2, 4] : Fin 3 → ℕ) l)).card =
                profile i l) ∧
            ((range (n + 1)).filter (fun j ↦ fiber n j = 2)) = branch i := by
  intro pr onC jmap sg flip profile branch points valJ fiber
  refine ⟨fun _ _ ↦ orbitC, ?_⟩; intro i; exact census i

end MetaMathlibExt
