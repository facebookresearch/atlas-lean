/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.AvoidingSparsePrimes
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic.Ring

/-!
# A finite principal relation on split primes with rich labels

Remove rational factors from the principal ideal supplied by the sieve.
Its remaining factors give a list, allowing repetitions, of oriented
split primes whose product is principal of slope one.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open NumberField

namespace Imaginary

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

/-- For p prime, select the first or second ideal over a split prime in `E`
according to a Boolean orientation. At all other inputs the value is the unit ideal. -/
def side (i : ℕ × Bool) : away p (𝓞 K) :=
  if i.2 then (E.pair i.1).1 else (E.pair i.1).2

/-- The ordered labels in both orientations over q for `E` with p prime. -/
def colors (q : ℕ) :
    (ClassGroup (𝓞 K) × ZMod p) × (ClassGroup (𝓞 K) × ZMod p) :=
  (label E.coord (E.pair q).1, label E.coord (E.pair q).2)

/-- For p prime, the split primes whose two labels in `E` coincide with
those of q. -/
def fiber (q : ℕ) : Set ℕ := {r | Split p r ∧ E.colors r = E.colors q}

/-- For prime p, two inputs with equal ordered pairs of labels in `E` and
the same orientation have equal labels on the selected side. -/
theorem label_side {i j : ℕ × Bool} (h : E.colors i.1 = E.colors j.1) (hb : i.2 = j.2) :
    label E.coord (E.side i) = label E.coord (E.side j) := by
  rw [side, side, hb]
  split
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private theorem factor_list (I : away p (𝓞 K)) (h2 : ¬2 ∣ Ideal.absNorm (I : Ideal (𝓞 K)))
    (h : ∀ q, Split p q → q ∣ Ideal.absNorm (I : Ideal (𝓞 K)) → Rich (E.fiber q)) :
    ∃ (n : ℕ) (l : List (ℕ × Bool)), (∀ i ∈ l, Split p i.1 ∧ Rich (E.fiber i.1)) ∧
      (I : Ideal (𝓞 K)) = Ideal.span {(n : 𝓞 K)} *
        ((l.map E.side).prod : Ideal (𝓞 K)) := by
  have hp : ¬p ∣ Ideal.absNorm (I : Ideal (𝓞 K)) :=
    mt (ZMod.natCast_eq_zero_iff _ p).mpr I.property
  have h0 : (I : Ideal (𝓞 K)) ≠ 0 := by
    intro he
    exact hp (by rw [he, map_zero]; exact dvd_zero _)
  refine E.factor_induction _ h0 (C := fun A =>
    ∃ (n : ℕ) (l : List (ℕ × Bool)), (∀ i ∈ l, Split p i.1 ∧ Rich (E.fiber i.1)) ∧
      A = Ideal.span {(n : 𝓞 K)} * ((l.map E.side).prod : Ideal (𝓞 K))) ?_ ?_ ?_
  · exact ⟨1, [], by simp⟩
  · rintro A B ⟨m, u, hu, rfl⟩ ⟨n, v, hv, rfl⟩
    refine ⟨m * n, u ++ v, fun i hi => (List.mem_append.mp hi).elim (hu i) (hv i), ?_⟩
    rw [Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, List.map_append,
      List.prod_append, Submonoid.coe_mul]
    ac_rfl
  · intro q hq hd b
    by_cases hs : Split p q
    · exact ⟨1, [(q, b)], by simp [hs, h q hs hd], by simp [E.factor_split hs, side]⟩
    have hn : q ≠ 2 := fun he => h2 (he ▸ hd)
    have hn' : q ≠ p := fun he => hp (he ▸ hd)
    exact ⟨q, [], by simp [E.factor_inert hn hn' hs]⟩

/-- For an odd prime p and the field `E` of discriminant −4p, some finite list
of oriented split primes, each from a fiber with unbounded reciprocal sum,
has principal product of slope one. Repetitions are allowed. -/
theorem slope_relation (hp : p ≠ 2) :
    ∃ l : List (ℕ × Bool), (∀ i ∈ l, Split p i.1 ∧ Rich (E.fiber i.1)) ∧
      idealClass p (𝓞 K) (l.map E.side).prod = 1 ∧ slope E.coord (l.map E.side).prod = 1 := by
  let S := {q | Split p q ∧ ¬Rich (E.fiber q)}
  have hs : ¬Rich S := exceptional_not_rich {q | Split p q} E.colors
  obtain ⟨I, hi, hsl, h2, hS⟩ := E.avoiding_principal (S := S) hp (fun _ h => h.1) hs
  have h q (hq : Split p q) (hd : q ∣ Ideal.absNorm (I : Ideal (𝓞 K))) :
      Rich (E.fiber q) := by
    by_contra hn
    exact hS q ⟨hq, hn⟩ hd
  obtain ⟨n, l, hl, he⟩ := E.factor_list I h2 h
  let A : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K)}
  have hA : (Ideal.absNorm A : ZMod p) ≠ 0 := by
    have hn : (Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod p) ≠ 0 := I.property
    rw [he, map_mul, Nat.cast_mul] at hn
    exact left_ne_zero_of_mul hn
  let J : away p (𝓞 K) := ⟨A, hA⟩
  have hJ : (J : Ideal (𝓞 K)) = Ideal.span {(n : 𝓞 K)} := rfl
  have hj := idealClass_natCast hJ
  have hij : I = J * (l.map E.side).prod := Subtype.ext he
  rw [hij, map_mul, hj, one_mul] at hi
  rw [hij, slope_mul E.coord hj hi, slope_natCast E.coord hJ, zero_add] at hsl
  exact ⟨l, hl, hi, hsl⟩

end Imaginary

end MathlibExt.NumberTheory.SquarefullSums
