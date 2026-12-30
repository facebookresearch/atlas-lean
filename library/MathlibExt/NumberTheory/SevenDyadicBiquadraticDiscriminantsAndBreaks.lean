/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.SquareClasses
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# Discriminants and ramification breaks of the seven dyadic biquadratic fields
-/

namespace DyadicPlane
open Finset
private abbrev V :=
  Fin 8

private abbrev K :=
  ℚ_[2]

private abbrev QClass :=
  Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range

private def valBit (i : V) : ℕ :=
  i.val % 2

private def oddPart (i : V) : ℕ :=
  (![1, 1, 3, 3, 5, 5, 7, 7] : V → ℕ) i

private def rad (i : V) : ℕ :=
  2 ^ valBit i * oddPart i

private def prodIdx (i j : V) : V :=
  ⟨i.val ^^^ j.val, by revert i j; decide +kernel⟩

private noncomputable def gen (i : V) : Kˣ :=
  Units.mk0 (rad i : K) (Nat.cast_ne_zero.mpr ((by decide : ∀ i : V, rad i ≠ 0) i))

private noncomputable def cls (i : V) : QClass :=
  QuotientGroup.mk (gen i)

private lemma eqSquare (a b : Kˣ) :
    (QuotientGroup.mk a : QClass) = QuotientGroup.mk b ↔ IsSquare (a.val * b.val) := by
  rw [QuotientGroup.eq]; constructor
  · rintro ⟨u, hu⟩; refine ⟨(a * u).val, ?_⟩
    have e : a * u ^ 2 = b := by
      change u ^ 2 = a⁻¹ * b at hu
      rw [hu, mul_inv_cancel_left]
    rw [← e, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]; ring
  · rintro ⟨x, hx⟩
    have n : x ≠ 0 := by
      intro z; rw [z, zero_mul] at hx
      exact (mul_ne_zero a.ne_zero b.ne_zero) hx
    let u := Units.mk0 x n; refine ⟨u / a, ?_⟩; apply Units.ext
    change ((u / a) ^ 2 : Kˣ).val = _
    simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_mul,
      Units.val_inv_eq_inv_val]
    change (x / a.val) ^ 2 = a.val⁻¹ * b.val; field_simp; linear_combination -hx

private lemma sqTest (a b : ℕ) (odd : Nat.Coprime 2 b) :
    IsSquare ((2 : K) ^ a * (b : K)) ↔ Even a ∧ (b : ZMod 8) = 1 := by
  have h : IsUnit (b : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr odd)
  have e := Padic.isSquare_two_zpow_mul_iff (a : ℤ) h.unit
  simpa only [zpow_natCast, IsUnit.unit_spec, PadicInt.coe_natCast, Int.even_natCast,
    map_natCast] using e

private lemma pairTest (i j : V) : cls i = cls j ↔ i = j := by
  rw [cls, cls, eqSquare]
  change IsSquare ((rad i : K) * (rad j : K)) ↔ _
  rw [show
      (rad i : K) * (rad j : K) =
        2 ^ (valBit i + valBit j) * ((oddPart i * oddPart j : ℕ) : K)
      by dsimp [rad]; push_cast; rw [pow_add]; ring,
    sqTest _ _ ((by decide : ∀ i j : V, Nat.Coprime 2 (oddPart i * oddPart j)) i j)]
  exact
    (by decide +kernel :
        ∀ i j : V,
          Even (valBit i + valBit j) ∧ ((oddPart i * oddPart j : ℕ) : ZMod 8) = 1 ↔ i = j)
      i j

private lemma classes :
    Function.Bijective cls ∧ ∀ i j : V, cls (prodIdx i j) = cls i * cls j := by
  have card := Padic.card_units_quotient_squares_two
  have positive : 0 < Nat.card QClass := by rw [card]; decide
  let _dyadicClassFinite : Finite QClass := (Nat.card_pos_iff.mp positive).2
  refine
    ⟨(Nat.bijective_iff_injective_and_card cls).mpr
        ⟨fun i j => (pairTest i j).mp, by rw [Nat.card_fin, card]⟩,
      ?_⟩
  intro i j
  change
    (QuotientGroup.mk (gen (prodIdx i j)) : QClass) = QuotientGroup.mk (gen i * gen j)
  rw [eqSquare]; let k := prodIdx i j
  change IsSquare ((rad k : K) * ((rad i : K) * (rad j : K)))
  rw [show
      (rad k : K) * ((rad i : K) * (rad j : K)) =
        2 ^ (valBit k + valBit i + valBit j) *
          ((oddPart k * oddPart i * oddPart j : ℕ) : K)
      by dsimp [rad]; push_cast; rw [pow_add, pow_add]; ring,
    sqTest _ _
      ((by decide +kernel :
          ∀ k i j : V, Nat.Coprime 2 (oddPart k * oddPart i * oddPart j))
        k i j)]
  exact
    (by decide +kernel :
        ∀ i j : V,
          let k := prodIdx i j
          Even (valBit k + valBit i + valBit j) ∧
            ((oddPart k * oddPart i * oddPart j : ℕ) : ZMod 8) = 1)
      i j

private def plane (S : Finset V) : Prop :=
  S.card = 4 ∧ 0 ∈ S ∧ ∀ i ∈ S, ∀ j ∈ S, prodIdx i j ∈ S

private def tab : Fin 7 → Finset V :=
  ![{0, 2, 4, 6}, {0, 1, 4, 5}, {0, 4, 3, 7}, {0, 1, 2, 3}, {0, 1, 6, 7}, {0, 2, 5, 7},
    {0, 3, 6, 5}]

private def cond (i : V) : ℕ :=
  Nat.factorization (if rad i % 4 = 1 then rad i else 4 * rad i) 2

private def disc (S : Finset V) : ℕ :=
  ∑ i ∈ S, cond i

private def upper (S : Finset V) (n : ℕ) : ℕ :=
  S.card / (S.filter (fun i => cond i ≤ n)).card

private def psi (S : Finset V) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, upper S 0 / upper S (j + 1)

private def jumps (S : Finset V) : Finset ℕ :=
  (Icc 1 2).filter (fun j => upper S j ≠ upper S (j + 1))

private lemma census :
    Function.Injective tab ∧
      (∀ S : Finset V, plane S ↔ ∃ i, tab i = S) ∧
        (∀ i,
            (tab i).image rad =
              (![({ 1, 3, 5, 7 } : Finset ℕ), { 1, 2, 5, 10 }, { 1, 5, 6, 14 },
                    { 1, 2, 3, 6 }, { 1, 2, 7, 14 }, { 1, 3, 10, 14 }, { 1, 6, 7, 10 }] :
                  Fin 7 → Finset ℕ)
                i) ∧
          (∀ i : Fin 7,
              disc (tab i) = (![4, 6, 6, 8, 8, 8, 8] : Fin 7 → ℕ) i ∧
                upper (tab i) 0 = (if i.val < 3 then 2 else 4) ∧
                  (jumps (tab i)) =
                      (if i = 0 then { 1 } else if i.val < 3 then { 2 } else { 1, 2 }) ∧
                    (jumps (tab i)).image (psi (tab i)) =
                      (if i = 0 then { 1 } else if i.val < 3 then { 2 } else { 1, 3 })) ∧
            disc univ = 16 ∧ upper univ 0 = 4 := by
  unfold Function.Injective plane
  decide +kernel

private def closed (S : Finset V) : Prop :=
  0 ∈ S ∧ ∀ i ∈ S, ∀ j ∈ S, prodIdx i j ∈ S

private lemma allJumps (S : Finset V) (k : ℕ) (hk : 0 < k) :
    (upper S k ≠ upper S (k + 1)) ↔ k ∈ jumps S := by
  by_cases small : k ≤ 2
  · simp only [jumps, mem_filter, mem_Icc, show 1 ≤ k by omega, small, true_and]
  · have h : ∀ t : V, cond t ≤ 3 := by decide +kernel
    have eq₁ : S.filter (fun i => cond i ≤ k) = S :=
      filter_true_of_mem fun i _ => (h i).trans (by omega)
    have eq₂ : S.filter (fun i => cond i ≤ k + 1) = S :=
      filter_true_of_mem fun i _ => (h i).trans (by omega)
    rw [show k ∈ jumps S ↔ False from
        iff_false_intro (fun h => small (mem_Icc.mp (mem_filter.mp h).1).2)]
    simp [upper, eq₁, eq₂]

private abbrev FieldL :=
  IntermediateField K (AlgebraicClosure K)

private noncomputable def ext (y : V → AlgebraicClosure K) (S : Finset V) : FieldL :=
  IntermediateField.adjoin K (y '' (S : Set V))

private lemma fieldCensus (y : V → AlgebraicClosure K)
    (kummer :
      ∀ S : Finset V,
        closed S → Module.finrank K (ext y S) = S.card ∧ ∀ i, y i ∈ ext y S ↔ i ∈ S) :
    Function.Injective (fun j => ext y (tab j)) ∧
      ∀ L : FieldL,
        (Module.finrank K L = 4 ∧ ∃ S, closed S ∧ ext y S = L) ↔
          ∃! j, ext y (tab j) = L := by
  have p (j : Fin 7) : plane (tab j) := (census.2.1 _).mpr ⟨j, rfl⟩
  have inj : Function.Injective (fun j => ext y (tab j)) := by
    intro i j eq
    apply census.1; ext a; rw [← (kummer _ (p i).2).2 a, ← (kummer _ (p j).2).2 a]
    change ext y (tab i) = ext y (tab j) at eq; rw [eq]
  refine ⟨inj, ?_⟩; intro L; constructor
  · rintro ⟨deg, S, cl, rfl⟩; have pl : plane S := ⟨(kummer _ cl).1.symm.trans deg, cl⟩
    obtain ⟨j, rfl⟩ := (census.2.1 S).mp pl; exact ⟨j, rfl, fun k e => inj e⟩
  · rintro ⟨j, rfl, _⟩; exact ⟨(kummer _ (p j).2).1.trans (p j).1, tab j, (p j).2, rfl⟩

/-- **Discriminants and ramification breaks of the seven dyadic biquadratic fields.**
In a fixed algebraic closure of the two-adic field use the independent
valuation and odd-unit square classes. In the order $1,2,3,6,5,10,7,14$
they give all eight classes. The quadratic integral-basis criterion gives
the conductor exponent as the two-adic exponent of $d$ for $d$ congruent
to one modulo four, and of $4d$ otherwise, including conductor zero for
the trivial character. It gives zero for five, two for three and seven,
and three for each even radicand.

Use Kummer's degree and root-membership comparisons for a closed group of
radicands. Use the abelian conductor–discriminant formula, and the character
filtration convention that the annihilator of the upper group at integer
$n$ consists of characters of conductor at most $n$. At zero this is
inertia; its index is the residue degree. Positive upper breaks are the
integers at which the next group is smaller. The inverse Herbrand integral
starts at zero and has slope the inertia index of the group on each
interval ending at the next integer. Discriminants are valued in the base.

The three nontrivial quadratic subfields with radicands $3,5,7$ give
ramification and residue degrees two and two, discriminant exponent four,
and a single upper and lower break at one. The triples $2,5,10$ and $5,6,14$
give the same degrees but exponent six and a single break at two. The other
four triples, $2,3,6$; $2,7,14$; $3,10,14$; and $6,7,10$, are totally
ramified, with exponent eight, upper breaks one and two, and lower breaks
one and three. The full degree-eight compositum has ramification degree
four, residue degree two and discriminant exponent sixteen.

Source: Sam Raskin, MIT 18.786, [problem set 2](https://ocw.mit.edu/courses/18-786-number-theory-ii-class-field-theory-spring-2016/388a35ff21c143ad3ca81fc694bb58df_MIT18_786S16_pset2.pdf#page=1),
problem 2, pp. 1–2, and [problem set 1](https://ocw.mit.edu/courses/18-786-number-theory-ii-class-field-theory-spring-2016/2cdadcae15accbbee3bc9e1e1bb12378_MIT18_786S16_pset1.pdf#page=1), problem 1(c).
The exercises ask about quadratic extensions and the square test. The
biquadratic census and the break calculations are derived here. -/
public theorem seven_dyadic_biquadratic_discriminants_and_breaks :
    let d : Fin 8 → ℕ := ![1, 2, 3, 6, 5, 10, 7, 14]
    let mul (i j : Fin 8) : Fin 8 := ⟨i.val ^^^ j.val, by revert i j; decide +kernel⟩
    let c (i : Fin 8) := Nat.factorization (if d i % 4 = 1 then d i else 4 * d i) 2
    (∃ q : Fin 8 → (ℚ_[2]ˣ ⧸ (powMonoidHom 2 : ℚ_[2]ˣ →* ℚ_[2]ˣ).range),
        Function.Bijective q ∧
          (∀ i, ∃ u : ℚ_[2]ˣ, u.val = (d i : ℚ_[2]) ∧ q i = QuotientGroup.mk u) ∧
            ∀ i j, q (mul i j) = q i * q j) ∧
      (∀ i, c i = (![0, 3, 2, 3, 0, 3, 2, 3] : Fin 8 → ℕ) i) ∧
        ∃ planes : Fin 7 → Finset (Fin 8),
          let closed (S : Finset (Fin 8)) := 0 ∈ S ∧ ∀ i ∈ S, ∀ j ∈ S, mul i j ∈ S
          (∀ S, (S.card = 4 ∧ closed S) ↔ ∃ j, planes j = S) ∧
            (∀ j,
                (planes j).image d =
                  (![({ 1, 3, 5, 7 } : Finset ℕ), { 1, 2, 5, 10 }, { 1, 5, 6, 14 },
                        { 1, 2, 3, 6 }, { 1, 2, 7, 14 }, { 1, 3, 10, 14 },
                        { 1, 6, 7, 10 }] :
                      Fin 7 → Finset ℕ)
                    j) ∧
              ∀ (y : Fin 8 → AlgebraicClosure ℚ_[2]),
                (∀ i, y i ^ 2 = (d i : AlgebraicClosure ℚ_[2])) →
                  let F (S : Finset (Fin 8)) :=
                    IntermediateField.adjoin ℚ_[2] (y '' (S : Set (Fin 8)))
                  (∀ S,
                      closed S →
                        Module.finrank ℚ_[2] (F S) = S.card ∧ ∀ i, y i ∈ F S ↔ i ∈ S) →
                    Function.Injective (fun j => F (planes j)) ∧
                      (∀ L : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2]),
                          (Module.finrank ℚ_[2] L = 4 ∧ ∃ S, closed S ∧ F S = L) ↔
                            ∃! j, F (planes j) = L) ∧
                        ∀ (dexp : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2]) → ℕ)
                          (ram :
                            IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2]) → ℕ → ℕ),
                          (∀ S, closed S → dexp (F S) = ∑ i ∈ S, c i) →
                            (∀ S,
                                closed S →
                                  ∀ k,
                                    ram (F S) k =
                                      S.card / (S.filter (fun i => c i ≤ k)).card) →
                              (∀ j,
                                  let L := F (planes j)
                                  dexp L = (![4, 6, 6, 8, 8, 8, 8] : Fin 7 → ℕ) j ∧
                                    ram L 0 = (if j.val < 3 then 2 else 4) ∧
                                      Module.finrank ℚ_[2] L / ram L 0 =
                                          (if j.val < 3 then 2 else 1) ∧
                                        (∀ k : ℕ,
                                            0 < k →
                                              (ram L k ≠ ram L (k + 1) ↔
                                                k ∈
                                                  (if j = 0 then ({ 1 } : Finset ℕ)
                                                  else
                                                    if j.val < 3 then { 2 }
                                                    else { 1, 2 }))) ∧
                                          (((Finset.Icc 1 2).filter
                                                  (fun k =>
                                                    ram L k ≠ ram L (k + 1))).image
                                              (fun k =>
                                                ∑ i ∈ Finset.range k,
                                                  ram L 0 / ram L (i + 1))) =
                                            (if j = 0 then { 1 }
                                            else if j.val < 3 then { 2 } else { 1, 3 })) ∧
                                Module.finrank ℚ_[2] (F univ) = 8 ∧
                                  dexp (F univ) = 16 ∧
                                    ram (F univ) 0 = 4 ∧
                                      Module.finrank ℚ_[2] (F univ) / ram (F univ) 0 =
                                        2 := by
  intro d mul c; have eid : d = rad := by decide +kernel
  have ec : c = cond := by
    funext i
    change Nat.factorization (if d i % 4 = 1 then d i else 4 * d i) 2 = _; rw [eid]; rfl
  refine
    ⟨⟨cls, classes.1, fun i => ⟨gen i, by rw [eid]; rfl, rfl⟩, classes.2⟩, ?_, tab, ?_⟩
  · rw [ec]; decide +kernel
  · intro C; refine ⟨census.2.1, ?_, ?_⟩
    · rw [eid]; exact census.2.2.1
    · intro y _ F h; obtain ⟨inj, enumerate⟩ := fieldCensus y h
      refine ⟨inj, enumerate, ?_⟩; intro dexp ram hd hr
      have pl (i : Fin 7) : plane (tab i) := (census.2.1 _).mpr ⟨i, rfl⟩
      have full : closed (univ : Finset V) := by simp [closed]
      have discEq (S : Finset V) (cl : closed S) : dexp (F S) = disc S := by
        rw [hd S cl, ec]; rfl
      have upperEq (S : Finset V) (cl : closed S) (k : ℕ) : ram (F S) k = upper S k := by
        rw [hr S cl, ec]; rfl
      refine
        ⟨?_, (h _ full).1.trans (by decide), (discEq _ full).trans census.2.2.2.2.1,
          (upperEq _ full 0).trans census.2.2.2.2.2, ?_⟩
      · intro i L; have cl : closed (tab i) := (pl i).2
        obtain ⟨v, e, up, low⟩ := census.2.2.2.1 i
        refine ⟨(discEq _ cl).trans v, (upperEq _ cl 0).trans e, ?_, ?_, ?_⟩
        · change Module.finrank K (F (tab i)) / ram (F (tab i)) 0 = _
          rw [(h _ cl).1, (pl i).1, upperEq _ cl, e]; split_ifs <;> decide
        · intro k hk; change (ram (F (tab i)) k ≠ ram (F (tab i)) (k + 1)) ↔ _
          rw [upperEq _ cl, upperEq _ cl, allJumps _ _ hk, up]
        · change
            ((Icc 1 2).filter
                    (fun k => ram (F (tab i)) k ≠ ram (F (tab i)) (k + 1))).image
                _ =
              _
          change
            ((Icc 1 2).filter
                    (fun k => ram (F (tab i)) k ≠ ram (F (tab i)) (k + 1))).image
                (fun k => ∑ j ∈ range k, ram (F (tab i)) 0 / ram (F (tab i)) (j + 1)) =
              _
          simp_rw [upperEq _ cl]; exact low
      · rw [(h _ full).1, upperEq _ full, census.2.2.2.2.2]; decide


end DyadicPlane
