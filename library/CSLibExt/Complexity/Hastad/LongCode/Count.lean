/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.LocalTests
public import MathlibExt.Analysis.Fourier.ProjectedThreeQuery
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# Counting the local equations of Håstad's test

For tables `A, B : ℕ → Bool` (the folded right and left long codes of an edge), the full tables
`foldTable A` on `Fin m → Bool` and `foldTable B` on `Fin n → Bool` are folded, and an equation
`(j, i₁, i₂, b)` of `localTests p q n m π` holds exactly when Håstad's test `passes` on the
corresponding queries. Writing `W = 2^m 2^n q^n` and `D = 2^m 2^n · 2 (q - p)^n`, the number
`L` of equations and the number `s` of satisfied ones satisfy, for `2p ≤ q`,

* `s ≤ W · acc`, where `acc` is the acceptance probability of the test at noise rate `p / q`;
* `W - D ≤ L ≤ W`, since only tests whose two left queries fold to the same entry are dropped;
* `L - W (1 - acc) ≤ s`.

Dictator tables `dictTable n b` fold to the long code `x ↦ x b`.

## References

* [J. Håstad, *Some optimal inapproximability results* (§2.5, Definition 2.31)][hastad2001optimal]:
  folding.
* [J. Håstad, *Some optimal inapproximability results* (§5)][hastad2001optimal]: the test.
-/

@[expose] public section

namespace Cslib.Complexity.Hastad.LongCode

open Finset BooleanAnalysis.ProjectedTest
open scoped BigOperators

/-- **Folded table.** The table on `Fin n → Bool` read from the entries `T : ℕ → Bool` of a folded
long code: `x ↦ T (foldIndex x) ⊕ foldSign x`. -/
def foldTable {n : ℕ} (T : ℕ → Bool) (x : Fin n → Bool) : Bool := T (foldIndex x) ^^ foldSign x

/-- **Dictator entries.** For a label `b : Fin n`, the entries `i ↦ r b` of the folded long code of
`b`, where `r` is the representative (with `r 0 = false`) numbered `i mod 2 ^ (n - 1)` by its
coordinates `1, …, n - 1`. -/
def dictTable (n : ℕ) (b : Fin n) (i : ℕ) : Bool :=
  if h : b.val = 0 then false else
    (cube (n - 1)).symm ⟨i % 2 ^ (n - 1), Nat.mod_lt _ (by positivity)⟩ ⟨b.val - 1, by omega⟩

/-- **Range of the folding index.** `foldIndex x < 2 ^ (n - 1)` for `x : Fin n → Bool`. -/
theorem foldIndex_lt {n : ℕ} (x : Fin n → Bool) : foldIndex x < 2 ^ (n - 1) := (cube _ _).2

private theorem foldSign_not {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    foldSign (fun i => !x i) = !foldSign x := by
  simp [foldSign, hn]

private theorem foldIndex_not {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    foldIndex (fun i => !x i) = foldIndex x := by
  unfold foldIndex; rw [foldSign_not hn]; congr 2; funext i; simp only
  generalize x ⟨i.1 + 1, by omega⟩ = a; generalize foldSign x = b; cases a <;> cases b <;> rfl

/-- **Folded tables are odd.** For `n ≥ 1`, `foldTable T (¬x) = ¬foldTable T x`. -/
theorem foldTable_not {n : ℕ} (hn : 0 < n) (T : ℕ → Bool) (x : Fin n → Bool) :
    foldTable T (fun i => !x i) = !foldTable T x := by
  unfold foldTable; rw [foldIndex_not hn, foldSign_not hn]; cases T (foldIndex x) <;> simp

private theorem eq_of_foldIndex_eq {n : ℕ} (hn : 0 < n) {x x' : Fin n → Bool}
    (h : foldIndex x = foldIndex x') : ∀ i, x' i = (x i ^^ (foldSign x ^^ foldSign x')) := by
  have h2 := (cube (n - 1)).injective (Fin.ext h)
  intro i
  by_cases hi : i.1 = 0
  · have : i = ⟨0, hn⟩ := Fin.ext hi
    subst this; simp [foldSign, hn]
  · have := congrFun h2 ⟨i.1 - 1, by omega⟩
    simp only at this
    have e : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
    rw [e] at this
    revert this; cases x i <;> cases x' i <;> cases foldSign x <;> cases foldSign x' <;> simp

private theorem flips_of_degenerate {n m : ℕ} (hn : 0 < n) (π : Fin n → Fin m)
    (y : Fin m → Bool) (u z : Fin n → Bool) (h : foldIndex u = foldIndex (noisyQuery π u y z)) :
    z = (fun i => y (π i)) ∨ z = (fun i => !y (π i)) := by
  have h2 := eq_of_foldIndex_eq hn h
  cases hc : (foldSign u ^^ foldSign (noisyQuery π u y z))
  · right; funext i; have := h2 i; rw [hc] at this; revert this
    simp only [noisyQuery]; cases u i <;> cases y (π i) <;> cases z i <;> simp
  · left; funext i; have := h2 i; rw [hc] at this; revert this
    simp only [noisyQuery]; cases u i <;> cases y (π i) <;> cases z i <;> simp

private theorem passes_foldTable {n m : ℕ} (A B : ℕ → Bool) (y : Fin m → Bool)
    (u v : Fin n → Bool) :
    passes (foldTable B) (foldTable A) u y v =
      decide ((A (foldIndex y) ^^ B (foldIndex u) ^^ B (foldIndex v)) =
        !(foldSign y ^^ foldSign u ^^ foldSign v)) := by
  unfold passes foldTable
  cases A (foldIndex y) <;> cases B (foldIndex u) <;> cases B (foldIndex v) <;>
    cases foldSign y <;> cases foldSign u <;> cases foldSign v <;> rfl

/-- **Dictator tables fold to long codes.** `foldTable (dictTable n b) x = x b` for every
`x : Fin n → Bool`. -/
theorem foldTable_dictTable {n : ℕ} (b : Fin n) (x : Fin n → Bool) :
    foldTable (dictTable n b) x = x b := by
  have hn : 0 < n := Fin.pos b
  unfold foldTable dictTable
  have hs : foldSign x = x ⟨0, hn⟩ := by simp [foldSign, hn]
  split_ifs with hb
  · have : b = ⟨0, hn⟩ := Fin.ext hb
    subst this; rw [hs]; simp
  · have hmod : foldIndex x % 2 ^ (n - 1) = foldIndex x := Nat.mod_eq_of_lt (foldIndex_lt x)
    simp only [hmod]
    have : (⟨foldIndex x, foldIndex_lt x⟩ : Fin (2 ^ (n - 1))) =
        cube (n - 1) (fun i => x ⟨i.1 + 1, by omega⟩ ^^ foldSign x) := rfl
    rw [this, Equiv.symm_apply_apply]
    have e : (⟨b.val - 1 + 1, by omega⟩ : Fin n) = b := Fin.ext (by simp; omega)
    simp only [e]
    cases x b <;> cases foldSign x <;> rfl

private theorem block_count (p q : ℕ) {n m : ℕ} (π : Fin n → Fin m) (y : Fin m → Bool)
    (u z : Fin n → Bool) (P : ℕ × ℕ × ℕ × Bool → Bool) :
    (((localBlock p q π y u z).filter P).length : ℝ) =
      if foldIndex u = foldIndex (noisyQuery π u y z) then 0 else (flipWeight p q z : ℝ) *
        if P (foldIndex y, foldIndex u, foldIndex (noisyQuery π u y z),
          !(foldSign y ^^ foldSign u ^^ foldSign (noisyQuery π u y z))) then 1 else 0 := by
  unfold localBlock
  split_ifs with h1 h2
  · simp
  · simp only [List.filter_replicate, h2, ↓reduceIte, List.length_replicate, mul_one]
  · simp only [List.filter_replicate, h2, ↓reduceIte, List.length_nil, Nat.cast_zero, mul_zero,
      Bool.false_eq_true]

private theorem list_sum_finRange_cube (n : ℕ) (F : (Fin n → Bool) → ℝ) :
    ((List.finRange (2 ^ n)).map fun k => F ((cube n).symm k)).sum = ∑ x, F x := by
  rw [← Fin.sum_univ_def]; exact (cube n).symm.sum_comp F

/-- **Counting the local equations.** For any predicate `P` on equations, the number of entries of
`localTests p q n m π` satisfying `P` is
`∑_{y, u, z} [foldIndex u ≠ foldIndex v] · flipWeight p q z · [P t]`, where `v` is the noisy third
query and `t = (foldIndex y, foldIndex u, foldIndex v, !(foldSign y ⊕ foldSign u ⊕ foldSign v))`. -/
theorem localTests_filter_length (p q : ℕ) {n m : ℕ} (π : Fin n → Fin m)
    (P : ℕ × ℕ × ℕ × Bool → Bool) :
    (((localTests p q n m π).filter P).length : ℝ) = ∑ y, ∑ u, ∑ z,
      if foldIndex u = foldIndex (noisyQuery π u y z) then 0 else (flipWeight p q z : ℝ) *
        if P (foldIndex y, foldIndex u, foldIndex (noisyQuery π u y z),
          !(foldSign y ^^ foldSign u ^^ foldSign (noisyQuery π u y z))) then 1 else 0 := by
  unfold localTests
  simp only [List.filter_flatMap, List.length_flatMap, Nat.cast_list_sum, List.map_map,
    Function.comp_def]
  rw [← list_sum_finRange_cube]
  congr 1; apply List.map_congr_left; intro ky _
  rw [← list_sum_finRange_cube]
  congr 1; apply List.map_congr_left; intro ku _
  rw [← list_sum_finRange_cube]
  congr 1; apply List.map_congr_left; intro kz _
  exact block_count p q π _ _ _ P

private theorem flipWeight_cast (p q : ℕ) (hpq : p ≤ q) (hq : 0 < q) {n : ℕ}
    (z : Fin n → Bool) :
    (flipWeight p q z : ℝ) =
      (q : ℝ) ^ n * ∏ i, (if z i then (p : ℝ) / q else 1 - (p : ℝ) / q) := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  unfold flipWeight
  rw [Nat.cast_prod]
  have : (q : ℝ) ^ n = ∏ _i : Fin n, (q : ℝ) := by simp
  rw [this, ← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  split_ifs
  · field_simp
  · rw [Nat.cast_sub hpq]; field_simp

private theorem flipWeight_le (p q : ℕ) (hpq : 2 * p ≤ q) {n : ℕ} (z : Fin n → Bool) :
    flipWeight p q z ≤ (q - p) ^ n := by
  unfold flipWeight
  calc ∏ i, (if z i then p else q - p) ≤ ∏ _i : Fin n, (q - p) :=
        prod_le_prod (fun i _ => by split <;> omega)
    _ = _ := by simp

private theorem sum_flipWeight (p q : ℕ) (hpq : p ≤ q) (n : ℕ) :
    ∑ z : Fin n → Bool, (flipWeight p q z : ℝ) = (q : ℝ) ^ n := by
  unfold flipWeight
  simp_rw [Nat.cast_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => (((if b then p else q - p : ℕ)) : ℝ))]
  simp [Nat.cast_sub hpq]

private theorem full_mass_eq (p q : ℕ) (hpq : p ≤ q) (hq : 0 < q) {n m : ℕ}
    (π : Fin n → Fin m) (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) :
    ∑ y, ∑ u, ∑ z, (flipWeight p q z : ℝ) *
        (if passes f g u y (noisyQuery π u y z) then 1 else 0) =
      2 ^ m * 2 ^ n * q ^ n * acceptance ((p : ℝ) / q) π f g := by
  rw [acceptance_eq_flips]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [flipWeight_cast p q hpq hq, mul_assoc, ← mul_sum, ← sum_div]
  field_simp
  rfl

private theorem degenerate_mass (p q : ℕ) (h2p : 2 * p ≤ q) {n m : ℕ} (hn : 0 < n)
    (π : Fin n → Fin m) (y : Fin m → Bool) (u : Fin n → Bool) :
    ∑ z, (if foldIndex u = foldIndex (noisyQuery π u y z) then (flipWeight p q z : ℝ) else 0) ≤
      2 * ((q - p : ℕ) : ℝ) ^ n := by
  rw [← sum_filter]
  set F := univ.filter fun z => foldIndex u = foldIndex (noisyQuery π u y z)
  have hsub : F ⊆ {fun i => y (π i), fun i => !y (π i)} := by
    intro z hz
    rcases flips_of_degenerate hn π y u z (mem_filter.mp hz).2 with h | h <;> simp [h]
  have hcard : (F.card : ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card hsub).trans (card_insert_le _ _)
  calc ∑ z ∈ F, (flipWeight p q z : ℝ) ≤ ∑ _z ∈ F, ((q - p : ℕ) : ℝ) ^ n :=
        sum_le_sum fun z _ => by exact_mod_cast flipWeight_le p q h2p z
    _ = F.card * ((q - p : ℕ) : ℝ) ^ n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((q - p : ℕ) : ℝ) ^ n := by gcongr

/-- **Size and value of the local equations of one edge.** Let `2p ≤ q`, `0 < q`, `n ≥ 1`,
`W = 2^m 2^n q^n`, `D = 2^m 2^n · 2 (q - p)^n`, and let `acc` be the acceptance probability at
noise rate `p / q` of Håstad's test on the folded tables `foldTable B` and `foldTable A`. If `s`
is the number of equations `(j, i₁, i₂, b)` of `localTests p q n m π` with
`A j ⊕ B i₁ ⊕ B i₂ = b` and `L` is the number of equations, then `s ≤ W · acc`,
`W - D ≤ L ≤ W` and `L - W (1 - acc) ≤ s`. -/
theorem localTests_bounds (p q : ℕ) (h2p : 2 * p ≤ q) (hq : 0 < q) {n m : ℕ} (hn : 0 < n)
    (π : Fin n → Fin m) (A B : ℕ → Bool) :
    (((localTests p q n m π).filter fun t =>
        decide ((A t.1 ^^ B t.2.1 ^^ B t.2.2.1) = t.2.2.2)).length : ℝ) ≤
      2 ^ m * 2 ^ n * q ^ n * acceptance ((p : ℝ) / q) π (foldTable B) (foldTable A) ∧
    2 ^ m * 2 ^ n * q ^ n - 2 ^ m * 2 ^ n * (2 * ((q - p : ℕ) : ℝ) ^ n) ≤
      ((localTests p q n m π).length : ℝ) ∧
    ((localTests p q n m π).length : ℝ) ≤ 2 ^ m * 2 ^ n * q ^ n ∧
    ((localTests p q n m π).length : ℝ) - 2 ^ m * 2 ^ n * q ^ n *
        (1 - acceptance ((p : ℝ) / q) π (foldTable B) (foldTable A)) ≤
      (((localTests p q n m π).filter fun t =>
        decide ((A t.1 ^^ B t.2.1 ^^ B t.2.2.1) = t.2.2.2)).length : ℝ) := by
  have hpq : p ≤ q := by omega
  set acc := acceptance ((p : ℝ) / q) π (foldTable B) (foldTable A)
  have hsat := localTests_filter_length p q π
    (fun t => decide ((A t.1 ^^ B t.2.1 ^^ B t.2.2.1) = t.2.2.2))
  simp only [← passes_foldTable] at hsat
  have hlen := localTests_filter_length p q π (fun _ => true)
  simp only [List.filter_true, ↓reduceIte, mul_one] at hlen
  have hfull := full_mass_eq p q hpq hq π (foldTable B) (foldTable A)
  have hW : ∑ _y : Fin m → Bool, ∑ _u : Fin n → Bool, ∑ z : Fin n → Bool,
      (flipWeight p q z : ℝ) = 2 ^ m * 2 ^ n * q ^ n := by
    simp [sum_flipWeight p q hpq]; ring
  have hD : ∑ y : Fin m → Bool, ∑ u : Fin n → Bool, ∑ z : Fin n → Bool,
      (if foldIndex u = foldIndex (noisyQuery π u y z) then (flipWeight p q z : ℝ) else 0) ≤
      2 ^ m * 2 ^ n * (2 * ((q - p : ℕ) : ℝ) ^ n) := by
    calc _ ≤ ∑ _y : Fin m → Bool, ∑ _u : Fin n → Bool, 2 * ((q - p : ℕ) : ℝ) ^ n := by
          gcongr with y _ u _; exact degenerate_mass p q h2p hn π y u
      _ = _ := by simp; ring
  have hDnn : 0 ≤ ∑ y : Fin m → Bool, ∑ u : Fin n → Bool, ∑ z : Fin n → Bool,
      (if foldIndex u = foldIndex (noisyQuery π u y z) then (flipWeight p q z : ℝ) else 0) := by
    apply sum_nonneg; intro y _; apply sum_nonneg; intro u _; apply sum_nonneg; intro z _
    split <;> positivity
  have hlen' : ((localTests p q n m π).length : ℝ) = 2 ^ m * 2 ^ n * q ^ n -
      ∑ y : Fin m → Bool, ∑ u : Fin n → Bool, ∑ z : Fin n → Bool,
        (if foldIndex u = foldIndex (noisyQuery π u y z) then (flipWeight p q z : ℝ) else 0) := by
    rw [hlen, ← hW]; simp only [← sum_sub_distrib]
    apply sum_congr rfl; intro y _; apply sum_congr rfl; intro u _; apply sum_congr rfl
    intro z _; split <;> ring
  refine ⟨?_, by linarith, by linarith, ?_⟩
  · rw [hsat, ← hfull]
    gcongr with y _ u _ z _
    split
    · positivity
    · exact le_rfl
  · rw [hlen', hsat]
    have : 2 ^ m * 2 ^ n * q ^ n - ∑ y : Fin m → Bool, ∑ u : Fin n → Bool, ∑ z : Fin n → Bool,
        (if foldIndex u = foldIndex (noisyQuery π u y z) then (flipWeight p q z : ℝ) else 0) -
        2 ^ m * 2 ^ n * q ^ n * (1 - acc) =
        ∑ y : Fin m → Bool, ∑ u : Fin n → Bool, ∑ z : Fin n → Bool,
          ((flipWeight p q z : ℝ) * (if passes (foldTable B) (foldTable A) u y
            (noisyQuery π u y z) then 1 else 0) -
          (if foldIndex u = foldIndex (noisyQuery π u y z) then (flipWeight p q z : ℝ)
            else 0)) := by
      simp only [sum_sub_distrib]; rw [hfull]; ring
    rw [this]
    gcongr with y _ u _ z _
    have hw : (0 : ℝ) ≤ flipWeight p q z := by positivity
    split <;> split <;> linarith

end Cslib.Complexity.Hastad.LongCode
