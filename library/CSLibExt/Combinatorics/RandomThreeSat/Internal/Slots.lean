/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing from independent signed occurrences to proper clauses

Each proper clause can be ordered in six ways. For `n ≥ 6` and `m ≤ 4n`, the slot failure
probability is at least `exp (-24)` times the failure probability for proper clauses.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

open CSLibExt.Combinatorics.RandomThreeSat Filter Topology

/-- An ordered list of triples of signed variables, allowing repetitions. -/
abbrev Slots (n m : ℕ) := Fin m × Fin 3 → Fin n × Bool

/-- Some assignment makes at least one entry of each triple true. -/
def Solvable {n m : ℕ} (F : Slots n m) : Prop :=
  ∃ a : Fin n → Bool, ∀ j : Fin m, ∃ k : Fin 3, a (F (j,k)).1 = (F (j,k)).2

noncomputable section

open Classical in
/-- Fraction of unsatisfiable slot arrays, taken to be zero for an empty sample space. -/
def badSlots (n m : ℕ) : ℝ :=
  (Fintype.card { F : Slots n m // ¬Solvable F } : ℝ) / Fintype.card (Slots n m)

variable {n m : ℕ}

private def enum (c : Clause n) : Fin 3 ≃ ↥c.val.1 :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, c.property.1])).symm

private def ordered (c : Clause n) (p : Equiv.Perm (Fin 3)) (i : Fin 3) : Fin n × Bool :=
  let x := enum c (p i)
  (x.val, c.val.2 x.val)

private theorem mem_iff (c : Clause n) (p : Equiv.Perm (Fin 3)) (x : Fin n) :
    x ∈ c.val.1 ↔ ∃ i, (ordered c p i).1 = x := by
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := (enum c).surjective ⟨x, hx⟩
    obtain ⟨i, rfl⟩ := p.surjective j
    exact ⟨i, congrArg Subtype.val hj⟩
  · rintro ⟨i, rfl⟩
    exact (enum c (p i)).property

private theorem ordered_injective {c d : Clause n} {p r : Equiv.Perm (Fin 3)}
    (h : ∀ i, ordered c p i = ordered d r i) : c = d ∧ p = r := by
  have he : c.val.1 = d.val.1 := by
    ext x
    rw [mem_iff c p, mem_iff d r]
    simp only [h]
  have hc : c = d := by
    refine Subtype.ext (Prod.ext he ?_)
    funext x
    by_cases hx : x ∈ c.val.1
    · obtain ⟨i, hi⟩ := (mem_iff c p x).1 hx
      rw [← hi]
      calc
        _ = (ordered c p i).2 := rfl
        _ = d.val.2 (ordered c p i).1 := by rw [h i]; rfl
    · exact (c.property.2 x hx).trans (d.property.2 x (by rwa [← he])).symm
  subst d
  refine ⟨rfl, Equiv.ext fun i => (enum c).injective (Subtype.ext ?_)⟩
  exact congrArg Prod.fst (h i)

open Classical in
private theorem bad_card (n m : ℕ) :
    Fintype.card {F : Formula n m // ¬ Satisfiable F} * 6 ^ m ≤
      Fintype.card {G : Slots n m // ¬ Solvable G} := by
  let P := Fin m → Equiv.Perm (Fin 3)
  have hP : Fintype.card P = 6 ^ m := by
    simp only [P, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm]
    rfl
  let put (F : Formula n m) (p : P) : Slots n m := fun x => ordered (F x.1) (p x.1) x.2
  have preserve (F : Formula n m) (p : P) (h : Solvable (put F p)) : Satisfiable F := by
    obtain ⟨a, ha⟩ := h
    refine ⟨a, fun j => ?_⟩
    obtain ⟨k, hk⟩ := ha j
    exact ⟨_, (enum (F j) (p j k)).property, hk⟩
  rw [← hP, ← Fintype.card_prod]
  refine Fintype.card_le_of_injective
    (fun x => ⟨put x.1.val x.2, mt (preserve _ _) x.1.property⟩) ?_
  intro x y h
  have he : put x.1.val x.2 = put y.1.val y.2 := congrArg Subtype.val h
  have ht (j : Fin m) : x.1.val j = y.1.val j ∧ x.2 j = y.2 j :=
    ordered_injective (fun k => congrFun he (j,k))
  exact Prod.ext (Subtype.ext (funext fun j => (ht j).1)) (funext fun j => (ht j).2)

private theorem ratio_base (hn : 6 ≤ n) :
    1 - 3 / (n : ℝ) ≤ (Fintype.card (Clause n) : ℝ) * 6 / (2 * n : ℝ)^3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he : Fintype.card (Clause n) * 6 = 8 * n.descFactorial 3 := by
    rw [card_clause, Nat.descFactorial_eq_factorial_mul_choose]
    norm_num [Nat.factorial]
    ring
  have hr : (Fintype.card (Clause n) : ℝ) * 6 = 8 * (n : ℝ) * (n-1) * (n-2) := by
    have h₁ : ((n-1 : ℕ) : ℝ) = n-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h₂ : ((n-2 : ℕ) : ℝ) = n-2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [← Nat.cast_ofNat (n := 6), ← Nat.cast_mul, he]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.cast_mul,
      Nat.cast_ofNat, h₁, h₂, Nat.cast_one]
    ring
  rw [hr]
  field_simp
  nlinarith

private theorem ratio_whole (hn : 6 ≤ n) (hm : (m : ℝ) ≤ 4 * n) :
    Real.exp (-24) ≤ ((Fintype.card (Formula n m) : ℝ) * 6 ^ m) / Fintype.card (Slots n m) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp : 3 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn']
    linarith [show (6 : ℝ) ≤ n by exact_mod_cast hn]
  have he : Real.exp (-(2 * (3 / (n : ℝ)))) ≤ 1 - 3 / (n : ℝ) := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (by linarith : 0 ≤ 1 - 3 / (n : ℝ)))
    nlinarith [show 0 ≤ 3 / (n : ℝ) by positivity]
  have hh : Real.exp (-24) ≤ Real.exp (-(2 * (3 / (n : ℝ)))) ^ m := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    field_simp
    linarith
  have hslots : Fintype.card (Slots n m) = ((2 * n)^3)^m := by
    simp only [Slots, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [mul_comm n 2, mul_comm m 3, pow_mul]
  rw [hslots]
  simp only [Formula, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_pow, ← div_pow]
  exact hh.trans (pow_le_pow_left₀ (Real.exp_pos _).le (he.trans (ratio_base hn)) _)

open Classical in
private theorem badSlots_ge (hn : 6 ≤ n) (hm : (m : ℝ) ≤ 4 * n) :
    (1 - satProb n m) * Real.exp (-24) ≤ badSlots n m := by
  have hn' : 3 ≤ n := by omega
  have htot : (0 : ℝ) < Fintype.card (Formula n m) := by exact_mod_cast formula_card_pos hn'
  have hs : (0 : ℝ) < Fintype.card (Slots n m) := by
    simp only [Slots, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have : 0 < n := by omega
    positivity
  have hle := Fintype.card_subtype_le (Satisfiable (n := n) (m := m))
  have he : (1 - satProb n m) * Fintype.card (Formula n m) =
      (Fintype.card {F : Formula n m // ¬ Satisfiable F} : ℝ) := by
    rw [satProb, sub_mul, one_mul, div_mul_cancel₀ _ htot.ne',
      Fintype.card_subtype_compl, Nat.cast_sub hle]
  refine (mul_le_mul_of_nonneg_left (ratio_whole hn hm) (sub_nonneg.mpr satProb_le_one)).trans ?_
  rw [← mul_div_assoc, ← mul_assoc, he, badSlots, div_le_div_iff_of_pos_right hs]
  exact_mod_cast bad_card n m

-- At density 3.52, vanishing failure for independent slots transfers to proper clauses.
theorem tendsto_of_slots (h : Tendsto (fun n : ℕ => badSlots n ⌊(352/100 : ℝ)*n⌋₊)
    atTop (𝓝 0)) : Tendsto (fun n : ℕ => satProb n ⌊(352/100 : ℝ)*n⌋₊) atTop (𝓝 1) := by
  have hp := Real.exp_pos (-24)
  have hz := (tendsto_const_nhds (x := (1 : ℝ))).sub (h.div_const (Real.exp (-24)))
  rw [zero_div, sub_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hz tendsto_const_nhds ?_
    (Eventually.of_forall fun n => satProb_le_one)
  filter_upwards [eventually_ge_atTop 6] with n hn
  have hm : (⌊(352/100 : ℝ) * n⌋₊ : ℝ) ≤ 4 * n :=
    (Nat.floor_le (by positivity)).trans (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  exact sub_le_comm.mp ((le_div_iff₀ hp).mpr (badSlots_ge hn hm))

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
