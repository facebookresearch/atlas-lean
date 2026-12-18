/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Finset.Powerset

/-! # Rank of the parity multiplier on low-degree functions -/

@[expose] public section

namespace ParityMultiplier

open Finset Submodule Module

local notation "K" => ZMod 3
local notation "Cube" n => Fin n → (ZMod 3)ˣ
local notation "Functions" n => (Fin n → (ZMod 3)ˣ) → ZMod 3

/-- **Squarefree sign monomial.**
An input is a vector of $n$ nonzero elements of the three-element field, hence a vector of signs.
Multiply the coordinates indexed by a subset $s$; the empty product is one. This function is
multilinear of degree $|s|$ in sign coordinates.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, Example 22.6, p. 440, uses multilinear representations over the
three-element field. We use the two units as Boolean inputs, with negative sign encoding one. -/
def character {n : ℕ} (s : Finset (Fin n)) (x : Cube n) : K := ∏ i ∈ s, (x i : K)

private def hom {n : ℕ} (s : Finset (Fin n)) : (Cube n) →* K where
  toFun := character s
  map_one' := by simp [character]
  map_mul' x y := by simp [character, prod_mul_distrib]

private theorem independent (n : ℕ) : LinearIndependent K (character (n := n)) := by
  apply (linearIndependent_monoidHom (Cube n) K).comp (hom (n := n))
  intro s t he
  ext i
  let probe (j : Fin n) : Kˣ := if j = i then -1 else 1
  have hv := congrArg (fun f : (Cube n) →* K => f probe) he
  change (∏ j ∈ s, (probe j : K)) = ∏ j ∈ t, (probe j : K) at hv
  have hp (j : Fin n) : (probe j : K) = if j = i then -1 else 1 := by
    split_ifs with h <;> simp [probe, h]
  simp only [hp, Finset.prod_ite_eq'] at hv
  have hne : (-1 : K) ≠ 1 := by decide
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp only [hs, ht, ↓reduceIte] at hv ⊢ <;> tauto

private theorem mul_complement {n : ℕ} (s : Finset (Fin n)) :
    character univ * character s = character sᶜ := by
  funext x
  have hu (a : Kˣ) : (a : K) * a = 1 := by decide +revert
  change (∏ i, (x i : K)) * (∏ i ∈ s, (x i : K)) = ∏ i ∈ sᶜ, (x i : K)
  rw [← s.prod_mul_prod_compl, mul_right_comm, ← Finset.prod_mul_distrib]
  simp [hu]

/-- **The full sign product gives the zero-or-one parity bit.**
For any vector of $n$ signs over the field of order three, subtracting one from the product of
all coordinates gives one when an odd number are negative and zero otherwise. This includes
the empty vector, which has even parity.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, Example 22.6, p. 440, applies its multiplier to a polynomial
representing Boolean parity. This identity verifies the sign-coordinate encoding used here. -/
theorem parity_value {n : ℕ} (x : Cube n) :
    character univ x - 1 = if Odd (univ.filter fun i => x i = -1).card then 1 else 0 := by
  have hunit (u : Kˣ) : (u : K) = if u = -1 then -1 else 1 := by decide +revert
  have hp : character univ x = (-1 : K) ^ (univ.filter fun i => x i = -1).card := by
    unfold character
    simp only [fun i => hunit (x i), prod_ite, prod_const, one_pow, mul_one]
  rw [hp]
  split_ifs with h
  · rw [h.neg_one_pow]
    decide
  · rw [((Nat.even_or_odd _).resolve_right h).neg_one_pow, sub_self]

private abbrev basisSpan {n : ℕ} (P : Finset (Fin n) → Prop) : Submodule K (Functions n) :=
  Submodule.span K (Set.range fun s : {s // P s} => character s.val)

private theorem generator {n : ℕ} {P : Finset (Fin n) → Prop} {s} (h : P s) :
    character s ∈ basisSpan P := Submodule.subset_span ⟨⟨s, h⟩, rfl⟩

/-- **Low-degree parity-multiplier space.**
Use an even number $2m$ of Boolean coordinates, encoded by signs over the field with three
elements. Let $L$ be the span of the squarefree monomials of degrees strictly less than $m$.
This is the space of functions $p\ell_1+\ell_2$ with both multipliers in $L$, where $p$ is
the zero-or-one indicator of odd parity: the product of all signs minus one in this field.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, Example 22.6, p. 440, displays this multiplier space for a
Boolean function; here we specialize it to parity and take the strict degree cutoff literally. -/
noncomputable def multiplierSpace (m : ℕ) : Submodule K (Functions (2*m)) :=
  let L := Submodule.span K (Set.range fun s : {s : Finset (Fin (2*m)) // s.card < m} =>
    character s.val)
  (L.map (LinearMap.mulLeft K (character univ - 1))) ⊔ L

private theorem space_eq (m : ℕ) : multiplierSpace m = basisSpan (fun s => s.card ≠ m) := by
  let L : Submodule K (Functions (2*m)) := basisSpan (fun s => s.card < m)
  let A : Submodule K (Functions (2*m)) := basisSpan (fun s => s.card ≠ m)
  let T := LinearMap.mulLeft K ((character (n := 2*m) univ) - 1)
  change L.map T ⊔ L = A
  have hT (s : Finset (Fin (2*m))) : T (character s) = character sᶜ - character s := by
    rw [show T = LinearMap.mulLeft K ((character (n := 2*m) univ) - 1) from rfl,
      LinearMap.mulLeft_apply, sub_mul, one_mul, mul_complement]
  have hL : L ≤ A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    exact generator s.prop.ne
  have hcard (s : Finset (Fin (2*m))) : sᶜ.card + s.card = 2*m := by
    simpa only [Fintype.card_fin] using s.card_compl_add_card
  apply le_antisymm
  · apply sup_le _ hL
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    change T (character s) ∈ A
    rw [hT]
    exact A.sub_mem (generator (by have := hcard s; omega)) (generator hs.ne)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    by_cases hlo : s.card < m
    · exact (show L ≤ L.map T ⊔ L from le_sup_right) (generator hlo)
    · have hco : sᶜ.card < m := by have := hcard s; omega
      have hc : character sᶜ ∈ L := generator hco
      change character s ∈ L.map T ⊔ L
      refine Submodule.mem_sup.mpr ⟨T (character sᶜ), Submodule.mem_map_of_mem hc,
        character sᶜ, hc, ?_⟩
      simp [hT]

/-- **Exact rank deficit of parity at the strict half-degree cutoff.**
With $2m$ sign bits over the three-element field, the dimension of the parity-multiplier space
plus $\binom{2m}{m}$ equals $2^{2m}$. Precisely the middle layer of squarefree sign monomials
is missing. The formula includes zero width, when the strict degree cutoff leaves no generators.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, Example 22.6, p. 440, displays the multiplier space with strict
degree cutoff and states a three-quarters threshold for parity. Its exact rank and finite-width
range for this cutoff are proved here. -/
theorem rank_add_middle (m : ℕ) :
    finrank K (multiplierSpace m) + (2*m).choose m = 2^(2*m) := by
  classical
  let I := {s : Finset (Fin (2*m)) // s.card ≠ m}
  have hind := (independent (2*m)).comp (Subtype.val : I → _) Subtype.val_injective
  have hdim : finrank K (multiplierSpace m) = Fintype.card I := by
    rw [space_eq]
    exact finrank_span_eq_card hind
  rw [hdim]
  dsimp only [I]
  let P (s : Finset (Fin (2*m))) := s.card = m
  have h := Fintype.card_subtype_compl P
  have hle := Fintype.card_le_of_injective (Subtype.val : Subtype P → _) Subtype.val_injective
  dsimp [P] at h hle
  simp only [Fintype.card_finset_len, Fintype.card_finset, Fintype.card_fin] at h hle
  rw [h, Nat.sub_add_cancel hle]

private theorem middle_le_quarter {m : ℕ} (hm : 5 ≤ m) : 4*m.centralBinom ≤ 4^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    have hstep : (m+1).centralBinom ≤ 4*m.centralBinom := by
      apply Nat.le_of_mul_le_mul_left (c := m+1) _ (by omega)
      rw [Nat.succ_mul_centralBinom_succ]
      nlinarith
    rw [pow_succ]
    omega

/-- **Parity passes the three-quarters rank test exactly from ten bits onward.**
For $2m$ Boolean input bits with the strict degree cutoff $m$ over the field of three elements,
the rank of the space $pL+L$ for the zero-or-one parity function $p$ is at least three quarters
of the truth-table length if and only if $m\ge5$.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, Example 22.6, p. 440, asserts that parity meets its displayed
rank threshold at even width. With the stated strict degree convention the assertion holds
for all even widths at least ten; the exact finite-width qualification is proved here. -/
theorem passes_iff (m : ℕ) : 3 * 2^(2*m) ≤ 4 * finrank K (multiplierSpace m) ↔ 5 ≤ m := by
  have h := rank_add_middle m
  change _ + m.centralBinom = _ at h
  have hp : 2^(2*m) = 4^m := by rw [pow_mul]; norm_num
  rw [hp] at h ⊢
  constructor
  · intro hpass
    by_contra! hsmall
    have hh : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Nat.centralBinom, Nat.choose] at h hpass <;> omega
  · intro hm
    have := middle_le_quarter hm
    omega

end ParityMultiplier
