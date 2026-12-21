/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Histoires d'Hermite

A *histoire d'Hermite* of size `n` is a Dyck path of semilength `n` whose `i`-th up-step carries
a label in `[1, yᵢ]`, where `yᵢ` is the height reached by that up-step (Roblet and Viennot,
Section 1.2). There are `(2 n - 1)‼` of them, as many as the perfect matchings of `2 n` points;
the bijection with perfect matchings is not formalised here. A histoire is *indecomposable* when
its Dyck path touches the axis only at its two ends.

## Main definitions

* `DyckWord.upStepHeight p i`: the height `yᵢ` reached by the `i`-th up-step of `p` (from `0`).
* `DyckWord.upStepHeightSeqs n`: the sequences `(y₀, …, y_{n-1})` with `y₀ = 1` and
  `1 ≤ yᵢ₊₁ ≤ yᵢ + 1`.
* `HistoireDHermite n`: the histoires d'Hermite of size `n`, a Dyck path of semilength `n` with
  a label `ℓᵢ ∈ [1, yᵢ]` on each up-step.
* `HistoireDHermite.IsIndecomposable`: the Dyck path returns to the axis only at its end.

## Main results

* `DyckWord.sum_prod_upStepHeight`: a weighted sum over Dyck paths of semilength `n` of a
  product over their up-step heights is the same sum over `DyckWord.upStepHeightSeqs n`. This is
  the counting form of the encoding of a Dyck path by its up-step heights (Disanto and Rosenberg,
  eq. 3); the encoding itself, path by path, is not proved here.
* `card_histoireDHermite`: there are `(2 n - 1)‼` histoires d'Hermite of size `n`
  (Roblet and Viennot, Section 1.2).
* `card_indecomposable_histoireDHermite`: the indecomposable histoires of size `n + 1` number
  `∑_{y ∈ DyckWord.upStepHeightSeqs n} ∏ᵢ (yᵢ + 1)`.
* `doubleFactorial_eq_sum_card_indecomposable`: `(2 n + 1)‼ = ∑_{k ≤ n} h'_{k+1} (2 (n - k) - 1)‼`,
  where `h'_j` is the number of indecomposable histoires of size `j`.

## Proof sketch

Disanto and Rosenberg obtain the last two counts bijectively: removing the first and the last
step of an indecomposable histoire of size `n + 1` leaves a Dyck path of semilength `n` whose
`i`-th up-step carries a label in `[1, yᵢ + 1]` (eqs. 9–10), and a histoire of size `n + 1` splits
at the first return of its path into an indecomposable one of size `k + 1` and any histoire of size
`n - k` (Section 3.3). These decompositions of individual histoires are not formalised here; the
identities are proved by counting.

All counts are evaluated through the weighted path numbers `pw g n r` (private): the sum, over
the lattice paths from height `r` down to `0` with `n` up-steps, of the product of `g` over the
heights their up-steps reach. They satisfy `pw g (n + 1) r = ∑_{j ≤ r} g (j + 1) pw g n (j + 1)`,
splitting off the down-steps before the first up-step and that up-step. The first-return
decomposition of Dyck paths gives `W_g (n + 1) = ∑_k g 1 W_{g (· + 1)} k W_g (n - k)` for the sums
`W_g n` over Dyck paths, and `pw` satisfies the same recursion (`pw_succ_eq_sum`, from a
first-passage identity), so `W_g n = pw g n 0`. For `g = id`,
`pw id n r = C(2 n + r, r) (2 n - 1)‼`.

## References

* E. Roblet and X. G. Viennot, *Théorie combinatoire des T-fractions et approximants de Padé en
  deux points*, Discrete Math. 153 (1996), 271–288, Section 1.2.
* F. Disanto and N. A. Rosenberg, *Coalescent histories for lodgepole species trees*,
  J. Comput. Biol. 22 (2015), 918–929, Section 3.3; arXiv:1503.03560.
-/

@[expose] public section

open DyckStep Finset
open scoped Nat

namespace DyckWord

/-- The heights reached by the up-steps of a sequence of steps started at height `h`, in order.
Heights are integers, so that the sequence need not stay above the axis. -/
def upHeightsFrom : ℤ → List DyckStep → List ℤ
  | _, [] => []
  | h, U :: s => (h + 1) :: upHeightsFrom (h + 1) s
  | h, D :: s => upHeightsFrom (h - 1) s

/-- The height `yᵢ` reached by the `i`-th up-step of the Dyck path `p`, counting up-steps from
`0` and starting the path at height `0`; `0` when `p` has at most `i` up-steps. -/
def upStepHeight (p : DyckWord) (i : ℕ) : ℕ :=
  ((upHeightsFrom 0 p.toList).getD i 0).toNat

end DyckWord

/-- The sequences `(y₀, …, y_{n-1})` of positive integers with `y₀ = 1` and `yᵢ₊₁ ≤ yᵢ + 1`
(`DyckWord.mem_upStepHeightSeqs`); each `yᵢ` is at most `i + 1`, which makes the set finite.
Disanto and Rosenberg (eq. 3) encode each Dyck path of semilength `n` by the sequence of its
up-step heights, one of these sequences; that path-by-path encoding is not proved here. What is
proved is its counting form, `DyckWord.sum_prod_upStepHeight`: a sum over these paths of a product
over their up-step heights equals the same sum over these sequences. -/
def DyckWord.upStepHeightSeqs (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n => Finset.Icc 1 ((i : ℕ) + 1)).filter fun y =>
    (∀ i : Fin n, (i : ℕ) = 0 → y i = 1) ∧ ∀ i j : Fin n, (j : ℕ) = i + 1 → y j ≤ y i + 1

/-- The **histoires d'Hermite** of size `n`: a Dyck path `p` of semilength `n` together with a
label `ℓᵢ ∈ [1, yᵢ]` on its `i`-th up-step, where `yᵢ = p.upStepHeight i` is the height that
up-step reaches. -/
abbrev HistoireDHermite (n : ℕ) : Type :=
  Σ p : {p : DyckWord // p.semilength = n}, ∀ i : Fin n, Finset.Icc 1 (p.1.upStepHeight i)

namespace HistoireDHermite

/-- A histoire d'Hermite is **indecomposable** when its Dyck path is nonempty and touches the
axis only at its two ends (`DyckWord.IsNested`). -/
def IsIndecomposable {n : ℕ} (x : HistoireDHermite n) : Prop :=
  x.1.1.IsNested

/-! ### Weighted path numbers -/

/-- `pw g n r`: the sum, over the lattice paths from height `r` down to `0` with `n` up-steps that
never go below the axis, of the product of `g` over the heights their up-steps reach. The
recursion splits off the down-steps before the first up-step and that up-step, which reaches
height `j + 1` for some `j ≤ r`. -/
private def pw (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, r => ∑ j ∈ range (r + 1), g (j + 1) * pw g n (j + 1)

private theorem pw_zero (g : ℕ → ℕ) (r : ℕ) : pw g 0 r = 1 := rfl

private theorem pw_succ_zero (g : ℕ → ℕ) (n : ℕ) : pw g (n + 1) 0 = g 1 * pw g n 1 := by
  simp [pw]

private theorem pw_succ_succ (g : ℕ → ℕ) (n r : ℕ) :
    pw g (n + 1) (r + 1) = g (r + 2) * pw g n (r + 2) + pw g (n + 1) r := by
  simp only [pw]
  rw [sum_range_succ, add_comm]

/-- First passage through height `0`: a path from height `r + 1` first reaches `0` after a path
from `r + 1` to `1` that stays above the axis (a path from `r` to `0` with heights shifted by
one) and a down-step, and then continues from `0`. -/
private theorem pw_succ_eq_sum (g : ℕ → ℕ) (n r : ℕ) :
    pw g n (r + 1) =
      ∑ k ∈ range (n + 1), pw (fun j => g (j + 1)) k r * pw g (n - k) 0 := by
  induction n generalizing r with
  | zero => simp [pw_zero]
  | succ n ih =>
    induction r with
    | zero =>
      rw [sum_range_succ', pw_succ_succ, pw_succ_zero g n, ih 1, mul_sum]
      simp only [pw_succ_zero, pw_zero, Nat.sub_zero, Nat.add_sub_add_right, Nat.reduceAdd,
        one_mul]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    | succ r ihr =>
      rw [pw_succ_succ, ihr, ih (r + 2),
        sum_range_succ' (fun k => pw (fun j => g (j + 1)) k (r + 1) * pw g (n + 1 - k) 0),
        sum_range_succ' (fun k => pw (fun j => g (j + 1)) k r * pw g (n + 1 - k) 0)]
      simp only [pw_succ_succ, pw_zero, Nat.add_sub_add_right, mul_sum, add_mul, sum_add_distrib,
        show r + 1 + 2 = r + 2 + 1 by ring]
      rw [← add_assoc]
      congr 2
      exact sum_congr rfl fun k _ => by ring

/-- The first-return recursion for the weighted path numbers from height `0`. -/
private theorem pw_succ_zero_eq_sum (g : ℕ → ℕ) (n : ℕ) :
    pw g (n + 1) 0 =
      ∑ k ∈ range (n + 1), g 1 * pw (fun j => g (j + 1)) k 0 * pw g (n - k) 0 := by
  rw [pw_succ_zero, pw_succ_eq_sum, mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- With weight `y` on an up-step reaching height `y`, `pw id n r = C(2 n + r, r) (2 n - 1)‼`. -/
private theorem pw_id (n r : ℕ) : pw id n r = (2 * n + r).choose r * (2 * n - 1)‼ := by
  induction n generalizing r with
  | zero => simp [pw_zero]
  | succ n ih =>
    have hdf : (2 * (n + 1) - 1)‼ = (2 * n + 1) * (2 * n - 1)‼ := by
      rcases n with _ | n
      · rfl
      · rw [show 2 * (n + 1 + 1) - 1 = (2 * n + 1) + 2 by omega, Nat.doubleFactorial_add_two,
          show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
        ring
    induction r with
    | zero =>
      rw [pw_succ_zero, ih, hdf]
      simp [Nat.choose_one_right]
    | succ r ihr =>
      rw [pw_succ_succ, ihr, ih, hdf]
      have key := Nat.choose_succ_right_eq (2 * n + (r + 2)) (r + 1)
      rw [show 2 * n + (r + 2) - (r + 1) = 2 * n + 1 by omega] at key
      have pascal := Nat.choose_succ_succ (2 * n + (r + 2)) r
      rw [show 2 * (n + 1) + (r + 1) = 2 * n + (r + 2) + 1 by ring, pascal,
        show 2 * (n + 1) + r = 2 * n + (r + 2) by ring]
      simp only [id]
      nlinarith [key]

/-! ### Up-step heights -/

private theorem upHeightsFrom_add (h d : ℤ) (s : List DyckStep) :
    DyckWord.upHeightsFrom (h + d) s = (DyckWord.upHeightsFrom h s).map (· + d) := by
  induction s generalizing h with
  | nil => rfl
  | cons a s ih =>
    cases a
    · simp only [DyckWord.upHeightsFrom, List.map_cons, ← ih]
      rw [show h + d + 1 = h + 1 + d by ring]
    · simp only [DyckWord.upHeightsFrom]
      rw [show h + d - 1 = h - 1 + d by ring, ih]

private theorem upHeightsFrom_append (h : ℤ) (s t : List DyckStep) :
    DyckWord.upHeightsFrom h (s ++ t) =
      DyckWord.upHeightsFrom h s ++
        DyckWord.upHeightsFrom (h + s.count U - s.count D) t := by
  induction s generalizing h with
  | nil => simp [DyckWord.upHeightsFrom]
  | cons a s ih =>
    cases a
    · simp only [List.cons_append, DyckWord.upHeightsFrom, ih, List.count_cons_self,
        List.count_cons_of_ne (show (U : DyckStep) ≠ D by decide), List.cons.injEq, true_and]
      congr 2
      push_cast
      ring
    · simp only [List.cons_append, DyckWord.upHeightsFrom, ih, List.count_cons_self,
        List.count_cons_of_ne (show (D : DyckStep) ≠ U by decide)]
      congr 2
      push_cast
      ring

private theorem length_upHeightsFrom (h : ℤ) (s : List DyckStep) :
    (DyckWord.upHeightsFrom h s).length = s.count U := by
  induction s generalizing h with
  | nil => rfl
  | cons a s ih =>
    cases a <;> simp [DyckWord.upHeightsFrom, ih]

private theorem upHeightsFrom_zero_add (p q : DyckWord) :
    DyckWord.upHeightsFrom 0 (p + q).toList =
      DyckWord.upHeightsFrom 0 p.toList ++ DyckWord.upHeightsFrom 0 q.toList := by
  change DyckWord.upHeightsFrom 0 (p.toList ++ q.toList) = _
  rw [upHeightsFrom_append, p.count_U_eq_count_D]
  simp

private theorem upHeightsFrom_zero_nest (p : DyckWord) :
    DyckWord.upHeightsFrom 0 p.nest.toList =
      1 :: (DyckWord.upHeightsFrom 0 p.toList).map (· + 1) := by
  change DyckWord.upHeightsFrom 0 (U :: (p.toList ++ [D])) = _
  rw [DyckWord.upHeightsFrom, upHeightsFrom_append, ← upHeightsFrom_add]
  simp [DyckWord.upHeightsFrom]

private theorem length_upHeightsFrom_zero (p : DyckWord) :
    (DyckWord.upHeightsFrom 0 p.toList).length = p.semilength :=
  length_upHeightsFrom 0 _

/-! ### Sums over Dyck paths -/

/-- The weighted sum over the Dyck paths of semilength `n` of the product of `G` over the heights
their up-steps reach. -/
private def dw (G : ℤ → ℕ) (n : ℕ) : ℕ :=
  ∑ p : {p : DyckWord // p.semilength = n}, ((DyckWord.upHeightsFrom 0 p.1.toList).map G).prod

/-- The Dyck paths of semilength `n + 1` whose first return comes after a path of semilength
`k` are the words `nest a + b` with `a` of semilength `k` and `b` of semilength `n - k`. -/
private def firstReturnEquiv (n : ℕ) (k : Fin (n + 1)) :
    {p : {p : DyckWord // p.semilength = n + 1} //
        (⟨p.1.insidePart.semilength, by
          have h : p.1 ≠ 0 := fun h => by simpa [h] using p.2
          have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one h
          omega⟩ : Fin (n + 1)) = k} ≃
      {a : DyckWord // a.semilength = k} × {b : DyckWord // b.semilength = n - k} where
  toFun p := by
    refine (⟨p.1.1.insidePart, ?_⟩, ⟨p.1.1.outsidePart, ?_⟩)
    · exact congrArg Fin.val p.2
    · have h : p.1.1 ≠ 0 := fun h => by simpa [h] using p.1.2
      have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one h
      have hk := congrArg Fin.val p.2
      simp only at hk
      have := p.1.2
      omega
  invFun ab := by
    refine ⟨⟨ab.1.1.nest + ab.2.1, ?_⟩, ?_⟩
    · have := ab.1.2
      have := ab.2.2
      have := k.2
      simp only [DyckWord.semilength_add, DyckWord.semilength_nest]
      omega
    · ext
      simp [DyckWord.insidePart_add DyckWord.nest_ne_zero, ab.1.2]
  left_inv p := by
    have h : p.1.1 ≠ 0 := fun h => by simpa [h] using p.1.2
    ext
    simp [DyckWord.nest_insidePart_add_outsidePart h]
  right_inv ab := by
    ext <;> simp [DyckWord.insidePart_add DyckWord.nest_ne_zero,
      DyckWord.outsidePart_add DyckWord.nest_ne_zero]

/-- The first-return recursion for the weighted sums over Dyck paths. -/
private theorem dw_succ (G : ℤ → ℕ) (n : ℕ) :
    dw G (n + 1) = ∑ k ∈ range (n + 1), G 1 * dw (fun y => G (y + 1)) k * dw G (n - k) := by
  rw [dw, ← Fintype.sum_fiberwise (fun p : {p : DyckWord // p.semilength = n + 1} =>
    (⟨p.1.insidePart.semilength, by
      have h : p.1 ≠ 0 := fun h => by simpa [h] using p.2
      have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one h
      omega⟩ : Fin (n + 1))), ← Fin.sum_univ_eq_sum_range
    (fun k => G 1 * dw (fun y => G (y + 1)) k * dw G (n - k))]
  refine Fintype.sum_congr _ _ fun k => ?_
  rw [← (firstReturnEquiv n k).symm.sum_comp, Fintype.sum_prod_type]
  simp only [dw, mul_sum, sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro b
  simp only [firstReturnEquiv, Equiv.coe_fn_symm_mk, upHeightsFrom_zero_add,
    upHeightsFrom_zero_nest, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    List.map_map]
  rfl

/-- The weighted sums over Dyck paths are the weighted path numbers from height `0`. -/
private theorem dw_eq_pw (n : ℕ) : ∀ G : ℤ → ℕ, dw G n = pw (fun j => G j) n 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G
    rcases n with _ | n
    · simp only [dw, pw_zero]
      rw [Fintype.sum_eq_single ⟨0, rfl⟩]
      · rfl
      · intro p hp
        refine absurd (Subtype.ext (DyckWord.toList_eq_nil.1 (List.eq_nil_of_length_eq_zero ?_))) hp
        have := p.1.two_mul_semilength_eq_length
        rw [p.2] at this
        omega
    · rw [dw_succ, pw_succ_zero_eq_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k < n + 1 := mem_range.1 hk
      rw [ih k (by omega), ih (n - k) (by omega)]
      push_cast
      rfl

private theorem prod_getD_toNat (f : ℕ → ℕ) (L : List ℤ) (n : ℕ) (h : L.length = n) :
    ∏ i : Fin n, f ((L.getD i 0).toNat) = (L.map fun y => f y.toNat).prod := by
  subst h
  rw [← Fin.prod_univ_fun_getElem]
  exact Fintype.prod_congr _ _ fun i => by simp [List.getD_eq_getElem?_getD]

/-- For a Dyck path `p` of semilength `n`, the product of `g` over the up-step heights
`p.upStepHeight i`, `i < n`, is the product of `g ∘ Int.toNat` over `upHeightsFrom 0 p.toList`. -/
private theorem prod_upStepHeight_eq (g : ℕ → ℕ) {p : DyckWord} {n : ℕ} (h : p.semilength = n) :
    ∏ i : Fin n, g (p.upStepHeight i) =
      ((DyckWord.upHeightsFrom 0 p.toList).map fun y => g y.toNat).prod :=
  prod_getD_toNat g _ n ((length_upHeightsFrom_zero p).trans h)

/-- The sum over Dyck paths of a product over their up-step heights is a weighted path number. -/
private theorem sum_prod_upStepHeight_eq_pw (g : ℕ → ℕ) (n : ℕ) :
    ∑ p : {p : DyckWord // p.semilength = n}, ∏ i : Fin n, g (p.1.upStepHeight i) =
      pw g n 0 := by
  exact (Fintype.sum_congr _ _ fun p => prod_upStepHeight_eq g p.2).trans
    (by simpa only [dw, Int.toNat_natCast] using dw_eq_pw n fun y => g y.toNat)

/-! ### Height sequences -/

/-- The up-step height sequences of the paths from height `r` down to `0` with `n` up-steps:
`y₀ ≤ r + 1`, then `yᵢ₊₁ ≤ yᵢ + 1`, all positive. -/
private def hsr : (n : ℕ) → ℕ → Finset (Fin n → ℕ)
  | 0, _ => {Fin.elim0}
  | n + 1, r => (range (r + 1)).biUnion fun j => (hsr n (j + 1)).image (Fin.cons (j + 1))

private theorem sum_prod_hsr (g : ℕ → ℕ) (n r : ℕ) :
    ∑ y ∈ hsr n r, ∏ i, g (y i) = pw g n r := by
  induction n generalizing r with
  | zero => simp [hsr, pw_zero]
  | succ n ih =>
    rw [hsr, sum_biUnion]
    · refine sum_congr rfl fun j _ => ?_
      rw [sum_image fun a _ b _ hab => Fin.cons_right_injective _ hab]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_sum, ih]
    · intro j _ j' _ hjj'
      simp only [Function.onFun]
      rw [disjoint_left]
      intro y hy hy'
      obtain ⟨a, -, rfl⟩ := mem_image.1 hy
      obtain ⟨b, -, hb⟩ := mem_image.1 hy'
      have := congrFun hb 0
      simp only [Fin.cons_zero] at this
      omega

/-- The conditions defining the height sequences from height `r`. -/
private def HsrCond {n : ℕ} (r : ℕ) (y : Fin n → ℕ) : Prop :=
  (∀ i, 1 ≤ y i) ∧ (∀ i : Fin n, (i : ℕ) = 0 → y i ≤ r + 1) ∧
    ∀ i j : Fin n, (j : ℕ) = i + 1 → y j ≤ y i + 1

private theorem hsrCond_cons {n : ℕ} (r a : ℕ) (y : Fin n → ℕ) :
    HsrCond r (Fin.cons a y : Fin (n + 1) → ℕ) ↔ 1 ≤ a ∧ a ≤ r + 1 ∧ HsrCond a y := by
  constructor
  · rintro ⟨h1, h0, hs⟩
    refine ⟨by simpa using h1 0, by simpa using h0 0 rfl, fun i => by simpa using h1 i.succ,
      fun i hi => ?_, fun i j hij => ?_⟩
    · have := hs 0 i.succ (by simp [hi])
      simpa using this
    · have := hs i.succ j.succ (by simp [hij])
      simpa using this
  · rintro ⟨ha1, har, h1, h0, hs⟩
    refine ⟨fun i => ?_, fun i hi => ?_, fun i j hij => ?_⟩
    · cases i using Fin.cases with
      | zero => simpa using ha1
      | succ i => simpa using h1 i
    · have : i = 0 := Fin.ext hi
      subst this
      simpa using har
    · cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          have : (j : ℕ) = 0 := by simpa using hij
          simpa using h0 j this
        | succ i =>
          have : (j : ℕ) = i + 1 := by simpa using hij
          simpa using hs i j this

private theorem mem_hsr {n : ℕ} (r : ℕ) (y : Fin n → ℕ) : y ∈ hsr n r ↔ HsrCond r y := by
  induction n generalizing r with
  | zero =>
    simp only [hsr, mem_singleton]
    exact ⟨fun _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun _ => funext fun i => i.elim0⟩
  | succ n ih =>
    rw [← Fin.cons_self_tail y, hsrCond_cons]
    simp only [hsr, mem_biUnion, mem_range, mem_image]
    constructor
    · rintro ⟨j, hj, z, hz, hzy⟩
      have h0 := congrFun hzy 0
      have ht : z = Fin.tail y := funext fun i => by simpa using congrFun hzy i.succ
      simp only [Fin.cons_zero] at h0
      rw [ih] at hz
      refine ⟨by omega, by omega, ?_⟩
      rw [← h0, ← ht]
      exact hz
    · rintro ⟨h1, hr, ht⟩
      refine ⟨y 0 - 1, by omega, Fin.tail y, ?_, ?_⟩
      · rw [ih, show y 0 - 1 + 1 = y 0 by omega]
        exact ht
      · rw [show y 0 - 1 + 1 = y 0 by omega]

private theorem upStepHeightSeqs_eq_hsr (n : ℕ) : DyckWord.upStepHeightSeqs n = hsr n 0 := by
  ext y
  rw [mem_hsr, DyckWord.upStepHeightSeqs, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hbox, h0, hs⟩
    exact ⟨fun i => (mem_Icc.1 (hbox i)).1, fun i hi => (h0 i hi).le, hs⟩
  · rintro ⟨h1, h0, hs⟩
    have hbound : ∀ k (i : Fin n), (i : ℕ) = k → y i ≤ k + 1 := by
      intro k
      induction k with
      | zero => intro i hi; exact h0 i hi
      | succ k ihk =>
        intro i hi
        have := hs ⟨k, by omega⟩ i (by simp [hi])
        have := ihk ⟨k, by omega⟩ rfl
        omega
    refine ⟨fun i => mem_Icc.2 ⟨h1 i, hbound i i rfl⟩, fun i hi => ?_, hs⟩
    have := h0 i hi
    have := h1 i
    omega

end HistoireDHermite

/-- Membership in `DyckWord.upStepHeightSeqs n`: positive entries, `y₀ = 1`, and increments at
most one. -/
theorem DyckWord.mem_upStepHeightSeqs {n : ℕ} (y : Fin n → ℕ) :
    y ∈ DyckWord.upStepHeightSeqs n ↔ (∀ i, 1 ≤ y i) ∧ (∀ i : Fin n, (i : ℕ) = 0 → y i = 1) ∧
      ∀ i j : Fin n, (j : ℕ) = i + 1 → y j ≤ y i + 1 := by
  rw [HistoireDHermite.upStepHeightSeqs_eq_hsr, HistoireDHermite.mem_hsr]
  constructor
  · rintro ⟨h1, h0, hs⟩
    exact ⟨h1, fun i hi => le_antisymm (h0 i hi) (h1 i), hs⟩
  · rintro ⟨h1, h0, hs⟩
    exact ⟨h1, fun i hi => (h0 i hi).le, hs⟩

/-- **Sums over the up-step heights of Dyck paths**: for every weight `g`, the sum over the Dyck
paths of semilength `n` of the product of `g` over their up-step heights equals the same sum over
the sequences `y₀ = 1`, `1 ≤ yᵢ₊₁ ≤ yᵢ + 1`. This is the counting form of Disanto and Rosenberg's
encoding of a Dyck path by its up-step heights (eq. 3), not the encoding path by path. -/
theorem DyckWord.sum_prod_upStepHeight (g : ℕ → ℕ) (n : ℕ) :
    ∑ p : {p : DyckWord // p.semilength = n}, ∏ i : Fin n, g (p.1.upStepHeight i) =
      ∑ y ∈ DyckWord.upStepHeightSeqs n, ∏ i, g (y i) := by
  rw [HistoireDHermite.sum_prod_upStepHeight_eq_pw, HistoireDHermite.upStepHeightSeqs_eq_hsr,
    HistoireDHermite.sum_prod_hsr]

namespace HistoireDHermite

private theorem card_eq_sum (n : ℕ) :
    Fintype.card (HistoireDHermite n) =
      ∑ p : {p : DyckWord // p.semilength = n}, ∏ i : Fin n, p.1.upStepHeight i := by
  simp [Fintype.card_sigma, Fintype.card_pi]

/-- **The number of histoires d'Hermite** of size `n` is `(2 n - 1)‼` (Roblet and Viennot,
Section 1.2). -/
theorem card_histoireDHermite (n : ℕ) : Fintype.card (HistoireDHermite n) = (2 * n - 1)‼ := by
  rw [card_eq_sum, show (fun p : {p : DyckWord // p.semilength = n} =>
    ∏ i : Fin n, p.1.upStepHeight i) = fun p => ∏ i : Fin n, id (p.1.upStepHeight i) from rfl,
    sum_prod_upStepHeight_eq_pw, pw_id]
  simp

/-- Nesting a Dyck path of semilength `n` in one pair of brackets gives the indecomposable Dyck
paths of semilength `n + 1`. -/
private def nestEquiv (n : ℕ) : {q : DyckWord // q.semilength = n} ≃
    {p : {p : DyckWord // p.semilength = n + 1} // p.1.IsNested} where
  toFun q := ⟨⟨q.1.nest, by simp [q.2]⟩, DyckWord.IsNested.nest⟩
  invFun p := ⟨p.1.1.denest p.2, by
    have h := congrArg DyckWord.semilength (DyckWord.nest_denest p.1.1 p.2)
    rw [DyckWord.semilength_nest, p.1.2] at h
    omega⟩
  left_inv q := by ext; simp [DyckWord.denest_nest]
  right_inv p := by ext; simp [DyckWord.nest_denest]

/-- The indecomposable histoires of size `n + 1` are counted by the weighted path number with
up-step weights `y + 1`. -/
private theorem card_indecomposable_eq_pw (n : ℕ) :
    Nat.card {x : HistoireDHermite (n + 1) // x.IsIndecomposable} = pw (· + 1) n 0 := by
  classical
  change Nat.card {x : HistoireDHermite (n + 1) // x.1.1.IsNested} = _
  rw [Nat.card_congr (Equiv.subtypeSigmaEquiv _ fun p : {p : DyckWord // p.semilength = n + 1} =>
    p.1.IsNested), Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_coe, Nat.card_Icc,
    Nat.add_sub_cancel]
  rw [← (nestEquiv n).sum_comp]
  refine (Fintype.sum_congr _ _ fun q => ?_).trans
    (by simpa only [dw, Int.toNat_natCast_add_one] using dw_eq_pw n fun y => (y + 1).toNat)
  refine (prod_upStepHeight_eq id (p := q.1.nest) (by simp [q.2])).trans ?_
  simp [upHeightsFrom_zero_nest, Function.comp_def]

/-- **Indecomposable histoires d'Hermite.** Those of size `n + 1` number
`∑_{y ∈ DyckWord.upStepHeightSeqs n} ∏ᵢ (yᵢ + 1)` (the count of Disanto and Rosenberg,
eqs. 9–10). -/
theorem card_indecomposable_histoireDHermite (n : ℕ) :
    Nat.card {x : HistoireDHermite (n + 1) // x.IsIndecomposable} =
      ∑ y ∈ DyckWord.upStepHeightSeqs n, ∏ i, (y i + 1) := by
  rw [card_indecomposable_eq_pw, upStepHeightSeqs_eq_hsr]
  exact (sum_prod_hsr (· + 1) n 0).symm

/-- **First-return identity for histoires d'Hermite.** Writing `h'_j` for the number of
indecomposable histoires of size `j`, `(2 n + 1)‼ = ∑_{k = 0}^{n} h'_{k+1} (2 (n - k) - 1)‼`
(Disanto and Rosenberg, Section 3.3, where it counts the decomposition of a histoire at the first
return of its path; that decomposition is not stated here). -/
theorem doubleFactorial_eq_sum_card_indecomposable (n : ℕ) :
    (2 * n + 1)‼ = ∑ k ∈ range (n + 1),
      Nat.card {x : HistoireDHermite (k + 1) // x.IsIndecomposable} * (2 * (n - k) - 1)‼ := by
  have h := pw_succ_zero_eq_sum id n
  rw [pw_id, show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at h
  simp only [Nat.choose_zero_right, one_mul, id] at h
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  rw [card_indecomposable_eq_pw, pw_id]
  simp

end HistoireDHermite

end
