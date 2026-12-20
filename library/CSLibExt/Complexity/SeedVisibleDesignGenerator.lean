/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Seed-visible reconstruction for a design generator

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(2), p. 271; §7.4, Theorem 7.24, pp. 234–235. The theorem in the text concerns
ordinary output-only pseudorandomness. The exercise asks for the strong version. The finite
seed-splice construction, exact per-tree storage and predictor-class closure condition are given
here; no machine-time implementation bound is asserted.
-/

@[expose] public section
open Finset
open scoped BigOperators

namespace SeedVisibleDesignGenerator

variable {d l : ℕ}
local notation "W" n => Fin n → Bool

/-- **An ordered seed block.** The selected coordinates form a subset of `d` positions. Its
bijection from `Fin l` lists each position exactly once in the input order of a hard function.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Construction 7.23, p. 234, evaluates on ordered block restrictions. The order is explicit
here. -/
structure Block (d l : ℕ) where
  coords : Finset (Fin d)
  order : Fin l ≃ coords

/-- **Seed splice.** For an ordered block `S`, place the input word `y` in its positions and
use the fixed exterior `z` everywhere else. No bit of `z` depends on `y`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Theorem 7.24, p. 235, fixes the exterior. Here this same splice also becomes the seed input
to the distinguishing test in Problem 7.5(2), p. 271. -/
def splice (S : Block d l) (z : {j // j ∉ S.coords} → Bool) (y : W l) (j : Fin d) : Bool :=
  if h : j ∈ S.coords then y (S.order.symm ⟨j, h⟩) else z ⟨j, h⟩

/-- **Design generator output.** The `j`th bit evaluates `f` on the seed coordinates listed
by the `j`th block; repeated coordinates across different blocks use the same seed bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Construction 7.23, p. 234, defines this generator. The full seed will be supplied to the
test separately, not treated as a fresh independent word. -/
def output (f : (W l) → Bool) (B : List (Block d l)) (x : W d) : List Bool :=
  B.map fun A => f (fun j => x (A.order j))

/-- **Stored binary lookup.** A leaf holds an offline Boolean constant; a fork selects a child
by one named seed bit. Children are not shared, so leaf slots and branch reads can be counted
separately. Such a tree has no access to the hard function during evaluation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Theorem 7.24, p. 235, uses overlap lookup tables. The binary tree syntax and accounting are
specified here. -/
inductive Table (d : ℕ)
  | leaf (v : Bool)
  | fork (j : Fin d) (left right : Table d)

/-- **Addressed read and its path length.** Given one stored tree and a seed word, follow only
the selected branches and return the leaf bit and number of seed positions read along the path.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Theorem 7.24, p. 235, uses lookups; this finite read cost is local. -/
def Table.read (x : W d) : Table d → Bool × ℕ
  | .leaf b => (b, 0)
  | .fork i a b => let ans := if x i then b.read x else a.read x; (ans.1, ans.2 + 1)

/-- **Number of stored bits.** Count every leaf slot in a binary table, even if its value
matches another leaf. This is storage, not the number of queries for one input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Theorem 7.24, p. 235. This metric specifies our table model. -/
def Table.slots : Table d → ℕ
  | .leaf _ => 1
  | .fork _ a b => a.slots + b.slots

/-- **Compile a truth table.** Branch successively on the listed seed coordinates. At a leaf,
evaluate `g` on the accumulated assignment, using `base` for unlisted coordinates. Only the
computed Boolean is stored in the leaf.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Theorem 7.24, p. 235, argues for hardwired lookups. This compiler makes the stored bits
explicit; compilation time is not charged to prediction. -/
def compile (g : (W d) → Bool) : List (Fin d) → (W d) → Table d
  | [], base => .leaf (g base)
  | j :: js, base => .fork j (compile g js (Function.update base j false))
      (compile g js (Function.update base j true))

private theorem compiled (g : (W d) → Bool) (js : List (Fin d)) (base x : W d) :
    (compile g js base).slots = 2 ^ js.length ∧ (compile g js base).read x =
      (g (fun j => if j ∈ js then x j else base j), js.length) := by
  induction js generalizing base with
  | nil => simp [compile, Table.slots, Table.read]
  | cons j js ih =>
    constructor
    · simp [compile, Table.slots, (ih _).1, pow_succ, Nat.mul_two]
    · have e (k : Fin d) : (if k ∈ js then x k else Function.update base j (x j) k) =
          (if k ∈ j :: js then x k else base k) := by
        by_cases h : k = j <;> simp [h, Function.update]
      cases h : x j <;> simp only [compile, Table.read, h, Bool.false_eq_true, ite_false,
        ite_true, (ih _).2, List.length_cons] <;> simpa only [h] using congrArg (fun v =>
          (g v, js.length + 1)) (funext e)

/-- **Predecessor table for a fixed exterior.** For pivot `S` and previous block `A`, compile
its restricted `f`-evaluation over the sorted positions of `A∩S`. All other seed bits are
fixed offline; the zeros initially placed inside `S` outside the overlap cannot affect `A`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Theorem 7.24, p. 235, supplies the overlap argument. Here the compiled table will be read
using the very same splice passed to the seed-visible test. -/
def predecessor (f : (W l) → Bool) (S : Block d l) (z : {j // j ∉ S.coords} → Bool)
    (A : Block d l) : Table d := compile (fun x => f (fun j => x (A.order j)))
      ((A.coords ∩ S.coords).sort (· ≤ ·)) (splice S z (fun _ => false))

/-- **Contents, storage and reads of each table.** At the seed reconstructed from `y,z`, the
predecessor table returns the true evaluation on `A`. Writing `c=|A∩S|`, it stores exactly
`2^c` bits and reads exactly `c` branch coordinates. The uniform design bound `c≤a` is not
needed for this equality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Theorem 7.24, p. 235, bounds simulation for small intersections. These equalities count
tree slots and selected branches, not Boolean circuit gates. -/
theorem predecessor_spec (f : (W l) → Bool) (S A : Block d l) (z : {j // j ∉ S.coords} → Bool)
    (y : W l) : let c := (A.coords ∩ S.coords).card
    (predecessor f S z A).slots = 2 ^ c ∧ (predecessor f S z A).read (splice S z y) =
      (f (fun j => splice S z y (A.order j)), c) := by
  unfold predecessor
  obtain ⟨h₁, h₂⟩ := compiled (fun x => f (fun j => x (A.order j)))
    ((A.coords ∩ S.coords).sort (· ≤ ·)) (splice S z (fun _ => false))
    (splice S z y)
  refine ⟨by simpa using h₁, ?_⟩
  rw [h₂]; simp only [length_sort, mem_sort, mem_inter]
  congr 2
  funext j
  by_cases h : (A.order j).val ∈ S.coords <;> simp [h, splice]

/-- **Seed-visible one-test predictor.** On `y`, place `y` on `S` and the hardwired `z`
elsewhere. Use that exact word as the test's first argument. Its second argument concatenates
the predecessor table reads, the fixed trial bit and fixed suffix. Return the trial bit on an
accepting test in positive orientation, and on a rejecting test in negative orientation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(2), p. 271, asks for *strong* security. The explicit one-call predictor
forwards its reconstructed seed; it does not receive an independent seed. -/
def predict (T : (W d) → List Bool → Bool) (S : Block d l) (z : {j // j ∉ S.coords} → Bool)
    (tables : List (Table d)) (t : Bool) (pad : List Bool) (s : Bool) (y : W l) : Bool :=
  let x := splice S z y
  if T x (tables.map (fun A => (A.read x).1) ++ t :: pad) = s then t else !t

private def bit (b : Bool) : ℝ := if b then 1 else 0
private noncomputable def H (f : (W l) → Bool) (T : (W d) → List Bool → Bool)
    (P : List (Block d l)) (k : ℕ) :=
  𝔼 x, 𝔼 u : Fin k → Bool, bit (T x (output f P x ++ List.ofFn u))

private theorem trial (D : Bool → Bool) (target s : Bool) :
    (𝔼 t, bit (decide ((if D t = s then t else !t) = target))) =
      1 / 2 + (if s then (1 : ℝ) else -1) * (bit (D target) - 𝔼 t, bit (D t)) := by
  simp only [expect, card_univ, Fintype.card_bool, Fintype.sum_bool]
  cases target <;> cases s <;> cases ht : D true <;> cases hf : D false <;>
    norm_num [bit, ht, hf, NNRat.smul_def]

private theorem seedAvg (S : Block d l) (F : (W d) → ℝ) :
    (𝔼 x, F x) = 𝔼 z, 𝔼 y, F (splice S z y) := by
  let E : ({j // j ∉ S.coords} → Bool) × (W l) ≃ (W d) :=
    { toFun p := splice S p.1 p.2
      invFun x := (fun j => x j, fun i => x (S.order i))
      left_inv := by rintro ⟨z, y⟩; apply Prod.ext
                     · funext j; simp [splice, j.prop]
                     · funext i; simp [splice]
      right_inv := by intro x; funext j; by_cases h : j ∈ S.coords <;> simp [splice, h] }
  rw [← Fintype.expect_equiv E (fun p => F (E p)) F (fun _ => rfl), ← univ_product_univ,
    expect_product]; rfl

private theorem edge (f : (W l) → Bool) (T : (W d) → List Bool → Bool) (P : List (Block d l))
    (S : Block d l) (k : ℕ) : ∃ (z : {j // j ∉ S.coords} → Bool) (t s : Bool) (u : Fin k → Bool),
    1 / 2 + |H f T (P ++ [S]) k - H f T P (k + 1)| ≤ 𝔼 y,
      bit (decide (predict T S z (P.map (predecessor f S z)) t (List.ofFn u) s y = f y)) := by
  let D (x : W d) (u : Fin k → Bool) (t : Bool) := T x (output f P x ++ t :: List.ofFn u)
  let a (x : W d) := f (fun i => x (S.order i))
  let Δ := H f T (P ++ [S]) k - H f T P (k + 1)
  let s := decide (0 ≤ Δ)
  have realSide : H f T (P ++ [S]) k = 𝔼 x, 𝔼 u, bit (D x u (a x)) := by simp [H, output, D, a]
  have randomSide : H f T P (k + 1) = 𝔼 x, 𝔼 u, 𝔼 t, bit (D x u t) := by
    unfold H
    apply expect_congr rfl; intro x _
    let E := Fin.consEquiv fun _ : Fin (k + 1) => Bool
    rw [← Fintype.expect_equiv E (fun p => bit (T x (output f P x ++ List.ofFn (E p))))
      (fun v => bit (T x (output f P x ++ List.ofFn v))) (fun _ => rfl), ← univ_product_univ,
      expect_product, expect_comm univ univ (fun u t => bit (D x u t))]
    simp only [D, E, Fin.consEquiv_apply, List.ofFn_cons]
  let win (x : W d) (u : Fin k → Bool) (t : Bool) :=
    bit (decide ((if D x u t = s then t else !t) = a x))
  have hw : (𝔼 x, 𝔼 u, 𝔼 t, win x u t) = 1 / 2 + |Δ| := by
    have hs : (if s then (1 : ℝ) else -1) * Δ = |Δ| := by
      by_cases h : 0 ≤ Δ
      · simp [s, h, abs_of_nonneg h]
      · simp [s, h, abs_of_neg (lt_of_not_ge h)]
    rw [← hs]; dsimp only [Δ]; rw [realSide, randomSide]
    simp only [win, trial, expect_add_distrib, Fintype.expect_const, ← mul_expect,
      expect_sub_distrib]
  rw [expect_comm univ univ (fun x u => 𝔼 t, win x u t)] at hw
  obtain ⟨u, _, hu⟩ := exists_le_of_le_expect univ_nonempty hw.ge
  rw [expect_comm] at hu
  obtain ⟨t, _, ht⟩ := exists_le_of_le_expect univ_nonempty hu
  rw [seedAvg S] at ht
  obtain ⟨z, _, hz⟩ := exists_le_of_le_expect univ_nonempty ht
  refine ⟨z, t, s, u, ?_⟩
  have ha (y : W l) : a (splice S z y) = f y := by simp [a, splice]
  have pred (y : W l) : predict T S z (P.map (predecessor f S z)) t (List.ofFn u) s y =
      (if D (splice S z y) u t = s then t else !t) := by
    unfold predict D
    have hp : (P.map (predecessor f S z)).map (fun A => (A.read (splice S z y)).1) =
        output f P (splice S z y) := by
      simp only [List.map_map, Function.comp_def, (predecessor_spec f S _ z _).2, output]
    dsimp only
    rw [hp]
  change 1 / 2 + |Δ| ≤ _
  refine hz.trans_eq (expect_congr rfl fun y _ => ?_)
  rw [pred, ← ha y]

/-- **Strong testing gap.** On the left the test sees the actual uniform seed and its generated
output; on the right the seed is still uniform and the output is an independent uniform word
of matching length. Subtract the latter acceptance probability from the former.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5, p. 271, defines strong security by including the seed in the output. This is
the signed, finite version used here. -/
noncomputable def gap (f : (W l) → Bool) (B : List (Block d l))
    (T : (W d) → List Bool → Bool) : ℝ :=
  (𝔼 x, if T x (output f B x) then (1 : ℝ) else 0) -
    𝔼 x, 𝔼 r : Fin B.length → Bool, if T x (List.ofFn r) then (1 : ℝ) else 0

/-- **Seed-visible reconstruction from a design.** For a list `B` of ordered blocks and a
seed-visible test, if the absolute gap exceeds `B.length*δ` then one pivot `S` in a decomposition
`B=P++S::Q` gives a predictor with uniform agreement strictly above `1/2+δ`. The exterior,
trial, orientation, random suffix of length `Q.length`, and *all* predecessor trees are fixed
before `y`. The strong test is called once, on the actual reconstructed seed and its padded
output. This implication does not require small intersections; those control storage separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(2), p. 271, asks for strong NW security. Theorem 7.24, pp. 234–235, treats
ordinary security. This hybrid and fixed-seed wiring prove the finite strong reduction here, not
the theorem's machine-time bound. -/
theorem reconstruct (f : (W l) → Bool) (B : List (Block d l)) (T : (W d) → List Bool → Bool)
    (δ : ℝ) (h : B.length * δ < |gap f B T|) :
    ∃ (P : List (Block d l)) (S : Block d l) (Q : List (Block d l)), B = P ++ S :: Q ∧
      ∃ (z : {j // j ∉ S.coords} → Bool) (t s : Bool) (u : Fin Q.length → Bool),
        1 / 2 + δ < 𝔼 y, if predict T S z (P.map (predecessor f S z)) t (List.ofFn u) s y = f y
          then (1 : ℝ) else 0 := by
  by_contra! hn
  have bound (P Q : List (Block d l)) (he : B = P ++ Q) :
      |H f T B 0 - H f T P Q.length| ≤ Q.length * δ := by
    induction Q generalizing P with
    | nil => simp_all
    | cons S Q ih =>
      have hp : B = (P ++ [S]) ++ Q := by simpa using he
      have hprev := ih (P ++ [S]) hp
      obtain ⟨z, t, s, u, hh⟩ := edge f T P S Q.length
      have hb := hn P S Q he z t s u
      have hev : |H f T (P ++ [S]) Q.length - H f T P (Q.length + 1)| ≤ δ := by
        simp only [bit, decide_eq_true_eq] at hh
        linarith
      calc
        _ ≤ |H f T B 0 - H f T (P ++ [S]) Q.length| +
            |H f T (P ++ [S]) Q.length - H f T P (S :: Q).length| := abs_sub_le ..
        _ ≤ _ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
  have total := bound [] B (by simp)
  have hend : H f T B 0 - H f T [] B.length = gap f B T := by
    simp [H, output, bit, gap]
    rfl
  rw [hend] at total
  exact h.not_ge total

/-- **Finite table budget.** For a fixed pivot and exterior, summing the compiled leaf counts
over all predecessor blocks gives exactly the sum of the individual powers of two. If each
overlap has size at most `a`, storage is at most `P.length*2^a` Boolean entries. This excludes
the test, fixed exterior/suffix and selector wiring.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Theorem 7.24, p. 235, simulates earlier bits with lookup tables. The exact stored-entry
count here is not a Boolean circuit runtime estimate. -/
theorem storage (f : (W l) → Bool) (S : Block d l) (z : {j // j ∉ S.coords} → Bool)
    (P : List (Block d l)) (a : ℕ) (h : ∀ A ∈ P, (A.coords ∩ S.coords).card ≤ a) :
    let count := ((P.map (predecessor f S z)).map Table.slots).sum
    count = (P.map fun A => 2 ^ (A.coords ∩ S.coords).card).sum ∧ count ≤ P.length * 2 ^ a := by
  induction P with
  | nil => simp
  | cons A P ih =>
    obtain ⟨he, hl⟩ := ih (fun B hB => h B (List.mem_cons_of_mem _ hB))
    have ha := (predecessor_spec f S A z (fun _ => false)).1
    have hd := Nat.pow_le_pow_right (by decide : 0 < 2) (h A (by simp))
    simp only [List.map_cons, List.sum_cons, List.length_cons, ha, Nat.add_mul, one_mul]
    exact ⟨congrArg (_ + ·) he, by omega⟩

/-- **Strong security in a finite predictor model.** Fix a design, `f`, and a seed-visible test
`T`. Suppose `f` is hard on average against a class `C` at agreement `1/2+δ`. If `C` contains
every one-test predictor assembled at a pivot from fixed exterior bits, predecessor lookups,
trial, orientation, and a suffix of the correct length, the absolute *joint* gap of `T` is at
most `B.length*δ`. The seed forwarded by each predictor consists of input wires and constants.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(2), p. 271, asks for strong security of the NW generator. Here the finite
closure assumption is explicit; the table budget is given separately. -/
theorem strong (f : (W l) → Bool) (B : List (Block d l)) (T : (W d) → List Bool → Bool)
    (C : Set ((W l) → Bool)) (δ : ℝ)
    (hard : ∀ p ∈ C, (𝔼 y, if p y = f y then (1 : ℝ) else 0) ≤ 1 / 2 + δ)
    (closed : ∀ P S Q, B = P ++ S :: Q → ∀ z t s (u : Fin Q.length → Bool),
      predict T S z (P.map (predecessor f S z)) t (List.ofFn u) s ∈ C) :
    |gap f B T| ≤ B.length * δ := by
  by_contra! h
  obtain ⟨P, S, Q, he, z, t, s, u, hwin⟩ := reconstruct f B T δ h
  exact hwin.not_ge (hard _ (closed P S Q he z t s u))

end SeedVisibleDesignGenerator
