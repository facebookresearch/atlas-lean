/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Reconstruction by lookups on intersections of seed blocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Construction 7.23 and Theorem 7.24, pp. 234–235. Vadhan gives a circuit-size reconstruction
theorem for uniformly bounded intersections. The signed hybrid step and the fixed-coin one-test
predictor follow §7.3, Proposition 7.16 and its proof, pp. 227–229 (not read; unverified). The
address enumeration and table layout are chosen here. This does not equate table bits with
circuit gates or derive the source’s runtime bound.
-/

@[expose] public section
open Finset
open scoped BigOperators

namespace DesignLookupReconstruction

variable {d l m : ℕ}

/-- **Generator from ordered seed blocks.** With `m` blocks `S i` in a `d`-bit seed, let `e i`
biject the `l` input indices with the positions of block `i`. Apply the same Boolean function
`f` to the seed bits in each indicated order. No design-construction algorithm is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Construction 7.23, p. 234, gives these restricted evaluations; the coordinate order here is
supplied explicitly. -/
def generate (S : Fin m → Finset (Fin d)) (e : ∀ i, Fin l ≃ S i) (f : (Fin l → Bool) → Bool)
    (x : Fin d → Bool) (i : Fin m) : Bool := f (fun k => x (e i k))

private def splice (s : Finset (Fin d)) (e : Fin l ≃ s) (z : {t // t ∉ s} → Bool)
    (y : Fin l → Bool) (t : Fin d) := if h : t ∈ s then y (e.symm ⟨t, h⟩) else z ⟨t, h⟩

private theorem own (S : Fin m → Finset (Fin d)) (e : ∀ i, Fin l ≃ S i) (f : (Fin l → Bool) → Bool)
    (i : Fin m) (z y) : generate S e f (splice (S i) (e i) z y) i = f y := by
  unfold generate
  congr 1
  funext k
  simp [splice]

private theorem split_seed (s : Finset (Fin d)) (e : Fin l ≃ s) (h : (Fin d → Bool) → ℝ) :
    (𝔼 x, h x) = 𝔼 z, 𝔼 y, h (splice s e z y) := by
  let E : ({t // t ∉ s} → Bool) × (Fin l → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun p => splice s e p.1 p.2
      invFun := fun x => (fun t => x t, fun k => x (e k))
      left_inv := by
        rintro ⟨z, y⟩
        apply Prod.ext
        · funext j; simp [splice, j.prop]
        · funext k; simp [splice]
      right_inv := by intro x; funext t; by_cases ht : t ∈ s <;> simp [splice, ht] }
  rw [← Fintype.expect_equiv E (fun p => h (E p)) h (fun _ => rfl), ← expect_product']
  rw [univ_product_univ]
  rfl

/-- **Address enumeration.** Given a set of seed positions, index its Boolean assignments
by binary integers, using ascending coordinates from low bit to high bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, p. 235, uses overlap truth tables. This indexing is chosen here. -/
def address (s : Finset (Fin d)) : (s → Bool) ≃ Fin (2 ^ s.card) :=
  ((s.orderIsoOfFin rfl).toEquiv.symm.arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

/-- **Offline predecessor truth table.** For a target block `i`, a predecessor block `j`, a
Boolean function `f` and bits `z` fixed outside `S i`, store one output in a Boolean vector for
each assignment on `S j ∩ S i`. Each stored bit evaluates `f` in the supplied order of `S j`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, proof of Theorem 7.24, p. 235, uses hardwired overlap lookups. Here the tables are Boolean
vectors with a common finite address enumeration. -/
def table (S : Fin m → Finset (Fin d)) (e : ∀ i, Fin l ≃ S i)
    (f : (Fin l → Bool) → Bool) (i j : Fin m) (z : {t // t ∉ S i} → Bool) :
    Vector Bool (2 ^ (S j ∩ S i).card) := .ofFn fun a => f fun k =>
      let t := e j k
      if ht : t.val ∈ S i then (address (S j ∩ S i)).symm a ⟨t, mem_inter.mpr ⟨t.prop, ht⟩⟩
      else z ⟨t, ht⟩

/-- **Read one predecessor bit.** Given a Boolean vector for `S j ∩ S i`, restrict the input
`y` on target block `i` to the intersection and return the addressed bit. Reading needs neither
`f` nor the bits outside the target block.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Theorem 7.24, p. 235, observes the overlap dependence. The addressed read here uses the
same enumeration as the offline table. -/
def lookup (S : Fin m → Finset (Fin d)) (e : ∀ i, Fin l ≃ S i) (i j : Fin m)
    (v : Vector Bool (2 ^ (S j ∩ S i).card)) (y : Fin l → Bool) : Bool :=
  v[(address (S j ∩ S i) fun t => y ((e i).symm ⟨t, (mem_inter.mp t.prop).2⟩)).val]'(by omega)

/-- **Exact simulation on a restricted seed.** Fix any two ordered blocks `i,j` of a seed,
Boolean function `f` and off-block assignment `z`. At every input `y` for block `i`, reading
the stored intersection table for `j` returns precisely the `j`th generator bit of the seed
with `y` in `S i` and `z` elsewhere.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, proof of Theorem 7.24, p. 235. This identity verifies the particular tables used here for
the book's restricted predecessor functions. -/
theorem lookup_spec (S : Fin m → Finset (Fin d)) (e : ∀ i, Fin l ≃ S i)
    (f : (Fin l → Bool) → Bool) (i j : Fin m) (z : {t // t ∉ S i} → Bool) (y : Fin l → Bool) :
    lookup S e i j (table S e f i j z) y = generate S e f (fun t =>
      if h : t ∈ S i then y ((e i).symm ⟨t, h⟩) else z ⟨t, h⟩) j := by
  simp only [lookup, table, Vector.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, generate]

/-- **Test input at a pivot.** For an index `i` in an `m`-bit word, use supplied predecessor bits,
a candidate bit at `i` and fixed padding strictly after `i`. Padding entries before `i` are ignored.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, p. 234, uses next-bit prediction; the fixed bits after the pivot are as in the proof of
Proposition 7.16, §7.3, p. 229 (not read; unverified). -/
def pad (i : Fin m) (u : (j : Fin m) → j < i → Bool) (r : {j // j ≠ i} → Bool)
    (b : Bool) (j : Fin m) := if h : j < i then u j h else if h' : j = i then b else r ⟨j, h'⟩

/-- **One-test predictor using only stored predecessor values.** Given a pivot `i` of an
ordered block family, a vector for each earlier block, fixed padding `r` and trial bit `b`,
form a test input from the table reads, pivot bit `b` and suffix bits of `r`. Return `b` if the
Boolean test `T` accepts and its complement otherwise. `f` is not an input to this predictor.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Theorem 7.24 and (7.2), pp. 234–235, use a next-bit predictor; the predictor that runs the
test once on a fixed padded word is the one in the proof of Proposition 7.16, §7.3, pp. 228–229
(not read; unverified). -/
def predict (S : Fin m → Finset (Fin d)) (e : ∀ i, Fin l ≃ S i) (i : Fin m)
    (v : (j : Fin m) → j < i → Vector Bool (2 ^ (S j ∩ S i).card))
    (T : (Fin m → Bool) → Bool) (r : {j // j ≠ i} → Bool) (b : Bool) (y : Fin l → Bool) : Bool :=
  if T (pad i (fun j h => lookup S e i j (v j h) y) r b) then b else !b

private def val (b : Bool) : ℝ := if b then 1 else 0

private def mix (k : ℕ) (u r : Fin m → Bool) (j : Fin m) := if j.val < k then u j else r j

private noncomputable def score {X : Type} [Fintype X] (G : X → Fin m → Bool)
    (T : (Fin m → Bool) → Bool)
    (k : ℕ) : ℝ := 𝔼 x, 𝔼 r, val (T (mix k (G x) r))

private theorem endpoints {X : Type} [Fintype X] [Nonempty X] (G : X → Fin m → Bool)
    (T : (Fin m → Bool) → Bool) :
    score G T m - score G T 0 = (𝔼 x, val (T (G x))) - 𝔼 r, val (T r) := by
  have h₀ (u r : Fin m → Bool) : mix 0 u r = r := by funext j; simp [mix]
  have hm (u r : Fin m → Bool) : mix m u r = u := by funext j; simp [mix]
  simp only [score, hm, h₀, Fintype.expect_const]

private theorem step {m : ℕ} (hm : 0 < m) (p : ℕ → ℝ) (ε : ℝ) (h : ε < p m - p 0) :
    ∃ i : Fin m, ε / m < p (i.val + 1) - p i.val := by
  by_contra! hn
  have hu (t : ℕ) (ht : t ≤ m) : p t ≤ p 0 + t * (ε / m) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have := hn ⟨t, by omega⟩
      have := ih (by omega)
      push_cast
      linarith
  have he := hu m le_rfl
  have e := div_mul_cancel₀ ε (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0)
  linarith [mul_comm (m : ℝ) (ε / m)]

private def put (i : Fin m) (r : {j // j ≠ i} → Bool) (b : Bool) (j : Fin m) :=
  if h : j = i then b else r ⟨j, h⟩

private theorem split_pad (i : Fin m) (h : (Fin m → Bool) → ℝ) :
    (𝔼 r, h r) = 𝔼 r, 𝔼 b, h (put i r b) := by
  let E : ({j // j ≠ i} → Bool) × Bool ≃ (Fin m → Bool) :=
    { toFun := fun p => put i p.1 p.2
      invFun := fun x => (fun j => x j, x i)
      left_inv := by
        rintro ⟨a, b⟩
        apply Prod.ext
        · funext j; simp [put, j.prop]
        · simp [put]
      right_inv := by intro x; funext j; by_cases hj : j = i <;> simp [put, hj] }
  rw [← Fintype.expect_equiv E (fun p => h (E p)) h (fun _ => rfl), ← expect_product']
  rw [univ_product_univ]
  rfl

private theorem trial (F : Bool → Bool) (t : Bool) :
    (𝔼 b, val (decide ((if F b then b else !b) = t))) =
      1 / 2 + val (F t) - 𝔼 b, val (F b) := by
  simp only [expect, Fintype.sum_bool, card_univ, Fintype.card_bool]
  cases t <;> cases h₁ : F true <;> cases h₂ : F false <;>
    norm_num [val, h₁, h₂, NNRat.smul_def]

private theorem pivot {X : Type} [Fintype X] [Nonempty X] (G : X → Fin m → Bool)
    (T : (Fin m → Bool) → Bool) (i : Fin m) :
    ∃ r : {j // j ≠ i} → Bool, ∃ b : Bool,
      1 / 2 + score G T (i.val + 1) - score G T i.val ≤ 𝔼 x,
        val (decide ((if T (pad i (fun j _ => G x j) r b) then b else !b) = G x i)) := by
  let F x r b := T (pad i (fun j _ => G x j) r b)
  have base (x : X) (r b) : mix i.val (G x) (put i r b) = pad i (fun j _ => G x j) r b := rfl
  have next (x : X) (r b) : mix (i.val + 1) (G x) (put i r b) =
      pad i (fun j _ => G x j) r (G x i) := by
    funext j
    by_cases h : j < i
    · simp [mix, pad, h, show j.val < i.val + 1 by omega]
    · by_cases he : j = i
      · subst j; simp [mix, pad]
      · simp [mix, put, pad, h, he, show ¬j.val < i.val + 1 by omega]
  have lower : score G T i.val = 𝔼 x, 𝔼 r, 𝔼 b, val (F x r b) := by
    unfold score
    apply expect_congr rfl; intro x _
    rw [split_pad i]; simp only [base, F]
  have upper : score G T (i.val + 1) = 𝔼 x, 𝔼 r, val (F x r (G x i)) := by
    unfold score
    apply expect_congr rfl; intro x _
    rw [split_pad i]; simp only [next, F, Fintype.expect_const]
  let W x r b := val (decide ((if F x r b then b else !b) = G x i))
  have hw : (𝔼 x, 𝔼 r, 𝔼 b, W x r b) = 1 / 2 + score G T (i.val + 1) - score G T i.val := by
    simp only [W, trial, expect_sub_distrib, expect_add_distrib, Fintype.expect_const, upper, lower]
  rw [← hw, expect_comm univ univ (fun x r => 𝔼 b, W x r b)]
  obtain ⟨r, _, hr⟩ := exists_le_of_le_expect univ_nonempty (le_refl (𝔼 r, 𝔼 x, 𝔼 b, W x r b))
  rw [expect_comm univ univ (fun x b => W x r b)] at hr
  obtain ⟨b, _, hb⟩ := exists_le_of_le_expect univ_nonempty hr
  exact ⟨r, b, hb⟩

/-- **Exact storage for the predecessor tables.** For a pivot `i` in `m` seed blocks and one
Boolean vector per predecessor, the sum of their actual array lengths is the sum of
$2^{|S_j\cap S_i|}$ over $j<i$. If all these intersections have size at most `a`, at most
$i2^a$ stored bits suffice. This counts only the table contents, not the padding or address logic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Theorem 7.24, p. 235, bounds the cost of simulating a function of at most `a` bits by a
Boolean circuit. Here the quantity measured is the actual table lengths. -/
theorem table_storage (S : Fin m → Finset (Fin d)) (i : Fin m)
    (v : (j : Fin m) → j < i → Vector Bool (2 ^ (S j ∩ S i).card)) (a : ℕ)
    (h : ∀ j < i, (S j ∩ S i).card ≤ a) :
    let idx (j : Fin i.val) : Fin m := ⟨j, j.isLt.trans i.isLt⟩
    let bits := ∑ j : Fin i.val, (v (idx j) j.isLt).toArray.size
    bits = (∑ j : Fin i.val, 2 ^ (S (idx j) ∩ S i).card) ∧ bits ≤ i.val * 2 ^ a := by
  dsimp only
  simp only [Vector.size_toArray, true_and]
  calc
    _ ≤ ∑ _j : Fin i.val, 2 ^ a := sum_le_sum fun j _ =>
      Nat.pow_le_pow_right (by decide) (h _ j.isLt)
    _ = _ := by simp

/-- **Reconstructing a Boolean function from a distinguishing test.** Let `S` be `m>0` actual
blocks on `d` seed bits, each identified with `l` coordinates by `e`. Apply `f` to these
restrictions. If a Boolean test's acceptance probability on generated words exceeds its uniform
acceptance by more than `ε`, there are a pivot `i`, fixed bits off its block, a fixed trial bit
and fixed padding such that `predict` agrees with `f` on more than $1/2+\varepsilon/m$ of
uniform `l`-bit inputs. Its predecessor vectors are exactly the tables computed using those
same off-block bits. Neither small intersections nor efficient computability of `f` is required
for this implication; intersections determine the table storage.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Construction 7.23 and Theorem 7.24, pp. 234–235. The book concludes generator security
against nonuniform time $s-ma2^a$. The signed hybrid step and the fixed-coin predictor are as in
§7.3, Proposition 7.16 and its proof, pp. 227–229 (not read; unverified). The table layout is
chosen here, and no circuit-time bound is derived. -/
theorem reconstruct (hm : 0 < m) (S : Fin m → Finset (Fin d)) (e : ∀ i, Fin l ≃ S i)
    (f : (Fin l → Bool) → Bool) (T : (Fin m → Bool) → Bool) (ε : ℝ)
    (h : ε < (𝔼 x, if T (generate S e f x) then (1 : ℝ) else 0) -
      𝔼 r, if T r then (1 : ℝ) else 0) :
    ∃ (i : Fin m) (z : {t // t ∉ S i} → Bool) (r : {j // j ≠ i} → Bool) (b : Bool),
      1 / 2 + ε / m < 𝔼 y, if predict S e i (fun j _ => table S e f i j z) T r b y = f y
        then (1 : ℝ) else 0 := by
  let G := generate S e f
  obtain ⟨i, hi⟩ := step hm (score G T) ε (by rwa [endpoints])
  obtain ⟨r, b, hr⟩ := pivot G T i
  have hip : 1 / 2 + ε / m < 𝔼 x,
      val (decide ((if T (pad i (fun j _ => G x j) r b) then b else !b) = G x i)) := by linarith
  rw [split_seed (S i) (e i)] at hip
  obtain ⟨z, _, hz⟩ := exists_lt_of_lt_expect univ_nonempty hip
  refine ⟨i, z, r, b, ?_⟩
  have he (j y) : lookup S e i j (table S e f i j z) y = G (splice (S i) (e i) z y) j :=
    lookup_spec S e f i j z y
  simpa only [predict, he, G, own, val, decide_eq_true_eq] using hz

/-- **Hardness against one-test lookup predictors implies a gap bound.** Fix a Boolean test
`T`, a family of `m>0` ordered `l`-element seed blocks, and a budget `B` that covers the sum of
intersection-table sizes before each possible pivot. Suppose *every* predictor using `T`, any
pivot, any table contents within budget, and any fixed padding and trial bit agrees with `f` on
at most $1/2+\varepsilon/m$ of uniform inputs. Then the signed acceptance gap of `T` on the
generator is at most `ε`. The budget counts table bits, not the test or a circuit implementation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Theorem 7.24, pp. 234–235, derives pseudorandomness from nonuniform average-case hardness,
with the predictor of §7.3, Proposition 7.16 and its proof, pp. 227–229 (not read; unverified).
Here hardness is for the explicit table-predictor class, and under `hB` every such predictor is
within the budget. -/
theorem gap_le_of_lookup_hard (hm : 0 < m) (S : Fin m → Finset (Fin d))
    (e : ∀ i, Fin l ≃ S i) (f : (Fin l → Bool) → Bool) (T : (Fin m → Bool) → Bool) (ε : ℝ)
    (B : ℕ) (hB : ∀ i : Fin m, (∑ j : Fin i.val, 2 ^ (S ⟨j, j.isLt.trans i.isLt⟩ ∩ S i).card)
      ≤ B) (hard : ∀ (i : Fin m) (v : (j : Fin m) → j < i → Vector Bool (2 ^ (S j ∩ S i).card))
      (r : {j // j ≠ i} → Bool) (b : Bool),
      (∑ j : Fin i.val, (v ⟨j, j.isLt.trans i.isLt⟩ j.isLt).toArray.size) ≤ B →
      (𝔼 y, if predict S e i v T r b y = f y then (1 : ℝ) else 0) ≤ 1 / 2 + ε / m) :
    (𝔼 x, if T (generate S e f x) then (1 : ℝ) else 0) -
      (𝔼 r, if T r then (1 : ℝ) else 0) ≤ ε := by
  by_contra! h
  obtain ⟨i, z, r, b, hp⟩ := reconstruct hm S e f T ε h
  exact hp.not_ge (hard i _ r b (by simpa only [Vector.size_toArray] using hB i))

end DesignLookupReconstruction
