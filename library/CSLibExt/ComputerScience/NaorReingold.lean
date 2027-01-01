/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.NaorReingold
public import CSLibExt.Crypto.Hash.BoundedUniversalHashing

/-!
# Naor–Reingold evaluation cost and bit-valued hashing

`Cslib.Crypto.NaorReingold.evalWithCost` instruments the evaluation fold.
The private `Cslib.Crypto.NaorReingold.cost_fold` tracks its value and counter;
`Cslib.Crypto.NaorReingold.collisionEquiv` and
`Cslib.Crypto.NaorReingold.collision_count` count colliding functions, and
`Cslib.Crypto.NaorReingold.hash_bound` establishes the hashing bound.

## Main results

* `Cslib.Crypto.NaorReingold.evaluation` proves the evaluation and arithmetic
  operation counts for any finite group, base element, and modulus `q : ℕ`,
  together with universal hashing by all functions to Boolean strings.

## References

* M. Naor and O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*, Journal of the ACM 51(2):231–262 (2004), https://doi.org/10.1145/972639.972643;
  D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  Exercise 10.4 (evaluation formula) and Chapter 7 (universal hashing).
-/

@[expose] public section

namespace Cslib.Crypto.NaorReingold

/-- Evaluate the Naor–Reingold fold while counting modular multiplications and calls to
`PublicKey.gpow`. The result is `(output, multiplications, exponentiations)`. Each selected
key entry costs one multiplication; indexing, branching and counter updates are not charged.
The final group exponentiation is one operation in this arithmetic cost model. -/
def evalWithCost {G : Type*} [Group G] {q n : ℕ} (g : G)
    (a : Fin (n + 1) → ZMod q) (x : Fin n → Bool) : G × ℕ × ℕ :=
  let s := Fin.foldl n (fun (s : ZMod q × ℕ) i =>
    if x i then (s.1 * a i.succ, s.2 + 1) else s) (a 0, 0)
  (PublicKey.gpow g s.1, s.2, 1)

open scoped BigOperators

private theorem cost_fold {q n : ℕ} (b : Fin n → Bool) (f : Fin n → ZMod q)
    (e : ZMod q) (c : ℕ) :
    Fin.foldl n (fun (s : ZMod q × ℕ) i =>
      if b i then (s.1 * f i, s.2 + 1) else s) (e, c) =
      (Fin.foldl n (fun t i => if b i then t * f i else t) e,
        c + ∑ i, if b i then 1 else 0) := by
  induction n generalizing e c with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, Fin.sum_univ_succ]
    cases b 0 <;> simp [ih, Nat.add_assoc]

private def collisionEquiv {A B : Type*} [DecidableEq A]
    (x y : A) (hxy : x ≠ y) :
    {h : A → B // h x = h y} × B ≃ (A → B) where
  toFun p := Function.update p.1.1 x p.2
  invFun h := (⟨Function.update h x (h y), by simp [hxy.symm]⟩, h x)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext z
      by_cases hz : z = x
      · subst z
        simp [hxy.symm, p.1.2]
      · simp [hz]
    · simp
  right_inv h := by
    funext z
    by_cases hz : z = x
    · subst z
      simp
    · simp [hz]

open Classical in
private theorem collision_count {A B : Type*} [Fintype A] [Fintype B]
    (x y : A) (hxy : x ≠ y) :
    (Finset.univ.filter fun h : A → B => h x = h y).card * Fintype.card B =
      Fintype.card (A → B) := by
  rw [← Fintype.card_subtype, ← Fintype.card_prod]
  exact Fintype.card_congr (collisionEquiv x y hxy)

open Classical in
private theorem hash_bound {A : Type*} [Fintype A] (m : ℕ) :
    Cslib.Crypto.BoundedUniversalHashing.IsBoundedUniversal
      (fun (h : A → Fin m → Bool) (y : A) => h y) (1 / (2 : ℝ) ^ m) := by
  refine ⟨⟨fun _ _ => false⟩, by positivity, ?_⟩
  intro x y hxy
  have hc := collision_count (B := Fin m → Bool) x y hxy
  have hk : (Fintype.card (A → Fin m → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hb : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  unfold Cslib.Crypto.BoundedUniversalHashing.collisionProbability
  apply le_of_eq
  apply (div_eq_div_iff hk (by positivity)).2
  convert (congrArg (fun k : ℕ => (k : ℝ)) hc) using 1 <;>
    simp only [Nat.cast_mul, hb, Nat.cast_pow, one_mul]
  congr 3
  ext h
  simp

open Classical in
/-- **Naor–Reingold construction with evaluation cost and universal hashing.** Let `G` be a finite
group, let `g : G`, and let `q : ℕ`. For key `a : Fin (n + 1) → ZMod q` and input
`x : Fin n → Bool`, the instrumented evaluator returns `eval g a x`, hence
`g ^ (a 0 * ∏ i ∈ Finset.univ.filter (fun i => x i = true), a i.succ).val` by `eval_eq_pow`,
where `.val` in `ZMod q` is the least nonnegative residue modulo `q` for `q > 0` and the absolute
value `Int.natAbs` of the integer product for `q = 0` (so `-1 : ZMod 0` yields exponent `1`, not
`-1`). It performs one `ZMod q` multiplication per true input bit, at most `n` in total, followed
by one group exponentiation. These are arithmetic operation counts, not bit-operation times.

For every output length `m`, the family of all maps `G → (Fin m → Bool)`, keyed uniformly by
those maps, is universal with collision probability at most `2⁻ᵐ`. Applying a chosen map to
`eval g a x` yields the bit-valued construction. This states existence of universal hashing;
it imposes no efficiency requirement on the hash family.

Sources: M. Naor and O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
Functions*, Journal of the ACM 51(2):231–262 (2004), https://doi.org/10.1145/972639.972643;
D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
Exercise 10.4 (evaluation formula) and Chapter 7 (universal hashing).
For the Naor–Reingold evaluation construction, the sources take `G` to be a cyclic group of prime
order `q` generated by `g`; the evaluation-cost conclusion for any finite group `G`, element `g`,
and modulus `q : ℕ` is derived here. -/
public theorem evaluation {G : Type*} [Group G] [Fintype G] {q : ℕ}
    (g : G) (n m : ℕ) :
    (∀ (a : Fin (n + 1) → ZMod q) (x : Fin n → Bool),
      (evalWithCost g a x).1 = eval g a x ∧
      (evalWithCost g a x).2.1 = (Finset.univ.filter fun i => x i = true).card ∧
      (evalWithCost g a x).2.1 ≤ n ∧
      (evalWithCost g a x).2.2 = 1) ∧
    BoundedUniversalHashing.IsBoundedUniversal
      (fun (h : G → Fin m → Bool) (y : G) => h y) (1 / (2 : ℝ) ^ m)
    := by
  refine ⟨?_, hash_bound m⟩
  intro a x
  have hc : (∑ i : Fin n, if x i then 1 else 0) =
      (Finset.univ.filter fun i => x i = true).card := by
    exact Finset.sum_boole _ _
  simp only [evalWithCost, cost_fold, Nat.zero_add, hc]
  refine ⟨rfl, trivial, ?_, trivial⟩
  simpa using Finset.card_le_card (Finset.filter_subset (fun i => x i = true) Finset.univ)

end Cslib.Crypto.NaorReingold

end
