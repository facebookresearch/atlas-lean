/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Reconstruction from interval-sum reads

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan describes ambiguity through
received observations. These noiseless interval counts are not aligned substitution errors; the
connectivity characterization is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.IntervalSumReadConnectivity

/-- **Binary word as a prefix-count path.** A vertex is a boundary between consecutive
bits. Its integer height records the number of ones seen so far, starting at zero. Each
successive height difference is zero or one. Such paths and binary words correspond by
taking increments and cumulative sums respectively.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. The source defines received-word
ambiguity for fixed-length words. These coordinates encode a binary word for interval-sum reads.
-/
def binary {n : ℕ} (x : Fin (n + 1) → ℤ) := x 0 = 0 ∧
  ∀ i : Fin n,x i.succ-x i.castSucc=0 ∨ x i.succ-x i.castSucc=1

/-- **Identical interval reads.** A selected pair of prefix boundaries reports the
difference of their heights. Orienting a query backwards negates both candidate answers
and therefore does not alter whether they agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Proposition 5.5 describes uniqueness by
distinguishing codewords. The queried symbols here are interval totals rather than individual
bits. -/
def same {n : ℕ} (E : Fin (n + 1) → Fin (n + 1) → Prop) (x y : Fin (n + 1) → ℤ) :=
  ∀ i j,E i j → x j-x i=y j-y i

/-- **Connectivity is necessary even for binary inputs.** A finite family of interval
reads distinguishes all length-$n$ binary words iff every boundary is reachable from zero
in the undirected graph of queried pairs. If a component is missed, mark its vertices by
one and all others by zero. The positive and negative successive changes of the marker are
two legal binary increment strings. They have identical queried sums but different prefix
paths. This lower bound does not rely on allowing arbitrary real-valued word symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan characterizes unique recovery via
disjoint observations. The endpoint graph test and the constructive binary obstruction are
derived here. -/
theorem distinguish (n : ℕ) (E : Fin (n + 1) → Fin (n + 1) → Prop) :
    (∀ x y : Fin (n + 1) → ℤ,binary x → binary y → same E x y → x=y) ↔
      ∀ j,Relation.ReflTransGen (fun i k ↦ E i k ∨ E k i) 0 j := by
  classical
  let reach := fun j ↦ Relation.ReflTransGen (fun i k ↦ E i k ∨ E k i) 0 j
  constructor
  · intro unique j; by_contra missed
    let mark := fun k : Fin (n + 1) ↦ if reach k then (0:ℤ) else 1
    have initial : mark 0=0 := ite_eq_left Relation.ReflTransGen.refl
    have edge i k (e : E i k) : mark i=mark k := by
      have eq : reach i ↔ reach k := ⟨fun h ↦ h.tail (Or.inl e),fun h ↦ h.tail (Or.inr e)⟩
      dsimp [mark]; simp only [eq]
    let step := fun (i : Fin n) ↦ mark i.succ-mark i.castSucc
    let up := fun i : Fin (n + 1) ↦ ∑ k : Fin n with k.val < i.val,max (step k) 0
    let dn := fun i : Fin (n + 1) ↦ ∑ k : Fin n with k.val < i.val,max (-step k) 0
    have inc (f : Fin n → ℤ) (i : Fin n) :
        (∑ k : Fin n with k.val < i.succ.val,f k)-
          (∑ k : Fin n with k.val < i.castSucc.val,f k)=f i := by
      have set : Finset.univ.filter (fun k : Fin n ↦ k.val < i.succ.val)=
          insert i (Finset.univ.filter (fun k : Fin n ↦ k.val < i.castSucc.val)) := by
        ext k; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.val_succ,
          Fin.val_castSucc,Fin.ext_iff]; omega
      rw [set,Finset.sum_insert (by simp)]; ring
    have diff i : up i-dn i=mark i := by
      induction i using Fin.induction with
      | zero => simp [up,dn,initial]
      | succ i ih => have u := inc (fun k ↦ max (step k) 0) i
                     have d := inc (fun k ↦ max (-step k) 0) i
                     change up _-up _=_ at u; change dn _-dn _=_ at d
                     have split (z : ℤ) : max z 0-max (-z) 0=z := by omega
                     have z := split (step i); dsimp [step] at z u d; linarith only [z,u,d,ih]
    have legal : binary up ∧ binary dn := by
      constructor <;> constructor
      · simp [up]
      · intro i; rw [show up i.succ-up i.castSucc=_ from inc _ i]
        dsimp [step,mark]; split_ifs <;> decide
      · simp [dn]
      · intro i; rw [show dn i.succ-dn i.castSucc=_ from inc _ i]
        dsimp [step,mark]; split_ifs <;> decide
    have indist : same E up dn := by intro i k e; linarith [diff i,diff k,edge i k e]
    have z := congrFun (unique up dn legal.1 legal.2 indist) j
    have m : mark j=1 := ite_eq_right missed; linarith [diff j]
  · intro all x y hx hy h; funext j; induction all j with
    | refl => exact hx.1.trans hy.1.symm
    | tail _ e ih => rcases e with e|e <;> linarith [h _ _ e]

end MathlibExt.InformationTheory.IntervalSumReadConnectivity
