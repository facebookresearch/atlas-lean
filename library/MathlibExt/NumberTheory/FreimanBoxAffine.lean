/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel

/-!
# Freiman maps on boxes of additive parameters

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §4.2, Lemma 4.3(v).
-/

open Finset

/-- **Affine coordinate formula on a generalized progression.**
Let $G,H$ be abelian groups, $x\in G$, and let $v_i\in G$, $L_i\in\mathbb N$ be indexed
by a finite set $I$. Suppose $A\subseteq G$ contains all points $x+\sum_i n_i v_i$ with
$0\le n_i\le L_i$. If $f:G\to H$ is a Freiman homomorphism of order two on $A$ (equal
pair sums have equal image sums), then its value at each such point is
$f(x)+\sum_i n_i(f(x+v_i)-f(x))$. Distinct parameter tuples need not give distinct points.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §4.2, Lemma 4.3(v) and its proof, pp. 18–19. -/
public theorem IsAddFreimanHom.two_on_box_affine {G H ι : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype ι] {A : Set G} {B : Set H} {f : G → H} (hf : IsAddFreimanHom 2 A B f)
    (x : G) (v : ι → G) (L : ι → ℕ)
    (box : ∀ u : ι → ℕ, (∀ i, u i ≤ L i) → x + ∑ i, u i • v i ∈ A)
    (n : ι → ℕ) (hn : ∀ i, n i ≤ L i) :
    f (x + ∑ i, n i • v i) = f x + ∑ i, n i • (f (x + v i) - f x) := by
  classical
  have hpartial (s : Finset ι) (u : ι → ℕ) (hu : ∀ i, u i ≤ L i) :
      x + ∑ i ∈ s, u i • v i ∈ A := by
    simpa [ite_smul, Finset.sum_ite_mem] using
      box (fun i => if i ∈ s then u i else 0) (fun i => by split <;> simp [hu])
  have h0 : x ∈ A := by simpa using hpartial ∅ n hn
  suffices ∀ s : Finset ι, f (x + ∑ i ∈ s, n i • v i) =
      f x + ∑ i ∈ s, n i • (f (x + v i) - f x) from this univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    let z := x + ∑ j ∈ s, n j • v j
    have hs (t : ℕ) (ht : t ≤ n i) : z + t • v i ∈ A := by
      let u j := if j = i then t else n j
      have hu : ∀ j, u j ≤ L j := by intro j; dsimp [u]; split <;> grind
      have he := hpartial (insert i s) u hu
      rw [sum_insert hi] at he
      have heq : ∑ j ∈ s, u j • v j = ∑ j ∈ s, n j • v j := by
        apply sum_congr rfl; intro j hj; simp [u, show j ≠ i by grind]
      simpa only [heq,u,ite_true,↓reduceIte, z, add_left_comm,add_assoc,add_comm] using he
    have step (t : ℕ) (ht : t ≤ n i) : f (z+t • v i) = f z + t • (f (x+v i)-f x) := by
      induction t with
      | zero => simp
      | succ t ih' =>
        have hxi : x + v i ∈ A := by
          have H := hpartial {i} (fun j => if j = i then 1 else 0)
            (fun j => by split <;> grind)
          simpa [one_nsmul] using H
        have hh := hf.add_eq_add (hs (t+1) ht) h0 (hs t (by omega)) hxi
          (show (z+(t+1) • v i)+x = (z+t • v i)+(x+v i) by rw [succ_nsmul]; abel)
        rw [ih' (by omega)] at hh
        apply add_right_cancel (b := f x)
        rw [hh, succ_nsmul (f (x+v i)-f x) t]; abel
    have e := step (n i) le_rfl
    change f z = _ at ih
    rw [ih] at e; simpa only [z, add_comm, add_left_comm, add_assoc] using e
