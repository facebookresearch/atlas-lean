/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset

private abbrev Fib {V I : Type*} (p : V → I) (i : I) := {x // p x = i}
private abbrev Pres {V W I : Type*} (p : V → I) (q : W → I) :=
  {e : V ≃ W // ∀ x, q (e x) = p x}

private def pieces {V W I : Type*} (p : V → I) (q : W → I) :
    Pres p q ≃ ((i : I) → Fib p i ≃ Fib q i) where
  toFun e i := e.val.subtypeEquiv (fun x => by rw [e.property x])
  invFun z := ⟨Equiv.ofFiberEquiv z, Equiv.ofFiberEquiv_map z⟩
  left_inv e := by apply Subtype.ext; ext x; rfl
  right_inv z := by
    funext i; ext x
    obtain ⟨x, rfl⟩ := x
    rfl

/-- **Counting label-preserving bijections.** Let $p:V\to I$ and $q:W\to I$ be labels on finite
sets with a finite label set. If the two fibers over each $i$ have the same cardinality $a_i$,
then exactly $\prod_i a_i!$ bijections $e:V\to W$ satisfy $q(e(x))=p(x)$ for every $x$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The finite bijection and table counts used to organize these intersections are derived here. -/
public theorem label_preserving_bijection_count {V W I : Type*} [Finite V] [Finite W] [Fintype I]
    (p : V → I) (q : W → I) (h : ∀ i, Nat.card {x // p x = i} = Nat.card {y // q y = i}) :
    Nat.card {e : V ≃ W // ∀ x, q (e x) = p x} = ∏ i, (Nat.card {x // p x = i}).factorial := by
  rw [Nat.card_congr (pieces p q), Nat.card_pi]
  apply prod_congr rfl; intro i hi
  obtain ⟨e⟩ := Finite.card_eq.mp (h i)
  exact (Nat.card_congr ((Equiv.refl (Fib p i)).equivCongr e.symm)).trans Nat.card_perm

private abbrev comp {V W U I J : Type*} {p : V → I} {q : W → J} {r : U → I} {c : U → J}
    (z : Pres p r × Pres c q) : V ≃ W := z.1.val.trans z.2.val
private abbrev labels {V I J : Type*} (p : V → I) (c : V → J) (x : V) := (p x, c x)

private def comp_fiber {V W U I J : Type*} (p : V → I) (q : W → J) (r : U → I) (c : U → J)
    (e : V ≃ W) : {z : Pres p r × Pres c q // comp z = e} ≃
      Pres (labels p (q ∘ e)) (labels r c) where
  toFun z := ⟨z.val.1.val, fun x => Prod.ext (z.val.1.property x) (by
    change c (z.val.1.val x) = q (e x)
    exact (z.val.2.property _).symm.trans (congrArg (fun k : V ≃ W => q (k x)) z.property))⟩
  invFun a := ⟨(⟨a.val, fun x => congrArg Prod.fst (a.property x)⟩,
      ⟨a.val.symm.trans e, fun y => by
        obtain ⟨x, rfl⟩ := a.val.surjective y
        simpa using (congrArg Prod.snd (a.property x)).symm⟩), by ext; simp [comp]⟩
  left_inv z := by
    apply Subtype.ext; refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext; ext y
    obtain ⟨x, rfl⟩ := z.val.1.val.surjective y
    change e (z.val.1.val.symm (z.val.1.val x)) = z.val.2.val (z.val.1.val x)
    rw [Equiv.symm_apply_apply]; exact congrArg (fun k : V ≃ W => k x) z.property.symm
  right_inv a := rfl

private noncomputable abbrev totals {V I : Type*} (p : V → I) (i : I) := Nat.card (Fib p i)

private theorem count_table {V W U I J : Type*} [Finite V] [Finite W] [Finite U]
    [Fintype I] [Fintype J] (p : V → I) (q : W → J) (r : U → I) (c : U → J)
    (hr : totals p = totals r) (hc : totals c = totals q) :
    Nat.card {e : V ≃ W // totals (labels p (q ∘ e)) = totals (labels r c)} *
      (∏ z, (totals (labels r c) z).factorial) =
        (∏ i, (totals p i).factorial) * ∏ j, (totals q j).factorial := by
  classical
  let D := ∏ z, (totals (labels r c) z).factorial
  let Good (e : V ≃ W) := totals (labels p (q ∘ e)) = totals (labels r c)
  let Z := Pres p r × Pres c q
  let instE := Fintype.ofFinite (V ≃ W)
  have hf (e : V ≃ W) : Nat.card {z : Z // comp z = e} = if Good e then D else 0 := by
    rw [Nat.card_congr (comp_fiber p q r c e)]
    split_ifs with he
    · change totals (labels p (q ∘ e)) = _ at he
      rw [label_preserving_bijection_count _ _ (congrFun he)]
      exact prod_congr rfl fun z _ => congrArg Nat.factorial (congrFun he z)
    · have hem : IsEmpty (Pres (labels p (q ∘ e)) (labels r c)) := ⟨fun a => he (funext fun i =>
        Nat.card_congr (pieces _ _ a i))⟩
      exact Nat.card_of_isEmpty
  have hZ := Nat.card_congr (Equiv.sigmaFiberEquiv (comp : Z → V ≃ W))
  rw [Nat.card_sigma] at hZ
  have htotal : (∑ e : V ≃ W, if Good e then D else 0) = Nat.card Z :=
    (sum_congr rfl fun e _ => (hf e).symm).trans hZ
  change _ = Nat.card (Pres p r × Pres c q) at htotal
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_prod, label_preserving_bijection_count p r (congrFun hr),
    label_preserving_bijection_count c q (congrFun hc)] at htotal
  apply htotal.trans
  congr 1
  exact prod_congr rfl fun j _ => congrArg Nat.factorial (congrFun hc j)

private abbrev Slots {I J : Type*} (t : I × J → ℕ) := Σ i : I, Σ j : J, Fin (t (i, j))
private abbrev row {I J : Type*} {t : I × J → ℕ} (s : Slots t) := s.1
private abbrev col {I J : Type*} {t : I × J → ℕ} (s : Slots t) := s.2.1

private def rowSlots {I J : Type*} (t : I × J → ℕ) (i : I) :
    Fib (row (t := t)) i ≃ Σ j, Fin (t (i, j)) where
  toFun s := s.property ▸ s.val.2
  invFun v := ⟨⟨i, v⟩, rfl⟩
  left_inv := by rintro ⟨⟨a, z⟩, rfl⟩; rfl
  right_inv _ := rfl

private def colSlots {I J : Type*} (t : I × J → ℕ) (j : J) :
    Fib (col (t := t)) j ≃ Σ i, Fin (t (i, j)) where
  toFun := fun ⟨⟨i, j', v⟩, h⟩ => ⟨i, (show j' = j from h) ▸ v⟩
  invFun := fun ⟨i, v⟩ => ⟨⟨i, j, v⟩, rfl⟩
  left_inv := by rintro ⟨⟨i, j', v⟩, rfl⟩; rfl
  right_inv _ := rfl

private def cellSlots {I J : Type*} (t : I × J → ℕ) (ij : I × J) :
    Fib (labels (row (t := t)) col) ij ≃ Fin (t ij) where
  toFun s := s.property ▸ s.val.2.2
  invFun v := ⟨⟨ij.1, ij.2, v⟩, rfl⟩
  left_inv := by rintro ⟨⟨i, j, v⟩, rfl⟩; rfl
  right_inv _ := rfl

/-- **Intersection table of a bijection.** For labels $p:V\to I$ and $q:W\to J$ and a bijection
$e:V\to W$ between finite sets, entry $(i,j)$ counts the $x\in V$ with $p(x)=i$ and $q(e(x))=j$.
Rows and columns are indexed separately even when their sizes are equal.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public def bijectionOverlapTable {V W I J : Type*} [Fintype V] [DecidableEq I]
    [DecidableEq J] (p : V → I) (q : W → J) (e : V ≃ W) (z : I × J) :=
  (univ.filter (fun x => (p x, q (e x)) = z)).card

private theorem as_totals {V W I J : Type*} [Fintype V] [DecidableEq I] [DecidableEq J]
    (p : V → I) (q : W → J) (e : V ≃ W) :
    bijectionOverlapTable p q e = totals (labels p (q ∘ e)) := by
  funext z
  simp only [totals, Fib, labels, Function.comp_apply, Nat.card_eq_fintype_card,
    Fintype.card_subtype, bijectionOverlapTable]

/-- **Exact number of bijections with a prescribed intersection table.** Let $p:V\to I$ and
$q:W\to J$ label finite sets, with fiber sizes $a_i,b_j$. For any nonnegative integer table $t$
with row sums $a_i$ and column sums $b_j$, if $N_t$ counts the bijections with table $t$, then
$N_t\prod_{i,j}t_{ij}!=\prod_i a_i!\prod_j b_j!$. No row or column of positive size is required;
this includes an empty vertex set and unused labels.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The finite bijection and table counts used to organize these intersections are derived here. -/
public theorem bijection_overlap_table_count {V W I J : Type*} [Fintype V] [Finite W]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : V → I) (q : W → J) (t : I × J → ℕ)
    (hr : ∀ i, ∑ j, t (i, j) = Nat.card {x // p x = i})
    (hc : ∀ j, ∑ i, t (i, j) = Nat.card {y // q y = j}) :
    Nat.card {e : V ≃ W // bijectionOverlapTable p q e = t} * (∏ z, (t z).factorial) =
      (∏ i, (Nat.card {x // p x = i}).factorial) * ∏ j, (Nat.card {y // q y = j}).factorial := by
  have hrow : totals p = totals (row (t := t)) := by
    funext i
    rw [totals, totals, Nat.card_congr (rowSlots t i), Nat.card_sigma]
    simpa only [Nat.card_fin] using (hr i).symm
  have hcol : totals (col (t := t)) = totals q := by
    funext j
    rw [totals, totals, Nat.card_congr (colSlots t j), Nat.card_sigma]
    simpa only [Nat.card_fin] using hc j
  have htab : totals (labels (row (t := t)) col) = t := funext fun z =>
    (Nat.card_congr (cellSlots t z)).trans (Nat.card_fin _)
  have h := count_table p q row col hrow hcol
  rw [htab] at h
  simpa only [as_totals] using h

private theorem weighted_fibers {E K : Type*} [Fintype E] [DecidableEq K] (f : E → K)
    (S : Finset K) (w : K → ℝ) : (∑ e, if f e ∈ S then w (f e) else 0) =
      ∑ k ∈ S, (Nat.card {e // f e = k} : ℝ) * w k := by
  classical
  calc
    _ = ∑ e, ∑ k ∈ S, if f e = k then w k else 0 := by simp
    _ = ∑ k ∈ S, ∑ e, if f e = k then w k else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl; intro k hk
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

open scoped Classical in
/-- **Weighted overlap-table law.** For two labels on the same finite set of $s$ vertices, let
$S$ be any finite collection of nonnegative integer tables with the prescribed row and column
sums $a_i,b_j$. For a uniform permutation $e$, write $T(e)$ for its intersection table. For
any real weight $w$, the expectation of $1_{T(e)\in S}w(T(e))$ is exactly
$\sum_{t\in S} w(t)\prod_i a_i!\prod_j b_j!/(s!\prod_{i,j}t_{ij}!)$.
Taking $w(t)=2^{\sum_{i,j}\binom{t_{ij}}2}$ retains all common internal edges, without a cap.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The finite bijection and table counts used to organize these intersections are derived here. -/
public theorem weighted_overlap_table_sum {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (p : V → I) (q : V → J) (S : Finset (I × J → ℕ))
    (w : (I × J → ℕ) → ℝ) (hr : ∀ t ∈ S, ∀ i, ∑ j, t (i, j) = Nat.card {x // p x = i})
    (hc : ∀ t ∈ S, ∀ j, ∑ i, t (i, j) = Nat.card {y // q y = j}) :
    (∑ e : Equiv.Perm V, if bijectionOverlapTable p q e ∈ S then w (bijectionOverlapTable p q e)
      else 0) / (Nat.card (Equiv.Perm V) : ℝ) =
      ∑ t ∈ S, w t * (∏ i, ((Nat.card {x // p x = i}).factorial : ℝ)) *
        (∏ j, ((Nat.card {y // q y = j}).factorial : ℝ)) /
        ((Nat.card V).factorial * ∏ z, ((t z).factorial : ℝ)) := by
  classical
  rw [weighted_fibers, Nat.card_perm, sum_div]
  refine sum_congr rfl fun t ht => ?_
  let B := ∏ z, ((t z).factorial : ℝ)
  have hb : 0 < B := prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hs : (0 : ℝ) < (Nat.card V).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h := congrArg ((↑) : ℕ → ℝ) (bijection_overlap_table_count p q t (hr t ht) (hc t ht))
  push_cast at h
  apply (div_eq_div_iff hs.ne' (mul_pos hs hb).ne').mpr
  linear_combination (w t * ((Nat.card V).factorial : ℝ)) * h

end SimpleGraph.BoundedColoring
