/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Combinatorics.ArithmeticalStructureCoconutTreeCoconutSmoothLeaf
public import MathlibExt.Combinatorics.ArithmeticalStructureCoconutTreeCoconutSmoothPath
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WellFounded
import MathlibExt.Combinatorics.ArithmeticalStructureCoconutTree

/-!
# Unique smooth ancestor of a coconut arithmetical structure

Let `s ≥ 1`. An arithmetical structure on `CT(p, s)` with all leaf `d`-labels at least two has
exactly one smooth ancestor on `CT(q, s)` with `1 ≤ q ≤ p`, obtained by smoothing path vertices
with `d`-label one until the path `r`-labels are strictly increasing.

## References

* A. Diaz-Lopez, B. Ha, P. E. Harris, J. Rogers, T. Koss and D. Smith,
  [*Arithmetical Structures on Coconut Trees*](https://math.colgate.edu/~integers/z82/z82.pdf),
  *INTEGERS* 25 (2025), Article A82, Lemma 4 (p. 10; Lemma 3.8 in arXiv:2406.11183) and
  Definition 6 (p. 9; Definition 3.7 in arXiv:2406.11183).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Example of smoothing a coconut tree at a path vertex.** List a labeling of a coconut tree as
its values on the path vertices $v_1, v_2, \dots$, then $\mid$, then its values on the leaves.
Smoothing the labelings $d = (3, 1, 3, 2, 2 \mid 2, 2, 4)$ and $r = (1, 3, 2, 3, 4 \mid 2, 2, 1)$
of $CT(5, 3)$ at $v_2$ gives the labelings $d' = (2, 2, 2, 2 \mid 2, 2, 4)$ and
$r' = (1, 2, 3, 4 \mid 2, 2, 1)$ of $CT(4, 3)$.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Example 3.2
(arXiv numbering). -/
public theorem coconutSmoothPath_example :
    coconutSmoothPath (p := 4) (s := 3) 1
        (Sum.elim ![3, 1, 3, 2, 2] ![2, 2, 4], Sum.elim ![1, 3, 2, 3, 4] ![2, 2, 1]) =
      (Sum.elim ![2, 2, 2, 2] ![2, 2, 4], Sum.elim ![1, 2, 3, 4] ![2, 2, 1]) := by
  decide

/-- **An example of smoothing at a path vertex and at a leaf.** On the coconut tree $CT(4, 4)$,
write a labeling as (values at $v_1, \dots, v_4$ | values at the leaves $\ell_1, \dots, \ell_4$).
Take $d = (1, 3, 2, 3 \mid 2, 2, 3, 1)$ and $r = (2, 2, 4, 6 \mid 3, 3, 2, 6)$. Smoothing at the
path vertex $v_1$ and then at the leaf $\ell_4$ gives the labelings $d' = (2, 2, 2 \mid 2, 2, 3)$
and $r' = (2, 4, 6 \mid 3, 3, 2)$ on $CT(3, 3)$.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Example 3.5
(arXiv numbering). -/
public theorem coconutSmoothLeaf_example :
    coconutSmoothLeaf (p := 3) (s := 3) 3
        (coconutSmoothPath (p := 3) (s := 4) 0
          (Sum.elim ![1, 3, 2, 3] ![2, 2, 3, 1], Sum.elim ![2, 2, 4, 6] ![3, 3, 2, 6])) =
      (Sum.elim ![2, 2, 2] ![2, 2, 3], Sum.elim ![2, 4, 6] ![3, 3, 2]) := by
  decide

/-- **Ancestors of labelings of coconut trees.** Let $x$ be a pair of vertex labelings $(d, r)$
of the coconut tree $CT(p, s)$ and $y$ a pair of vertex labelings of $CT(q, t)$. Then $y$ is an
ancestor of $x$, and $x$ a descendant of $y$, when $y$ is obtained from $x$ by a finite,
possibly empty, sequence of smoothings, each performed at a vertex where the current
$d$-label equals $1$: either at a path vertex other than the central vertex, or at a leaf.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Definition 3.7
(ancestors and descendants; arXiv numbering). -/
public inductive CoconutAncestor : (p s : ℕ) → (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ) →
    (q t : ℕ) → (Fin q ⊕ Fin t → ℕ) × (Fin q ⊕ Fin t → ℕ) → Prop
  | refl {p s : ℕ} (x : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ)) : CoconutAncestor p s x p s x
  | smoothPath {p s q t : ℕ} (x : (Fin (p + 1) ⊕ Fin s → ℕ) × (Fin (p + 1) ⊕ Fin s → ℕ))
      (y : (Fin q ⊕ Fin t → ℕ) × (Fin q ⊕ Fin t → ℕ)) (i : Fin (p + 1)) (hi : i.val < p)
      (hd : x.1 (.inl i) = 1) (h : CoconutAncestor p s (coconutSmoothPath i x) q t y) :
      CoconutAncestor (p + 1) s x q t y
  | smoothLeaf {p s q t : ℕ} (x : (Fin p ⊕ Fin (s + 1) → ℕ) × (Fin p ⊕ Fin (s + 1) → ℕ))
      (y : (Fin q ⊕ Fin t → ℕ) × (Fin q ⊕ Fin t → ℕ)) (l : Fin (s + 1))
      (hd : x.1 (.inr l) = 1) (h : CoconutAncestor p s (coconutSmoothLeaf l x) q t y) :
      CoconutAncestor p (s + 1) x q t y

end

namespace CoconutAncestor

/-- A coconut ancestor has no more path vertices and no more leaves than its descendant. -/
public theorem le {p s q t : ℕ}
    {x : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ)}
    {y : (Fin q ⊕ Fin t → ℕ) × (Fin q ⊕ Fin t → ℕ)}
    (h : CoconutAncestor p s x q t y) : q ≤ p ∧ t ≤ s := by
  induction h with
  | refl _ => exact ⟨le_rfl, le_rfl⟩
  | smoothPath _ _ _ _ _ _ ih =>
      exact ⟨Nat.le_succ_of_le ih.1, ih.2⟩
  | smoothLeaf _ _ _ _ _ ih =>
      exact ⟨ih.1, Nat.le_succ_of_le ih.2⟩

end CoconutAncestor

namespace IsArithmeticalStructure

private theorem no_zero_path {s : ℕ} (hs : 1 ≤ s)
    {d r : Fin 0 ⊕ Fin s → ℕ} (h : IsArithmeticalStructure (coconutTree 0 s) d r) : False := by
  let j0 : Fin s := ⟨0, hs⟩
  have hempty : {w | (coconutTree 0 s).Adj (.inr j0) w} = ∅ := by
    ext (i | i)
    · exact Fin.elim0 i
    · simp [coconutTree_not_adj_inr_inr]
  have heq := h.2.2.1 (.inr j0)
  rw [hempty, finsum_mem_empty] at heq
  have hpos : 0 < d (.inr j0) * r (.inr j0) := Nat.mul_pos (h.1 _) (h.2.1 _)
  omega

private theorem exists_le_of_smooth {p s : ℕ}
    {x : (Fin (p + 1) ⊕ Fin s → ℕ) × (Fin (p + 1) ⊕ Fin s → ℕ)}
    (hx : IsArithmeticalStructure (coconutTree (p + 1) s) x.1 x.2) {i : Fin (p + 1)}
    (hi : i.val < p) (hd : x.1 (.inl i) = 1) :
    ∃ k : Fin (p + 1), i.val < k.val ∧ x.2 (.inl k) ≤ x.2 (.inl i) := by
  refine ⟨⟨i.val + 1, Nat.succ_lt_succ hi⟩, Nat.lt_succ_self _, ?_⟩
  have heq := hx.2.2.1 (.inl i)
  rw [hd, one_mul, coconutTree.finsum_adj_inl] at heq
  rw [heq, ← coconutTree.levelSum_path x.2]
  exact Nat.le_add_left _ _

end IsArithmeticalStructure

namespace CoconutAncestor

private theorem embedding_of_ancestor {p s q tm : ℕ}
    {x : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ)}
    {y : (Fin q ⊕ Fin tm → ℕ) × (Fin q ⊕ Fin tm → ℕ)}
    (h : CoconutAncestor p s x q tm y) : (ht : tm = s) →
    IsArithmeticalStructure (coconutTree p s) x.1 x.2 → 1 ≤ s →
      ∃ f : Fin q → Fin p, StrictMono f ∧ (∀ j, y.2 (.inl j) = x.2 (.inl (f j))) ∧
        (∀ l : Fin tm, y.2 (.inr l) = x.2 (.inr (Fin.cast ht l))) ∧
        (∀ m, (∀ k, m.val < k.val → x.2 (.inl m) < x.2 (.inl k)) → ∃ j, f j = m) := by
  induction h with
  | refl _ =>
      intro ht _ _
      refine ⟨id, strictMono_id, fun j => rfl, ?_, fun m _ => ⟨m, rfl⟩⟩
      intro l
      have heq : Fin.cast ht l = l := Fin.ext (Fin.val_cast ht l)
      rw [heq]
  | smoothPath x y i hi hd h1 ih =>
      intro ht hx hs
      have hxmid := IsArithmeticalStructure.coconutSmoothPath hs hx i hi hd
      obtain ⟨f1, hf1mono, hf1path, hf1leaf, hf1min⟩ := ih ht hxmid hs
      refine ⟨fun j => i.succAbove (f1 j), (Fin.strictMono_succAbove i).comp hf1mono,
        fun j => hf1path j, fun l => hf1leaf l, ?_⟩
      intro m hm
      have hne : m ≠ i := by
        rintro rfl
        obtain ⟨k, hlt, hle⟩ := IsArithmeticalStructure.exists_le_of_smooth hx hi hd
        exact (hm k hlt).not_ge hle
      obtain ⟨j0, rfl⟩ := Fin.exists_succAbove_eq hne
      obtain ⟨j, hj⟩ := hf1min j0 fun k hk =>
        hm (i.succAbove k) (Fin.strictMono_succAbove i (Fin.lt_def.mpr hk))
      exact ⟨j, congrArg i.succAbove hj⟩
  | smoothLeaf x y l hd h1 ih =>
      intro ht _ _
      have hle := (le h1).2
      omega

end CoconutAncestor

namespace RightMin

private theorem range_eq_minima {p s q : ℕ}
    {x : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ)}
    {y : (Fin q ⊕ Fin s → ℕ) × (Fin q ⊕ Fin s → ℕ)} {f : Fin q → Fin p}
    (hfmono : StrictMono f) (hfpath : ∀ j, y.2 (.inl j) = x.2 (.inl (f j)))
    (hfmin : ∀ m, (∀ k, m.val < k.val → x.2 (.inl m) < x.2 (.inl k)) → ∃ j, f j = m)
    (hmono : StrictMono (fun j : Fin q => y.2 (.inl j))) :
    Set.range f = {m | ∀ k, m.val < k.val → x.2 (.inl m) < x.2 (.inl k)} := by
  ext m
  refine ⟨?_, hfmin m⟩
  rintro ⟨j, rfl⟩ k
  -- A vertex that is not a strict right minimum has a later vertex with an equal or smaller label.
  induction k using WellFoundedGT.induction with
  | ind k ih =>
    intro hjk
    by_cases hk : ∀ l, k.val < l.val → x.2 (.inl k) < x.2 (.inl l)
    · obtain ⟨j', rfl⟩ := hfmin k hk
      rw [← hfpath, ← hfpath]
      exact hmono (hfmono.lt_iff_lt.mp (Fin.lt_def.mpr hjk))
    · push Not at hk
      obtain ⟨l, hkl, hle⟩ := hk
      exact (ih l hkl (hjk.trans hkl)).trans_le hle

end RightMin

namespace IsArithmeticalStructure

private theorem exists_smooth_ancestor (s : ℕ) (hs : 1 ≤ s) :
    ∀ p (x : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ)),
      IsArithmeticalStructure (coconutTree p s) x.1 x.2 → (∀ j, 2 ≤ x.1 (.inr j)) →
      ∃ y : Σ q : ℕ, (Fin q ⊕ Fin s → ℕ) × (Fin q ⊕ Fin s → ℕ),
        1 ≤ y.1 ∧ y.1 ≤ p ∧ IsSmoothCoconut y.1 s y.2.1 y.2.2 ∧
        CoconutAncestor p s x y.1 s y.2 := by
  intro p
  induction p with
  | zero =>
      intro x hx _
      exact absurd hx (by simpa using no_zero_path hs (d := x.1) (r := x.2))
  | succ n ih =>
      intro x hx hleaf
      by_cases hsm : ∀ i : Fin (n + 1), i.val + 1 < n + 1 → 2 ≤ x.1 (.inl i)
      · refine ⟨⟨n + 1, x⟩, by change 1 ≤ n + 1; omega, le_rfl, ⟨hx, hsm, hleaf⟩,
          CoconutAncestor.refl x⟩
      · push Not at hsm
        obtain ⟨i, hi, hd2⟩ := hsm
        have hdpos := hx.1 (.inl i)
        have hd : x.1 (.inl i) = 1 := by omega
        have hi' : i.val < n := by omega
        have hxmid := coconutSmoothPath hs hx i hi' hd
        have hleafmid : ∀ j, 2 ≤ (_root_.MetaMathlibExt.coconutSmoothPath i x).1 (.inr j) :=
          fun j => hleaf j
        obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ih (_root_.MetaMathlibExt.coconutSmoothPath i x)
          hxmid hleafmid
        exact ⟨y, hy1, Nat.le_succ_of_le hy2, hy3,
          CoconutAncestor.smoothPath x y.2 i hi' hd hy4⟩

end IsArithmeticalStructure

/-- **Unique smooth ancestor.** Let $s \ge 1$ and let $(d, r)$ be an arithmetical structure on the
coconut tree $CT(p, s)$ with $d(\ell_j) \ge 2$ at every leaf $\ell_j$. Then there is exactly one
pair consisting of a number $q$ with $1 \le q \le p$ and a smooth arithmetical structure on
$CT(q, s)$ that is a coconut ancestor of $(d, r)$, that is, one obtained from $(d, r)$ by a
possibly empty sequence of smoothings, each performed at a vertex whose current $d$-label is $1$
and which is either a leaf or a path vertex other than the last path vertex (the one adjacent to
the leaves).

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Lemma 4
(Lemma 3.8 in arXiv:2406.11183; `integers-2025-A82-lem-4`). -/
public theorem IsArithmeticalStructure.existsUnique_smooth_coconutAncestor {p s : ℕ}
    (hs : 1 ≤ s) {x : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ)}
    (hx : IsArithmeticalStructure (coconutTree p s) x.1 x.2) (hleaf : ∀ j, 2 ≤ x.1 (.inr j)) :
    ∃! y : Σ q : ℕ, (Fin q ⊕ Fin s → ℕ) × (Fin q ⊕ Fin s → ℕ),
      1 ≤ y.1 ∧ y.1 ≤ p ∧ IsSmoothCoconut y.1 s y.2.1 y.2.2 ∧ CoconutAncestor p s x y.1 s y.2 := by
  obtain ⟨y0, hy0⟩ := IsArithmeticalStructure.exists_smooth_ancestor s hs p x hx hleaf
  refine ⟨y0, hy0, fun y1 hy1 => ?_⟩
  obtain ⟨q0, z0⟩ := y0
  obtain ⟨q1, z1⟩ := y1
  obtain ⟨h10, h20, h30, h40⟩ := hy0
  obtain ⟨h11, h21, h31, h41⟩ := hy1
  dsimp only at h10 h20 h30 h40 h11 h21 h31 h41
  have hq0pos : 0 < q0 := by omega
  have hq1pos : 0 < q1 := by omega
  have hmono0 : StrictMono (fun j : Fin q0 => z0.2 (.inl j)) :=
    ((IsArithmeticalStructure.isSmoothCoconut_iff hq0pos h30.1).mp h30).2
  have hmono1 : StrictMono (fun j : Fin q1 => z1.2 (.inl j)) :=
    ((IsArithmeticalStructure.isSmoothCoconut_iff hq1pos h31.1).mp h31).2
  obtain ⟨f0, hf0mono, hf0path, hf0leaf, hf0min⟩ :=
    CoconutAncestor.embedding_of_ancestor h40 rfl hx hs
  obtain ⟨f1, hf1mono, hf1path, hf1leaf, hf1min⟩ :=
    CoconutAncestor.embedding_of_ancestor h41 rfl hx hs
  have hrange0 := RightMin.range_eq_minima hf0mono hf0path hf0min hmono0
  have hrange1 := RightMin.range_eq_minima hf1mono hf1path hf1min hmono1
  have hrangeeq : Set.range f0 = Set.range f1 := by rw [hrange0, hrange1]
  have hcard0 : (Set.range f0).ncard = q0 := by
    rw [Set.ncard_range_of_injective hf0mono.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hcard1 : (Set.range f1).ncard = q1 := by
    rw [Set.ncard_range_of_injective hf1mono.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hqeq : q0 = q1 := by
    have := congrArg Set.ncard hrangeeq
    omega
  subst hqeq
  have hpathrange : Set.range (fun j : Fin q0 => z0.2 (.inl j))
      = Set.range (fun j : Fin q0 => z1.2 (.inl j)) := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      have hmM : f0 j ∈ {m | ∀ k, m.val < k.val → x.2 (.inl m) < x.2 (.inl k)} := by
        rw [←hrange0]
        exact Set.mem_range_self j
      have hmem1 : f0 j ∈ Set.range f1 := by
        rw [hrange1]
        exact hmM
      obtain ⟨j1, hj1⟩ := hmem1
      refine ⟨j1, ?_⟩
      dsimp only
      rw [hf1path j1, hf0path j, hj1]
    · rintro ⟨j, rfl⟩
      have hmM : f1 j ∈ {m | ∀ k, m.val < k.val → x.2 (.inl m) < x.2 (.inl k)} := by
        rw [←hrange1]
        exact Set.mem_range_self j
      have hmem0 : f1 j ∈ Set.range f0 := by
        rw [hrange0]
        exact hmM
      obtain ⟨j0, hj0⟩ := hmem0
      refine ⟨j0, ?_⟩
      dsimp only
      rw [hf0path j0, hf1path j, hj0]
  have hpathfun : (fun j : Fin q0 => z0.2 (.inl j)) = fun j : Fin q0 => z1.2 (.inl j) :=
    (hmono0.range_inj_of_wellFoundedLT hmono1).mp hpathrange
  have hrpath : ∀ j : Fin q0, z0.2 (.inl j) = z1.2 (.inl j) := fun j => congrFun hpathfun j
  have hrleaf : ∀ l : Fin s, z0.2 (.inr l) = z1.2 (.inr l) := by
    intro l
    have h0 := hf0leaf (Fin.cast rfl l)
    have h1 := hf1leaf (Fin.cast rfl l)
    simpa using h0.trans h1.symm
  have hr : z0.2 = z1.2 := by
    funext v
    cases v with
    | inl j => exact hrpath j
    | inr l => exact hrleaf l
  have hd : z0.1 = z1.1 := by
    funext v
    have heq0 := h30.1.2.2.1 v
    have heq1 := h31.1.2.2.1 v
    rw [hr] at heq0
    have hpos := h30.1.2.1 v
    rw [hr] at hpos
    have hmul : z0.1 v * z1.2 v = z1.1 v * z1.2 v := by
      rw [heq0, heq1]
    exact Nat.mul_right_cancel hpos hmul
  have hz : z0 = z1 := Prod.ext hd hr
  subst hz
  rfl

end MetaMathlibExt
