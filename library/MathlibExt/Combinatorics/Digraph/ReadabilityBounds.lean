/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.OverlapLabeling
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic

@[expose] public section

/-!
# Readability bounds: the `P₄` rules, distinctness and Hadamard graphs

This file continues `MathlibExt.Combinatorics.Digraph.OverlapLabeling` with the lower bounds of
Chikhi, Medvedev, Milanič and Raskhodnikova on the readability `bipReadability R` of a
bipartite graph `R : S → P → Prop`.

A path `v - u - v' - u'` (edges `uv`, `uv'`, `u'v'`, with `u'` not adjacent to `v`) is an
induced four-vertex path whose middle edge is `uv'`; in a bipartite graph every induced
four-vertex path has this shape. A decomposition `w` satisfies the *`P₄` rule* if, whenever the
middle weight `w u v'` is the largest of the three, it is at least the sum of the two others;
the *strict* rule asks for more than the sum.

## Main results

* `satisfiesP4Rule_ovDecomposition`: the overlap lengths of an overlap labeling satisfy the
  `P₄` rule (Lemma 3.1).
* `p4Number_le_bipReadability`: on finite vertex types, the least size `p4Number R` of a
  decomposition satisfying the `P₄` rule is at most `bipReadability R` (the lower bound of
  Theorem 3.1).
* `strictP4Number_lt_two_mul_bipReadability`: on finite vertex types, if `R` has an edge, the
  least size `t` of a decomposition satisfying the strict `P₄` rule has `t < 2 r(R)` (the
  lower bound of Theorem 3.2).
* `distinctness_add_one_le_bipReadability`: on finite vertex types, if `R` is not a matching,
  then `distinctness R + 1 ≤ bipReadability R` (Lemma 4.1).
* `distinctness_hadamardGraph` and `two_pow_sub_two_add_one_le_bipReadability_hadamardGraph`:
  for `k ≥ 2`, the Hadamard graph `H_k` on the nonzero vectors of `(ZMod 2)ᵏ` has distinctness
  `2 ^ (k - 2)` and readability at least `2 ^ (k - 2) + 1` (Theorem 4.2), and any two vertices
  in the same part have exactly `2 ^ (k - 2)` common neighbours (Lemma A.3).
-/

namespace MathlibExt.Combinatorics.Digraph.OverlapReadability

universe u

/-! ### The `P₄` rules -/

section P4

variable {S P : Type*}

/-- **`P₄` rule.**
`SatisfiesP4Rule R w` says: for all `u u' : S` and `v v' : P` with `R u v`, `R u v'`,
`R u' v'` and `¬ R u' v` (an induced path `v - u - v' - u'`), if the middle weight is the
largest, that is `max (w u v) (w u' v') ≤ w u v'`, then `w u v + w u' v' ≤ w u v'`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.1. -/
def SatisfiesP4Rule (R : S → P → Prop) (w : S → P → ℕ) : Prop :=
  ∀ u u' v v', R u v → R u v' → R u' v' → ¬ R u' v →
    max (w u v) (w u' v') ≤ w u v' → w u v + w u' v' ≤ w u v'

/-- **Strict `P₄` rule.**
`SatisfiesStrictP4Rule R w` says: for all `u u' : S` and `v v' : P` with `R u v`, `R u v'`,
`R u' v'` and `¬ R u' v`, if `max (w u v) (w u' v') ≤ w u v'`, then
`w u v + w u' v' < w u v'`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.1. -/
def SatisfiesStrictP4Rule (R : S → P → Prop) (w : S → P → ℕ) : Prop :=
  ∀ u u' v v', R u v → R u v' → R u' v' → ¬ R u' v →
    max (w u v) (w u' v') ≤ w u v' → w u v + w u' v' < w u v'

/-- **Least size of a `P₄`-rule decomposition.**
`p4Number R` is the least `k` such that some decomposition `w` of size `k` satisfies the `P₄`
rule; it is `0` when no such `k` exists.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.1. -/
noncomputable def p4Number (R : S → P → Prop) : ℕ :=
  sInf {k | ∃ w, IsDecomposition R w k ∧ SatisfiesP4Rule R w}

/-- **Least size of a strict `P₄`-rule decomposition.**
`strictP4Number R` is the least `k` such that some decomposition `w` of size `k` satisfies the
strict `P₄` rule; it is `0` when no such `k` exists.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.2. -/
noncomputable def strictP4Number (R : S → P → Prop) : ℕ :=
  sInf {k | ∃ w, IsDecomposition R w k ∧ SatisfiesStrictP4Rule R w}

/-- **Bipartite graph as a simple graph.**
`bipGraph R` is the simple graph on `S ⊕ P` whose edges are the pairs related by `bipAdj R`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
def bipGraph (R : S → P → Prop) : SimpleGraph (S ⊕ P) := SimpleGraph.fromRel (bipAdj R)

/-- **`C₄`-free bipartite graph.**
`IsC4Free R` says that there are no `u ≠ u'` in `S` and `v ≠ v'` in `P` with `R u v`,
`R u v'`, `R u' v` and `R u' v'`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.1. -/
def IsC4Free (R : S → P → Prop) : Prop :=
  ∀ u u' v v', u ≠ u' → v ≠ v' → R u v → R u v' → R u' v → R u' v' → False

private theorem drop_eq_take_of_three {α : Type*} {X Y Z U : List α} {r a b c : ℕ}
    (hb : b ≤ r) (hab : a ≤ b) (hcb : c ≤ b) (hlt : b < a + c)
    (e1 : X.drop (r - a) = Y.take a) (e2 : X.drop (r - b) = Z.take b)
    (e3 : U.drop (r - c) = Z.take c) :
    U.drop (r - (a + c - b)) = Y.take (a + c - b) := by
  calc U.drop (r - (a + c - b)) = (U.drop (r - c)).drop (b - a) := by
        rw [List.drop_drop]; congr 1; omega
    _ = ((Z.take b).take c).drop (b - a) := by rw [e3, List.take_take, min_eq_left hcb]
    _ = ((X.drop (r - b)).drop (b - a)).take (c - (b - a)) := by rw [← e2, List.drop_take]
    _ = (Y.take a).take (a + c - b) := by
        rw [List.drop_drop, show r - b + (b - a) = r - a by omega, e1,
          show c - (b - a) = a + c - b by omega]
    _ = Y.take (a + c - b) := by rw [List.take_take, min_eq_left (by omega)]

/-- **Overlap lengths satisfy the `P₄` rule.**
If `ℓs`, `ℓp` form an overlap labeling of `R : S → P → Prop`, then
`w u v = ov (ℓs u) (ℓp v)` satisfies the `P₄` rule.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Lemma 3.1 (proof in Appendix A.2). -/
theorem satisfiesP4Rule_ovDecomposition {α : Type*} {R : S → P → Prop} {ℓs : S → List α}
    {ℓp : P → List α} {r : ℕ} (h : IsBipOverlapLabeling R ℓs ℓp r) :
    SatisfiesP4Rule R (fun u v => ov (ℓs u) (ℓp v)) := by
  obtain ⟨hs, hp, hR⟩ := h
  intro u u' v v' h1 h2 h3 h4 hmax
  simp only at hmax ⊢
  by_contra hlt
  apply h4
  have o1 := overlapsBy_ov ((hR u v).mp h1)
  have o2 := overlapsBy_ov ((hR u v').mp h2)
  have o3 := overlapsBy_ov ((hR u' v').mp h3)
  have hab := le_of_max_le_left hmax
  have hcb := le_of_max_le_right hmax
  generalize ov (ℓs u) (ℓp v) = a at o1 hab hlt
  generalize ov (ℓs u) (ℓp v') = b at o2 hab hcb hlt
  generalize ov (ℓs u') (ℓp v') = c at o3 hcb hlt
  rw [hR, ov_pos_iff]
  have p1 := o1.pos
  have l1 := o1.le_right
  have l3 := o3.le_left
  have l2 := o2.le_left
  have e1 := o1.2.2.2
  have e2 := o2.2.2.2
  have e3 := o3.2.2.2
  rw [hs] at e1 e2 e3 l2 l3
  rw [hp] at l1
  refine ⟨a + c - b, by omega, by rw [hs]; omega, by rw [hp]; omega, ?_⟩
  rw [hs]
  exact drop_eq_take_of_three l2 hab hcb (by omega) e1 e2 e3

end P4

section P4Bounds

variable {S P : Type u}

/-- **Readability bounds the `P₄`-rule number.**
If `S` and `P` are finite, then `p4Number R ≤ bipReadability R` for every
`R : S → P → Prop`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.1 (the inequality `r(T) ≥ t`) and Lemma 3.1. -/
theorem p4Number_le_bipReadability [Finite S] [Finite P] (R : S → P → Prop) :
    p4Number R ≤ bipReadability R := by
  obtain ⟨β, ℓs, ℓp, h⟩ := bipReadability_spec R
  exact Nat.sInf_le ⟨_, (isHUBDecomposition_ovDecomposition h).1,
    satisfiesP4Rule_ovDecomposition h⟩

/-- **Readability bounds the strict `P₄`-rule number.**
If `S` and `P` are finite and `R : S → P → Prop` has at least one edge, then
`strictP4Number R < 2 * bipReadability R`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.2 (the inequality `t / 2 < r(G)`) and
Lemma 3.1. -/
theorem strictP4Number_lt_two_mul_bipReadability [Finite S] [Finite P] (R : S → P → Prop)
    (hR : ∃ u v, R u v) : strictP4Number R < 2 * bipReadability R := by
  obtain ⟨β, ℓs, ℓp, h⟩ := bipReadability_spec R
  have hdec := (isHUBDecomposition_ovDecomposition h).1
  have hp4 := satisfiesP4Rule_ovDecomposition h
  obtain ⟨u₀, v₀, h₀⟩ := hR
  have hr := hdec u₀ v₀ h₀
  refine lt_of_le_of_lt (Nat.sInf_le (m := 2 * bipReadability R - 1)
    ⟨fun u v => 2 * ov (ℓs u) (ℓp v) - 1, fun u v huv => ?_, ?_⟩) (by omega)
  · have := hdec u v huv; simp only at this ⊢; omega
  · intro u u' v v' h1 h2 h3 h4 hmax
    have a1 := (hdec u v h1).1
    have a2 := (hdec u v' h2).1
    have a3 := (hdec u' v' h3).1
    simp only at hmax a1 a2 a3 ⊢
    have := hp4 u u' v v' h1 h2 h3 h4 (by simp only; omega)
    simp only at this
    omega

end P4Bounds

/-! ### Distinctness -/

section Distinctness

variable {S P : Type*}

/-- **Distinctness of two left vertices.**
For `u u' : S`, `distinctnessLeft R u u'` is the larger of the numbers of elements (as
`Set.ncard`) of `{v | R u v ∧ ¬ R u' v}` and `{v | R u' v ∧ ¬ R u v}`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 4.2. -/
noncomputable def distinctnessLeft (R : S → P → Prop) (u u' : S) : ℕ :=
  max {v | R u v ∧ ¬ R u' v}.ncard {v | R u' v ∧ ¬ R u v}.ncard

/-- **Distinctness of two right vertices.**
For `v v' : P`, `distinctnessRight R v v'` is the larger of the numbers of elements (as
`Set.ncard`) of `{u | R u v ∧ ¬ R u v'}` and `{u | R u v' ∧ ¬ R u v}`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 4.2. -/
noncomputable def distinctnessRight (R : S → P → Prop) (v v' : P) : ℕ :=
  max {u | R u v ∧ ¬ R u v'}.ncard {u | R u v' ∧ ¬ R u v}.ncard

/-- **Distinctness of a bipartite graph.**
`distinctness R` is the least value of `distinctnessLeft R u u'` over distinct `u u' : S` and
of `distinctnessRight R v v'` over distinct `v v' : P`; it is `0` when there is no such pair.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 4.2. -/
noncomputable def distinctness (R : S → P → Prop) : ℕ :=
  sInf ({d | ∃ u u', u ≠ u' ∧ distinctnessLeft R u u' = d} ∪
    {d | ∃ v v', v ≠ v' ∧ distinctnessRight R v v' = d})

/-- **Matching.**
`IsMatching R` says that every vertex has at most one neighbour: `R u v → R u v' → v = v'` and
`R u v → R u' v → u = u'`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
def IsMatching (R : S → P → Prop) : Prop :=
  (∀ u v v', R u v → R u v' → v = v') ∧ ∀ u u' v, R u v → R u' v → u = u'

/-- **Distinctness is at most that of two left vertices.**
For distinct `u u' : S`, `distinctness R ≤ distinctnessLeft R u u'`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 4.2. -/
theorem distinctness_le_left {R : S → P → Prop} {u u' : S} (h : u ≠ u') :
    distinctness R ≤ distinctnessLeft R u u' :=
  Nat.sInf_le (Or.inl ⟨u, u', h, rfl⟩)

/-- **Distinctness is at most that of two right vertices.**
For distinct `v v' : P`, `distinctness R ≤ distinctnessRight R v v'`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 4.2. -/
theorem distinctness_le_right {R : S → P → Prop} {v v' : P} (h : v ≠ v') :
    distinctness R ≤ distinctnessRight R v v' :=
  Nat.sInf_le (Or.inr ⟨v, v', h, rfl⟩)

/-- In a decomposition `w` of size `h`, let `v` and `v'` have a common neighbour `u`. If every
right vertex has at most one neighbour in each layer `i` with `j < i ≤ h`, and `v` and `v'` are
twins in each layer `i` with `1 ≤ i ≤ j`, then `distinctnessRight R v v' + 1 ≤ h`: on each of the
two differences the weights are injective and miss the weight of the edge to `u`. -/
private theorem distinctnessRight_add_one_le {R : S → P → Prop} {w : S → P → ℕ} {h j : ℕ}
    (hdec : IsDecomposition R w h)
    (hm : ∀ i, j < i → i ≤ h → ∀ x y b, layer R w i x b → layer R w i y b → x = y)
    {u : S} {v v' : P} (h1 : R u v) (h2 : R u v')
    (htw : ∀ i, 1 ≤ i → i ≤ j → IsTwinRight (layer R w i) v v') :
    distinctnessRight R v v' + 1 ≤ h := by
  have bound : ∀ a b, R u a → R u b → (∀ i, 1 ≤ i → i ≤ j → IsTwinRight (layer R w i) a b) →
      {x | R x a ∧ ¬ R x b}.ncard ≤ h - 1 := by
    intro a b ha hb t
    have hgt : ∀ x, R x a → ¬ R x b → j < w x a := fun x hx hn => not_le.mp fun hle =>
      hn ((t _ (hdec x a hx).1 hle x).mp ⟨hx, rfl⟩).1
    refine (Set.ncard_le_ncard_of_injOn (s := {x | R x a ∧ ¬ R x b})
      (t := ↑((Finset.Icc 1 h).erase (w u a))) (fun x => w x a)
      (fun x ⟨hx, hn⟩ => Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun e => hn ?_, Finset.mem_Icc.mpr (hdec x a hx)⟩))
      fun x ⟨hx, hn⟩ y ⟨hy, _⟩ e => ?_).trans ?_
    · exact hm _ (hgt x hx hn) (hdec x a hx).2 x u a ⟨hx, rfl⟩ ⟨ha, e.symm⟩ ▸ hb
    · exact hm _ (hgt x hx hn) (hdec x a hx).2 x y a ⟨hx, rfl⟩ ⟨hy, e.symm⟩
    · rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_Icc.mpr (hdec u a ha)),
        Nat.card_Icc, Nat.add_sub_cancel]
  have hk := hdec u v h1
  have b1 := bound v v' h1 h2 htw
  have b2 := bound v' v h2 h1 fun i hi hij x => (htw i hi hij x).symm
  unfold distinctnessRight
  omega

end Distinctness

section DistinctnessBound

variable {S P : Type u}

/-- **Distinctness bounds the HUB number.**
If `S` and `P` are finite and `R : S → P → Prop` is not a matching, then
`distinctness R + 1 ≤ hub R`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Lemma 4.1 (proof). -/
theorem distinctness_add_one_le_hub [Finite S] [Finite P] (R : S → P → Prop)
    (hR : ¬ IsMatching R) : distinctness R + 1 ≤ hub R := by
  classical
  obtain ⟨w, hdec, hbic, htw⟩ := hub_spec R
  have pairs : ∀ N : S → P → Prop, ¬ IsMatching N →
      (∃ u v v', N u v ∧ N u v' ∧ v ≠ v') ∨ ∃ u u' v, N u v ∧ N u' v ∧ u ≠ u' := by
    intro N hN
    unfold IsMatching at hN
    by_contra hc
    push Not at hc
    exact hN hc
  -- `j` is the last layer that is not a matching, or `0` if every layer is a matching
  obtain ⟨j, hj⟩ : ∃ j, Nat.findGreatest (fun i => ¬ IsMatching (layer R w i)) (hub R) = j :=
    ⟨_, rfl⟩
  have hjh : j ≤ hub R := hj ▸ Nat.findGreatest_le _
  have upper : ∀ i, j < i → i ≤ hub R → IsMatching (layer R w i) := fun i hi hih =>
    not_not.mp (Nat.findGreatest_is_greatest (hj ▸ hi) hih)
  have right : ∀ u v v', R u v → R u v' → v ≠ v' →
      (∀ i, 1 ≤ i → i ≤ j → IsTwinRight (layer R w i) v v') → distinctness R + 1 ≤ hub R :=
    fun u v v' h1 h2 hne t => (Nat.succ_le_succ (distinctness_le_right hne)).trans
      (distinctnessRight_add_one_le hdec (fun i hi hih => (upper i hi hih).2) h1 h2 t)
  have left : ∀ u u' v, R u v → R u' v → u ≠ u' →
      (∀ i, 1 ≤ i → i ≤ j → IsTwinLeft (layer R w i) u u') → distinctness R + 1 ≤ hub R :=
    fun u u' v h1 h2 hne t => (Nat.succ_le_succ (distinctness_le_left hne)).trans
      (distinctnessRight_add_one_le (R := fun y x => R x y) (w := fun y x => w x y)
        (fun y x => hdec x y) (fun i hi hih x y b => (upper i hi hih).1 b x y) h1 h2 t)
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · rcases pairs R hR with ⟨u, v, v', h1, h2, hne⟩ | ⟨u, u', v, h1, h2, hne⟩
    · exact right u v v' h1 h2 hne fun i hi hij => by omega
    · exact left u u' v h1 h2 hne fun i hi hij => by omega
  · have hcl := isBicliqueUnion_iff.mp (hbic j hj0 hjh)
    rcases pairs _ (Nat.findGreatest_of_ne_zero hj hj0.ne') with
      ⟨u, v, v', h1, h2, hne⟩ | ⟨u, u', v, h1, h2, hne⟩
    · have twj : IsTwinRight (layer R w j) v v' := fun x =>
        ⟨fun hx => hcl x u v v' hx h1 h2, fun hx => hcl x u v' v hx h2 h1⟩
      exact right u v v' h1.1 h2.1 hne fun i hi hij => hij.eq_or_lt.elim (· ▸ twj) fun hlt =>
        (htw j (by omega) hjh i hi hlt).2 v v' hne ⟨u, h1⟩ twj
    · have twj : IsTwinLeft (layer R w j) u u' := fun y =>
        ⟨fun hy => hcl u' u v y h2 h1 hy, fun hy => hcl u u' v y h1 h2 hy⟩
      exact left u u' v h1.1 h2.1 hne fun i hi hij => hij.eq_or_lt.elim (· ▸ twj) fun hlt =>
        (htw j (by omega) hjh i hi hlt).1 u u' hne ⟨v, h1⟩ twj

/-- **Distinctness bounds readability.**
If `S` and `P` are finite and `R : S → P → Prop` is not a matching, then
`distinctness R + 1 ≤ bipReadability R`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Lemma 4.1. -/
theorem distinctness_add_one_le_bipReadability [Finite S] [Finite P] (R : S → P → Prop)
    (hR : ¬ IsMatching R) : distinctness R + 1 ≤ bipReadability R :=
  (distinctness_add_one_le_hub R hR).trans (hub_le_bipReadability R)

end DistinctnessBound

/-! ### Hadamard graphs -/

section Hadamard

/-- **Vertices of the Hadamard graph.**
`HadamardVertex k` is the type of nonzero vectors in `Fin k → ZMod 2`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 4.2. -/
abbrev HadamardVertex (k : ℕ) : Type := {x : Fin k → ZMod 2 // x ≠ 0}

/-- **Hadamard graph.**
`hadamardGraph k` is the bipartite graph with both parts `HadamardVertex k`, in which `u` and
`v` are adjacent when their dot product over `ZMod 2` is `1` (that is, `∑ i, u i * v i` is
odd).

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 4.2. -/
def hadamardGraph (k : ℕ) : HadamardVertex k → HadamardVertex k → Prop :=
  fun u v => u.1 ⬝ᵥ v.1 = 1

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private theorem exists_dot_one_zero {k : ℕ} {u u' : Fin k → ZMod 2} (hu : u ≠ 0)
    (huu : u ≠ u') : ∃ x, u ⬝ᵥ x = 1 ∧ u' ⬝ᵥ x = 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp huu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hj1 : u j = 1 := (zmod2_cases _).resolve_left hj
  rcases zmod2_cases (u i) with hi0 | hi1
  · have hi1' : u' i = 1 := (zmod2_cases _).resolve_left (fun h => hi (hi0.trans h.symm))
    rcases zmod2_cases (u' j) with hj0 | hj1'
    · exact ⟨Pi.single j 1, by simp [dotProduct_single, hj1], by simp [dotProduct_single, hj0]⟩
    · refine ⟨Pi.single i 1 + Pi.single j 1, ?_, ?_⟩
      · simp only [dotProduct_add, dotProduct_single, hi0, hj1]; decide
      · simp only [dotProduct_add, dotProduct_single, hi1', hj1']; decide
  · have hi0' : u' i = 0 := (zmod2_cases _).resolve_right (fun h => hi (hi1.trans h.symm))
    exact ⟨Pi.single i 1, by simp [dotProduct_single, hi1], by simp [dotProduct_single, hi0']⟩

private theorem card_fiber_mul {V G : Type*} [AddGroup V] [Fintype V] [AddMonoid G] [Fintype G]
    [DecidableEq G] (f : V →+ G) (hf : Function.Surjective f) (g : G) :
    Fintype.card G * (Finset.univ.filter fun x => f x = g).card = Fintype.card V := by
  classical
  have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.sum_congr rfl (fun b _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf g)),
    Finset.sum_const, Finset.card_univ, Finset.card_univ, smul_eq_mul] at h1
  exact h1.symm

private theorem card_dot_one {k : ℕ} {u : Fin k → ZMod 2} (hu : u ≠ 0) :
    2 * (Finset.univ.filter fun x : Fin k → ZMod 2 => u ⬝ᵥ x = 1).card = 2 ^ k := by
  classical
  let f : (Fin k → ZMod 2) →+ ZMod 2 :=
    { toFun := fun x => u ⬝ᵥ x, map_zero' := by simp, map_add' := fun x y => dotProduct_add _ _ _ }
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨x, hx, -⟩ := exists_dot_one_zero hu (u' := 0) hu
    rcases zmod2_cases g with rfl | rfl
    · exact ⟨0, by simp [f]⟩
    · exact ⟨x, hx⟩
  have := card_fiber_mul f hf 1
  simp only [ZMod.card, Fintype.card_fun, Fintype.card_fin] at this
  exact this

private theorem card_dot_one_one {k : ℕ} {u u' : Fin k → ZMod 2} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (huu : u ≠ u') :
    4 * (Finset.univ.filter fun x : Fin k → ZMod 2 => u ⬝ᵥ x = 1 ∧ u' ⬝ᵥ x = 1).card = 2 ^ k := by
  classical
  let f : (Fin k → ZMod 2) →+ ZMod 2 × ZMod 2 :=
    { toFun := fun x => (u ⬝ᵥ x, u' ⬝ᵥ x), map_zero' := by simp,
      map_add' := fun x y => by simp [dotProduct_add] }
  have hf : Function.Surjective f := by
    obtain ⟨x, hx1, hx0⟩ := exists_dot_one_zero hu huu
    obtain ⟨y, hy1, hy0⟩ := exists_dot_one_zero hu' (Ne.symm huu)
    have h4 : ∀ g : ZMod 2 × ZMod 2, g = (0, 0) ∨ g = (1, 0) ∨ g = (0, 1) ∨ g = (1, 1) := by
      decide
    intro g
    rcases h4 g with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [f]⟩
    · exact ⟨x, by simp [f, hx1, hx0]⟩
    · exact ⟨y, by simp [f, hy1, hy0]⟩
    · exact ⟨x + y, by simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dotProduct_add,
        hx1, hx0, hy1, hy0]; decide⟩
  have := card_fiber_mul f hf (1, 1)
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, f,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at this
  exact this

private theorem ncard_hadamard_eq {k : ℕ} (p : (Fin k → ZMod 2) → Prop) [DecidablePred p]
    (hp : ∀ x, p x → x ≠ 0) :
    {v : HadamardVertex k | p v.1}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨v, hv, hvx⟩ => hvx ▸ hv, fun hx => ⟨⟨x, hp x hx⟩, hx, rfl⟩⟩

/-- **Number of vertices of a Hadamard part.**
Each part `HadamardVertex k` of the Hadamard graph has `2 ^ k - 1` elements.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 4.2. -/
theorem card_hadamardVertex (k : ℕ) : Nat.card (HadamardVertex k) = 2 ^ k - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Fintype.card_unique]

/-- **Common neighbours in a Hadamard graph.**
For `k ≥ 2`, any two distinct vertices `u u'` of `hadamardGraph k` in the same part have
exactly `2 ^ (k - 2)` common neighbours, both on the left (`R u v ∧ R u' v`) and on the right
(`R v u ∧ R v u'`).

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Lemma A.3 (Appendix A.5). -/
theorem ncard_commonNeighbours_hadamardGraph {k : ℕ} (hk : 2 ≤ k) {u u' : HadamardVertex k}
    (huu : u ≠ u') :
    {v | hadamardGraph k u v ∧ hadamardGraph k u' v}.ncard = 2 ^ (k - 2) ∧
      {v | hadamardGraph k v u ∧ hadamardGraph k v u'}.ncard = 2 ^ (k - 2) := by
  classical
  have hne : u.1 ≠ u'.1 := fun h => huu (Subtype.ext h)
  have key : {v : HadamardVertex k | hadamardGraph k u v ∧ hadamardGraph k u' v}.ncard =
      2 ^ (k - 2) := by
    have := card_dot_one_one u.2 u'.2 hne
    rw [show {v : HadamardVertex k | hadamardGraph k u v ∧ hadamardGraph k u' v} =
      {v : HadamardVertex k | u.1 ⬝ᵥ v.1 = 1 ∧ u'.1 ⬝ᵥ v.1 = 1} from rfl,
      ncard_hadamard_eq (fun x => u.1 ⬝ᵥ x = 1 ∧ u'.1 ⬝ᵥ x = 1)
        (fun x hx h0 => by simp [h0] at hx)]
    have e : 2 ^ k = 4 * 2 ^ (k - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    omega
  refine ⟨key, ?_⟩
  simp only [hadamardGraph, dotProduct_comm _ u.1, dotProduct_comm _ u'.1]
  exact key

private theorem ncard_neighbours_hadamardGraph {k : ℕ} (hk : 2 ≤ k) (u : HadamardVertex k) :
    {v | hadamardGraph k u v}.ncard = 2 ^ (k - 1) := by
  classical
  have := card_dot_one u.2
  rw [show {v : HadamardVertex k | hadamardGraph k u v} =
    {v : HadamardVertex k | u.1 ⬝ᵥ v.1 = 1} from rfl,
    ncard_hadamard_eq (fun x => u.1 ⬝ᵥ x = 1) (fun x hx h0 => by simp [h0] at hx)]
  have e : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

private theorem ncard_diff_hadamardGraph {k : ℕ} (hk : 2 ≤ k) {u u' : HadamardVertex k}
    (huu : u ≠ u') :
    {v | hadamardGraph k u v ∧ ¬ hadamardGraph k u' v}.ncard = 2 ^ (k - 2) := by
  have h1 := ncard_neighbours_hadamardGraph hk u
  have h2 := (ncard_commonNeighbours_hadamardGraph hk huu).1
  have hsub : {v | hadamardGraph k u v ∧ hadamardGraph k u' v} ⊆ {v | hadamardGraph k u v} :=
    fun v hv => hv.1
  have e : {v | hadamardGraph k u v ∧ ¬ hadamardGraph k u' v} =
      {v | hadamardGraph k u v} \ {v | hadamardGraph k u v ∧ hadamardGraph k u' v} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; tauto
  rw [e, Set.ncard_sdiff hsub, h1, h2]
  have : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
  omega

/-- **Distinctness of a Hadamard graph.**
For `k ≥ 2`, `distinctness (hadamardGraph k) = 2 ^ (k - 2)`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 4.2 and Lemma A.3. -/
theorem distinctness_hadamardGraph {k : ℕ} (hk : 2 ≤ k) :
    distinctness (hadamardGraph k) = 2 ^ (k - 2) := by
  have hL : ∀ u u' : HadamardVertex k, u ≠ u' →
      distinctnessLeft (hadamardGraph k) u u' = 2 ^ (k - 2) := by
    intro u u' huu
    unfold distinctnessLeft
    rw [ncard_diff_hadamardGraph hk huu, ncard_diff_hadamardGraph hk (Ne.symm huu), max_self]
  have hR : ∀ v v' : HadamardVertex k, v ≠ v' →
      distinctnessRight (hadamardGraph k) v v' = 2 ^ (k - 2) := by
    intro v v' hvv
    unfold distinctnessRight
    have e : ∀ a b : HadamardVertex k, {x | hadamardGraph k x a ∧ ¬ hadamardGraph k x b} =
        {x | hadamardGraph k a x ∧ ¬ hadamardGraph k b x} := by
      intro a b; ext x; simp only [hadamardGraph, Set.mem_ofPred_eq, dotProduct_comm x.1]
    rw [e, e, ncard_diff_hadamardGraph hk hvv, ncard_diff_hadamardGraph hk (Ne.symm hvv),
      max_self]
  -- two distinct vertices exist
  have hex : ∃ u u' : HadamardVertex k, u ≠ u' := by
    classical
    refine ⟨⟨Pi.single ⟨0, by omega⟩ 1, ?_⟩, ⟨Pi.single ⟨1, by omega⟩ 1, ?_⟩, ?_⟩
    · intro h; have := congrFun h ⟨0, by omega⟩; simp at this
    · intro h; have := congrFun h ⟨1, by omega⟩; simp at this
    · intro h
      have := congrFun (congrArg Subtype.val h) ⟨0, by omega⟩
      simp at this
  obtain ⟨u, u', huu⟩ := hex
  apply le_antisymm
  · exact (distinctness_le_left huu).trans (hL u u' huu).le
  · apply le_csInf ⟨_, Or.inl ⟨u, u', huu, rfl⟩⟩
    rintro d (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · exact (hL a b hab).ge
    · exact (hR a b hab).ge

/-- **Readability of Hadamard graphs.**
For `k ≥ 2`, `2 ^ (k - 2) + 1 ≤ bipReadability (hadamardGraph k)`; with `n = 2 ^ k`, the
readability is at least `n / 4 + 1`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.2. -/
theorem two_pow_sub_two_add_one_le_bipReadability_hadamardGraph {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (k - 2) + 1 ≤ bipReadability (hadamardGraph k) := by
  classical
  rw [← distinctness_hadamardGraph hk]
  refine distinctness_add_one_le_bipReadability _ fun hm => ?_
  -- the vertex `e₀` has two distinct neighbours `e₀` and `e₀ + e₁`
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let a : HadamardVertex k := ⟨Pi.single i0 1, fun h => by
    have := congrFun h i0; simp at this⟩
  let b : HadamardVertex k := ⟨Pi.single i0 1 + Pi.single i1 1, fun h => by
    have := congrFun h i0; simp [h01] at this⟩
  have hab : a ≠ b := fun h => by
    have := congrFun (congrArg Subtype.val h) i1
    simp [a, b, Ne.symm h01] at this
  have haa : hadamardGraph k a a := by simp [hadamardGraph, a, dotProduct_single]
  have hab' : hadamardGraph k a b := by
    simp [hadamardGraph, a, b, dotProduct_add, dotProduct_single, Ne.symm h01]
  exact hab (hm.1 a a b haa hab')

end Hadamard

end MathlibExt.Combinatorics.Digraph.OverlapReadability
